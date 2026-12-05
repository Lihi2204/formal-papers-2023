module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02962.Recognition

/-!
# Executable Step-Counted PTN Recognition (Algorithm 1 and Theorem 5)

Computable worklist BFS (`reachBfs`), executable step-counted PTN recognition (`findLabelingExec`,
`findLabelingRun`), and proofs of soundness, completeness, and the `O(|𝒞| |V(G)|²)` operation
bound from Alitzel López Sánchez and Manuel Lafond,
*Predicting Horizontal Gene Transfers with Perfect Transfer Networks* (`arXiv:2312.02962v1`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section ExecutableRecognition

variable {V C : Type*} [Fintype V]

omit [Fintype V] in
private lemma forget_induced_reflTransGen' {D : Digraph V} {S : Set V}
    {p q : S} (hpq : ReflTransGen (D.induce S).Adj p q) :
    ReflTransGen D.Adj p.1 q.1 := by
  induction hpq with
  | refl => exact ReflTransGen.refl
  | @tail _ _ _ hab ih => exact ih.tail (Digraph.induce_adj.mp hab)

/-- Enqueues neighbors from `ns` satisfying `allowed` and not yet in `seen`, marking each newly
discovered vertex in `seen` immediately and counting one primitive step per neighbor check. -/
def enqueueUnseen {V : Type*} [DecidableEq V] (allowed : V → Bool) :
    List V → Finset V → List V → Finset V × List V × ℕ
  | [], seen, queue => (seen, queue, 0)
  | w :: ws, seen, queue =>
    let (seen', q', st) := enqueueUnseen allowed ws seen queue
    if allowed w && decide (w ∉ seen') then
      (insert w seen', w :: q', st + 1)
    else
      (seen', q', st + 1)

private lemma enqueueUnseen_steps {V : Type*} [DecidableEq V] (allowed : V → Bool)
    (ns : List V) (seen : Finset V) (queue : List V) :
    (enqueueUnseen allowed ns seen queue).2.2 = ns.length := by
  induction ns with
  | nil => rfl
  | cons w ws ih =>
    dsimp only [enqueueUnseen]
    by_cases h : (allowed w && decide (w ∉ (enqueueUnseen allowed ws seen queue).1)) = true
    · rw [ite_eq_left h]
      simp [ih]
    · rw [ite_eq_right h]
      simp [ih]

private lemma enqueueUnseen_spec {V : Type*} [DecidableEq V] (allowed : V → Bool)
    (ns : List V) (seen : Finset V) (queue : List V)
    (hq_nodup : queue.Nodup)
    (hq_seen : ∀ x ∈ queue, x ∈ seen)
    (hseen_allowed : ∀ x ∈ seen, allowed x = true) :
    let res := enqueueUnseen allowed ns seen queue
    seen ⊆ res.1 ∧
    (∀ x ∈ res.1, allowed x = true) ∧
    (∀ x, x ∈ res.1 ↔ x ∈ seen ∨ (x ∈ ns ∧ allowed x = true)) ∧
    res.2.1.Nodup ∧
    (∀ x ∈ res.2.1, x ∈ res.1) ∧
    (∀ x, x ∈ res.2.1 ↔ x ∈ queue ∨ (x ∈ res.1 ∧ x ∉ seen)) := by
  induction ns with
  | nil =>
    dsimp only [enqueueUnseen]
    refine ⟨Finset.Subset.rfl, hseen_allowed, ?_, hq_nodup, hq_seen, ?_⟩
    · intro x
      simp
    · intro x
      simp
  | cons w ws ih =>
    obtain ⟨hsub, hall, hmem, hnodup', hq_in_res, hqmem⟩ := ih
    dsimp only [enqueueUnseen]
    set res' := enqueueUnseen allowed ws seen queue
    by_cases hw : (allowed w && decide (w ∉ res'.1)) = true
    · rw [ite_eq_left hw]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨hw_all, hw_not⟩ := hw
      have hw_not_seen : w ∉ seen := fun hs ↦ hw_not (hsub hs)
      have hw_not_q' : w ∉ res'.2.1 := fun hq ↦ hw_not (hq_in_res w hq)
      refine ⟨hsub.trans (Finset.subset_insert w res'.1), ?_, ?_,
        List.nodup_cons.mpr ⟨hw_not_q', hnodup'⟩, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hw_all
        · exact hall x hx'
      · intro x
        rw [Finset.mem_insert, hmem x, List.mem_cons]
        constructor
        · rintro (rfl | hx_seen | ⟨hx_ws, hx_all⟩)
          · exact Or.inr ⟨Or.inl rfl, hw_all⟩
          · exact Or.inl hx_seen
          · exact Or.inr ⟨Or.inr hx_ws, hx_all⟩
        · rintro (hx_seen | ⟨rfl | hx_ws, hx_all⟩)
          · exact Or.inr (Or.inl hx_seen)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hx_ws, hx_all⟩)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Finset.mem_insert_self x res'.1
        · exact Finset.mem_insert_of_mem (hq_in_res x hx')
      · intro x
        rw [List.mem_cons, hqmem x, Finset.mem_insert]
        constructor
        · rintro (rfl | hx_q | ⟨hx_r, hx_ns⟩)
          · exact Or.inr ⟨Or.inl rfl, hw_not_seen⟩
          · exact Or.inl hx_q
          · exact Or.inr ⟨Or.inr hx_r, hx_ns⟩
        · rintro (hx_q | ⟨rfl | hx_r, hx_ns⟩)
          · exact Or.inr (Or.inl hx_q)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hx_r, hx_ns⟩)
    · rw [ite_eq_right hw]
      have hw_imp : allowed w = true → w ∈ res'.1 := by
        intro hwa
        by_contra hwn
        exact hw (Bool.and_eq_true_iff.mpr ⟨hwa, decide_eq_true hwn⟩)
      refine ⟨hsub, hall, ?_, hnodup', hq_in_res, hqmem⟩
      intro x
      rw [hmem x, List.mem_cons]
      constructor
      · rintro (hx_seen | ⟨hx_ws, hx_all⟩)
        · exact Or.inl hx_seen
        · exact Or.inr ⟨Or.inr hx_ws, hx_all⟩
      · rintro (hx_seen | ⟨hxw | hx_ws, hx_all⟩)
        · exact Or.inl hx_seen
        · subst hxw
          rcases (hmem x).mp (hw_imp hx_all) with hx_s | ⟨hx_in_ws, hx_a⟩
          · exact Or.inl hx_s
          · exact Or.inr ⟨hx_in_ws, hx_a⟩
        · exact Or.inr ⟨ hx_ws, hx_all⟩

/-- Worklist loop for computable step-counted breadth-first reachability. -/
def reachBfsLoop {V : Type*} [DecidableEq V] (nbrs : V → List V)
    (allowed : V → Bool) : ℕ → Finset V → List V → ℕ → Finset V × List V × ℕ
  | 0, seen, queue, steps => (seen, queue, steps)
  | _ + 1, seen, [], steps => (seen, [], steps + 1)
  | fuel + 1, seen, u :: queue, steps =>
    let (seen', q', st) := enqueueUnseen allowed (nbrs u) seen queue
    reachBfsLoop nbrs allowed fuel seen' q' (steps + 1 + st)

private lemma reachBfsLoop_steps_le {V : Type*} [DecidableEq V] (nbrs : V → List V)
    (allowed : V → Bool) {d : ℕ}
    (hdeg : ∀ u : V, allowed u = true → (nbrs u).length ≤ d) :
    ∀ (fuel : ℕ) (seen : Finset V) (queue : List V) (steps : ℕ),
      (∀ x ∈ queue, x ∈ seen) →
      (∀ x ∈ seen, allowed x = true) →
      queue.Nodup →
      (reachBfsLoop nbrs allowed fuel seen queue steps).2.2 ≤ steps + fuel * (d + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro seen queue steps _ _ _
    simp [reachBfsLoop]
  | succ k ih =>
    intro seen queue steps hq_seen hseen_all hq_nodup
    cases queue with
    | nil =>
      dsimp only [reachBfsLoop]
      have hpos : 1 ≤ (k + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos d)
      omega
    | cons u q =>
      dsimp only [reachBfsLoop]
      have hu_seen : u ∈ seen := hq_seen u (List.mem_cons_self ..)
      have hu_all : allowed u = true := hseen_all u hu_seen
      have hq_sub : ∀ x ∈ q, x ∈ seen := fun x hx ↦ hq_seen x (List.mem_cons_of_mem _ hx)
      have hq_nd : q.Nodup := (List.nodup_cons.mp hq_nodup).2
      obtain ⟨_, hall', _, hnd', hq_in', _⟩ :=
        enqueueUnseen_spec allowed (nbrs u) seen q hq_nd hq_sub hseen_all
      have hst : (enqueueUnseen allowed (nbrs u) seen q).2.2 ≤ d := by
        rw [enqueueUnseen_steps]
        exact hdeg u hu_all
      have hrec := ih (enqueueUnseen allowed (nbrs u) seen q).1
        (enqueueUnseen allowed (nbrs u) seen q).2.1
        (steps + 1 + (enqueueUnseen allowed (nbrs u) seen q).2.2)
        hq_in' hall' hnd'
      calc
        (reachBfsLoop nbrs allowed k (enqueueUnseen allowed (nbrs u) seen q).1
            (enqueueUnseen allowed (nbrs u) seen q).2.1
            (steps + 1 + (enqueueUnseen allowed (nbrs u) seen q).2.2)).2.2
            ≤ (steps + 1 + (enqueueUnseen allowed (nbrs u) seen q).2.2) + k * (d + 1) := hrec
        _ ≤ (steps + 1 + d) + k * (d + 1) := by omega
        _ = steps + (k + 1) * (d + 1) := by ring

private lemma reachBfsLoop_exact {V : Type*} [DecidableEq V] (nbrs : V → List V)
    (allowed : V → Bool) (U : Finset V) (hU : ∀ x : V, allowed x = true → x ∈ U)
    (seeds : List V) :
    ∀ (fuel : ℕ) (seen closed : Finset V) (queue : List V) (steps : ℕ),
      queue.Nodup →
      seen = closed ∪ queue.toFinset →
      Disjoint closed queue.toFinset →
      (∀ x ∈ seen, allowed x = true) →
      (∀ s ∈ seeds, allowed s = true → s ∈ seen) →
      (∀ u ∈ closed, ∀ w ∈ nbrs u, allowed w = true → w ∈ seen) →
      (∀ x ∈ seen, ∃ s ∈ seeds, allowed s = true ∧
        ReflTransGen (fun a b ↦ b ∈ nbrs a ∧ allowed b = true) s x) →
      U.card < closed.card + fuel →
      let res := (reachBfsLoop nbrs allowed fuel seen queue steps).1
      ∀ x : V, x ∈ res ↔
        ∃ s ∈ seeds, allowed s = true ∧
          ReflTransGen (fun a b ↦ b ∈ nbrs a ∧ allowed b = true) s x := by
  intro fuel
  induction fuel with
  | zero =>
    intro seen closed queue steps _ hseen_eq _ hseen_all _ _ _ hfuel
    exfalso
    have hclosed_sub : closed ⊆ U := fun x hx ↦
      hU x (hseen_all x (hseen_eq ▸ Finset.mem_union_left _ hx))
    have hle : closed.card ≤ U.card := Finset.card_le_card hclosed_sub
    omega
  | succ k ih =>
    intro seen closed queue steps hq_nodup hseen_eq hdisj hseen_all hseeds_in hclosed_step
      hreach_sound hfuel
    cases queue with
    | nil =>
      dsimp only [reachBfsLoop]
      have hseen_closed : seen = closed := by
        simpa using hseen_eq
      intro x
      refine ⟨fun hx ↦ hreach_sound x hx, ?_⟩
      rintro ⟨s, hs_mem, hs_all, hpath⟩
      have hs_seen : s ∈ seen := hseeds_in s hs_mem hs_all
      induction hpath with
      | refl => exact hs_seen
      | @tail a b _ hab ih_p =>
        exact hclosed_step a (hseen_closed ▸ ih_p) b hab.1 hab.2
    | cons u q =>
      dsimp only [reachBfsLoop]
      have hu_seen : u ∈ seen := by
        rw [hseen_eq]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_self ..))
      have hu_not_closed : u ∉ closed :=
        Finset.disjoint_right.mp hdisj (List.mem_toFinset.mpr (List.mem_cons_self ..))
      have hq_nd : q.Nodup := (List.nodup_cons.mp hq_nodup).2
      have hu_not_q : u ∉ q := (List.nodup_cons.mp hq_nodup).1
      have hq_seen : ∀ x ∈ q, x ∈ seen := fun x hx ↦ by
        rw [hseen_eq]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hx))
      obtain ⟨hsub, hall', hmem', hnd', _, hqmem'⟩ :=
        enqueueUnseen_spec allowed (nbrs u) seen q hq_nd hq_seen hseen_all
      set seen' := (enqueueUnseen allowed (nbrs u) seen q).1
      set q' := (enqueueUnseen allowed (nbrs u) seen q).2.1
      set st := (enqueueUnseen allowed (nbrs u) seen q).2.2
      let closed' : Finset V := insert u closed
      have hclosed'_card : closed'.card = closed.card + 1 :=
        Finset.card_insert_of_notMem hu_not_closed
      have hseen'_eq : seen' = closed' ∪ q'.toFinset := by
        ext x
        simp only [closed', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, hqmem' x]
        constructor
        · intro hx'
          by_cases hxs : x ∈ seen
          · rw [hseen_eq, Finset.mem_union, List.mem_toFinset, List.mem_cons] at hxs
            rcases hxs with hxc | rfl | hxq
            · exact Or.inl (Or.inr hxc)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inl hxq)
          · exact Or.inr (Or.inr ⟨hx', hxs⟩)
        · rintro ((rfl | hxc) | (hxq | ⟨hx', _⟩))
          · exact hsub hu_seen
          · exact hsub (hseen_eq ▸ Finset.mem_union_left _ hxc)
          · exact hsub (hq_seen x hxq)
          · exact hx'
      have hdisj' : Disjoint closed' q'.toFinset := by
        rw [Finset.disjoint_left]
        intro x hxc' hxq'
        rw [List.mem_toFinset, hqmem' x] at hxq'
        simp only [closed', Finset.mem_insert] at hxc'
        rcases hxc' with rfl | hxc
        · rcases hxq' with hxq | ⟨_, hnot_s⟩
          · exact hu_not_q hxq
          · exact hnot_s hu_seen
        · have hx_seen : x ∈ seen := hseen_eq ▸ Finset.mem_union_left _ hxc
          rcases hxq' with hxq | ⟨_, hnot_s⟩
          · exact Finset.disjoint_left.mp hdisj hxc
              (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hxq))
          · exact hnot_s hx_seen
      have hclosed'_step : ∀ a ∈ closed', ∀ w ∈ nbrs a, allowed w = true → w ∈ seen' := by
        intro a ha w hw hwa
        rcases Finset.mem_insert.mp ha with rfl | hac
        · exact (hmem' w).mpr (Or.inr ⟨hw, hwa⟩)
        · exact hsub (hclosed_step a hac w hw hwa)
      have hreach' : ∀ x ∈ seen', ∃ s ∈ seeds, allowed s = true ∧
          ReflTransGen (fun a b ↦ b ∈ nbrs a ∧ allowed b = true) s x := by
        intro x hx'
        rcases (hmem' x).mp hx' with hxs | ⟨hx_nbr, hx_all⟩
        · exact hreach_sound x hxs
        · obtain ⟨s, hs_mem, hs_all, hsu⟩ := hreach_sound u hu_seen
          exact ⟨s, hs_mem, hs_all, hsu.tail ⟨hx_nbr, hx_all⟩⟩
      exact ih seen' closed' q' (steps + 1 + st) hnd' hseen'_eq hdisj' hall'
        (fun s hs hsa ↦ hsub (hseeds_in s hs hsa)) hclosed'_step hreach' (by omega)

/-- Computable step-counted breadth-first reachability from `seeds` within `{u | allowed u}`,
returning `(reachableFinset, primitiveStepCount)`. -/
def reachBfs {V : Type*} [DecidableEq V] (nbrs : V → List V) (allowed : V → Bool)
    (numVerts : ℕ) (seeds : List V) : Finset V × ℕ :=
  let (seen₀, q₀, st₀) := enqueueUnseen allowed seeds ∅ []
  let (seen, _, st₁) := reachBfsLoop nbrs allowed (numVerts + 1) seen₀ q₀ st₀
  (seen, st₁)

/-- Membership specification of `reachBfs`: when `numVerts` bounds the number of allowed vertices,
`reachBfs` computes exact directed reachability along `nbrs` restricted to `allowed`. -/
theorem mem_reachBfs_iff {V : Type*} [DecidableEq V] (nbrs : V → List V) (allowed : V → Bool)
    (U : Finset V) (hU : ∀ x : V, allowed x = true → x ∈ U)
    {numVerts : ℕ} (hcard : U.card ≤ numVerts) (seeds : List V) (x : V) :
    x ∈ (reachBfs nbrs allowed numVerts seeds).1 ↔
      ∃ s ∈ seeds, allowed s = true ∧
        ReflTransGen (fun a b ↦ b ∈ nbrs a ∧ allowed b = true) s x := by
  dsimp only [reachBfs]
  obtain ⟨_, hall₀, hmem₀, hnd₀, hq_in₀, hqmem₀⟩ :=
    enqueueUnseen_spec allowed seeds ∅ [] List.nodup_nil
      (fun _ h ↦ (List.not_mem_nil h).elim) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  set seen₀ := (enqueueUnseen allowed seeds ∅ []).1
  set q₀ := (enqueueUnseen allowed seeds ∅ []).2.1
  set st₀ := (enqueueUnseen allowed seeds ∅ []).2.2
  have hseen₀_eq : seen₀ = ∅ ∪ q₀.toFinset := by
    ext z
    simp only [Finset.empty_union, List.mem_toFinset, hqmem₀ z, List.not_mem_nil,
      Finset.notMem_empty, not_false_eq_true, and_true, false_or]
  exact reachBfsLoop_exact nbrs allowed U hU seeds (numVerts + 1) seen₀ ∅ q₀ st₀
    hnd₀ hseen₀_eq (Finset.disjoint_empty_left _) hall₀
    (fun s hs hsa ↦ (hmem₀ s).mpr (Or.inr ⟨hs, hsa⟩))
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (fun z hz ↦ by
      rcases (hmem₀ z).mp hz with h0 | ⟨hz_s, hz_a⟩
      · exact (Finset.notMem_empty _ h0).elim
      · exact ⟨z, hz_s, hz_a, ReflTransGen.refl⟩)
    (by
      rw [Finset.card_empty]
      omega)
    x

/-- Step-count bound for `reachBfs`: when every allowed vertex has at most `d` listed neighbors,
`reachBfs` executes at most `seeds.length + (numVerts + 1) * (d + 1)` primitive steps. -/
theorem reachBfs_steps_le {V : Type*} [DecidableEq V] (nbrs : V → List V) (allowed : V → Bool)
    {d : ℕ} (hdeg : ∀ u : V, allowed u = true → (nbrs u).length ≤ d)
    (numVerts : ℕ) (seeds : List V) :
    (reachBfs nbrs allowed numVerts seeds).2 ≤ seeds.length + (numVerts + 1) * (d + 1) := by
  change (reachBfsLoop nbrs allowed (numVerts + 1)
      (enqueueUnseen allowed seeds ∅ []).1
      (enqueueUnseen allowed seeds ∅ []).2.1
      (enqueueUnseen allowed seeds ∅ []).2.2).2.2 ≤
    seeds.length + (numVerts + 1) * (d + 1)
  obtain ⟨_, hall₀, _, hnd₀, hq_in₀, _⟩ :=
    enqueueUnseen_spec allowed seeds ∅ [] List.nodup_nil
      (fun _ h ↦ (List.not_mem_nil h).elim) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  have hst₀ : (enqueueUnseen allowed seeds ∅ []).2.2 = seeds.length :=
    enqueueUnseen_steps allowed seeds ∅ []
  have hloop := reachBfsLoop_steps_le nbrs allowed hdeg (numVerts + 1)
    (enqueueUnseen allowed seeds ∅ []).1
    (enqueueUnseen allowed seeds ∅ []).2.1
    (enqueueUnseen allowed seeds ∅ []).2.2
    hq_in₀ hall₀ hnd₀
  omega

/-- Searches candidate in-degree-`0` sources `X` of `G - F_c` (Algorithm 1, lines 527–532),
returning the reachable set `R_v(G - F_c)` of the first source covering all remaining leaves,
together with the accumulated step count. -/
def findOriginExec {V : Type*} [DecidableEq V] (digOut : V → List V) (allowed : V → Bool)
    (numVerts : ℕ) (remLeaves : List V) : List V → ℕ → Option (Finset V) × ℕ
  | [], steps => (none, steps + 1)
  | v :: vs, steps =>
    let (Rv, st_r) := reachBfs digOut allowed numVerts [v]
    let coversAll := remLeaves.all fun w ↦ decide (w ∈ Rv)
    let steps' := steps + st_r + remLeaves.length + 1
    if coversAll then
      (some Rv, steps')
    else
      findOriginExec digOut allowed numVerts remLeaves vs steps'

private lemma findOriginExec_steps_le {V : Type*} [DecidableEq V] (digOut : V → List V)
    (allowed : V → Bool) (hdeg : ∀ u : V, allowed u = true → (digOut u).length ≤ 2)
    (numVerts : ℕ) (remLeaves : List V) (hrem_len : remLeaves.length ≤ numVerts) :
    ∀ (vs : List V) (steps : ℕ),
      (findOriginExec digOut allowed numVerts remLeaves vs steps).2 ≤
        steps + vs.length * (4 * numVerts + 5) + 1 := by
  intro vs
  induction vs with
  | nil =>
    intro steps
    simp [findOriginExec]
  | cons v vs ih =>
    intro steps
    dsimp only [findOriginExec]
    have hr := reachBfs_steps_le digOut allowed hdeg numVerts [v]
    simp only [List.length_singleton] at hr
    by_cases hcov : (remLeaves.all fun w ↦ decide (w ∈ (reachBfs digOut allowed numVerts [v]).1))
    · rw [ite_eq_left hcov]
      simp only [List.length_cons]
      have h1 : (reachBfs digOut allowed numVerts [v]).2 + remLeaves.length + 1 ≤
          4 * numVerts + 5 := by
        omega
      calc
        steps + (reachBfs digOut allowed numVerts [v]).2 + remLeaves.length + 1
            ≤ steps + (4 * numVerts + 5) := by omega
        _ ≤ steps + (vs.length + 1) * (4 * numVerts + 5) + 1 := by
          have : 4 * numVerts + 5 ≤ (vs.length + 1) * (4 * numVerts + 5) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          omega
    · rw [ite_eq_right hcov]
      have hrec := ih (steps + (reachBfs digOut allowed numVerts [v]).2 + remLeaves.length + 1)
      simp only [List.length_cons]
      calc
        (findOriginExec digOut allowed numVerts remLeaves vs
            (steps + (reachBfs digOut allowed numVerts [v]).2 + remLeaves.length + 1)).2
            ≤ (steps + (reachBfs digOut allowed numVerts [v]).2 + remLeaves.length + 1) +
                vs.length * (4 * numVerts + 5) + 1 := hrec
        _ ≤ steps + (4 * numVerts + 5) + vs.length * (4 * numVerts + 5) + 1 := by omega
        _ = steps + (vs.length + 1) * (4 * numVerts + 5) + 1 := by ring

private lemma findOriginExec_spec {V : Type*} [DecidableEq V] (digOut : V → List V)
    (allowed : V → Bool) (numVerts : ℕ) (remLeaves : List V) :
    ∀ (vs : List V) (steps : ℕ),
      ((findOriginExec digOut allowed numVerts remLeaves vs steps).1.isSome ↔
        ∃ v ∈ vs, ∀ w ∈ remLeaves, w ∈ (reachBfs digOut allowed numVerts [v]).1) ∧
      (∀ Rv : Finset V,
        (findOriginExec digOut allowed numVerts remLeaves vs steps).1 = some Rv →
        ∃ v ∈ vs, Rv = (reachBfs digOut allowed numVerts [v]).1 ∧
          ∀ w ∈ remLeaves, w ∈ Rv) := by
  intro vs
  induction vs with
  | nil =>
    intro steps
    simp [findOriginExec]
  | cons v vs ih =>
    intro steps
    dsimp only [findOriginExec]
    set Rv₀ := (reachBfs digOut allowed numVerts [v]).1
    set st₀ := (reachBfs digOut allowed numVerts [v]).2
    by_cases hcov : (remLeaves.all fun w ↦ decide (w ∈ Rv₀)) = true
    · rw [ite_eq_left hcov]
      have hall : ∀ w ∈ remLeaves, w ∈ Rv₀ := by
        intro w hw
        exact of_decide_eq_true (List.all_eq_true.mp hcov w hw)
      refine ⟨?_, ?_⟩
      · simp only [Option.isSome_some, true_iff, List.mem_cons]
        exact ⟨v, Or.inl rfl, hall⟩
      · intro Rv hRv
        cases hRv
        exact ⟨v, List.mem_cons_self .., rfl, hall⟩
    · rw [ite_eq_right hcov]
      have hnot_all : ¬ ∀ w ∈ remLeaves, w ∈ Rv₀ := by
        intro hall
        apply hcov
        exact List.all_eq_true.mpr fun w hw ↦ decide_eq_true (hall w hw)
      obtain ⟨ih_some, ih_val⟩ := ih (steps + st₀ + remLeaves.length + 1)
      refine ⟨?_, ?_⟩
      · rw [ih_some]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨u, hu, hu_all⟩
          exact ⟨u, Or.inr hu, hu_all⟩
        · rintro ⟨u, rfl | hu, hu_all⟩
          · exact (hnot_all hu_all).elim
          · exact ⟨u, hu, hu_all⟩
      · intro Rv hRv
        obtain ⟨u, hu, hRv_eq, hu_all⟩ := ih_val Rv hRv
        exact ⟨u, List.mem_cons_of_mem _ hu, hRv_eq, hu_all⟩

/-- Per-character step of Algorithm 1 (`\label{alg:explain}`, lines 521–533): computes `F_c`,
verifies weak connectivity of `G - F_c`, identifies in-degree-`0` sources `X`, and checks whether
some source `v ∈ X` reaches all remaining leaves in `G - F_c`. -/
def processCharExec {V C : Type*} [DecidableEq V] [DecidableEq C]
    (verts : List V) (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (leafChars : V → Finset C) (c : C) : Option (Finset V) × ℕ :=
  let n := verts.length
  let negLeaves := verts.filter fun w ↦ isLeaf w && decide (c ∉ leafChars w)
  let (Fc, st_Fc) := reachBfs supIn (fun _ ↦ true) n negLeaves
  let allowed : V → Bool := fun u ↦ decide (u ∉ Fc)
  let remVerts := verts.filter allowed
  match remVerts with
  | [] => (none, n + st_Fc + n + 1)
  | u₀ :: _ =>
    let (comp, st_conn) := reachBfs (fun u ↦ digOut u ++ digIn u) allowed n [u₀]
    let isConn := remVerts.all fun u ↦ decide (u ∈ comp)
    let st1 := n + st_Fc + n + st_conn + remVerts.length + 1
    if !isConn then
      (none, st1)
    else
      let remLeaves := remVerts.filter isLeaf
      let sources := remVerts.filter fun u ↦ (digIn u).all fun p ↦ !allowed p
      findOriginExec digOut allowed n remLeaves sources (st1 + 4 * remVerts.length)

private lemma processCharExec_steps_le {V C : Type*} [DecidableEq V] [DecidableEq C]
    (verts : List V) (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (leafChars : V → Finset C)
    (hsupIn : ∀ u : V, (supIn u).length ≤ 1)
    (hdigIn : ∀ u : V, (digIn u).length ≤ 2)
    (hdigOut : ∀ u : V, (digOut u).length ≤ 2)
    (hne : 1 ≤ verts.length) (c : C) :
    (processCharExec verts supIn digIn digOut isLeaf leafChars c).2 ≤
      36 * verts.length ^ 2 := by
  dsimp only [processCharExec]
  set n := verts.length
  set negLeaves := verts.filter fun w ↦ isLeaf w && decide (c ∉ leafChars w)
  have hneg_len : negLeaves.length ≤ n := List.length_filter_le _ _
  have hst_Fc : (reachBfs supIn (fun _ ↦ true) n negLeaves).2 ≤ n + (n + 1) * 2 := by
    have h1 := reachBfs_steps_le supIn (fun _ ↦ true) (fun u _ ↦ hsupIn u) n negLeaves
    omega
  set Fc := (reachBfs supIn (fun _ ↦ true) n negLeaves).1
  set st_Fc := (reachBfs supIn (fun _ ↦ true) n negLeaves).2
  set allowed : V → Bool := fun u ↦ decide (u ∉ Fc)
  have hrem_len : (verts.filter allowed).length ≤ n := List.length_filter_le _ _
  have hsq : n ≤ n ^ 2 := by
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n hne
      _ = n ^ 2 := (sq n).symm
  have h1_sq : 1 ≤ n ^ 2 := le_trans hne hsq
  cases hrem : verts.filter allowed with
  | nil =>
    dsimp only
    omega
  | cons u₀ tail =>
    dsimp only
    have hrem_len' : (u₀ :: tail).length ≤ n := hrem ▸ hrem_len
    have hundir_deg : ∀ u : V, allowed u = true → (digOut u ++ digIn u).length ≤ 4 := by
      intro u _
      rw [List.length_append]
      have h1 := hdigOut u
      have h2 := hdigIn u
      omega
    have hst_conn : (reachBfs (fun u ↦ digOut u ++ digIn u) allowed n [u₀]).2 ≤
        1 + (n + 1) * 5 := by
      simpa using reachBfs_steps_le (fun u ↦ digOut u ++ digIn u) allowed hundir_deg n [u₀]
    set comp := (reachBfs (fun u ↦ digOut u ++ digIn u) allowed n [u₀]).1
    set st_conn := (reachBfs (fun u ↦ digOut u ++ digIn u) allowed n [u₀]).2
    set isConn := (u₀ :: tail).all fun u ↦ decide (u ∈ comp)
    set st1 := n + st_Fc + n + st_conn + (u₀ :: tail).length + 1
    have hst1_le : st1 ≤ 12 * n + 9 := by
      omega
    by_cases hnc : (!isConn) = true
    · rw [ite_eq_left hnc]
      dsimp only
      omega
    · rw [ite_eq_right hnc]
      set remLeaves := (u₀ :: tail).filter isLeaf
      set sources := (u₀ :: tail).filter fun u ↦ (digIn u).all fun p ↦ !allowed p
      have hrl_len : remLeaves.length ≤ n :=
        le_trans (List.length_filter_le _ _) hrem_len'
      have hsrc_len : sources.length ≤ n :=
        le_trans (List.length_filter_le _ _) hrem_len'
      have horig := findOriginExec_steps_le digOut allowed (fun u _ ↦ hdigOut u) n
        remLeaves hrl_len sources (st1 + 4 * (u₀ :: tail).length)
      have hsrc_mul : sources.length * (4 * n + 5) ≤ n * (4 * n + 5) :=
        Nat.mul_le_mul_right _ hsrc_len
      have hexpand : n * (4 * n + 5) = 4 * n ^ 2 + 5 * n := by
        ring
      omega

/-- Outer loop of executable Algorithm 1 (`\label{alg:explain}`, lines 518–536) over the character
list `chars`. -/
def findLabelingLoop {V C : Type*} [DecidableEq V] [DecidableEq C]
    (verts : List V) (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (leafChars : V → Finset C) :
    List C → (V → Finset C) → ℕ → Option (V → Finset C) × ℕ
  | [], cur, steps => (some cur, steps)
  | c :: cs, cur, steps =>
    let (optRv, st_c) := processCharExec verts supIn digIn digOut isLeaf leafChars c
    match optRv with
    | none => (none, steps + st_c)
    | some Rv =>
      let cur' : V → Finset C := fun u ↦ if u ∈ Rv then insert c (cur u) else cur u
      findLabelingLoop verts supIn digIn digOut isLeaf leafChars cs cur'
        (steps + st_c + verts.length)

/-- Executable step-counted PTN recognition algorithm: initializes `l` to
`leafChars` on leaves and `∅` on internal vertices (counting `verts.length` steps), then processes
each character `c ∈ chars` via `processCharExec`. -/
def findLabelingExec {V C : Type*} [DecidableEq V] [DecidableEq C]
    (verts : List V) (chars : List C) (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (leafChars : V → Finset C) : Option (CharLabeling V C) × ℕ :=
  let initCur : V → Finset C := fun v ↦ if isLeaf v then leafChars v else ∅
  findLabelingLoop verts supIn digIn digOut isLeaf leafChars chars initCur verts.length

private lemma findLabelingLoop_steps_le {V C : Type*} [DecidableEq V] [DecidableEq C]
    (verts : List V) (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (leafChars : V → Finset C)
    (hsupIn : ∀ u : V, (supIn u).length ≤ 1)
    (hdigIn : ∀ u : V, (digIn u).length ≤ 2)
    (hdigOut : ∀ u : V, (digOut u).length ≤ 2)
    (hne : 1 ≤ verts.length) :
    ∀ (cs : List C) (cur : V → Finset C) (steps : ℕ),
      (findLabelingLoop verts supIn digIn digOut isLeaf leafChars cs cur steps).2 ≤
        steps + cs.length * (37 * verts.length ^ 2) := by
  intro cs
  induction cs with
  | nil =>
    intro cur steps
    simp [findLabelingLoop]
  | cons c cs ih =>
    intro cur steps
    dsimp only [findLabelingLoop]
    have hpc := processCharExec_steps_le verts supIn digIn digOut isLeaf leafChars
      hsupIn hdigIn hdigOut hne c
    have hsq : verts.length ≤ verts.length ^ 2 := by
      calc
        verts.length = verts.length * 1 := (Nat.mul_one _).symm
        _ ≤ verts.length * verts.length := Nat.mul_le_mul_left _ hne
        _ = verts.length ^ 2 := (sq _).symm
    cases hopt : (processCharExec verts supIn digIn digOut isLeaf leafChars c).1 with
    | none =>
      dsimp only
      simp only [List.length_cons]
      have h1 : 36 * verts.length ^ 2 ≤ (cs.length + 1) * (37 * verts.length ^ 2) := by
        calc
          36 * verts.length ^ 2 ≤ 37 * verts.length ^ 2 := by omega
          _ ≤ (cs.length + 1) * (37 * verts.length ^ 2) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    | some Rv =>
      dsimp only
      set st_c := (processCharExec verts supIn digIn digOut isLeaf leafChars c).2
      have hrec := ih (fun u ↦ if u ∈ Rv then insert c (cur u) else cur u)
        (steps + st_c + verts.length)
      simp only [List.length_cons]
      calc
        (findLabelingLoop verts supIn digIn digOut isLeaf leafChars cs
            (fun u ↦ if u ∈ Rv then insert c (cur u) else cur u)
            (steps + st_c + verts.length)).2
            ≤ (steps + st_c + verts.length) + cs.length * (37 * verts.length ^ 2) := hrec
        _ ≤ steps + (37 * verts.length ^ 2) + cs.length * (37 * verts.length ^ 2) := by omega
        _ = steps + (cs.length + 1) * (37 * verts.length ^ 2) := by ring

/-- Theorem 5, executable step-count bound: on any binary network
adjacency representation `(verts, chars, supIn, digIn, digOut)` with support in-degree `≤ 1` and
network in/out-degree `≤ 2`, `findLabelingExec` terminates in at most
`verts.length + 37 * chars.length * verts.length ^ 2` primitive operations (`O(|𝒞| |V(G)|²)`). -/
theorem findLabelingExec_steps_le {V C : Type*} [DecidableEq V] [DecidableEq C]
    (verts : List V) (chars : List C) (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (leafChars : V → Finset C)
    (hsupIn : ∀ u : V, (supIn u).length ≤ 1)
    (hdigIn : ∀ u : V, (digIn u).length ≤ 2)
    (hdigOut : ∀ u : V, (digOut u).length ≤ 2)
    (hne : 1 ≤ verts.length) :
    (findLabelingExec verts chars supIn digIn digOut isLeaf leafChars).2 ≤
      verts.length + 37 * chars.length * verts.length ^ 2 := by
  dsimp only [findLabelingExec]
  have h := findLabelingLoop_steps_le verts supIn digIn digOut isLeaf leafChars
    hsupIn hdigIn hdigOut hne chars (fun v ↦ if isLeaf v then leafChars v else ∅) verts.length
  calc
    (findLabelingLoop verts supIn digIn digOut isLeaf leafChars chars
        (fun v ↦ if isLeaf v then leafChars v else ∅) verts.length).2
        ≤ verts.length + chars.length * (37 * verts.length ^ 2) := h
    _ = verts.length + 37 * chars.length * verts.length ^ 2 := by ring

private lemma processCharExec_correct [DecidableEq V] [DecidableEq C]
    (G : TreeBasedNetwork V) (leafChars : V → Finset C)
    (verts : List V) (hverts_nd : verts.Nodup) (hverts_all : ∀ v : V, v ∈ verts)
    (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (hsupIn_iff : ∀ u p : V, p ∈ supIn u ↔ G.support.Adj p u)
    (hdigIn_iff : ∀ u p : V, p ∈ digIn u ↔ G.digraph.Adj p u)
    (hdigOut_iff : ∀ u w : V, w ∈ digOut u ↔ G.digraph.Adj u w)
    (hisLeaf_iff : ∀ v : V, isLeaf v = true ↔ v ∈ networkLeaves G.digraph)
    (c : C) :
    ((processCharExec verts supIn digIn digOut isLeaf leafChars c).1.isSome ↔
      ∃ v : V, ValidCharacterOrigin G leafChars c v) ∧
    (∀ Rv : Finset V,
      (processCharExec verts supIn digIn digOut isLeaf leafChars c).1 = some Rv →
      ∃ (v : V) (hv : v ∉ forbiddenVerts G leafChars c),
        ValidCharacterOrigin G leafChars c v ∧
        ∀ u : V, u ∈ Rv ↔
          ∃ hu : u ∉ forbiddenVerts G leafChars c,
            ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj
              ⟨v, hv⟩ ⟨u, hu⟩) := by
  dsimp only [processCharExec]
  set n := verts.length
  have hn_eq : n = Fintype.card V := by
    calc
      n = verts.toFinset.card := (List.toFinset_card_of_nodup hverts_nd).symm
      _ = (Finset.univ : Finset V).card := by
        congr 1
        ext x
        simp [hverts_all x]
      _ = Fintype.card V := Finset.card_univ
  have hU_card : (Finset.univ : Finset V).card ≤ n := by
    rw [Finset.card_univ, hn_eq]
  set negLeaves := verts.filter fun w ↦ isLeaf w && decide (c ∉ leafChars w)
  set Fc := (reachBfs supIn (fun _ ↦ true) n negLeaves).1
  have hFc_iff : ∀ u : V, u ∈ Fc ↔ u ∈ forbiddenVerts G leafChars c := by
    intro u
    rw [mem_reachBfs_iff supIn (fun _ ↦ true) Finset.univ (fun _ _ ↦ Finset.mem_univ _)
      hU_card negLeaves u]
    have hrev_path : ∀ a b : V,
        ReflTransGen (fun x y ↦ y ∈ supIn x ∧ (true : Bool) = true) a b ↔
        ReflTransGen G.support.Adj b a := by
      intro a b
      constructor
      · intro hp
        induction hp with
        | refl => exact ReflTransGen.refl
        | @tail x y _ hxy ih =>
          exact ReflTransGen.head ((hsupIn_iff x y).mp hxy.1) ih
      · intro hp
        induction hp with
        | refl => exact ReflTransGen.refl
        | @tail x y _ hxy ih =>
          exact ReflTransGen.head ⟨(hsupIn_iff y x).mpr hxy, rfl⟩ ih
    rw [mem_forbiddenVerts_iff]
    constructor
    · rintro ⟨w, hw_neg, _, hwu⟩
      simp only [negLeaves, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw_neg
      exact ⟨w, (hisLeaf_iff w).mp hw_neg.2.1, (hrev_path w u).mp hwu, hw_neg.2.2⟩
    · rintro ⟨w, hw_leaf, huw, hc_not⟩
      refine ⟨w, ?_, rfl, (hrev_path w u).mpr huw⟩
      simp only [negLeaves, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hverts_all w, (hisLeaf_iff w).mpr hw_leaf, hc_not⟩
  set allowed : V → Bool := fun u ↦ decide (u ∉ Fc)
  have hallow_iff : ∀ u : V, allowed u = true ↔ u ∉ forbiddenVerts G leafChars c := by
    intro u
    simp only [allowed, decide_eq_true_eq, hFc_iff]
  set H := G.digraph.induce (forbiddenVerts G leafChars c)ᶜ
  have hdir_iff : ∀ (v u : V) (hv : v ∉ forbiddenVerts G leafChars c),
      u ∈ (reachBfs digOut allowed n [v]).1 ↔
      ∃ hu : u ∉ forbiddenVerts G leafChars c, ReflTransGen H.Adj ⟨v, hv⟩ ⟨u, hu⟩ := by
    intro v u hv
    rw [mem_reachBfs_iff digOut allowed Finset.univ (fun _ _ ↦ Finset.mem_univ _) hU_card [v] u]
    simp only [List.mem_singleton, exists_eq_left, (hallow_iff v).mpr hv, true_and]
    constructor
    · intro hp
      induction hp with
      | refl => exact ⟨hv, ReflTransGen.refl⟩
      | @tail a b _ hab ih =>
        obtain ⟨ha, hpa⟩ := ih
        have hb : b ∉ forbiddenVerts G leafChars c := (hallow_iff b).mp hab.2
        refine ⟨hb, hpa.tail ?_⟩
        rw [Digraph.induce_adj]
        exact (hdigOut_iff a b).mp hab.1
    · rintro ⟨hu, hp⟩
      have hgen : ∀ p q : {z : V // z ∉ forbiddenVerts G leafChars c},
          ReflTransGen H.Adj p q →
          ReflTransGen (fun a b ↦ b ∈ digOut a ∧ allowed b = true) p.1 q.1 := by
        intro p q hpq
        induction hpq with
        | refl => exact ReflTransGen.refl
        | @tail a b _ hab ih =>
          rw [Digraph.induce_adj] at hab
          exact ih.tail ⟨(hdigOut_iff a.1 b.1).mpr hab, (hallow_iff b.1).mpr b.2⟩
      exact hgen ⟨v, hv⟩ ⟨u, hu⟩ hp
  cases hrem : verts.filter allowed with
  | nil =>
    dsimp only
    have hall_forb : ∀ u : V, u ∈ forbiddenVerts G leafChars c := by
      intro u
      by_contra hu
      have hmem : u ∈ verts.filter allowed :=
        List.mem_filter.mpr ⟨hverts_all u, (hallow_iff u).mpr hu⟩
      rw [hrem] at hmem
      cases hmem
    refine ⟨?_, fun _ h ↦ by cases h⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨v, _, hv, _⟩
    exact hv (hall_forb v)
  | cons u₀ tail =>
    dsimp only
    have hu₀_mem : u₀ ∈ verts.filter allowed := hrem ▸ List.mem_cons_self ..
    have hu₀_not : u₀ ∉ forbiddenVerts G leafChars c :=
      (hallow_iff u₀).mp (List.mem_filter.mp hu₀_mem).2
    set comp := (reachBfs (fun u ↦ digOut u ++ digIn u) allowed n [u₀]).1
    have hcomp_iff : ∀ u : V, u ∈ comp ↔
        ∃ hu : u ∉ forbiddenVerts G leafChars c,
          H.toSimpleGraphInclusive.Reachable ⟨u₀, hu₀_not⟩ ⟨u, hu⟩ := by
      intro u
      rw [mem_reachBfs_iff (fun x ↦ digOut x ++ digIn x) allowed Finset.univ
        (fun _ _ ↦ Finset.mem_univ _) hU_card [u₀] u]
      simp only [List.mem_singleton, exists_eq_left, (hallow_iff u₀).mpr hu₀_not, true_and]
      have hH_loop : H.IsLoopless := (G.isBinaryNetwork_digraph.isAcyclic.induce _).isLoopless
      constructor
      · intro hp
        induction hp with
        | refl => exact ⟨hu₀_not, SimpleGraph.Reachable.refl _⟩
        | @tail a b _ hab ih =>
          obtain ⟨ha, hpa⟩ := ih
          have hb : b ∉ forbiddenVerts G leafChars c := (hallow_iff b).mp hab.2
          refine ⟨hb, hpa.trans (SimpleGraph.Adj.reachable ?_)⟩
          rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
          rw [List.mem_append] at hab
          rcases hab.1 with hout | hin
          · have hadj : H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
              rw [Digraph.induce_adj]
              exact (hdigOut_iff a b).mp hout
            exact ⟨hH_loop.ne_of_adj hadj, Or.inl hadj⟩
          · have hadj : H.Adj ⟨b, hb⟩ ⟨a, ha⟩ := by
              rw [Digraph.induce_adj]
              exact (hdigIn_iff a b).mp hin
            exact ⟨(hH_loop.ne_of_adj hadj).symm, Or.inr hadj⟩
      · rintro ⟨hu, ⟨w_walk⟩⟩
        have hgen : ∀ {p q : {z : V // z ∉ forbiddenVerts G leafChars c}}
            (_ : H.toSimpleGraphInclusive.Walk p q),
            ReflTransGen (fun a b ↦ b ∈ digOut a ++ digIn a ∧ allowed b = true) p.1 q.1 := by
          intro p q pw
          induction pw with
          | nil => exact ReflTransGen.refl
          | @cons a b d hab _ ih =>
            rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hab
            rcases hab.2 with hout | hin
            · rw [Digraph.induce_adj] at hout
              exact ReflTransGen.head ⟨List.mem_append_left _ ((hdigOut_iff a.1 b.1).mpr hout),
                (hallow_iff b.1).mpr b.2⟩ ih
            · rw [Digraph.induce_adj] at hin
              exact ReflTransGen.head ⟨List.mem_append_right _ ((hdigIn_iff a.1 b.1).mpr hin),
                (hallow_iff b.1).mpr b.2⟩ ih
        exact hgen w_walk
    set isConn := (u₀ :: tail).all fun u ↦ decide (u ∈ comp)
    have hisConn_iff : isConn = true ↔ isWeaklyConnected H := by
      rw [isWeaklyConnected_iff]
      constructor
      · intro hc
        refine { nonempty := ⟨⟨u₀, hu₀_not⟩⟩, preconnected := fun a b ↦ ?_ }
        have ha_rem : a.1 ∈ u₀ :: tail :=
          hrem ▸ List.mem_filter.mpr ⟨hverts_all a.1, (hallow_iff a.1).mpr a.2⟩
        have hb_rem : b.1 ∈ u₀ :: tail :=
          hrem ▸ List.mem_filter.mpr ⟨hverts_all b.1, (hallow_iff b.1).mpr b.2⟩
        have ha_c : a.1 ∈ comp := of_decide_eq_true (List.all_eq_true.mp hc a.1 ha_rem)
        have hb_c : b.1 ∈ comp := of_decide_eq_true (List.all_eq_true.mp hc b.1 hb_rem)
        obtain ⟨_, hra⟩ := (hcomp_iff a.1).mp ha_c
        obtain ⟨_, hrb⟩ := (hcomp_iff b.1).mp hb_c
        exact hra.symm.trans hrb
      · intro hconn
        refine List.all_eq_true.mpr fun u hu ↦ decide_eq_true ?_
        have hu_f : u ∈ verts.filter allowed := hrem.symm ▸ hu
        have hu_not : u ∉ forbiddenVerts G leafChars c :=
          (hallow_iff u).mp (List.mem_filter.mp hu_f).2
        exact (hcomp_iff u).mpr ⟨hu_not, hconn.preconnected ⟨u₀, hu₀_not⟩ ⟨u, hu_not⟩⟩
    by_cases hnc : (!isConn) = true
    · rw [ite_eq_left hnc]
      have hnot_conn : ¬ isWeaklyConnected H := by
        intro hconn
        have hc := hisConn_iff.mpr hconn
        rw [hc] at hnc
        cases hnc
      refine ⟨?_, fun _ h ↦ by cases h⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨v, hconn, _⟩
      exact hnot_conn hconn
    · rw [ite_eq_right hnc]
      have hc_true : isConn = true := by
        cases h : isConn
        · rw [h] at hnc
          cases hnc rfl
        · rfl
      have hconn_H : isWeaklyConnected H := hisConn_iff.mp hc_true
      set remLeaves := (u₀ :: tail).filter isLeaf
      set sources := (u₀ :: tail).filter fun u ↦ (digIn u).all fun p ↦ !allowed p
      have hremL_iff : ∀ w : V, w ∈ remLeaves ↔
          w ∈ networkLeaves G.digraph ∧ w ∉ forbiddenVerts G leafChars c := by
        intro w
        rw [List.mem_filter, ← hrem, List.mem_filter, hisLeaf_iff, hallow_iff]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨hverts_all w, h1⟩, h2⟩⟩
      have hsrc_iff : ∀ v : V, v ∈ sources ↔
          ∃ hv : v ∉ forbiddenVerts G leafChars c, H.IsSource ⟨v, hv⟩ := by
        intro v
        rw [List.mem_filter, ← hrem, List.mem_filter, hallow_iff]
        constructor
        · rintro ⟨⟨_, hv⟩, hall_in⟩
          refine ⟨hv, fun p hp ↦ ?_⟩
          rw [Digraph.induce_adj] at hp
          have hpin : p.1 ∈ digIn v := (hdigIn_iff v p.1).mpr hp
          have hnot_p := List.all_eq_true.mp hall_in p.1 hpin
          have hp_true : allowed p.1 = true := (hallow_iff p.1).mpr p.2
          rw [hp_true] at hnot_p
          cases hnot_p
        · rintro ⟨hv, hsrc⟩
          refine ⟨⟨hverts_all v, hv⟩, List.all_eq_true.mpr fun p hpin ↦ ?_⟩
          cases hp_all : allowed p
          · rfl
          · exfalso
            have hp_not : p ∉ forbiddenVerts G leafChars c := (hallow_iff p).mp hp_all
            have hadj_H : H.Adj ⟨p, hp_not⟩ ⟨v, hv⟩ := by
              rw [Digraph.induce_adj]
              exact (hdigIn_iff v p).mp hpin
            exact hsrc ⟨p, hp_not⟩ hadj_H
      set st_Fc := (reachBfs supIn (fun _ ↦ true) n negLeaves).2
      obtain ⟨horig_some, horig_val⟩ := findOriginExec_spec digOut allowed n remLeaves sources
        (n + st_Fc + n + (reachBfs (fun u ↦ digOut u ++ digIn u) allowed n [u₀]).2 +
          (u₀ :: tail).length + 1 + 4 * (u₀ :: tail).length)
      refine ⟨?_, ?_⟩
      · rw [horig_some]
        constructor
        · rintro ⟨v, hv_src, hv_cov⟩
          obtain ⟨hv, hsrc⟩ := (hsrc_iff v).mp hv_src
          refine ⟨v, hconn_H, hv, hsrc, fun w hw_leaf hw_not ↦ ?_⟩
          have hw_rem : w ∈ remLeaves := (hremL_iff w).mpr ⟨hw_leaf, hw_not⟩
          obtain ⟨_, hpath⟩ := (hdir_iff v w hv).mp (hv_cov w hw_rem)
          exact hpath
        · rintro ⟨v, _, hv, hsrc, hreach⟩
          refine ⟨v, (hsrc_iff v).mpr ⟨hv, hsrc⟩, fun w hw_rem ↦ ?_⟩
          obtain ⟨hw_leaf, hw_not⟩ := (hremL_iff w).mp hw_rem
          exact (hdir_iff v w hv).mpr ⟨hw_not, hreach w hw_leaf hw_not⟩
      · intro Rv hRv
        obtain ⟨v, hv_src, rfl, hv_cov⟩ := horig_val Rv hRv
        obtain ⟨hv, hsrc⟩ := (hsrc_iff v).mp hv_src
        refine ⟨v, hv, ⟨hconn_H, hv, hsrc, fun w hw_leaf hw_not ↦ ?_⟩, fun u ↦ hdir_iff v u hv⟩
        have hw_rem : w ∈ remLeaves := (hremL_iff w).mpr ⟨hw_leaf, hw_not⟩
        obtain ⟨_, hpath⟩ := (hdir_iff v w hv).mp (hv_cov w hw_rem)
        exact hpath

private lemma findLabelingLoop_invariant [DecidableEq V] [DecidableEq C]
    (G : TreeBasedNetwork V) (leafChars : V → Finset C)
    (verts : List V) (hverts_nd : verts.Nodup) (hverts_all : ∀ v : V, v ∈ verts)
    (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (hsupIn_iff : ∀ u p : V, p ∈ supIn u ↔ G.support.Adj p u)
    (hdigIn_iff : ∀ u p : V, p ∈ digIn u ↔ G.digraph.Adj p u)
    (hdigOut_iff : ∀ u w : V, w ∈ digOut u ↔ G.digraph.Adj u w)
    (hisLeaf_iff : ∀ v : V, isLeaf v = true ↔ v ∈ networkLeaves G.digraph) :
    ∀ (cs : List C) (cur : V → Finset C) (steps : ℕ),
      cs.Nodup →
      ((findLabelingLoop verts supIn digIn digOut isLeaf leafChars cs cur steps).1.isSome ↔
        ∀ c ∈ cs, ∃ v : V, ValidCharacterOrigin G leafChars c v) ∧
      (∀ l : V → Finset C,
        (findLabelingLoop verts supIn digIn digOut isLeaf leafChars cs cur steps).1 = some l →
        (∀ c ∉ cs, ∀ u : V, c ∈ l u ↔ c ∈ cur u) ∧
        (∀ c ∈ cs, ∃ (v : V) (hv : v ∉ forbiddenVerts G leafChars c),
          ValidCharacterOrigin G leafChars c v ∧
          ∀ u : V, c ∈ l u ↔
            (c ∉ cs ∧ c ∈ cur u) ∨
            ((u ∉ forbiddenVerts G leafChars c ∧
              ∃ hu : u ∉ forbiddenVerts G leafChars c,
                ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj
                  ⟨v, hv⟩ ⟨u, hu⟩) ∨
             (c ∈ cur u ∧
              ¬ (∃ hu : u ∉ forbiddenVerts G leafChars c,
                ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj
                  ⟨v, hv⟩ ⟨u, hu⟩))))) := by
  intro cs
  induction cs with
  | nil =>
    intro cur steps _
    dsimp only [findLabelingLoop]
    refine ⟨by simp, fun l hl ↦ ?_⟩
    cases hl
    exact ⟨fun _ _ _ ↦ Iff.rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons c cs ih =>
    intro cur steps hnd
    dsimp only [findLabelingLoop]
    obtain ⟨hpc_some, hpc_val⟩ := processCharExec_correct G leafChars verts hverts_nd hverts_all
      supIn digIn digOut isLeaf hsupIn_iff hdigIn_iff hdigOut_iff hisLeaf_iff c
    have hc_not_cs : c ∉ cs := (List.nodup_cons.mp hnd).1
    have hcs_nd : cs.Nodup := (List.nodup_cons.mp hnd).2
    cases hopt : (processCharExec verts supIn digIn digOut isLeaf leafChars c).1 with
    | none =>
      dsimp only
      refine ⟨?_, fun _ h ↦ by cases h⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, List.mem_cons]
      intro hall
      have h1 : (processCharExec verts supIn digIn digOut isLeaf leafChars c).1.isSome :=
        hpc_some.mpr (hall c (Or.inl rfl))
      rw [hopt] at h1
      cases h1
    | some Rv =>
      dsimp only
      obtain ⟨v₀, hv₀, hv₀_orig, hRv_iff⟩ := hpc_val Rv hopt
      set cur' : V → Finset C := fun u ↦ if u ∈ Rv then insert c (cur u) else cur u
      set st_c := (processCharExec verts supIn digIn digOut isLeaf leafChars c).2
      obtain ⟨ih_some, ih_val⟩ := ih cur' (steps + st_c + verts.length) hcs_nd
      refine ⟨?_, ?_⟩
      · rw [ih_some]
        simp only [List.mem_cons]
        exact ⟨fun hall d hd ↦ hd.elim (fun hdc ↦ hdc ▸ ⟨v₀, hv₀_orig⟩) (hall d),
          fun hall d hd ↦ hall d (Or.inr hd)⟩
      · intro l hl
        obtain ⟨hnot_cs, hin_cs⟩ := ih_val l hl
        refine ⟨?_, ?_⟩
        · intro d hd_not u
          have hd_ne_c : d ≠ c := fun h ↦ hd_not (h ▸ List.mem_cons_self ..)
          have hd_not_cs' : d ∉ cs := fun h ↦ hd_not (List.mem_cons_of_mem _ h)
          rw [hnot_cs d hd_not_cs' u]
          dsimp only [cur']
          split_ifs
          · simp [hd_ne_c]
          · rfl
        · intro d hd_in
          rcases List.mem_cons.mp hd_in with hdc | hd_cs
          · subst hdc
            refine ⟨v₀, hv₀, hv₀_orig, fun u ↦ ?_⟩
            rw [hnot_cs d hc_not_cs u]
            dsimp only [cur']
            by_cases hu_Rv : u ∈ Rv
            · rw [ite_eq_left hu_Rv]
              obtain ⟨hu_not, hpath⟩ := (hRv_iff u).mp hu_Rv
              simp only [Finset.mem_insert_self, true_iff]
              exact Or.inr (Or.inl ⟨hu_not, hu_not, hpath⟩)
            · rw [ite_eq_right hu_Rv]
              have hnot_path : ¬ ∃ hu : u ∉ forbiddenVerts G leafChars d,
                  ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars d)ᶜ).Adj
                    ⟨v₀, hv₀⟩ ⟨u, hu⟩ := fun h ↦ hu_Rv ((hRv_iff u).mpr h)
              simp only [List.mem_cons_self, not_true_eq_false, false_and, false_or]
              constructor
              · intro hcu
                exact Or.inr ⟨hcu, hnot_path⟩
              · rintro (⟨_, hp⟩ | ⟨hcu, _⟩)
                · exact (hnot_path hp).elim
                · exact hcu
          · obtain ⟨vd, hvd, hvd_orig, hd_iff⟩ := hin_cs d hd_cs
            have hd_ne_c : d ≠ c := fun h ↦ hc_not_cs (h ▸ hd_cs)
            refine ⟨vd, hvd, hvd_orig, fun u ↦ ?_⟩
            rw [hd_iff u]
            have hcur'_iff : d ∈ cur' u ↔ d ∈ cur u := by
              dsimp only [cur']
              split_ifs
              · simp [hd_ne_c]
              · rfl
            simp only [hd_cs, List.mem_cons_of_mem c hd_cs, not_true_eq_false, false_and,
              false_or, hcur'_iff]

/-- Theorem 5, soundness of executable Algorithm 1: whenever
`findLabelingExec` returns `some l` on a valid adjacency representation of `G`, `l` explains
`leafChars` on `G`. -/
theorem findLabelingExec_spec [DecidableEq V] [DecidableEq C]
    (G : TreeBasedNetwork V) (leafChars : V → Finset C)
    (verts : List V) (hverts_nd : verts.Nodup) (hverts_all : ∀ v : V, v ∈ verts)
    (chars : List C) (hchars_nd : chars.Nodup) (hchars_all : ∀ c : C, c ∈ chars)
    (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (hsupIn_iff : ∀ u p : V, p ∈ supIn u ↔ G.support.Adj p u)
    (hdigIn_iff : ∀ u p : V, p ∈ digIn u ↔ G.digraph.Adj p u)
    (hdigOut_iff : ∀ u w : V, w ∈ digOut u ↔ G.digraph.Adj u w)
    (hisLeaf_iff : ∀ v : V, isLeaf v = true ↔ v ∈ networkLeaves G.digraph)
    {l : CharLabeling V C}
    (hl : (findLabelingExec verts chars supIn digIn digOut isLeaf leafChars).1 = some l) :
    Explains G leafChars l := by
  obtain ⟨_, hval⟩ := findLabelingLoop_invariant G leafChars verts hverts_nd hverts_all
    supIn digIn digOut isLeaf hsupIn_iff hdigIn_iff hdigOut_iff hisLeaf_iff
    chars (fun v ↦ if isLeaf v then leafChars v else ∅) verts.length hchars_nd
  obtain ⟨_, hin⟩ := hval l hl
  have hchar_spec : ∀ c : C, ∃ (v : V) (hv : v ∉ forbiddenVerts G leafChars c),
      ValidCharacterOrigin G leafChars c v ∧
      ∀ u : V, c ∈ l u ↔
        ∃ hu : u ∉ forbiddenVerts G leafChars c,
          ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj ⟨v, hv⟩ ⟨u, hu⟩ := by
    intro c
    obtain ⟨v, hv, horig, hiff⟩ := hin c (hchars_all c)
    refine ⟨v, hv, horig, fun u ↦ ?_⟩
    rw [hiff u]
    simp only [hchars_all c, not_true_eq_false, false_and, false_or]
    constructor
    · rintro (⟨_, hp⟩ | ⟨hinit, _⟩)
      · exact hp
      · by_cases hleaf : isLeaf u = true
        · rw [ite_eq_left hleaf] at hinit
          have hu_leaf : u ∈ networkLeaves G.digraph := (hisLeaf_iff u).mp hleaf
          have hu_not : u ∉ forbiddenVerts G leafChars c := by
            rw [leaf_mem_forbiddenVerts_iff hu_leaf]
            exact not_not.mpr hinit
          exact ⟨hu_not, horig.2.choose_spec.2 u hu_leaf hu_not⟩
        · rw [ite_eq_right hleaf] at hinit
          exact (Finset.notMem_empty c hinit).elim
    · rintro ⟨hu_not, hp'⟩
      exact Or.inl ⟨hu_not, hu_not, hp'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w hw_leaf
    ext c
    obtain ⟨v, hv, horig, hiff⟩ := hchar_spec c
    rw [hiff w]
    constructor
    · rintro ⟨hw_not, _⟩
      by_contra hnc
      exact hw_not ((leaf_mem_forbiddenVerts_iff hw_leaf).mpr hnc)
    · intro hcw
      have hw_not : w ∉ forbiddenVerts G leafChars c := by
        rw [leaf_mem_forbiddenVerts_iff hw_leaf]
        exact not_not.mpr hcw
      exact ⟨hw_not, horig.2.choose_spec.2 w hw_leaf hw_not⟩
  · intro u w huw c hcu
    obtain ⟨v, hv, _, hiff⟩ := hchar_spec c
    rw [hiff u] at hcu
    rw [hiff w]
    obtain ⟨hu_not, hpath⟩ := hcu
    have hw_not := not_mem_forbiddenVerts_of_support_adj hu_not huw
    refine ⟨hw_not, hpath.tail ?_⟩
    rw [Digraph.induce_adj]
    exact Or.inl huw
  · intro c
    obtain ⟨v, hv, _, hiff⟩ := hchar_spec c
    have hv_mem : v ∈ charVerts l c := by
      rw [mem_charVerts_iff, hiff v]
      exact ⟨hv, ReflTransGen.refl⟩
    refine ⟨v, ⟨hv_mem, fun u hu ↦ ?_⟩, ?_⟩
    · rw [mem_charVerts_iff, hiff u] at hu
      obtain ⟨hu_not, hpath⟩ := hu
      have hlift : ∀ y : {z : V // z ∉ forbiddenVerts G leafChars c},
          ReflTransGen (G.digraph.induce (forbiddenVerts G leafChars c)ᶜ).Adj ⟨v, hv⟩ y →
          ∃ hy : y.1 ∈ charVerts l c,
            ReflTransGen (G.digraph.induce (charVerts l c)).Adj ⟨v, hv_mem⟩ ⟨y.1, hy⟩ := by
        intro y hvy
        induction hvy with
        | refl => exact ⟨hv_mem, ReflTransGen.refl⟩
        | @tail a b hva hab ih =>
          obtain ⟨ha, hva'⟩ := ih
          have hb : b.1 ∈ charVerts l c := by
            rw [mem_charVerts_iff, hiff b.1]
            exact ⟨b.2, hva.tail hab⟩
          refine ⟨hb, hva'.tail ?_⟩
          rw [Digraph.induce_adj] at hab ⊢
          exact hab
      exact (hlift ⟨u, hu_not⟩ hpath).2
    · rintro r' ⟨hr'_mem, hr'_reach⟩
      have h1 : ReflTransGen G.digraph.Adj v r' := by
        rw [mem_charVerts_iff, hiff r'] at hr'_mem
        obtain ⟨_, hp⟩ := hr'_mem
        exact forget_induced_reflTransGen' hp
      have h2 : ReflTransGen G.digraph.Adj r' v :=
        forget_induced_reflTransGen' (hr'_reach v hv_mem)
      exact G.isBinaryNetwork_digraph.isAcyclic.eq_of_reflTransGen h2 h1

/-- Theorem 5, completeness of executable Algorithm 1: `findLabelingExec`
returns `some l` if and only if `(G, leafChars)` is a perfect transfer network. -/
theorem findLabelingExec_isSome_iff [DecidableEq V] [DecidableEq C]
    (G : TreeBasedNetwork V) (leafChars : V → Finset C)
    (verts : List V) (hverts_nd : verts.Nodup) (hverts_all : ∀ v : V, v ∈ verts)
    (chars : List C) (hchars_nd : chars.Nodup) (hchars_all : ∀ c : C, c ∈ chars)
    (supIn digIn digOut : V → List V) (isLeaf : V → Bool)
    (hsupIn_iff : ∀ u p : V, p ∈ supIn u ↔ G.support.Adj p u)
    (hdigIn_iff : ∀ u p : V, p ∈ digIn u ↔ G.digraph.Adj p u)
    (hdigOut_iff : ∀ u w : V, w ∈ digOut u ↔ G.digraph.Adj u w)
    (hisLeaf_iff : ∀ v : V, isLeaf v = true ↔ v ∈ networkLeaves G.digraph) :
    (findLabelingExec verts chars supIn digIn digOut isLeaf leafChars).1.isSome ↔
      IsPTN G leafChars := by
  obtain ⟨hsome, _⟩ := findLabelingLoop_invariant G leafChars verts hverts_nd hverts_all
    supIn digIn digOut isLeaf hsupIn_iff hdigIn_iff hdigOut_iff hisLeaf_iff
    chars (fun v ↦ if isLeaf v then leafChars v else ∅) verts.length hchars_nd
  dsimp only [findLabelingExec]
  rw [hsome, isPTN_iff_exists_origin_in_minus_forbidden]
  constructor
  · intro hall c
    exact (exists_validCharacterOrigin_iff G leafChars c).mp (hall c (hchars_all c))
  · intro hall c _
    exact (exists_validCharacterOrigin_iff G leafChars c).mpr (hall c)

/-- Canonical execution of `findLabelingExec` directly on a `TreeBasedNetwork V` and leaf
character map `leafChars`, returning `(optLabeling, primitiveSteps)`. -/
noncomputable def findLabelingRun [Fintype C] (G : TreeBasedNetwork V)
    (leafChars : V → Finset C) : Option (CharLabeling V C) × ℕ := by
  classical
  exact findLabelingExec
    (Finset.univ : Finset V).toList
    (Finset.univ : Finset C).toList
    (fun u ↦ (G.support.inNeighborSet u).toFinset.toList)
    (fun u ↦ (G.digraph.inNeighborSet u).toFinset.toList)
    (fun u ↦ (G.digraph.outNeighborSet u).toFinset.toList)
    (fun v ↦ decide (v ∈ networkLeaves G.digraph))
    leafChars

/-- Theorem 5, soundness for `findLabelingRun`. -/
theorem findLabelingRun_spec [Fintype C] {G : TreeBasedNetwork V} {leafChars : V → Finset C}
    {l : CharLabeling V C} (h : (findLabelingRun G leafChars).1 = some l) :
    Explains G leafChars l := by
  classical
  dsimp only [findLabelingRun] at h
  exact findLabelingExec_spec G leafChars
    (Finset.univ : Finset V).toList (Finset.nodup_toList _) (by simp)
    (Finset.univ : Finset C).toList (Finset.nodup_toList _) (by simp)
    (fun u ↦ (G.support.inNeighborSet u).toFinset.toList)
    (fun u ↦ (G.digraph.inNeighborSet u).toFinset.toList)
    (fun u ↦ (G.digraph.outNeighborSet u).toFinset.toList)
    (fun v ↦ decide (v ∈ networkLeaves G.digraph))
    (by
      intro u p
      simp)
    (by
      intro u p
      simp)
    (by
      intro u w
      simp)
    (by
      intro v
      simp)
    h

/-- Theorem 5, completeness for `findLabelingRun`. -/
theorem findLabelingRun_isSome_iff [Fintype C] (G : TreeBasedNetwork V)
    (leafChars : V → Finset C) :
    (findLabelingRun G leafChars).1.isSome ↔ IsPTN G leafChars := by
  classical
  dsimp only [findLabelingRun]
  exact findLabelingExec_isSome_iff G leafChars
    (Finset.univ : Finset V).toList (Finset.nodup_toList _) (by simp)
    (Finset.univ : Finset C).toList (Finset.nodup_toList _) (by simp)
    (fun u ↦ (G.support.inNeighborSet u).toFinset.toList)
    (fun u ↦ (G.digraph.inNeighborSet u).toFinset.toList)
    (fun u ↦ (G.digraph.outNeighborSet u).toFinset.toList)
    (fun v ↦ decide (v ∈ networkLeaves G.digraph))
    (by
      intro u p
      simp)
    (by
      intro u p
      simp)
    (by
      intro u w
      simp)
    (by
      intro v
      simp)

/-- Theorem 5, quadratic operation bound for `findLabelingRun`: on any
tree-based network `G`, `findLabelingRun G leafChars` executes at most
`|V(G)| + 37 * |𝒞| * |V(G)|²` primitive operations (hence `O(|𝒞| |V(G)|²)`). -/
theorem findLabelingRun_steps_le [Fintype C] (G : TreeBasedNetwork V)
    (leafChars : V → Finset C) :
    (findLabelingRun G leafChars).2 ≤
      Fintype.card V + 37 * Fintype.card C * Fintype.card V ^ 2 := by
  classical
  dsimp only [findLabelingRun]
  have hne : 1 ≤ (Finset.univ : Finset V).toList.length := by
    rw [Finset.length_toList, Finset.card_univ]
    exact Fintype.card_pos_iff.mpr ⟨networkRoot G.isBinaryNetwork_digraph⟩
  have hsupIn : ∀ u : V, ((G.support.inNeighborSet u).toFinset.toList).length ≤ 1 := by
    intro u
    rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card', ← Digraph.inDegree_def]
    exact G.isRootedTree_support.isRootedForest.inDegree_le_one u
  have hdig_deg : ∀ u : V, G.digraph.inDegree u ≤ 2 ∧ G.digraph.outDegree u ≤ 2 := by
    intro u
    change (G.support ⊔ G.transfer).inDegree u ≤ 2 ∧ (G.support ⊔ G.transfer).outDegree u ≤ 2
    rcases G.isBinaryNetwork_digraph.2 with hcard | ⟨_, hdeg⟩
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
      have hin0 : (G.support ⊔ G.transfer).inDegree u = 0 :=
        Digraph.isSource_iff_inDegree_eq_zero.mp
          fun x hx ↦ G.isBinaryNetwork_digraph.1.isLoopless u (Subsingleton.elim x u ▸ hx)
      have hout0 : (G.support ⊔ G.transfer).outDegree u = 0 :=
        Digraph.isSink_iff_outDegree_eq_zero.mp
          fun x hx ↦ G.isBinaryNetwork_digraph.1.isLoopless u (Subsingleton.elim x u ▸ hx)
      omega
    · rcases hdeg u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
      · omega
      · omega
      · omega
  have hdigIn : ∀ u : V, ((G.digraph.inNeighborSet u).toFinset.toList).length ≤ 2 := by
    intro u
    rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card', ← Digraph.inDegree_def]
    exact (hdig_deg u).1
  have hdigOut : ∀ u : V, ((G.digraph.outNeighborSet u).toFinset.toList).length ≤ 2 := by
    intro u
    rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card', ← Digraph.outDegree_def]
    exact (hdig_deg u).2
  have hbound := findLabelingExec_steps_le
    (Finset.univ : Finset V).toList
    (Finset.univ : Finset C).toList
    (fun u ↦ (G.support.inNeighborSet u).toFinset.toList)
    (fun u ↦ (G.digraph.inNeighborSet u).toFinset.toList)
    (fun u ↦ (G.digraph.outNeighborSet u).toFinset.toList)
    (fun v ↦ decide (v ∈ networkLeaves G.digraph))
    leafChars hsupIn hdigIn hdigOut hne
  simpa [Finset.length_toList, Finset.card_univ] using hbound


end ExecutableRecognition

end Papers.arxiv_2312_02962
