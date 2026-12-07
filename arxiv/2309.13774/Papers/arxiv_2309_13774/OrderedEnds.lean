module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v4),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.GuardedCoS2
public import Papers.arxiv_2309_13774.CoS2ThreeEval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Guarded CoS-2 DAG for Ordered Interaction Endpoints

Formalizes the partially nonsymmetrised CoS-2 summation (`main.tex:124-126`,
`Fig_FLOP_orderedV.pdf`) restricting walks so that interaction endpoint `i` precedes `i + n` for
each `i ∈ {0, ..., n - 1}`, yielding `O(n^2 3^n)` reachable nodes and `O(n^3 3^n)` directed edges
under standard Lean axioms, together with the `(ℤ/2)^(n - 1)` orbit bijection and the `n = 1, 2`
counterexamples showing `2^(n - 1)` symmetry reduction rather than `2^n` (`main.tex:47, 126`).

## Source correspondence

- `main.tex` (Section II.E, lines 47, 124-126)
- `Fig_FLOP_orderedV.pdf`

## Formalization Notes

- `main.tex:47, 126`: Pinning vertex `0` reduces the `2^n` endpoint-exchange symmetry only by
  `2^(n - 1)` (`orderedEnds_orbit_equiv`), leaving `2` reps at `n = 1`
  (`orderedEnds_n1_card_eq_two`) and `10` reps at `n = 2` (`orderedEnds_n2_card_eq_ten`,
  `orderedEnds_n2_same_base_orbit_counterexample`).
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Part 1: Guarded CoS-2 DAG for ordered interaction endpoints (`main.tex:126`) -/

/-- Guard condition for CoS-2 with ordered interaction endpoints (`main.tex:126`): a vertex `v`
may be added when either `v < n` or its lower interaction partner `v - n` is already in `V`. -/
def orderedEndsGuard (n : ℕ) (V : Finset (Fin (2 * n))) (v : Fin (2 * n)) : Prop :=
  v.val < n ∨ ⟨v.val - n, by omega⟩ ∈ V

@[simp]
theorem orderedEndsGuard_iff (n : ℕ) (V : Finset (Fin (2 * n))) (v : Fin (2 * n)) :
    orderedEndsGuard n V v ↔ v.val < n ∨ ⟨v.val - n, by omega⟩ ∈ V := by rfl

instance instDecidableOrderedEndsGuard (n : ℕ) (V : Finset (Fin (2 * n)))
    (v : Fin (2 * n)) : Decidable (orderedEndsGuard n V v) :=
  inferInstanceAs (Decidable (v.val < n ∨ ⟨v.val - n, by omega⟩ ∈ V))

/-- Guarded CoS-2 layered DAG for connected diagrams with ordered interaction endpoints
(`main.tex:126`, `Fig_FLOP_orderedV.pdf`). -/
def cos2OrderedEndsGraph (n N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : LayeredDAG (2 * n) (CoS2Node n) R :=
  guardedCoS2Graph n (canonicalPairing n) (orderedEndsGuard n) N g

theorem cos2OrderedEndsGraph_def (n N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    cos2OrderedEndsGraph n N g =
      guardedCoS2Graph n (canonicalPairing n) (orderedEndsGuard n) N g := by rfl

/-- Exact evaluation of `cos2OrderedEndsGraph`: equals the signed, loop-weighted sum over all
connected permutations whose canonical CoS-2 walk visits `i` before `i + n`. -/
theorem cos2OrderedEndsGraph_eval_eq_sum (n : ℕ)
    [DecidablePred (IsConnectedPerm (canonicalPairing n))] [DecidablePred (OrderedEndsP n)]
    (N : ℕ) {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (cos2OrderedEndsGraph n N g).totalVal =
      ∑ σ ∈ Finset.univ.filter
        (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedEndsP n σ),
        (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ := by
  rw [cos2OrderedEndsGraph_def]
  refine guardedCoS2Graph_eval_eq_sum n (orderedEndsGuard n) (PrefixOrderedEnds n)
    ((prefixOrderedEnds_iff n []).mpr fun j hj ↦ by simp at hj)
    (fun hn v₀ hv₀ ↦ (prefixOrderedEnds_iff n [v₀]).mpr fun j hj hge ↦ by
      simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj hv₀; simp at hge; omega)
    (fun l v' _ ↦ by
      rw [prefixOrderedEnds_append_singleton, orderedEndsGuard_iff])
    (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedEndsP n σ)
    (fun σ ↦ by rw [orderedEndsP_iff]) N g

/-! ### Part 2: Reachability and `O(n^2 3^n)` node / `O(n^3 3^n)` edge bounds -/

/-- Reachability invariant for `cos2OrderedEndsGraph`: every reachable state `s` at level
`l < 2 * n` satisfies `s.visited.card = l + 1`, `s.head ∈ s.visited`, and contains `i` whenever
it contains `i + n`. -/
theorem isGuardedCoS2Reachable_orderedEnds_inv {n : ℕ} :
    ∀ {l : ℕ} {s : CoS2State n},
      IsGuardedCoS2Reachable (canonicalPairing n) (orderedEndsGuard n) l s →
        l < 2 * n ∧ s.visited.card = l + 1 ∧ s.head ∈ s.visited ∧
          ∀ i : Fin n, ⟨i.val + n, by omega⟩ ∈ s.visited → ⟨i.val, by omega⟩ ∈ s.visited
  | 0, s, h => by
    obtain ⟨hn, rfl⟩ := (isGuardedCoS2Reachable_zero _ _ s).mp h
    refine ⟨by omega, by simp, by simp, fun i hi ↦ ?_⟩
    simp only [Finset.mem_singleton, Fin.ext_iff] at hi; omega
  | l + 1, s', h => by
    obtain ⟨hlt, hcard, hhead, _⟩ := isGuardedCoS2Reachable_inv h
    obtain ⟨_, s, hs, b, v, hstep⟩ := (isGuardedCoS2Reachable_succ _ _ l s').mp h
    obtain ⟨_, _, _, hinv⟩ := isGuardedCoS2Reachable_orderedEnds_inv hs
    obtain ⟨hgd, hcs⟩ := (guardedCoS2Step_eq_some_iff _ _ s b v s').mp hstep
    have hvis : s'.visited = insert v s.visited := by
      cases b
      · rw [((cos2Step_false_eq_some_iff _ s v s').mp hcs).2.2]
      · rw [((cos2Step_true_eq_some_iff _ s v s').mp hcs).2.2]
    refine ⟨hlt, hcard, hhead, fun i hi ↦ ?_⟩
    rw [hvis, Finset.mem_insert] at hi ⊢
    rcases hi with heq | hi
    · right
      have hv_val : v.val = i.val + n := by simpa using (congrArg Fin.val heq).symm
      have hv_ge : ¬ v.val < n := by omega
      have hsub : (⟨v.val - n, by omega⟩ : Fin (2 * n)) = ⟨i.val, by omega⟩ :=
        Fin.ext (by simp [hv_val])
      rw [orderedEndsGuard_iff] at hgd
      exact hsub ▸ hgd.resolve_left hv_ge
    · exact Or.inr (hinv i hi)

private def orderedEndsPairSet (n : ℕ) : Finset (Finset (Fin (2 * n)) × Fin (2 * n)) :=
  Finset.univ.filter fun p ↦
    ∀ i : Fin n, ⟨i.val + n, by omega⟩ ∈ p.1 → ⟨i.val, by omega⟩ ∈ p.1

private lemma card_orderedEndsPairSet_le (n : ℕ) :
    (orderedEndsPairSet n).card ≤ 2 * n * 3 ^ n := by
  let enc : Finset (Fin (2 * n)) × Fin (2 * n) → (Fin n → Fin 3) × Fin (2 * n) := fun p ↦
    (fun i ↦ if ⟨i.val + n, by omega⟩ ∈ p.1 then 2
      else if ⟨i.val, by omega⟩ ∈ p.1 then 1 else 0, p.2)
  have hinj : Set.InjOn enc (orderedEndsPairSet n) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, orderedEndsPairSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp₁ hp₂
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    refine Prod.ext (Finset.ext fun x ↦ ?_) hsnd
    by_cases hx : x.val < n
    · let i : Fin n := ⟨x.val, hx⟩
      have hfx := congrFun hfst i
      dsimp only [enc] at hfx
      have hmem_iff : ∀ p : Finset (Fin (2 * n)) × Fin (2 * n),
          (∀ j : Fin n, ⟨j.val + n, by omega⟩ ∈ p.1 → ⟨j.val, by omega⟩ ∈ p.1) →
          (⟨i.val, by omega⟩ ∈ p.1 ↔
            (if ⟨i.val + n, by omega⟩ ∈ p.1 then (2 : Fin 3)
              else if ⟨i.val, by omega⟩ ∈ p.1 then 1 else 0) ≠ 0) := fun p hp ↦ by
        by_cases h2 : ⟨i.val + n, by omega⟩ ∈ p.1
        · simp [h2, hp i h2]
        · by_cases h1 : ⟨i.val, by omega⟩ ∈ p.1 <;> simp [h2, h1]
      have hx_eq : x = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hx_eq, hmem_iff p₁ hp₁, hmem_iff p₂ hp₂, hfx]
    · let i : Fin n := ⟨x.val - n, by omega⟩
      have hfx := congrFun hfst i
      dsimp only [enc] at hfx
      have hmem_iff : ∀ p : Finset (Fin (2 * n)) × Fin (2 * n),
          ⟨i.val + n, by omega⟩ ∈ p.1 ↔
            (if ⟨i.val + n, by omega⟩ ∈ p.1 then (2 : Fin 3)
              else if ⟨i.val, by omega⟩ ∈ p.1 then 1 else 0) = 2 := fun p ↦ by
        by_cases h2 : ⟨i.val + n, by omega⟩ ∈ p.1
        · simp [h2]
        · by_cases h1 : ⟨i.val, by omega⟩ ∈ p.1 <;> simp [h2, h1]
      have hx_eq : x = ⟨i.val + n, by omega⟩ := Fin.ext (by simp [i]; omega)
      rw [hx_eq, hmem_iff p₁, hmem_iff p₂, hfx]
  have hle : (orderedEndsPairSet n).card ≤
      (Finset.univ : Finset ((Fin n → Fin 3) × Fin (2 * n))).card :=
    Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    mul_comm] using hle

/-- Total reachable `(level, state)` pairs across all `2 * n` levels of `cos2OrderedEndsGraph`
is at most `4 * n ^ 2 * 3 ^ n` (`O(n^2 3^n)`). -/
theorem cos2OrderedEnds_reachable_nodes_le (n : ℕ) :
    (Finset.univ.filter (fun p : Fin (2 * n) × CoS2State n ↦
      IsGuardedCoS2Reachable (canonicalPairing n) (orderedEndsGuard n) p.1.val p.2)).card ≤
      4 * n ^ 2 * 3 ^ n := by
  have hle := guardedCoS2_nodes_le
    (IsGuardedCoS2Reachable (canonicalPairing n) (orderedEndsGuard n))
    (orderedEndsPairSet n) fun l s hs ↦ by
      obtain ⟨hlt, hcard, _, hinv⟩ := isGuardedCoS2Reachable_orderedEnds_inv hs
      exact ⟨hlt, hcard, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv⟩⟩
  calc _ ≤ (orderedEndsPairSet n).card * (2 * n) := hle
    _ ≤ (2 * n * 3 ^ n) * (2 * n) := Nat.mul_le_mul_right _ (card_orderedEndsPairSet_le n)
    _ = 4 * n ^ 2 * 3 ^ n := by ring

/-- Total nonzero directed edges from reachable nodes across all `2 * n` levels of
`cos2OrderedEndsGraph` is at most `8 * n ^ 3 * 3 ^ n` (`O(n^3 3^n)`,
`main.tex:126`, `Fig_FLOP_orderedV.pdf`). -/
theorem cos2OrderedEnds_reachable_edges_le (n N : ℕ) {R : Type*} [CommRing R] [DecidableEq R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (Finset.univ.filter (fun e : Fin (2 * n) × CoS2Node n × CoS2Node n ↦
      (∃ s, e.2.1 = some s ∧
        IsGuardedCoS2Reachable (canonicalPairing n) (orderedEndsGuard n) e.1.val s) ∧
      (cos2OrderedEndsGraph n N g).weight e.1 e.2.1 e.2.2 ≠ 0)).card ≤
      8 * n ^ 3 * 3 ^ n := by
  have hle := guardedCoS2_edges_le (canonicalPairing n) (orderedEndsGuard n) N g
    (IsGuardedCoS2Reachable (canonicalPairing n) (orderedEndsGuard n))
    (orderedEndsPairSet n) fun l s hs ↦ by
      obtain ⟨hlt, hcard, hhead, hinv⟩ := isGuardedCoS2Reachable_orderedEnds_inv hs
      exact ⟨hlt, hcard, hhead, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv⟩⟩
  simp_rw [← cos2OrderedEndsGraph_def] at hle
  calc _ ≤ (orderedEndsPairSet n).card * (2 * n) * (2 * n) := hle
    _ ≤ (2 * n * 3 ^ n) * (2 * n) * (2 * n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_orderedEndsPairSet_le n))
    _ = 8 * n ^ 3 * 3 ^ n := by ring

/-! ### Part 3: `(ℤ/2)^(n - 1)` Orbit Bijection on `baseStabZeroHom n` -/

private lemma idxOf_map_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) :
    ∀ (l : List α) (x : α), (l.map f).idxOf (f x) = l.idxOf x
  | [], _ => rfl
  | y :: ys, x => by
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hfy : f y ≠ f x := hf.ne hyx
      simp [hyx, hfy, idxOf_map_injective hf ys x]

private lemma flatten_map_map_oe {α β : Type*} (f : α → β) :
    ∀ cs : List (List α), (cs.map (List.map f)).flatten = cs.flatten.map f
  | [] => rfl
  | _ :: cs => by
    simp only [List.map_cons, List.flatten_cons, List.map_append, flatten_map_map_oe f cs]

private lemma pairCount_eq_ite_nodup {n : ℕ} (P : Pairing n) (w : Fin (2 * n)) :
    ∀ {p : List (Fin (2 * n))}, p.Nodup →
      pairCount P p (pairIdx P w) =
        (if w ∈ p then 1 else 0) + (if P.bar w ∈ p then 1 else 0)
  | [], _ => by simp
  | v :: vs, hnd => by
    obtain ⟨hv, hvs⟩ := List.nodup_cons.mp hnd
    have ih := pairCount_eq_ite_nodup P w hvs
    rw [pairCount_cons, ih]
    have hne : w ≠ P.bar w := (P.no_fixed w).symm
    rcases eq_or_ne v w with rfl | hvw
    · simp [hv, hne.symm]
    · rcases eq_or_ne v (P.bar w) with rfl | hvb
      · simp [hv, hne]; omega
      · have hnp : pairIdx P v ≠ pairIdx P w := fun h ↦ by
          rcases (pairIdx_eq_pairIdx_iff P v w).mp h with h1 | h2
          · exact hvw h1
          · exact hvb h2
        simp [hnp, hvw.symm, hvb.symm]

private lemma cos2ThreeNextVert?_mem_spec {n : ℕ} {P : Pairing n} {p : List (Fin (2 * n))}
    (hnd : p.Nodup) {a : Fin (2 * n)} (ha : cos2ThreeNextVert? P p = some a) :
    a ∉ p ∧ P.bar a ∈ p ∧ ∀ w ∈ p, P.bar w ∉ p → (pairIdx P a).val ≤ (pairIdx P w).val := by
  obtain ⟨hnx, ha_eq⟩ := (cos2ThreeNextVert?_eq_some_iff P p a).mp ha
  obtain ⟨hc1, hmin⟩ := (nextPair?_eq_some_iff _ _).mp hnx
  set i := pairIdx P a
  set u₁ := (pairVerts P i).1
  set u₂ := (pairVerts P i).2
  have hu₁ : pairIdx P u₁ = i := pairIdx_pairVerts_fst P i
  have hu₂ : pairIdx P u₂ = i := pairIdx_pairVerts_snd P i
  have hbu₁ : P.bar u₁ = u₂ := by
    rcases (pairIdx_eq_pairIdx_iff P u₂ u₁).mp (hu₂.trans hu₁.symm) with h1 | h2
    · exact ((pairVerts_ne P i).symm h1).elim
    · exact h2.symm
  have hpc := pairCount_eq_ite_nodup P u₁ hnd
  rw [hu₁, hbu₁, hc1] at hpc
  have ha_not : a ∉ p := by
    rw [ha_eq]; by_cases h1 : u₁ ∈ p
    · simp only [h1, ↓reduceIte] at hpc ⊢; intro h2; simp [h2] at hpc
    · simp [h1]
  have hba_mem : P.bar a ∈ p := by
    obtain ⟨u, hu, hui⟩ := (one_le_pairCount_iff P p i).mp (by omega)
    rcases (pairIdx_eq_pairIdx_iff P u a).mp hui with rfl | rfl
    · exact (ha_not hu).elim
    · exact hu
  refine ⟨ha_not, hba_mem, fun w hw hbw ↦ ?_⟩
  have hpw : pairCount P p (pairIdx P w) = 1 := by
    rw [pairCount_eq_ite_nodup P w hnd]; simp [hw, hbw]
  exact hmin (pairIdx P w) hpw

private lemma orderedEnds_bridge {n : ℕ} (hn : 0 < n) {l : List (Fin (2 * n))}
    (hnd : l.Nodup) (f : Fin (n - 1) → Equiv.Perm Bool)
    (hf_spec : ∀ i : Fin n,
      let lo : Fin (2 * n) := ⟨i.val, by omega⟩
      let hi : Fin (2 * n) := ⟨i.val + n, by omega⟩
      let φ := hyperoctahedralVertAction n (baseStabZeroHom n f)
      (l.idxOf lo ≤ l.idxOf hi → φ lo = lo ∧ φ hi = hi) ∧
      (¬ l.idxOf lo ≤ l.idxOf hi → φ lo = hi ∧ φ hi = lo)) :
    ∀ p c ds, l = p ++ c ++ ds → p ≠ [] → ∀ hc : c ≠ [],
      cos2ThreeNextVert? (canonicalPairing n) p = some (c.head hc) →
      cos2NextHead? (canonicalPairing n)
          (p.map (hyperoctahedralVertAction n (baseStabZeroHom n f))).toFinset =
        some (hyperoctahedralVertAction n (baseStabZeroHom n f) (c.head hc)) := by
  intro p c ds hl_eq hp_ne hc hnh
  set φ := hyperoctahedralVertAction n (baseStabZeroHom n f)
  have hp_nd : p.Nodup := (List.nodup_append.mp (by rwa [hl_eq, List.append_assoc] at hnd)).1
  have hl_app : l = p ++ (c ++ ds) := by simpa [List.append_assoc] using hl_eq
  obtain ⟨ha_not, hba_mem, hmin⟩ := cos2ThreeNextVert?_mem_spec hp_nd hnh
  have hidx_lt : ∀ x ∈ p, (canonicalPairing n).bar x ∉ p →
      l.idxOf x < l.idxOf ((canonicalPairing n).bar x) := fun x hx hbx ↦ by
    rw [hl_app, List.idxOf_append, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      List.idxOf_append, ite_eq_right_iff.mpr fun h ↦ absurd h hbx]
    exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem hx) (Nat.le_add_left _ _)
  have hφ_of_first : ∀ x ∈ p, (canonicalPairing n).bar x ∉ p →
      φ x = ⟨(pairIdx (canonicalPairing n) x).val, by omega⟩ := fun x hx hbx ↦ by
    have hlt := hidx_lt x hx hbx
    let q := pairIdx (canonicalPairing n) x
    have hq_eq := pairIdx_canonicalPairing x
    have hspec := hf_spec q
    dsimp only at hspec
    rcases Nat.lt_or_ge x.val n with hxn | hxn
    · have hqx : q.val = x.val := by simp [q, hq_eq, hxn]
      have hx_eq : (⟨q.val, by omega⟩ : Fin (2 * n)) = x := Fin.ext hqx
      have hbx_eq : (⟨q.val + n, by omega⟩ : Fin (2 * n)) = (canonicalPairing n).bar x :=
        Fin.ext (by simp [hqx, canonicalPairing_bar_lt x hxn])
      rw [hx_eq, hbx_eq] at hspec
      rw [hx_eq]; exact (hspec.1 hlt.le).1
    · have hqx : q.val = x.val - n := by simp [q, hq_eq, Nat.not_lt.mpr hxn]
      have hbx_eq : (⟨q.val, by omega⟩ : Fin (2 * n)) = (canonicalPairing n).bar x :=
        Fin.ext (by simp [hqx, canonicalPairing_bar_ge x hxn])
      have hx_eq : (⟨q.val + n, by omega⟩ : Fin (2 * n)) = x := Fin.ext (by simp [hqx]; omega)
      rw [hbx_eq, hx_eq] at hspec
      have hnot_le : ¬ l.idxOf ((canonicalPairing n).bar x) ≤ l.idxOf x := by omega
      rw [hbx_eq]; exact (hspec.2 hnot_le).2
  have hφ_ba := hφ_of_first ((canonicalPairing n).bar (c.head hc)) hba_mem (by simpa using ha_not)
  have hbar_φ := hyperoctahedralVertAction_bar n (baseStabZeroHom n f)
  have hbar_c :
      (canonicalPairing n).bar (φ (c.head hc)) = φ ((canonicalPairing n).bar (c.head hc)) :=
    (hbar_φ (c.head hc)).symm
  refine (cos2NextHead?_eq_some_iff _ _ _).mpr ⟨?_, ?_, ?_⟩
  · rw [List.mem_toFinset, List.mem_map]
    rintro ⟨y, hy, hy_eq⟩; exact ha_not (φ.injective hy_eq ▸ hy)
  · exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨(canonicalPairing n).bar (c.head hc), hba_mem, hbar_c.symm⟩)
  · intro w' hw' hbw'
    rw [List.mem_toFinset, List.mem_map] at hw' hbw'
    obtain ⟨w, hw_mem, rfl⟩ := hw'
    have hbw_not : (canonicalPairing n).bar w ∉ p := fun h ↦ hbw' ⟨_, h, hbar_φ w⟩
    have hφ_w := hφ_of_first w hw_mem hbw_not
    rw [hbar_c, hφ_ba, hφ_w]
    change (pairIdx (canonicalPairing n) ((canonicalPairing n).bar (c.head hc))).val ≤
      (pairIdx (canonicalPairing n) w).val
    rw [pairIdx_bar]
    exact hmin w hw_mem hbw_not

private theorem orderedEnds_exists (n : ℕ) (σ : Equiv.Perm (Fin (2 * n)))
    (hconn : IsConnectedPerm (canonicalPairing n) σ) :
    ∃ f : Fin (n - 1) → Equiv.Perm Bool,
      OrderedEndsP n (hyperoctahedralConj (baseStabZeroHom n f) σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, ?_⟩
    rw [map_one, hyperoctahedralConj_one, orderedEndsP_iff, prefixOrderedEnds_iff]
    exact fun j hj ↦ by simp at hj
  · set nh := cos2ThreeNextVert? (canonicalPairing n)
    set c₀ := permOrbitCycle σ ⟨0, by omega⟩
    set l := (c₀ :: buildCyclesWith σ nh c₀).flatten
    obtain ⟨_, hnd_all, huniv_all, _, _⟩ :=
      buildCyclesWith_full hn σ nh
        (cos2ThreeNextVert?_valid_of_connected (canonicalPairing n) hconn)
    have hl0 : l.idxOf ⟨0, by omega⟩ = 0 := by
      obtain ⟨a, c₀', hc₀⟩ := List.exists_cons_of_ne_nil (permOrbitCycle_ne_nil σ ⟨0, by omega⟩)
      have ha : a = ⟨0, by omega⟩ := by simpa [c₀, hc₀] using permOrbitCycle_head σ ⟨0, by omega⟩
      have hl_cons : l = ⟨0, by omega⟩ :: (c₀' ++ (buildCyclesWith σ nh c₀).flatten) := by
        dsimp only [l, c₀]; rw [hc₀, ha, List.flatten_cons, List.cons_append]
      rw [hl_cons, List.idxOf_cons_self]
    let f : Fin (n - 1) → Equiv.Perm Bool := fun j ↦
      if l.idxOf ⟨j.val + 1, by omega⟩ ≤ l.idxOf ⟨j.val + 1 + n, by omega⟩ then 1
      else Equiv.swap false true
    let φ := hyperoctahedralVertAction n (baseStabZeroHom n f)
    have hf_spec : ∀ i : Fin n,
        let lo : Fin (2 * n) := ⟨i.val, by omega⟩
        let hi : Fin (2 * n) := ⟨i.val + n, by omega⟩
        (l.idxOf lo ≤ l.idxOf hi → φ lo = lo ∧ φ hi = hi) ∧
        (¬ l.idxOf lo ≤ l.idxOf hi → φ lo = hi ∧ φ hi = lo) := fun i ↦ by
      dsimp only
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
      · have hlo : (⟨i.val, by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩ := Fin.ext hi0
        have hhi : (⟨i.val + n, by omega⟩ : Fin (2 * n)) = ⟨n, by omega⟩ :=
          Fin.ext (by simp [hi0])
        rw [hlo, hhi]
        have h0_le : l.idxOf ⟨0, by omega⟩ ≤ l.idxOf ⟨n, by omega⟩ := by
          rw [hl0]; exact Nat.zero_le _
        refine ⟨fun _ ↦ ⟨hyperoctahedralVertAction_baseStabZeroHom_zero hn _,
            hyperoctahedralVertAction_baseStabZeroHom_n hn _⟩, fun h ↦ absurd h0_le h⟩
      · let j : Fin (n - 1) := ⟨i.val - 1, by omega⟩
        have hj_eq : j.val + 1 = i.val := by dsimp [j]; omega
        have hlo_eq : (⟨i.val, by omega⟩ : Fin (2 * n)) =
            vertexProdEquiv n (⟨j.val + 1, by omega⟩, false) := by
          rw [vertexProdEquiv_false]; exact Fin.ext hj_eq.symm
        have hhi_eq : (⟨i.val + n, by omega⟩ : Fin (2 * n)) =
            vertexProdEquiv n (⟨j.val + 1, by omega⟩, true) := by
          rw [vertexProdEquiv_true]; exact Fin.ext (by simp [hj_eq])
        have hφ_lo : φ ⟨i.val, by omega⟩ =
            vertexProdEquiv n (⟨j.val + 1, by omega⟩, f j false) := by
          rw [hlo_eq]; exact hyperoctahedralVertAction_baseStabZeroHom_succ hn f j false
        have hφ_hi : φ ⟨i.val + n, by omega⟩ =
            vertexProdEquiv n (⟨j.val + 1, by omega⟩, f j true) := by
          rw [hhi_eq]; exact hyperoctahedralVertAction_baseStabZeroHom_succ hn f j true
        have hfj : f j = if l.idxOf ⟨i.val, by omega⟩ ≤ l.idxOf ⟨i.val + n, by omega⟩ then 1
            else Equiv.swap false true := by
          simp only [f, hj_eq]
        rw [hfj] at hφ_lo hφ_hi
        constructor
        · intro hle; simp only [hle, ↓reduceIte, Equiv.Perm.coe_one, id_eq] at hφ_lo hφ_hi
          exact ⟨hφ_lo.trans hlo_eq.symm, hφ_hi.trans hhi_eq.symm⟩
        · intro hgt; simp only [hgt, ↓reduceIte, Equiv.swap_apply_left,
            Equiv.swap_apply_right] at hφ_lo hφ_hi
          exact ⟨hφ_lo.trans hhi_eq.symm, hφ_hi.trans hlo_eq.symm⟩
    have hb0 : φ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      hyperoctahedralVertAction_baseStabZeroHom_zero hn f
    have hcos := cos2WalkCycles_conj_map hn nh
      (cos2ThreeNextVert?_valid_of_connected (canonicalPairing n) hconn)
      (baseStabZeroHom n f) hb0 (orderedEnds_bridge hn hnd_all f hf_spec)
    have hl_map : (cos2WalkCycles n (hyperoctahedralConj (baseStabZeroHom n f) σ)).flatten =
        l.map φ := by rw [hcos, flatten_map_map_oe]
    refine ⟨f, ?_⟩
    rw [orderedEndsP_iff, hl_map,
      prefixOrderedEnds_iff_idxOf (hnd_all.map φ.injective)
        (fun x ↦ List.mem_map.mpr ⟨φ⁻¹ x, huniv_all _, by simp⟩)]
    intro i
    have hne : (⟨i.val, by omega⟩ : Fin (2 * n)) ≠ ⟨i.val + n, by omega⟩ :=
      Fin.ext_iff.not.mpr (by dsimp; omega)
    have hidx_ne : l.idxOf ⟨i.val, by omega⟩ ≠ l.idxOf ⟨i.val + n, by omega⟩ :=
      fun heq ↦ hne ((List.idxOf_inj (huniv_all _)).mp heq)
    by_cases hle : l.idxOf ⟨i.val, by omega⟩ ≤ l.idxOf ⟨i.val + n, by omega⟩
    · obtain ⟨hφ1, hφ2⟩ := (hf_spec i).1 hle
      have h1 := idxOf_map_injective φ.injective l ⟨i.val, by omega⟩
      have h2 := idxOf_map_injective φ.injective l ⟨i.val + n, by omega⟩
      rw [hφ1] at h1; rw [hφ2] at h2; rw [h1, h2]; exact lt_of_le_of_ne hle hidx_ne
    · obtain ⟨hφ1, hφ2⟩ := (hf_spec i).2 hle
      have h1 := idxOf_map_injective φ.injective l ⟨i.val, by omega⟩
      have h2 := idxOf_map_injective φ.injective l ⟨i.val + n, by omega⟩
      rw [hφ1] at h1; rw [hφ2] at h2; rw [h1, h2]; exact Nat.lt_of_not_le hle

private theorem orderedEnds_unique {n : ℕ} (f : Fin (n - 1) → Equiv.Perm Bool)
    (σ : Equiv.Perm (Fin (2 * n))) (hconn : IsConnectedPerm (canonicalPairing n) σ)
    (hord₁ : OrderedEndsP n σ)
    (hord₂ : OrderedEndsP n (hyperoctahedralConj (baseStabZeroHom n f) σ)) :
    f = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext j; exact Fin.elim0 j
  · let φ := hyperoctahedralVertAction n (baseStabZeroHom n f)
    have hconn₂ := (isConnectedPerm_hyperoctahedralConj (baseStabZeroHom n f) σ).mpr hconn
    have hbar := hyperoctahedralVertAction_bar n (baseStabZeroHom n f)
    have hφ0 : φ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      hyperoctahedralVertAction_baseStabZeroHom_zero hn f
    have hconj : hyperoctahedralConj (baseStabZeroHom n f) σ = φ * σ * φ⁻¹ := Equiv.ext fun y ↦ by
      simpa [φ] using hyperoctahedralConj_apply (baseStabZeroHom n f) σ (φ⁻¹ y)
    rw [orderedEndsP_iff, prefixOrderedEnds_iff] at hord₁ hord₂
    have hφ_eq := lockstep_prefix hn hconn hconn₂ φ hbar hφ0 hconj fun k _ hk₁ hk₂
      hpref _ heq2 hnot1 hnot2 ↦ by
      set l₁ := (cos2WalkCycles n σ).flatten
      set l₂ := (cos2WalkCycles n (hyperoctahedralConj (baseStabZeroHom n f) σ)).flatten
      rcases hyperoctahedralVertAction_baseStabZeroHom_dichotomy f l₁[k + 1] with hfix_v | hbar_v
      · exact hfix_v
      · exfalso
        have hbar_not : (canonicalPairing n).bar l₁[k + 1] ∉ l₁.take (k + 1) := by
          rw [hpref]; intro hmem; exact hnot2 ((heq2.trans hbar_v) ▸ hmem)
        rcases Nat.lt_or_ge l₁[k + 1].val n with hv_lt | hv_ge
        · have hv2_eq : l₂[k + 1] = (canonicalPairing n).bar l₁[k + 1] := heq2.trans hbar_v
          have hv2_ge : n ≤ l₂[k + 1].val := by
            rw [hv2_eq, canonicalPairing_bar_lt _ hv_lt]; omega
          have hmem2 := hord₂ (k + 1) hk₂ hv2_ge
          have hsub_eq : (⟨l₂[k + 1].val - n, by omega⟩ : Fin (2 * n)) = l₁[k + 1] := by
            apply Fin.ext; dsimp only; rw [hv2_eq, canonicalPairing_bar_lt _ hv_lt]; omega
          rw [hsub_eq, ← hpref] at hmem2
          exact hnot1 hmem2
        · have hmem1 := hord₁ (k + 1) hk₁ hv_ge
          have hbar_eq : (⟨l₁[k + 1].val - n, by omega⟩ : Fin (2 * n)) =
              (canonicalPairing n).bar l₁[k + 1] :=
            Fin.ext (canonicalPairing_bar_ge _ hv_ge).symm
          rw [hbar_eq] at hmem1
          exact hbar_not hmem1
    exact baseStabZeroHom_injective n ((hyperoctahedralVertAction_injective n
      (hφ_eq.trans (map_one (hyperoctahedralVertAction n)).symm)).trans
      (map_one (baseStabZeroHom n)).symm)

/-- Canonical bijection between `(ℤ/2)^(n - 1)` orbits on connected permutations (fixing
vertex `0`) and endpoint-ordered connected permutations (`OrderedEndsP n`). -/
noncomputable def orderedEnds_orbit_equiv (n : ℕ) :
    Quotient (connectedOrbitSetoid n (baseStabZeroHom n)) ≃
      {σ : Equiv.Perm (Fin (2 * n)) //
        IsConnectedPerm (canonicalPairing n) σ ∧ OrderedEndsP n σ} :=
  orbit_equiv_of_free_unique n (baseStabZeroHom n) (OrderedEndsP n) (orderedEnds_exists n)
    (fun f σ hc h1 h2 ↦ orderedEnds_unique f σ hc h1 h2)

/-- Exact orbit-factorization identity for `OrderedEndsP n`: the number of connected permutations
equals `2 ^ (n - 1)` times the number of `OrderedEndsP n` representatives, and for any
`baseStabZeroHom n`-invariant matrix `g`, `cos2Graph` equals `2 ^ (n - 1)` times
`cos2OrderedEndsGraph`. -/
theorem orderedEnds_card_and_sum (n : ℕ)
    [instC : DecidablePred (IsConnectedPerm (canonicalPairing n))]
    [DecidablePred (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedEndsP n σ)] :
    (Finset.univ.filter (IsConnectedPerm (canonicalPairing n))).card =
      2 ^ (n - 1) *
        (Finset.univ.filter (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧
          OrderedEndsP n σ)).card ∧
    (∀ (N : ℕ) {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      (∀ (f : Fin (n - 1) → Equiv.Perm Bool) x y,
        g (hyperoctahedralVertAction n (baseStabZeroHom n f) x)
          (hyperoctahedralVertAction n (baseStabZeroHom n f) y) = g x y) →
      (cos2Graph n (canonicalPairing n) N g).totalVal =
        ((2 ^ (n - 1) : ℕ) : R) * (cos2OrderedEndsGraph n N g).totalVal) := by
  let decOrd : DecidablePred (OrderedEndsP n) := Classical.decPred _
  obtain ⟨hcard, hsum⟩ := @connectedPerms_card_and_sum_of_free_unique n
    (Fin (n - 1) → Equiv.Perm Bool) _ _ (baseStabZeroHom n) (OrderedEndsP n) instC decOrd
    (orderedEnds_exists n) (fun f σ hc h1 h2 ↦ orderedEnds_unique f σ hc h1 h2)
  have hGcard : Fintype.card (Fin (n - 1) → Equiv.Perm Bool) = 2 ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_bool, Fintype.card_fin]
    norm_num
  rw [hGcard] at hcard hsum
  have hfilt : Finset.univ.filter
      (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedEndsP n σ) =
      @Finset.filter _ (fun σ ↦ IsConnectedPerm (canonicalPairing n) σ ∧ OrderedEndsP n σ)
        (fun a ↦ @instDecidableAnd _ _ (instC a) (decOrd a)) Finset.univ := by ext σ; simp
  refine ⟨by rw [hfilt]; exact hcard, fun N R _ g hg ↦ ?_⟩
  rw [cos2Graph_eval_eq_connected_sum, @cos2OrderedEndsGraph_eval_eq_sum n instC decOrd]
  exact hsum N g hg

/-! ### Part 4: Explicit `n = 1` and `n = 2` Errata on `main.tex:47, 126` -/

/-- At order `n = 1`, both permutations in `S_2` are connected and satisfy `OrderedEndsP 1`,
so ordering interaction endpoints yields ratio `2 / 2 = 1 = 2 ^ 0` rather than `2 ^ 1 = 2`. -/
theorem orderedEnds_n1_card_eq_two
    [instC : DecidablePred (IsConnectedPerm (canonicalPairing 1))]
    [instOrd : DecidablePred (fun σ : Equiv.Perm (Fin (2 * 1)) ↦
      IsConnectedPerm (canonicalPairing 1) σ ∧ OrderedEndsP 1 σ)] :
    (Finset.univ.filter (IsConnectedPerm (canonicalPairing 1))).card = 2 ∧
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * 1)) ↦
      IsConnectedPerm (canonicalPairing 1) σ ∧ OrderedEndsP 1 σ)).card = 2 := by
  have hb0 : (canonicalPairing 1).bar 0 = 1 := Fin.ext (canonicalPairing_bar_lt 0 (by decide))
  have hb1 : (canonicalPairing 1).bar 1 = 0 := Fin.ext (canonicalPairing_bar_ge 1 (by decide))
  have hall : ∀ σ : Equiv.Perm (Fin (2 * 1)), IsConnectedPerm (canonicalPairing 1) σ := fun σ ↦ by
    rw [isConnectedPerm_def]
    intro x y
    have h01 : permPairRel (canonicalPairing 1) σ 0 1 := hb0 ▸ permPairRel_bar 0
    have h0z (z : Fin 2) : permPairRel (canonicalPairing 1) σ 0 z := by
      fin_cases z
      · exact permPairRel_def .. ▸ Relation.EqvGen.refl 0
      · exact h01
    exact permPairRel_trans (permPairRel_symm (h0z x)) (h0z y)
  have hconn : (Finset.univ.filter (IsConnectedPerm (canonicalPairing 1))).card = 2 := by
    rw [Finset.filter_eq_self.mpr fun σ _ ↦ hall σ, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hord := (@orderedEnds_card_and_sum.{0} 1 instC instOrd).1
  rw [hconn] at hord; norm_num at hord
  exact ⟨hconn, hord.symm⟩

private lemma perm4_eq_of_vals_oe {σ τ : Equiv.Perm (Fin 4)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) (h3 : σ 3 = τ 3) : σ = τ :=
  Equiv.ext fun x ↦ by fin_cases x <;> first | exact h0 | exact h1 | exact h2 | exact h3

private lemma canonicalPairing2_bar_vals_oe :
    (canonicalPairing 2).bar 0 = 2 ∧ (canonicalPairing 2).bar 2 = 0 ∧
    (canonicalPairing 2).bar 1 = 3 :=
  ⟨Fin.ext (canonicalPairing_bar_lt 0 (by decide)),
   Fin.ext (canonicalPairing_bar_ge 2 (by decide)),
   Fin.ext (canonicalPairing_bar_lt 1 (by decide))⟩

private lemma isConnectedPerm_two_iff_oe (σ : Equiv.Perm (Fin (2 * 2))) :
    IsConnectedPerm (canonicalPairing 2) σ ↔
      ¬ ((σ 0 = 0 ∨ σ 0 = 2) ∧ (σ 2 = 0 ∨ σ 2 = 2)) := by
  obtain ⟨hb0, hb2, hb1⟩ := canonicalPairing2_bar_vals_oe
  have h02 : permPairRel (canonicalPairing 2) σ 0 2 := hb0 ▸ permPairRel_bar 0
  have h13 : permPairRel (canonicalPairing 2) σ 1 3 := hb1 ▸ permPairRel_bar 1
  constructor
  · intro hconn ⟨h0, h2⟩
    let V : Finset (Fin 4) := {0, 2}
    have himg : V.image σ = V := Finset.eq_of_subset_of_card_le (by
      rintro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · rcases h0 with e | e <;> simp [V, e]
      · rcases Finset.mem_singleton.mp hx2 with rfl; rcases h2 with e | e <;> simp [V, e])
      (Finset.card_image_of_injective V σ.injective).ge
    obtain ⟨u, hu, hbu⟩ := exists_cut_of_connected (canonicalPairing 2) hconn
      (V := V) ⟨0, by decide⟩ (by decide) fun x ↦
      ⟨fun hx ↦ himg ▸ Finset.mem_image_of_mem σ hx, fun hσx ↦ by
        rw [← himg] at hσx; obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hσx
        exact σ.injective heq ▸ hy⟩
    rcases Finset.mem_insert.mp hu with rfl | hu2
    · exact hbu (by rw [hb0]; decide)
    · rcases Finset.mem_singleton.mp hu2 with rfl; exact hbu (by rw [hb2]; decide)
  · intro hnot; rw [isConnectedPerm_def]
    have h_fin4 (x : Fin 4) (h : ¬ (x = 0 ∨ x = 2)) : x = 1 ∨ x = 3 := by fin_cases x <;> simp_all
    obtain ⟨u, hu, hσu⟩ : ∃ u : Fin 4, (u = 0 ∨ u = 2) ∧ (σ u = 1 ∨ σ u = 3) := by
      by_cases h0 : σ 0 = 0 ∨ σ 0 = 2
      · exact ⟨2, Or.inr rfl, h_fin4 (σ 2) fun h ↦ hnot ⟨h0, h⟩⟩
      · exact ⟨0, Or.inl rfl, h_fin4 (σ 0) h0⟩
    have h0u : permPairRel (canonicalPairing 2) σ 0 u :=
      hu.elim (fun e ↦ e ▸ permPairRel_def .. ▸ Relation.EqvGen.refl _) (fun e ↦ e ▸ h02)
    have hσ1 : permPairRel (canonicalPairing 2) σ (σ u) 1 :=
      hσu.elim (fun e ↦ e ▸ permPairRel_def .. ▸ Relation.EqvGen.refl _)
        (fun e ↦ e ▸ permPairRel_symm h13)
    have hcross := permPairRel_trans h0u (permPairRel_trans (permPairRel_step rfl) hσ1)
    have h0all : ∀ z : Fin 4, permPairRel (canonicalPairing 2) σ 0 z := fun z ↦ by
      fin_cases z <;> first
        | exact permPairRel_def .. ▸ Relation.EqvGen.refl _
        | exact hcross | exact h02 | exact permPairRel_trans hcross h13
    exact fun x y ↦ permPairRel_trans (permPairRel_symm (h0all x)) (h0all y)

/-- At order `n = 2`, there are `20` connected permutations and `10` connected permutations
satisfying `OrderedEndsP 2` (factor `2 = 2 ^ 1`, rather than `2 ^ 2 = 4`). -/
theorem orderedEnds_n2_card_eq_ten
    [instC : DecidablePred (IsConnectedPerm (canonicalPairing 2))]
    [instOrd : DecidablePred (fun σ : Equiv.Perm (Fin (2 * 2)) ↦
      IsConnectedPerm (canonicalPairing 2) σ ∧ OrderedEndsP 2 σ)] :
    (Finset.univ.filter (IsConnectedPerm (canonicalPairing 2))).card = 20 ∧
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * 2)) ↦
      IsConnectedPerm (canonicalPairing 2) σ ∧ OrderedEndsP 2 σ)).card = 10 := by
  classical
  let P : Equiv.Perm (Fin 4) → Prop := fun σ ↦ (σ 0 = 0 ∨ σ 0 = 2) ∧ (σ 2 = 0 ∨ σ 2 = 2)
  let e1 : Equiv.Perm (Fin 4) := 1; let e2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let e3 : Equiv.Perm (Fin 4) := Equiv.swap 1 3; let e4 := e2 * e3
  have hdisc : Finset.univ.filter P = ({e1, e2, e3, e4} : Finset (Equiv.Perm (Fin 4))) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; constructor
    · rintro ⟨h0, h2⟩
      have h02 : (σ 0 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 2 ∧ σ 2 = 0) := by
        have := σ.injective.ne (a₁ := 0) (a₂ := 2) (by decide)
        rcases h0 with e | e <;> rcases h2 with f | f <;> simp_all
      have hinj : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → σ z = 1 ∨ σ z = 3 := fun z hz0 hz2 ↦ by
        have := σ.injective.ne hz0; have := σ.injective.ne hz2
        obtain ⟨y, hy⟩ : ∃ y : Fin 4, σ z = y := ⟨_, rfl⟩
        rcases h02 with ⟨e0, e2'⟩ | ⟨e0, e2'⟩ <;> fin_cases y <;> simp_all
      have h13 : (σ 1 = 1 ∧ σ 3 = 3) ∨ (σ 1 = 3 ∧ σ 3 = 1) := by
        have := σ.injective.ne (a₁ := 1) (a₂ := 3) (by decide)
        rcases hinj 1 (by decide) (by decide) with e1' | e1' <;>
          rcases hinj 3 (by decide) (by decide) with e3' | e3' <;> simp_all
      rcases h02 with ⟨e0, e2'⟩ | ⟨e0, e2'⟩ <;> rcases h13 with ⟨e1', e3'⟩ | ⟨e1', e3'⟩
      · left; apply perm4_eq_of_vals_oe <;> [rw [e0]; rw [e1']; rw [e2']; rw [e3']] <;> decide
      · right; right; left
        apply perm4_eq_of_vals_oe <;> [rw [e0]; rw [e1']; rw [e2']; rw [e3']] <;> decide
      · right; left
        apply perm4_eq_of_vals_oe <;> [rw [e0]; rw [e1']; rw [e2']; rw [e3']] <;> decide
      · right; right; right
        apply perm4_eq_of_vals_oe <;> [rw [e0]; rw [e1']; rw [e2']; rw [e3']] <;> decide
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨?_, ?_⟩ <;> decide
  have hcardP : (Finset.univ.filter P).card = 4 := by
    rw [hdisc, Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
  have hpart := Finset.card_filter_add_card_filter_not P
    (s := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
  have hcard_univ : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hconn_card : (Finset.univ.filter (IsConnectedPerm (canonicalPairing 2))).card = 20 := by
    have heq : Finset.univ.filter (IsConnectedPerm (canonicalPairing 2)) =
        {a ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))) | ¬ P a} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isConnectedPerm_two_iff_oe σ
    have hsub := congrArg Finset.card heq; omega
  have hord := (@orderedEnds_card_and_sum.{0} 2 instC instOrd).1
  rw [hconn_card] at hord; norm_num at hord
  exact ⟨hconn_card, by omega⟩

private lemma cos2WalkCycles_two_len_oe (σ : Equiv.Perm (Fin 4))
    (hconn : IsConnectedPerm (canonicalPairing 2) σ) :
    (cos2WalkCycles 2 σ).flatten.length = 4 := by
  obtain ⟨hcan, huniv, _⟩ := cos2WalkCycles_spec (n := 2) (by decide) hconn
  rw [← List.toFinset_card_of_nodup hcan.nodup_flatten,
    Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (huniv x),
    Finset.card_univ, Fintype.card_fin]

private lemma cos2WalkCycles_two_take1_oe {σ : Equiv.Perm (Fin 4)}
    (hconn : IsConnectedPerm (canonicalPairing 2) σ) :
    (cos2WalkCycles 2 σ).flatten.take 1 = [0] := by
  have hlen := cos2WalkCycles_two_len_oe σ hconn
  have h0 : (cos2WalkCycles 2 σ).flatten[0]'(by omega) = 0 :=
    Fin.ext (congrArg Fin.val (cos2WalkCycles_flatten_next (n := 2) (by decide) hconn).1.2)
  rw [list_take_succ_eq_append _ (by omega), List.take_zero, List.nil_append, h0]

private lemma cos2WalkCycles_two_next_oe {σ : Equiv.Perm (Fin 4)}
    (hconn : IsConnectedPerm (canonicalPairing 2) σ) {k : ℕ} (hk : k + 1 < 4)
    {pref : List (Fin 4)} (ht : (cos2WalkCycles 2 σ).flatten.take (k + 1) = pref) (w : Fin 4)
    (hw : (σ (pref[k]'(by rw [← ht, List.length_take, cos2WalkCycles_two_len_oe σ hconn]; omega)) =
        w ∧ w ∉ pref) ∨
      (σ (pref[k]'(by rw [← ht, List.length_take, cos2WalkCycles_two_len_oe σ hconn]; omega)) ∈
          pref ∧
        w = 2 ∧ (0 : Fin 4) ∈ pref ∧ (2 : Fin 4) ∉ pref)) :
    (cos2WalkCycles 2 σ).flatten.take (k + 2) = pref ++ [w] := by
  have hlen := cos2WalkCycles_two_len_oe σ hconn
  have hlen_p : pref.length = k + 1 := by rw [← ht, List.length_take, hlen]; omega
  have hget : (cos2WalkCycles 2 σ).flatten[k]'(by omega) = pref[k]'(by omega) := by
    have hq := congrArg (·[k]?) ht
    simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte,
      List.getElem?_eq_getElem (show k < (cos2WalkCycles 2 σ).flatten.length by omega),
      List.getElem?_eq_getElem (show k < pref.length by omega)] at hq
    exact Option.some.inj hq
  have hs := (cos2WalkCycles_flatten_next (n := 2) (by decide) hconn).2 k (by omega)
  rw [ht, hget] at hs; rcases hw with ⟨heq, hnot⟩ | ⟨hmem, rfl, h0, h2⟩
  · rw [heq, ite_eq_left_iff.mpr fun h ↦ absurd hnot h] at hs
    rw [list_take_succ_eq_append _ (by omega), ht, Option.some.inj hs]
  · have hnh : cos2NextHead? (canonicalPairing 2) pref.toFinset = some 2 :=
      (cos2NextHead?_eq_some_iff _ _ _).mpr ⟨by simpa using h2, by
        rw [canonicalPairing2_bar_vals_oe.2.1]; simpa using h0,
        fun u _ _ ↦ by rw [canonicalPairing2_bar_vals_oe.2.1]; exact Fin.zero_le u⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hmem h] at hs
    rw [list_take_succ_eq_append _ (by omega), ht, Option.some.inj (hs.trans hnh)]

private lemma orderedEnds_n2_lists :
    PrefixOrderedEnds 2 [0, 2, 1, 3] ∧ PrefixOrderedEnds 2 [0, 1, 3, 2] := by
  rw [prefixOrderedEnds_iff, prefixOrderedEnds_iff]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;>
    (simp only [List.length_cons, List.length_nil] at hj; interval_cases j <;> decide +revert)

/-- Explicit `n = 2` counterexample to the claim (`main.tex:47, 126`) that ordering interaction
endpoints suppresses the `2^n` endpoint-exchange symmetry: `σ₁ = (0)(2 1 3)` and `σ₂ = (0 1 3)(2)`
are distinct connected permutations both satisfying `OrderedEndsP 2`, yet `σ₂` is the conjugate
of `σ₁` by the pure endpoint-exchange `Hyperoctahedral.inclBase 2 f₀ = Hyperoctahedral.signFlip 0`
(swapping `0 ↔ 2`). -/
theorem orderedEnds_n2_same_base_orbit_counterexample :
    let σ₁ : Equiv.Perm (Fin (2 * 2)) :=
      cycleListPerm [[⟨0, by decide⟩], [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]]
    let σ₂ : Equiv.Perm (Fin (2 * 2)) :=
      cycleListPerm [[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩], [⟨2, by decide⟩]]
    let f₀ : Fin 2 → Equiv.Perm Bool := fun i ↦ if i = 0 then Equiv.swap false true else 1
    IsConnectedPerm (canonicalPairing 2) σ₁ ∧ OrderedEndsP 2 σ₁ ∧
    IsConnectedPerm (canonicalPairing 2) σ₂ ∧ OrderedEndsP 2 σ₂ ∧
    σ₁ ≠ σ₂ ∧
    hyperoctahedralConj (Hyperoctahedral.inclBase 2 f₀) σ₁ = σ₂ := by
  intro σ₁ σ₂ f₀
  have hnd₁ : ([[0], [2, 1, 3]] : List (List (Fin 4))).flatten.Nodup := by decide
  have hnd₂ : ([[0, 1, 3], [2]] : List (List (Fin 4))).flatten.Nodup := by decide
  have hσ₁0 : σ₁ 0 = 0 := cycleListPerm_next _ hnd₁ (c := [0]) (by simp) 0 (by decide)
  have hσ₁2 : σ₁ 2 = 1 := cycleListPerm_next _ hnd₁ (c := [2, 1, 3]) (by simp) 0 (by decide)
  have hσ₁1 : σ₁ 1 = 3 := cycleListPerm_next _ hnd₁ (c := [2, 1, 3]) (by simp) 1 (by decide)
  have hσ₁3 : σ₁ 3 = 2 := cycleListPerm_next _ hnd₁ (c := [2, 1, 3]) (by simp) 2 (by decide)
  have hσ₂0 : σ₂ 0 = 1 := cycleListPerm_next _ hnd₂ (c := [0, 1, 3]) (by simp) 0 (by decide)
  have hσ₂1 : σ₂ 1 = 3 := cycleListPerm_next _ hnd₂ (c := [0, 1, 3]) (by simp) 1 (by decide)
  have hσ₂3 : σ₂ 3 = 0 := cycleListPerm_next _ hnd₂ (c := [0, 1, 3]) (by simp) 2 (by decide)
  have hσ₂2 : σ₂ 2 = 2 := cycleListPerm_next _ hnd₂ (c := [2]) (by simp) 0 (by decide)
  have hconn₁ : IsConnectedPerm (canonicalPairing 2) σ₁ :=
    (isConnectedPerm_two_iff_oe σ₁).mpr fun ⟨_, h2⟩ ↦ by rw [hσ₁2] at h2; simp at h2
  have hconn₂ : IsConnectedPerm (canonicalPairing 2) σ₂ :=
    (isConnectedPerm_two_iff_oe σ₂).mpr fun ⟨h0, _⟩ ↦ by rw [hσ₂0] at h0; simp at h0
  have hflat₁ : (cos2WalkCycles 2 σ₁).flatten = [0, 2, 1, 3] := by
    have ht := cos2WalkCycles_two_next_oe hconn₁ (by decide) (cos2WalkCycles_two_take1_oe hconn₁) 2
      (Or.inr ⟨by simp [hσ₁0], rfl, by decide, by decide⟩)
    have ht := cos2WalkCycles_two_next_oe hconn₁ (by decide) ht 1
      (Or.inl ⟨by simp [hσ₁2], by decide⟩)
    have ht := cos2WalkCycles_two_next_oe hconn₁ (by decide) ht 3
      (Or.inl ⟨by simp [hσ₁1], by decide⟩)
    exact (List.take_of_length_le (le_of_eq (cos2WalkCycles_two_len_oe σ₁ hconn₁))).symm.trans ht
  have hflat₂ : (cos2WalkCycles 2 σ₂).flatten = [0, 1, 3, 2] := by
    have ht := cos2WalkCycles_two_next_oe hconn₂ (by decide) (cos2WalkCycles_two_take1_oe hconn₂) 1
      (Or.inl ⟨by simp [hσ₂0], by decide⟩)
    have ht := cos2WalkCycles_two_next_oe hconn₂ (by decide) ht 3
      (Or.inl ⟨by simp [hσ₂1], by decide⟩)
    have ht := cos2WalkCycles_two_next_oe hconn₂ (by decide) ht 2
      (Or.inr ⟨by simp [hσ₂3], rfl, by decide, by decide⟩)
    exact (List.take_of_length_le (le_of_eq (cos2WalkCycles_two_len_oe σ₂ hconn₂))).symm.trans ht
  have hord₁ : OrderedEndsP 2 σ₁ := by rw [orderedEndsP_iff, hflat₁]; exact orderedEnds_n2_lists.1
  have hord₂ : OrderedEndsP 2 σ₂ := by rw [orderedEndsP_iff, hflat₂]; exact orderedEnds_n2_lists.2
  have hne : σ₁ ≠ σ₂ := fun h ↦ by
    have := DFunLike.congr_fun h 0; rw [hσ₁0, hσ₂0] at this; exact absurd this (by decide)
  have hbase_eq : Hyperoctahedral.inclBase 2 f₀ = Hyperoctahedral.signFlip (0 : Fin 2) := by
    rw [Hyperoctahedral.signFlip_def, Hyperoctahedral.inclBase_inj]
    ext i : 1
    fin_cases i
    · simp [f₀]
    · simp [f₀]
  have hconj : hyperoctahedralConj (Hyperoctahedral.inclBase 2 f₀) σ₁ = σ₂ := by
    rw [hbase_eq]
    have hact (x) : hyperoctahedralConj (Hyperoctahedral.signFlip (0 : Fin 2)) σ₁
        (Equiv.swap (0 : Fin 4) 2 x) = Equiv.swap (0 : Fin 4) 2 (σ₁ x) := by
      have h := hyperoctahedralConj_apply (Hyperoctahedral.signFlip (0 : Fin 2)) σ₁ x
      rwa [hyperoctahedralVertAction_signFlip] at h
    refine perm4_eq_of_vals_oe ?_ ?_ ?_ ?_ <;>
      [have h := hact 2; have h := hact 1; have h := hact 0; have h := hact 3] <;>
      simpa [Equiv.swap_apply_def, hσ₁0, hσ₁1, hσ₁2, hσ₁3, hσ₂0, hσ₂1, hσ₂2, hσ₂3] using h
  exact ⟨hconn₁, hord₁, hconn₂, hord₂, hne, hconj⟩

end

end Papers.arxiv_2309_13774
