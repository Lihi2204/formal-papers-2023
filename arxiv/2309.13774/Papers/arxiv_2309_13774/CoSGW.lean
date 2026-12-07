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

public import Papers.arxiv_2309_13774.CoS2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-Channel Skeleton (CoS-GW) Layered DAG

Formalizes the `CoS-GW` two-channel (`G` and `W`) skeleton-irreducible layered DAG from
Section II.C and `Fig_FLOP.pdf` panel b, together with exact
evaluation over two-channel skeleton permutations and order-2 witnesses separating `G`- and
`W`-irreducibility.

## Main declarations

- `Papers.arxiv_2309_13774.IsGIrreducible`, `IsWIrreducible`, `IsSkeletonPerm`:
  Two-channel `G`- and `W`-skeleton irreducibility predicates on permutations of `Fin (2 * n)`.
- `Papers.arxiv_2309_13774.CoSGWState`, `addGCutEdge`, `cosGWStep`, `cosGWFinalPred`,
  `cosGWGraph`, `cosGWGraph_eval_eq_skeleton_sum`: CoS-GW extended state, transition step,
  layered DAG, and exact evaluation over skeleton permutations (`Fig_FLOP.pdf` panel b).
- `Papers.arxiv_2309_13774.cosGW_n2_crossed_skeleton`, `cosGW_n2_rpa_bubble`,
  `cosGW_n2_fock_4cycle`, `cosGW_n2_hartree`, `cosGWGraph_n2_eval`: Order-2 witnesses and exact
  `n = 2` evaluation of `cosGWGraph`.

## Source correspondence

- `main.tex`
- `Fig_FLOP.pdf` (panel b)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### CoS-GW two-channel skeleton irreducibility (`subsec:approach2`, `Fig_FLOP.pdf` panel b) -/

/-- A permutation `σ` is G-irreducible under `P` if no proper non-empty `P`-closed subset `S`
is separated from its complement by `≤ 2` propagator edges. -/
def IsGIrreducible {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ → (∀ x ∈ S, P.bar x ∈ S) →
    2 < (S.filter (fun x ↦ σ x ∉ S)).card + ((Finset.univ \ S).filter (fun x ↦ σ x ∈ S)).card

theorem isGIrreducible_def {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) :
    IsGIrreducible P σ ↔
      ∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ → (∀ x ∈ S, P.bar x ∈ S) →
        2 < (S.filter (fun x ↦ σ x ∉ S)).card +
          ((Finset.univ \ S).filter (fun x ↦ σ x ∈ S)).card := by rfl

/-- A permutation `σ` is W-irreducible under `P` if no proper non-empty `σ`-closed subset `S`
is separated from its complement by `≤ 2` interaction lines. -/
def IsWIrreducible {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ →
    (∀ x ∈ S, σ x ∈ S) → 2 < (S.filter (fun x ↦ P.bar x ∉ S)).card

theorem isWIrreducible_def {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) :
    IsWIrreducible P σ ↔
      ∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ →
        (∀ x ∈ S, σ x ∈ S) → 2 < (S.filter (fun x ↦ P.bar x ∉ S)).card := by rfl

/-- Two-channel `G`-`W` skeleton irreducibility: `σ` is connected under `P` and irreducible in
both the propagator (`G`) and screened-interaction (`W`) channels. -/
def IsSkeletonPerm {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  IsConnectedPerm P σ ∧ IsGIrreducible P σ ∧ IsWIrreducible P σ

theorem isSkeletonPerm_def {n : ℕ} (P : Pairing n) (σ : Equiv.Perm (Fin (2 * n))) :
    IsSkeletonPerm P σ ↔ IsConnectedPerm P σ ∧ IsGIrreducible P σ ∧ IsWIrreducible P σ := by rfl

/-- Computable `DecidablePred` instance for `IsGIrreducible P`. -/
instance instDecidablePredIsGIrreducible {n : ℕ} (P : Pairing n) :
    DecidablePred (IsGIrreducible P) := fun σ ↦
  decidable_of_iff
    (∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ → (∀ x ∈ S, P.bar x ∈ S) →
      2 < (S.filter (fun x ↦ σ x ∉ S)).card +
        ((Finset.univ \ S).filter (fun x ↦ σ x ∈ S)).card)
    (isGIrreducible_def P σ).symm

/-- Computable `DecidablePred` instance for `IsWIrreducible P`. -/
instance instDecidablePredIsWIrreducible {n : ℕ} (P : Pairing n) :
    DecidablePred (IsWIrreducible P) := fun σ ↦
  decidable_of_iff
    (∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ →
      (∀ x ∈ S, σ x ∈ S) → 2 < (S.filter (fun x ↦ P.bar x ∉ S)).card)
    (isWIrreducible_def P σ).symm

/-- Computable `DecidablePred` instance for `IsSkeletonPerm P`. -/
instance instDecidablePredIsSkeletonPerm {n : ℕ} (P : Pairing n) :
    DecidablePred (IsSkeletonPerm P) := fun σ ↦
  decidable_of_iff
    (IsConnectedPerm P σ ∧ IsGIrreducible P σ ∧ IsWIrreducible P σ)
    (isSkeletonPerm_def P σ).symm

/-- Extended CoS-GW state supplementing `CoS2State` with cycle heads and capped propagator cut
crossing counts across `P`-closed subsets. -/
@[ext]
structure CoSGWState (n : ℕ) where
  /-- Underlying CoS-2 state `(head, curr, visited)`. -/
  base : CoS2State n
  /-- Cycle head of each visited vertex (`0` if unvisited). -/
  cycleHead : Fin (2 * n) → Fin (2 * n)
  /-- Capped count (in `Fin 4`) of traversed propagator edges crossing each `P`-closed cut. -/
  gCutCross : Finset (Fin (2 * n)) → Fin 4
deriving DecidableEq

instance instFintypeCoSGWState (n : ℕ) : Fintype (CoSGWState n) :=
  Fintype.ofEquiv (CoS2State n × (Fin (2 * n) → Fin (2 * n)) × (Finset (Fin (2 * n)) → Fin 4))
    { toFun := fun ⟨b, h, c⟩ ↦ ⟨b, h, c⟩, invFun := fun s ↦ ⟨s.base, s.cycleHead, s.gCutCross⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Updates the capped (`≤ 3`) propagator crossing count across proper non-empty `P`-closed cuts
upon adding directed propagator edge `u ↦ v`. -/
def addGCutEdge {n : ℕ} (P : Pairing n) (cross : Finset (Fin (2 * n)) → Fin 4)
    (u v : Fin (2 * n)) : Finset (Fin (2 * n)) → Fin 4 :=
  fun S ↦
    if S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ x ∈ S, P.bar x ∈ S then
      ⟨min 3 ((cross S).val + if (u ∈ S) ≠ (v ∈ S) then 1 else 0), by omega⟩
    else 0

/-- Transition step of CoS-GW extending `cos2Step` with cycle-head tracking and `G`-cut counts. -/
def cosGWStep {n : ℕ} (P : Pairing n) (s : CoSGWState n) (isClose : Bool) (v : Fin (2 * n)) :
    Option (CoSGWState n) :=
  match cos2Step P s.base isClose v with
  | none => none
  | some b' =>
    if isClose then
      some ⟨b', Function.update s.cycleHead v v,
        addGCutEdge P s.gCutCross s.base.curr s.base.head⟩
    else
      some ⟨b', Function.update s.cycleHead v s.base.head,
        addGCutEdge P s.gCutCross s.base.curr v⟩

/-- Terminal skeleton irreducibility predicate checked on the final closing edge (`2n - 1`). -/
def cosGWFinalPred {n : ℕ} (P : Pairing n) (s : CoSGWState n) : Prop :=
  s.base.visited = Finset.univ ∧
  (∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ → (∀ x ∈ S, P.bar x ∈ S) →
    2 < (addGCutEdge P s.gCutCross s.base.curr s.base.head S).val) ∧
  (∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ →
    (∀ x ∈ S, ∀ y : Fin (2 * n), s.cycleHead y = s.cycleHead x → y ∈ S) →
    2 < (S.filter (fun x ↦ P.bar x ∉ S)).card)

instance instDecidablePredCosGWFinalPred (n : ℕ) (P : Pairing n) :
    DecidablePred (cosGWFinalPred P) := fun s ↦
  have _ : Decidable (∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ →
      (∀ x ∈ S, P.bar x ∈ S) →
      2 < (addGCutEdge P s.gCutCross s.base.curr s.base.head S).val) := inferInstance
  have _ : Decidable (∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ →
      (∀ x ∈ S, ∀ y : Fin (2 * n), s.cycleHead y = s.cycleHead x → y ∈ S) →
      2 < (S.filter (fun x ↦ P.bar x ∉ S)).card) := inferInstance
  inferInstanceAs (Decidable (
    s.base.visited = Finset.univ ∧
    (∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ → (∀ x ∈ S, P.bar x ∈ S) →
      2 < (addGCutEdge P s.gCutCross s.base.curr s.base.head S).val) ∧
    (∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ →
      (∀ x ∈ S, ∀ y : Fin (2 * n), s.cycleHead y = s.cycleHead x → y ∈ S) →
      2 < (S.filter (fun x ↦ P.bar x ∉ S)).card)))

/-- Two-channel skeleton (`G` and `W`) CoS-GW layered DAG (`Fig_FLOP.pdf` panel b). -/
def cosGWGraph (n : ℕ) (P : Pairing n) (N : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    LayeredDAG (2 * n) (Option (CoSGWState n)) R where
  init x :=
    if hn : 0 < n then
      let v₀ : Fin (2 * n) := ⟨0, by omega⟩
      if x = some ⟨⟨v₀, v₀, {v₀}⟩, fun _ ↦ v₀, fun _ ↦ 0⟩ then 1 else 0
    else if x = none then 1 else 0
  weight l a b :=
    if l.val + 1 < 2 * n then match a, b with
      | some s, some s' =>
        (if cosGWStep P s false s'.base.curr = some s' then g s.base.curr s'.base.curr else 0) +
          (if cosGWStep P s true s'.base.curr = some s' then
            -(N : R) * g s.base.curr s.base.head else 0)
      | _, _ => 0
    else match a, b with
      | some s, none => if cosGWFinalPred P s then -(N : R) * g s.base.curr s.base.head else 0
      | _, _ => 0

private def chainCross {n : ℕ} (S : Finset (Fin (2 * n))) : List (Fin (2 * n)) → ℕ
  | a :: b :: rest => (if (a ∈ S) ≠ (b ∈ S) then 1 else 0) + chainCross S (b :: rest)
  | _ => 0

private def walkPrefixCross {n : ℕ} (S : Finset (Fin (2 * n))) (d₀ : Fin (2 * n))
    (cs : List (List (Fin (2 * n)))) : ℕ :=
  (cs.dropLast.map fun c ↦ chainCross S (c ++ [c.headD d₀])).sum + chainCross S (cs.getLastD [])

private theorem chainCross_snoc {n : ℕ} (S : Finset (Fin (2 * n))) (d₀ v' : Fin (2 * n)) :
    ∀ c : List (Fin (2 * n)), c ≠ [] →
      chainCross S (c ++ [v']) = chainCross S c + if (c.getLastD d₀ ∈ S) ≠ (v' ∈ S) then 1 else 0
  | [], hc => (hc rfl).elim
  | [a], _ => by simp [chainCross]
  | a :: b :: rest, _ => by
    have h1 : (a :: b :: rest) ++ [v'] = a :: ((b :: rest) ++ [v']) := rfl
    rw [h1]; change (if (a ∈ S) ≠ (b ∈ S) then 1 else 0) + chainCross S ((b :: rest) ++ [v']) = _
    rw [chainCross_snoc S d₀ v' (b :: rest) (by simp), ← add_assoc]; rfl

private theorem getLastD_snoc {α : Type*} :
    ∀ (l : List α) (d x : α), (l ++ [x]).getLastD d = x
  | [], _, _ => rfl
  | _ :: xs, _, x => by
    simp only [List.cons_append, List.getLastD_cons]; exact getLastD_snoc xs _ x

private theorem head_snoc {α : Type*} :
    ∀ (l : List α) (x : α) (hl : l ≠ []) (hlx : l ++ [x] ≠ []), (l ++ [x]).head hlx = l.head hl
  | [], _, hl, _ => (hl rfl).elim
  | _ :: _, _, _, _ => rfl

private theorem getLast_getLastD_eq_lastCycleCurr {n : ℕ} (hn : 0 < n) :
    ∀ (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []),
      (cs.getLast hcs).getLastD ⟨0, by omega⟩ = lastCycleCurr hn cs
  | [], hcs => (hcs rfl).elim
  | [c], _ => by rw [lastCycleCurr_singleton]; rfl
  | _ :: d :: ds, _ => by
    rw [lastCycleCurr_cons_cons, List.getLast_cons (by simp)]
    exact getLast_getLastD_eq_lastCycleCurr hn (d :: ds) (by simp)

private theorem getLast_headD_eq_lastCycleHead {n : ℕ} (hn : 0 < n)
    (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ []) :
    (cs.getLast hcs).headD ⟨0, by omega⟩ = lastCycleHead hn cs := by
  rw [lastCycleHead_eq_getLast hn cs hcs hne]
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (hne _ (List.getLast_mem hcs)); simp [hal]

private theorem walkPrefixCross_appendToLastCycle {n : ℕ} (S : Finset (Fin (2 * n))) (hn : 0 < n)
    (v' : Fin (2 * n)) (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ []) :
    walkPrefixCross S ⟨0, by omega⟩ (appendToLastCycle cs v') =
      walkPrefixCross S ⟨0, by omega⟩ cs +
        if (lastCycleCurr hn cs ∈ S) ≠ (v' ∈ S) then 1 else 0 := by
  dsimp only [walkPrefixCross]
  rw [appendToLastCycle_eq_dropLast cs v' hcs, List.dropLast_concat, getLastD_snoc]
  have hlastD : cs.getLastD [] = cs.getLast hcs := by
    conv_lhs => rw [← List.dropLast_append_getLast hcs]; exact getLastD_snoc cs.dropLast [] _
  rw [hlastD, chainCross_snoc S ⟨0, by omega⟩ v' _ (hne _ (List.getLast_mem hcs)),
    getLast_getLastD_eq_lastCycleCurr hn cs hcs, add_assoc]

private theorem walkPrefixCross_closeFinal {n : ℕ} (S : Finset (Fin (2 * n))) (hn : 0 < n)
    (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ []) :
    walkPrefixCross S ⟨0, by omega⟩ cs +
      (if (lastCycleCurr hn cs ∈ S) ≠ (lastCycleHead hn cs ∈ S) then 1 else 0) =
      (cs.map fun c ↦ chainCross S (c ++ [c.headD ⟨0, by omega⟩])).sum := by
  dsimp only [walkPrefixCross]
  have hlastD : cs.getLastD [] = cs.getLast hcs := by
    conv_lhs => rw [← List.dropLast_append_getLast hcs]; exact getLastD_snoc cs.dropLast [] _
  rw [hlastD, ← getLast_getLastD_eq_lastCycleCurr hn cs hcs,
    ← getLast_headD_eq_lastCycleHead hn cs hcs hne, add_assoc,
    ← chainCross_snoc S ⟨0, by omega⟩ _ _ (hne _ (List.getLast_mem hcs))]
  conv_rhs => rw [← List.dropLast_append_getLast hcs, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

private theorem walkPrefixCross_append_singleton {n : ℕ} (S : Finset (Fin (2 * n))) (hn : 0 < n)
    (v' : Fin (2 * n)) (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ []) :
    walkPrefixCross S ⟨0, by omega⟩ (cs ++ [[v']]) =
      walkPrefixCross S ⟨0, by omega⟩ cs +
        if (lastCycleCurr hn cs ∈ S) ≠ (lastCycleHead hn cs ∈ S) then 1 else 0 := by
  rw [walkPrefixCross_closeFinal S hn cs hcs hne]
  dsimp only [walkPrefixCross]; rw [List.dropLast_concat, getLastD_snoc]; simp [chainCross]

private theorem chainCross_loop_eq_sum {n : ℕ} (S : Finset (Fin (2 * n)))
    (σ : Equiv.Perm (Fin (2 * n))) (hd : Fin (2 * n)) :
    ∀ (l : List (Fin (2 * n))) (prev : Fin (2 * n)), (prev :: l).Nodup →
      (∀ i (hi : i + 1 < (prev :: l).length),
        σ (GetElem.getElem (prev :: l) i (by omega)) = GetElem.getElem (prev :: l) (i + 1) hi) →
      σ ((prev :: l).getLast (List.cons_ne_nil prev l)) = hd →
      chainCross S ((prev :: l) ++ [hd]) =
        ∑ x ∈ (prev :: l).toFinset, if (x ∈ S) ≠ (σ x ∈ S) then 1 else 0
  | [], prev, _, _, hlast => by
    simp only [List.getLast_singleton] at hlast; simp [chainCross, hlast]
  | b :: bs, prev, hnd, hstep, hlast => by
    have ih := chainCross_loop_eq_sum S σ hd bs b (List.nodup_cons.mp hnd).2
      (fun i hi ↦ hstep (i + 1) (Nat.succ_lt_succ hi)) hlast
    have hnot : prev ∉ (b :: bs).toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.mp hnd).1
    have h0 : σ prev = b := hstep 0 (by simp)
    rw [List.toFinset_cons, Finset.sum_insert hnot, ← ih, h0]; rfl

private theorem sum_closedChainCross_eq_cut {n : ℕ} (hn : 0 < n) (S : Finset (Fin (2 * n)))
    {cs : List (List (Fin (2 * n)))} (hp : IsCyclePartition n cs) :
    (cs.map fun c ↦ chainCross S (c ++ [c.headD ⟨0, by omega⟩])).sum =
      (S.filter (fun x ↦ cycleListPerm cs x ∉ S)).card +
        ((Finset.univ \ S).filter (fun x ↦ cycleListPerm cs x ∈ S)).card := by
  have huniv := isCyclePartition_univ hp; rw [isCyclePartition_def] at hp
  have hcyc : ∀ c ∈ cs, c ≠ [] → chainCross S (c ++ [c.headD ⟨0, by omega⟩]) =
      ∑ x ∈ c.toFinset, if (x ∈ S) ≠ (cycleListPerm cs x ∈ S) then 1 else 0 := by
    intro c hc hcne; have hc_nd := (List.nodup_flatten.mp hp.2.1).1 c hc
    cases c with
    | nil => exact (hcne rfl).elim
    | cons a rest =>
      refine chainCross_loop_eq_sum S (cycleListPerm cs) a rest a hc_nd (fun i hi ↦ ?_) ?_
      · have hn' := cycleListPerm_next cs hp.2.1 hc i (Nat.lt_of_succ_lt hi)
        simpa only [Nat.mod_eq_of_lt hi] using hn'
      · have hpos := List.length_pos_of_ne_nil (List.cons_ne_nil a rest)
        have hn' := cycleListPerm_next cs hp.2.1 hc ((a :: rest).length - 1)
          (Nat.sub_lt hpos Nat.one_pos)
        have hmod : ((a :: rest).length - 1 + 1) % (a :: rest).length = 0 := by
          rw [Nat.sub_add_cancel hpos, Nat.mod_self]
        rw [List.getLast_eq_getElem]; simpa only [hmod, List.getElem_cons_zero] using hn'
  have hsum : ∀ (l : List (List (Fin (2 * n)))), (∀ c ∈ l, c ∈ cs) → l.flatten.Nodup →
      (l.map fun c ↦ chainCross S (c ++ [c.headD ⟨0, by omega⟩])).sum =
        ∑ x ∈ l.flatten.toFinset,
          if (x ∈ S) ≠ (cycleListPerm cs x ∈ S) then 1 else 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons c ds ih =>
      intro hsub hnd; have hnd' := List.nodup_append.mp (List.flatten_cons ▸ hnd)
      have hdisj : Disjoint c.toFinset ds.flatten.toFinset :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          hnd'.2.2 x (List.mem_toFinset.mp h1) x (List.mem_toFinset.mp h2) rfl
      rw [List.map_cons, List.sum_cons, List.flatten_cons, List.toFinset_append,
        Finset.sum_union hdisj, ih (fun e he ↦ hsub e (List.mem_cons_of_mem c he)) hnd'.2.1,
        hcyc c (hsub c (List.mem_cons_self ..)) (hp.1 c (hsub c (List.mem_cons_self ..)))]
  rw [hsum cs (fun _ h ↦ h) hp.2.1, huniv]
  have hsplit : ∀ x : Fin (2 * n),
      (if (x ∈ S) ≠ (cycleListPerm cs x ∈ S) then 1 else 0) =
        (if x ∈ S ∧ cycleListPerm cs x ∉ S then 1 else 0) +
          (if x ∈ Finset.univ \ S ∧ cycleListPerm cs x ∈ S then 1 else 0) := fun x ↦ by
    by_cases hx : x ∈ S <;> by_cases hσ : cycleListPerm cs x ∈ S <;> simp [hx, hσ]
  have hcard (p : Fin (2 * n) → Prop) [DecidablePred p] :
      (∑ x : Fin (2 * n), if p x then 1 else 0) = (Finset.univ.filter p).card := by
    simp [Finset.sum_boole]
  rw [Finset.sum_congr rfl fun x _ ↦ hsplit x, Finset.sum_add_distrib, hcard, hcard]
  congr 1 <;> congr 1 <;> ext x <;> simp

private theorem evalStepSeq_cosGWStep_base {n : ℕ} (hn : 0 < n) (P : Pairing n) :
    ∀ {k : ℕ} (w : WalkStepSeq n k),
      (evalStepSeq ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩,
        fun _ ↦ ⟨0, by omega⟩, fun _ ↦ 0⟩ (cosGWStep P) w).map CoSGWState.base =
        evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩ (cos2Step P) w
  | 0, (_, _) => by rw [evalStepSeq_zero, evalStepSeq_zero]; split_ifs <;> rfl
  | k + 1, (v₀, steps) => by
    rw [evalStepSeq_succ, evalStepSeq_succ,
      ← evalStepSeq_cosGWStep_base hn P (v₀, Fin.init steps)]
    cases evalStepSeq _ (cosGWStep P) (v₀, Fin.init steps) with
    | none => rfl
    | some s =>
      dsimp only [Option.map_some, cosGWStep]
      cases cos2Step P s.base (steps (Fin.last k)).1 (steps (Fin.last k)).2 with
      | none => rfl | some _ => cases (steps (Fin.last k)).1 <;> rfl

private theorem evalStepSeq_cosGWStep_props {n : ℕ} (hn : 0 < n) (P : Pairing n) :
    ∀ {k : ℕ} (w : WalkStepSeq n k) (s : CoSGWState n),
      evalStepSeq ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩,
        fun _ ↦ ⟨0, by omega⟩, fun _ ↦ 0⟩ (cosGWStep P) w = some s →
      (∀ c ∈ walkCycles w, ∀ x ∈ c, ∀ hc : c ≠ [], s.cycleHead x = c.head hc) ∧
      (∀ S : Finset (Fin (2 * n)), S.Nonempty → S ≠ Finset.univ → (∀ x ∈ S, P.bar x ∈ S) →
        (s.gCutCross S).val = min 3 (walkPrefixCross S ⟨0, by omega⟩ (walkCycles w)))
  | 0, (v₀, steps), s, hev => by
    rw [evalStepSeq_zero] at hev; split_ifs at hev with hv₀
    injection hev with hs; subst hs; rw [walkCycles_zero]
    refine ⟨fun c hc x hx _ ↦ by simp only [List.mem_singleton] at hc; subst hc; simp [hv₀],
      fun S _ _ _ ↦ by simp [walkPrefixCross, chainCross]⟩
  | k + 1, (v₀, steps), s', hev => by
    rw [evalStepSeq_succ] at hev
    cases hprev : evalStepSeq _ (cosGWStep P) (v₀, Fin.init steps) with
    | none => rw [hprev] at hev; cases hev
    | some s =>
      rw [hprev] at hev
      have hbase : evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
          (cos2Step P) (v₀, Fin.init steps) = some s.base := by
        rw [← evalStepSeq_cosGWStep_base hn P, hprev]; rfl
      obtain ⟨hvis, hhead, hcurr, _⟩ := (evalStepSeq_cos2Step_spec hn P _).2 s.base hbase
      obtain ⟨ih_hd, ih_cross⟩ := evalStepSeq_cosGWStep_props hn P (v₀, Fin.init steps) s hprev
      obtain ⟨hne, hmem⟩ := walkCycles_nonempty (v₀, Fin.init steps)
      set cs := walkCycles (v₀, Fin.init steps); rcases hst : steps (Fin.last k) with ⟨b, v'⟩
      rw [hst] at hev; dsimp only [cosGWStep] at hev; rw [walkCycles_succ, hst]
      cases h2 : cos2Step P s.base b v' with
      | none => rw [h2] at hev; cases hev
      | some b' =>
        rw [h2] at hev
        have hv'_not : v' ∉ cs.flatten := by
          rw [← List.mem_toFinset, ← hvis]; cases b
          · exact ((cos2Step_false_eq_some_iff P s.base v' b').mp h2).1
          · exact ((cos2Step_true_eq_some_iff P s.base v' b').mp h2).1
        cases b <;> dsimp only at *
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hev ⊢; subst hev
          refine ⟨fun c hc x hx hc_ne ↦ ?_, fun S hSne hSu hSp ↦ ?_⟩
          · rw [mem_appendToLastCycle_iff cs hne] at hc; rcases hc with hc | rfl
            · have hx_ne : x ≠ v' := fun h ↦ hv'_not (h ▸ List.mem_flatten.mpr
                ⟨c, List.dropLast_subset _ hc, hx⟩)
              dsimp only; rw [Function.update_of_ne hx_ne]
              exact ih_hd c (List.dropLast_subset _ hc) x hx hc_ne
            · have hlast_ne := hmem _ (List.getLast_mem hne)
              rw [head_snoc _ v' hlast_ne hc_ne,
                ← lastCycleHead_eq_getLast hn cs hne hmem, ← hhead]
              dsimp only; rcases List.mem_append.mp hx with hx | hx
              · have hx_ne : x ≠ v' := fun h ↦ hv'_not (h ▸ List.mem_flatten.mpr
                  ⟨cs.getLast hne, List.getLast_mem hne, hx⟩)
                rw [Function.update_of_ne hx_ne, ih_hd _ (List.getLast_mem hne) x hx hlast_ne,
                  ← lastCycleHead_eq_getLast hn cs hne hmem, ← hhead]
              · simp only [List.mem_singleton] at hx; subst hx; simp
          · dsimp only [addGCutEdge]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hSne, hSu, hSp⟩).elim]
            dsimp only; rw [ih_cross S hSne hSu hSp,
              walkPrefixCross_appendToLastCycle S hn v' cs hne hmem, ← hcurr]; omega
        · simp only [↓reduceIte, Option.some.injEq] at hev ⊢; subst hev
          refine ⟨fun c hc x hx hc_ne ↦ ?_, fun S hSne hSu hSp ↦ ?_⟩
          · rcases List.mem_append.mp hc with hc | hc
            · have hx_ne : x ≠ v' := fun h ↦ hv'_not (h ▸ List.mem_flatten.mpr ⟨c, hc, hx⟩)
              dsimp only; rw [Function.update_of_ne hx_ne]; exact ih_hd c hc x hx hc_ne
            · simp only [List.mem_singleton] at hc; subst hc
              simp only [List.mem_singleton] at hx; subst hx; simp
          · dsimp only [addGCutEdge]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hSne, hSu, hSp⟩).elim]
            dsimp only; rw [ih_cross S hSne hSu hSp,
              walkPrefixCross_append_singleton S hn v' cs hne hmem, ← hcurr, ← hhead]; omega

private theorem pairwise_disjoint_mem_eq {α : Type*} {x : α} :
    ∀ {l : List (List α)}, l.Pairwise List.Disjoint →
      ∀ {c₁ c₂ : List α}, c₁ ∈ l → c₂ ∈ l → x ∈ c₁ → x ∈ c₂ → c₁ = c₂
  | [], _, _, _, h, _, _, _ => by cases h
  | a :: as, hpw, c₁, c₂, hc₁, hc₂, h1, h2 => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hc₁ with rfl | hc₁' <;> rcases List.mem_cons.mp hc₂ with rfl | hc₂'
    · rfl
    · exact (hpw.1 c₂ hc₂' h1 h2).elim
    · exact (hpw.1 c₁ hc₁' h2 h1).elim
    · exact pairwise_disjoint_mem_eq hpw.2 hc₁' hc₂' h1 h2

private theorem cosGWFinalPred_iff {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (w : WalkStepSeq n (2 * n - 1)) (s : CoSGWState n)
    (hev : evalStepSeq ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩,
      fun _ ↦ ⟨0, by omega⟩, fun _ ↦ 0⟩ (cosGWStep P) w = some s) :
    cosGWFinalPred P s ↔
      s.base.visited = Finset.univ ∧ IsSkeletonPerm P (cycleListPerm (walkCycles w)) := by
  have hbase : evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, {⟨0, by omega⟩}⟩
      (cos2Step P) w = some s.base := by rw [← evalStepSeq_cosGWStep_base hn P, hev]; rfl
  obtain ⟨_, hcan⟩ := (evalStepSeq_cos2Step_spec hn P w).1.mp ⟨s.base, hbase⟩
  obtain ⟨hvis_eq, hhead, hcurr, _⟩ := (evalStepSeq_cos2Step_spec hn P w).2 s.base hbase
  obtain ⟨hcy_hd, hg_cross⟩ := evalStepSeq_cosGWStep_props hn P w s hev
  obtain ⟨hne_w, hmem_w⟩ := walkCycles_nonempty w
  have mk_part : s.base.visited = Finset.univ →
      (∀ x : Fin (2 * n), x ∈ (walkCycles w).flatten) ∧
        IsCyclePartition n (walkCycles w) := fun hvis ↦ by
    have huniv : ∀ x : Fin (2 * n), x ∈ (walkCycles w).flatten := fun x ↦
      List.mem_toFinset.mp (hvis_eq ▸ hvis ▸ Finset.mem_univ x)
    have hlen : (walkCycles w).flatten.length = 2 * n := by
      rw [← List.toFinset_card_of_nodup hcan.nodup_flatten, ← hvis_eq, hvis,
        Finset.card_univ, Fintype.card_fin]
    exact ⟨huniv, (isCyclePartition_def n _).mpr ⟨hmem_w, hcan.nodup_flatten, hlen⟩⟩
  have hcut_val : ∀ (S : Finset (Fin (2 * n))) (hSne : S.Nonempty) (hSu : S ≠ Finset.univ)
      (hSp : ∀ x ∈ S, P.bar x ∈ S) (hpart : IsCyclePartition n (walkCycles w)),
      (addGCutEdge P s.gCutCross s.base.curr s.base.head S).val =
        min 3 ((S.filter (fun x ↦ cycleListPerm (walkCycles w) x ∉ S)).card +
          ((Finset.univ \ S).filter (fun x ↦ cycleListPerm (walkCycles w) x ∈ S)).card) := by
    intro S hSne hSu hSp hpart; dsimp only [addGCutEdge]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hSne, hSu, hSp⟩).elim]; dsimp only
    rw [hg_cross S hSne hSu hSp, hcurr, hhead, ← sum_closedChainCross_eq_cut hn S hpart,
      ← walkPrefixCross_closeFinal S hn _ hne_w hmem_w]; omega
  constructor
  · rintro ⟨hvis, hg, hw⟩; obtain ⟨huniv, hpart⟩ := mk_part hvis
    refine ⟨hvis, isCoS2CycleList_connected hn P hcan huniv, fun S hSne hSu hSp ↦ ?_,
      fun S hSne hSu hSσ ↦ ?_⟩
    · have hgS := hg S hSne hSu hSp; rw [hcut_val S hSne hSu hSp hpart] at hgS; omega
    · refine hw S hSne hSu fun x hxS y hyx ↦ ?_
      obtain ⟨cx, hcx, hxc⟩ := List.mem_flatten.mp (huniv x)
      obtain ⟨cy, hcy, hyc⟩ := List.mem_flatten.mp (huniv y)
      have hhd_eq : cx.head (hmem_w cx hcx) = cy.head (hmem_w cy hcy) := by
        rw [← hcy_hd cx hcx x hxc (hmem_w cx hcx), ← hcy_hd cy hcy y hyc (hmem_w cy hcy),
          hyx.symm]
      have hc_eq : cx = cy :=
        pairwise_disjoint_mem_eq (List.nodup_flatten.mp hcan.nodup_flatten).2
          hcx hcy (List.head_mem _) (by rw [hhd_eq]; exact List.head_mem _)
      subst hc_eq; obtain ⟨ix, hix, hix_eq⟩ := List.mem_iff_getElem.mp hxc
      obtain ⟨iy, hiy, hiy_eq⟩ := List.mem_iff_getElem.mp hyc
      have hpow := cycleListPerm_pow_cycle hcan.nodup_flatten hcx hix (cx.length - ix + iy)
      have hdiff : (ix + (cx.length - ix + iy)) % cx.length = iy := by
        rw [show ix + (cx.length - ix + iy) = iy + cx.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hiy]
      have hpow2 : GetElem.getElem cx ((ix + (cx.length - ix + iy)) % cx.length)
          (Nat.mod_lt _ (by omega)) = GetElem.getElem cx iy hiy := by simp only [hdiff]
      rw [hpow2, hix_eq] at hpow; rw [← hiy_eq, ← hpow]
      have hmem_pow : ∀ m : ℕ, ((cycleListPerm (walkCycles w)) ^ m) x ∈ S := fun m ↦ by
        induction m with
        | zero => simpa using hxS
        | succ m ihm => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]; exact hSσ _ ihm
      exact hmem_pow (cx.length - ix + iy)
  · rintro ⟨hvis, _, hg, hw⟩; obtain ⟨huniv, hpart⟩ := mk_part hvis
    refine ⟨hvis, fun S hSne hSu hSp ↦ ?_, fun S hSne hSu hSc ↦ ?_⟩
    · rw [hcut_val S hSne hSu hSp hpart]; have hgS := hg S hSne hSu hSp; omega
    · refine hw S hSne hSu fun x hxS ↦ ?_
      obtain ⟨cx, hcx, hxc⟩ := List.mem_flatten.mp (huniv x)
      obtain ⟨ix, hix, hix_eq⟩ := List.mem_iff_getElem.mp hxc
      have hnext := cycleListPerm_next (walkCycles w) hcan.nodup_flatten hcx ix hix
      rw [hix_eq] at hnext
      have hσx_mem : cycleListPerm (walkCycles w) x ∈ cx := by
        rw [hnext]; exact List.getElem_mem _
      exact hSc x hxS _ ((hcy_hd cx hcx _ hσx_mem (hmem_w cx hcx)).trans
        (hcy_hd cx hcx x hxc (hmem_w cx hcx)).symm)

/-- Dynamic-programming evaluation of the CoS-GW layered DAG (`Fig_FLOP.pdf` panel b)
equals the sum over two-channel (`G` and `W`) skeleton permutations. -/
theorem cosGWGraph_eval_eq_skeleton_sum (n : ℕ) (P : Pairing n)
    [DecidablePred (IsSkeletonPerm P)] (N : ℕ)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (cosGWGraph n P N g).totalVal =
      ∑ σ ∈ Finset.univ.filter (IsSkeletonPerm P),
        (Equiv.Perm.sign σ : R) * (N : R) ^ permNumCycles σ * permWeight g σ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htot : (cosGWGraph 0 P N g).totalVal = 1 := by
      rw [LayeredDAG.totalVal_def, show Fin.last (2 * 0) = 0 from rfl, Fintype.sum_option]
      simp [cosGWGraph]
    have hfilt : (Finset.univ.filter (IsSkeletonPerm P) : Finset (Equiv.Perm (Fin (2 * 0)))) =
        {1} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun _ ↦ Equiv.ext fun x ↦ Fin.elim0 x, fun h ↦ ?_⟩
      subst h
      rw [isSkeletonPerm_def, isConnectedPerm_def, isGIrreducible_def, isWIrreducible_def]
      exact ⟨fun x ↦ Fin.elim0 x, fun _ ⟨x, _⟩ _ _ ↦ Fin.elim0 x, fun _ ⟨x, _⟩ _ _ ↦ Fin.elim0 x⟩
    rw [htot, hfilt, Finset.sum_singleton, permNumCycles_zero_one, permWeight_def]; simp
  let v₀ : Fin (2 * n) := ⟨0, by omega⟩
  let s₀ : CoSGWState n := ⟨⟨v₀, v₀, {v₀}⟩, fun _ ↦ v₀, fun _ ↦ 0⟩
  rw [optionDAG_totalVal_eq_sum_walks hn (N : R) g s₀ (fun s ↦ s.base.curr) (fun s ↦ s.base.head)
    rfl rfl (cosGWStep P)
    (fun s b v' s' h ↦ by
      dsimp only [cosGWStep] at h; cases h2 : cos2Step P s.base b v' with
      | none => rw [h2] at h; cases h
      | some b' => rw [h2] at h; cases b <;> simp only [↓reduceIte, Bool.false_eq_true,
          Option.some.injEq] at h <;> subst h <;> exact cos2Step_curr P s.base _ v' b' h2)
    (fun s b v' s' h ↦ by
      dsimp only [cosGWStep] at h; cases h2 : cos2Step P s.base b v' with
      | none => rw [h2] at h; cases h
      | some b' => rw [h2] at h; cases b <;> simp only [↓reduceIte, Bool.false_eq_true,
          Option.some.injEq] at h <;> subst h <;> exact cos2Step_head P s.base _ v' b' h2)
    (fun s v' s' ⟨hf, ht⟩ ↦ by
      dsimp only [cosGWStep] at hf ht
      cases h2f : cos2Step P s.base false v' with
      | none => rw [h2f] at hf; cases hf
      | some bf => cases h2t : cos2Step P s.base true v' with
        | none => rw [h2t] at ht; cases ht
        | some bt =>
          rw [h2f] at hf; rw [h2t] at ht
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hf ht
          have hbase : bf = bt := congrArg CoSGWState.base (hf.trans ht.symm)
          subst hbase; exact cos2Step_disj P s.base v' bf ⟨h2f, h2t⟩)
    (cosGWFinalPred P) (cosGWGraph n P N g)
    (fun x ↦ by simp [cosGWGraph, hn, s₀, v₀]) (fun l hl s s' ↦ by simp [cosGWGraph, hl])
    (fun l hl a b ↦ by
      have hnot : ¬ l.val + 1 < 2 * n := by omega
      simp only [cosGWGraph, hnot, ↓reduceIte]; cases a <;> cases b <;> simp)
    (fun l b ↦ by simp only [cosGWGraph]; split_ifs <;> rfl)
    (fun l hl a ↦ by simp only [cosGWGraph, hl, ↓reduceIte])]
  refine sum_cos2Walks_eq_perm_sum hn P N g s₀ (cosGWStep P) (cosGWFinalPred P)
    (IsSkeletonPerm P) (fun w ↦ ?_) (fun _ h ↦ h.1)
  refine ⟨fun ⟨s, hev, hfin⟩ ↦ ?_, fun ⟨hcan, huniv, hskel⟩ ↦ ?_⟩
  · have hbase : evalStepSeq ⟨v₀, v₀, {v₀}⟩ (cos2Step P) w = some s.base := by
      rw [← evalStepSeq_cosGWStep_base hn P, hev]; rfl
    obtain ⟨hvis, hskel⟩ := (cosGWFinalPred_iff hn P w s hev).mp hfin
    exact ⟨((evalStepSeq_cos2Step_spec hn P w).1.mp ⟨s.base, hbase⟩).2, fun x ↦
      List.mem_toFinset.mp (((evalStepSeq_cos2Step_spec hn P w).2 s.base hbase).1 ▸
        hvis ▸ Finset.mem_univ x), hskel⟩
  · obtain ⟨sb, hevb⟩ := (evalStepSeq_cos2Step_spec hn P w).1.mpr
      ⟨walkCycles_head_zero_of_isCoS2 hcan, hcan⟩
    have hbeq := evalStepSeq_cosGWStep_base hn P w; rw [hevb] at hbeq
    obtain ⟨s, hev, hs_base⟩ : ∃ s, evalStepSeq s₀ (cosGWStep P) w = some s ∧ s.base = sb := by
      cases h : evalStepSeq s₀ (cosGWStep P) w with
      | none => rw [h] at hbeq; cases hbeq
      | some s => rw [h] at hbeq; exact ⟨s, rfl, Option.some.inj hbeq⟩
    have hvis : s.base.visited = Finset.univ := by
      rw [hs_base, ((evalStepSeq_cos2Step_spec hn P w).2 sb hevb).1]
      exact Finset.eq_univ_of_forall fun x ↦ List.mem_toFinset.mpr (huniv x)
    exact ⟨s, hev, (cosGWFinalPred_iff hn P w s hev).mpr ⟨hvis, hskel⟩⟩

/-! ### Order-2 CoS-GW witness: skeleton crossed 4-cycle vs RPA bubble, Fock, and Hartree -/

private theorem canonicalPairing2_bars :
    (canonicalPairing 2).bar 0 = 2 ∧ (canonicalPairing 2).bar 1 = 3 ∧
    (canonicalPairing 2).bar 2 = 0 ∧ (canonicalPairing 2).bar 3 = 1 :=
  ⟨Fin.ext (canonicalPairing_bar_lt (n := 2) 0 (by decide)),
   Fin.ext (canonicalPairing_bar_lt (n := 2) 1 (by decide)),
   Fin.ext (canonicalPairing_bar_ge (n := 2) 2 (by decide)),
   Fin.ext (canonicalPairing_bar_ge (n := 2) 3 (by decide))⟩

private theorem canonicalPairing2_pClosed {S : Finset (Fin 4)} (hne : S.Nonempty)
    (hnu : S ≠ Finset.univ) (hclosed : ∀ x ∈ S, (canonicalPairing 2).bar x ∈ S) :
    S = {0, 2} ∨ S = {1, 3} := by
  obtain ⟨b0, b1, b2, b3⟩ := canonicalPairing2_bars
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S
  · exfalso; apply hnu; ext x; fin_cases x <;> simp [h0, h1, b0 ▸ hclosed 0 h0, b1 ▸ hclosed 1 h1]
  · left; ext x; have h3 : (3 : Fin 4) ∉ S := fun h ↦ h1 (b3 ▸ hclosed 3 h)
    fin_cases x <;> simp [h0, h1, h3, b0 ▸ hclosed 0 h0]
  · right; ext x; have h2 : (2 : Fin 4) ∉ S := fun h ↦ h0 (b2 ▸ hclosed 2 h)
    fin_cases x <;> simp [h0, h1, h2, b1 ▸ hclosed 1 h1]
  · exfalso; obtain ⟨x, hx⟩ := hne; fin_cases x
    · exact h0 hx
    · exact h1 hx
    · exact h0 (b2 ▸ hclosed 2 hx)
    · exact h1 (b3 ▸ hclosed 3 hx)

private theorem cycleListPerm4_apply {a b c d : Fin 4} (hnd : ([[a, b, c, d]]).flatten.Nodup) :
    cycleListPerm [[a, b, c, d]] a = b ∧ cycleListPerm [[a, b, c, d]] b = c ∧
    cycleListPerm [[a, b, c, d]] c = d ∧ cycleListPerm [[a, b, c, d]] d = a :=
  ⟨by simpa using cycleListPerm_next _ hnd (List.mem_singleton.mpr rfl) 0 (by simp),
   by simpa using cycleListPerm_next _ hnd (List.mem_singleton.mpr rfl) 1 (by simp),
   by simpa using cycleListPerm_next _ hnd (List.mem_singleton.mpr rfl) 2 (by simp),
   by simpa using cycleListPerm_next _ hnd (List.mem_singleton.mpr rfl) 3 (by simp)⟩

private theorem fin4_connected_of_all_from0 {P : Pairing 2} {σ : Equiv.Perm (Fin 4)}
    (h1 : permPairRel P σ 0 1) (h2 : permPairRel P σ 0 2) (h3 : permPairRel P σ 0 3) :
    IsConnectedPerm P σ := by
  rw [isConnectedPerm_def]
  have h0 : ∀ x : Fin 4, permPairRel P σ 0 x := fun x ↦ by
    fin_cases x
    · rw [permPairRel_def]; exact Relation.EqvGen.refl 0
    · exact h1
    · exact h2
    · exact h3
  exact fun x y ↦ permPairRel_trans (permPairRel_symm (h0 x)) (h0 y)

private theorem fin4_gIrred_pair {σ : Equiv.Perm (Fin 4)} {A B : Finset (Fin 4)}
    (hcA : A.card = 2) (hcB : B.card = 2) (hdisj : Disjoint A B)
    (hAB : ∀ x ∈ A, σ x ∈ B) (hBA : ∀ y ∈ B, σ y ∈ A) :
    2 < (A.filter (fun x ↦ σ x ∉ A)).card +
      ((Finset.univ \ A).filter (fun x ↦ σ x ∈ A)).card := by
  have h1 : A ⊆ A.filter (fun x ↦ σ x ∉ A) := fun x hx ↦
    Finset.mem_filter.mpr ⟨hx, Finset.disjoint_right.mp hdisj (hAB x hx)⟩
  have h2 : B ⊆ (Finset.univ \ A).filter (fun x ↦ σ x ∈ A) := fun y hy ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj hy⟩, hBA y hy⟩
  have c1 := hcA ▸ Finset.card_le_card h1; have c2 := hcB ▸ Finset.card_le_card h2; omega

private theorem fin4_gIrred_of_vals {σ : Equiv.Perm (Fin 4)}
    (h0 : σ 0 = 1 ∨ σ 0 = 3) (h1 : σ 1 = 0 ∨ σ 1 = 2)
    (h2 : σ 2 = 1 ∨ σ 2 = 3) (h3 : σ 3 = 0 ∨ σ 3 = 2) :
    IsGIrreducible (canonicalPairing 2) σ := by
  intro S hne hnu hcl
  have h02_to : ∀ x ∈ ({0, 2} : Finset (Fin 4)), σ x ∈ ({1, 3} : Finset (Fin 4)) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> [rcases h0 with h | h; rcases h2 with h | h] <;> simp [h]
  have h13_to : ∀ x ∈ ({1, 3} : Finset (Fin 4)), σ x ∈ ({0, 2} : Finset (Fin 4)) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> [rcases h1 with h | h; rcases h3 with h | h] <;> simp [h]
  rcases canonicalPairing2_pClosed hne hnu hcl with rfl | rfl
  · exact fin4_gIrred_pair (by decide) (by decide) (by decide) h02_to h13_to
  · exact fin4_gIrred_pair (by decide) (by decide) (by decide) h13_to h02_to

private theorem fin4_wIrred_of_4cycle (P : Pairing 2) {σ : Equiv.Perm (Fin 4)}
    (a b c : Fin 4) (h0 : σ 0 = a) (ha : σ a = b) (hb : σ b = c) (hc : σ c = 0)
    (hall : ∀ x : Fin 4, x = 0 ∨ x = a ∨ x = b ∨ x = c) : IsWIrreducible P σ := by
  intro S hne hnu hclosed; exfalso; apply hnu; ext x
  suffices h0S : (0 : Fin 4) ∈ S by
    have a1 := h0 ▸ hclosed 0 h0S; have a2 := ha ▸ hclosed a a1; have a3 := hb ▸ hclosed b a2
    rcases hall x with rfl | rfl | rfl | rfl <;> simp [h0S, a1, a2, a3]
  obtain ⟨y, hy⟩ := hne
  rcases hall y with hy0 | hya | hyb | hyc
  · exact hy0 ▸ hy
  · exact hc ▸ hclosed c (hb ▸ hclosed b (ha ▸ hclosed a (hya ▸ hy)))
  · exact hc ▸ hclosed c (hb ▸ hclosed b (hyb ▸ hy))
  · exact hc ▸ hclosed c (hyc ▸ hy)

private theorem fin4_gIrred_not_02 {σ : Equiv.Perm (Fin 4)}
    (hg : IsGIrreducible (canonicalPairing 2) σ) :
    ∀ x ∈ ({0, 2} : Finset (Fin 4)), σ x ∉ ({0, 2} : Finset (Fin 4)) := fun x hx hσx ↦ by
  have hg02 := hg {0, 2} (by simp) (by decide) fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [canonicalPairing2_bars]
  refine absurd hg02
    (not_lt_of_ge (Nat.le_trans (add_le_add (b := 1) (d := 1) ?_ ?_) (by decide)))
  · have hsub : ({0, 2} : Finset (Fin 4)).filter (fun y ↦ σ y ∉ ({0, 2} : Finset (Fin 4))) ⊆
        ({0, 2} : Finset (Fin 4)).erase x := fun y hy ↦
      Finset.mem_erase.mpr ⟨fun hxy ↦ (Finset.mem_filter.mp hy).2 (hxy ▸ hσx),
        (Finset.mem_filter.mp hy).1⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hx]; decide)
  · have himg : ((Finset.univ \ ({0, 2} : Finset (Fin 4))).filter
        (fun y ↦ σ y ∈ ({0, 2} : Finset (Fin 4)))).image σ ⊆
        ({0, 2} : Finset (Fin 4)).erase (σ x) := by
      intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter, Finset.mem_sdiff] at hy
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hy.1.2 ((σ.injective heq) ▸ hx), hy.2⟩
    rw [← Finset.card_image_of_injective _ σ.injective]
    exact (Finset.card_le_card himg).trans (by rw [Finset.card_erase_of_mem hσx]; decide)

private theorem fin4_wIrred_no2 (P : Pairing 2) {σ : Equiv.Perm (Fin 4)}
    (hw : IsWIrreducible P σ) (x : Fin 4) : σ (σ x) ≠ x := fun hx ↦ by
  have hne_pair : ({x, σ x} : Finset (Fin 4)) ≠ Finset.univ := fun heq ↦ by
    have hc := congrArg Finset.card heq
    have hle : ({x, σ x} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two; simp at hc; omega
  have hcut := hw {x, σ x} (by simp) hne_pair fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [hx]
  have hle : (({x, σ x} : Finset (Fin 4)).filter
      (fun y ↦ P.bar y ∉ ({x, σ x} : Finset (Fin 4)))).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans Finset.card_le_two
  omega

/-- Order-2 witness: the crossed 4-cycle `(0 1 2 3)` is a genuine `G`- and `W`-irreducible
skeleton diagram under `canonicalPairing 2`. -/
theorem cosGW_n2_crossed_skeleton :
    IsSkeletonPerm (canonicalPairing 2) (cycleListPerm [[(0 : Fin 4), 1, 2, 3]]) := by
  obtain ⟨hs0, hs1, hs2, hs3⟩ :=
    cycleListPerm4_apply (by decide : ([[(0 : Fin 4), 1, 2, 3]]).flatten.Nodup)
  exact ⟨fin4_connected_of_all_from0 (permPairRel_step hs0)
      (permPairRel_trans (permPairRel_step hs0) (permPairRel_step hs1))
      (permPairRel_symm (permPairRel_step hs3)),
    fin4_gIrred_of_vals (Or.inl hs0) (Or.inr hs1) (Or.inr hs2) (Or.inl hs3),
    fin4_wIrred_of_4cycle _ 1 2 3 hs0 hs1 hs2 hs3 fun x ↦ by fin_cases x <;> decide⟩

/-- Order-2 witness: the RPA bubble `(0 1)(2 3)` is connected and `G`-irreducible, but
`W`-reducible across the 2-interaction cut `{0, 1}`. -/
theorem cosGW_n2_rpa_bubble :
    IsConnectedPerm (canonicalPairing 2) (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ∧
    IsGIrreducible (canonicalPairing 2) (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ∧
    ¬ IsWIrreducible (canonicalPairing 2) (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have ⟨hs0, hs1, hs2, hs3⟩ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 3 ∧ σ 3 = 2 := by decide
  obtain ⟨b0, b1, _, _⟩ := canonicalPairing2_bars
  exact ⟨fin4_connected_of_all_from0 (permPairRel_step hs0) (b0 ▸ permPairRel_bar 0)
      (permPairRel_trans (permPairRel_step hs0) (b1 ▸ permPairRel_bar 1)),
    fin4_gIrred_of_vals (Or.inl hs0) (Or.inl hs1) (Or.inr hs2) (Or.inr hs3),
    fun hw ↦ absurd (by rw [hs0, hs1]) (fin4_wIrred_no2 _ hw 0)⟩

/-- Order-2 witness: the 4-cycle `(0 1 3 2)` is connected and `W`-irreducible, but `G`-reducible
across the 2-propagator self-energy cut `{0, 2}`. -/
theorem cosGW_n2_fock_4cycle :
    IsConnectedPerm (canonicalPairing 2) (cycleListPerm [[(0 : Fin 4), 1, 3, 2]]) ∧
    ¬ IsGIrreducible (canonicalPairing 2) (cycleListPerm [[(0 : Fin 4), 1, 3, 2]]) ∧
    IsWIrreducible (canonicalPairing 2) (cycleListPerm [[(0 : Fin 4), 1, 3, 2]]) := by
  obtain ⟨hs0, hs1, hs3, hs2⟩ :=
    cycleListPerm4_apply (by decide : ([[(0 : Fin 4), 1, 3, 2]]).flatten.Nodup)
  exact ⟨fin4_connected_of_all_from0 (permPairRel_step hs0)
      (permPairRel_symm (permPairRel_step hs2))
      (permPairRel_trans (permPairRel_step hs0) (permPairRel_step hs1)),
    fun hg ↦ fin4_gIrred_not_02 hg 2 (by simp) (by rw [hs2]; decide),
    fin4_wIrred_of_4cycle _ 1 3 2 hs0 hs1 hs3 hs2 fun x ↦ by fin_cases x <;> decide⟩

/-- Order-2 witness: the Hartree tadpole diagram `(0)(1)(2 3)` is connected, yet both
`G`-reducible (across `{0, 2}`) and `W`-reducible (across `{0}`). -/
theorem cosGW_n2_hartree :
    IsConnectedPerm (canonicalPairing 2) (Equiv.swap (2 : Fin 4) 3) ∧
    ¬ IsGIrreducible (canonicalPairing 2) (Equiv.swap (2 : Fin 4) 3) ∧
    ¬ IsWIrreducible (canonicalPairing 2) (Equiv.swap (2 : Fin 4) 3) := by
  have hs0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have hs2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  obtain ⟨b0, b1, _, _⟩ := canonicalPairing2_bars
  exact ⟨fin4_connected_of_all_from0
      (permPairRel_trans (b0 ▸ permPairRel_bar 0)
        (permPairRel_trans (permPairRel_step hs2) (permPairRel_symm (b1 ▸ permPairRel_bar 1))))
      (b0 ▸ permPairRel_bar 0)
      (permPairRel_trans (b0 ▸ permPairRel_bar 0) (permPairRel_step hs2)),
    fun hg ↦ fin4_gIrred_not_02 hg 0 (by simp) (by rw [hs0]; decide),
    fun hw ↦ absurd (by rw [hs0, hs0]) (fin4_wIrred_no2 _ hw 0)⟩

/-- Exact `n = 2` evaluation of `cosGWGraph` under `canonicalPairing 2`: only the two crossed
4-cycles `(0 1 2 3)` and `(0 3 2 1)` survive two-channel skeleton irreducibility. -/
theorem cosGWGraph_n2_eval (N : ℕ) {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) :
    (cosGWGraph 2 (canonicalPairing 2) N g).totalVal =
      -(N : R) * (g 0 1 * g 1 2 * g 2 3 * g 3 0 + g 0 3 * g 3 2 * g 2 1 * g 1 0) := by
  rw [cosGWGraph_eval_eq_skeleton_sum 2 (canonicalPairing 2) N g]
  let σ₁ : Equiv.Perm (Fin (2 * 2)) := cycleListPerm [[(0 : Fin (2 * 2)), 1, 2, 3]]
  let σ₂ : Equiv.Perm (Fin (2 * 2)) := cycleListPerm [[(0 : Fin (2 * 2)), 3, 2, 1]]
  have h1 := cycleListPerm4_apply (by decide : ([[(0 : Fin 4), 1, 2, 3]]).flatten.Nodup)
  have h2 := cycleListPerm4_apply (by decide : ([[(0 : Fin 4), 3, 2, 1]]).flatten.Nodup)
  have hskel₂ : IsSkeletonPerm (canonicalPairing 2) σ₂ :=
    ⟨fin4_connected_of_all_from0 (permPairRel_symm (permPairRel_step h2.2.2.2))
        (permPairRel_trans (permPairRel_step h2.1) (permPairRel_step h2.2.1))
        (permPairRel_step h2.1),
      fin4_gIrred_of_vals (Or.inr h2.1) (Or.inl h2.2.2.2) (Or.inl h2.2.2.1) (Or.inr h2.2.1),
      fin4_wIrred_of_4cycle _ 3 2 1 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
        fun x ↦ by fin_cases x <;> decide⟩
  have hfilt : Finset.univ.filter (IsSkeletonPerm (canonicalPairing 2)) = {σ₁, σ₂} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨_, hg, hw⟩ ↦ ?_, fun h ↦ h.elim (· ▸ cosGW_n2_crossed_skeleton) (· ▸ hskel₂)⟩
    have hno2 := fin4_wIrred_no2 (canonicalPairing 2) hw; have hnot02 := fin4_gIrred_not_02 hg
    have h13 : ∀ y : Fin 4, y ∉ ({0, 2} : Finset (Fin 4)) → y = 1 ∨ y = 3 :=
      fun y hy ↦ by fin_cases y <;> simp_all
    have h0_13 := h13 (σ 0) (hnot02 0 (by simp)); have h2_13 := h13 (σ 2) (hnot02 2 (by simp))
    have hex2 : ∀ y : Fin 4, y ≠ 0 → y ≠ 1 → y ≠ 3 → y = 2 :=
      fun y _ _ _ ↦ Fin.ext (by have := y.isLt; omega)
    have hex0 : ∀ y : Fin 4, y ≠ 1 → y ≠ 2 → y ≠ 3 → y = 0 :=
      fun y _ _ _ ↦ Fin.ext (by have := y.isLt; omega)
    rcases h0_13 with hs0 | hs0
    · left; refine Equiv.ext fun x ↦ ?_
      have hs2 : σ 2 = 3 := h2_13.resolve_left fun h ↦
        absurd (σ.injective (hs0.trans h.symm)) (by decide)
      have hs1 : σ 1 = 2 := hex2 (σ 1) (hs0 ▸ hno2 0)
        (fun h ↦ absurd (σ.injective (h.trans hs0.symm)) (by decide))
        (fun h ↦ absurd (σ.injective (h.trans hs2.symm)) (by decide))
      have hs3 : σ 3 = 0 := hex0 (σ 3)
        (fun h ↦ absurd (σ.injective (h.trans hs0.symm)) (by decide))
        (fun h ↦ absurd (σ.injective (h.trans hs1.symm)) (by decide))
        (fun h ↦ absurd (σ.injective (h.trans hs2.symm)) (by decide))
      fin_cases x
      · exact hs0.trans h1.1.symm
      · exact hs1.trans h1.2.1.symm
      · exact hs2.trans h1.2.2.1.symm
      · exact hs3.trans h1.2.2.2.symm
    · right; refine Equiv.ext fun x ↦ ?_
      have hs2 : σ 2 = 1 := h2_13.resolve_right fun h ↦
        absurd (σ.injective (hs0.trans h.symm)) (by decide)
      have hs3 : σ 3 = 2 := hex2 (σ 3) (hs0 ▸ hno2 0)
        (fun h ↦ absurd (σ.injective (h.trans hs2.symm)) (by decide))
        (fun h ↦ absurd (σ.injective (h.trans hs0.symm)) (by decide))
      have hs1 : σ 1 = 0 := hex0 (σ 1)
        (fun h ↦ absurd (σ.injective (h.trans hs2.symm)) (by decide))
        (fun h ↦ absurd (σ.injective (h.trans hs3.symm)) (by decide))
        (fun h ↦ absurd (σ.injective (h.trans hs0.symm)) (by decide))
      fin_cases x
      · exact hs0.trans h2.1.symm
      · exact hs1.trans h2.2.2.2.symm
      · exact hs2.trans h2.2.2.1.symm
      · exact hs3.trans h2.2.1.symm
  have hne12 : σ₁ ≠ σ₂ := fun heq ↦ by
    have := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 0) heq; rw [h1.1, h2.1] at this; cases this
  have hnum1 : permNumCycles σ₁ = 1 := by
    have hcan1 : IsCanonicalCycleList [[(0 : Fin (2 * 2)), 1, 2, 3]] := by
      rw [isCanonicalCycleList_def]; exact ⟨by simp, by decide, by decide, by simp⟩
    rw [permNumCycles_def, permCycles_cycleListPerm hcan1 (fun x ↦ by fin_cases x <;> simp)]; rfl
  have hnum2 : permNumCycles σ₂ = 1 := by
    have hcan2 : IsCanonicalCycleList [[(0 : Fin (2 * 2)), 3, 2, 1]] := by
      rw [isCanonicalCycleList_def]; exact ⟨by simp, by decide, by decide, by simp⟩
    rw [permNumCycles_def, permCycles_cycleListPerm hcan2 (fun x ↦ by fin_cases x <;> simp)]; rfl
  have hsign1 : Equiv.Perm.sign σ₁ = (-1 : ℤˣ) :=
    Units.ext (by have h := sign_perm_eq σ₁; rw [hnum1] at h; simpa using h)
  have hsign2 : Equiv.Perm.sign σ₂ = (-1 : ℤˣ) :=
    Units.ext (by have h := sign_perm_eq σ₂; rw [hnum2] at h; simpa using h)
  rw [hfilt, Finset.sum_insert (by simp [hne12]), Finset.sum_singleton, hsign1, hsign2, hnum1,
    hnum2, permWeight_def, permWeight_def, Fin.prod_univ_four, Fin.prod_univ_four,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, pow_one]; ring

end

end Papers.arxiv_2309_13774
