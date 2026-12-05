module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Luo, Scott Sallinen, Matei Ripeanu,
   "Maximum Flow on Highly Dynamic Graphs", arXiv:2311.07016, https://arxiv.org/abs/2311.07016.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07016.Invariants

import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Global Relabeling, Shortest-Path Distance Bounds, and Optimizations

This module formalizes the mathematical properties of the Section 4.6 optimizations and the
disconnected-subgraph global relabeling behavior of Section 4.2 in Juntong Luo, Scott Sallinen,
and Matei Ripeanu, *"Maximum Flow on Highly Dynamic Graphs"* (`arXiv:2311.07016`).

## Main definitions

- `Papers.arxiv_2311_07016.resDist`: shortest-path distance in the residual graph `G_f`
  (`main.tex:166,482`).
- `Papers.arxiv_2311_07016.relabelUpPos`, `relabelDownStepPos`, `globalRelabelPos`:
  phases `P_relabel-up` and `P_relabel-down` for positive heights (`main.tex:488-495`).
- `Papers.arxiv_2311_07016.relabelUpNeg`, `relabelDownStepNeg`, `globalRelabelNeg`:
  phases `P_relabel-up` and `P_relabel-down` for negative heights (`main.tex:260,488-495`).

## Main results

- `Papers.arxiv_2311_07016.height_le_resDist_sink`,
  `Papers.arxiv_2311_07016.height_le_source_add_resDist`, and
  `Papers.arxiv_2311_07016.negHeight_le_length_of_path_avoiding_sink`: heights never
  overestimate residual shortest-path distances (`main.tex:166,482`).
- `Papers.arxiv_2311_07016.globalRelabelPos_spec` and
  `Papers.arxiv_2311_07016.globalRelabelPos_optimal`: positive global relabeling converges in
  `|V|` rounds to the pointwise optimal valid positive height function (`main.tex:482,493-494`).
- `Papers.arxiv_2311_07016.globalRelabelNeg_invariant`,
  `Papers.arxiv_2311_07016.globalRelabelNeg_optimal`, and
  `Papers.arxiv_2311_07016.globalRelabelNeg_eq_top_of_unreachable`: negative global relabeling
  converges in `|V|` rounds to the pointwise optimal `NegHeightInvariant` labeling and assigns
  `h_-(v) = ⊤` (`∞`) to every vertex unreachable from `s` and `t` (`main.tex:260,493-494`).
- `Papers.arxiv_2311_07016.initialHeight_top_no_pull` and
  `Papers.arxiv_2311_07016.skip_unneeded_heights`: soundness of the initial-height `∞` and
  skip-unneeded-heights optimizations (`main.tex:475-476,497-498`).
-/

public section

namespace Papers.arxiv_2311_07016

open Cslib.Algorithms.Lean.MaxFlow

section ResidualDistance

variable {V : Type*}

/-- Shortest-path distance from `u` to `w` in the residual graph `G_f` (or `⊤` if `w` is not
residually reachable from `u`) (`main.tex:166,482`). -/
noncomputable def resDist {N : Network V} (f : DynamicPreflow N) (u w : V) : ℕ∞ :=
  ⨅ (p : List V)
    (_ : p.head? = some u ∧ p.getLast? = some w ∧ ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2),
    ((pathArcs p).length : ℕ∞)

/-- Any residual path from `u` to `w` gives an upper bound on `resDist f u w`. -/
theorem resDist_le_of_path {N : Network V} (f : DynamicPreflow N) {p : List V} {u w : V}
    (hu : p.head? = some u) (hw : p.getLast? = some w)
    (hp : ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2) :
    resDist f u w ≤ ((pathArcs p).length : ℕ∞) :=
  iInf₂_le p ⟨hu, hw, hp⟩

/-- Residual distance from any vertex to itself is `0`. -/
@[simp]
theorem resDist_self {N : Network V} (f : DynamicPreflow N) (u : V) :
    resDist f u u = 0 := by
  refine le_antisymm ?_ zero_le
  have h := resDist_le_of_path f (p := [u]) rfl rfl (by simp [pathArcs])
  simpa [pathArcs] using h

/-- `resDist f u w` is finite if and only if `w` is residually reachable from `u`. -/
theorem resDist_lt_top_iff {N : Network V} (f : DynamicPreflow N) (u w : V) :
    resDist f u w < ⊤ ↔ f.ResReachable u w := by
  constructor
  · intro hlt
    by_contra hnot
    have htop : resDist f u w = ⊤ := by
      unfold resDist
      rw [iInf₂_eq_top]
      intro p ⟨hu, hw, hp⟩
      exfalso
      exact hnot ((f.resReachable_iff u w).mpr (reflTransGen_of_pathArcs hu hw hp))
    exact ne_of_lt hlt htop
  · intro hr
    obtain ⟨p, hu, hw, hp⟩ := exists_list_of_reflTransGen ((f.resReachable_iff u w).mp hr)
    exact lt_of_le_of_lt (resDist_le_of_path f hu hw hp) (ENat.natCast_lt_top _)

/-- Under Invariant 2b, `h(u) ≤ h(w) + resDist f u w` for all `u, w` (`main.tex:166,482`). -/
theorem height_le_add_resDist {N : Network V} {f : DynamicPreflow N} {h : V → ℕ∞}
    (h2b : Invariant2b f h) (u w : V) :
    h u ≤ h w + resDist f u w := by
  unfold resDist
  rw [ENat.add_iInf₂]
  refine le_iInf₂ fun p ⟨hu, hw, hp⟩ => height_le_add_length_of_path h2b hu hw hp

/-- **Height Non-Overestimation to Sink** (`main.tex:166,482`, Section 4.6):
Under Invariants 2a and 2b, `h(v)` never overestimates the shortest-path distance from `v` to
`t` in `G_f`. -/
theorem height_le_resDist_sink [Fintype V] {N : Network V} {f : DynamicPreflow N} {h : V → ℕ∞}
    (h2a : Invariant2a N h) (h2b : Invariant2b f h) (v : V) :
    h v ≤ resDist f v N.t := by
  have hle := height_le_add_resDist h2b v N.t
  simpa only [h2a.sink, zero_add] using hle

/-- **Height Non-Overestimation to Source** (`main.tex:166,482`):
Under Invariant 2b, `h(v) ≤ h(s) + resDist f v s`. -/
theorem height_le_source_add_resDist {N : Network V} {f : DynamicPreflow N} {h : V → ℕ∞}
    (h2b : Invariant2b f h) (v : V) :
    h v ≤ h N.s + resDist f v N.s :=
  height_le_add_resDist h2b v N.s

/-- **Negative-Height Non-Overestimation Along Paths Avoiding `t`** (`main.tex:256,482`):
Under `NegHeightInvariant`, along any residual walk `p` from `u` to `v` whose arc targets avoid
`t`, we have `h_-(v) ≤ h_-(u) + len(p)`. -/
theorem negHeight_le_length_of_path_avoiding_sink [Fintype V] {N : Network V}
    {f : DynamicPreflow N} {hNeg : V → ℕ∞} (hInv : NegHeightInvariant f hNeg) :
    ∀ {p : List V} {u v : V},
      p.head? = some u → p.getLast? = some v →
      (∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2 ∧ e.2 ≠ N.t) →
      hNeg v ≤ hNeg u + ((pathArcs p).length : ℕ∞)
  | [], _, _, hu, _, _ => by simp at hu
  | [x], u, v, hu, hv, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hu; subst hv
      simp [pathArcs]
  | a :: b :: rest, u, v, hu, hv, hp => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      have hv' : (b :: rest).getLast? = some v := by
        simpa only [List.getLast?_cons_cons] using hv
      have hab : 0 < f.resCap a b ∧ b ≠ N.t := hp (a, b) (by simp [pathArcs])
      have hrest : ∀ e ∈ pathArcs (b :: rest), 0 < f.resCap e.1 e.2 ∧ e.2 ≠ N.t :=
        fun e he => hp e (by simp [pathArcs, he])
      have ih := negHeight_le_length_of_path_avoiding_sink hInv rfl hv' hrest
      have hstep : hNeg b ≤ hNeg a + 1 := hInv.le_add_one b hab.2 a hab.1
      have hlen : (pathArcs (a :: b :: rest)).length = (pathArcs (b :: rest)).length + 1 := by
        simp [pathArcs]
      rw [hlen, Nat.cast_add, Nat.cast_one]
      calc hNeg v ≤ hNeg b + ((pathArcs (b :: rest)).length : ℕ∞) := ih
        _ ≤ (hNeg a + 1) + ((pathArcs (b :: rest)).length : ℕ∞) := add_le_add_left hstep _
        _ = hNeg a + (((pathArcs (b :: rest)).length : ℕ∞) + 1) := by ac_rfl

/-- Under `NegHeightInvariant`, `h_-(v)` never overestimates the length of any residual walk from
`s` to `v` whose arc targets avoid `t` (`main.tex:256,482`). -/
theorem negHeight_le_length_from_source [Fintype V] {N : Network V}
    {f : DynamicPreflow N} {hNeg : V → ℕ∞} (hInv : NegHeightInvariant f hNeg)
    {p : List V} {v : V}
    (hs : p.head? = some N.s) (hv : p.getLast? = some v)
    (hp : ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2 ∧ e.2 ≠ N.t) :
    hNeg v ≤ ((pathArcs p).length : ℕ∞) := by
  have hle := negHeight_le_length_of_path_avoiding_sink hInv hs hv hp
  simpa only [hInv.source_zero, zero_add] using hle

end ResidualDistance

section GlobalRelabeling

variable {V : Type*} [Fintype V]

/-- Helper: on a finite set `S`, the infimum of `g : α → ℕ∞` plus `1` bounds `a` whenever `a` is
bounded by `g w + 1` for all `w ∈ S`. -/
private theorem le_finset_inf_add_one {α : Type*} (S : Finset α) (g : α → ℕ∞) (a : ℕ∞)
    (h : ∀ w ∈ S, a ≤ g w + 1) : a ≤ S.inf g + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_mem_eq_inf S hne g
    rw [hmin]
    exact h w₀ hw₀

/-- Helper: if `S.inf g + 1 < ⊤`, then some element `w ∈ S` attains `S.inf g`. -/
private theorem exists_mem_eq_finset_inf_of_lt_top {α : Type*} (S : Finset α) (g : α → ℕ∞)
    (hlt : S.inf g + 1 < ⊤) : ∃ w ∈ S, S.inf g = g w := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp at hlt
  · exact Finset.exists_mem_eq_inf S hne g

/-- **Phase `P_relabel-up` for Positive Heights** (`main.tex:493`, Section 4.6):
Sets `h(t) = 0`, `h(s) = |V|`, `h(v) = 0` for every vertex with negative excess `e(v) < 0`,
and `h(v) = ⊤` (`∞`) elsewhere. -/
noncomputable def relabelUpPos [DecidableEq V] {N : Network V} (f : DynamicPreflow N) (v : V) :
    ℕ∞ :=
  if v = N.t then 0
  else if v = N.s then (Fintype.card V : ℕ∞)
  else if f.excess v < 0 then 0
  else ⊤

/-- One synchronous relaxation round of **Phase `P_relabel-down` for Positive Heights**
(`main.tex:494`): normal vertices lower their height via `restoreHeightInvariant` against all
residual out-neighbors, while `s` and `t` keep their fixed heights. -/
noncomputable def relabelDownStepPos [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (h : V → ℕ∞) (v : V) : ℕ∞ :=
  if IsNormal N v then
    min (h v) ((Finset.univ.filter (fun w => 0 < f.resCap v w)).inf h + 1)
  else h v

private theorem relabelDownStepPos_normal [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (h : V → ℕ∞) {v : V} (hv : IsNormal N v) :
    relabelDownStepPos f h v =
      min (h v) ((Finset.univ.filter (fun w => 0 < f.resCap v w)).inf h + 1) := by
  simp [relabelDownStepPos, hv]

private theorem relabelDownStepPos_nonnormal [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) (h : V → ℕ∞) {v : V} (hv : ¬ IsNormal N v) :
    relabelDownStepPos f h v = h v := by
  simp [relabelDownStepPos, hv]

/-- **Global Relabeling (Positive Heights)** (`main.tex:488-495`):
Executes `P_relabel-up` followed by `|V|` rounds of `P_relabel-down`. -/
noncomputable def globalRelabelPos [DecidableEq V] {N : Network V} (f : DynamicPreflow N) :
    V → ℕ∞ :=
  (relabelDownStepPos f)^[Fintype.card V] (relabelUpPos f)

private theorem relabelDownStepPos_le [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (h : V → ℕ∞) (v : V) :
    relabelDownStepPos f h v ≤ h v := by
  by_cases hv : IsNormal N v
  · rw [relabelDownStepPos_normal f h hv]
    exact min_le_left _ _
  · rw [relabelDownStepPos_nonnormal f h hv]

private theorem relabelDownStepPos_iter_le_of_le [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) {j k : ℕ} (hjk : j ≤ k) (v : V) :
    (relabelDownStepPos f)^[k] (relabelUpPos f) v ≤
      (relabelDownStepPos f)^[j] (relabelUpPos f) v := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact (relabelDownStepPos_le f _ v).trans ih

private theorem relabelDownStepPos_iter_nonnormal [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) {v : V} (hv : ¬ IsNormal N v) :
    ∀ k : ℕ, (relabelDownStepPos f)^[k] (relabelUpPos f) v = relabelUpPos f v
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', relabelDownStepPos_nonnormal f _ hv]
      exact relabelDownStepPos_iter_nonnormal f hv k

private theorem relabelDownStepPos_iter_le_of_path [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) :
    ∀ {p : List V} {u w : V} {k : ℕ},
      p.head? = some u → p.getLast? = some w →
      (∀ e ∈ pathArcs p, IsNormal N e.1 ∧ 0 < f.resCap e.1 e.2) →
      (pathArcs p).length ≤ k →
      (relabelDownStepPos f)^[k] (relabelUpPos f) u ≤
        relabelUpPos f w + ((pathArcs p).length : ℕ∞)
  | [], _, _, _, hu, _, _, _ => by simp at hu
  | [x], u, w, k, hu, hw, _, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hu; subst hw
      simpa [pathArcs] using relabelDownStepPos_iter_le_of_le f (Nat.zero_le k) x
  | a :: b :: rest, u, w, k, hu, hw, hp, hlen => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      have hlen_eq : (pathArcs (a :: b :: rest)).length = (pathArcs (b :: rest)).length + 1 := by
        simp [pathArcs]
      cases k with
      | zero => simp [pathArcs] at hlen
      | succ k' =>
          have hlen' : (pathArcs (b :: rest)).length ≤ k' := by omega
          have hw' : (b :: rest).getLast? = some w := by
            simpa only [List.getLast?_cons_cons] using hw
          have hab := hp (a, b) (by simp [pathArcs])
          have hrest : ∀ e ∈ pathArcs (b :: rest), IsNormal N e.1 ∧ 0 < f.resCap e.1 e.2 :=
            fun e he => hp e (by simp [pathArcs, he])
          have ih := relabelDownStepPos_iter_le_of_path f rfl hw' hrest hlen'
          rw [Function.iterate_succ_apply', relabelDownStepPos_normal f _ hab.1]
          have hmem : b ∈ Finset.univ.filter (fun z => 0 < f.resCap a z) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.2⟩
          rw [hlen_eq, Nat.cast_add, Nat.cast_one]
          calc min _ _
              ≤ (Finset.univ.filter (fun z => 0 < f.resCap a z)).inf
                  ((relabelDownStepPos f)^[k'] (relabelUpPos f)) + 1 := min_le_right _ _
            _ ≤ (relabelDownStepPos f)^[k'] (relabelUpPos f) b + 1 :=
                  add_le_add_left (Finset.inf_le hmem) 1
            _ ≤ (relabelUpPos f w + ((pathArcs (b :: rest)).length : ℕ∞)) + 1 :=
                  add_le_add_left ih 1
            _ = relabelUpPos f w + (((pathArcs (b :: rest)).length : ℕ∞) + 1) := add_assoc _ _ _

private theorem relabelDownStepPos_iter_witness [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) :
    ∀ (k : ℕ) (v : V),
      (relabelDownStepPos f)^[k] (relabelUpPos f) v < ⊤ →
      ∃ (p : List V) (w : V),
        p.head? = some v ∧ p.getLast? = some w ∧
        (∀ e ∈ pathArcs p, IsNormal N e.1 ∧ 0 < f.resCap e.1 e.2) ∧
        (relabelDownStepPos f)^[k] (relabelUpPos f) v =
          relabelUpPos f w + ((pathArcs p).length : ℕ∞)
  | 0, v, _ =>
      ⟨[v], v, rfl, rfl, by simp [pathArcs], by simp [pathArcs]⟩
  | k + 1, v, hlt => by
      rw [Function.iterate_succ_apply'] at hlt ⊢
      by_cases hnorm : IsNormal N v
      · rw [relabelDownStepPos_normal f _ hnorm] at hlt ⊢
        let hk := (relabelDownStepPos f)^[k] (relabelUpPos f)
        let m := (Finset.univ.filter (fun w => 0 < f.resCap v w)).inf hk + 1
        change min (hk v) m < ⊤ at hlt
        by_cases hcmp : hk v ≤ m
        · rw [min_eq_left hcmp] at hlt ⊢
          exact relabelDownStepPos_iter_witness f k v hlt
        · have hcmp' : m ≤ hk v := le_of_not_ge hcmp
          rw [min_eq_right hcmp'] at hlt ⊢
          obtain ⟨b, hbmem, hbmin⟩ := exists_mem_eq_finset_inf_of_lt_top _ _ hlt
          have hrc : 0 < f.resCap v b := (Finset.mem_filter.mp hbmem).2
          have hblt : hk b < ⊤ := by
            have h1 : hk b + 1 < ⊤ := by simpa [m, hbmin] using hlt
            exact (ENat.add_lt_top.mp h1).1
          obtain ⟨q, w, hqhead, hqlast, hqarcs, hqeq⟩ :=
            relabelDownStepPos_iter_witness f k b hblt
          cases q with
          | nil => simp at hqhead
          | cons b' rest =>
              have hbb : b' = b := Option.some.inj (by simpa using hqhead)
              subst hbb
              refine ⟨v :: b' :: rest, w, rfl, ?_, ?_, ?_⟩
              · simpa only [List.getLast?_cons_cons] using hqlast
              · intro e he
                simp only [pathArcs, List.mem_cons] at he
                rcases he with rfl | hmem
                · exact ⟨hnorm, hrc⟩
                · exact hqarcs e hmem
              · have hlen : (pathArcs (v :: b' :: rest)).length =
                    (pathArcs (b' :: rest)).length + 1 := by simp [pathArcs]
                rw [hlen, Nat.cast_add, Nat.cast_one]
                dsimp only [m]
                rw [hbmin]
                dsimp only [hk]
                rw [hqeq, add_assoc]
      · rw [relabelDownStepPos_nonnormal f _ hnorm] at hlt ⊢
        exact relabelDownStepPos_iter_witness f k v hlt

/-- **Fixed-Point Convergence of Positive Global Relabeling in `|V|` Rounds** (`main.tex:494`):
After `|V|` rounds of `P_relabel-down`, one further round leaves `globalRelabelPos f` unchanged. -/
theorem globalRelabelPos_fixed [DecidableEq V] {N : Network V} (f : DynamicPreflow N) (v : V) :
    relabelDownStepPos f (globalRelabelPos f) v = globalRelabelPos f v := by
  refine le_antisymm (relabelDownStepPos_le f _ v) ?_
  by_cases htop : relabelDownStepPos f (globalRelabelPos f) v = ⊤
  · rw [htop]; exact le_top
  · have hlt : (relabelDownStepPos f)^[Fintype.card V + 1] (relabelUpPos f) v < ⊤ := by
      rw [Function.iterate_succ_apply']
      exact lt_top_iff_ne_top.mpr htop
    obtain ⟨p, w, hhead, hlast, harcs, heq⟩ :=
      relabelDownStepPos_iter_witness f (Fintype.card V + 1) v hlt
    let q := loopErase p
    have hqhead : q.head? = some v := (head?_loopErase p).trans hhead
    have hqlast : q.getLast? = some w := (getLast?_loopErase p).trans hlast
    have hqnodup : q.Nodup := nodup_loopErase p
    have hqne : q ≠ [] := by intro hnil; simp [hnil] at hqhead
    have hqarcs : ∀ e ∈ pathArcs q, IsNormal N e.1 ∧ 0 < f.resCap e.1 e.2 :=
      fun e he => harcs e (mem_pathArcs_loopErase he)
    have hqlen_le_card : (pathArcs q).length ≤ Fintype.card V := by
      have h1 := length_pathArcs_add_one hqne
      have h2 := hqnodup.length_le_card
      omega
    have hqlen_le_p : (pathArcs q).length ≤ (pathArcs p).length := by
      have hpne : p ≠ [] := by intro hnil; simp [hnil] at hhead
      have h1 := length_pathArcs_add_one hqne
      have h2 := length_pathArcs_add_one hpne
      have h3 : q.length ≤ p.length := length_loopErase_le p
      omega
    have hbound := relabelDownStepPos_iter_le_of_path f hqhead hqlast hqarcs hqlen_le_card
    calc globalRelabelPos f v
        ≤ relabelUpPos f w + ((pathArcs q).length : ℕ∞) := hbound
      _ ≤ relabelUpPos f w + ((pathArcs p).length : ℕ∞) :=
            add_le_add_right (Nat.cast_le.mpr hqlen_le_p) _
      _ = (relabelDownStepPos f)^[Fintype.card V + 1] (relabelUpPos f) v := heq.symm
      _ = relabelDownStepPos f (globalRelabelPos f) v :=
            congrFun (Function.iterate_succ_apply' (relabelDownStepPos f) (Fintype.card V)
              (relabelUpPos f)) v

/-- **Positive Global Relabeling Correctness** (`main.tex:493-494`, Section 4.6):
`globalRelabelPos f` satisfies `h(t) = 0`, `h(s) = |V|` (when `s ≠ t`), `h(v) = 0` for every
normal vertex with `e(v) < 0`, and Invariant 2b at every normal vertex. -/
theorem globalRelabelPos_spec [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (hst : N.s ≠ N.t) :
    globalRelabelPos f N.t = 0 ∧
      globalRelabelPos f N.s = (Fintype.card V : ℕ∞) ∧
      (∀ v, IsNormal N v → f.excess v < 0 → globalRelabelPos f v = 0) ∧
      (∀ v w, IsNormal N v → 0 < f.resCap v w →
        globalRelabelPos f v ≤ globalRelabelPos f w + 1) := by
  have hnt : ¬ IsNormal N N.t := fun h => h.ne_sink rfl
  have hns : ¬ IsNormal N N.s := fun h => h.ne_source rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold globalRelabelPos
    rw [relabelDownStepPos_iter_nonnormal f hnt]
    simp [relabelUpPos]
  · unfold globalRelabelPos
    rw [relabelDownStepPos_iter_nonnormal f hns]
    simp [relabelUpPos, hst]
  · intro v hv hneg
    refine le_antisymm ?_ zero_le
    have hle := relabelDownStepPos_iter_le_of_le f (Nat.zero_le (Fintype.card V)) v
    simpa [globalRelabelPos, relabelUpPos, hv.ne_sink, hv.ne_source, hneg] using hle
  · intro v w hv hrc
    have hfix := globalRelabelPos_fixed f v
    rw [← hfix, relabelDownStepPos_normal f _ hv]
    have hmem : w ∈ Finset.univ.filter (fun z => 0 < f.resCap v z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hrc⟩
    exact (min_le_right _ _).trans (add_le_add_left (Finset.inf_le hmem) 1)

/-- **Optimality of Positive Global Relabeling** (`main.tex:482,493-494`):
`globalRelabelPos f` is the pointwise *largest* (optimal) height function satisfying
`h(t) = 0`, `h(s) ≤ |V|`, `h(v) = 0` when `e(v) < 0`, and Invariant 2b at all normal vertices. -/
theorem globalRelabelPos_optimal [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    {h : V → ℕ∞} (ht : h N.t = 0) (hs : h N.s ≤ (Fintype.card V : ℕ∞))
    (hneg : ∀ v, IsNormal N v → f.excess v < 0 → h v = 0)
    (h2b : ∀ v w, IsNormal N v → 0 < f.resCap v w → h v ≤ h w + 1) :
    ∀ v, h v ≤ globalRelabelPos f v := by
  have hiter : ∀ k v, h v ≤ (relabelDownStepPos f)^[k] (relabelUpPos f) v := by
    intro k
    induction k with
    | zero =>
        intro v
        simp only [Function.iterate_zero, id_eq]
        unfold relabelUpPos
        split_ifs with h1 h2 h3
        · rw [h1, ht]
        · rw [h2]; exact hs
        · rw [hneg v (isNormal_iff.mpr ⟨h2, h1⟩) h3]
        · exact le_top
    | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply']
        by_cases hnorm : IsNormal N v
        · rw [relabelDownStepPos_normal f _ hnorm]
          refine le_min (ih v) ?_
          refine le_finset_inf_add_one _ _ _ fun w hw => ?_
          have hrc : 0 < f.resCap v w := (Finset.mem_filter.mp hw).2
          exact (h2b v w hnorm hrc).trans (add_le_add_left (ih w) 1)
        · rw [relabelDownStepPos_nonnormal f _ hnorm]
          exact ih v
  exact hiter (Fintype.card V)

/-- **Phase `P_relabel-up` for Negative Heights** (`main.tex:493`, Section 4.6):
Sets `h_-(s) = 0`, `h_-(t) = |V|`, and `h_-(v) = ⊤` (`∞`) for all normal vertices (including
those with `e(v) < 0`). -/
noncomputable def relabelUpNeg [DecidableEq V] {N : Network V} (v : V) : ℕ∞ :=
  if v = N.s then 0
  else if v = N.t then (Fintype.card V : ℕ∞)
  else ⊤

/-- One synchronous relaxation round of **Phase `P_relabel-down` for Negative Heights**
(`main.tex:494`): normal vertices lower `h_-(v)` via `restoreHeightInvariant` against all
residual in-neighbors, while `s` and `t` keep their fixed heights. -/
noncomputable def relabelDownStepNeg [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (hNeg : V → ℕ∞) (v : V) : ℕ∞ :=
  if IsNormal N v then
    min (hNeg v) ((Finset.univ.filter (fun w => 0 < f.resCap w v)).inf hNeg + 1)
  else hNeg v

private theorem relabelDownStepNeg_normal [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (hNeg : V → ℕ∞) {v : V} (hv : IsNormal N v) :
    relabelDownStepNeg f hNeg v =
      min (hNeg v) ((Finset.univ.filter (fun w => 0 < f.resCap w v)).inf hNeg + 1) := by
  simp [relabelDownStepNeg, hv]

private theorem relabelDownStepNeg_nonnormal [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) (hNeg : V → ℕ∞) {v : V} (hv : ¬ IsNormal N v) :
    relabelDownStepNeg f hNeg v = hNeg v := by
  simp [relabelDownStepNeg, hv]

/-- **Global Relabeling (Negative Heights)** (`main.tex:260,488-495`):
Executes `P_relabel-up` followed by `|V|` rounds of `P_relabel-down` for negative heights. -/
noncomputable def globalRelabelNeg [DecidableEq V] {N : Network V} (f : DynamicPreflow N) :
    V → ℕ∞ :=
  (relabelDownStepNeg f)^[Fintype.card V] (relabelUpNeg (N := N))

private theorem relabelDownStepNeg_le [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (hNeg : V → ℕ∞) (v : V) :
    relabelDownStepNeg f hNeg v ≤ hNeg v := by
  by_cases hv : IsNormal N v
  · rw [relabelDownStepNeg_normal f hNeg hv]
    exact min_le_left _ _
  · rw [relabelDownStepNeg_nonnormal f hNeg hv]

private theorem relabelDownStepNeg_iter_le_of_le [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) {j k : ℕ} (hjk : j ≤ k) (v : V) :
    (relabelDownStepNeg f)^[k] (relabelUpNeg (N := N)) v ≤
      (relabelDownStepNeg f)^[j] (relabelUpNeg (N := N)) v := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact (relabelDownStepNeg_le f _ v).trans ih

private theorem relabelDownStepNeg_iter_nonnormal [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) {v : V} (hv : ¬ IsNormal N v) :
    ∀ k : ℕ, (relabelDownStepNeg f)^[k] (relabelUpNeg (N := N)) v = relabelUpNeg (N := N) v
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', relabelDownStepNeg_nonnormal f _ hv]
      exact relabelDownStepNeg_iter_nonnormal f hv k

private theorem relabelDownStepNeg_iter_le_of_path [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) :
    ∀ {p : List V} {u w : V} {k : ℕ},
      p.head? = some u → p.getLast? = some w →
      (∀ e ∈ pathArcs p, IsNormal N e.1 ∧ 0 < f.resCap e.2 e.1) →
      (pathArcs p).length ≤ k →
      (relabelDownStepNeg f)^[k] (relabelUpNeg (N := N)) u ≤
        relabelUpNeg (N := N) w + ((pathArcs p).length : ℕ∞)
  | [], _, _, _, hu, _, _, _ => by simp at hu
  | [x], u, w, k, hu, hw, _, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hu; subst hw
      simpa [pathArcs] using relabelDownStepNeg_iter_le_of_le f (Nat.zero_le k) x
  | a :: b :: rest, u, w, k, hu, hw, hp, hlen => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      have hlen_eq : (pathArcs (a :: b :: rest)).length = (pathArcs (b :: rest)).length + 1 := by
        simp [pathArcs]
      cases k with
      | zero => simp [pathArcs] at hlen
      | succ k' =>
          have hlen' : (pathArcs (b :: rest)).length ≤ k' := by omega
          have hw' : (b :: rest).getLast? = some w := by
            simpa only [List.getLast?_cons_cons] using hw
          have hab := hp (a, b) (by simp [pathArcs])
          have hrest : ∀ e ∈ pathArcs (b :: rest), IsNormal N e.1 ∧ 0 < f.resCap e.2 e.1 :=
            fun e he => hp e (by simp [pathArcs, he])
          have ih := relabelDownStepNeg_iter_le_of_path f rfl hw' hrest hlen'
          rw [Function.iterate_succ_apply', relabelDownStepNeg_normal f _ hab.1]
          have hmem : b ∈ Finset.univ.filter (fun z => 0 < f.resCap z a) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.2⟩
          rw [hlen_eq, Nat.cast_add, Nat.cast_one]
          calc min _ _
              ≤ (Finset.univ.filter (fun z => 0 < f.resCap z a)).inf
                  ((relabelDownStepNeg f)^[k'] (relabelUpNeg (N := N))) + 1 := min_le_right _ _
            _ ≤ (relabelDownStepNeg f)^[k'] (relabelUpNeg (N := N)) b + 1 :=
                  add_le_add_left (Finset.inf_le hmem) 1
            _ ≤ (relabelUpNeg (N := N) w + ((pathArcs (b :: rest)).length : ℕ∞)) + 1 :=
                  add_le_add_left ih 1
            _ = relabelUpNeg (N := N) w + (((pathArcs (b :: rest)).length : ℕ∞) + 1) :=
                  add_assoc _ _ _

private theorem relabelDownStepNeg_iter_witness [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) :
    ∀ (k : ℕ) (v : V),
      (relabelDownStepNeg f)^[k] (relabelUpNeg (N := N)) v < ⊤ →
      ∃ (p : List V) (w : V),
        p.head? = some v ∧ p.getLast? = some w ∧
        (∀ e ∈ pathArcs p, IsNormal N e.1 ∧ 0 < f.resCap e.2 e.1) ∧
        (w = N.s ∨ w = N.t) ∧
        (relabelDownStepNeg f)^[k] (relabelUpNeg (N := N)) v =
          relabelUpNeg (N := N) w + ((pathArcs p).length : ℕ∞)
  | 0, v, hlt => by
      simp only [Function.iterate_zero, id_eq] at hlt ⊢
      have hterm : v = N.s ∨ v = N.t := by
        unfold relabelUpNeg at hlt
        split_ifs at hlt with h1 h2
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd hlt (lt_irrefl _)
      exact ⟨[v], v, rfl, rfl, by simp [pathArcs], hterm, by simp [pathArcs]⟩
  | k + 1, v, hlt => by
      rw [Function.iterate_succ_apply'] at hlt ⊢
      by_cases hnorm : IsNormal N v
      · rw [relabelDownStepNeg_normal f _ hnorm] at hlt ⊢
        let hk := (relabelDownStepNeg f)^[k] (relabelUpNeg (N := N))
        let m := (Finset.univ.filter (fun w => 0 < f.resCap w v)).inf hk + 1
        change min (hk v) m < ⊤ at hlt
        by_cases hcmp : hk v ≤ m
        · rw [min_eq_left hcmp] at hlt ⊢
          exact relabelDownStepNeg_iter_witness f k v hlt
        · have hcmp' : m ≤ hk v := le_of_not_ge hcmp
          rw [min_eq_right hcmp'] at hlt ⊢
          obtain ⟨b, hbmem, hbmin⟩ := exists_mem_eq_finset_inf_of_lt_top _ _ hlt
          have hrc : 0 < f.resCap b v := (Finset.mem_filter.mp hbmem).2
          have hblt : hk b < ⊤ := by
            have h1 : hk b + 1 < ⊤ := by simpa [m, hbmin] using hlt
            exact (ENat.add_lt_top.mp h1).1
          obtain ⟨q, w, hqhead, hqlast, hqarcs, hterm, hqeq⟩ :=
            relabelDownStepNeg_iter_witness f k b hblt
          cases q with
          | nil => simp at hqhead
          | cons b' rest =>
              have hbb : b' = b := Option.some.inj (by simpa using hqhead)
              subst hbb
              refine ⟨v :: b' :: rest, w, rfl, ?_, ?_, hterm, ?_⟩
              · simpa only [List.getLast?_cons_cons] using hqlast
              · intro e he
                simp only [pathArcs, List.mem_cons] at he
                rcases he with rfl | hmem
                · exact ⟨hnorm, hrc⟩
                · exact hqarcs e hmem
              · have hlen : (pathArcs (v :: b' :: rest)).length =
                    (pathArcs (b' :: rest)).length + 1 := by simp [pathArcs]
                rw [hlen, Nat.cast_add, Nat.cast_one]
                dsimp only [m]
                rw [hbmin]
                dsimp only [hk]
                rw [hqeq, add_assoc]
      · rw [relabelDownStepNeg_nonnormal f _ hnorm] at hlt ⊢
        exact relabelDownStepNeg_iter_witness f k v hlt

/-- **Fixed-Point Convergence of Negative Global Relabeling in `|V|` Rounds** (`main.tex:494`). -/
theorem globalRelabelNeg_fixed [DecidableEq V] {N : Network V} (f : DynamicPreflow N) (v : V) :
    relabelDownStepNeg f (globalRelabelNeg f) v = globalRelabelNeg f v := by
  refine le_antisymm (relabelDownStepNeg_le f _ v) ?_
  by_cases htop : relabelDownStepNeg f (globalRelabelNeg f) v = ⊤
  · rw [htop]; exact le_top
  · have hlt : (relabelDownStepNeg f)^[Fintype.card V + 1] (relabelUpNeg (N := N)) v < ⊤ := by
      rw [Function.iterate_succ_apply']
      exact lt_top_iff_ne_top.mpr htop
    obtain ⟨p, w, hhead, hlast, harcs, _, heq⟩ :=
      relabelDownStepNeg_iter_witness f (Fintype.card V + 1) v hlt
    let q := loopErase p
    have hqhead : q.head? = some v := (head?_loopErase p).trans hhead
    have hqlast : q.getLast? = some w := (getLast?_loopErase p).trans hlast
    have hqnodup : q.Nodup := nodup_loopErase p
    have hqne : q ≠ [] := by intro hnil; simp [hnil] at hqhead
    have hqarcs : ∀ e ∈ pathArcs q, IsNormal N e.1 ∧ 0 < f.resCap e.2 e.1 :=
      fun e he => harcs e (mem_pathArcs_loopErase he)
    have hqlen_le_card : (pathArcs q).length ≤ Fintype.card V := by
      have h1 := length_pathArcs_add_one hqne
      have h2 := hqnodup.length_le_card
      omega
    have hqlen_le_p : (pathArcs q).length ≤ (pathArcs p).length := by
      have hpne : p ≠ [] := by intro hnil; simp [hnil] at hhead
      have h1 := length_pathArcs_add_one hqne
      have h2 := length_pathArcs_add_one hpne
      have h3 : q.length ≤ p.length := length_loopErase_le p
      omega
    have hbound := relabelDownStepNeg_iter_le_of_path f hqhead hqlast hqarcs hqlen_le_card
    calc globalRelabelNeg f v
        ≤ relabelUpNeg (N := N) w + ((pathArcs q).length : ℕ∞) := hbound
      _ ≤ relabelUpNeg (N := N) w + ((pathArcs p).length : ℕ∞) :=
            add_le_add_right (Nat.cast_le.mpr hqlen_le_p) _
      _ = (relabelDownStepNeg f)^[Fintype.card V + 1] (relabelUpNeg (N := N)) v := heq.symm
      _ = relabelDownStepNeg f (globalRelabelNeg f) v :=
            congrFun (Function.iterate_succ_apply' (relabelDownStepNeg f) (Fintype.card V)
              (relabelUpNeg (N := N))) v

/-- **Negative Global Relabeling Correctness** (`main.tex:256,493-494`):
`globalRelabelNeg f` satisfies `NegHeightInvariant f` whenever `s ≠ t`. -/
theorem globalRelabelNeg_invariant [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (hst : N.s ≠ N.t) :
    NegHeightInvariant f (globalRelabelNeg f) := by
  have hns : ¬ IsNormal N N.s := fun h => h.ne_source rfl
  have hnt : ¬ IsNormal N N.t := fun h => h.ne_sink rfl
  have hs0 : globalRelabelNeg f N.s = 0 := by
    unfold globalRelabelNeg
    rw [relabelDownStepNeg_iter_nonnormal f hns]
    simp [relabelUpNeg]
  have htcard : globalRelabelNeg f N.t = (Fintype.card V : ℕ∞) := by
    unfold globalRelabelNeg
    rw [relabelDownStepNeg_iter_nonnormal f hnt]
    simp [relabelUpNeg, hst.symm]
  refine ⟨hs0, le_of_eq htcard.symm, fun v hvt w hrc => ?_⟩
  by_cases hvs : v = N.s
  · rw [hvs, hs0]
    exact zero_le
  · have hv : IsNormal N v := isNormal_iff.mpr ⟨hvs, hvt⟩
    have hfix := globalRelabelNeg_fixed f v
    rw [← hfix, relabelDownStepNeg_normal f _ hv]
    have hmem : w ∈ Finset.univ.filter (fun z => 0 < f.resCap z v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hrc⟩
    exact (min_le_right _ _).trans (add_le_add_left (Finset.inf_le hmem) 1)

/-- **Optimality of Negative Global Relabeling** (`main.tex:482,493-494`):
`globalRelabelNeg f` is the pointwise *largest* (optimal) negative-height labeling satisfying
`h_-(s) = 0`, `h_-(t) ≤ |V|`, and `NegHeightInvariant f`. -/
theorem globalRelabelNeg_optimal [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    {hNeg : V → ℕ∞} (hInv : NegHeightInvariant f hNeg)
    (ht : hNeg N.t ≤ (Fintype.card V : ℕ∞)) :
    ∀ v, hNeg v ≤ globalRelabelNeg f v := by
  have hiter : ∀ k v, hNeg v ≤ (relabelDownStepNeg f)^[k] (relabelUpNeg (N := N)) v := by
    intro k
    induction k with
    | zero =>
        intro v
        simp only [Function.iterate_zero, id_eq]
        unfold relabelUpNeg
        split_ifs with h1 h2
        · rw [h1, hInv.source_zero]
        · rw [h2]; exact ht
        · exact le_top
    | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply']
        by_cases hnorm : IsNormal N v
        · rw [relabelDownStepNeg_normal f _ hnorm]
          refine le_min (ih v) ?_
          refine le_finset_inf_add_one _ _ _ fun w hw => ?_
          have hrc : 0 < f.resCap w v := (Finset.mem_filter.mp hw).2
          exact (hInv.le_add_one v hnorm.ne_sink w hrc).trans (add_le_add_left (ih w) 1)
        · rw [relabelDownStepNeg_nonnormal f _ hnorm]
          exact ih v
  exact hiter (Fintype.card V)

omit [Fintype V] in
/-- Reversing a path with `0 < f.resCap e.2 e.1` yields residual reachability in the forward
direction `w ⇝ u`. -/
private theorem resReachable_of_rev_path {N : Network V} (f : DynamicPreflow N) :
    ∀ {p : List V} {u w : V},
      p.head? = some u → p.getLast? = some w →
      (∀ e ∈ pathArcs p, 0 < f.resCap e.2 e.1) →
      f.ResReachable w u
  | [], _, _, hu, _, _ => by simp at hu
  | [x], u, w, hu, hw, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hu; subst hw
      exact (f.resReachable_iff _ _).mpr Relation.ReflTransGen.refl
  | a :: b :: rest, u, w, hu, hw, hp => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      have hw' : (b :: rest).getLast? = some w := by
        simpa only [List.getLast?_cons_cons] using hw
      have hab : 0 < f.resCap b a := hp (a, b) (by simp [pathArcs])
      have hrest : ∀ e ∈ pathArcs (b :: rest), 0 < f.resCap e.2 e.1 :=
        fun e he => hp e (by simp [pathArcs, he])
      have ih := resReachable_of_rev_path f rfl hw' hrest
      exact (f.resReachable_iff w a).mpr
        (Relation.ReflTransGen.tail ((f.resReachable_iff w b).mp ih) hab)

/-- **Disconnected Subgraph `h_-(v) = ∞` Theorem** (`main.tex:260`, Section 4.2 & 4.6):
When global relabeling completes, every vertex `v` that is not residually reachable from either
`s` or `t` (in particular, every vertex in a subgraph disconnected from `s` and `t`) receives
`globalRelabelNeg f v = ⊤` (`∞`), pinning negative excess in place so positive excess is pulled
toward it and cancels out. -/
theorem globalRelabelNeg_eq_top_of_unreachable [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) {v : V}
    (hs : ¬ f.ResReachable N.s v) (ht : ¬ f.ResReachable N.t v) :
    globalRelabelNeg f v = ⊤ := by
  by_contra hne
  have hlt : globalRelabelNeg f v < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨p, w, hhead, hlast, harcs, hterm, _⟩ :=
    relabelDownStepNeg_iter_witness f (Fintype.card V) v hlt
  have hreach : f.ResReachable w v :=
    resReachable_of_rev_path f hhead hlast (fun e he => (harcs e he).2)
  rcases hterm with rfl | rfl
  · exact hs hreach
  · exact ht hreach

/-- Corollary for a graph-disconnected component `C` disjoint from `{s, t}` (`main.tex:258-260`):
if no residual arc enters `C` from outside `C`, every vertex in `C` receives `h_-(v) = ⊤` after
global relabeling. -/
theorem globalRelabelNeg_eq_top_of_disconnected [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) (C : Finset V)
    (hsC : N.s ∉ C) (htC : N.t ∉ C)
    (hnoIn : ∀ u ∉ C, ∀ v ∈ C, f.resCap u v ≤ 0)
    {v : V} (hvC : v ∈ C) :
    globalRelabelNeg f v = ⊤ := by
  have hnotReach : ∀ x ∉ C, ¬ f.ResReachable x v := by
    intro x hxC hreach
    have hr := (f.resReachable_iff x v).mp hreach
    obtain ⟨p, hhead, hlast, harcs⟩ := exists_list_of_reflTransGen hr
    obtain ⟨e, he, he1, he2⟩ :=
      exists_mem_pathArcs_boundary (fun z => z ∉ C) hhead hlast hxC (not_not.mpr hvC)
    have hpos := harcs e he
    have hle := hnoIn e.1 he1 e.2 (not_not.mp he2)
    omega
  exact globalRelabelNeg_eq_top_of_unreachable f (hnotReach N.s hsC) (hnotReach N.t htC)

end GlobalRelabeling

section OtherOptimizations

variable {V : Type*}

/-- **Initial Height `∞` Optimization** (`main.tex:475-476`, Section 4.6):
A newly added vertex `v` initialized with `h(v) = ⊤` (`∞`) and zero incident residual edges
never pulls positive flow from any vertex `u` (`¬ (h(v) < h(u))`), and cannot lower any
upstream vertex's height during `restoreHeightInvariant`. -/
theorem initialHeight_top_no_pull (h : V → ℕ∞) {v : V} (hv : h v = ⊤) (u : V) :
    ¬ (h v < h u) ∧ min (h u) (h v + 1) = h u := by
  rw [hv]
  exact ⟨not_lt.mpr le_top, by simp⟩

/-- **Skip Sending Unneeded Heights Optimization** (`main.tex:497-498`, Section 4.6):
1. When `c_f(v, w) ≤ 0`, positive push from `v` to `w` sends `0` and Invariant 2b on `(v, w)`
   holds unconditionally regardless of `v`'s stored estimate `hEst` of `h(w)`.
2. When `c_f(w, v) ≤ 0`, negative push from `v` to `w` sends `0` and the negative-height
   invariant on `(w, v)` holds unconditionally regardless of `v`'s stored estimate `hNegEst` of
   `h_-(w)`. -/
theorem skip_unneeded_heights (excess resCap : ℤ) (hv hEst₁ hEst₂ : ℕ∞)
    (hnonpos : resCap ≤ 0) :
    (min excess (max resCap 0) = 0 ∨ excess ≤ 0) ∧
      ((0 < resCap → hv ≤ hEst₁ + 1) ↔ (0 < resCap → hv ≤ hEst₂ + 1)) := by
  refine ⟨?_, ?_⟩
  · by_cases hex : excess ≤ 0
    · exact Or.inr hex
    · left
      have hmax : max resCap 0 = 0 := max_eq_right hnonpos
      rw [hmax]
      exact min_eq_right (by omega)
  · constructor <;> intro _ hpos <;> omega

end OtherOptimizations

end Papers.arxiv_2311_07016
