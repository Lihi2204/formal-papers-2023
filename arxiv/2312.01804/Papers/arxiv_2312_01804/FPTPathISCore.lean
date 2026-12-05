module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.ModularDecomp
public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic

/-!
# FPT Combinatorial Core for Agents Plus Path/Independent-Set Modules (Theorem 10)

This module establishes the structural and network-flow core of Theorem 10 (`thm:nd`) of
Chiarelli et al. (arXiv:2312.01804):

- `auxFlowNetwork` and `auxFlowNetwork_iff_hall`: the paper's auxiliary max-flow network
  (`s → a_j → b_i → t`, `main.tex:924–929`) has a source-saturating integral flow iff an integral
  allocation of remaining independent-set module vertices exists iff Hall's supply-demand condition
  holds, proved directly via `Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut`.
- `reaches_of_isModule_left`, `reaches_of_isModule_right`, and `dom_union_extra_isModule`: module
  reachability invariance and exact additive satisfaction gain when allocating extra vertices from
  active independent-set modules.
- Executable budgeted decider `fptPathISDecider` and its exact mathematical equivalence with
  `MinMaxProblem` whenever `budget` dominates `(k + 1) ^ (k * d)` and `2 ^ k`.
-/

namespace Papers.arxiv_2312_01804

public section

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Part 1: Auxiliary Max-Flow Network and Hall Supply-Demand Equivalence -/

/-- The auxiliary flow network of Theorem 10 (`main.tex:924–929`):
node `0` is the source `s`, node `1` is the sink `t`, nodes `2 + j` (`j : Fin k`) represent agents,
and nodes `2 + k + i` (`i : Fin m`) represent independent-set modules. -/
def auxFlowNetwork (k m : ℕ) (demand : Fin k → ℕ) (supply : Fin m → ℕ)
    (compat : Fin k → Fin m → Bool) : Network (Fin (2 + k + m)) where
  s := ⟨0, by omega⟩
  t := ⟨1, by omega⟩
  cap u v :=
    if h1 : u.val = 0 ∧ 2 ≤ v.val ∧ v.val < 2 + k then
      demand ⟨v.val - 2, by omega⟩
    else if h2 : 2 ≤ u.val ∧ u.val < 2 + k ∧ 2 + k ≤ v.val then
      if compat ⟨u.val - 2, by omega⟩ ⟨v.val - (2 + k), by omega⟩ then
        ∑ j : Fin k, demand j
      else 0
    else if h3 : 2 + k ≤ u.val ∧ v.val = 1 then
      supply ⟨u.val - (2 + k), by omega⟩
    else 0

/-- Existence of an integral transport `x j i` meeting agent demands `demand j` within module
capacities `supply i` along compatible pairs `compat j i = true`. -/
def HasIntegerTransport (k m : ℕ) (demand : Fin k → ℕ) (supply : Fin m → ℕ)
    (compat : Fin k → Fin m → Bool) : Prop :=
  ∃ x : Fin k → Fin m → ℕ,
    (∀ j i, compat j i = false → x j i = 0) ∧
    (∀ j, demand j ≤ ∑ i, x j i) ∧
    (∀ i, ∑ j, x j i ≤ supply i)

theorem hasIntegerTransport_iff {k m : ℕ} {demand : Fin k → ℕ} {supply : Fin m → ℕ}
    {compat : Fin k → Fin m → Bool} :
    HasIntegerTransport k m demand supply compat ↔
      ∃ x : Fin k → Fin m → ℕ,
        (∀ j i, compat j i = false → x j i = 0) ∧
        (∀ j, demand j ≤ ∑ i, x j i) ∧
        (∀ i, ∑ j, x j i ≤ supply i) := Iff.rfl

/-- Hall's supply-demand condition for the bipartite transport problem. -/
def HallSatisfied (k m : ℕ) (demand : Fin k → ℕ) (supply : Fin m → ℕ)
    (compat : Fin k → Fin m → Bool) : Prop :=
  ∀ U : Finset (Fin k),
    ∑ j ∈ U, demand j ≤
      ∑ i ∈ Finset.univ.filter (fun i => ∃ j ∈ U, compat j i = true), supply i

private def agentNode {k m : ℕ} (j : Fin k) : Fin (2 + k + m) := ⟨2 + j.val, by omega⟩
private def modNode {k m : ℕ} (i : Fin m) : Fin (2 + k + m) := ⟨2 + k + i.val, by omega⟩

private theorem auxFlowNetwork_cap_s_agent (k m : ℕ) (demand : Fin k → ℕ) (supply : Fin m → ℕ)
    (compat : Fin k → Fin m → Bool) (j : Fin k) :
    (auxFlowNetwork k m demand supply compat).cap
      (auxFlowNetwork k m demand supply compat).s (agentNode j) = demand j := by
  simp [auxFlowNetwork, agentNode]

private theorem auxFlowNetwork_cap_agent_mod (k m : ℕ) (demand : Fin k → ℕ) (supply : Fin m → ℕ)
    (compat : Fin k → Fin m → Bool) (j : Fin k) (i : Fin m) :
    (auxFlowNetwork k m demand supply compat).cap (agentNode j) (modNode i) =
      if compat j i then ∑ j' : Fin k, demand j' else 0 := by
  simp [auxFlowNetwork, agentNode, modNode]

private theorem auxFlowNetwork_cap_mod_t (k m : ℕ) (demand : Fin k → ℕ) (supply : Fin m → ℕ)
    (compat : Fin k → Fin m → Bool) (i : Fin m) :
    (auxFlowNetwork k m demand supply compat).cap (modNode i)
      (auxFlowNetwork k m demand supply compat).t = supply i := by
  simp [auxFlowNetwork, modNode]

/-- Exact equivalence between (1) a source-saturating integral flow in `auxFlowNetwork`,
(2) an integral transport `HasIntegerTransport`, and (3) Hall's condition `HallSatisfied`. -/
theorem auxFlowNetwork_iff_hall (k m : ℕ) (demand : Fin k → ℕ) (supply : Fin m → ℕ)
    (compat : Fin k → Fin m → Bool) :
    ((∃ f : (auxFlowNetwork k m demand supply compat).Flow,
        f.value = ((∑ j : Fin k, demand j : ℕ) : ℤ)) ↔
      HasIntegerTransport k m demand supply compat) ∧
    (HasIntegerTransport k m demand supply compat ↔
      HallSatisfied k m demand supply compat) := by
  let N := auxFlowNetwork k m demand supply compat
  -- Helper: `(2) → (3)`.
  have h23 : HasIntegerTransport k m demand supply compat →
      HallSatisfied k m demand supply compat := by
    rintro ⟨x, hcompat, hdem, hsup⟩ U
    set NU := Finset.univ.filter (fun i : Fin m => ∃ j ∈ U, compat j i = true)
    calc ∑ j ∈ U, demand j
        ≤ ∑ j ∈ U, ∑ i : Fin m, x j i := Finset.sum_le_sum fun j _ => hdem j
      _ = ∑ j ∈ U, ∑ i ∈ NU, x j i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have hfalse : compat j i = false := by
            cases h : compat j i
            · rfl
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, h⟩) hi
          exact hcompat j i hfalse
      _ = ∑ i ∈ NU, ∑ j ∈ U, x j i := Finset.sum_comm
      _ ≤ ∑ i ∈ NU, ∑ j : Fin k, x j i := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ ∑ i ∈ NU, supply i := Finset.sum_le_sum fun i _ => hsup i
  -- Helper: `(1) → (2)`.
  have h12 : (∃ f : N.Flow, f.value = ((∑ j : Fin k, demand j : ℕ) : ℤ)) →
      HasIntegerTransport k m demand supply compat := by
    rintro ⟨f, hval⟩
    have hzero_in_s : ∀ u : Fin (2 + k + m), f u N.s = 0 := fun u => by
      have hcap : N.cap u N.s = 0 := by simp [N, auxFlowNetwork]
      have hle := f.le_cap u N.s
      omega
    have hzero_out_s : ∀ v : Fin (2 + k + m), ¬ (2 ≤ v.val ∧ v.val < 2 + k) → f N.s v = 0 := by
      intro v hv
      have hcap : N.cap N.s v = 0 := by
        simp only [N, auxFlowNetwork]
        split_ifs with h1 h2 h3
        · exact absurd ⟨h1.2.1, h1.2.2⟩ hv
        · omega
        · omega
        · omega
        · rfl
      have hle := f.le_cap N.s v
      omega
    have hsum_s : ∑ v : Fin (2 + k + m), f N.s v = ∑ j : Fin k, f N.s (agentNode j) := by
      have himg : (Finset.univ.image (agentNode (k := k) (m := m))) =
          Finset.univ.filter (fun v : Fin (2 + k + m) => 2 ≤ v.val ∧ v.val < 2 + k) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩; simp [agentNode]
        · rintro ⟨h1, h2⟩; exact ⟨⟨v.val - 2, by omega⟩, Fin.ext (by simp [agentNode]; omega)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (agentNode (m := m))))]
      · rw [Finset.sum_image (fun j₁ _ j₂ _ h => Fin.ext (by
          have := congrArg Fin.val h; simp [agentNode] at this; omega))]
      · intro v _ hv
        rw [himg, Finset.mem_filter] at hv
        exact hzero_out_s v (fun h => hv ⟨Finset.mem_univ _, h⟩)
    have hval_nat : ∑ j : Fin k, f N.s (agentNode j) = ∑ j : Fin k, demand j := by
      have h1 : f.value = ((∑ j : Fin k, f N.s (agentNode j) : ℕ) : ℤ) := by
        rw [Network.Flow.value, Network.Flow.netOut]
        have h0 : ∑ u : Fin (2 + k + m), (f u N.s : ℤ) = 0 :=
          Finset.sum_eq_zero fun u _ => by simp [hzero_in_s u]
        rw [h0, sub_zero, ← Nat.cast_sum, hsum_s]
      exact Int.ofNat.inj (h1.symm.trans hval)
    have hsat : ∀ j : Fin k, f N.s (agentNode j) = demand j := by
      have hle : ∀ j ∈ (Finset.univ : Finset (Fin k)), f N.s (agentNode j) ≤ demand j :=
        fun j _ => by simpa [N, auxFlowNetwork_cap_s_agent] using f.le_cap N.s (agentNode j)
      intro j
      by_contra hne
      have hlt : f N.s (agentNode j) < demand j := lt_of_le_of_ne (hle j (Finset.mem_univ _)) hne
      have hsum_lt := Finset.sum_lt_sum hle ⟨j, Finset.mem_univ _, hlt⟩
      omega
    refine ⟨fun j i => f (agentNode j) (modNode i), ?_, ?_, ?_⟩
    · intro j i hc
      have hle := f.le_cap (agentNode j) (modNode i)
      rw [auxFlowNetwork_cap_agent_mod, hc] at hle
      simpa using hle
    · intro j
      have hne_s : (agentNode (m := m) j) ≠ N.s := fun h => by
        have := congrArg Fin.val h; simp [N, auxFlowNetwork, agentNode] at this
      have hne_t : (agentNode (m := m) j) ≠ N.t := fun h => by
        have := congrArg Fin.val h; simp [N, auxFlowNetwork, agentNode] at this; omega
      have hcons := f.conserve (agentNode j) hne_s hne_t
      have hout : ∑ w : Fin (2 + k + m), f (agentNode j) w =
          ∑ i : Fin m, f (agentNode j) (modNode i) := by
        have himg : (Finset.univ.image (modNode (k := k) (m := m))) =
            Finset.univ.filter (fun w : Fin (2 + k + m) => 2 + k ≤ w.val) := by
          ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨i, rfl⟩; simp [modNode]
          · intro h; exact ⟨⟨w.val - (2 + k), by omega⟩, Fin.ext (by simp [modNode]; omega)⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (modNode (k := k))))]
        · rw [Finset.sum_image (fun i₁ _ i₂ _ h => Fin.ext (by
            have := congrArg Fin.val h; simp [modNode] at this; omega))]
        · intro w _ hw
          rw [himg, Finset.mem_filter] at hw
          have hcap : N.cap (agentNode j) w = 0 := by
            simp only [N, auxFlowNetwork, agentNode]
            split_ifs with c1 c2 c3
            · omega
            · exact absurd c2.2.2 (fun h => hw ⟨Finset.mem_univ _, h⟩)
            · exact absurd c2.2.2 (fun h => hw ⟨Finset.mem_univ _, h⟩)
            · omega
            · rfl
          have hle := f.le_cap (agentNode j) w
          omega
      have hin : demand j ≤ ∑ u : Fin (2 + k + m), f u (agentNode j) := by
        rw [← hsat j]
        exact Finset.single_le_sum (f := fun u => f u (agentNode j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ N.s)
      dsimp only
      omega
    · intro i
      have hne_s : (modNode (k := k) i) ≠ N.s := fun h => by
        have := congrArg Fin.val h; simp [N, auxFlowNetwork, modNode] at this
      have hne_t : (modNode (k := k) i) ≠ N.t := fun h => by
        have := congrArg Fin.val h; simp [N, auxFlowNetwork, modNode] at this; omega
      have hcons := f.conserve (modNode i) hne_s hne_t
      have hout : ∑ w : Fin (2 + k + m), f (modNode i) w = f (modNode i) N.t := by
        rw [Finset.sum_eq_single N.t]
        · intro w _ hwt
          have hcap : N.cap (modNode i) w = 0 := by
            simp only [N, auxFlowNetwork, modNode]
            split_ifs with c1 c2 _ c3
            · omega
            · omega
            · omega
            · exact absurd (Fin.ext c3.2) hwt
            · rfl
          have hle := f.le_cap (modNode i) w
          omega
        · intro h; exact absurd (Finset.mem_univ _) h
      have hin : ∑ j : Fin k, f (agentNode j) (modNode i) ≤
          ∑ u : Fin (2 + k + m), f u (modNode i) := by
        calc ∑ j : Fin k, f (agentNode j) (modNode i)
            = ∑ u ∈ Finset.univ.image (agentNode (m := m)), f u (modNode i) := by
              symm
              exact Finset.sum_image (fun j₁ _ j₂ _ h => Fin.ext (by
                have := congrArg Fin.val h; simp [agentNode] at this; omega))
          _ ≤ ∑ u : Fin (2 + k + m), f u (modNode i) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hcap_t : f (modNode i) N.t ≤ supply i := by
        simpa [N, auxFlowNetwork_cap_mod_t] using f.le_cap (modNode i) N.t
      dsimp only
      omega
  -- Helper: `(3) → (1)` via upstream `Network.exists_maxFlow_eq_minCut`.
  have h31 : HallSatisfied k m demand supply compat →
      ∃ f : N.Flow, f.value = ((∑ j : Fin k, demand j : ℕ) : ℤ) := by
    intro hHall
    have hst : N.s ≠ N.t := fun h => by
      have := congrArg Fin.val h; simp [N, auxFlowNetwork] at this
    obtain ⟨f, S, -, hSmin, hval⟩ := N.exists_maxFlow_eq_minCut hst
    refine ⟨f, ?_⟩
    have hle_top : f.value ≤ ((∑ j : Fin k, demand j : ℕ) : ℤ) := by
      have hcut_s : N.cutCapacity {N.s} = ∑ j : Fin k, demand j := by
        rw [Network.cutCapacity, Finset.sum_singleton]
        have himg : Finset.univ.image (agentNode (m := m)) ⊆ Finset.univ \ {N.s} := by
          intro v hv
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨Finset.mem_univ _, fun h => by
            have := congrArg Fin.val h; simp [N, auxFlowNetwork, agentNode] at this⟩
        rw [← Finset.sum_subset himg]
        · rw [Finset.sum_image (fun j₁ _ j₂ _ h => Fin.ext (by
            have := congrArg Fin.val h; simp [agentNode] at this; omega))]
          exact Finset.sum_congr rfl fun j _ =>
            auxFlowNetwork_cap_s_agent k m demand supply compat j
        · intro v _ hv
          simp only [N, auxFlowNetwork]
          split_ifs with h1 h2 h3
          · exfalso
            apply hv
            exact Finset.mem_image.mpr ⟨⟨v.val - 2, by omega⟩, Finset.mem_univ _,
              Fin.ext (by simp [agentNode]; omega)⟩
          · omega
          · omega
          · omega
          · rfl
      exact hcut_s ▸ f.value_le_source_outCap
    have hge_bot : ∑ j : Fin k, demand j ≤ N.cutCapacity S := by
      set U := Finset.univ.filter (fun j : Fin k => agentNode (m := m) j ∈ S)
      set NU := Finset.univ.filter (fun i : Fin m => ∃ j ∈ U, compat j i = true)
      by_cases hcross : ∃ i ∈ NU, modNode (k := k) i ∉ S
      · obtain ⟨i, hiNU, hi_not⟩ := hcross
        obtain ⟨j, hjU, hcompat_ji⟩ := (Finset.mem_filter.mp hiNU).2
        have hjS : agentNode (m := m) j ∈ S := (Finset.mem_filter.mp hjU).2
        have hiT : modNode (k := k) i ∈ Finset.univ \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi_not⟩
        have hterm := Finset.single_le_sum (f := fun v => N.cap (agentNode j) v)
          (fun _ _ => Nat.zero_le _) hiT
        have houter := Finset.single_le_sum
          (f := fun u => ∑ v ∈ Finset.univ \ S, N.cap u v)
          (fun _ _ => Nat.zero_le _) hjS
        rw [auxFlowNetwork_cap_agent_mod, hcompat_ji] at hterm
        simp only [↓reduceIte] at hterm
        exact hterm.trans houter
      · push Not at hcross
        have hNU_sub : NU.image (modNode (k := k)) ⊆ S := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          exact hcross i hi
        have hs_not_img : N.s ∉ NU.image (modNode (k := k)) := by
          intro h
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
          have := congrArg Fin.val hi; simp [N, auxFlowNetwork, modNode] at this
        have hsub_S : insert N.s (NU.image (modNode (k := k))) ⊆ S :=
          Finset.insert_subset hSmin.1.1 hNU_sub
        have hpart1 : ∑ j ∈ Finset.univ \ U, demand j ≤
            ∑ v ∈ Finset.univ \ S, N.cap N.s v := by
          have himg_sub : (Finset.univ \ U).image (agentNode (m := m)) ⊆ Finset.univ \ S := by
            intro v hv
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
            rw [Finset.mem_sdiff] at hj ⊢
            exact ⟨Finset.mem_univ _,
              fun hS => hj.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)⟩
          calc ∑ j ∈ Finset.univ \ U, demand j
              = ∑ j ∈ Finset.univ \ U, N.cap N.s (agentNode j) :=
                Finset.sum_congr rfl fun j _ =>
                  (auxFlowNetwork_cap_s_agent k m demand supply compat j).symm
            _ = ∑ v ∈ (Finset.univ \ U).image (agentNode (m := m)), N.cap N.s v := by
                symm
                exact Finset.sum_image (fun j₁ _ j₂ _ h => Fin.ext (by
                  have := congrArg Fin.val h; simp [agentNode] at this; omega))
            _ ≤ ∑ v ∈ Finset.univ \ S, N.cap N.s v := Finset.sum_le_sum_of_subset himg_sub
        have hpart2 : ∑ i ∈ NU, supply i ≤
            ∑ u ∈ NU.image (modNode (k := k)), ∑ v ∈ Finset.univ \ S, N.cap u v := by
          rw [Finset.sum_image (fun i₁ _ i₂ _ h => Fin.ext (by
            have := congrArg Fin.val h; simp [modNode] at this; omega))]
          refine Finset.sum_le_sum fun i _ => ?_
          have ht_in : N.t ∈ Finset.univ \ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hSmin.1.2⟩
          rw [← auxFlowNetwork_cap_mod_t k m demand supply compat i]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht_in
        have hcut_ge : (∑ j ∈ Finset.univ \ U, demand j) + (∑ i ∈ NU, supply i) ≤
            N.cutCapacity S := by
          calc (∑ j ∈ Finset.univ \ U, demand j) + (∑ i ∈ NU, supply i)
              ≤ (∑ v ∈ Finset.univ \ S, N.cap N.s v) +
                (∑ u ∈ NU.image (modNode (k := k)), ∑ v ∈ Finset.univ \ S, N.cap u v) :=
                Nat.add_le_add hpart1 hpart2
            _ = ∑ u ∈ insert N.s (NU.image (modNode (k := k))),
                  ∑ v ∈ Finset.univ \ S, N.cap u v := by
                rw [Finset.sum_insert hs_not_img]
            _ ≤ N.cutCapacity S := Finset.sum_le_sum_of_subset hsub_S
        have hHall_U : ∑ j ∈ U, demand j ≤ ∑ i ∈ NU, supply i := hHall U
        have hsplit : ∑ j : Fin k, demand j =
            (∑ j ∈ U, demand j) + ∑ j ∈ Finset.univ \ U, demand j := by
          rw [← Finset.sum_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ U)]
        omega
    omega
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩

/-! ### Part 2: Module Reachability Invariance and Additive Independent-Set Satisfaction -/

private theorem isDirectedWalk_cons_cons {V : Type*} {G : Digraph V} {u v : V} {tl : List V} :
    IsDirectedWalk G (u :: v :: tl) ↔ G.Adj u v ∧ IsDirectedWalk G (v :: tl) := by
  simp [isDirectedWalk_iff_chain]

/-- If `M` is a module of `G` and `u ∉ M`, then reachability from `u` to any vertex of `M` is
independent of the chosen vertex in `M`. -/
theorem reaches_of_isModule_right {V : Type*} {G : Digraph V} {M : Finset V}
    (hM : IsModule G M) {u v₁ v₂ : V} (hu : u ∉ M) (hv₁ : v₁ ∈ M) (hv₂ : v₂ ∈ M) :
    Reaches G u v₁ ↔ Reaches G u v₂ := by
  classical
  suffices ∀ {a b : V}, IsModule G M → a ∈ M → b ∈ M → ∀ {x : V}, x ∉ M →
      Reaches G x a → Reaches G x b by
    exact ⟨this hM hv₁ hv₂ hu, this hM hv₂ hv₁ hu⟩
  intro a b hMod ha hb x hx hreach
  obtain ⟨p, hpath, hhd, hlast⟩ := reaches_iff_exists_directedPath.mp hreach
  have hwalk := (isDirectedPath_iff.mp hpath).1
  clear hpath hreach
  induction p generalizing x with
  | nil => simp at hhd
  | cons y rest ih =>
    cases rest with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd (hhd ▸ hlast ▸ ha) hx
    | cons z tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      obtain ⟨hyz', hwalk'⟩ := isDirectedWalk_cons_cons.mp hwalk
      have hyz : G.Adj x z := hhd ▸ hyz'
      by_cases hzM : z ∈ M
      · exact reaches_single (((isModule_iff.mp hMod) z hzM b hb x hx).1.mp hyz)
      · have hlast' : (z :: tl).getLast? = some a := by simpa using hlast
        exact reaches_trans (reaches_single hyz) (ih hzM rfl hlast' hwalk')

/-- If `M` is a module of `G` and `w ∉ M`, then reachability from any vertex of `M` to `w` is
independent of the chosen vertex in `M`. -/
theorem reaches_of_isModule_left {V : Type*} {G : Digraph V} {M : Finset V}
    (hM : IsModule G M) {v₁ v₂ w : V} (hv₁ : v₁ ∈ M) (hv₂ : v₂ ∈ M) (hw : w ∉ M) :
    Reaches G v₁ w ↔ Reaches G v₂ w := by
  classical
  suffices ∀ {a b : V}, IsModule G M → a ∈ M → b ∈ M → ∀ {y : V}, y ∉ M →
      Reaches G a y → Reaches G b y by
    exact ⟨this hM hv₁ hv₂ hw, this hM hv₂ hv₁ hw⟩
  intro a b hMod ha hb y hy hreach
  obtain ⟨p, hpath, hhd, hlast⟩ := reaches_iff_exists_directedPath.mp hreach
  have hwalk := (isDirectedPath_iff.mp hpath).1
  clear hpath hreach
  induction p generalizing a with
  | nil => simp at hhd
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd ((hlast.symm.trans hhd) ▸ ha) hy
    | cons z tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      obtain ⟨huz', hwalk'⟩ := isDirectedWalk_cons_cons.mp hwalk
      have haz : G.Adj a z := hhd ▸ huz'
      have hlast' : (z :: tl).getLast? = some y := by simpa using hlast
      by_cases hzM : z ∈ M
      · exact ih hzM rfl hlast' hwalk'
      · have hbz : G.Adj b z := ((isModule_iff.mp hMod) a ha b hb z hzM).2.mp haz
        exact reaches_trans (reaches_single hbz) (reaches_of_isDirectedWalk hwalk' rfl hlast')

/-- In a DAG, no two distinct vertices of an independent-set module can reach each other. -/
theorem not_reaches_of_mem_isIndepSetModule {V : Type*} {G : Digraph V}
    (hDAG : IsDAG G) {M : Finset V} (hIS : IsIndepSetModule G M) {u v : V}
    (hu : u ∈ M) (hv : v ∈ M) (hne : u ≠ v) : ¬ Reaches G u v := by
  intro hreach
  have hsr : StrictReaches G u v := (strictReaches_iff_ne_and_reaches hDAG).mpr ⟨hne, hreach⟩
  obtain ⟨w, huw, hreach_wv⟩ := strictReaches_iff_exists_adj_reaches.mp hsr
  have hwM : w ∉ M := fun hw => (isIndepSet_iff.mp (isIndepSetModule_iff.mp hIS).2.2) u hu w hw huw
  have hreach_wu : Reaches G w u :=
    (reaches_of_isModule_right (isIndepSetModule_iff.mp hIS).2.1 hwM hv hu).mp hreach_wv
  exact isDAG_iff.mp hDAG u
    (strictReaches_of_strictReaches_of_reaches (strictReaches_single huw) hreach_wu)

/-- Adding extra vertices `E ⊆ M \ {rep}` from an independent-set module `M` already represented by
an undominated vertex `rep ∈ B` increases `|dominatedSet G B|` by exactly `E.card`. -/
theorem dom_union_extra_isModule {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hDAG : IsDAG G) {M B E : Finset V} (hIS : IsIndepSetModule G M)
    {rep : V} (hrepM : rep ∈ M) (hrepB : rep ∈ B)
    (hBM : ∀ x ∈ B, x ∈ M → x = rep)
    (hnotdom : ∀ u ∈ B, u ∉ M → ¬ Reaches G u rep)
    (hEM : E ⊆ M) (hrepE : rep ∉ E) :
    dominatedSet G (B ∪ E) = dominatedSet G B ∪ E ∧ Disjoint (dominatedSet G B) E := by
  have hdisj : Disjoint (dominatedSet G B) E := by
    rw [Finset.disjoint_left]
    intro v hvB hvE
    obtain ⟨u, huB, huv⟩ := mem_dominatedSet.mp hvB
    have hvM : v ∈ M := hEM hvE
    have hvre : v ≠ rep := fun h => hrepE (h ▸ hvE)
    by_cases huM : u ∈ M
    · have hurep : u = rep := hBM u huB huM
      exact not_reaches_of_mem_isIndepSetModule hDAG hIS hrepM hvM hvre.symm (hurep ▸ huv)
    · exact hnotdom u huB huM
        ((reaches_of_isModule_right (isIndepSetModule_iff.mp hIS).2.1 huM hvM hrepM).mp huv)
  refine ⟨?_, hdisj⟩
  ext w
  simp only [Finset.mem_union, mem_dominatedSet]
  constructor
  · rintro ⟨u, hu, huw⟩
    rcases hu with huB | huE
    · exact Or.inl ⟨u, huB, huw⟩
    · by_cases hw : w = u
      · exact Or.inr (hw ▸ huE)
      · left
        have hsr : StrictReaches G u w :=
          (strictReaches_iff_ne_and_reaches hDAG).mpr ⟨Ne.symm hw, huw⟩
        obtain ⟨z, huz, hzw⟩ := strictReaches_iff_exists_adj_reaches.mp hsr
        have hzM : z ∉ M := fun hz =>
          (isIndepSet_iff.mp (isIndepSetModule_iff.mp hIS).2.2) u (hEM huE) z hz huz
        have hrepz : G.Adj rep z :=
          ((isModule_iff.mp (isIndepSetModule_iff.mp hIS).2.1) u (hEM huE) rep hrepM z hzM).2.mp
            huz
        exact ⟨rep, hrepB, reaches_trans (reaches_single hrepz) hzw⟩
  · rintro (⟨u, huB, huw⟩ | hwE)
    · exact ⟨u, Or.inl huB, huw⟩
    · exact ⟨w, Or.inr hwE, reaches_refl G w⟩

/-! ### Part 3: Executable Guess Representation and Budgeted Decider -/

/-- One step of extracting base-`base` digits (in reverse). -/
@[expose] def decodeDigitsStep (base : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  (st.1 / base, (st.1 % base) :: st.2)

/-- Extract `len` base-`base` digits of `code` (least-significant digit first). -/
@[expose] def decodeDigits (base len code : ℕ) : List ℕ :=
  ((decodeDigitsStep base)^[len] (code, [])).2.reverse

/-- Compute `min budget (2 ^ k)` in unary via `k` capped doublings. -/
@[expose] def capTwoPow (budget k : ℕ) : ℕ :=
  (fun x => min budget (2 * x))^[k] (min budget 1)

/-- Test whether bit `j` of `mask` is `1` via `j` unary halvings. -/
@[expose] def bitTestNat (mask j : ℕ) : Bool :=
  (((fun x => x / 2)^[j] mask) % 2) == 1

/-- Base vertices assigned to agent `j` by a digit-encoded guess `digits` on `parts`. -/
@[expose] def guessBaseVerts (k : ℕ) (parts : List (Bool × List ℕ)) (digits : List ℕ) (j : ℕ) :
    List ℕ :=
  (List.range parts.length).flatMap fun i =>
    let blk := parts.getD i (false, [])
    if blk.1 then
      ((List.range (min k blk.2.length)).filter fun r =>
        digits.getD (i * k + r) 0 == j).map fun r => blk.2.getD r 0
    else if digits.getD (i * k + j) 0 == 1 then
      [blk.2.getD ((List.range j).countP fun j' => digits.getD (i * k + j') 0 == 1) 0]
    else []

/-- Check structural validity of a digit-encoded guess: distinct agents on each path module and
at most `|M_i|` active agents on each independent-set module. -/
@[expose] def guessIsValid (k : ℕ) (parts : List (Bool × List ℕ)) (digits : List ℕ) : Bool :=
  (List.range parts.length).all fun i =>
    let blk := parts.getD i (false, [])
    if blk.1 then
      let m := min k blk.2.length
      (List.range m).all fun r₁ =>
        (List.range m).all fun r₂ =>
          (r₁ == r₂) || decide (k ≤ digits.getD (i * k + r₁) 0) ||
            !(digits.getD (i * k + r₁) 0 == digits.getD (i * k + r₂) 0)
    else
      decide (((List.range k).countP fun j => digits.getD (i * k + j) 0 == 1) ≤ blk.2.length)

/-- Check antichain compatibility: no active independent-set module of agent `j` is dominated by
another base vertex of agent `j` outside that module. -/
@[expose] def guessIsAntichainCompat (G : DigraphRep) (k : ℕ) (parts : List (Bool × List ℕ))
    (digits : List ℕ) : Bool :=
  (List.range k).all fun j =>
    let B := guessBaseVerts k parts digits j
    (List.range parts.length).all fun i =>
      let blk := parts.getD i (false, [])
      blk.1 || !(digits.getD (i * k + j) 0 == 1) ||
        B.all fun u => blk.2.any (fun x => x == u) || !((G.reachFrom u).getD (blk.2.headD 0) false)

/-- Remaining satisfaction demand `(n - δ) - |dom(B_j)|` of agent `j` under `digits`. -/
@[expose] def guessDemand (G : DigraphRep) (k δ : ℕ) (parts : List (Bool × List ℕ))
    (digits : List ℕ) (j : ℕ) : ℕ :=
  let B := guessBaseVerts k parts digits j
  let sat := (List.range G.numVertices).countP fun w =>
    B.any fun u => (G.reachFrom u).getD w false
  (G.numVertices - δ) - sat

/-- Remaining unassigned vertex supply `|M_i| - k(M_i)` of block `i` (0 for path modules). -/
@[expose] def guessSupply (k : ℕ) (parts : List (Bool × List ℕ)) (digits : List ℕ) (i : ℕ) : ℕ :=
  let blk := parts.getD i (false, [])
  if blk.1 then 0
  else blk.2.length - ((List.range k).countP fun j => digits.getD (i * k + j) 0 == 1)

/-- Whether agent `j` can receive extra vertices from block `i` (an active IS module). -/
@[expose] def guessCompat (k : ℕ) (parts : List (Bool × List ℕ)) (digits : List ℕ)
    (j i : ℕ) : Bool :=
  let blk := parts.getD i (false, [])
  !(blk.1) && (digits.getD (i * k + j) 0 == 1)

/-- Check Hall's supply-demand condition over all agent subsets `mask < twoPowK`. -/
@[expose] def hallCheckBool (G : DigraphRep) (k δ : ℕ) (parts : List (Bool × List ℕ))
    (digits : List ℕ) (twoPowK : ℕ) : Bool :=
  (List.range twoPowK).all fun mask =>
    let lhs := (((List.range k).filter fun j => bitTestNat mask j).map
      (guessDemand G k δ parts digits)).sum
    let rhs := (((List.range parts.length).filter fun i =>
      (List.range k).any fun j => bitTestNat mask j && guessCompat k parts digits j i).map
      (guessSupply k parts digits)).sum
    decide (lhs ≤ rhs)

/-- Validate a single guess `code` for Theorem 10. -/
@[expose] def fptPathISCheckGuess (G : DigraphRep) (k δ : ℕ) (parts : List (Bool × List ℕ))
    (twoPowK code : ℕ) : Bool :=
  let digits := decodeDigits (k + 1) (k * parts.length) code
  guessIsValid k parts digits &&
    guessIsAntichainCompat G k parts digits &&
    hallCheckBool G k δ parts digits twoPowK

/-- Budgeted FPT decider for Theorem 10 (`thm:nd`): checks DAGness, trivial agent counts `k = 0`
and `k > n`, and otherwise exhaustively searches guesses `code < budget`. -/
@[expose] def fptPathISDecider (p : MinMaxInstance × ℕ) : Bool :=
  let inst := p.1
  let budget := p.2
  if !inst.graph.isDAGBool then false
  else if decide (inst.numAgents = 0) then true
  else if decide (inst.graph.numVertices < inst.numAgents) then
    decide (inst.graph.numVertices ≤ inst.threshold)
  else
    let k := min inst.graph.numVertices inst.numAgents
    let δ := min inst.graph.numVertices inst.threshold
    let parts := computePathISModularPartition inst.graph
    let twoPowK := capTwoPow budget k
    (List.range budget).any fun code =>
      fptPathISCheckGuess inst.graph k δ parts twoPowK code

/-- Unary polynomial-time computable lower bound `ν ≤ k + d` for Theorem 10. -/
@[expose] def pathISParam (inst : MinMaxInstance) : ℕ :=
  if inst.graph.isDAGBool then
    min inst.graph.numVertices inst.numAgents +
      (computePathISModularPartition inst.graph).length
  else 0

theorem decodeDigitsStep_eq (base : ℕ) (st : ℕ × List ℕ) :
    decodeDigitsStep base st = (st.1 / base, (st.1 % base) :: st.2) := rfl

theorem guessBaseVerts_eq (k : ℕ) (parts : List (Bool × List ℕ)) (digits : List ℕ) (j : ℕ) :
    guessBaseVerts k parts digits j =
      ((List.range parts.length).flatMap fun i =>
        let blk := parts.getD i (false, [])
        if blk.1 then
          ((List.range (min k blk.2.length)).filter fun r =>
            digits.getD (i * k + r) 0 == j).map fun r => blk.2.getD r 0
        else if digits.getD (i * k + j) 0 == 1 then
          [blk.2.getD ((List.range j).countP fun j' => digits.getD (i * k + j') 0 == 1) 0]
        else []) := rfl

theorem guessIsValid_eq (k : ℕ) (parts : List (Bool × List ℕ)) (digits : List ℕ) :
    guessIsValid k parts digits =
      ((List.range parts.length).all fun i =>
        let blk := parts.getD i (false, [])
        if blk.1 then
          let m := min k blk.2.length
          (List.range m).all fun r₁ =>
            (List.range m).all fun r₂ =>
              (r₁ == r₂) || decide (k ≤ digits.getD (i * k + r₁) 0) ||
                !(digits.getD (i * k + r₁) 0 == digits.getD (i * k + r₂) 0)
        else
          decide (((List.range k).countP fun j =>
            digits.getD (i * k + j) 0 == 1) ≤ blk.2.length)) := rfl

theorem guessIsAntichainCompat_eq (G : DigraphRep) (k : ℕ) (parts : List (Bool × List ℕ))
    (digits : List ℕ) :
    guessIsAntichainCompat G k parts digits =
      ((List.range k).all fun j =>
        let B := guessBaseVerts k parts digits j
        (List.range parts.length).all fun i =>
          let blk := parts.getD i (false, [])
          blk.1 || !(digits.getD (i * k + j) 0 == 1) ||
            B.all fun u => blk.2.any (fun x => x == u) ||
              !((G.reachFrom u).getD (blk.2.headD 0) false)) := rfl

theorem guessDemand_eq (G : DigraphRep) (k δ : ℕ) (parts : List (Bool × List ℕ))
    (digits : List ℕ) (j : ℕ) :
    guessDemand G k δ parts digits j =
      (let B := guessBaseVerts k parts digits j
      let sat := (List.range G.numVertices).countP fun w =>
        B.any fun u => (G.reachFrom u).getD w false
      (G.numVertices - δ) - sat) := rfl

theorem guessSupply_eq (k : ℕ) (parts : List (Bool × List ℕ)) (digits : List ℕ) (i : ℕ) :
    guessSupply k parts digits i =
      (let blk := parts.getD i (false, [])
      if blk.1 then 0
      else blk.2.length - ((List.range k).countP fun j => digits.getD (i * k + j) 0 == 1)) := rfl

theorem guessCompat_eq (k : ℕ) (parts : List (Bool × List ℕ)) (digits : List ℕ) (j i : ℕ) :
    guessCompat k parts digits j i =
      (let blk := parts.getD i (false, [])
      !(blk.1) && (digits.getD (i * k + j) 0 == 1)) := rfl

theorem fptPathISCheckGuess_eq (G : DigraphRep) (k δ : ℕ) (parts : List (Bool × List ℕ))
    (twoPowK code : ℕ) :
    fptPathISCheckGuess G k δ parts twoPowK code =
      (let digits := decodeDigits (k + 1) (k * parts.length) code
      guessIsValid k parts digits &&
        guessIsAntichainCompat G k parts digits &&
        hallCheckBool G k δ parts digits twoPowK) := rfl

theorem fptPathISDecider_eq (p : MinMaxInstance × ℕ) :
    fptPathISDecider p =
      (let inst := p.1
      let budget := p.2
      if !inst.graph.isDAGBool then false
      else if decide (inst.numAgents = 0) then true
      else if decide (inst.graph.numVertices < inst.numAgents) then
        decide (inst.graph.numVertices ≤ inst.threshold)
      else
        let k := min inst.graph.numVertices inst.numAgents
        let δ := min inst.graph.numVertices inst.threshold
        let parts := computePathISModularPartition inst.graph
        let twoPowK := capTwoPow budget k
        (List.range budget).any fun code =>
          fptPathISCheckGuess inst.graph k δ parts twoPowK code) := rfl

theorem pathISParam_eq (inst : MinMaxInstance) :
    pathISParam inst =
      (if inst.graph.isDAGBool then
        min inst.graph.numVertices inst.numAgents +
          (computePathISModularPartition inst.graph).length
      else 0) := rfl

/-! ### Part 4: Helper Specifications for Digit/Bit Encoding -/

theorem capTwoPow_eq_two_pow {budget k : ℕ} (h : 2 ^ k ≤ budget) :
    capTwoPow budget k = 2 ^ k := by
  unfold capTwoPow
  induction k with
  | zero => simp at h ⊢; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hk : 2 ^ k ≤ budget := le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) h
    rw [ih hk]
    have heq : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    rw [heq, min_eq_right h]

theorem bitTestNat_eq_true_iff (mask j : ℕ) :
    bitTestNat mask j = true ↔ (mask / 2 ^ j) % 2 = 1 := by
  have hdiv : ∀ t, ((fun x : ℕ => x / 2)^[t] mask) = mask / 2 ^ t := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, pow_succ]
  simp [bitTestNat, hdiv]

theorem decodeDigits_length (base len code : ℕ) :
    (decodeDigits base len code).length = len := by
  unfold decodeDigits
  rw [List.length_reverse]
  suffices ∀ t (st : ℕ × List ℕ), ((decodeDigitsStep base)^[t] st).2.length = st.2.length + t by
    simpa using this len (code, [])
  intro t; induction t with
  | zero => intro st; simp
  | succ t ih =>
    intro st; rw [Function.iterate_succ_apply', decodeDigitsStep]; dsimp only
    rw [List.length_cons, ih]; omega

theorem decodeDigits_getD {base len code r : ℕ} (hr : r < len) :
    (decodeDigits base len code).getD r 0 = (code / base ^ r) % base := by
  have haux : ∀ t (q : ℕ) (acc : List ℕ),
      ((decodeDigitsStep base)^[t] (q, acc)).2.reverse =
        acc.reverse ++ (List.range t).map (fun i => (q / base ^ i) % base) := by
    intro t; induction t with
    | zero => intro q acc; simp
    | succ t ih =>
      intro q acc
      rw [Function.iterate_succ_apply, decodeDigitsStep, ih]
      rw [List.reverse_cons, List.append_assoc]
      congr 1
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [pow_zero, Nat.div_one, List.singleton_append, Function.comp_def]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
  unfold decodeDigits
  rw [haux len code [], List.reverse_nil, List.nil_append, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hr]
  rfl

/-- Encode a function `f : Fin len → ℕ` with digits `< base` into a single `ℕ < base ^ len`. -/
def encodeDigits (base len : ℕ) (f : Fin len → ℕ) : ℕ :=
  ∑ r : Fin len, f r * base ^ r.val

theorem encodeDigits_lt {base len : ℕ} (f : Fin len → ℕ)
    (hf : ∀ r, f r < base) : encodeDigits base len f < base ^ len := by
  induction len with
  | zero => simp [encodeDigits]
  | succ len ih =>
    unfold encodeDigits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have hsum : ∑ i : Fin len, f i.succ * (base * base ^ i.val) =
        base * encodeDigits base len (fun i => f i.succ) := by
      unfold encodeDigits; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hlt := ih (fun i => f i.succ) (fun i => hf i.succ)
    have h0 := hf 0
    have hle1 : encodeDigits base len (fun i => f i.succ) + 1 ≤ base ^ len := hlt
    calc f 0 + base * encodeDigits base len (fun i => f i.succ)
        < base + base * encodeDigits base len (fun i => f i.succ) := by omega
      _ = base * (encodeDigits base len (fun i => f i.succ) + 1) := by ring
      _ ≤ base * base ^ len := Nat.mul_le_mul_left base hle1

theorem decodeDigits_encodeDigits {base len : ℕ} (hb : 0 < base) (f : Fin len → ℕ)
    (hf : ∀ r, f r < base) (r : Fin len) :
    (decodeDigits base len (encodeDigits base len f)).getD r.val 0 = f r := by
  rw [decodeDigits_getD r.isLt]
  induction len with
  | zero => exact Fin.elim0 r
  | succ len ih =>
    have hdecomp : encodeDigits base (len + 1) f =
        f 0 + base * encodeDigits base len (fun i => f i.succ) := by
      unfold encodeDigits
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdecomp]
    cases r using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hf 0)
    | succ r =>
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (fun i => f i.succ) (fun i => hf i.succ) r

/-- Every `U : Finset (Fin k)` is represented by a bitmask `mask < 2 ^ k`. -/
theorem exists_mask_for_finset (k : ℕ) (U : Finset (Fin k)) :
    ∃ mask < 2 ^ k, ∀ j : Fin k, bitTestNat mask j.val = true ↔ j ∈ U := by
  let f : Fin k → ℕ := fun j => if j ∈ U then 1 else 0
  refine ⟨encodeDigits 2 k f,
    encodeDigits_lt f (fun j => by dsimp [f]; split_ifs <;> omega), fun j => ?_⟩
  rw [bitTestNat_eq_true_iff]
  have hdec := decodeDigits_encodeDigits (base := 2) (by omega) f
    (fun i => by dsimp [f]; split_ifs <;> omega) j
  rw [decodeDigits_getD j.isLt] at hdec
  rw [hdec]
  dsimp [f]; split_ifs with hU <;> simp [hU]

/-! ### Part 5: Hall Bitmask Equivalence and Disjoint Subset Partitioning -/

theorem hallCheckBool_eq_true_iff (G : DigraphRep) (k δ : ℕ)
    (parts : List (Bool × List ℕ)) (digits : List ℕ) {twoPowK : ℕ}
    (htwo : twoPowK = 2 ^ k) :
    hallCheckBool G k δ parts digits twoPowK = true ↔
      HallSatisfied k parts.length
        (fun j => guessDemand G k δ parts digits j.val)
        (fun i => guessSupply k parts digits i.val)
        (fun j i => guessCompat k parts digits j.val i.val) := by
  unfold hallCheckBool HallSatisfied
  rw [htwo, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  have hsum_filter : ∀ (m : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ),
      (((List.range m).filter p).map f).sum =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => p i.val = true), f i.val := by
    intro m p f
    have hnd : ((List.range m).filter p).Nodup := List.nodup_range.filter _
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_bij
      (fun x hx => ⟨x, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (List.mem_filter.mp (List.mem_toFinset.mp hx)).2⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun i hi => ⟨i.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩), rfl⟩)
      (fun _ _ => rfl)
  constructor
  · intro h U
    obtain ⟨mask, hmask_lt, hmask⟩ := exists_mask_for_finset k U
    have hm := h mask hmask_lt
    rw [hsum_filter, hsum_filter] at hm
    have hU_eq : Finset.univ.filter (fun j : Fin k => bitTestNat mask j.val = true) = U := by
      ext j; simp [hmask j]
    have hNU_eq : Finset.univ.filter (fun i : Fin parts.length =>
          ((List.range k).any fun j => bitTestNat mask j && guessCompat k parts digits j i.val) =
            true) =
        Finset.univ.filter (fun i : Fin parts.length =>
          ∃ j ∈ U, guessCompat k parts digits j.val i.val = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_range,
        Bool.and_eq_true]
      constructor
      · rintro ⟨j, hj, hb, hc⟩; exact ⟨⟨j, hj⟩, (hmask ⟨j, hj⟩).mp hb, hc⟩
      · rintro ⟨j, hjU, hc⟩; exact ⟨j.val, j.isLt, (hmask j).mpr hjU, hc⟩
    rw [hU_eq, hNU_eq] at hm
    exact hm
  · intro h mask hmask_lt
    rw [hsum_filter, hsum_filter]
    set U := Finset.univ.filter (fun j : Fin k => bitTestNat mask j.val = true)
    have hNU_eq : Finset.univ.filter (fun i : Fin parts.length =>
          ((List.range k).any fun j => bitTestNat mask j && guessCompat k parts digits j i.val) =
            true) =
        Finset.univ.filter (fun i : Fin parts.length =>
          ∃ j ∈ U, guessCompat k parts digits j.val i.val = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, U]
      constructor
      · rintro ⟨j, hj, hb, hc⟩; exact ⟨⟨j, hj⟩, hb, hc⟩
      · rintro ⟨j, hb, hc⟩; exact ⟨j.val, j.isLt, hb, hc⟩
    rw [hNU_eq]
    exact h U

/-- Partition a subset of `S` (`∑ j, x j ≤ S.card`) into pairwise disjoint finsets
`E j ⊆ S` with `(E j).card = x j`. -/
theorem exists_disjoint_subsets_of_sum_le {V : Type*} {k : ℕ}
    (S : Finset V) (x : Fin k → ℕ) (hsum : ∑ j : Fin k, x j ≤ S.card) :
    ∃ E : Fin k → Finset V,
      (∀ j, E j ⊆ S) ∧ (∀ j, (E j).card = x j) ∧
      Pairwise (fun j₁ j₂ => Disjoint (E j₁) (E j₂)) := by
  classical
  induction k generalizing S with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    rw [Fin.sum_univ_succ] at hsum
    have hx0 : x 0 ≤ S.card := by omega
    obtain ⟨E0, hE0S, hE0card⟩ := Finset.exists_subset_card_eq hx0
    have hrem : ∑ j : Fin k, x j.succ ≤ (S \ E0).card := by
      rw [Finset.card_sdiff_of_subset hE0S]; omega
    obtain ⟨E', hE'S, hE'card, hE'pw⟩ := ih (S \ E0) (fun j => x j.succ) hrem
    refine ⟨Fin.cons E0 E', ?_, ?_, ?_⟩
    · intro j; cases j using Fin.cases with
      | zero => exact hE0S
      | succ j => exact (hE'S j).trans Finset.sdiff_subset
    · intro j; cases j using Fin.cases with
      | zero => exact hE0card
      | succ j => exact hE'card j
    · intro j₁ j₂ hne
      cases j₁ using Fin.cases with
      | zero =>
        cases j₂ using Fin.cases with
        | zero => exact absurd rfl hne
        | succ j₂ =>
          exact Disjoint.mono_right (hE'S j₂) disjoint_sdiff_self_right
      | succ j₁ =>
        cases j₂ using Fin.cases with
        | zero =>
          exact Disjoint.mono_left (hE'S j₁) disjoint_sdiff_self_left
        | succ j₂ =>
          exact hE'pw (fun h => hne (congrArg Fin.succ h))

end

end Papers.arxiv_2312_01804
