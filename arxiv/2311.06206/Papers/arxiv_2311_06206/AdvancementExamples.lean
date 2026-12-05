module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, Robert P. Streit, "Parallel
   Algorithms for Equilevel Predicates", arXiv:2311.06206, https://arxiv.org/abs/2311.06206.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.HousingMarket.TopTradingCycles
public import CslibFrontier.Algorithms.Lean.StableMatching.DeferredAcceptance
public import Papers.arxiv_2311_06206.Advancement
public import Papers.arxiv_2311_06206.Lattice

import CslibFrontier.Foundations.Combinatorics.FunctionalGraph

/-!
# Section 6 Examples: Man-Optimal Stable Marriage and Housing Allocation

This module formalizes the two matching-market applications in Section 6 of Vijay K. Garg and
Robert P. Streit, *Parallel Algorithms for Equilevel Predicates* (`arXiv:2311.06206`,
`main.tex:819-913`):

* **Example 1: Man-Optimal Stable Marriage (`main.tex:819-861, 912`)**:
  Using `Cslib.Algorithms.Lean.StableMatching.Instance`, we prove `B_stableMarriage_iff_isStable`,
  efficient advancement (`hasEfficientAdvancement_stableMarriage`), both meet- and join-closure
  (`isLatticeLinear_stableMarriage`, `isDualLatticeLinear_stableMarriage` — Knuth–Conway lattice
  theorem), and unique satisfaction of `B_mosm` by `I.deferredAcceptance`
  (`B_mosm_iff_eq_deferredAcceptance`, `isSolitary_mosm`).
* **Example 2: Shapley–Scarf Housing Allocation (`main.tex:864-909`)**:
  Using `Cslib.Algorithms.Lean.HousingMarket.Instance`, we prove
  `exists_nonempty_housingSubmatching`, `B_housing_iff_eq_ttc` (exact equivalence with the strict
  core and Gale's Top Trading Cycles `I.ttc`), `isSolitary_housing`, and
  `hasEfficientAdvancement_housing`.
-/

public section

namespace Papers.arxiv_2311_06206

/-! ## Section 6, Example 1: Man-Optimal Stable Marriage (`main.tex:819-861, 912`) -/

section StableMarriageExample

open Cslib.Algorithms.Lean.StableMatching

/-- The distributive lattice `[0 .. n - 1]^n` of proposer choice-rank vectors for an `n`-agent
stable marriage instance (`main.tex:825-827`). -/
abbrev smLattice (n : ℕ) : ChainPoset n :=
  ChainPoset.gridLattice n (n - 1)

/-- The `0`-indexed choice rank `G[j] : Fin n` of proposer `j` in ideal `G` (for `0 < n`). -/
@[expose] noncomputable def smChoice {n : ℕ} (hn : 0 < n) (G : (smLattice n).Ideal) (j : Fin n) :
    Fin n :=
  ⟨(smLattice n).coord G j, by
    have h := (smLattice n).coord_le_chainLen G j
    have hlen : (smLattice n).chainLen j = n - 1 := ChainPoset.productChains_chainLen _ j
    omega⟩

/-- The ideal in `smLattice n` encoding a matching `μ : Matching n` via proposer ranks. -/
noncomputable def smIdealOfMatching {n : ℕ} (hn : 0 < n) (I : Instance n) (μ : Matching n) :
    (smLattice n).Ideal :=
  (ChainPoset.productChainsOrderIso (fun _ : Fin n => n - 1)).symm fun j =>
    ⟨(I.propRank j (μ j)).val, by have := (I.propRank j (μ j)).isLt; omega⟩

theorem coord_smIdealOfMatching {n : ℕ} (hn : 0 < n) (I : Instance n) (μ : Matching n)
    (j : Fin n) :
    (smLattice n).coord (smIdealOfMatching hn I μ) j = (I.propRank j (μ j)).val := by
  have h1 := ChainPoset.productChainsOrderIso_apply_val (fun _ : Fin n => n - 1)
    (smIdealOfMatching hn I μ) j
  unfold smIdealOfMatching at h1 ⊢
  rw [OrderIso.apply_symm_apply] at h1
  exact h1.symm

/-- **Forbidden proposer in Stable Marriage (`main.tex:838-840`)**:
proposer `j` (currently assigned woman `z = mpref[j][G[j]]`) is forbidden in `G` iff some proposer
`i` has `z = mpref[i][k]` for some `k ≤ G[i]` and woman `z` strictly prefers `i` to `j`. -/
@[expose] def smForbidden {n : ℕ} (hn : 0 < n) (I : Instance n)
    (G : (smLattice n).Ideal) (j : Fin n) : Prop :=
  let z := I.propPref j (smChoice hn G j)
  ∃ (i : Fin n) (k : Fin n), k.val ≤ (smLattice n).coord G i ∧
    z = I.propPref i k ∧ I.RecvPrefers z i j

/-- **Stable Marriage Lattice Predicate `B_stableMarriage` (`main.tex:835-840`)**:
no proposer `j` is forbidden in `G`. -/
@[expose] def B_stableMarriage {n : ℕ} (hn : 0 < n) (I : Instance n) :
    (smLattice n).Ideal → Prop :=
  fun G => ∀ j : Fin n, ¬ smForbidden hn I G j

/-- **Man-Optimal Stable Marriage Predicate `B_mosm` (`main.tex:855-856`)**:
the least-element predicate derived from `B_stableMarriage`. -/
@[expose] def B_mosm {n : ℕ} (hn : 0 < n) (I : Instance n) : (smLattice n).Ideal → Prop :=
  leastPredicate (smLattice n) (B_stableMarriage hn I)

/-- **Faithfulness of `B_stableMarriage` (`main.tex:835-853`)**: an ideal `G` satisfies
`B_stableMarriage I G` iff `G` encodes a stable matching `μ` (`I.IsStable μ`). -/
theorem B_stableMarriage_iff_isStable {n : ℕ} (hn : 0 < n) (I : Instance n)
    (G : (smLattice n).Ideal) :
    B_stableMarriage hn I G ↔
      ∃ μ : Matching n, I.IsStable μ ∧ G = smIdealOfMatching hn I μ := by
  constructor
  · intro hB
    let f : Fin n → Fin n := fun j => I.propPref j (smChoice hn G j)
    have hfinj : Function.Injective f := by
      intro j₁ j₂ hEq
      by_contra hne
      rcases lt_trichotomy (I.recvRank (f j₁) j₁) (I.recvRank (f j₁) j₂) with hlt | hEqR | hgt
      · have hrecv : I.RecvPrefers (f j₂) j₁ j₂ := hEq ▸ hlt
        exact hB j₂ ⟨j₁, smChoice hn G j₁, le_rfl, hEq.symm, hrecv⟩
      · exact hne (I.recvRank_injective _ hEqR)
      · exact hB j₁ ⟨j₂, smChoice hn G j₂, le_rfl, hEq, hgt⟩
    let μ : Matching n := permOfInjective f hfinj
    refine ⟨μ, ?_, ?_⟩
    · rintro i z ⟨hprop, hrecv⟩
      let j : Fin n := μ.symm z
      have hμj : f j = z := by
        change μ j = z
        exact μ.apply_symm_apply z
      let k : Fin n := I.propRank i z
      have hk_lt : k.val < (smLattice n).coord G i := by
        have hμi : I.propRank i (μ i) = smChoice hn G i := by
          change I.propRank i (I.propPref i (smChoice hn G i)) = smChoice hn G i
          exact I.propRank_propPref i _
        unfold Instance.PropPrefers at hprop
        rw [hμi] at hprop
        exact hprop
      have hrecv' : I.RecvPrefers (f j) i j := hμj.symm ▸ hrecv
      exact hB j ⟨i, k, hk_lt.le, hμj.trans (I.propPref_propRank i z).symm, hrecv'⟩
    · refine (smLattice n).ext_coord fun j => ?_
      rw [coord_smIdealOfMatching]
      change (smLattice n).coord G j = (I.propRank j (I.propPref j (smChoice hn G j))).val
      rw [I.propRank_propPref]
      rfl
  · rintro ⟨μ, hstab, rfl⟩ j ⟨i, k, hk, hzEq, hrecv⟩
    have hchoice : smChoice hn (smIdealOfMatching hn I μ) j = I.propRank j (μ j) :=
      Fin.ext (coord_smIdealOfMatching hn I μ j)
    have hz : I.propPref j (smChoice hn (smIdealOfMatching hn I μ) j) = μ j := by
      rw [hchoice, I.propPref_propRank]
    rw [hz] at hzEq hrecv
    rw [coord_smIdealOfMatching] at hk
    have hk_le : k ≤ I.propRank i (μ i) := hk
    rcases lt_or_eq_of_le hk_le with hk_lt | rfl
    · have hprop : I.PropPrefers i (μ j) (μ i) := by
        unfold Instance.PropPrefers
        rwa [hzEq, I.propRank_propPref]
      exact hstab i (μ j) ⟨hprop, by simpa using hrecv⟩
    · rw [I.propPref_propRank] at hzEq
      have hij : i = j := μ.injective hzEq.symm
      subst hij
      exact lt_irrefl _ hrecv

/-- Soundness of `smForbidden`: every `smForbidden` proposer is forbidden for `B_stableMarriage`. -/
theorem smForbidden_imp_isForbidden {n : ℕ} (hn : 0 < n) (I : Instance n)
    {G : (smLattice n).Ideal} {j : Fin n} (h : smForbidden hn I G j) :
    IsForbidden (smLattice n) (B_stableMarriage hn I) j G := by
  intro H hGH hcoord hBH
  obtain ⟨i, k, hk, hzEq, hrecv⟩ := h
  have hchoice : smChoice hn H j = smChoice hn G j := Fin.ext hcoord
  refine hBH j ⟨i, k, hk.trans ((smLattice n).coord_mono hGH i), ?_, ?_⟩
  · simpa [hchoice] using hzEq
  · simpa [hchoice] using hrecv

/-- `B_stableMarriage` satisfies the Efficient Advancement Property (`main.tex:835-860`). -/
theorem hasEfficientAdvancement_stableMarriage {n : ℕ} (hn : 0 < n) (I : Instance n) :
    ∃ A : (smLattice n).Ideal → Finset (Fin n),
      HasEfficientAdvancement (smLattice n) (B_stableMarriage hn I) A := by
  classical
  refine ⟨fun G => Finset.univ.filter (smForbidden hn I G), fun G hnotB => ⟨?_, ?_⟩⟩
  · unfold B_stableMarriage at hnotB
    push Not at hnotB
    obtain ⟨j, hj⟩ := hnotB
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  · intro j hj
    exact smForbidden_imp_isForbidden hn I (Finset.mem_filter.1 hj).2

/-- `B_stableMarriage` is lattice-linear (closed under meets, `main.tex:829, 912`). -/
theorem isLatticeLinear_stableMarriage {n : ℕ} (hn : 0 < n) (I : Instance n) :
    IsLatticeLinear (smLattice n) (B_stableMarriage hn I) := by
  rw [isLatticeLinear_iff_forall_exists_forbidden hn]
  intro G hnotB
  obtain ⟨A, hA⟩ := hasEfficientAdvancement_stableMarriage hn I
  obtain ⟨⟨j, hj⟩, hall⟩ := hA G hnotB
  exact ⟨j, hall j hj⟩

/-- `B_stableMarriage` is also dual-lattice-linear (closed under joins, `main.tex:912-913`):
the coordinatewise maximum of two stable matchings gives every proposer its worse partner and every
receiver its better partner, which is again a stable matching (Knuth–Conway lattice theorem). -/
theorem isDualLatticeLinear_stableMarriage {n : ℕ} (hn : 0 < n) (I : Instance n) :
    IsDualLatticeLinear (smLattice n) (B_stableMarriage hn I) := by
  classical
  intro G H hG hH
  obtain ⟨μ, hμ, rfl⟩ := (B_stableMarriage_iff_isStable hn I G).1 hG
  obtain ⟨ν, hν, rfl⟩ := (B_stableMarriage_iff_isStable hn I H).1 hH
  -- Partition proposers: `S = {i | ν i is strictly better than μ i for i}`.
  let S : Finset (Fin n) := Finset.univ.filter fun i => I.propRank i (ν i) < I.propRank i (μ i)
  have hmaps : ∀ i ∈ S, μ.symm (ν i) ∈ S := by
    intro i hi
    have hlt : I.propRank i (ν i) < I.propRank i (μ i) := (Finset.mem_filter.1 hi).2
    have hrecv_lt : I.recvRank (ν i) (μ.symm (ν i)) < I.recvRank (ν i) i :=
      hμ.recvRank_lt hlt
    have hne : μ.symm (ν i) ≠ i := fun heq => lt_irrefl _ (heq ▸ hrecv_lt)
    have hprop_le : ¬ I.propRank (μ.symm (ν i)) (μ (μ.symm (ν i))) <
        I.propRank (μ.symm (ν i)) (ν (μ.symm (ν i))) := by
      intro hbad
      have hbad2 := hν.recvRank_lt (by simpa using hbad)
      rw [Equiv.symm_apply_apply] at hbad2
      exact lt_asymm hrecv_lt hbad2
    have hprop_ne : I.propRank (μ.symm (ν i)) (ν (μ.symm (ν i))) ≠
        I.propRank (μ.symm (ν i)) (μ (μ.symm (ν i))) := fun heq => by
      have h1 := I.propRank_injective _ heq
      rw [Equiv.apply_symm_apply] at h1
      exact hne (ν.injective h1)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      lt_of_le_of_ne (not_lt.1 (by simpa using hprop_le)) hprop_ne⟩
  have hbij : Set.BijOn (fun i => μ.symm (ν i)) (S : Set (Fin n)) (S : Set (Fin n)) :=
    (Set.Finite.injOn_iff_bijOn_of_mapsTo (Finset.finite_toSet S)
      (fun i hi => Finset.mem_coe.2 (hmaps i (Finset.mem_coe.1 hi)))).1
      (μ.symm.injective.comp ν.injective).injOn
  -- Hence for any `j ∈ S`, `μ j` prefers `j` to `ν.symm (μ j)`.
  have hS_iff_recv : ∀ j : Fin n, j ∈ S → I.recvRank (μ j) j < I.recvRank (μ j) (ν.symm (μ j)) := by
    intro j hj
    obtain ⟨i, hiS, hij⟩ := hbij.surjOn (Finset.mem_coe.2 hj)
    have hνi : ν i = μ j := by
      have := congrArg μ hij
      simpa using this
    have hi_eq : ν.symm (μ j) = i := by rw [← hνi, Equiv.symm_apply_apply]
    have hlt := (Finset.mem_filter.1 (Finset.mem_coe.1 hiS)).2
    have hrecv := hμ.recvRank_lt hlt
    rw [hνi, Equiv.symm_apply_apply, ← hi_eq] at hrecv
    exact hrecv
  -- Define the join matching `ξ` assigning each proposer `j` to its worse partner in `{μ j, ν j}`.
  let f : Fin n → Fin n := fun j => if j ∈ S then μ j else ν j
  have hfinj : Function.Injective f := by
    intro j₁ j₂ hEq
    dsimp only [f] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact μ.injective hEq
    · -- `μ j₁ = ν j₂` with `j₁ ∈ S` and `j₂ ∉ S`, contradicting `hbij.surjOn` on `j₁ ∈ S`.
      obtain ⟨i, hiS, hij⟩ := hbij.surjOn (Finset.mem_coe.2 h1)
      have hνi : ν i = μ j₁ := by simpa using congrArg μ hij
      have hi_eq : i = j₂ := ν.injective (hνi.trans hEq)
      exact absurd (hi_eq ▸ Finset.mem_coe.1 hiS) h2
    · obtain ⟨i, hiS, hij⟩ := hbij.surjOn (Finset.mem_coe.2 h2)
      have hνi : ν i = μ j₂ := by simpa using congrArg μ hij
      have hi_eq : i = j₁ := ν.injective (hνi.trans hEq.symm)
      exact absurd (hi_eq ▸ Finset.mem_coe.1 hiS) h1
    · exact ν.injective hEq
  let ξ : Matching n := permOfInjective f hfinj
  have hξ_rank : ∀ j : Fin n,
      (I.propRank j (ξ j)).val =
        max (I.propRank j (μ j)).val (I.propRank j (ν j)).val := by
    intro j
    change (I.propRank j (if j ∈ S then μ j else ν j)).val = _
    split_ifs with hj
    · have hlt : (I.propRank j (ν j)).val < (I.propRank j (μ j)).val := (Finset.mem_filter.1 hj).2
      omega
    · have hge : (I.propRank j (μ j)).val ≤ (I.propRank j (ν j)).val := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact hj
      omega
  have hξ_eq : smIdealOfMatching hn I μ ⊔ smIdealOfMatching hn I ν = smIdealOfMatching hn I ξ := by
    refine (smLattice n).ext_coord fun j => ?_
    rw [(smLattice n).coord_sup, coord_smIdealOfMatching, coord_smIdealOfMatching,
      coord_smIdealOfMatching, hξ_rank]
  rw [hξ_eq]
  refine (B_stableMarriage_iff_isStable hn I _).2 ⟨ξ, ?_, rfl⟩
  -- Prove `I.IsStable ξ`: each receiver gets its better partner between `μ` and `ν`.
  rintro p r ⟨hprop, hrecv⟩
  have hprop_μ : I.propRank p r < I.propRank p (μ p) ∨ I.propRank p r < I.propRank p (ν p) := by
    have hlt : (I.propRank p r).val < (I.propRank p (ξ p)).val := hprop
    rw [hξ_rank p] at hlt
    rcases lt_max_iff.1 hlt with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hrecv_le : I.recvRank r (ξ.symm r) ≤ I.recvRank r (μ.symm r) ∧
      I.recvRank r (ξ.symm r) ≤ I.recvRank r (ν.symm r) := by
    let j := ξ.symm r
    have hfj : f j = r := by
      change ξ j = r
      exact ξ.apply_symm_apply r
    dsimp only [f] at hfj
    split_ifs at hfj with hjS
    · have hj_eq : j = μ.symm r := by rw [← hfj, Equiv.symm_apply_apply]
      refine ⟨hj_eq ▸ le_rfl, ?_⟩
      have hlt := hS_iff_recv j hjS
      rw [hfj] at hlt
      exact hlt.le
    · have hj_eq : j = ν.symm r := by rw [← hfj, Equiv.symm_apply_apply]
      refine ⟨?_, hj_eq ▸ le_rfl⟩
      by_cases hμr : μ.symm r ∈ S
      · obtain ⟨i, hiS, hij⟩ := hbij.surjOn (Finset.mem_coe.2 hμr)
        have hνi : ν i = r := by
          have := congrArg μ hij
          simpa using this
        have hij_eq : i = j := ν.injective (hνi.trans hfj.symm)
        exact absurd (hij_eq ▸ Finset.mem_coe.1 hiS) hjS
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hμr
        rcases eq_or_lt_of_le hμr with hEq | hlt
        · have h1 := I.propRank_injective _ hEq
          rw [Equiv.apply_symm_apply] at h1
          have : μ.symm r = j := ν.injective (h1.symm.trans hfj.symm)
          exact this ▸ le_rfl
        · have hlt' : I.propRank (μ.symm r) r < I.propRank (μ.symm r) (ν (μ.symm r)) := by
            simpa using hlt
          rw [show (Equiv.symm ξ) r = (Equiv.symm ν) r from hj_eq]
          exact (hν.recvRank_lt hlt').le
  rcases hprop_μ with h1 | h2
  · exact lt_asymm (lt_of_lt_of_le hrecv hrecv_le.1) (hμ.recvRank_lt h1)
  · exact lt_asymm (lt_of_lt_of_le hrecv hrecv_le.2) (hν.recvRank_lt h2)

/-- **Man-Optimal Stable Marriage (`main.tex:855-861`)**: `B_mosm` is solitary, detectable, and
uniquely satisfied by `I.deferredAcceptance`. -/
theorem B_mosm_iff_eq_deferredAcceptance {n : ℕ} (hn : 0 < n) (I : Instance n)
    (G : (smLattice n).Ideal) :
    B_mosm hn I G ↔ G = smIdealOfMatching hn I I.deferredAcceptance := by
  constructor
  · rintro ⟨hBG, hleast⟩
    obtain ⟨μ, hμ, rfl⟩ := (B_stableMarriage_iff_isStable hn I G).1 hBG
    have hopt : I.IsProposerOptimal μ := by
      refine ⟨hμ, fun ν hν p => ?_⟩
      have hle := hleast (smIdealOfMatching hn I ν)
        ((B_stableMarriage_iff_isStable hn I _).2 ⟨ν, hν, rfl⟩)
      have hc := (smLattice n).coord_mono hle p
      rw [coord_smIdealOfMatching, coord_smIdealOfMatching] at hc
      exact hc
    rw [(I.isProposerOptimal_iff μ).1 hopt]
  · rintro rfl
    refine ⟨(B_stableMarriage_iff_isStable hn I _).2
      ⟨I.deferredAcceptance, I.isStable_deferredAcceptance, rfl⟩, fun H hBH => ?_⟩
    obtain ⟨ν, hν, rfl⟩ := (B_stableMarriage_iff_isStable hn I H).1 hBH
    refine ((smLattice n).le_iff_coord_le).2 fun p => ?_
    rw [coord_smIdealOfMatching, coord_smIdealOfMatching]
    exact I.propRank_deferredAcceptance_le hν p

theorem isSolitary_mosm {n : ℕ} (hn : 0 < n) (I : Instance n) :
    IsSolitary (smLattice n) (B_mosm hn I) :=
  isSolitary_leastPredicate (smLattice n) (B_stableMarriage hn I)

end StableMarriageExample

/-! ## Section 6, Example 2: Shapley–Scarf Housing Allocation (`main.tex:864-909`) -/

section HousingAllocationExample

open Cslib.Algorithms.Lean.HousingMarket

/-- The distributive lattice `[0 .. n - 1]^n` of agent proposal counts for an `n`-agent
Shapley–Scarf housing market (`main.tex:880-889`). -/
abbrev housingLattice (n : ℕ) : ChainPoset n :=
  ChainPoset.gridLattice n (n - 1)

/-- The `0`-indexed rank `G[i] : Fin n` currently wished by agent `i` (for `0 < n`). -/
@[expose] noncomputable def housingChoice {n : ℕ} (hn : 0 < n) (G : (housingLattice n).Ideal)
    (i : Fin n) : Fin n :=
  ⟨(housingLattice n).coord G i, by
    have h := (housingLattice n).coord_le_chainLen G i
    have hlen : (housingLattice n).chainLen i = n - 1 := ChainPoset.productChains_chainLen _ i
    omega⟩

/-- The house `wish(G, i) = pref[i][G[i]]` currently proposed to by agent `i`. -/
@[expose] noncomputable def housingWish {n : ℕ} (hn : 0 < n) (I : Instance n)
    (G : (housingLattice n).Ideal) (i : Fin n) : Fin n :=
  I.pref i (housingChoice hn G i)

/-- The ideal in `housingLattice n` encoding an allocation `μ : Allocation n`. -/
noncomputable def housingIdealOfAllocation {n : ℕ} (hn : 0 < n) (I : Instance n)
    (μ : Allocation n) : (housingLattice n).Ideal :=
  (ChainPoset.productChainsOrderIso (fun _ : Fin n => n - 1)).symm fun i =>
    ⟨(I.rank i (μ i)).val, by have := (I.rank i (μ i)).isLt; omega⟩

theorem coord_housingIdealOfAllocation {n : ℕ} (hn : 0 < n) (I : Instance n) (μ : Allocation n)
    (i : Fin n) :
    (housingLattice n).coord (housingIdealOfAllocation hn I μ) i = (I.rank i (μ i)).val := by
  have h1 := ChainPoset.productChainsOrderIso_apply_val (fun _ : Fin n => n - 1)
    (housingIdealOfAllocation hn I μ) i
  unfold housingIdealOfAllocation at h1 ⊢
  rw [OrderIso.apply_symm_apply] at h1
  exact h1.symm

theorem housingWish_housingIdealOfAllocation {n : ℕ} (hn : 0 < n) (I : Instance n)
    (μ : Allocation n) (i : Fin n) :
    housingWish hn I (housingIdealOfAllocation hn I μ) i = μ i := by
  unfold housingWish
  have hc : housingChoice hn (housingIdealOfAllocation hn I μ) i = I.rank i (μ i) :=
    Fin.ext (coord_housingIdealOfAllocation hn I μ i)
  rw [hc, I.pref_rank]

/-- `matching(G)` (`main.tex:892-894`): every agent proposes to a distinct house. -/
@[expose] def housingMatching {n : ℕ} (hn : 0 < n) (I : Instance n)
    (G : (housingLattice n).Ideal) : Prop :=
  Function.Injective (housingWish hn I G)

/-- `submatching(G, J)` (`main.tex:896-898`): the houses wished by agents in `J` form a
permutation of `J`. -/
@[expose] def housingSubmatching {n : ℕ} (hn : 0 < n) (I : Instance n)
    (G : (housingLattice n).Ideal) (J : Finset (Fin n)) : Prop :=
  Set.BijOn (housingWish hn I G) (J : Set (Fin n)) (J : Set (Fin n))

/-- **Existence of a nonempty submatching (`main.tex:900`)**: for every `G` (with `0 < n`), there
always exists a nonempty subset `J ⊆ Fin n` satisfying `housingSubmatching I G J` (namely the
periodic points of `housingWish I G`). -/
theorem exists_nonempty_housingSubmatching {n : ℕ} (hn : 0 < n) (I : Instance n)
    (G : (housingLattice n).Ideal) :
    ∃ J : Finset (Fin n), J.Nonempty ∧ housingSubmatching hn I G J := by
  classical
  let J : Finset (Fin n) :=
    Finset.univ.filter fun i => i ∈ Function.periodicPts (housingWish hn I G)
  have hJcoe : (J : Set (Fin n)) = Function.periodicPts (housingWish hn I G) := by
    ext i; simp [J]
  obtain ⟨k, hk⟩ :=
    Cslib.FunctionalGraph.exists_iterate_mem_periodicPts (housingWish hn I G) ⟨0, hn⟩
  refine ⟨J, ⟨(housingWish hn I G)^[k] ⟨0, hn⟩, by simpa [J] using hk⟩, ?_⟩
  unfold housingSubmatching
  rw [hJcoe]
  exact Function.bijOn_periodicPts (housingWish hn I G)

/-- **Housing Allocation Predicate `B_housing` (`main.tex:901-902`)**: `G` is a matching and no
strictly smaller state `F < G` has a submatching `J` on which `F` differs from `G`. -/
@[expose] def B_housing {n : ℕ} (hn : 0 < n) (I : Instance n) : (housingLattice n).Ideal → Prop :=
  fun G =>
    housingMatching hn I G ∧
    ∀ F : (housingLattice n).Ideal, F < G → ∀ J : Finset (Fin n),
      housingSubmatching hn I F J →
        ∀ j ∈ J, (housingLattice n).coord F j = (housingLattice n).coord G j

/-- **Exact Core / TTC Characterization of `B_housing` (`main.tex:877-904`)**:
`B_housing I G` holds iff `G` encodes Gale's Top Trading Cycles allocation `I.ttc` (the unique
allocation in the strict core of the Shapley–Scarf housing market). -/
theorem B_housing_iff_eq_ttc {n : ℕ} (hn : 0 < n) (I : Instance n) (G : (housingLattice n).Ideal) :
    B_housing hn I G ↔ G = housingIdealOfAllocation hn I I.ttc := by
  classical
  constructor
  · rintro ⟨hmatch, hcore⟩
    let μ : Allocation n :=
      Cslib.Algorithms.Lean.StableMatching.permOfInjective (housingWish hn I G) hmatch
    have hGeq : G = housingIdealOfAllocation hn I μ := by
      refine (housingLattice n).ext_coord fun i => ?_
      rw [coord_housingIdealOfAllocation]
      change (housingLattice n).coord G i = (I.rank i (I.pref i (housingChoice hn G i))).val
      rw [I.rank_pref]
      rfl
    have hstrict : I.InStrictCore μ := by
      rintro S ⟨ν, hSmaps, hle, i₀, hi₀, hlt⟩
      let F : (housingLattice n).Ideal :=
        (ChainPoset.productChainsOrderIso (fun _ : Fin n => n - 1)).symm fun i =>
          if i ∈ S then ⟨(I.rank i (ν i)).val, by have := (I.rank i (ν i)).isLt; omega⟩
          else ⟨(I.rank i (μ i)).val, by have := (I.rank i (μ i)).isLt; omega⟩
      have hcoordF : ∀ i : Fin n, (housingLattice n).coord F i =
          if i ∈ S then (I.rank i (ν i)).val else (I.rank i (μ i)).val := by
        intro i
        have h1 := ChainPoset.productChainsOrderIso_apply_val (fun _ : Fin n => n - 1) F i
        dsimp only [F] at h1
        rw [OrderIso.apply_symm_apply] at h1
        rw [← h1]
        split_ifs <;> rfl
      have hcoordG : ∀ i : Fin n, (housingLattice n).coord G i = (I.rank i (μ i)).val := fun i => by
        rw [hGeq, coord_housingIdealOfAllocation]
      have hFG_le : F ≤ G := ((housingLattice n).le_iff_coord_le).2 fun i => by
        rw [hcoordF i, hcoordG i]
        split_ifs with hi
        · exact hle i hi
        · exact le_rfl
      have hFG_lt : F < G := lt_of_le_of_ne hFG_le fun heq => by
        have hc := congrArg (fun X => (housingLattice n).coord X i₀) heq
        rw [hcoordF i₀, hcoordG i₀, ite_eq_left hi₀] at hc
        exact ne_of_lt hlt (Fin.ext hc)
      have hsubm : housingSubmatching hn I F S := by
        have hwishF : ∀ i ∈ S, housingWish hn I F i = ν i := fun i hi => by
          unfold housingWish
          have hc : housingChoice hn F i = I.rank i (ν i) :=
            Fin.ext (by change (housingLattice n).coord F i = _; rw [hcoordF i, ite_eq_left hi])
          rw [hc, I.pref_rank]
        have hmapsF : Set.MapsTo (housingWish hn I F) (S : Set (Fin n)) (S : Set (Fin n)) :=
          fun i hi => by
            have hi' : i ∈ S := Finset.mem_coe.1 hi
            rw [hwishF i hi']
            exact Finset.mem_coe.2 (hSmaps i hi')
        have hinjF : Set.InjOn (housingWish hn I F) (S : Set (Fin n)) := fun a ha b hb hEq => by
          rw [hwishF a (Finset.mem_coe.1 ha), hwishF b (Finset.mem_coe.1 hb)] at hEq
          exact ν.injective hEq
        exact (Set.Finite.injOn_iff_bijOn_of_mapsTo (Finset.finite_toSet S) hmapsF).1 hinjF
      have heq_i₀ := hcore F hFG_lt S hsubm i₀ hi₀
      rw [hcoordF i₀, hcoordG i₀, ite_eq_left hi₀] at heq_i₀
      exact ne_of_lt hlt (Fin.ext heq_i₀)
    rw [hGeq, (I.inStrictCore_iff μ).1 hstrict]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro i j hEq
      rw [housingWish_housingIdealOfAllocation, housingWish_housingIdealOfAllocation] at hEq
      exact I.ttc.injective hEq
    · intro F hFG J hsubm
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀, hne_j₀⟩ := hnot
      have hle_coord : ∀ j ∈ J, (housingLattice n).coord F j ≤
          (housingLattice n).coord (housingIdealOfAllocation hn I I.ttc) j :=
        fun j _ => (housingLattice n).coord_mono hFG.le j
      let g : Fin n → Fin n := fun i => if i ∈ J then housingWish hn I F i else i
      have hginj : Function.Injective g := by
        intro a b hEq
        dsimp only [g] at hEq
        split_ifs at hEq with ha hb hb
        · exact hsubm.injOn (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) hEq
        · exact absurd (hEq ▸ Finset.mem_coe.1 (hsubm.mapsTo (Finset.mem_coe.2 ha))) hb
        · exact absurd (hEq.symm ▸ Finset.mem_coe.1 (hsubm.mapsTo (Finset.mem_coe.2 hb))) ha
        · exact hEq
      let ν : Allocation n := Cslib.Algorithms.Lean.StableMatching.permOfInjective g hginj
      have hνJ : ∀ j ∈ J, ν j = housingWish hn I F j := fun j hj => by
        change (if j ∈ J then housingWish hn I F j else j) = housingWish hn I F j
        simp [hj]
      have hrankν : ∀ j ∈ J, (I.rank j (ν j)).val = (housingLattice n).coord F j := fun j hj => by
        rw [hνJ j hj, housingWish, I.rank_pref]
        rfl
      refine I.inStrictCore_ttc J ⟨ν, fun j hj => ?_, fun j hj => ?_, j₀, hj₀, ?_⟩
      · rw [hνJ j hj]
        exact Finset.mem_coe.1 (hsubm.mapsTo (Finset.mem_coe.2 hj))
      · change (I.rank j (ν j)).val ≤ (I.rank j (I.ttc j)).val
        rw [hrankν j hj, ← coord_housingIdealOfAllocation hn I I.ttc j]
        exact hle_coord j hj
      · change (I.rank j₀ (ν j₀)).val < (I.rank j₀ (I.ttc j₀)).val
        rw [hrankν j₀ hj₀, ← coord_housingIdealOfAllocation hn I I.ttc j₀]
        exact lt_of_le_of_ne (hle_coord j₀ hj₀) hne_j₀

/-- `B_housing` is solitary (`main.tex:904`). -/
theorem isSolitary_housing {n : ℕ} (hn : 0 < n) (I : Instance n) :
    IsSolitary (housingLattice n) (B_housing hn I) := fun G H hG hH =>
  ((B_housing_iff_eq_ttc hn I G).1 hG).trans ((B_housing_iff_eq_ttc hn I H).1 hH).symm

/-- **Housing forbiddenness rule (`main.tex:907-908`)**: agent `i` is forbidden in `G` when `i`
lies outside a submatching `J` of `G` while wishing a house belonging to `J`. -/
@[expose] def housingForbidden {n : ℕ} (hn : 0 < n) (I : Instance n)
    (G : (housingLattice n).Ideal) (i : Fin n) : Prop :=
  ∃ J : Finset (Fin n), housingSubmatching hn I G J ∧ i ∉ J ∧ housingWish hn I G i ∈ J

/-- Soundness of the housing forbiddenness rule (`main.tex:907-908`). -/
theorem housingForbidden_imp_isForbidden {n : ℕ} (hn : 0 < n) (I : Instance n)
    {G : (housingLattice n).Ideal} {i : Fin n} (h : housingForbidden hn I G i) :
    IsForbidden (housingLattice n) (B_housing hn I) i G := by
  obtain ⟨J, hsubm, hiJ, hwishJ⟩ := h
  intro H hGH hcoord hBH
  obtain ⟨j, hjJ, hjEq⟩ := hsubm.surjOn (Finset.mem_coe.2 hwishJ)
  have hjJ' : j ∈ J := Finset.mem_coe.1 hjJ
  have hne : j ≠ i := fun heq => hiJ (heq ▸ hjJ')
  have hwish_i : housingWish hn I H i = housingWish hn I G i := by
    unfold housingWish
    exact congrArg (I.pref i) (Fin.ext hcoord)
  rcases eq_or_lt_of_le hGH with rfl | hlt
  · exact hne (hBH.1 hjEq)
  · have hcoord_j : (housingLattice n).coord G j = (housingLattice n).coord H j :=
      hBH.2 G hlt J hsubm j hjJ'
    have hwish_j : housingWish hn I H j = housingWish hn I G j := by
      unfold housingWish
      exact congrArg (I.pref j) (Fin.ext hcoord_j.symm)
    exact hne (hBH.1 (hwish_j.trans (hjEq.trans hwish_i.symm)))

/-- **Section 6, Example 2 (`main.tex:904-908`)**: `B_housing` satisfies the Efficient Advancement
Property; on every non-matching state (including the entire trajectory of Algorithm 3 from `⊥`),
the forbidden agents are given by `housingForbidden`. -/
theorem hasEfficientAdvancement_housing {n : ℕ} (hn : 0 < n) (I : Instance n) :
    ∃ A : (housingLattice n).Ideal → Finset (Fin n),
      HasEfficientAdvancement (housingLattice n) (B_housing hn I) A ∧
      ∀ G : (housingLattice n).Ideal, ¬ housingMatching hn I G →
        ∀ i : Fin n, i ∈ A G ↔ housingForbidden hn I G i := by
  classical
  let A : (housingLattice n).Ideal → Finset (Fin n) := fun G =>
    let F := Finset.univ.filter (housingForbidden hn I G)
    if F.Nonempty then F else Finset.univ
  have hex_forb : ∀ G : (housingLattice n).Ideal, ¬ housingMatching hn I G →
      (Finset.univ.filter (housingForbidden hn I G)).Nonempty := by
    intro G hnotM
    let f := housingWish hn I G
    let J : Finset (Fin n) := Finset.univ.filter fun x => x ∈ Function.periodicPts f
    have hJcoe : (J : Set (Fin n)) = Function.periodicPts f := by ext x; simp [J]
    have hsubm : housingSubmatching hn I G J := by
      unfold housingSubmatching; rw [hJcoe]; exact Function.bijOn_periodicPts f
    have hex_out : ∃ x : Fin n, x ∉ J := by
      by_contra hall
      push Not at hall
      have hJeq : (J : Set (Fin n)) = Set.univ := by ext x; simpa using hall x
      exact hnotM (fun a b hab =>
        hsubm.injOn (by rw [hJeq]; trivial) (by rw [hJeq]; trivial) hab)
    obtain ⟨x₀, hx₀⟩ := hex_out
    obtain ⟨k, hk⟩ := Cslib.FunctionalGraph.exists_iterate_mem_periodicPts f x₀
    have hexk : ∃ m : ℕ, f^[m] x₀ ∈ J := ⟨k, by simpa [J] using hk⟩
    let m₀ := Nat.find hexk
    have hm₀_mem : f^[m₀] x₀ ∈ J := Nat.find_spec hexk
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have : m₀ = 0 := by omega
      rw [this] at hm₀_mem
      exact hx₀ hm₀_mem
    have hprev_not : f^[m₀ - 1] x₀ ∉ J := Nat.find_min hexk (by omega)
    have hnext_mem : f (f^[m₀ - 1] x₀) ∈ J := by
      rw [← Function.iterate_succ_apply' f (m₀ - 1) x₀, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hm₀_pos]
      exact hm₀_mem
    exact ⟨f^[m₀ - 1] x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, J, hsubm, hprev_not, hnext_mem⟩⟩
  refine ⟨A, fun G hnotB => ?_, fun G hnotM i => ?_⟩
  · dsimp only [A]
    split_ifs with hne
    · exact ⟨hne, fun i hi => housingForbidden_imp_isForbidden hn I (Finset.mem_filter.1 hi).2⟩
    · refine ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun i _ H hGH _ hBH => ?_⟩
      have hmatch : housingMatching hn I G := by
        by_contra hnotM
        exact hne (hex_forb G hnotM)
      have hHeq : H = housingIdealOfAllocation hn I I.ttc := (B_housing_iff_eq_ttc hn I H).1 hBH
      have hlt : G < H := lt_of_le_of_ne hGH fun heq => hnotB (heq ▸ hBH)
      have hsubmAll : housingSubmatching hn I G Finset.univ := by
        unfold housingSubmatching
        rw [Finset.coe_univ]
        exact (Finite.injective_iff_bijective.1 hmatch).bijOn_univ
      have hcoordAll := hBH.2 G hlt Finset.univ hsubmAll
      exact hnotB (((housingLattice n).ext_coord fun j => hcoordAll j (Finset.mem_univ j)) ▸ hBH)
  · simp [A, hex_forb G hnotM]

end HousingAllocationExample

end Papers.arxiv_2311_06206
