module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2302_10496.PseudoCharFun

import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Pseudo-Characteristic Function of Cycle Graphs (Section 6, Corollary 6.3)

This module proves Corollary 6.3 of `arXiv:2302.10496` (v1) under standard Lean axioms:

* `signedCharpoly_pos_mul_negOneEdgeSign_cycleGraph`: on `SimpleGraph.cycleGraph n` (`3 ≤ n`),
  `φ_+(X) * φ_-(X) = φ_+(X^2 - 2)` in `ℝ[X]`, where `φ_+` is the unsigned cycle characteristic
  polynomial and `φ_-` is the characteristic polynomial of the cycle with one `-1` edge.
* `pseudoCharPolyPow_cycleGraph` and `pseudoCharPolyPow_of_iso_cycleGraph`: exact polynomial
  identity `β(X)^(2^n) = (φ_G(X^2 - 2))^(2^(n - 1))` in `ℝ[X]`.
* `pseudoCharFun_cycleGraph` and `pseudoCharFun_of_iso_cycleGraph`: pointwise identity
  `pseudoCharFun G x = ((G.adjMatrix ℝ).charpoly.eval (x ^ 2 - 2)) ^ ((1 : ℝ) / 2)`
  (`= Real.sqrt ((G.adjMatrix ℝ).charpoly.eval (x ^ 2 - 2))`) for all `x ≥ G.adjSpectralRadius`
  (`= 2`).
-/

public section

namespace Papers.arxiv_2302_10496

open scoped BigOperators Finset Matrix Polynomial

/-! ### 1. Adjacency, Edges, and Switching Classes on `SimpleGraph.cycleGraph n` -/

/-- `(1 : Fin n).val = 1` when `3 ≤ n`. -/
lemma fin_val_one_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (1 : Fin n).val = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt (by omega)

/-- Forward cycle adjacency `Adj i (i + 1)` on `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
lemma cycleGraph_adj_add_one_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (i + 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [add_sub_cancel_left]
  exact fin_val_one_of_three_le hn

/-- Backward cycle adjacency `Adj i (i - 1)` on `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
lemma cycleGraph_adj_sub_one_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (i - 1) := by
  have h := cycleGraph_adj_add_one_of_three_le hn (i - 1)
  rw [sub_add_cancel] at h
  exact h.symm

/-- Adjacency characterization on `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
lemma cycleGraph_adj_iff_eq_add_or_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  constructor
  · intro hadj
    rcases (SimpleGraph.cycleGraph_adj'.mp hadj) with h1 | h1
    · right
      have hv : u - v = (1 : Fin n) := Fin.ext (h1.trans (fin_val_one_of_three_le hn).symm)
      calc
        v = u - (u - v) := (sub_sub_cancel u v).symm
        _ = u - 1 := by rw [hv]
    · left
      have hv : v - u = (1 : Fin n) := Fin.ext (h1.trans (fin_val_one_of_three_le hn).symm)
      calc
        v = u + (v - u) := (add_sub_cancel u v).symm
        _ = u + 1 := by rw [hv]
  · rintro (h | h)
    · rw [h]; exact cycleGraph_adj_add_one_of_three_le hn u
    · rw [h]; exact cycleGraph_adj_sub_one_of_three_le hn u

/-- On `Fin n` with `3 ≤ n`, the two neighbors `i + 1` and `i - 1` are distinct. -/
lemma cycleGraph_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i - 1 := by
  intro heq
  have h2 : (1 : Fin n) + 1 = 0 := by
    have hsub : (i + 1) - (i - 1) = 0 := sub_eq_zero.mpr heq
    have hcalc : (i + 1) - (i - 1) = (1 : Fin n) + 1 := by abel
    exact hcalc.symm.trans hsub
  have hval := congrArg Fin.val h2
  rw [Fin.val_add, fin_val_one_of_three_le hn, Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
  omega

/-- Enumeration `i ↦ {i, i + 1}` of the `n` edges of `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
noncomputable def cycleEdgeEquiv {n : ℕ} (hn : 3 ≤ n) :
    Fin n ≃ (SimpleGraph.cycleGraph n).edgeSet := by
  have : NeZero n := ⟨by omega⟩
  refine Equiv.ofBijective
    (fun i : Fin n ↦ (⟨s(i, i + 1),
      (SimpleGraph.cycleGraph n).mem_edgeSet.mpr (cycleGraph_adj_add_one_of_three_le hn i)⟩ :
        (SimpleGraph.cycleGraph n).edgeSet)) ⟨?_, ?_⟩
  · intro i j heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hne := cycleGraph_add_one_ne_sub_one hn j
      refine hne ?_
      calc
        j + 1 = i := h1.symm
        _ = (i + 1) - 1 := (add_sub_cancel_right i 1).symm
        _ = j - 1 := by rw [h2]
  · rintro ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      have hadj : (SimpleGraph.cycleGraph n).Adj u v :=
        (SimpleGraph.cycleGraph n).mem_edgeSet.mp he₀
      rcases (cycleGraph_adj_iff_eq_add_or_sub_one hn u v).mp hadj with h1 | h2
      · refine ⟨u, Subtype.ext ?_⟩
        dsimp only
        rw [h1]
      · refine ⟨v, Subtype.ext ?_⟩
        dsimp only
        have hv1 : v + 1 = u := by rw [h2, sub_add_cancel]
        rw [hv1, Sym2.eq_swap]

private lemma cycleEdgeEquiv_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    ((cycleEdgeEquiv hn i) : Sym2 (Fin n)) = s(i, i + 1) :=
  rfl

private lemma card_edgeFinset_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    #(SimpleGraph.cycleGraph n).edgeFinset = n := by
  rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  have hc := Fintype.card_congr (cycleEdgeEquiv hn)
  rw [Fintype.card_fin] at hc
  exact hc.symm

private lemma connected_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

/-- Product of all edge signs around `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
private noncomputable def cycleSignProd {n : ℕ} (hn : 3 ≤ n)
    (π : EdgeSign (SimpleGraph.cycleGraph n)) : ℤˣ :=
  ∏ i : Fin n, π (cycleEdgeEquiv hn i)

/-- Single-negative-edge signing on `SimpleGraph.cycleGraph n` (`3 ≤ n`), assigning `-1` to
`{n - 1, 0}` and `+1` to all other edges. -/
noncomputable def negOneEdgeSign {n : ℕ} (hn : 3 ≤ n) : EdgeSign (SimpleGraph.cycleGraph n) :=
  by
    classical
    exact fun e ↦ if e = cycleEdgeEquiv hn ⟨n - 1, by omega⟩ then -1 else 1

private lemma last_add_one_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
  ext
  rw [Fin.val_add, fin_val_one_of_three_le hn, Fin.val_zero]
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]

private lemma cycleSignProd_posSign {n : ℕ} (hn : 3 ≤ n) :
    cycleSignProd hn (posSign (SimpleGraph.cycleGraph n)) = 1 := by
  simp [cycleSignProd]

private lemma cycleSignProd_negOneEdgeSign {n : ℕ} (hn : 3 ≤ n) :
    cycleSignProd hn (negOneEdgeSign hn) = -1 := by
  classical
  rw [cycleSignProd, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
  have hlast : negOneEdgeSign hn (cycleEdgeEquiv hn ⟨n - 1, by omega⟩) = -1 := by
    simp [negOneEdgeSign]
  have hrest : ∏ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
      negOneEdgeSign hn (cycleEdgeEquiv hn i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
    have he_ne : cycleEdgeEquiv hn i ≠ cycleEdgeEquiv hn ⟨n - 1, by omega⟩ :=
      fun h ↦ hne ((cycleEdgeEquiv hn).injective h)
    simp [negOneEdgeSign, he_ne]
  rw [hlast, hrest, mul_one]

private lemma isSwitchingEquiv_of_cycleSignProd_eq {n : ℕ} (hn : 3 ≤ n)
    {π₁ π₂ : EdgeSign (SimpleGraph.cycleGraph n)}
    (hprod : cycleSignProd hn π₁ = cycleSignProd hn π₂) :
    IsSwitchingEquiv (SimpleGraph.cycleGraph n) π₁ π₂ := by
  let _ : NeZero n := ⟨by omega⟩
  let g : Fin n → ℤˣ := fun j ↦ π₁ (cycleEdgeEquiv hn j) * π₂ (cycleEdgeEquiv hn j)
  have hg_prod : ∏ j : Fin n, g j = 1 := by
    dsimp only [g]
    rw [Finset.prod_mul_distrib]
    change cycleSignProd hn π₁ * cycleSignProd hn π₂ = 1
    rw [hprod, units_int_mul_self]
  let s : Fin n → ℤˣ := fun m ↦ ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m.1), g j
  refine isSwitchingEquiv_iff.mpr ⟨s, ?_⟩
  funext e
  obtain ⟨m, rfl⟩ := (cycleEdgeEquiv hn).surjective e
  symm
  rw [switchSign_apply, cycleEdgeEquiv_val hn m, vertPairSign_mk]
  have hstep : s m * s (m + 1) = g m := by
    by_cases hm : m.1 + 1 < n
    · have hval : (m + 1).1 = m.1 + 1 := by
        rw [Fin.val_add, fin_val_one_of_three_le hn, Nat.mod_eq_of_lt hm]
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < (m + 1).1) =
          insert m (Finset.univ.filter fun j : Fin n ↦ j.1 < m.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
        constructor
        · intro hj
          by_cases hjm : j.1 = m.1
          · exact Or.inl (Fin.ext hjm)
          · exact Or.inr (by omega)
        · rintro (rfl | hj) <;> omega
      have hnot : m ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < m.1) := by simp
      dsimp only [s]
      rw [hfilt, Finset.prod_insert hnot]
      calc
        (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m.1), g j) *
            (g m * ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m.1), g j)
            = ((∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m.1), g j) *
                (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m.1), g j)) * g m := by
                ac_rfl
        _ = g m := by rw [units_int_mul_self, one_mul]
    · have hm_eq : m = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hm_eq, last_add_one_fin hn]
      have hs0 : s 0 = 1 := by
        dsimp only [s]
        have hemp : (Finset.univ.filter fun j : Fin n ↦ j.1 < (0 : Fin n).1) = ∅ := by
          ext j; simp
        rw [hemp, Finset.prod_empty]
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < (⟨n - 1, by omega⟩ : Fin n).1) =
          Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n) := by
        ext j
        rw [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨_, hlt⟩ ↦ ⟨fun heq ↦ ?_, Finset.mem_univ j⟩,
          fun ⟨hne, _⟩ ↦ ⟨Finset.mem_univ j, ?_⟩⟩
        · rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
        · have hj_ne : j.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
          have hj_lt : j.1 < n := j.2
          change j.1 < n - 1
          omega
      rw [hs0, mul_one]
      dsimp only [s]
      rw [hfilt]
      have herase := Finset.mul_prod_erase Finset.univ g
        (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))
      rw [hg_prod] at herase
      calc
        (∏ x ∈ Finset.univ.erase ⟨n - 1, _⟩, g x)
            = 1 * (∏ x ∈ Finset.univ.erase ⟨n - 1, _⟩, g x) := (one_mul _).symm
        _ = (g ⟨n - 1, _⟩ * g ⟨n - 1, _⟩) * (∏ x ∈ Finset.univ.erase ⟨n - 1, _⟩, g x) := by
            rw [units_int_mul_self]
        _ = g ⟨n - 1, _⟩ * (g ⟨n - 1, _⟩ * ∏ x ∈ Finset.univ.erase ⟨n - 1, _⟩, g x) := by
            ac_rfl
        _ = g ⟨n - 1, _⟩ := by rw [herase, mul_one]
  rw [hstep]
  dsimp only [g]
  calc
    (π₁ (cycleEdgeEquiv hn m) * π₂ (cycleEdgeEquiv hn m)) * π₁ (cycleEdgeEquiv hn m)
        = (π₁ (cycleEdgeEquiv hn m) * π₁ (cycleEdgeEquiv hn m)) * π₂ (cycleEdgeEquiv hn m) := by
            ac_rfl
    _ = π₂ (cycleEdgeEquiv hn m) := by rw [units_int_mul_self, one_mul]

private lemma pseudoCharPolyPow_cycleGraph_eq_pos_mul_neg {n : ℕ} (hn : 3 ≤ n) :
    pseudoCharPolyPow (SimpleGraph.cycleGraph n) =
      (signedCharpoly ℝ (SimpleGraph.cycleGraph n) (posSign (SimpleGraph.cycleGraph n)) *
        signedCharpoly ℝ (SimpleGraph.cycleGraph n) (negOneEdgeSign hn)) ^ (2 ^ (n - 1)) := by
  classical
  set C := SimpleGraph.cycleGraph n
  rw [pseudoCharPolyPow_eq_prod_signedCharpoly]
  set Spos : Finset (EdgeSign C) := Finset.univ.filter fun π ↦ cycleSignProd hn π = 1
  set Sneg : Finset (EdgeSign C) := Finset.univ.filter fun π ↦ cycleSignProd hn π = -1
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro π _ h1 h2
    exact absurd (h1.symm.trans h2) (by decide)
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext π
    simp only [Finset.mem_union, Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact Int.units_eq_one_or (cycleSignProd hn π)
  let e₀ := cycleEdgeEquiv hn ⟨n - 1, by omega⟩
  let flip : EdgeSign C ≃ EdgeSign C :=
    { toFun := fun π e ↦ if e = e₀ then -π e else π e
      invFun := fun π e ↦ if e = e₀ then -π e else π e
      left_inv := fun π ↦ by funext e; by_cases h : e = e₀ <;> simp [h]
      right_inv := fun π ↦ by funext e; by_cases h : e = e₀ <;> simp [h] }
  have hflip_prod : ∀ π : EdgeSign C, cycleSignProd hn (flip π) = -cycleSignProd hn π := by
    intro π
    rw [cycleSignProd, cycleSignProd,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
    have h1 : flip π e₀ = -π e₀ := by simp [flip]
    have hrest : ∏ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
        flip π (cycleEdgeEquiv hn i) =
        ∏ i ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), π (cycleEdgeEquiv hn i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : cycleEdgeEquiv hn i ≠ e₀ :=
        fun h ↦ (Finset.mem_erase.mp hi).1 ((cycleEdgeEquiv hn).injective h)
      simp [flip, hne]
    rw [h1, hrest, neg_mul]
  have hcard_eq : #Spos = #Sneg := by
    refine Finset.card_bij (fun π _ ↦ flip π)
      (fun π hπ ↦ by
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        rw [hflip_prod, hπ])
      (fun _ _ _ _ h ↦ flip.injective h)
      (fun π hπ ↦ ⟨flip π, ?_, flip.apply_symm_apply π⟩)
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [hflip_prod, hπ, neg_neg]
  have hsum_card : #Spos + #Sneg = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, fintypeCard_edgeSign,
      card_edgeFinset_cycleGraph_of_three_le hn]
  have hcard_pos : #Spos = 2 ^ (n - 1) := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    omega
  have hcard_neg : #Sneg = 2 ^ (n - 1) := hcard_eq.symm.trans hcard_pos
  rw [← hunion, Finset.prod_union hdisj]
  have hprod_pos : (∏ π ∈ Spos, signedCharpoly ℝ C π) =
      (signedCharpoly ℝ C (posSign C)) ^ (2 ^ (n - 1)) := by
    have hconst : ∀ π ∈ Spos, signedCharpoly ℝ C π = signedCharpoly ℝ C (posSign C) := by
      intro π hπ
      have hp : cycleSignProd hn π = cycleSignProd hn (posSign C) := by
        rw [(Finset.mem_filter.mp hπ).2, cycleSignProd_posSign]
      exact (signedCharpoly_isSwitchingEquiv ℝ
        (isSwitchingEquiv_of_cycleSignProd_eq hn hp.symm)).symm
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard_pos]
  have hprod_neg : (∏ π ∈ Sneg, signedCharpoly ℝ C π) =
      (signedCharpoly ℝ C (negOneEdgeSign hn)) ^ (2 ^ (n - 1)) := by
    have hconst : ∀ π ∈ Sneg, signedCharpoly ℝ C π = signedCharpoly ℝ C (negOneEdgeSign hn) := by
      intro π hπ
      have hp : cycleSignProd hn π = cycleSignProd hn (negOneEdgeSign hn) := by
        rw [(Finset.mem_filter.mp hπ).2, cycleSignProd_negOneEdgeSign]
      exact (signedCharpoly_isSwitchingEquiv ℝ
        (isSwitchingEquiv_of_cycleSignProd_eq hn hp.symm)).symm
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard_neg]
  rw [hprod_pos, hprod_neg, mul_pow]

/-! ### 2. Twisted Fourier Diagonalization of `A_+` and `A_-` over `ℂ` -/

private noncomputable def cycleHalfRoot (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi / (n : ℂ))

private lemma cycleHalfRoot_ne_zero (n : ℕ) : cycleHalfRoot n ≠ 0 :=
  Complex.exp_ne_zero _

private lemma cycleHalfRoot_pow_eq_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (cycleHalfRoot n) ^ n = -1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [cycleHalfRoot]
  rw [← Complex.exp_nat_mul]
  have hexp : (n : ℂ) * (Complex.I * ↑Real.pi / (n : ℂ)) = ↑Real.pi * Complex.I := by
    field_simp [hn0]
  rw [hexp, Complex.exp_pi_mul_I]

private lemma cycleHalfRoot_pow_inj {n : ℕ} (hn : 1 ≤ n) {a b : ℕ}
    (ha : a < 2 * n) (hb : b < 2 * n) (heq : (cycleHalfRoot n) ^ a = (cycleHalfRoot n) ^ b) :
    a = b := by
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha heq.symm (by omega)).symm
  by_contra hne
  have hlt : 0 < b - a ∧ b - a < 2 * n := ⟨by omega, by omega⟩
  have hpow : (cycleHalfRoot n) ^ (b - a) = 1 := by
    have hmul : (cycleHalfRoot n) ^ a * (cycleHalfRoot n) ^ (b - a) =
        (cycleHalfRoot n) ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hle, heq, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero a (cycleHalfRoot_ne_zero n)) hmul
  dsimp only [cycleHalfRoot] at hpow
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hpow
  obtain ⟨m, hm⟩ := hpow
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlhs : (((b - a : ℕ) : ℂ) * (Complex.I * ↑Real.pi / (n : ℂ)) : ℂ).im =
      ((b - a : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    have heq : ((b - a : ℕ) : ℂ) * (Complex.I * ↑Real.pi / (n : ℂ)) =
        ((((b - a : ℕ) : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq]; simp
  have hrhs : ((m : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
    have heq : (m : ℂ) * (2 * ↑Real.pi * Complex.I) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq]; simp
  have him' : ((b - a : ℕ) : ℝ) * Real.pi / (n : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hm
    rwa [hlhs, hrhs] at him
  have hdiv : ((b - a : ℕ) : ℝ) = (m : ℝ) * (2 * (n : ℝ)) := by
    have h1 : ((b - a : ℕ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) * (n : ℝ) :=
      (div_eq_iff hn0).mp him'
    exact mul_right_cancel₀ hpi (by linear_combination h1)
  have hZ : ((b - a : ℕ) : ℤ) = m * (2 * (n : ℤ)) := by exact_mod_cast hdiv
  have hba_pos : (0 : ℤ) < ((b - a : ℕ) : ℤ) := by exact_mod_cast hlt.1
  have hba_lt : ((b - a : ℕ) : ℤ) < 2 * (n : ℤ) := by exact_mod_cast hlt.2
  have h2n_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
  rcases le_or_gt m 0 with hm0 | hmpos
  · have hnonpos : m * (2 * (n : ℤ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm0 h2n_pos.le
    linarith
  · have hm1 : (1 : ℤ) ≤ m := by omega
    have hge : 2 * (n : ℤ) ≤ m * (2 * (n : ℤ)) := by
      simpa using mul_le_mul_of_nonneg_right hm1 h2n_pos.le
    linarith

/-- Unified diagonalization of `signedAdjMatrix ℂ (cycleGraph n) π` when `π` has sign `ε ∈ {±1}`
on `{n - 1, 0}` and `+1` elsewhere, using Fourier modes `α r` with `(α r)^n = ε`. -/
private lemma charpoly_twisted_cycle_eq_prod {n : ℕ} (hn : 3 ≤ n)
    (π : EdgeSign (SimpleGraph.cycleGraph n)) (ε : ℂ) (hε_sq : ε * ε = 1)
    (hπ_last : ((π (cycleEdgeEquiv hn ⟨n - 1, by omega⟩) : ℤ) : ℂ) = ε)
    (hπ_other : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ →
      ((π (cycleEdgeEquiv hn i) : ℤ) : ℂ) = 1)
    (α : Fin n → ℂ) (hα_ne : ∀ r, α r ≠ 0)
    (hα_pow : ∀ r, (α r) ^ n = ε) (hα_inj : Function.Injective α) :
    signedCharpoly ℂ (SimpleGraph.cycleGraph n) π =
      ∏ r : Fin n, (Polynomial.X - Polynomial.C (α r + (α r)⁻¹)) := by
  let _ : NeZero n := ⟨by omega⟩
  let C := SimpleGraph.cycleGraph n
  let A := signedAdjMatrix ℂ C π
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j r ↦ (α r) ^ j.1
  let Vinv : Matrix (Fin n) (Fin n) ℂ :=
    ((n : ℂ)⁻¹) • Matrix.of fun r j ↦ ((α r)⁻¹) ^ j.1
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hε_ne : ε ≠ 0 := by
    rw [← hα_pow 0]
    exact pow_ne_zero n (hα_ne _)
  have hVV : Vinv * V = 1 := by
    ext r s
    dsimp only [Vinv, V]
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Matrix.of_apply]
    have hrewrite : ∀ j : Fin n, ((α r)⁻¹) ^ j.1 * (α s) ^ j.1 = ((α r)⁻¹ * α s) ^ j.1 :=
      fun _ ↦ (mul_pow _ _ _).symm
    simp_rw [hrewrite]
    by_cases hrs : r = s
    · subst hrs
      simp_rw [inv_mul_cancel₀ (hα_ne r), one_pow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hnC, ite_true]
    · simp only [hrs, ↓reduceIte]
      set ξ : ℂ := (α r)⁻¹ * α s
      have hξ1 : ξ ≠ 1 := fun h1 ↦ hrs (hα_inj (by
        have := congrArg (α r * ·) h1
        simpa [ξ, mul_inv_cancel_left₀ (hα_ne r)] using this.symm))
      have hξn : ξ ^ n = 1 := by
        simp only [ξ, mul_pow, inv_pow, hα_pow, inv_mul_cancel₀ hε_ne]
      have hsum_fin : (∑ j : Fin n, ξ ^ j.1) = ∑ m ∈ Finset.range n, ξ ^ m :=
        Fin.sum_univ_eq_sum_range (fun m ↦ ξ ^ m) n
      have hgeom : (∑ m ∈ Finset.range n, ξ ^ m) * (ξ - 1) = 0 := by
        rw [geom_sum_mul, hξn, sub_self]
      have hsum0 : ∑ m ∈ Finset.range n, ξ ^ m = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hξ1)
      rw [hsum_fin, hsum0, mul_zero]
  have hAV : A * V = V * Matrix.diagonal (fun r : Fin n ↦ α r + (α r)⁻¹) := by
    ext j r
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hsupp : ∀ k : Fin n, k ∉ ({j + 1, j - 1} : Finset (Fin n)) → A j k * V k r = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hnot : ¬ C.Adj j k := fun hadj ↦ by
        rcases (cycleGraph_adj_iff_eq_add_or_sub_one hn j k).mp hadj with h1 | h2
        · exact hk.1 h1
        · exact hk.2 h2
      dsimp only [A]
      rw [signedAdjMatrix_apply_of_not_adj ℂ C π hnot, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({j + 1, j - 1} : Finset (Fin n)))
      (fun k _ hk ↦ hsupp k hk),
      Finset.sum_pair (cycleGraph_add_one_ne_sub_one hn j)]
    have hplus : A j (j + 1) * V (j + 1) r = α r * (α r) ^ j.1 := by
      dsimp only [A, V]
      rw [signedAdjMatrix_apply_of_adj ℂ C π (cycleGraph_adj_add_one_of_three_le hn j),
        Matrix.of_apply]
      have he_eq : (⟨s(j, j + 1), C.mem_edgeSet.mpr (cycleGraph_adj_add_one_of_three_le hn j)⟩ :
          C.edgeSet) = cycleEdgeEquiv hn j := by
        apply Subtype.ext; rfl
      rw [he_eq]
      by_cases hj : j.1 + 1 < n
      · have hjne : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hval : (j + 1).1 = j.1 + 1 := by
          rw [Fin.val_add, fin_val_one_of_three_le hn, Nat.mod_eq_of_lt hj]
        rw [hπ_other j hjne, hval, pow_succ', one_mul]
      · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq, hπ_last, last_add_one_fin hn, Fin.val_zero, pow_zero, mul_one, ← hα_pow r]
        change (α r) ^ n = α r * (α r) ^ (n - 1)
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hminus : A j (j - 1) * V (j - 1) r = (α r)⁻¹ * (α r) ^ j.1 := by
      dsimp only [A, V]
      rw [signedAdjMatrix_apply_of_adj ℂ C π (cycleGraph_adj_sub_one_of_three_le hn j),
        Matrix.of_apply]
      have hjm1 : (j - 1) + 1 = j := sub_add_cancel j 1
      have he_eq : (⟨s(j, j - 1), C.mem_edgeSet.mpr (cycleGraph_adj_sub_one_of_three_le hn j)⟩ :
          C.edgeSet) = cycleEdgeEquiv hn (j - 1) := by
        apply Subtype.ext
        change s(j, j - 1) = s(j - 1, (j - 1) + 1)
        rw [hjm1, Sym2.eq_swap]
      rw [he_eq]
      by_cases hj0 : j.1 = 0
      · have hjeq : j = 0 := Fin.ext hj0
        subst hjeq
        have hsub1 : (0 : Fin n) - 1 = ⟨n - 1, by omega⟩ := by
          have h := last_add_one_fin hn
          calc
            (0 : Fin n) - 1 = (⟨n - 1, by omega⟩ + 1) - 1 := by rw [h]
            _ = ⟨n - 1, by omega⟩ := add_sub_cancel_right _ 1
        rw [hsub1, hπ_last, Fin.val_zero, pow_zero, mul_one]
        change ε * (α r) ^ (n - 1) = (α r)⁻¹
        apply mul_right_cancel₀ (hα_ne r)
        calc
          ε * (α r) ^ (n - 1) * α r = ε * ((α r) ^ (n - 1) * α r) := by ring
          _ = ε * (α r) ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ = ε * ε := by rw [hα_pow r]
          _ = 1 := hε_sq
          _ = (α r)⁻¹ * α r := (inv_mul_cancel₀ (hα_ne r)).symm
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        have hval : (j - 1).1 = j.1 - 1 := by
          have h := congrArg Fin.val hjm1
          rw [Fin.val_add, fin_val_one_of_three_le hn] at h
          by_cases hlt : (j - 1).1 + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · have hlt2 : (j - 1).1 < n := (j - 1).2
            have heqn : (j - 1).1 + 1 = n := by omega
            rw [heqn, Nat.mod_self] at h
            exact absurd h.symm hj0
        have hjne : j - 1 ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [hπ_other (j - 1) hjne, hval, one_mul]
        conv_rhs => rw [show j.1 = (j.1 - 1) + 1 by omega, pow_succ',
          inv_mul_cancel_left₀ (hα_ne r)]
    rw [hplus, hminus]
    dsimp only [V]
    rw [Matrix.of_apply]
    ring
  let d : Fin n → ℂ := fun r ↦ α r + (α r)⁻¹
  let VC : Matrix (Fin n) (Fin n) ℂ[X] := Polynomial.C.mapMatrix V
  have hdetV_ne : V.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hVV
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdetVC_ne : VC.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h ↦ hdetV_ne (Polynomial.C_injective (h.trans Polynomial.C_0.symm))
  have hchar_comm : Matrix.charmatrix A * VC = VC * Matrix.charmatrix (Matrix.diagonal d) := by
    have hAVC : Polynomial.C.mapMatrix A * VC =
        VC * Polynomial.C.mapMatrix (Matrix.diagonal d) := by
      dsimp only [VC]
      rw [← map_mul, ← map_mul, hAV]
    rw [Matrix.charmatrix, Matrix.charmatrix, Matrix.sub_mul, Matrix.mul_sub, hAVC]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact mul_comm _ _
  have hdet_eq := congrArg Matrix.det hchar_comm
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm VC.det _] at hdet_eq
  have hcp : A.charpoly = (Matrix.diagonal d).charpoly :=
    mul_right_cancel₀ hdetVC_ne hdet_eq
  rw [signedCharpoly_def]
  exact hcp.trans (Matrix.charpoly_diagonal d)

/-- Product formula `φ_+(X) * φ_-(X) = φ_+(X^2 - 2)` on `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
theorem signedCharpoly_pos_mul_negOneEdgeSign_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    signedCharpoly ℝ (SimpleGraph.cycleGraph n) (posSign (SimpleGraph.cycleGraph n)) *
      signedCharpoly ℝ (SimpleGraph.cycleGraph n) (negOneEdgeSign hn) =
      (signedCharpoly ℝ (SimpleGraph.cycleGraph n) (posSign (SimpleGraph.cycleGraph n))).comp
        (Polynomial.X ^ 2 - Polynomial.C 2) := by
  classical
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [Polynomial.map_mul, Polynomial.map_comp, signedCharpoly_map, signedCharpoly_map]
  have hmap_quad : Polynomial.map Complex.ofRealHom (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) =
      (Polynomial.X ^ 2 - Polynomial.C (2 : ℂ)) := by simp
  rw [hmap_quad]
  let η := cycleHalfRoot n
  have hη_ne : η ≠ 0 := cycleHalfRoot_ne_zero n
  have hη_n : η ^ n = -1 := cycleHalfRoot_pow_eq_neg_one (by omega)
  let αpos : Fin n → ℂ := fun r ↦ η ^ (2 * r.1)
  let αneg : Fin n → ℂ := fun r ↦ η ^ (2 * r.1 + 1)
  have hpos_cp : signedCharpoly ℂ (SimpleGraph.cycleGraph n)
      (posSign (SimpleGraph.cycleGraph n)) =
      ∏ r : Fin n, (Polynomial.X - Polynomial.C (αpos r + (αpos r)⁻¹)) := by
    refine charpoly_twisted_cycle_eq_prod hn _ 1 (mul_one 1) (by simp) (fun _ _ ↦ by simp) αpos
      (fun r ↦ pow_ne_zero _ hη_ne)
      (fun r ↦ by
        dsimp [αpos]
        rw [← pow_mul, show 2 * r.1 * n = n * (2 * r.1) by ring, pow_mul, hη_n,
          pow_mul, neg_one_sq, one_pow])
      (fun r s h ↦ Fin.ext (by
        have := cycleHalfRoot_pow_inj (by omega) (by omega) (by omega) h; omega))
  have hneg_cp : signedCharpoly ℂ (SimpleGraph.cycleGraph n) (negOneEdgeSign hn) =
      ∏ r : Fin n, (Polynomial.X - Polynomial.C (αneg r + (αneg r)⁻¹)) := by
    refine charpoly_twisted_cycle_eq_prod hn _ (-1) (by norm_num)
      (by simp [negOneEdgeSign])
      (fun i hi ↦ by
        have hne : cycleEdgeEquiv hn i ≠ cycleEdgeEquiv hn ⟨n - 1, by omega⟩ :=
          fun h ↦ hi ((cycleEdgeEquiv hn).injective h)
        simp [negOneEdgeSign, hne])
      αneg
      (fun r ↦ pow_ne_zero _ hη_ne)
      (fun r ↦ by
        dsimp [αneg]
        rw [← pow_mul, show (2 * r.1 + 1) * n = n * (2 * r.1) + n by ring,
          pow_add, pow_mul, hη_n, pow_mul, neg_one_sq, one_pow, one_mul])
      (fun r s h ↦ Fin.ext (by
        have := cycleHalfRoot_pow_inj (by omega) (by omega) (by omega) h; omega))
  rw [hpos_cp, hneg_cp]
  let β : Fin (2 * n) → ℂ := fun m ↦ η ^ m.1 + (η ^ m.1)⁻¹
  have hprod_2n : (∏ r : Fin n, (Polynomial.X - Polynomial.C (αpos r + (αpos r)⁻¹))) *
      (∏ r : Fin n, (Polynomial.X - Polynomial.C (αneg r + (αneg r)⁻¹))) =
      ∏ m : Fin (2 * n), (Polynomial.X - Polynomial.C (β m)) := by
    let eParity : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
      { toFun
          | Sum.inl r => ⟨2 * r.1, by omega⟩
          | Sum.inr r => ⟨2 * r.1 + 1, by omega⟩
        invFun m := if m.1 % 2 = 0 then Sum.inl ⟨m.1 / 2, by omega⟩
          else Sum.inr ⟨m.1 / 2, by omega⟩
        left_inv x := by
          cases x with
          | inl r =>
            have hmod : (2 * r.1) % 2 = 0 := by omega
            have hdiv : (2 * r.1) / 2 = r.1 := by omega
            simp [hmod, hdiv]
          | inr r =>
            have hmod : (2 * r.1 + 1) % 2 = 1 := by omega
            have hdiv : (2 * r.1 + 1) / 2 = r.1 := by omega
            simp [hmod, hdiv]
        right_inv m := by
          by_cases hm : m.1 % 2 = 0
          · simp only [hm, ↓reduceIte]; ext; dsimp; omega
          · simp only [hm, ↓reduceIte]; ext; dsimp; omega }
    rw [← Fintype.prod_equiv eParity (fun x ↦ match x with
      | Sum.inl r => Polynomial.X - Polynomial.C (αpos r + (αpos r)⁻¹)
      | Sum.inr r => Polynomial.X - Polynomial.C (αneg r + (αneg r)⁻¹))
      (fun m ↦ Polynomial.X - Polynomial.C (β m))
      (fun x ↦ by cases x <;> rfl)]
    exact (Fintype.prod_sum_type fun x : Fin n ⊕ Fin n ↦ match x with
      | Sum.inl r => Polynomial.X - Polynomial.C (αpos r + (αpos r)⁻¹)
      | Sum.inr r => Polynomial.X - Polynomial.C (αneg r + (αneg r)⁻¹)).symm
  rw [hprod_2n]
  let eHalf : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun
        | Sum.inl r => ⟨r.1, by omega⟩
        | Sum.inr r => ⟨r.1 + n, by omega⟩
      invFun m := if h : m.1 < n then Sum.inl ⟨m.1, h⟩ else Sum.inr ⟨m.1 - n, by omega⟩
      left_inv x := by
        cases x with
        | inl r => simp [r.2]
        | inr r =>
          have hnot : ¬ (r.1 + n < n) := by omega
          simp [hnot]
      right_inv m := by
        by_cases hm : m.1 < n
        · simp [hm]
        · simp only [hm, ↓reduceDIte]; ext; dsimp; omega }
  rw [← Fintype.prod_equiv eHalf
    (fun x ↦ Polynomial.X - Polynomial.C (β (eHalf x)))
    (fun m ↦ Polynomial.X - Polynomial.C (β m))
    (fun _ ↦ rfl),
    Fintype.prod_sum_type, ← Finset.prod_mul_distrib, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hβ_shift : β (eHalf (Sum.inr r)) = -β (eHalf (Sum.inl r)) := by
    change η ^ (r.1 + n) + (η ^ (r.1 + n))⁻¹ = -(η ^ r.1 + (η ^ r.1)⁻¹)
    rw [pow_add, hη_n, mul_neg_one, inv_neg]
    ring
  have hβ_sq : (β (eHalf (Sum.inl r))) ^ 2 = (αpos r + (αpos r)⁻¹) + 2 := by
    change (η ^ r.1 + (η ^ r.1)⁻¹) ^ 2 = η ^ (2 * r.1) + (η ^ (2 * r.1))⁻¹ + 2
    have hpow2 : (η ^ r.1) ^ 2 = η ^ (2 * r.1) := by rw [← pow_mul, mul_comm]
    have hne_r : η ^ r.1 ≠ 0 := pow_ne_zero _ hη_ne
    calc
      (η ^ r.1 + (η ^ r.1)⁻¹) ^ 2
          = (η ^ r.1) ^ 2 + ((η ^ r.1) ^ 2)⁻¹ + 2 * (η ^ r.1 * (η ^ r.1)⁻¹) := by
              rw [← inv_pow]; ring
      _ = η ^ (2 * r.1) + (η ^ (2 * r.1))⁻¹ + 2 := by
          rw [hpow2, mul_inv_cancel₀ hne_r, mul_one]
  rw [hβ_shift, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  calc
    (Polynomial.X - Polynomial.C (β (eHalf (Sum.inl r)))) *
        (Polynomial.X - Polynomial.C (-β (eHalf (Sum.inl r))))
        = Polynomial.X ^ 2 - Polynomial.C ((β (eHalf (Sum.inl r))) ^ 2) := by
            rw [map_neg, sub_neg_eq_add]
            ext d
            simp [sq, mul_add, add_mul, sub_eq_add_neg]
    _ = Polynomial.X ^ 2 - Polynomial.C 2 - Polynomial.C (αpos r + (αpos r)⁻¹) := by
        rw [hβ_sq, map_add, sub_add_eq_sub_sub, sub_right_comm]

/-! ### 3. Corollary 6.3: Polynomial and Pointwise Forms -/

/-- Transport of `pseudoCharPolyPow` across a graph isomorphism `φ : G ≃g H`. -/
theorem pseudoCharPolyPow_congr {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    pseudoCharPolyPow G = pseudoCharPolyPow H := by
  rw [pseudoCharPolyPow_eq_prod_signedCharpoly, pseudoCharPolyPow_eq_prod_signedCharpoly]
  let signEquiv : EdgeSign G ≃ EdgeSign H :=
    { toFun := fun π e ↦ π ⟨Sym2.map φ.symm e.1, by
        rcases e with ⟨e₀, he₀⟩
        induction e₀ using Sym2.ind with
        | _ u v => exact G.mem_edgeSet.mpr (φ.symm.map_rel_iff.mpr (H.mem_edgeSet.mp he₀))⟩
      invFun := fun π e ↦ π ⟨Sym2.map φ e.1, by
        rcases e with ⟨e₀, he₀⟩
        induction e₀ using Sym2.ind with
        | _ u v => exact H.mem_edgeSet.mpr (φ.map_rel_iff.mpr (G.mem_edgeSet.mp he₀))⟩
      left_inv := fun π ↦ by
        funext ⟨e₀, he₀⟩
        dsimp only
        congr 1
        apply Subtype.ext
        induction e₀ using Sym2.ind with | _ u v => simp
      right_inv := fun π ↦ by
        funext ⟨e₀, he₀⟩
        dsimp only
        congr 1
        apply Subtype.ext
        induction e₀ using Sym2.ind with | _ u v => simp }
  refine Fintype.prod_equiv signEquiv _ _ fun π ↦ ?_
  have hmat : signedAdjMatrix ℝ G π =
      Matrix.reindex φ.toEquiv.symm φ.toEquiv.symm (signedAdjMatrix ℝ H (signEquiv π)) := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RelIso.coe_fn_toEquiv,
      Equiv.symm_symm]
    by_cases hadj : G.Adj u v
    · have hadjH : H.Adj (φ u) (φ v) := φ.map_rel_iff.mpr hadj
      rw [signedAdjMatrix_apply_of_adj ℝ G π hadj,
        signedAdjMatrix_apply_of_adj ℝ H (signEquiv π) hadjH]
      simp only [signEquiv, Equiv.coe_fn_mk]
      congr 1; congr 1; congr 1
      apply Subtype.ext; simp
    · have hnotH : ¬ H.Adj (φ u) (φ v) := fun h ↦ hadj (φ.map_rel_iff.mp h)
      rw [signedAdjMatrix_apply_of_not_adj ℝ G π hadj,
        signedAdjMatrix_apply_of_not_adj ℝ H (signEquiv π) hnotH]
  rw [signedCharpoly_def, signedCharpoly_def, hmat, Matrix.charpoly_reindex]

/-- Transport of `(G.adjMatrix R).charpoly` across a graph isomorphism `φ : G ≃g H`. -/
theorem adjMatrix_charpoly_congr (R : Type*) [CommRing R] {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    (G.adjMatrix R).charpoly = (H.adjMatrix R).charpoly := by
  rw [← signedCharpoly_posSign R G, ← signedCharpoly_posSign R H]
  have hmat : signedAdjMatrix R G (posSign G) =
      Matrix.reindex φ.toEquiv.symm φ.toEquiv.symm (signedAdjMatrix R H (posSign H)) := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RelIso.coe_fn_toEquiv,
      Equiv.symm_symm, signedAdjMatrix_posSign, SimpleGraph.adjMatrix_apply, φ.map_rel_iff]
  rw [signedCharpoly_def, signedCharpoly_def, hmat, Matrix.charpoly_reindex]

/-- Spectral radius of `SimpleGraph.cycleGraph n` (`3 ≤ n`) equals `2`. -/
theorem adjSpectralRadius_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).adjSpectralRadius = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hreg : (SimpleGraph.cycleGraph (m + 3)).IsRegularOfDegree 2 :=
    fun v ↦ SimpleGraph.cycleGraph_degree_three_le
  simpa using hreg.adjSpectralRadius_eq

/-- Corollary 6.3 (polynomial form on `SimpleGraph.cycleGraph n`, `3 ≤ n`):
`pseudoCharPolyPow (cycleGraph n)` equals
`(((cycleGraph n).adjMatrix ℝ).charpoly.comp (X ^ 2 - C 2)) ^ (2 ^ (n - 1))`. -/
theorem pseudoCharPolyPow_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    pseudoCharPolyPow (SimpleGraph.cycleGraph n) =
      ((((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly).comp
        (Polynomial.X ^ 2 - Polynomial.C 2)) ^ (2 ^ (n - 1)) := by
  rw [pseudoCharPolyPow_cycleGraph_eq_pos_mul_neg hn,
    signedCharpoly_pos_mul_negOneEdgeSign_cycleGraph hn, signedCharpoly_posSign]

/-- Corollary 6.3 (polynomial form for any graph `G` isomorphic to `SimpleGraph.cycleGraph n`,
`3 ≤ n`). -/
theorem pseudoCharPolyPow_of_iso_cycleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 3 ≤ n)
    (φ : G ≃g SimpleGraph.cycleGraph n) :
    pseudoCharPolyPow G =
      (((G.adjMatrix ℝ).charpoly).comp (Polynomial.X ^ 2 - Polynomial.C 2)) ^
        (2 ^ (Fintype.card V - 1)) := by
  have hcard : Fintype.card V = n := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  rw [pseudoCharPolyPow_congr φ, adjMatrix_charpoly_congr ℝ φ, hcard,
    pseudoCharPolyPow_cycleGraph hn]

/-- Corollary 6.3 (pointwise real form for any graph `G` isomorphic to `SimpleGraph.cycleGraph n`,
`3 ≤ n`): for every `x ≥ G.adjSpectralRadius` (`= 2`),
`pseudoCharFun G x = (((G.adjMatrix ℝ).charpoly).eval (x ^ 2 - 2)) ^ ((1 : ℝ) / 2)`. -/
theorem pseudoCharFun_of_iso_cycleGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 3 ≤ n)
    (φ : G ≃g SimpleGraph.cycleGraph n) {x : ℝ} (hx : G.adjSpectralRadius ≤ x) :
    pseudoCharFun G x =
      (((G.adjMatrix ℝ).charpoly).eval (x ^ 2 - 2)) ^ ((1 : ℝ) / 2) := by
  have hcardV : Fintype.card V = n := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  have hcardE : #G.edgeFinset = n := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_congr φ.mapEdgeSet,
      ← Set.toFinset_card, ← SimpleGraph.edgeFinset, card_edgeFinset_cycleGraph_of_three_le hn]
  have hρ : G.adjSpectralRadius = 2 := by
    rw [φ.adjSpectralRadius_eq, adjSpectralRadius_cycleGraph_of_three_le hn]
  have hx2 : 2 ≤ x := hρ ▸ hx
  have hxsq : G.adjSpectralRadius ≤ x ^ 2 - 2 := by
    rw [hρ]; nlinarith [hx2]
  have hnn : 0 ≤ ((G.adjMatrix ℝ).charpoly).eval (x ^ 2 - 2) := by
    rw [← signedCharpoly_posSign ℝ G]
    exact signedCharpoly_eval_nonneg_of_ge_adjSpectralRadius G (posSign G) hxsq
  rw [pseudoCharFun_eq_rpow_pseudoCharPolyPow_of_ge_spectralRadius G hx,
    pseudoCharPolyPow_of_iso_cycleGraph hn φ, hcardV, hcardE,
    Polynomial.eval_pow, Polynomial.eval_comp]
  have heval_quad : (Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)).eval x = x ^ 2 - 2 := by simp
  rw [heval_quad, ← Real.rpow_natCast _ (2 ^ (n - 1)), ← Real.rpow_mul hnn]
  congr 1
  push_cast
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
  rw [inv_pow, hpow]
  have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h2ne]

/-- Corollary 6.3 (`Real.sqrt` form on `SimpleGraph.cycleGraph n`, `3 ≤ n`): for every `x ≥ 2`,
`pseudoCharFun (cycleGraph n) x` equals
`Real.sqrt (((cycleGraph n).adjMatrix ℝ).charpoly.eval (x ^ 2 - 2))`. -/
theorem pseudoCharFun_cycleGraph {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 2 ≤ x) :
    pseudoCharFun (SimpleGraph.cycleGraph n) x =
      Real.sqrt ((((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly).eval (x ^ 2 - 2)) := by
  have hx' : (SimpleGraph.cycleGraph n).adjSpectralRadius ≤ x := by
    rwa [adjSpectralRadius_cycleGraph_of_three_le hn]
  rw [pseudoCharFun_of_iso_cycleGraph hn SimpleGraph.Iso.refl hx', Real.sqrt_eq_rpow]

/-- Sharpness of `2 ≤ x` in Corollary 6.3: on `SimpleGraph.cycleGraph 4` at `x = -3 < 2`
(where `x ^ 2 - 2 = 7 ≥ 2`), `pseudoCharFun (cycleGraph 4) (-3) < 0 ≤ √(φ_{C_4}(7))`. -/
theorem pseudoCharFun_cycleGraph_four_neg_three :
    pseudoCharFun (SimpleGraph.cycleGraph 4) (-3) < 0 ∧
      0 ≤ Real.sqrt ((((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charpoly).eval
        ((-3 : ℝ) ^ 2 - 2)) ∧
      pseudoCharFun (SimpleGraph.cycleGraph 4) (-3) ≠
        Real.sqrt ((((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charpoly).eval
          ((-3 : ℝ) ^ 2 - 2)) := by
  classical
  let G := SimpleGraph.cycleGraph 4
  have hchar : (G.adjMatrix ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C (4 : ℝ)) := by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have h00 : ¬ G.Adj 0 0 := G.loopless.irrefl 0
    have h11 : ¬ G.Adj 1 1 := G.loopless.irrefl 1
    have h22 : ¬ G.Adj 2 2 := G.loopless.irrefl 2
    have h33 : ¬ G.Adj 3 3 := G.loopless.irrefl 3
    have h01 : G.Adj 0 1 := by decide
    have h10 : G.Adj 1 0 := h01.symm
    have h12 : G.Adj 1 2 := by decide
    have h21 : G.Adj 2 1 := h12.symm
    have h23 : G.Adj 2 3 := by decide
    have h32 : G.Adj 3 2 := h23.symm
    have h30 : G.Adj 3 0 := by decide
    have h03 : G.Adj 0 3 := h30.symm
    have h02 : ¬ G.Adj 0 2 := by decide
    have h20 : ¬ G.Adj 2 0 := by decide
    have h13 : ¬ G.Adj 1 3 := by decide
    have h31 : ¬ G.Adj 3 1 := by decide
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue,
      Matrix.charmatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = (3 : Fin 4) by decide, Fin.succAbove, Fin.lt_def]
    norm_num [SimpleGraph.adjMatrix_apply, h00, h11, h22, h33, h01, h10, h12, h21, h23, h32,
      h30, h03, h02, h20, h13, h31]
    simp only [map_ofNat]
    ring
  have hpoly : pseudoCharPolyPow G =
      ((Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2 * Polynomial.X ^ 2 *
        (Polynomial.X ^ 2 - Polynomial.C (4 : ℝ))) ^ (2 ^ 3) := by
    rw [pseudoCharPolyPow_cycleGraph (by decide : 3 ≤ 4), hchar]
    congr 1
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    simp only [map_ofNat]
    ring
  have hprod_nz : (∏ i : EigSqIdx G, (Polynomial.X ^ 2 - Polynomial.C (eigSqVal G i)) ^
      (totalSignedEigMultiplicity G i) : ℝ[X]).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro i _
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, zero_pow (by norm_num), zero_sub]
    exact pow_ne_zero _ (neg_ne_zero.mpr (eigSqVal_pos G i).ne')
  have hrm_lhs : (pseudoCharPolyPow G).rootMultiplicity 0 = totalSignedZeroMultiplicity G := by
    have hX : (Polynomial.X : ℝ[X]) ^ totalSignedZeroMultiplicity G =
        (Polynomial.X - Polynomial.C (0 : ℝ)) ^ totalSignedZeroMultiplicity G := by simp
    rw [pseudoCharPolyPow_def, hX,
      Polynomial.rootMultiplicity_mul (mul_ne_zero
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 0)) (fun h ↦ hprod_nz (by simp [h]))),
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hprod_nz), add_zero]
  have hrm_rhs : (((Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2 * Polynomial.X ^ 2 *
      (Polynomial.X ^ 2 - Polynomial.C (4 : ℝ))) ^ (2 ^ 3) : ℝ[X]).rootMultiplicity 0 = 16 := by
    have hq_nz : (((Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2 *
        (Polynomial.X ^ 2 - Polynomial.C (4 : ℝ))) ^ 8 : ℝ[X]).eval 0 ≠ 0 := by norm_num
    have hreorder : ((Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2 * Polynomial.X ^ 2 *
        (Polynomial.X ^ 2 - Polynomial.C (4 : ℝ))) ^ (2 ^ 3) =
        (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 16 *
          (((Polynomial.X ^ 2 - Polynomial.C (2 : ℝ)) ^ 2 *
            (Polynomial.X ^ 2 - Polynomial.C (4 : ℝ))) ^ 8) := by
      simp only [map_zero, sub_zero]
      ring
    rw [hreorder,
      Polynomial.rootMultiplicity_mul (mul_ne_zero
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 0)) (fun h ↦ hq_nz (by simp [h]))),
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot]), add_zero]
  have htot0 : totalSignedZeroMultiplicity G = 16 := by
    rw [← hrm_lhs, hpoly, hrm_rhs]
  have hcardE : #G.edgeFinset = 4 := by
    simpa using card_edgeFinset_cycleGraph_of_three_le (by decide : 3 ≤ 4)
  have hm0 : pseudoZeroMult G = 1 := by
    rw [pseudoZeroMult_eq_avgSignedZeroMultiplicity, avgSignedZeroMultiplicity_def, htot0, hcardE]
    norm_num
  have hρ : G.adjSpectralRadius = 2 := adjSpectralRadius_cycleGraph_of_three_le (by decide : 3 ≤ 4)
  have hneg : pseudoCharFun G (-3) < 0 := by
    rw [pseudoCharFun_apply, hm0, Real.rpow_one]
    have hpos_prod : 0 < ∏ i : EigSqIdx G,
        ((-3 : ℝ) ^ 2 - eigSqVal G i) ^ (pseudoMult G i) := by
      refine Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos ?_ _
      have hle : eigSqVal G i ≤ G.adjSpectralRadius ^ 2 := eigSqVal_le_adjSpectralRadius_sq G i
      rw [hρ] at hle
      linarith
    nlinarith
  have hsqrt : 0 ≤ Real.sqrt ((G.adjMatrix ℝ).charpoly.eval ((-3 : ℝ) ^ 2 - 2)) :=
    Real.sqrt_nonneg _
  exact ⟨hneg, hsqrt, ne_of_lt (lt_of_lt_of_le hneg hsqrt)⟩

end Papers.arxiv_2302_10496
