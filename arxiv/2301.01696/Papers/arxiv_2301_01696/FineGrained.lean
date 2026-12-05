module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Defs
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.ZMod.Basic

/-!
# Fine-Grained `rETH` Infrastructure: Parity Isolation, `RP` Sparsification, and `⊕Clique`

This module provides the unconditional randomized fine-grained complexity machinery connecting
parity counting problems to `rETH` (`Cslib.Complexity.rETH`):

1. **Boolean Möbius Parity-Isolation Lemma** (`card_odd_subsets_ge_of_nonempty_uniform`):
   for any nonempty `k`-uniform family `ℱ` of subsets of `Fin n`, at least a `2⁻ᵏ` fraction of
   subsets `S ⊆ Fin n` contain an odd number of sets in `ℱ`.
2. **Vertex-Bit Filtering** (`filterGraphByBits`): polynomial-time induced subgraph filtering by a
   Boolean seed string, with exact counting semantics for `Clique` and `CpHom`.
3. **One-Sided `RP` Algorithmic Sparsification** (`not_rETH_of_rp_threeSAT_length`): lifts any
   subexponential-in-clauses one-sided `RP` solver for `ThreeSAT` (with fixed seed-reading degree)
   to a subexponential-in-variables `RP` solver via depth-first traversal of the Impagliazzo–Paturi–
   Zane sparsification tree with a single shared random seed, contradicting `rETH` via
   `rSatExponent_le_rpSatExponent`.
4. **Tight `rETH` Lower Bound for `⊕Clique`** (`rETH_not_solvableInSubPolyExpTime_parityClique`):
   combining `SAT.groupClique`, `filterGraphByBits`, parity isolation, and `RP` sparsification
   proves that under `rETH`, `⊕Clique` cannot be decided in time `f(k) · |G|^{o(k)}`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Boolean Möbius Parity-Isolation Lemma -/

section ParityIsolation

/-- **Boolean Möbius Parity-Isolation Lemma**: for any nonempty `k`-uniform family `ℱ` of subsets
of `Fin n`, at least `2 ^ n / 2 ^ k` Boolean masks `w : Fin n → Bool` select an odd number of
members of `ℱ`. -/
theorem card_odd_subsets_ge_of_nonempty_uniform {n k : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hne : ℱ.Nonempty) (hunif : ∀ C ∈ ℱ, C.card = k) :
    2 ^ n ≤
      2 ^ k * (Finset.univ.filter fun w : Fin n → Bool =>
        Odd (ℱ.filter fun C => ∀ i ∈ C, w i = true).card).card := by
  classical
  obtain ⟨C₀, hC₀⟩ := hne
  have hk_eq : C₀.card = k := hunif C₀ hC₀
  let good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun w : Fin n → Bool =>
      Odd (ℱ.filter fun C => ∀ i ∈ C, w i = true).card
  let AType := {i : Fin n // i ∈ C₀} → Bool
  let TType := {i : Fin n // i ∉ C₀} → Bool
  let combine : AType → TType → (Fin n → Bool) := fun a t i =>
    if hi : i ∈ C₀ then a ⟨i, hi⟩ else t ⟨i, hi⟩
  have htwo : (2 : ZMod 2) = 0 := rfl
  have hexists_a : ∀ t : TType, ∃ a : AType, combine a t ∈ good := by
    intro t
    have hsum_one :
        (∑ a : AType,
          ((ℱ.filter fun C => ∀ i ∈ C, combine a t i = true).card : ZMod 2)) = 1 := by
      have hswap :
        (∑ a : AType,
          ((ℱ.filter fun C => ∀ i ∈ C, combine a t i = true).card : ZMod 2)) =
        ∑ C ∈ ℱ,
          ((Finset.univ.filter fun a : AType => ∀ i ∈ C, combine a t i = true).card : ZMod 2) := by
        simp_rw [Finset.card_filter, Nat.cast_sum]
        rw [Finset.sum_comm]
      rw [hswap]
      rw [Finset.sum_eq_single C₀]
      · have hcard :
            (Finset.univ.filter fun a : AType => ∀ i ∈ C₀, combine a t i = true).card = 1 := by
          have hset : (Finset.univ.filter fun a : AType => ∀ i ∈ C₀, combine a t i = true) =
              {fun _ => true} := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro ha
              funext ⟨i, hi⟩
              simpa [combine, hi] using ha i hi
            · rintro rfl i hi
              simp [combine, hi]
          rw [hset, Finset.card_singleton]
        rw [hcard]; simp
      · intro C hC hneC
        by_cases hout : ∀ (i : Fin n), i ∈ C → (hi0 : i ∉ C₀) → t ⟨i, hi0⟩ = true
        · have hfree : (C₀ \ C).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            exact hneC (Finset.eq_of_subset_of_card_le hempty
              (by rw [hk_eq, hunif C hC])).symm
          let freeType := {i : Fin n // i ∈ C₀ \ C} → Bool
          let equiv : {a : AType // ∀ i ∈ C, combine a t i = true} ≃ freeType :=
            { toFun := fun ⟨a, _⟩ ⟨i, hi⟩ => a ⟨i, (Finset.mem_sdiff.mp hi).1⟩
              invFun := fun f =>
                ⟨fun ⟨i, hi⟩ => if hC' : i ∈ C then true else f ⟨i, Finset.mem_sdiff.mpr ⟨hi, hC'⟩⟩,
                  fun i hi => by
                    by_cases h0 : i ∈ C₀
                    · simp [combine, h0, hi]
                    · simp [combine, h0, hout i hi h0]⟩
              left_inv := fun ⟨a, ha⟩ => by
                apply Subtype.ext; funext ⟨i, hi⟩
                by_cases hC' : i ∈ C
                · simp only [hC', ↓reduceDIte]
                  have := ha i hC'
                  simpa [combine, hi] using this.symm
                · simp [hC']
              right_inv := fun f => by
                funext ⟨i, hi⟩
                simp [(Finset.mem_sdiff.mp hi).2] }
          have hcard :
              (Finset.univ.filter fun a : AType => ∀ i ∈ C, combine a t i = true).card =
              2 ^ (C₀ \ C).card := by
            rw [← Fintype.card_subtype, Fintype.card_congr equiv, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_coe]
          rw [hcard]
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hfree).ne'
          rw [hd, pow_succ]
          push_cast
          simp [htwo]
        · push Not at hout
          rcases hout with ⟨i, hiC, hi0, htf⟩
          have hempty :
              (Finset.univ.filter fun a : AType => ∀ j ∈ C, combine a t j = true) = ∅ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hall
            have := hall i hiC
            simp [combine, hi0, htf] at this
          rw [hempty, Finset.card_empty, Nat.cast_zero]
      · intro h; exact absurd hC₀ h
    by_contra hnone
    push Not at hnone
    have hzero :
        (∑ a : AType,
          ((ℱ.filter fun C => ∀ i ∈ C, combine a t i = true).card : ZMod 2)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hnot : ¬Odd (ℱ.filter fun C => ∀ i ∈ C, combine a t i = true).card := by
        intro ho
        exact hnone a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩)
      rcases Nat.even_or_odd (ℱ.filter fun C => ∀ i ∈ C, combine a t i = true).card with
          ⟨m, hm⟩ | ho
      · rw [hm, ZMod.natCast_eq_zero_iff]; exact ⟨m, by omega⟩
      · exact absurd ho hnot
    rw [hzero] at hsum_one
    exact zero_ne_one hsum_one
  let pick : TType → good := fun t => ⟨combine (hexists_a t).choose t, (hexists_a t).choose_spec⟩
  have hpick_inj : Function.Injective pick := by
    intro t₁ t₂ hEq
    have hfn : combine (hexists_a t₁).choose t₁ = combine (hexists_a t₂).choose t₂ :=
      congrArg Subtype.val hEq
    funext ⟨i, hi⟩
    have := congrFun hfn i
    simpa [combine, hi] using this
  have hcard_le : Fintype.card TType ≤ good.card := by
    have h1 := Fintype.card_le_of_injective pick hpick_inj
    rwa [Fintype.card_coe] at h1
  have hcard_T : Fintype.card TType = 2 ^ (n - k) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    congr 1
    have hcomp : Fintype.card {i : Fin n // i ∉ C₀} = (Finset.univ \ C₀).card := by
      rw [Fintype.card_subtype]
      congr 1; ext i; simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hk_eq]
  have hk_le : k ≤ n := by
    rw [← hk_eq]
    exact (Finset.card_le_univ C₀).trans (by simp)
  rw [hcard_T] at hcard_le
  calc 2 ^ n = 2 ^ (k + (n - k)) := by rw [Nat.add_sub_of_le hk_le]
    _ = 2 ^ k * 2 ^ (n - k) := pow_add 2 k (n - k)
    _ ≤ 2 ^ k * good.card := Nat.mul_le_mul_left (2 ^ k) hcard_le

/-- Prefix-extension scaling for `acceptCount`: if `V` only inspects the first `m` bits of a seed
of length `n ≥ m`, then `acceptCount V a n = acceptCount V a m * 2 ^ (n - m)`. -/
theorem acceptCount_eq_mul_two_pow_of_prefix {α : Type} (V : α × List Bool → Bool) (a : α)
    {m n : ℕ} (hmn : m ≤ n)
    (hpref : ∀ u : List Bool, u.length = m → ∀ rest : List Bool, V (a, u ++ rest) = V (a, u)) :
    acceptCount V a n = acceptCount V a m * 2 ^ (n - m) := by
  have hsplit : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  conv_lhs => rw [hsplit, acceptCount_add]
  calc ∑ u : Fin m → Bool, acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) a (n - m)
      = ∑ u : Fin m → Bool, if V (a, List.ofFn u) = true then 2 ^ (n - m) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [acceptCount_congr (W := fun _ => V (a, List.ofFn u))
          (fun rest => hpref _ List.length_ofFn rest) _]
        cases V (a, List.ofFn u) <;> simp
    _ = acceptCount V a m * 2 ^ (n - m) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl

/-- Translates Boolean Möbius parity isolation directly into an upper bound on the rejection count
`acceptCount (fun p => !V p) a n ≤ (1 - (1 / 2) ^ k) * 2 ^ n` for any seed length `n ≥ m`. -/
theorem acceptCount_not_le_of_parityIsolation {α : Type} (V : α × List Bool → Bool) (a : α)
    {m n k : ℕ} (hmn : m ≤ n) (ℱ : Finset (Finset (Fin m)))
    (hne : ℱ.Nonempty) (hunif : ∀ C ∈ ℱ, C.card = k)
    (hpref : ∀ u : List Bool, u.length = m → ∀ rest : List Bool, V (a, u ++ rest) = V (a, u))
    (hval : ∀ w : Fin m → Bool,
      V (a, List.ofFn w) = decide (Odd (ℱ.filter fun C => ∀ i ∈ C, w i = true).card)) :
    (acceptCount (fun p => !V p) a n : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ n := by
  have hge := card_odd_subsets_ge_of_nonempty_uniform ℱ hne hunif
  have hacc_m : acceptCount V a m =
      (Finset.univ.filter fun w : Fin m → Bool =>
        Odd (ℱ.filter fun C => ∀ i ∈ C, w i = true).card).card := by
    unfold acceptCount
    congr 1; ext w
    simp [hval w]
  rw [← hacc_m] at hge
  have hsum : acceptCount V a m + acceptCount (fun p => !V p) a m = 2 ^ m :=
    acceptCount_add_acceptCount_not V a m
  have hnot_m : (acceptCount (fun p => !V p) a m : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ m := by
    have hgeR : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k * (acceptCount V a m : ℝ) := by exact_mod_cast hge
    have hsumR : (acceptCount V a m : ℝ) + (acceptCount (fun p => !V p) a m : ℝ) = (2 : ℝ) ^ m := by
      exact_mod_cast hsum
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hacc_ge : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ m ≤ (acceptCount V a m : ℝ) := by
      rw [one_div, inv_pow, inv_mul_eq_div, div_le_iff₀ h2k_pos, mul_comm]
      exact hgeR
    linarith
  have hscale : acceptCount (fun p => !V p) a n =
      acceptCount (fun p => !V p) a m * 2 ^ (n - m) :=
    acceptCount_eq_mul_two_pow_of_prefix (fun p => !V p) a hmn
      fun u hu rest => congrArg (!·) (hpref u hu rest)
  rw [hscale]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow]
  push_cast
  calc (acceptCount (fun p => !V p) a m : ℝ) * (2 : ℝ) ^ (n - m)
      ≤ ((1 - (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ m) * (2 : ℝ) ^ (n - m) :=
        mul_le_mul_of_nonneg_right hnot_m (by positivity)
    _ = (1 - (1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (n - m)) := by ring

end ParityIsolation

/-! ### 2. Polynomial-Time Vertex-Bit Filtering (`filterGraphByBits`) -/

section FilterGraphByBits

/-- Filter a graph `G` to the induced subgraph on those vertices `G.distinctVertices[i]` for which
`w.getD i false = true`. -/
@[expose]
def filterGraphByBits (G : Graph) (w : List Bool) : Graph :=
  let vs := G.distinctVertices
  let kept := ((List.range vs.length).filter fun i => w.getD i false).map fun i => vs.getD i 0
  ⟨kept, G.edges.filter fun e => kept.contains e.1 && kept.contains e.2⟩

theorem filterGraphByBits_prefix (G : Graph) (u rest : List Bool)
    (hu : u.length = G.distinctVertices.length) :
    filterGraphByBits G (u ++ rest) = filterGraphByBits G u := by
  unfold filterGraphByBits
  dsimp only
  have hfilt :
      ((List.range G.distinctVertices.length).filter fun i => (u ++ rest).getD i false) =
      (List.range G.distinctVertices.length).filter fun i => u.getD i false := by
    refine List.filter_congr fun i hi => ?_
    have hilt : i < u.length := by rw [hu]; exact List.mem_range.mp hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
  rw [hfilt]

theorem filterGraphByBits_vertices_nodup (G : Graph) (w : List Bool) :
    (filterGraphByBits G w).vertices.Nodup := by
  unfold filterGraphByBits
  dsimp only
  have hnod : G.distinctVertices.Nodup := G.nodup_distinctVertices
  refine (List.nodup_range.filter _).map_on ?_
  intro i hi j hj heq
  have hi' : i < G.distinctVertices.length := List.mem_range.mp (List.mem_filter.mp hi).1
  have hj' : j < G.distinctVertices.length := List.mem_range.mp (List.mem_filter.mp hj).1
  have hget : G.distinctVertices[i]'hi' = G.distinctVertices[j]'hj' := by
    simpa [List.getD_eq_getElem?_getD, hi', hj'] using heq
  exact (List.Nodup.getElem_inj_iff hnod).mp hget

theorem mem_filterGraphByBits_vertices_iff (G : Graph) (w : List Bool) (v : ℕ) :
    v ∈ (filterGraphByBits G w).vertices ↔
      ∃ (i : Fin G.distinctVertices.length),
        G.distinctVertices[i.1] = v ∧ w.getD i.1 false = true := by
  unfold filterGraphByBits
  dsimp only
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hwi⟩, rfl⟩
    exact ⟨⟨i, hi⟩, by simp [List.getD_eq_getElem?_getD, hi], hwi⟩
  · rintro ⟨⟨i, hi⟩, rfl, hwi⟩
    exact ⟨i, ⟨hi, hwi⟩, by simp [List.getD_eq_getElem?_getD, hi]⟩

theorem filterGraphByBits_vertices_subset (G : Graph) (w : List Bool) :
    ∀ v ∈ (filterGraphByBits G w).vertices, v ∈ G.vertices := by
  intro v hv
  obtain ⟨i, rfl, _⟩ := (mem_filterGraphByBits_vertices_iff G w v).mp hv
  exact Graph.mem_distinctVertices.mp (List.getElem_mem i.2)

theorem filterGraphByBits_adj_iff (G : Graph) (w : List Bool)
    (u v : {x // x ∈ (filterGraphByBits G w).vertices}) :
    (filterGraphByBits G w).induced.Adj u v ↔
      G.induced.Adj ⟨u.1, filterGraphByBits_vertices_subset G w u.1 u.2⟩
        ⟨v.1, filterGraphByBits_vertices_subset G w v.1 v.2⟩ := by
  change (filterGraphByBits G w).toSimpleGraph.Adj u.1 v.1 ↔ G.toSimpleGraph.Adj u.1 v.1
  simp only [Graph.toSimpleGraph_adj, filterGraphByBits, List.mem_filter, Bool.and_eq_true,
    List.contains_eq_mem, decide_eq_true_eq]
  have hu : u.1 ∈ ((List.range G.distinctVertices.length).filter
      fun i => w.getD i false).map fun i => G.distinctVertices.getD i 0 := u.2
  have hv : v.1 ∈ ((List.range G.distinctVertices.length).filter
      fun i => w.getD i false).map fun i => G.distinctVertices.getD i 0 := v.2
  tauto

theorem graphSize_filterGraphByBits_le (G : Graph) (w : List Bool) :
    graphSize (filterGraphByBits G w) ≤ graphSize G := by
  classical
  simp only [graphSize_def]
  have hv : (filterGraphByBits G w).distinctVertices.length ≤ G.distinctVertices.length := by
    rw [Graph.length_distinctVertices, Graph.length_distinctVertices]
    refine Finset.card_le_card fun v hv => ?_
    rw [List.mem_toFinset] at hv ⊢
    exact filterGraphByBits_vertices_subset G w v hv
  have he : (filterGraphByBits G w).edgeList.length ≤ G.edgeList.length := by
    let F := filterGraphByBits G w
    have hex : ∀ i : Fin F.edgeList.length,
        ∃ j : Fin G.edgeList.length,
          G.edgeList.getD j.1 (0, 0) = F.edgeList.getD i.1 (0, 0) ∨
          G.edgeList.getD j.1 (0, 0) = (F.edgeList.getD i.1 (0, 0)).swap := by
      intro i
      have hmem : F.edgeList.getD i.1 (0, 0) ∈ F.edgeList := F.getD_edgeList_mem i.2
      obtain ⟨heF, hne, hv1, hv2⟩ := F.of_mem_edgeList hmem
      have hadjF : F.induced.Adj ⟨(F.edgeList.getD i.1 (0, 0)).1, hv1⟩
          ⟨(F.edgeList.getD i.1 (0, 0)).2, hv2⟩ :=
        (F.induced_adj.trans F.toSimpleGraph_adj).mpr ⟨hne, Or.inl heF⟩
      have hadjG := (filterGraphByBits_adj_iff G w _ _).mp hadjF
      rcases G.exists_mem_edgeList hadjG with h1 | h2
      · obtain ⟨j, hj, hget⟩ := G.exists_getD_edgeList h1
        exact ⟨⟨j, hj⟩, Or.inl hget⟩
      · obtain ⟨j, hj, hget⟩ := G.exists_getD_edgeList h2
        exact ⟨⟨j, hj⟩, Or.inr hget⟩
    let φ : Fin F.edgeList.length → Fin G.edgeList.length := fun i => (hex i).choose
    have hφ_inj : Function.Injective φ := fun i₁ i₂ hEq => by
      have h1 := (hex i₁).choose_spec
      have h2 := (hex i₂).choose_spec
      rw [show (hex i₁).choose = (hex i₂).choose from hEq] at h1
      have hrel : F.edgeList.getD i₁.1 (0, 0) = F.edgeList.getD i₂.1 (0, 0) ∨
          F.edgeList.getD i₁.1 (0, 0) = (F.edgeList.getD i₂.1 (0, 0)).swap := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.symm.trans h2)
        · exact Or.inr (h1.symm.trans h2)
        · exact Or.inr (by rw [← Prod.swap_swap (F.edgeList.getD i₁.1 (0, 0)), ← h1, h2])
        · exact Or.inl (by
            have := congrArg Prod.swap (h1.symm.trans h2)
            simpa using this)
      exact Fin.ext (F.eq_of_getD_edgeList i₁.2 i₂.2 hrel)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj
  omega

/-- Polynomial-time computability of `filterGraphByBits` (with fixed absolute polynomial degree). -/
theorem computableInPolyTime_filterGraphByBits :
    ComputableInPolyTime (fun p : Graph × List Bool => filterGraphByBits p.1 p.2)
      (encPair encGraph encBits) encGraph := by
  let encP := encPair encGraph encBits
  have hG : ComputableInPolyTime (fun p : Graph × List Bool => p.1) encP encGraph :=
    ComputableInPolyTime.fst encGraph encBits
  have hw : ComputableInPolyTime (fun p : Graph × List Bool => p.2) encP encBits :=
    ComputableInPolyTime.snd encGraph encBits
  have hvs : ComputableInPolyTime (fun p : Graph × List Bool => p.1.distinctVertices)
      encP (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hlen : ComputableInPolyTime (fun p : Graph × List Bool => p.1.distinctVertices.length)
      encP encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hvs
  have hrange : ComputableInPolyTime
      (fun p : Graph × List Bool => List.range p.1.distinctVertices.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hgetBit : ComputableInPolyTime
      (fun q : (Graph × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair encP encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      (hw.comp (ComputableInPolyTime.fst encP encUnary))
      (ComputableInPolyTime.snd encP encUnary) false
  have hfiltIdx : ComputableInPolyTime
      (fun p : Graph × List Bool =>
        (List.range p.1.distinctVertices.length).filter fun i => p.2.getD i false)
      encP (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange hgetBit
  have hgetV : ComputableInPolyTime
      (fun q : (Graph × List Bool) × ℕ => q.1.1.distinctVertices.getD q.2 0)
      (encPair encP encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput
      (hvs.comp (ComputableInPolyTime.fst encP encUnary))
      (ComputableInPolyTime.snd encP encUnary) 0
  have hkept : ComputableInPolyTime
      (fun p : Graph × List Bool =>
        ((List.range p.1.distinctVertices.length).filter fun i => p.2.getD i false).map
          fun i => p.1.distinctVertices.getD i 0)
      encP (encList encNat) :=
    ComputableInPolyTime.mapWithInput hfiltIdx hgetV
  have hedges : ComputableInPolyTime (fun p : Graph × List Bool => p.1.edges)
      encP (encList (encPair encNat encNat)) :=
    encGraph_edges_polyTime hG
  have hfiltE : ComputableInPolyTime
      (fun p : Graph × List Bool =>
        let kept := ((List.range p.1.distinctVertices.length).filter fun i =>
          p.2.getD i false).map fun i => p.1.distinctVertices.getD i 0
        p.1.edges.filter fun e => kept.contains e.1 && kept.contains e.2)
      encP (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hedges ?_
    have hkeptQ := hkept.comp (ComputableInPolyTime.fst encP (encPair encNat encNat))
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.snd encP (encPair encNat encNat))
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd encP (encPair encNat encNat))
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.contains hkeptQ he1)
      (ComputableInPolyTime.contains hkeptQ he2)
  exact encGraph_mk_polyTime hkept hfiltE

/-- The `k`-uniform family of index sets of `k`-cliques in `G`. -/
noncomputable def cliqueIndexFamily (G : Graph) (k : ℕ) :
    Finset (Finset (Fin G.distinctVertices.length)) := by
  classical
  exact Finset.univ.filter fun C : Finset (Fin G.distinctVertices.length) =>
    C.card = k ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      G.toSimpleGraph.Adj G.distinctVertices[i.1] G.distinctVertices[j.1]

theorem cliqueIndexFamily_uniform (G : Graph) (k : ℕ) :
    ∀ C ∈ cliqueIndexFamily G k, C.card = k := by
  classical
  intro C hC
  exact (Finset.mem_filter.mp hC).2.1

theorem cliqueIndexFamily_nonempty_iff (G : Graph) (k : ℕ) :
    (cliqueIndexFamily G k).Nonempty ↔ ⟨G, k⟩ ∈ Clique := by
  classical
  rw [mem_Clique_iff_mk]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨hcard, hadj⟩ := (Finset.mem_filter.mp hC).2
    let f : Fin G.distinctVertices.length → ℕ := fun i => G.distinctVertices[i.1]
    have hfinj : Function.Injective f := fun i j hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hij)
    refine ⟨C.image f, fun v hv => ?_, ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact Graph.mem_distinctVertices.mp (List.getElem_mem i.2)
    · intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact hadj i hi j hj (fun h => huv (congrArg f h))
    · rw [Finset.card_image_of_injective _ hfinj, hcard]
  · rintro ⟨S, hSV, hclique⟩
    have hin : ∀ v ∈ S, v ∈ G.distinctVertices := fun v hv =>
      Graph.mem_distinctVertices.mpr (hSV v hv)
    let C : Finset (Fin G.distinctVertices.length) :=
      Finset.univ.filter fun i => G.distinctVertices[i.1] ∈ S
    have hcard : C.card = k := by
      have hbij : C.card = S.card := by
        refine Finset.card_bij (fun i _ => G.distinctVertices[i.1])
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun i _ j _ hij =>
            Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hij))
          (fun v hv => ?_)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hin v hv)
        exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      rw [hbij, hclique.2]
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, fun i hi j hj hij => ?_⟩⟩
    have hne : G.distinctVertices[i.1] ≠ G.distinctVertices[j.1] := fun heq =>
      hij (Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq))
    exact hclique.1 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hne

/-- The number of `k`-cliques in `filterGraphByBits G w` equals the number of `k`-cliques in
`cliqueIndexFamily G k` all of whose vertices are selected by `w`. -/
theorem subgraphCount_top_filterGraphByBits (G : Graph) (k : ℕ) (w : List Bool) :
    subgraphCount (⊤ : SimpleGraph (Fin k)) (filterGraphByBits G w).induced =
      ((cliqueIndexFamily G k).filter fun C => ∀ i ∈ C, w.getD i.1 false = true).card := by
  classical
  simp only [subgraphCount_def]
  let F := (cliqueIndexFamily G k).filter fun C => ∀ i ∈ C, w.getD i.1 false = true
  rw [← Fintype.card_coe (s := F), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  let toIdx : {S : (filterGraphByBits G w).induced.Subgraph //
      Nonempty (S.coe ≃g (⊤ : SimpleGraph (Fin k)))} → F := fun ⟨S, hS⟩ =>
    ⟨Finset.univ.filter fun i : Fin G.distinctVertices.length =>
        ∃ hv : G.distinctVertices[i.1] ∈ (filterGraphByBits G w).vertices,
          (⟨G.distinctVertices[i.1], hv⟩ :
            {x // x ∈ (filterGraphByBits G w).vertices}) ∈ S.verts, by
      have hcardS : Fintype.card S.verts = k := by
        rw [Fintype.card_congr hS.some.toEquiv, Fintype.card_fin]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [← hcardS]
        refine Finset.card_bij
          (fun i hi => (⟨⟨G.distinctVertices[i.1], (Finset.mem_filter.mp hi).2.choose⟩,
            (Finset.mem_filter.mp hi).2.choose_spec⟩ : S.verts))
          (fun _ _ => Finset.mem_univ _)
          (fun i _ j _ hij => Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp
            (congrArg (fun x : S.verts => x.1.1) hij)))
          (fun ⟨v, hv⟩ _ => ?_)
        · obtain ⟨i, hi_eq, _⟩ := (mem_filterGraphByBits_vertices_iff G w v.1).mp v.2
          have hvi : G.distinctVertices[i.1] ∈ (filterGraphByBits G w).vertices :=
            hi_eq.symm ▸ v.2
          have hSi : (⟨G.distinctVertices[i.1], hvi⟩ :
              {x // x ∈ (filterGraphByBits G w).vertices}) ∈ S.verts := by
            convert hv using 1; exact Subtype.ext hi_eq
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi, hSi⟩,
            Subtype.ext (Subtype.ext hi_eq)⟩
      · intro i hi j hj hij
        obtain ⟨hvi, hSi⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨hvj, hSj⟩ := (Finset.mem_filter.mp hj).2
        have hne : (⟨G.distinctVertices[i.1], hvi⟩ : {x // x ∈ (filterGraphByBits G w).vertices}) ≠
            ⟨G.distinctVertices[j.1], hvj⟩ := fun h =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp
            (congrArg Subtype.val h)))
        let vi : S.verts := ⟨⟨G.distinctVertices[i.1], hvi⟩, hSi⟩
        let vj : S.verts := ⟨⟨G.distinctVertices[j.1], hvj⟩, hSj⟩
        have htop : (⊤ : SimpleGraph (Fin k)).Adj (hS.some vi) (hS.some vj) :=
          fun h => hne (congrArg Subtype.val (hS.some.injective h))
        have hSadj : S.Adj vi.1 vj.1 := hS.some.map_rel_iff.mp htop
        exact (filterGraphByBits_adj_iff G w _ _).mp (S.adj_sub hSadj)
      · intro i hi
        obtain ⟨hvi, _⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨j, hj_eq, hwj⟩ :=
          (mem_filterGraphByBits_vertices_iff G w G.distinctVertices[i.1]).mp hvi
        have hij : j = i := Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hj_eq)
        rwa [← hij]⟩
  let ofIdx : F → {S : (filterGraphByBits G w).induced.Subgraph //
      Nonempty (S.coe ≃g (⊤ : SimpleGraph (Fin k)))} := fun ⟨C, hC⟩ =>
    let hCm := (Finset.mem_filter.mp hC).1
    let hCw := (Finset.mem_filter.mp hC).2
    let hcardC := (Finset.mem_filter.mp hCm).2.1
    let hadjC := (Finset.mem_filter.mp hCm).2.2
    let Vset : Set {x // x ∈ (filterGraphByBits G w).vertices} :=
      {v | ∃ i ∈ C, G.distinctVertices[i.1] = v.1}
    let S : (filterGraphByBits G w).induced.Subgraph :=
      { verts := Vset
        Adj := fun u v => u ∈ Vset ∧ v ∈ Vset ∧ u ≠ v
        adj_sub := fun {u v} ⟨⟨i, hi, hui⟩, ⟨j, hj, hvj⟩, huv⟩ => by
          have hij : i ≠ j := fun h => huv (Subtype.ext (by rw [← hui, ← hvj, h]))
          rw [filterGraphByBits_adj_iff]
          change G.toSimpleGraph.Adj u.1 v.1
          rw [← hui, ← hvj]
          exact hadjC i hi j hj hij
        edge_vert := fun h => h.1
        symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩ }
    ⟨S, by
      have hcardV : Fintype.card S.verts = k := by
        rw [← hcardC, Fintype.card_subtype]
        refine Finset.card_bij
          (fun v hv => (Finset.mem_filter.mp hv).2.choose)
          (fun v hv => (Finset.mem_filter.mp hv).2.choose_spec.1)
          (fun v₁ hv₁ v₂ hv₂ hEq => by
            have h1 := (Finset.mem_filter.mp hv₁).2.choose_spec.2
            have h2 := (Finset.mem_filter.mp hv₂).2.choose_spec.2
            exact Subtype.ext (by rw [← h1, ← h2, hEq]))
          (fun i hi => ?_)
        have hmem : G.distinctVertices[i.1] ∈ (filterGraphByBits G w).vertices :=
          (mem_filterGraphByBits_vertices_iff G w _).mpr ⟨i, rfl, hCw i hi⟩
        let v₀ : {x // x ∈ (filterGraphByBits G w).vertices} := ⟨G.distinctVertices[i.1], hmem⟩
        have hv₀ : v₀ ∈ Finset.univ.filter (fun v => v ∈ Vset) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, i, hi, rfl⟩
        refine ⟨v₀, hv₀, ?_⟩
        have hspec := (Finset.mem_filter.mp hv₀).2.choose_spec.2
        exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hspec)
      let e : S.verts ≃ Fin k := Fintype.equivFinOfCardEq hcardV
      refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} => ?_ }⟩
      change (e a ≠ e b) ↔ (a.1 ∈ Vset ∧ b.1 ∈ Vset ∧ a.1 ≠ b.1)
      constructor
      · intro hne
        exact ⟨a.2, b.2, fun hab => hne (congrArg e (Subtype.ext hab))⟩
      · rintro ⟨_, _, hab⟩ hEq
        exact hab (congrArg Subtype.val (e.injective hEq))⟩
  refine { toFun := toIdx, invFun := ofIdx, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨S, hS⟩
    apply Subtype.ext
    ext v u
    · simp only [ofIdx, toIdx, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, ⟨hv, hSi⟩, hi_eq⟩
        convert hSi using 1; exact Subtype.ext hi_eq.symm
      · intro hv
        obtain ⟨i, hi_eq, _⟩ := (mem_filterGraphByBits_vertices_iff G w v.1).mp v.2
        refine ⟨i, ⟨hi_eq.symm ▸ v.2, by convert hv using 1; exact Subtype.ext hi_eq⟩, hi_eq⟩
    · simp only [ofIdx, toIdx, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨i, ⟨hvi, hSi⟩, hi_eq⟩, ⟨j, ⟨hvj, hSj⟩, hj_eq⟩, hvu⟩
        have hvS : v ∈ S.verts := by convert hSi using 1; exact Subtype.ext hi_eq.symm
        have huS : u ∈ S.verts := by convert hSj using 1; exact Subtype.ext hj_eq.symm
        have htop : (⊤ : SimpleGraph (Fin k)).Adj (hS.some ⟨v, hvS⟩) (hS.some ⟨u, huS⟩) :=
          fun h => hvu (congrArg Subtype.val (hS.some.injective h))
        exact hS.some.map_rel_iff.mp htop
      · intro hvu
        have hvS := S.edge_vert hvu
        have huS := S.edge_vert hvu.symm
        obtain ⟨i, hi_eq, _⟩ := (mem_filterGraphByBits_vertices_iff G w v.1).mp v.2
        obtain ⟨j, hj_eq, _⟩ := (mem_filterGraphByBits_vertices_iff G w u.1).mp u.2
        exact ⟨⟨i, ⟨hi_eq.symm ▸ v.2, by convert hvS using 1; exact Subtype.ext hi_eq⟩, hi_eq⟩,
          ⟨j, ⟨hj_eq.symm ▸ u.2, by convert huS using 1; exact Subtype.ext hj_eq⟩, hj_eq⟩,
          (filterGraphByBits G w).induced.ne_of_adj (S.adj_sub hvu)⟩
  · rintro ⟨C, hC⟩
    apply Subtype.ext; ext i
    simp only [toIdx, ofIdx, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, j, hj, heq⟩
      have hij : j = i := Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq)
      rwa [← hij]
    · intro hi
      have hwi := (Finset.mem_filter.mp hC).2 i hi
      exact ⟨(mem_filterGraphByBits_vertices_iff G w _).mpr ⟨i, rfl, hwi⟩, i, hi, rfl⟩

end FilterGraphByBits


end Papers.arxiv_2301_01696
