module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirou Qiu, Chen Chen, Madhav V. Marathe, S.
   S. Ravi, Daniel J. Rosenkrantz, Richard E. Stearns, Anil Vullikanti, "Finding Nontrivial
   Minimum Fixed Points in Discrete Dynamical Systems", arXiv:2301.04090,
   https://arxiv.org/abs/2301.04090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Papers.arxiv_2301_04090.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_04090.InapproxAbstract

/-!
# `W[1]`-Hardness of `NMIN-FPE` Parameterized by Hamming Weight (Theorem 4.2)

This module formalizes Theorem 4.2 (`thm:w1`, `main.tex:428-456`) and Claim 3.2.1
(`claim:6:10`, `main.tex:446-450`):
- `SubdivVertex`, `subdivGraph`, `subdivSyDS`: abstract bipartite subdivision reduction from
  `k`-`Clique` to `NMIN-FPE` with thresholds `k` on original vertices `X` and `3` on subdivided
  edge vertices `Y`.
- `claim_3_2_1`: any nontrivial fixed point of `subdivSyDS G k` (`k ≥ 1`) has Hamming weight at
  least `k * (k + 1) / 2`.
- `exists_isNClique_iff_subdivSyDS`: exact `k`-clique equivalence for `k ≥ 1`.
- `cliqueToNMinFPE`, `fptReducible_clique_nmin_fpe`, `nmin_fpe_w1_hard`,
  `bipartite_nmin_fpe_w1_hard`: `W[1]`-hardness of `NMIN-FPE` (and bipartite `NMIN-FPE`) w.r.t.
  the natural parameter `q` on `Cslib.Complexity`.
-/

public section

namespace Papers.arxiv_2301_04090

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Abstract Subdivision Reduction (`main.tex:435-453`) -/

/-- Vertices `X ∪ Y` of the subdivision SyDS `G_S` (`main.tex:435`): `x u` for `u ∈ V(G)` and
`y e` for each undirected edge `e ∈ E(G)`. -/
inductive SubdivVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- Original vertex `x_u ∈ X`. -/
  | x (u : V)
  /-- Subdivided edge vertex `y_e ∈ Y`. -/
  | y (e : {e : Sym2 V // e ∈ G.edgeFinset})

section SubdivAbstract

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Equivalence `SubdivVertex G ≃ V ⊕ {e // e ∈ G.edgeFinset}`. -/
def SubdivVertex.equivSum : SubdivVertex G ≃ V ⊕ {e : Sym2 V // e ∈ G.edgeFinset} where
  toFun
    | .x u => Sum.inl u
    | .y e => Sum.inr e
  invFun
    | Sum.inl u => .x u
    | Sum.inr e => .y e
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

/-- `DecidableEq` instance on `SubdivVertex G`. -/
instance instDecidableEqSubdivVertex : DecidableEq (SubdivVertex G) :=
  Equiv.decidableEq (SubdivVertex.equivSum G)

/-- `Fintype` instance on `SubdivVertex G`. -/
instance instFintypeSubdivVertex : Fintype (SubdivVertex G) :=
  Fintype.ofEquiv _ (SubdivVertex.equivSum G).symm

/-- Adjacency relation of the subdivision graph `G_S`: `(x_u, y_e)` iff `u ∈ e` (`main.tex:435`). -/
@[expose]
def subdivAdj : SubdivVertex G → SubdivVertex G → Prop
  | .x u, .y e => u ∈ e.1
  | .y e, .x u => u ∈ e.1
  | _, _ => False

/-- Decidability of `subdivAdj`. -/
instance instDecidableRelSubdivAdj : DecidableRel (subdivAdj G) := fun a b => by
  cases a <;> cases b <;> dsimp only [subdivAdj] <;> infer_instance

/-- The bipartite subdivision graph `G_S` (`main.tex:435`). -/
@[expose]
def subdivGraph : SimpleGraph (SubdivVertex G) where
  Adj := subdivAdj G
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h => by cases a <;> exact h⟩

/-- Decidability of adjacency in `subdivGraph G`. -/
instance instDecidableRelSubdivGraph : DecidableRel (subdivGraph G).Adj :=
  instDecidableRelSubdivAdj G

/-- `subdivGraph G` is bipartite (`X` vs `Y`). -/
theorem subdivGraph_isBipartite : (subdivGraph G).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun a => match a with | .x _ => 0 | .y _ => 1)
    fun {a b} hab => ?_⟩
  cases a <;> cases b
  · exact False.elim hab
  · dsimp only; decide
  · dsimp only; decide
  · exact False.elim hab

/-- The subdivision threshold SyDS `S = (G_S, F)` with `τ(x_u) = k` and `τ(y_e) = 3`
(`main.tex:435`). -/
@[expose]
def subdivSyDS (k : ℕ) : ThreshSyDS (SubdivVertex G) where
  graph := subdivGraph G
  threshold
    | .x _ => k
    | .y _ => 3

/-- Decidability of adjacency in `(subdivSyDS G k).graph`. -/
instance instDecidableRelSubdivSyDS (k : ℕ) : DecidableRel (subdivSyDS G k).graph.Adj :=
  instDecidableRelSubdivGraph G

/-- Threshold of `x_u` in `subdivSyDS G k` is `k`. -/
@[simp]
theorem subdivSyDS_threshold_x (k : ℕ) (u : V) : (subdivSyDS G k).threshold (.x u) = k := rfl

/-- Threshold of `y_e` in `subdivSyDS G k` is `3`. -/
@[simp]
theorem subdivSyDS_threshold_y (k : ℕ) (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    (subdivSyDS G k).threshold (.y e) = 3 := rfl

private theorem add_mul_pred_div_two {k : ℕ} (hk : 1 ≤ k) :
    k + k * (k - 1) / 2 = k * (k + 1) / 2 := by
  have hev : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (m + m - 1), ?_⟩
      ring
    · refine ⟨(2 * m + 1) * m, ?_⟩
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]
      ring
  have h1 : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hev
  have h2 : 2 * k + k * (k - 1) = k * (k + 1) := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

private theorem subdivSyDS_activeCount_y (k : ℕ) (C : SubdivVertex G → Bool)
    (u v : V) (he : s(u, v) ∈ G.edgeFinset) :
    (subdivSyDS G k).activeCount C (.y ⟨s(u, v), he⟩) =
      (if C (.y ⟨s(u, v), he⟩) = true then 1 else 0) +
      (if C (.x u) = true then 1 else 0) +
      (if C (.x v) = true then 1 else 0) := by
  have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.1 he)
  have hnbhd : (subdivSyDS G k).closedNbhd (.y ⟨s(u, v), he⟩) =
      {.y ⟨s(u, v), he⟩, .x u, .x v} := by
    ext w
    rw [ThreshSyDS.mem_closedNbhd]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | x a =>
      change SubdivVertex.x a = .y ⟨s(u, v), he⟩ ∨ a ∈ s(u, v) ↔
        SubdivVertex.x a = .y ⟨s(u, v), he⟩ ∨ SubdivVertex.x a = .x u ∨
          SubdivVertex.x a = .x v
      simp [Sym2.mem_iff]
    | y e' =>
      change SubdivVertex.y e' = .y ⟨s(u, v), he⟩ ∨ False ↔
        SubdivVertex.y e' = .y ⟨s(u, v), he⟩ ∨ SubdivVertex.y e' = .x u ∨
          SubdivVertex.y e' = .x v
      simp
  rw [ThreshSyDS.activeCount_eq_card_filter, hnbhd, Finset.card_filter, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton]
  · omega
  · simp [huv]
  · simp

private theorem subdivSyDS_ge_three_y_iff (k : ℕ) (C : SubdivVertex G → Bool)
    (u v : V) (he : s(u, v) ∈ G.edgeFinset) :
    3 ≤ (subdivSyDS G k).activeCount C (.y ⟨s(u, v), he⟩) ↔
      C (.y ⟨s(u, v), he⟩) = true ∧ C (.x u) = true ∧ C (.x v) = true := by
  rw [subdivSyDS_activeCount_y]
  cases C (.y ⟨s(u, v), he⟩) <;> cases C (.x u) <;> cases C (.x v) <;> decide

private theorem subdivSyDS_activeCount_x (k : ℕ) (C : SubdivVertex G → Bool) (u : V) :
    (subdivSyDS G k).activeCount C (.x u) =
      (if C (.x u) = true then 1 else 0) +
      (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} =>
        u ∈ e.1 ∧ C (.y e) = true).card := by
  rw [ThreshSyDS.activeCount_eq_card_filter]
  have hsplit : (subdivSyDS G k).closedNbhd (.x u) =
      insert (.x u)
        ((Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => u ∈ e.1).map
          ⟨SubdivVertex.y, fun _ _ h => by injection h⟩) := by
    ext w
    rw [ThreshSyDS.mem_closedNbhd]
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    cases w with
    | x a =>
      change SubdivVertex.x a = .x u ∨ False ↔
        SubdivVertex.x a = .x u ∨
          ∃ e : {e : Sym2 V // e ∈ G.edgeFinset}, u ∈ e.1 ∧ SubdivVertex.y e = SubdivVertex.x a
      simp
    | y e =>
      change SubdivVertex.y e = .x u ∨ u ∈ e.1 ↔
        SubdivVertex.y e = .x u ∨ ∃ e', u ∈ e'.1 ∧ SubdivVertex.y e' = .y e
      simp
  have hnotin : SubdivVertex.x u ∉
      ((Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => u ∈ e.1).map
        ⟨SubdivVertex.y, fun _ _ h => by injection h⟩) := by
    simp
  rw [hsplit, Finset.filter_insert]
  have hfilt_map :
      (((Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => u ∈ e.1).map
        ⟨SubdivVertex.y, fun _ _ h => by injection h⟩).filter fun w => C w = true).card =
      (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} =>
        u ∈ e.1 ∧ C (.y e) = true).card := by
    refine Finset.card_bij (fun w hw => ?_) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and] at hw
      exact match w with
      | .y e => e
      | .x _ => absurd hw.1 (by rintro ⟨_, _, h⟩; cases h)
    · intro w hw
      cases w with
      | x _ =>
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and] at hw
        exact absurd hw.1 (by rintro ⟨_, _, h⟩; cases h)
      | y e =>
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and] at hw ⊢
        obtain ⟨⟨e', he', heq⟩, hC⟩ := hw
        injection heq with heq'
        subst heq'
        exact ⟨he', hC⟩
    · intro w₁ hw₁ w₂ hw₂ h
      cases w₁ with
      | x _ =>
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and] at hw₁
        exact absurd hw₁.1 (by rintro ⟨_, _, h⟩; cases h)
      | y e₁ =>
        cases w₂ with
        | x _ =>
          simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and] at hw₂
          exact absurd hw₂.1 (by rintro ⟨_, _, h⟩; cases h)
        | y e₂ => exact congrArg SubdivVertex.y h
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨.y e, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨e, he.1, rfl⟩, he.2⟩
  split_ifs with hCu
  · rw [Finset.card_insert_of_notMem (fun h => hnotin (Finset.mem_filter.1 h).1), hfilt_map]
    omega
  · rw [hfilt_map]; omega

private theorem hammingWeight_subdiv_split (C : SubdivVertex G → Bool) :
    hammingWeight C =
      (Finset.univ.filter fun u : V => C (.x u) = true).card +
      (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => C (.y e) = true).card := by
  rw [hammingWeight_eq_card_filter]
  have hbij : (Finset.univ.filter fun a : SubdivVertex G => C a = true).card =
      ((Finset.univ.filter fun u : V => C (.x u) = true).disjSum
        (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => C (.y e) = true)).card := by
    refine Finset.card_bij (fun a _ => SubdivVertex.equivSum G a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      cases a with
      | x u => simp [SubdivVertex.equivSum, ha]
      | y e => simp [SubdivVertex.equivSum, ha]
    · intro _ _ _ _ h
      exact (SubdivVertex.equivSum G).injective h
    · intro b hb
      refine ⟨(SubdivVertex.equivSum G).symm b, ?_, (SubdivVertex.equivSum G).apply_symm_apply b⟩
      cases b with
      | inl u => simpa [SubdivVertex.equivSum] using hb
      | inr e => simpa [SubdivVertex.equivSum] using hb
  rw [hbij, Finset.card_disjSum]

private theorem double_count_subdiv_incidences
    (X₁ : Finset V) (Y₁ : Finset {e : Sym2 V // e ∈ G.edgeFinset})
    (hsub : ∀ e ∈ Y₁, ∀ w ∈ e.1, w ∈ X₁) :
    ∑ u ∈ X₁, (Y₁.filter fun e => u ∈ e.1).card = 2 * Y₁.card := by
  calc ∑ u ∈ X₁, (Y₁.filter fun e => u ∈ e.1).card
      = ∑ u ∈ X₁, ∑ e ∈ Y₁, if u ∈ e.1 then 1 else 0 := by
          simp only [Finset.card_filter]
    _ = ∑ e ∈ Y₁, ∑ u ∈ X₁, if u ∈ e.1 then 1 else 0 := Finset.sum_comm
    _ = ∑ _e ∈ Y₁, 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rcases e with ⟨e, heG⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.1 heG)
            have ha : a ∈ X₁ := hsub ⟨s(a, b), heG⟩ he a (Sym2.mem_mk_left a b)
            have hb : b ∈ X₁ := hsub ⟨s(a, b), heG⟩ he b (Sym2.mem_mk_right a b)
            have hfilt : X₁.filter (fun u => u ∈ s(a, b)) = {a, b} := by
              ext u
              simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · exact fun h => h.2
              · rintro (rfl | rfl)
                · exact ⟨ha, Or.inl rfl⟩
                · exact ⟨hb, Or.inr rfl⟩
            rw [← Finset.card_filter, hfilt, Finset.card_pair hab]
    _ = 2 * Y₁.card := by simp [mul_comm]

omit [DecidableEq V] in
private theorem sym2_other_ne_and_mem (e : {e : Sym2 V // e ∈ G.edgeFinset})
    {u : V} (hu_e : u ∈ e.1) :
    Sym2.Mem.other hu_e ≠ u ∧ Sym2.Mem.other hu_e ∈ e.1 := by
  have hspec : s(u, Sym2.Mem.other hu_e) = e.1 := Sym2.other_spec hu_e
  have hne : Sym2.Mem.other hu_e ≠ u :=
    (G.mem_edgeSet.1 (hspec.symm ▸ SimpleGraph.mem_edgeFinset.1 e.2)).ne.symm
  have hmem : Sym2.Mem.other hu_e ∈ e.1 := by
    have h : Sym2.Mem.other hu_e ∈ s(u, Sym2.Mem.other hu_e) := Sym2.mem_mk_right u _
    rwa [hspec] at h
  exact ⟨hne, hmem⟩

/-- Forward direction of Theorem 4.2 (`main.tex:440-442`): a `k`-clique in `G` (`k ≥ 1`) yields a
nontrivial fixed point of `subdivSyDS G k` of Hamming weight `k * (k + 1) / 2`. -/
theorem subdivSyDS_has_fp_of_isNClique {k : ℕ} (hk : 1 ≤ k) {S : Finset V}
    (hS : G.IsNClique k S) :
    ∃ C : SubdivVertex G → Bool,
      (subdivSyDS G k).IsNontrivialFixedPoint C ∧ hammingWeight C = k * (k + 1) / 2 := by
  let C : SubdivVertex G → Bool
    | .x u => decide (u ∈ S)
    | .y e => decide (∀ w ∈ e.1, w ∈ S)
  let Y₁ : Finset {e : Sym2 V // e ∈ G.edgeFinset} :=
    Finset.univ.filter fun e => C (.y e) = true
  have hX₁ : (Finset.univ.filter fun u : V => C (.x u) = true) = S := by
    ext u; simp [C]
  have hinc : ∀ u ∈ S, (Y₁.filter fun e => u ∈ e.1).card = k - 1 := by
    intro u hu
    have hcard : (S.erase u).card = k - 1 := by
      rw [Finset.card_erase_of_mem hu, hS.2]
    rw [← hcard]
    refine Finset.card_bij
      (fun e he => Sym2.Mem.other (Finset.mem_filter.1 he).2) ?_ ?_ ?_
    · intro e he
      have heY := (Finset.mem_filter.1 he).1
      have hu_e := (Finset.mem_filter.1 he).2
      have hall : ∀ w ∈ e.1, w ∈ S := by simpa [Y₁, C] using heY
      obtain ⟨hne, hmem_other⟩ := sym2_other_ne_and_mem G e hu_e
      exact Finset.mem_erase.2 ⟨hne, hall _ hmem_other⟩
    · intro e₁ h₁ e₂ h₂ heq
      apply Subtype.ext
      rw [← Sym2.other_spec (Finset.mem_filter.1 h₁).2,
        ← Sym2.other_spec (Finset.mem_filter.1 h₂).2, heq]
    · intro v hv
      have hne : v ≠ u := (Finset.mem_erase.1 hv).1
      have hvS : v ∈ S := (Finset.mem_erase.1 hv).2
      have hadj : G.Adj u v := hS.1 hu hvS hne.symm
      let e : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(u, v), SimpleGraph.mem_edgeFinset.2 hadj⟩
      have he_mem : e ∈ Y₁.filter (fun e => u ∈ e.1) := by
        simp only [Finset.mem_filter, Y₁, Finset.mem_univ, true_and, C, decide_eq_true_eq]
        refine ⟨fun w hw => ?_, Sym2.mem_mk_left u v⟩
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact hu
        · exact hvS
      refine ⟨e, he_mem, ?_⟩
      have hspec := Sym2.other_spec (Finset.mem_filter.1 he_mem).2
      change s(u, Sym2.Mem.other (Finset.mem_filter.1 he_mem).2) = s(u, v) at hspec
      rw [Sym2.eq_iff] at hspec
      rcases hspec with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1.symm hne
  have hY₁_card : Y₁.card = k * (k - 1) / 2 := by
    have hdc := double_count_subdiv_incidences G S Y₁ fun e he w hw => by
      simpa [Y₁, C] using (by simpa [Y₁, C] using he : ∀ x ∈ e.1, x ∈ S) w hw
    have hsum : ∑ u ∈ S, (Y₁.filter fun e => u ∈ e.1).card = k * (k - 1) := by
      calc ∑ u ∈ S, (Y₁.filter fun e => u ∈ e.1).card
          = ∑ _u ∈ S, (k - 1) := Finset.sum_congr rfl hinc
        _ = k * (k - 1) := by simp [hS.2]
    omega
  have hW : hammingWeight C = k * (k + 1) / 2 := by
    rw [hammingWeight_subdiv_split, hX₁, hS.2, hY₁_card, add_mul_pred_div_two hk]
  refine ⟨C, ⟨?_, ?_⟩, hW⟩
  · rw [ThreshSyDS.isFixedPoint_iff]
    intro a
    cases a with
    | x u =>
      rw [subdivSyDS_threshold_x, subdivSyDS_activeCount_x]
      have hfilt_eq :
          (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} =>
            u ∈ e.1 ∧ C (.y e) = true) = Y₁.filter (fun e => u ∈ e.1) := by
        ext e; simp [Y₁, and_comm]
      rw [hfilt_eq]
      by_cases hu : u ∈ S
      · have hCu : C (.x u) = true := by simp [C, hu]
        rw [hCu, hinc u hu]
        simp only [↓reduceIte, true_iff]
        omega
      · have hCu : C (.x u) = false := by simp [C, hu]
        have hempty : Y₁.filter (fun e => u ∈ e.1) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Y₁, Finset.mem_univ, true_and, C, decide_eq_true_eq,
            Finset.notMem_empty, iff_false, not_and]
          intro hall hu_e
          exact hu (hall u hu_e)
        rw [hCu, hempty, Finset.card_empty]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, false_iff]
        omega
    | y e =>
      rcases e with ⟨e, heG⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [subdivSyDS_threshold_y, subdivSyDS_ge_three_y_iff]
        simp only [C, decide_eq_true_eq]
        constructor
        · intro hall
          exact ⟨hall, hall u (Sym2.mem_mk_left u v), hall v (Sym2.mem_mk_right u v)⟩
        · exact fun h => h.1
  · rw [isNontrivial_iff_one_le, hW]
    have hge : 2 ≤ k * (k + 1) := by
      have : 1 * (1 + 1) ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
      omega
    omega

/-- **Claim 3.2.1** (`claim:6:10`, `main.tex:446-450`): any nontrivial fixed point `C` of
`subdivSyDS G k` (`k ≥ 1`) has Hamming weight at least `k * (k + 1) / 2`. -/
theorem claim_3_2_1 {k : ℕ} (hk : 1 ≤ k) {C : SubdivVertex G → Bool}
    (hC : (subdivSyDS G k).IsNontrivialFixedPoint C) :
    k * (k + 1) / 2 ≤ hammingWeight C := by
  let X₁ : Finset V := Finset.univ.filter fun u : V => C (.x u) = true
  let Y₁ : Finset {e : Sym2 V // e ∈ G.edgeFinset} :=
    Finset.univ.filter fun e => C (.y e) = true
  have hfp := (ThreshSyDS.isFixedPoint_iff _ _).1 hC.1
  have hy_sub : ∀ e ∈ Y₁, ∀ w ∈ e.1, w ∈ X₁ := by
    intro ⟨e, heG⟩ heY w hw
    induction e using Sym2.ind with
    | _ a b =>
      have h3 := (hfp (.y ⟨s(a, b), heG⟩)).1 (by simpa [Y₁] using heY)
      rw [subdivSyDS_threshold_y, subdivSyDS_ge_three_y_iff] at h3
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · simpa [X₁] using h3.2.1
      · simpa [X₁] using h3.2.2
  have hX₁_nonempty : X₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hY₁_empty : Y₁ = ∅ := by
      ext ⟨e, heG⟩
      simp only [Finset.notMem_empty, iff_false]
      intro heY
      induction e using Sym2.ind with
      | _ a b =>
        have := hy_sub ⟨s(a, b), heG⟩ heY a (Sym2.mem_mk_left a b)
        simp [hemp] at this
    have h0 := hC.2
    rw [isNontrivial_iff_one_le, hammingWeight_subdiv_split] at h0
    change 1 ≤ X₁.card + Y₁.card at h0
    rw [hemp, hY₁_empty] at h0
    simp at h0
  have hdeg_ge : ∀ u ∈ X₁, k - 1 ≤ (Y₁.filter fun e => u ∈ e.1).card := by
    intro u hu
    have hCu : C (.x u) = true := (Finset.mem_filter.1 hu).2
    have hge := (hfp (.x u)).1 hCu
    rw [subdivSyDS_threshold_x, subdivSyDS_activeCount_x, hCu] at hge
    simp only [↓reduceIte] at hge
    have hfilt : (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} =>
        u ∈ e.1 ∧ C (.y e) = true) = Y₁.filter (fun e => u ∈ e.1) := by
      ext e; simp [Y₁, and_comm]
    rw [hfilt] at hge
    omega
  have hdeg_le : ∀ u ∈ X₁, (Y₁.filter fun e => u ∈ e.1).card ≤ (X₁.erase u).card := by
    intro u _
    refine Finset.card_le_card_of_injOn (fun e => if h : u ∈ e.1 then Sym2.Mem.other h else u) ?_ ?_
    · intro e he
      have hu_e : u ∈ e.1 := (Finset.mem_filter.1 he).2
      have heY : e ∈ Y₁ := (Finset.mem_filter.1 he).1
      simp only [Finset.mem_coe, hu_e, ↓reduceDIte, Finset.mem_erase]
      obtain ⟨hne, hmem_other⟩ := sym2_other_ne_and_mem G e hu_e
      exact ⟨hne, hy_sub e heY _ hmem_other⟩
    · intro e₁ h₁ e₂ h₂ heq
      have hu₁ : u ∈ e₁.1 := (Finset.mem_filter.1 h₁).2
      have hu₂ : u ∈ e₂.1 := (Finset.mem_filter.1 h₂).2
      simp only [hu₁, hu₂, ↓reduceDIte] at heq
      apply Subtype.ext
      rw [← Sym2.other_spec hu₁, ← Sym2.other_spec hu₂, heq]
  obtain ⟨u₀, hu₀⟩ := hX₁_nonempty
  have hk_le_X₁ : k ≤ X₁.card := by
    have h1 := hdeg_ge u₀ hu₀
    have h2 := hdeg_le u₀ hu₀
    rw [Finset.card_erase_of_mem hu₀] at h2
    have hpos : 1 ≤ X₁.card := Finset.card_pos.2 ⟨u₀, hu₀⟩
    omega
  have hdc := double_count_subdiv_incidences G X₁ Y₁ hy_sub
  have hsum_ge : X₁.card * (k - 1) ≤ 2 * Y₁.card := by
    rw [← hdc]
    calc X₁.card * (k - 1) = ∑ _u ∈ X₁, (k - 1) := by simp
      _ ≤ ∑ u ∈ X₁, (Y₁.filter fun e => u ∈ e.1).card := Finset.sum_le_sum hdeg_ge
  have h2Y : k * (k - 1) ≤ 2 * Y₁.card :=
    (Nat.mul_le_mul_right (k - 1) hk_le_X₁).trans hsum_ge
  have hY_ge : k * (k - 1) / 2 ≤ Y₁.card := by omega
  rw [hammingWeight_subdiv_split, ← add_mul_pred_div_two hk]
  change k + k * (k - 1) / 2 ≤ X₁.card + Y₁.card
  omega

/-- Reverse direction of Theorem 4.2 (`main.tex:452`): a nontrivial fixed point of
`subdivSyDS G k` (`k ≥ 1`) with Hamming weight at most `k * (k + 1) / 2` yields a `k`-clique in
`G`. -/
theorem isNClique_of_subdivSyDS_fp {k : ℕ} (hk : 1 ≤ k) {C : SubdivVertex G → Bool}
    (hC : (subdivSyDS G k).IsNontrivialFixedPoint C) (hle : hammingWeight C ≤ k * (k + 1) / 2) :
    ∃ S : Finset V, G.IsNClique k S := by
  let X₁ : Finset V := Finset.univ.filter fun u : V => C (.x u) = true
  let Y₁ : Finset {e : Sym2 V // e ∈ G.edgeFinset} :=
    Finset.univ.filter fun e => C (.y e) = true
  have hfp := (ThreshSyDS.isFixedPoint_iff _ _).1 hC.1
  have hy_sub : ∀ e ∈ Y₁, ∀ w ∈ e.1, w ∈ X₁ := by
    intro ⟨e, heG⟩ heY w hw
    induction e using Sym2.ind with
    | _ a b =>
      have h3 := (hfp (.y ⟨s(a, b), heG⟩)).1 (by simpa [Y₁] using heY)
      rw [subdivSyDS_threshold_y, subdivSyDS_ge_three_y_iff] at h3
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · simpa [X₁] using h3.2.1
      · simpa [X₁] using h3.2.2
  have hX₁_nonempty : X₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hY₁_empty : Y₁ = ∅ := by
      ext ⟨e, heG⟩
      simp only [Finset.notMem_empty, iff_false]
      intro heY
      induction e using Sym2.ind with
      | _ a b =>
        have := hy_sub ⟨s(a, b), heG⟩ heY a (Sym2.mem_mk_left a b)
        simp [hemp] at this
    have h0 := hC.2
    rw [isNontrivial_iff_one_le, hammingWeight_subdiv_split] at h0
    change 1 ≤ X₁.card + Y₁.card at h0
    rw [hemp, hY₁_empty] at h0
    simp at h0
  have hdeg_ge : ∀ u ∈ X₁, k - 1 ≤ (Y₁.filter fun e => u ∈ e.1).card := by
    intro u hu
    have hCu : C (.x u) = true := (Finset.mem_filter.1 hu).2
    have hge := (hfp (.x u)).1 hCu
    rw [subdivSyDS_threshold_x, subdivSyDS_activeCount_x, hCu] at hge
    simp only [↓reduceIte] at hge
    have hfilt : (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} =>
        u ∈ e.1 ∧ C (.y e) = true) = Y₁.filter (fun e => u ∈ e.1) := by
      ext e; simp [Y₁, and_comm]
    rw [hfilt] at hge
    omega
  have hmap_sub : ∀ u ∈ X₁,
      ((Y₁.filter fun e => u ∈ e.1).image
        fun e => if h : u ∈ e.1 then Sym2.Mem.other h else u) ⊆ X₁.erase u := by
    intro u _ v hv
    simp only [Finset.mem_image, Finset.mem_filter] at hv
    obtain ⟨e, ⟨heY, hu_e⟩, rfl⟩ := hv
    simp only [hu_e, ↓reduceDIte, Finset.mem_erase]
    obtain ⟨hne, hmem_other⟩ := sym2_other_ne_and_mem G e hu_e
    exact ⟨hne, hy_sub e heY _ hmem_other⟩
  have hmap_inj : ∀ u ∈ X₁,
      Set.InjOn (fun e : {e : Sym2 V // e ∈ G.edgeFinset} =>
          if h : u ∈ e.1 then Sym2.Mem.other h else u)
        (Y₁.filter fun e => u ∈ e.1) := by
    intro u _ e₁ h₁ e₂ h₂ heq
    have hu₁ : u ∈ e₁.1 := (Finset.mem_filter.1 h₁).2
    have hu₂ : u ∈ e₂.1 := (Finset.mem_filter.1 h₂).2
    simp only [hu₁, hu₂, ↓reduceDIte] at heq
    apply Subtype.ext
    rw [← Sym2.other_spec hu₁, ← Sym2.other_spec hu₂, heq]
  obtain ⟨u₀, hu₀⟩ := hX₁_nonempty
  have hk_le_X₁ : k ≤ X₁.card := by
    have h1 := hdeg_ge u₀ hu₀
    have h2 : (Y₁.filter fun e => u₀ ∈ e.1).card ≤ (X₁.erase u₀).card := by
      rw [← Finset.card_image_of_injOn (hmap_inj u₀ hu₀)]
      exact Finset.card_le_card (hmap_sub u₀ hu₀)
    rw [Finset.card_erase_of_mem hu₀] at h2
    have hpos : 1 ≤ X₁.card := Finset.card_pos.2 ⟨u₀, hu₀⟩
    omega
  have hdc := double_count_subdiv_incidences G X₁ Y₁ hy_sub
  have hsum_ge : X₁.card * (k - 1) ≤ 2 * Y₁.card := by
    rw [← hdc]
    calc X₁.card * (k - 1) = ∑ _u ∈ X₁, (k - 1) := by simp
      _ ≤ ∑ u ∈ X₁, (Y₁.filter fun e => u ∈ e.1).card := Finset.sum_le_sum hdeg_ge
  have hY_ge : k * (k - 1) / 2 ≤ Y₁.card := by
    have : k * (k - 1) ≤ 2 * Y₁.card :=
      (Nat.mul_le_mul_right (k - 1) hk_le_X₁).trans hsum_ge
    omega
  rw [hammingWeight_subdiv_split, ← add_mul_pred_div_two hk] at hle
  change X₁.card + Y₁.card ≤ k + k * (k - 1) / 2 at hle
  have hX₁_card : X₁.card = k := by omega
  refine ⟨X₁, ?_, hX₁_card⟩
  intro u hu v hv huv
  have himg_eq : ((Y₁.filter fun e => u ∈ e.1).image
      fun e => if h : u ∈ e.1 then Sym2.Mem.other h else u) = X₁.erase u := by
    apply Finset.eq_of_subset_of_card_le (hmap_sub u hu)
    rw [Finset.card_image_of_injOn (hmap_inj u hu), Finset.card_erase_of_mem hu, hX₁_card]
    exact hdeg_ge u hu
  have hv_mem : v ∈ ((Y₁.filter fun e => u ∈ e.1).image
      fun e => if h : u ∈ e.1 then Sym2.Mem.other h else u) := by
    rw [himg_eq]
    exact Finset.mem_erase.2 ⟨huv.symm, hv⟩
  simp only [Finset.mem_image, Finset.mem_filter] at hv_mem
  obtain ⟨e, ⟨_, hu_e⟩, heq⟩ := hv_mem
  simp only [hu_e, ↓reduceDIte] at heq
  have hspec : s(u, v) = e.1 := by rw [← heq]; exact Sym2.other_spec hu_e
  exact G.mem_edgeSet.1 (hspec.symm ▸ SimpleGraph.mem_edgeFinset.1 e.2)

/-- Exact equivalence for the abstract subdivision reduction (`main.tex:437`): for `k ≥ 1`, `G` has
a `k`-clique iff `subdivSyDS G k` has a nontrivial fixed point of weight at most
`k * (k + 1) / 2`. -/
theorem exists_isNClique_iff_subdivSyDS {k : ℕ} (hk : 1 ≤ k) :
    (∃ S : Finset V, G.IsNClique k S) ↔
      ∃ C : SubdivVertex G → Bool,
        (subdivSyDS G k).IsNontrivialFixedPoint C ∧ hammingWeight C ≤ k * (k + 1) / 2 := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨C, hC, hW⟩ := subdivSyDS_has_fp_of_isNClique G hk hS
    exact ⟨C, hC, le_of_eq hW⟩
  · rintro ⟨C, hC, hle⟩
    exact isNClique_of_subdivSyDS_fp G hk hC hle

end SubdivAbstract

/-! ### Encoded Parameterized Reduction from `Clique` to `NMIN-FPE` -/

/-- Canonical deduplicated list of undirected edges `(i, j)` with `i < j < n` of `G` in terms of
indices into `G.distinctVertices`. -/
@[expose]
def subdivEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)

private theorem mem_subdivEdges_iff (G : Cslib.Complexity.Graph) (p : ℕ × ℕ) :
    p ∈ subdivEdges G ↔
      p.1 < p.2 ∧ p.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) := by
  rcases p with ⟨i, j⟩
  simp only [subdivEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Cslib.Complexity.Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨i', _, j', ⟨hj', hij', hadj⟩, rfl, rfl⟩
    exact ⟨hij', hj', hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, by omega, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

private theorem subdivEdges_spec (G : Cslib.Complexity.Graph) :
    (∀ e ∈ subdivEdges G, e.1 < e.2 ∧ e.2 < G.distinctVertices.length) ∧
    (subdivEdges G).Nodup := by
  have hlt : ∀ e ∈ subdivEdges G, e.1 < e.2 ∧ e.2 < G.distinctVertices.length := fun e he => by
    have := (mem_subdivEdges_iff G e).1 he
    exact ⟨this.1, this.2.1⟩
  have hnd : (subdivEdges G).Nodup := by
    unfold subdivEdges
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_range.filter _).map (fun _ _ h => by injection h), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab e he₁ he₂
    simp only [List.mem_map, List.mem_filter, List.mem_range, List.getElem_range] at he₁ he₂
    obtain ⟨j₁, _, rfl⟩ := he₁
    obtain ⟨j₂, _, h⟩ := he₂
    injection h with h1 _
    omega
  exact ⟨hlt, hnd⟩

/-- Bijection between indices into `subdivEdges G` and undirected edges of `G.induced`. -/
noncomputable def subdivEdgeEquiv (G : Cslib.Complexity.Graph) :
    Fin (subdivEdges G).length ≃ {e : Sym2 {v // v ∈ G.vertices} // e ∈ G.induced.edgeFinset} := by
  have hspec := subdivEdges_spec G
  refine Equiv.ofBijective
    (fun idx : Fin (subdivEdges G).length =>
      let p := (subdivEdges G)[idx.1]
      have hp := (mem_subdivEdges_iff G p).1 (List.getElem_mem idx.2)
      let u := G.vertexEquiv ⟨p.1, by omega⟩
      let v := G.vertexEquiv ⟨p.2, hp.2.1⟩
      ⟨s(u, v), SimpleGraph.mem_edgeFinset.2 (by
        change G.induced.Adj u v
        rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.vertexEquiv_apply,
          Cslib.Complexity.Graph.vertexEquiv_apply]
        exact hp.2.2)⟩) ⟨?_, ?_⟩
  · intro i j hij
    have hsym := congrArg Subtype.val hij
    dsimp only at hsym
    rw [Sym2.eq_iff] at hsym
    have hi := hspec.1 _ (List.getElem_mem i.2)
    have hj := hspec.1 _ (List.getElem_mem j.2)
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp1 := congrArg Fin.val (G.vertexEquiv.injective h1)
      have hp2 := congrArg Fin.val (G.vertexEquiv.injective h2)
      simp only at hp1 hp2
      have hp : (subdivEdges G)[i.1] = (subdivEdges G)[j.1] := Prod.ext hp1 hp2
      exact Fin.ext ((List.Nodup.getElem_inj_iff hspec.2).1 hp)
    · have hp1 := congrArg Fin.val (G.vertexEquiv.injective h1)
      have hp2 := congrArg Fin.val (G.vertexEquiv.injective h2)
      simp only at hp1 hp2
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.toSimpleGraph.Adj u.1 v.1 := by
        simpa [SimpleGraph.mem_edgeFinset, Cslib.Complexity.Graph.induced_adj] using he
      let iu := G.vertexEquiv.symm u
      let iv := G.vertexEquiv.symm v
      have hne : iu.1 ≠ iv.1 := by
        intro h
        have : u = v := by
          have := congrArg G.vertexEquiv (Fin.ext h : iu = iv)
          simpa [iu, iv] using this
        exact hadj.ne (congrArg Subtype.val this)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (iu.1, iv.1) ∈ subdivEdges G := by
          rw [mem_subdivEdges_iff]
          refine ⟨hlt, iv.2, ?_⟩
          have hu' : G.distinctVertices.getD iu.1 0 = u.1 := by
            have := congrArg Subtype.val (G.vertexEquiv.apply_symm_apply u)
            rwa [Cslib.Complexity.Graph.vertexEquiv_apply] at this
          have hv' : G.distinctVertices.getD iv.1 0 = v.1 := by
            have := congrArg Subtype.val (G.vertexEquiv.apply_symm_apply v)
            rwa [Cslib.Complexity.Graph.vertexEquiv_apply] at this
          rwa [hu', hv']
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
        change s(G.vertexEquiv ⟨((subdivEdges G)[idx]).1, _⟩,
            G.vertexEquiv ⟨((subdivEdges G)[idx]).2, _⟩) = s(u, v)
        have hp1 : ((subdivEdges G)[idx]).1 = iu.1 := congrArg Prod.fst hget
        have hp2 : ((subdivEdges G)[idx]).2 = iv.1 := congrArg Prod.snd hget
        rw [Sym2.eq_iff]
        left
        constructor
        · convert G.vertexEquiv.apply_symm_apply u using 1
          exact congrArg G.vertexEquiv (Fin.ext hp1)
        · convert G.vertexEquiv.apply_symm_apply v using 1
          exact congrArg G.vertexEquiv (Fin.ext hp2)
      · have hmem : (iv.1, iu.1) ∈ subdivEdges G := by
          rw [mem_subdivEdges_iff]
          refine ⟨hgt, iu.2, ?_⟩
          have hu' : G.distinctVertices.getD iu.1 0 = u.1 := by
            have := congrArg Subtype.val (G.vertexEquiv.apply_symm_apply u)
            rwa [Cslib.Complexity.Graph.vertexEquiv_apply] at this
          have hv' : G.distinctVertices.getD iv.1 0 = v.1 := by
            have := congrArg Subtype.val (G.vertexEquiv.apply_symm_apply v)
            rwa [Cslib.Complexity.Graph.vertexEquiv_apply] at this
          rw [hv', hu']
          exact hadj.symm
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
        change s(G.vertexEquiv ⟨((subdivEdges G)[idx]).1, _⟩,
            G.vertexEquiv ⟨((subdivEdges G)[idx]).2, _⟩) = s(u, v)
        have hp1 : ((subdivEdges G)[idx]).1 = iv.1 := congrArg Prod.fst hget
        have hp2 : ((subdivEdges G)[idx]).2 = iu.1 := congrArg Prod.snd hget
        rw [Sym2.eq_iff]
        right
        constructor
        · convert G.vertexEquiv.apply_symm_apply v using 1
          exact congrArg G.vertexEquiv (Fin.ext hp1)
        · convert G.vertexEquiv.apply_symm_apply u using 1
          exact congrArg G.vertexEquiv (Fin.ext hp2)

/-- Fixed trivial YES-instance of `BipartiteNMinFPE` (1 isolated vertex with threshold `0`,
`q = 1`), used for the degenerate `m = 0` case of `Clique`. -/
@[expose]
def yesNMinFPE : NMinFPEInstance :=
  ⟨⟨⟨[0], []⟩, [0]⟩, 1⟩

private theorem yesNMinFPE_mem_bipartite : yesNMinFPE ∈ BipartiteNMinFPE := by
  refine ⟨⟨SimpleGraph.Coloring.mk (fun _ => 0) fun huv => ?_⟩, fun _ => true, ⟨?_, ?_⟩, ?_⟩
  · rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
    simp [yesNMinFPE] at huv
  · rw [ThreshSyDS.isFixedPoint_iff]
    intro v
    have h0 : yesNMinFPE.syds.toThreshSyDS.threshold v = 0 := by
      rcases v with ⟨v, hv⟩
      have hv0 : v = 0 := by simpa [yesNMinFPE] using hv
      subst hv0
      rw [SyDSInstance.toThreshSyDS_threshold, SyDSInstance.threshOf_eq_colorOf]
      simp [yesNMinFPE, colorOf]
    rw [h0]
    simp
  · rw [isNontrivial_iff_one_le, hammingWeight_eq_card_filter]
    refine Finset.card_pos.2 ⟨⟨0, by simp [yesNMinFPE]⟩, by simp⟩
  · rw [hammingWeight_eq_card_filter]
    calc (Finset.univ.filter fun _ : {v // v ∈ yesNMinFPE.syds.graph.vertices} => true = true).card
        ≤ Fintype.card {v // v ∈ yesNMinFPE.syds.graph.vertices} := Finset.card_le_univ _
      _ = 1 := by
          rw [yesNMinFPE.syds.graph.card_vertexSubtype]
          simp [yesNMinFPE]

/-- Parameterized reduction `cliqueToNMinFPE` from `Clique` to `NMIN-FPE` (`main.tex:435`):
for `m = 0`, outputs the fixed YES-instance `yesNMinFPE`; for `m ≥ 1`, constructs the bipartite
subdivision SyDS of `G` with thresholds `m` on `X`, `3` on `Y`, and target `q = m * (m + 1) / 2`. -/
@[expose]
def cliqueToNMinFPE (M : CliqueInstance) : NMinFPEInstance :=
  if decide (M.m = 0) then
    yesNMinFPE
  else
    let n := M.graph.distinctVertices.length
    let es := subdivEdges M.graph
    let m := es.length
    let verts := List.range (n + m)
    let edges := (List.range m).flatMap fun idx =>
      let e := es.getD idx (0, 0)
      [(e.1, n + idx), (e.2, n + idx)]
    let thresholds := List.replicate n M.m ++ List.replicate m 3
    ⟨⟨⟨verts, edges⟩, thresholds⟩, M.m * (M.m + 1) / 2⟩

/-- Graph-and-threshold isomorphism between `(cliqueToNMinFPE M).syds.toThreshSyDS` and
`subdivSyDS M.graph.induced M.m` whenever `M.m ≠ 0`. -/
theorem cliqueToNMinFPE_equiv {M : CliqueInstance} (hm : M.m ≠ 0) :
    ∃ e : {v // v ∈ (cliqueToNMinFPE M).syds.graph.vertices} ≃
        SubdivVertex M.graph.induced,
      (∀ u v, (cliqueToNMinFPE M).syds.toThreshSyDS.graph.Adj u v ↔
        (subdivSyDS M.graph.induced M.m).graph.Adj (e u) (e v)) ∧
      (∀ v, (cliqueToNMinFPE M).syds.toThreshSyDS.threshold v =
        (subdivSyDS M.graph.induced M.m).threshold (e v)) := by
  obtain ⟨G, k⟩ := M
  dsimp only at hm ⊢
  let n := G.distinctVertices.length
  let es := subdivEdges G
  let m := es.length
  have hspec := subdivEdges_spec G
  have hv_mem : ∀ v : ℕ, v ∈ (cliqueToNMinFPE ⟨G, k⟩).syds.graph.vertices ↔ v < n + m := fun v => by
    simp [cliqueToNMinFPE, hm, List.mem_range, n, es, m]
  let toF : {v // v ∈ (cliqueToNMinFPE ⟨G, k⟩).syds.graph.vertices} →
      SubdivVertex G.induced := fun ⟨v, hv⟩ =>
    have hv' : v < n + m := (hv_mem v).1 hv
    if h1 : v < n then .x (G.vertexEquiv ⟨v, h1⟩)
    else .y (subdivEdgeEquiv G ⟨v - n, by dsimp only [m, es] at hv'; omega⟩)
  let invF : SubdivVertex G.induced →
      {v // v ∈ (cliqueToNMinFPE ⟨G, k⟩).syds.graph.vertices}
    | .x u => ⟨(G.vertexEquiv.symm u).1,
        (hv_mem _).2 (by have := (G.vertexEquiv.symm u).2; dsimp only [n]; omega)⟩
    | .y e => ⟨n + ((subdivEdgeEquiv G).symm e).1,
        (hv_mem _).2 (by have := ((subdivEdgeEquiv G).symm e).2; dsimp only [m, es]; omega)⟩
  let eqv : {v // v ∈ (cliqueToNMinFPE ⟨G, k⟩).syds.graph.vertices} ≃
      SubdivVertex G.induced :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨v, hv⟩ => by
        have hv' : v < n + m := (hv_mem v).1 hv
        apply Subtype.ext
        dsimp only [toF]
        split_ifs with h1
        · dsimp only [invF]; rw [Equiv.symm_apply_apply]
        · dsimp only [invF]; rw [Equiv.symm_apply_apply]; simp only []; omega
      right_inv := fun a => by
        cases a with
        | x u =>
          dsimp only [invF, toF]
          have hlt : (G.vertexEquiv.symm u).1 < n := (G.vertexEquiv.symm u).2
          simp only [hlt, ↓reduceDIte]
          congr 1
          exact G.vertexEquiv.apply_symm_apply u
        | y e =>
          dsimp only [invF, toF]
          have hnot : ¬(n + ((subdivEdgeEquiv G).symm e).1 < n) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1
          have hsub : (⟨n + ((subdivEdgeEquiv G).symm e).1 - n,
              by have := ((subdivEdgeEquiv G).symm e).2; omega⟩ :
              Fin (subdivEdges G).length) = (subdivEdgeEquiv G).symm e :=
            Fin.ext (by simp only []; omega)
          rw [hsub, Equiv.apply_symm_apply] }
  let dirRel : SubdivVertex G.induced → SubdivVertex G.induced → Prop
    | .x u, .y e => u ∈ e.1
    | _, _ => False
  have hedge_iff : ∀ p q : ℕ,
      (p, q) ∈ (cliqueToNMinFPE ⟨G, k⟩).syds.graph.edges ↔
        ∃ idx : Fin m,
          (p = (es[idx.1]).1 ∧ q = n + idx.1) ∨ (p = (es[idx.1]).2 ∧ q = n + idx.1) := by
    intro p q
    simp only [cliqueToNMinFPE, hm, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨idx, hidx, h⟩
      refine ⟨⟨idx, hidx⟩, ?_⟩
      rwa [List.getD_eq_getElem _ _ hidx] at h
    · rintro ⟨⟨idx, hidx⟩, h⟩
      refine ⟨idx, hidx, ?_⟩
      rwa [List.getD_eq_getElem _ _ hidx]
  have hmem_edge : ∀ a b : SubdivVertex G.induced,
      ((invF a).1, (invF b).1) ∈ (cliqueToNMinFPE ⟨G, k⟩).syds.graph.edges ↔ dirRel a b := by
    intro a b
    rw [hedge_iff]
    cases a with
    | x u =>
      cases b with
      | y e =>
        dsimp only [invF, dirRel]
        set idx := (subdivEdgeEquiv G).symm e
        have he_eq : subdivEdgeEquiv G idx = e := (subdivEdgeEquiv G).apply_symm_apply e
        constructor
        · rintro ⟨idx', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hidx' : idx' = idx := Fin.ext (by omega)
            subst hidx'
            rw [← he_eq]
            change u ∈ s(G.vertexEquiv ⟨(es[idx.1]).1, _⟩, G.vertexEquiv ⟨(es[idx.1]).2, _⟩)
            rw [Sym2.mem_iff]
            left
            have : G.vertexEquiv.symm u = ⟨(es[idx.1]).1, by
              dsimp only [es]; have := hspec.1 _ (List.getElem_mem idx.2); omega⟩ := Fin.ext h1
            simp [← this]
          · have hidx' : idx' = idx := Fin.ext (by omega)
            subst hidx'
            rw [← he_eq]
            change u ∈ s(G.vertexEquiv ⟨(es[idx.1]).1, _⟩, G.vertexEquiv ⟨(es[idx.1]).2, _⟩)
            rw [Sym2.mem_iff]
            right
            have : G.vertexEquiv.symm u = ⟨(es[idx.1]).2,
              (hspec.1 _ (List.getElem_mem idx.2)).2⟩ := Fin.ext h1
            simp [← this]
        · intro hu
          rw [← he_eq] at hu
          change u ∈ s(G.vertexEquiv ⟨(es[idx.1]).1, _⟩, G.vertexEquiv ⟨(es[idx.1]).2, _⟩) at hu
          rw [Sym2.mem_iff] at hu
          refine ⟨idx, ?_⟩
          rcases hu with h1 | h2
          · left
            refine ⟨?_, rfl⟩
            have := congrArg (fun x => (G.vertexEquiv.symm x).1) h1
            simpa using this
          · right
            refine ⟨?_, rfl⟩
            have := congrArg (fun x => (G.vertexEquiv.symm x).1) h2
            simpa using this
      | x v =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro ⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩⟩
        all_goals have := (G.vertexEquiv.symm v).2; dsimp only [n] at *; omega
    | y e =>
      cases b with
      | x v =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro ⟨idx, ⟨_, h2⟩ | ⟨_, h2⟩⟩
        all_goals have := (G.vertexEquiv.symm v).2; dsimp only [n] at *; omega
      | y e' =>
        dsimp only [invF, dirRel]
        refine ⟨?_, False.elim⟩
        rintro ⟨idx, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · have := hspec.1 _ (List.getElem_mem idx.2)
          dsimp only [es, n] at h1 this; omega
        · have := hspec.1 _ (List.getElem_mem idx.2)
          dsimp only [es, n] at h1 this; omega
  have hdir_symm : ∀ a b : SubdivVertex G.induced,
      (dirRel a b ∨ dirRel b a) ↔ (subdivGraph G.induced).Adj a b := by
    intro a b
    cases a <;> cases b <;> simp [dirRel, subdivGraph, subdivAdj]
  have hne_of_dir : ∀ a b : SubdivVertex G.induced, dirRel a b → (invF a).1 ≠ (invF b).1 := by
    intro a b h
    cases a with
    | x u =>
      cases b with
      | y _ =>
        have := (G.vertexEquiv.symm u).2
        dsimp only [invF, n] at *; omega
      | x _ => exact False.elim h
    | y _ => exact False.elim h
  refine ⟨eqv, ?_, ?_⟩
  · have hdir : ∀ a b : SubdivVertex G.induced,
        (cliqueToNMinFPE ⟨G, k⟩).syds.graph.toSimpleGraph.Adj (invF a).1 (invF b).1 ↔
          (subdivGraph G.induced).Adj a b := by
      intro a b
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj, hmem_edge, hmem_edge, ← hdir_symm]
      exact ⟨fun h => h.2,
        fun h => ⟨h.elim (hne_of_dir a b) (fun h' => (hne_of_dir b a h').symm), h⟩⟩
    intro u v
    have hu : invF (eqv u) = u := eqv.left_inv u
    have hv : invF (eqv v) = v := eqv.left_inv v
    have := hdir (eqv u) (eqv v)
    rw [hu, hv] at this
    exact this
  · have hthr : ∀ a : SubdivVertex G.induced,
        (cliqueToNMinFPE ⟨G, k⟩).syds.threshOf (invF a).1 =
          (subdivSyDS G.induced k).threshold a := by
      have hidxOf : ∀ v < n + m, (List.range (n + m)).idxOf v = v := fun v hv => by
        have h := List.nodup_range.idxOf_getElem (i := v) (by simpa using hv)
        simpa using h
      intro a
      rw [SyDSInstance.threshOf_eq_colorOf]
      simp only [colorOf, cliqueToNMinFPE, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlt : (invF a).1 < n + m := (hv_mem (invF a).1).1 (invF a).2
      rw [hidxOf (invF a).1 hlt]
      cases a with
      | x u =>
        dsimp only [invF, subdivSyDS]
        have hu := (G.vertexEquiv.symm u).2
        rw [List.getD_eq_getElem _ _ (by
              simp only [List.length_append, List.length_replicate]; omega),
          List.getElem_append_left (by simp only [List.length_replicate]; exact hu)]
        simp
      | y e =>
        dsimp only [invF, subdivSyDS]
        have he := ((subdivEdgeEquiv G).symm e).2
        rw [List.getD_eq_getElem _ _ (by
              simp only [List.length_append, List.length_replicate]; dsimp only [n]; omega),
          List.getElem_append_right (by simp only [List.length_replicate]; dsimp only [n]; omega)]
        simp
    intro v
    have hv : invF (eqv v) = v := eqv.left_inv v
    have := hthr (eqv v)
    rw [hv] at this
    exact this

/-- Correctness of the parameterized reduction: `M ∈ Clique ↔ cliqueToNMinFPE M ∈ NMinFPE`
(`main.tex:437`). -/
theorem cliqueToNMinFPE_mem_iff (M : CliqueInstance) :
    M ∈ Clique ↔ cliqueToNMinFPE M ∈ NMinFPE := by
  by_cases hm : M.m = 0
  · have hyes : cliqueToNMinFPE M = yesNMinFPE := by simp [cliqueToNMinFPE, hm]
    rw [hyes]
    refine ⟨fun _ => yesNMinFPE_mem_bipartite.2, fun _ => ?_⟩
    exact ⟨∅, by simp [hm]⟩
  · have hm1 : 1 ≤ M.m := by omega
    obtain ⟨e, hadj, hthr⟩ := cliqueToNMinFPE_equiv hm
    have hq : (cliqueToNMinFPE M).q = M.m * (M.m + 1) / 2 := by
      simp [cliqueToNMinFPE, hm]
    rw [show M ∈ Clique ↔ ∃ S : Finset {v // v ∈ M.graph.vertices},
        M.graph.induced.IsNClique M.m S from Iff.rfl]
    rw [exists_isNClique_iff_subdivSyDS M.graph.induced hm1, mem_NMinFPE_iff, hq]
    constructor
    · rintro ⟨C, hC, hW⟩
      refine ⟨C ∘ e, ?_, ?_⟩
      · exact (ThreshSyDS.isNontrivialFixedPoint_comp_equiv_iff e hadj hthr C).2 hC
      · rwa [hammingWeight_comp_equiv]
    · rintro ⟨C, hC, hW⟩
      refine ⟨C ∘ e.symm, ?_, ?_⟩
      · have heq : (C ∘ e.symm) ∘ e = C := by funext v; simp
        exact (ThreshSyDS.isNontrivialFixedPoint_comp_equiv_iff e hadj hthr (C ∘ e.symm)).1
          (by simpa [heq] using hC)
      · rwa [hammingWeight_comp_equiv]

/-- The image of `cliqueToNMinFPE` is always bipartite. -/
theorem cliqueToNMinFPE_isBipartite (M : CliqueInstance) :
    (cliqueToNMinFPE M).syds.graph.induced.IsBipartite := by
  by_cases hm : M.m = 0
  · have hyes : cliqueToNMinFPE M = yesNMinFPE := by simp [cliqueToNMinFPE, hm]
    rw [hyes]
    exact yesNMinFPE_mem_bipartite.1
  · obtain ⟨e, hadj, _⟩ := cliqueToNMinFPE_equiv hm
    exact SimpleGraph.isBipartite_of_equiv e hadj (subdivGraph_isBipartite M.graph.induced)

/-- `cliqueToNMinFPE` is computable in polynomial time (`main.tex:435`). -/
@[fun_prop]
theorem computableInPolyTime_cliqueToNMinFPE :
    ComputableInPolyTime cliqueToNMinFPE encCliqueInstance encNMinFPE := by
  have hcond : ComputableInPolyTime (fun M : CliqueInstance => decide (M.m = 0))
      encCliqueInstance encBool :=
    (by fun_prop : ComputableInPolyTime (·.m) encCliqueInstance encNat).decide_eq' (.const 0)
  have hes : ComputableInPolyTime (fun M : CliqueInstance => subdivEdges M.graph)
      encCliqueInstance (encList (encPair encNat encNat)) := by
    have hG : ComputableInPolyTime subdivEdges encGraph (encList (encPair encNat encNat)) := by
      unfold subdivEdges
      refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
        (encB := encPair encNat encNat) (by fun_prop) ?_
      have hfilt : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ℕ =>
            (List.range p.1.distinctVertices.length).filter fun j =>
              decide (p.2 < j) &&
                p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
          (encPair encGraph encUnary) (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (encA := encUnary) (by fun_prop) ?_
        have hlt : ComputableInPolyTime
            (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
            (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
        have hu : ComputableInPolyTime
            (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
            (encPair (encPair encGraph encUnary) encUnary) encNat := by fun_prop
        have hv : ComputableInPolyTime
            (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
            (encPair (encPair encGraph encUnary) encUnary) encNat := by fun_prop
        exact ComputableInPolyTime.bool_and' hlt
          (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp (by fun_prop) hu hv)
      refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encPair encNat encNat)
        hfilt ?_
      exact (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
    exact hG.comp (by fun_prop)
  have hn : ComputableInPolyTime (fun M : CliqueInstance => M.graph.distinctVertices.length)
      encCliqueInstance encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun M : CliqueInstance => (subdivEdges M.graph).length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hes
  have hnm : ComputableInPolyTime
      (fun M : CliqueInstance => M.graph.distinctVertices.length + (subdivEdges M.graph).length)
      encCliqueInstance encUnary :=
    ComputableInPolyTime.unary_add.comp (hn.prod hm)
  have hverts : ComputableInPolyTime
      (fun M : CliqueInstance =>
        List.range (M.graph.distinctVertices.length + (subdivEdges M.graph).length))
      encCliqueInstance (encList encNat) := by
    have h1 : ComputableInPolyTime
        (fun M : CliqueInstance =>
          (List.range (M.graph.distinctVertices.length + (subdivEdges M.graph).length)).map id)
        encCliqueInstance (encList encNat) :=
      ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
        (ComputableInPolyTime.range.comp hnm)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    simpa only [List.map_id] using h1
  have hedges : ComputableInPolyTime
      (fun M : CliqueInstance =>
        (List.range (subdivEdges M.graph).length).flatMap fun idx =>
          let e := (subdivEdges M.graph).getD idx (0, 0)
          [(e.1, M.graph.distinctVertices.length + idx),
            (e.2, M.graph.distinctVertices.length + idx)])
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (encB := encPair encNat encNat) (ComputableInPolyTime.range.comp hm) ?_
    have heget : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ => (subdivEdges p.1.graph).getD p.2 (0, 0))
        (encPair encCliqueInstance encUnary) (encPair encNat encNat) :=
      ComputableInPolyTime.listGetDWithInput (hes.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) (0, 0)
    have hye : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ => p.1.graph.distinctVertices.length + p.2)
        (encPair encCliqueInstance encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp
          ((hn.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    have hp1 : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          (((subdivEdges p.1.graph).getD p.2 (0, 0)).1, p.1.graph.distinctVertices.length + p.2))
        (encPair encCliqueInstance encUnary) (encPair encNat encNat) :=
      ((ComputableInPolyTime.fst _ _).comp heget).prod hye
    have hp2 : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          (((subdivEdges p.1.graph).getD p.2 (0, 0)).2, p.1.graph.distinctVertices.length + p.2))
        (encPair encCliqueInstance encUnary) (encPair encNat encNat) :=
      ((ComputableInPolyTime.snd _ _).comp heget).prod hye
    exact ComputableInPolyTime.cons' hp1
      (ComputableInPolyTime.cons' hp2 (ComputableInPolyTime.const []))
  have hthr : ComputableInPolyTime
      (fun M : CliqueInstance =>
        List.replicate M.graph.distinctVertices.length M.m ++
          List.replicate (subdivEdges M.graph).length 3)
      encCliqueInstance (encList encNat) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.replicate hn (by fun_prop))
      (ComputableInPolyTime.replicate hm (ComputableInPolyTime.const 3))
  have hq : ComputableInPolyTime (fun M : CliqueInstance => M.m * (M.m + 1) / 2)
      encCliqueInstance encNat := by
    have hprod : ComputableInPolyTime (fun M : CliqueInstance => M.m * (M.m + 1))
        encCliqueInstance encNat :=
      ComputableInPolyTime.binary_mul.comp
        ((by fun_prop : ComputableInPolyTime (·.m) encCliqueInstance encNat).prod
          (ComputableInPolyTime.binary_add' (by fun_prop) (.const 1)))
    have hshift : ComputableInPolyTime (fun M : CliqueInstance => (M.m * (M.m + 1)) >>> 1)
        encCliqueInstance encNat :=
      ComputableInPolyTime.binary_shiftRight' hprod (.const 1)
    have heq : (fun M : CliqueInstance => (M.m * (M.m + 1)) >>> 1) =
        fun M => M.m * (M.m + 1) / 2 := funext fun M => by
      simp [Nat.shiftRight_eq_div_pow]
    rwa [heq] at hshift
  have helse : ComputableInPolyTime
      (fun M : CliqueInstance =>
        let n := M.graph.distinctVertices.length
        let es := subdivEdges M.graph
        let m := es.length
        let verts := List.range (n + m)
        let edges := (List.range m).flatMap fun idx =>
          let e := es.getD idx (0, 0)
          [(e.1, n + idx), (e.2, n + idx)]
        let thresholds := List.replicate n M.m ++ List.replicate m 3
        (⟨⟨⟨verts, edges⟩, thresholds⟩, M.m * (M.m + 1) / 2⟩ : NMinFPEInstance))
      encCliqueInstance encNMinFPE :=
    encNMinFPE_mk_polyTime
      (encSyDS_mk_polyTime (Cslib.Complexity.encGraph_mk_polyTime hverts hedges) hthr) hq
  unfold cliqueToNMinFPE
  exact ComputableInPolyTime.ite' hcond (.const yesNMinFPE) helse

/-- Parameterized (`FPT`) reduction from `Clique` to `NMIN-FPE` parameterized by `q`. -/
theorem fptReducible_clique_nmin_fpe :
    FPTReducible encCliqueInstance encNMinFPE (·.m) (·.q) Clique NMinFPE :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToNMinFPE
    (h := fun k => k * (k + 1) / 2 + 1)
    (fun M => by
      unfold cliqueToNMinFPE
      split_ifs with h
      · simp [yesNMinFPE]
      · dsimp only; omega)
    cliqueToNMinFPE_mem_iff

/-- Parameterized (`FPT`) reduction from `Clique` to bipartite `NMIN-FPE` parameterized by `q`. -/
theorem fptReducible_clique_bipartite_nmin_fpe :
    FPTReducible encCliqueInstance encNMinFPE (·.m) (·.q) Clique BipartiteNMinFPE :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToNMinFPE
    (h := fun k => k * (k + 1) / 2 + 1)
    (fun M => by
      unfold cliqueToNMinFPE
      split_ifs with h
      · simp [yesNMinFPE]
      · dsimp only; omega)
    (fun M => ⟨fun h => ⟨cliqueToNMinFPE_isBipartite M, (cliqueToNMinFPE_mem_iff M).1 h⟩,
      fun h => (cliqueToNMinFPE_mem_iff M).2 h.2⟩)

/-- **Theorem 4.2** (`thm:w1`, `main.tex:428-431`): `NMIN-FPE` is `W[1]`-hard with respect to the
natural parameter `q` (Hamming weight of a fixed point) for `(Bool, Thresh)`-SyDSs. -/
theorem nmin_fpe_w1_hard :
    WHard 1 encNMinFPE (·.q) NMinFPE :=
  wHard_iff.2 fun d => (wHard_iff.1 Clique_wHard d).trans fptReducible_clique_nmin_fpe

/-- Bipartite strengthening of Theorem 4.2: `NMIN-FPE` remains `W[1]`-hard w.r.t. `q` even on
bipartite graphs. -/
theorem bipartite_nmin_fpe_w1_hard :
    WHard 1 encNMinFPE (·.q) BipartiteNMinFPE :=
  wHard_iff.2 fun d => (wHard_iff.1 Clique_wHard d).trans fptReducible_clique_bipartite_nmin_fpe

end Papers.arxiv_2301_04090
