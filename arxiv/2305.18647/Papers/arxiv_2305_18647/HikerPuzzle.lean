module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Bodwin, "An Alternate Proof of
   Near-Optimal Light Spanners", arXiv:2305.18647, https://arxiv.org/abs/2305.18647v6, DOI:
   https://doi.org/10.46298/theoretics.25.2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Hiker Puzzle on Edge-Weighted Simple Graphs

This module formalizes the Graham–Kleitman hiker puzzle from Greg Bodwin (`arXiv:2305.18647`) on
finite edge-weighted simple graphs `G : SimpleGraph V` with symmetric trail difficulty ratings
`w : V → V → ℝ`:

1. **Hiker Trails (`IsHikerTrail`)**: defines trails `p` in `G` whose sequence of traversed dart
   difficulty ratings is nonincreasing (`(· ≥ ·)`), along with endpoint-transport and unused-edge
   concatenation lemmas.
2. **The `n`-Hiker Swap Argument (`exists_isHikerTrail_length_ge`)**: processes the edges of `G`
   in nonincreasing order of difficulty while maintaining a bijection `pos : V ≃ V` of hiker
   locations, proving that some hiker traverses at least `2 * G.edgeFinset.card / Fintype.card V`
   trails.
3. **Concrete `Fin 4` Witnesses**: constructs an explicit 4-trail hiker walk on
   `⊤ : SimpleGraph (Fin 4)` (`m = 6`, `n = 4`) and verifies the existence bound of length `≥ 3`.

All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_18647.IsHikerTrail`, `Papers.arxiv_2305_18647.isHikerTrail_iff`,
  `Papers.arxiv_2305_18647.IsHikerTrail.concat`
- `Papers.arxiv_2305_18647.exists_isHikerTrail_length_ge`,
  `Papers.arxiv_2305_18647.exists_isHikerTrail_length_ge_div`
- `Papers.arxiv_2305_18647.fin4HikerWeight`,
  `Papers.arxiv_2305_18647.fin4ExplicitHikerWalk`,
  `Papers.arxiv_2305_18647.isHikerTrail_fin4ExplicitHikerWalk`,
  `Papers.arxiv_2305_18647.fin4_exists_isHikerTrail_length_ge_three`

## Source correspondence

Corresponds to `final-theoretics.tex`, Section 4.3
(`\label{puzzle:hiker}`, lines 763–923):
- Hiker trail predicate and step extension: `IsHikerTrail`, `IsHikerTrail.concat`.
- `n`-hiker swap proof and `2m / n` trail-length bound: `exists_isHikerTrail_length_ge`,
  `exists_isHikerTrail_length_ge_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18647

open SimpleGraph
open scoped BigOperators

/-! ### 1. Combinatorial and Symmetric Edge-Weight Helpers -/

private def symEdgeWeight {V : Type*} {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) :
    Sym2 V → ℝ := Sym2.lift ⟨w, hw⟩

private lemma symEdgeWeight_mk {V : Type*} {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x)
    (x y : V) : symEdgeWeight hw s(x, y) = w x y := rfl

private lemma symEdgeWeight_dart_edge {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) (d : G.Dart) : symEdgeWeight hw d.edge = w d.fst d.snd := rfl

private lemma sum_add_two_of_bijective {V : Type*} [Fintype V] (pos : V ≃ V)
    {u v : V} (huv : u ≠ v) (f g : V → ℕ) (hu : ∀ h, pos h = u → g h = f h + 1)
    (hv : ∀ h, pos h = v → g h = f h + 1) (ho : ∀ h, pos h ≠ u → pos h ≠ v → g h = f h) :
    ∑ h : V, g h = (∑ h : V, f h) + 2 := by
  classical
  let h₁ : V := pos.symm u; let h₂ : V := pos.symm v
  have hh₁₂ : h₁ ≠ h₂ := fun heq ↦ huv (by simpa [h₁, h₂] using congrArg pos heq)
  have hpoint : ∀ h : V,
      g h = (f h + if h = h₁ then 1 else 0) + if h = h₂ then 1 else 0 := fun h ↦ by
    by_cases h_eq₁ : h = h₁
    · subst h_eq₁; simp [hh₁₂, hu h₁ (pos.apply_symm_apply u)]
    · by_cases h_eq₂ : h = h₂
      · subst h_eq₂; simp [h_eq₁, hv h₂ (pos.apply_symm_apply v)]
      · simp [h_eq₁, h_eq₂, ho h (fun hp ↦ h_eq₁ (by simpa [h₁] using congrArg pos.symm hp))
          (fun hp ↦ h_eq₂ (by simpa [h₂] using congrArg pos.symm hp))]
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma exists_card_mul_ge_of_le_sum {V : Type*} [Fintype V] [Nonempty V]
    (f : V → ℕ) {K : ℕ} (hK : K ≤ ∑ h : V, f h) : ∃ h : V, K ≤ Fintype.card V * f h := by
  obtain ⟨h₀, -, hh₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨h₀, hK.trans ((Finset.sum_le_sum fun h hx ↦ hh₀ h hx).trans_eq (by simp))⟩

/-! ### 2. Hiker Trails (`IsHikerTrail`) -/

section HikerTrail

variable {V : Type*} {G : SimpleGraph V}

/-- A walk `p` in `G` is a valid hiker trail for weight `w` if `p` repeats no undirected edges and
the weights of its traversed darts are nonincreasing (`(· ≥ ·)`). -/
def IsHikerTrail (w : V → V → ℝ) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsTrail ∧ (p.darts.map fun d ↦ w d.fst d.snd).IsChain (· ≥ ·)

/-- Definitional unfolding of `IsHikerTrail`. -/
theorem isHikerTrail_def (w : V → V → ℝ) {u v : V} (p : G.Walk u v) :
    IsHikerTrail w p =
      (p.IsTrail ∧ (p.darts.map fun d ↦ w d.fst d.snd).IsChain (· ≥ ·)) := by rfl

/-- Characterization of `IsHikerTrail` as a trail with nonincreasing dart weights. -/
@[simp, grind =]
theorem isHikerTrail_iff {w : V → V → ℝ} {u v : V} {p : G.Walk u v} :
    IsHikerTrail w p ↔
      p.IsTrail ∧ (p.darts.map fun d ↦ w d.fst d.snd).IsChain (· ≥ ·) := by rfl

/-- The empty walk at any landmark `u` is a valid hiker trail. -/
theorem isHikerTrail_nil (w : V → V → ℝ) (u : V) :
    IsHikerTrail w (Walk.nil : G.Walk u u) := by
  simp

/-- Every hiker trail is a graph trail with no repeated undirected edges. -/
theorem IsHikerTrail.isTrail {w : V → V → ℝ} {u v : V} {p : G.Walk u v}
    (hp : IsHikerTrail w p) : p.IsTrail := hp.1

/-- The sequence of dart weights along a hiker trail is nonincreasing. -/
theorem IsHikerTrail.isChain {w : V → V → ℝ} {u v : V} {p : G.Walk u v}
    (hp : IsHikerTrail w p) : (p.darts.map fun d ↦ w d.fst d.snd).IsChain (· ≥ ·) := hp.2

/-- Endpoint transport along equalities preserves `IsHikerTrail`. -/
theorem isHikerTrail_copy {w : V → V → ℝ} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : IsHikerTrail w (p.copy hu hv) ↔ IsHikerTrail w p := by
  subst hu hv; rfl

/-- Appending an unused edge `(v, z)` whose difficulty is at most that of all previously traversed
darts preserves `IsHikerTrail`. -/
theorem IsHikerTrail.concat {w : V → V → ℝ} {u v z : V} {p : G.Walk u v}
    (hp : IsHikerTrail w p) (hadj : G.Adj v z) (hmem : s(v, z) ∉ p.edges)
    (hle : ∀ d ∈ p.darts, w d.fst d.snd ≥ w v z) : IsHikerTrail w (p.concat hadj) := by
  refine ⟨hp.isTrail.concat hadj hmem, ?_⟩
  rw [Walk.darts_concat, List.concat_eq_append, List.map_append, List.map_singleton]
  refine hp.isChain.append (List.isChain_singleton _) fun x hx y hy ↦ ?_
  rw [List.head?_singleton, Option.mem_some_iff] at hy; subst hy
  rcases List.mem_map.mp (List.mem_of_mem_getLast? hx) with ⟨d, hd, rfl⟩; exact hle d hd

end HikerTrail

/-! ### 3. The Hiker Puzzle (Graham–Kleitman `n`-Hiker Swap Argument) -/

section HikerPuzzleProof

private structure HikerSwapState {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) {m : ℕ} (σ : Fin m ≃ G.edgeFinset) (k : ℕ) where
  pos : V ≃ V
  walk : ∀ h : V, G.Walk h (pos h)
  isHiker : ∀ h : V, IsHikerTrail w (walk h)
  edgeBound : ∀ (h : V), ∀ e ∈ (walk h).edges, ∃ j : Fin m, j.val < k ∧ (σ j).val = e
  sumLen : ∑ h : V, (walk h).length = 2 * k

/-- In any nonempty finite simple graph `G` with symmetric edge weights `w`, there exists a valid
hiker trail `p` satisfying `2 * G.edgeFinset.card ≤ Fintype.card V * p.length`. -/
theorem exists_isHikerTrail_length_ge {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) :
    ∃ (u v : V) (p : G.Walk u v),
      IsHikerTrail w p ∧ 2 * G.edgeFinset.card ≤ Fintype.card V * p.length := by
  classical
  let m : ℕ := G.edgeFinset.card; let e₀ : Fin m ≃ G.edgeFinset := G.edgeFinset.equivFin.symm
  let f : Fin m → ℝ := fun i ↦ symEdgeWeight hw (e₀ i).val
  let σ : Fin m ≃ G.edgeFinset := (Tuple.sortDesc f).trans e₀
  have hσ_anti : Antitone (fun i : Fin m ↦ symEdgeWeight hw (σ i).val) :=
    Tuple.antitone_sortDesc f
  have hstep : ∀ k : ℕ, k ≤ m → Nonempty (HikerSwapState G w σ k) := by
    intro k hk; induction k with
    | zero =>
      exact ⟨⟨Equiv.refl V, fun _ ↦ .nil, fun h ↦ isHikerTrail_nil w h, by simp, by simp⟩⟩
    | succ k ih =>
      obtain ⟨st⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin m := ⟨k, hk⟩; let e : Sym2 V := (σ idx).val
      have he_mem : e ∈ G.edgeSet := G.mem_edgeFinset.mp (σ idx).prop
      let u : V := e.out.1; let v : V := e.out.2
      have huv_eq : s(u, v) = e := Sym2.mk_fst_out_snd_out e
      have hadj : G.Adj u v := by rwa [← SimpleGraph.mem_edgeSet, huv_eq]
      have huv_ne : u ≠ v := hadj.ne; let pos' : V ≃ V := st.pos.trans (Equiv.swap u v)
      let walk' : ∀ h : V, G.Walk h (pos' h) := fun h ↦
        if hu : st.pos h = u then ((st.walk h).copy rfl hu |>.concat hadj).copy rfl
          (by simp [pos', hu, Equiv.swap_apply_left])
        else if hv : st.pos h = v then ((st.walk h).copy rfl hv |>.concat hadj.symm).copy rfl
          (by simp [pos', hv, Equiv.swap_apply_right])
        else (st.walk h).copy rfl (by simp [pos', Equiv.swap_apply_of_ne_of_ne hu hv])
      have hnot_mem : ∀ h : V, e ∉ (st.walk h).edges := fun h he_in ↦
        let ⟨j, hjk, hj_eq⟩ := st.edgeBound h e he_in
        (σ.injective (Subtype.ext hj_eq) ▸ hjk).false
      have hdom : ∀ (h : V), ∀ d ∈ (st.walk h).darts, w d.fst d.snd ≥ w u v := fun h d hd ↦ by
        obtain ⟨j, hjk, hj_eq⟩ := st.edgeBound h d.edge (by
          rw [Walk.edges]; exact List.mem_map_of_mem hd)
        have hj_le : j ≤ idx := Fin.le_iff_val_le_val.mpr hjk.le
        rw [← symEdgeWeight_dart_edge hw d, ← hj_eq]
        simpa [e, ← huv_eq, symEdgeWeight_mk hw] using hσ_anti hj_le
      have hprev : ∀ (h : V), ∀ e' ∈ (st.walk h).edges,
          ∃ j : Fin m, j.val < k + 1 ∧ (σ j).val = e' := fun h e' he' ↦
        let ⟨j, hjk, hj⟩ := st.edgeBound h e' he'; ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
      refine ⟨⟨pos', walk', fun h ↦ ?_, fun h e' he' ↦ ?_, ?_⟩⟩
      · dsimp only [walk']; split_ifs with hu hv
        · rw [isHikerTrail_copy]
          exact ((isHikerTrail_copy (st.walk h) rfl hu).mpr (st.isHiker h)).concat hadj
            (by simpa [huv_eq] using hnot_mem h) (fun d hd ↦ hdom h d (by simpa using hd))
        · rw [isHikerTrail_copy]
          exact ((isHikerTrail_copy (st.walk h) rfl hv).mpr (st.isHiker h)).concat hadj.symm
            (by simpa [Sym2.eq_swap, huv_eq] using hnot_mem h)
            (fun d hd ↦ by rw [hw v u]; exact hdom h d (by simpa using hd))
        · exact (isHikerTrail_copy (st.walk h) rfl _).mpr (st.isHiker h)
      · dsimp only [walk'] at he'; split_ifs at he' with hu hv
        · simp only [Walk.edges_copy, Walk.edges_concat, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at he'
          exact he'.elim (hprev h e') fun h_eq ↦ ⟨idx, Nat.lt_succ_self k, h_eq ▸ huv_eq.symm⟩
        · simp only [Walk.edges_copy, Walk.edges_concat, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at he'
          exact he'.elim (hprev h e') fun h_eq ↦
            ⟨idx, Nat.lt_succ_self k, by rw [h_eq, Sym2.eq_swap, huv_eq]⟩
        · simp only [Walk.edges_copy] at he'; exact hprev h e' he'
      · rw [sum_add_two_of_bijective st.pos huv_ne (fun h ↦ (st.walk h).length)
          (fun h ↦ (walk' h).length) (fun h hu ↦ by simp [walk', hu])
          (fun h hv ↦ by simp [walk', hv, huv_ne.symm])
          (fun h hnu hnv ↦ by simp [walk', hnu, hnv]), st.sumLen]; omega
  obtain ⟨finalSt⟩ := hstep m le_rfl
  obtain ⟨h₀, hh₀⟩ := exists_card_mul_ge_of_le_sum (fun h ↦ (finalSt.walk h).length)
    (le_of_eq finalSt.sumLen.symm)
  exact ⟨h₀, finalSt.pos h₀, finalSt.walk h₀, finalSt.isHiker h₀, hh₀⟩

/-- Ratio form of the Hiker Puzzle: in any nonempty finite simple graph `G` with symmetric edge
weights `w`, there exists a valid hiker trail of length at least `2m / n`. -/
theorem exists_isHikerTrail_length_ge_div {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) :
    ∃ (u v : V) (p : G.Walk u v), IsHikerTrail w p ∧
      (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) ≤ (p.length : ℝ) := by
  obtain ⟨u, v, p, hp, hlen⟩ := exists_isHikerTrail_length_ge G w hw
  exact ⟨u, v, p, hp,
    (div_le_iff₀' (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by exact_mod_cast hlen)⟩

end HikerPuzzleProof

/-! ### 4. Concrete Non-Vacuity Witnesses on `Fin 4` -/

section Fin4Witnesses

/-- Nontrivial symmetric difficulty rating on `Fin 4` having five distinct edge levels (`1..5`)
together with a genuine tie `fin4HikerWeight 0 3 = fin4HikerWeight 1 2 = 3`. -/
def fin4HikerWeight (x y : Fin 4) : ℝ := ((x.val + y.val : ℕ) : ℝ)

/-- Unapplied definitional equality for `fin4HikerWeight`. -/
theorem fin4HikerWeight_def :
    fin4HikerWeight = fun x y : Fin 4 ↦ ((x.val + y.val : ℕ) : ℝ) := by rfl

/-- Evaluation of `fin4HikerWeight` on `x, y : Fin 4`. -/
@[simp, grind =]
theorem fin4HikerWeight_apply (x y : Fin 4) :
    fin4HikerWeight x y = ((x.val + y.val : ℕ) : ℝ) := by rfl

/-- Symmetry of `fin4HikerWeight`. -/
theorem fin4HikerWeight_symm (x y : Fin 4) : fin4HikerWeight x y = fin4HikerWeight y x := by
  simp [Nat.add_comm]

private lemma card_edgeFinset_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide

/-- Explicit 4-trail walk `2 → 3 → 1 → 2 → 0` in `⊤ : SimpleGraph (Fin 4)` with strictly
decreasing difficulty ratings `5 > 4 > 3 > 2`. -/
def fin4ExplicitHikerWalk : (⊤ : SimpleGraph (Fin 4)).Walk 2 0 :=
  Walk.cons' 2 3 0 (by decide) (Walk.cons' 3 1 0 (by decide)
    (Walk.cons' 1 2 0 (by decide) (Walk.cons' 2 0 0 (by decide) .nil)))

/-- Definitional unfolding of `fin4ExplicitHikerWalk`. -/
theorem fin4ExplicitHikerWalk_def :
    fin4ExplicitHikerWalk =
      Walk.cons' 2 3 0 (by decide) (Walk.cons' 3 1 0 (by decide)
        (Walk.cons' 1 2 0 (by decide) (Walk.cons' 2 0 0 (by decide) .nil))) := by rfl

/-- The explicit 4-trail walk `fin4ExplicitHikerWalk` on `⊤ : SimpleGraph (Fin 4)` is a valid
hiker trail of length `4`. -/
theorem isHikerTrail_fin4ExplicitHikerWalk :
    IsHikerTrail fin4HikerWeight fin4ExplicitHikerWalk ∧ fin4ExplicitHikerWalk.length = 4 := by
  refine ⟨⟨by rw [Walk.isTrail_def]; decide, ?_⟩, rfl⟩
  simp only [fin4ExplicitHikerWalk, Walk.darts, fin4HikerWeight_apply, List.map, ge_iff_le,
    List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨by exact_mod_cast (by decide : 3 + 1 ≤ 2 + 3),
    by exact_mod_cast (by decide : 1 + 2 ≤ 3 + 1),
    by exact_mod_cast (by decide : 2 + 0 ≤ 1 + 2)⟩

/-- Concrete non-vacuity witness for the Hiker Puzzle on `⊤ : SimpleGraph (Fin 4)` (`m = 6`,
`n = 4`): there exists a valid hiker trail of length at least `3`. -/
theorem fin4_exists_isHikerTrail_length_ge_three :
    ∃ (u v : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u v),
      IsHikerTrail fin4HikerWeight p ∧ 3 ≤ p.length := by
  obtain ⟨u, v, p, hp, hlen⟩ :=
    exists_isHikerTrail_length_ge (⊤ : SimpleGraph (Fin 4)) fin4HikerWeight fin4HikerWeight_symm
  rw [card_edgeFinset_top_fin4, Fintype.card_fin] at hlen; exact ⟨u, v, p, hp, by omega⟩

end Fin4Witnesses

end Papers.arxiv_2305_18647
