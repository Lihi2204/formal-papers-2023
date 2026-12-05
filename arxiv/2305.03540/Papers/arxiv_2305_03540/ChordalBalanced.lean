module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Optimization.IntegerProgramming.BalancedMatrix.Defs
public import Papers.arxiv_2305_03540.ChordalContraction
public import Papers.arxiv_2305_03540.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Balancedness of Closed-Neighborhood Matrices of Odd Sun-Free Chordal Graphs

Proves that any chordal graph whose closed-neighborhood matrix contains an odd-cycle submatrix
must contain an induced odd sun, and therefore every odd sun-free chordal graph has a balanced
closed-neighborhood matrix.

## Main declarations

- `bipartite_cycle_indep_or_indep`: in a chordal graph, a cycle-structured bipartite configuration
  with `G.Adj (f i) (g j) ↔ j = i ∨ j = i + 1` has at least one independent side `f` or `g`.
- `isSun_of_bipartite_cycle_g_indep`: if the `g`-side of such a chordal bipartite configuration is
  independent, then `Set.range f ∪ Set.range g` induces a $k$-sun.
- `hasInducedSun_of_isOddCycleSubmatrix_closedNeighborMatrix`: an odd-cycle submatrix of
  `closedNeighborMatrix G` in a chordal graph `G` yields an induced $k$-sun.
- `isBalanced_closedNeighborMatrix_of_isOddSunFree`: every odd sun-free chordal graph has a
  balanced closed-neighborhood matrix.

## Source correspondence

Supports the main theorem (`main`, lines 251–258) of
`main.tex` (`arXiv:2305.03540v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### 1. Chordal Bipartite-Cycle Configurations and Edge Contraction Induction -/

section ChordalBalanced

private lemma fin_one_ne_zero {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (1 : Fin k) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv

private lemma fin_neg_one_ne_zero {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (-1 : Fin k) ≠ 0 :=
  fun h ↦ fin_one_ne_zero hk (neg_eq_zero.mp h)

private lemma fin_neg_one_ne_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (-1 : Fin k) ≠ 1 := by
  intro h
  have h0 : (0 : Fin k) = 1 + 1 := (neg_add_cancel (1 : Fin k)).symm.trans (by rw [h])
  have hv := congrArg Fin.val h0
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k),
    Nat.mod_eq_of_lt (by omega : 2 < k)] at hv

private lemma fin_val_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (1 : Fin k).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_neg_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (-1 : Fin k).val = k - 1 := by
  rw [Fin.val_neg, fin_val_one hk]
  simp [fin_one_ne_zero hk]

private lemma fin_mk_ne_zero {k m : ℕ} [NeZero k] (hm1 : 1 ≤ m) (hm : m < k) :
    (⟨m, hm⟩ : Fin k) ≠ 0 :=
  Fin.ne_of_val_ne (by simp only [Fin.val_zero]; dsimp; omega)

private def liftSucc {d : ℕ} (r : Fin (d + 3)) : Fin (d + 4) :=
  ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩

private lemma liftSucc_val {d : ℕ} (r : Fin (d + 3)) : (liftSucc r).val = r.val := rfl

private lemma liftSucc_inj {d : ℕ} : Function.Injective (@liftSucc d) :=
  fun _ _ h ↦ Fin.ext (by simpa [liftSucc] using congrArg Fin.val h)

private lemma liftSucc_ne_zero {d : ℕ} {r : Fin (d + 3)} (hr : r ≠ 0) : liftSucc r ≠ 0 :=
  fun h ↦ hr (Fin.ext (by simpa [liftSucc] using congrArg Fin.val h))

private lemma liftSucc_ne_neg_one {d : ℕ} (r : Fin (d + 3)) :
    liftSucc r ≠ (-1 : Fin (d + 4)) := by
  intro h
  have hv := congrArg Fin.val h
  rw [liftSucc_val, fin_val_neg_one (by omega)] at hv
  have hr := r.isLt
  omega

private lemma liftSucc_eq_one_iff {d : ℕ} {r : Fin (d + 3)} : liftSucc r = 1 ↔ r = 1 := by
  simp only [Fin.ext_iff, liftSucc_val, fin_val_one (by omega : 3 ≤ d + 3),
    fin_val_one (by omega : 3 ≤ d + 4)]

private lemma liftSucc_add_one_eq_neg_one_iff {d : ℕ} {r : Fin (d + 3)} :
    liftSucc r + 1 = (-1 : Fin (d + 4)) ↔ r + 1 = 0 := by
  have hr := r.isLt
  have hL : (liftSucc r + 1).val = r.val + 1 := by
    rw [Fin.val_add, liftSucc_val, fin_val_one (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (1 : Fin (d + 3)).val = 1 := fin_val_one (by omega)
  have hm1 : (-1 : Fin (d + 4)).val = d + 3 := fin_val_neg_one (by omega)
  rw [Fin.ext_iff, Fin.ext_iff, hL, hm1, Fin.val_zero, Fin.val_add, h1]
  rcases Nat.lt_or_eq_of_le (show r.val + 1 ≤ d + 3 from hr) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [heq, Nat.mod_self]; omega

private lemma liftSucc_eq_add_one_iff {d : ℕ} {i j : Fin (d + 3)} (hj : j ≠ 0) :
    liftSucc j = liftSucc i + 1 ↔ j = i + 1 := by
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have hj0 : j.val ≠ 0 := Fin.val_ne_of_ne hj
  have hL : (liftSucc i + 1).val = i.val + 1 := by
    rw [Fin.val_add, liftSucc_val, fin_val_one (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (1 : Fin (d + 3)).val = 1 := fin_val_one (by omega)
  rw [Fin.ext_iff, Fin.ext_iff, liftSucc_val, hL, Fin.val_add, h1]
  rcases Nat.lt_or_ge (i.val + 1) (d + 3) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
  · have hieq : i.val + 1 = d + 3 := by omega
    rw [hieq, Nat.mod_self]
    omega

private lemma c4_forbid {W : Type*} {H : SimpleGraph W} (hH : H.IsChordal)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) {f g : Fin k → W}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hfg : ∀ i j : Fin k, H.Adj (f i) (g j) ↔ j = i ∨ j = i + 1)
    (hf_adj : H.Adj (f (-1)) (f 0)) :
    ¬ H.Adj (g (-1)) (g 1) := by
  intro hg_adj
  have h10 : (1 : Fin k) ≠ 0 := fin_one_ne_zero hk
  have hm10 : (-1 : Fin k) ≠ 0 := fin_neg_one_ne_zero hk
  have hm11 : (-1 : Fin k) ≠ 1 := fin_neg_one_ne_one hk
  let toV : Fin 4 → W
    | 0 => g (-1)
    | 1 => f (-1)
    | 2 => f 0
    | 3 => g 1
  have hne_fg : ∀ i j : Fin k, f i ≠ g j :=
    fun i j heq ↦ Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, heq.symm⟩
  have hn_f0_gm1 : ¬ H.Adj (f 0) (g (-1)) := by
    rw [hfg 0 (-1), zero_add]
    rintro (h | h)
    exacts [hm10 h, hm11 h]
  have hn_fm1_g1 : ¬ H.Adj (f (-1)) (g 1) := by
    rw [hfg (-1) 1, neg_add_cancel]
    rintro (h | h)
    exacts [hm11 h.symm, h10 h]
  have hf_gm1 : H.Adj (f (-1)) (g (-1)) := (hfg (-1) (-1)).mpr (Or.inl rfl)
  have hf_g1 : H.Adj (f 0) (g 1) := (hfg 0 1).mpr (Or.inr (zero_add 1).symm)
  let emb : cycleGraph 4 ↪g H :=
    { toFun := toV
      inj' := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij (hne_fg (-1) (-1)).symm
        · exact absurd hij (hne_fg 0 (-1)).symm
        · exact absurd (hg hij) hm11
        · exact absurd hij (hne_fg (-1) (-1))
        · rfl
        · exact absurd (hf hij) hm10
        · exact absurd hij (hne_fg (-1) 1)
        · exact absurd hij (hne_fg 0 (-1))
        · exact absurd (hf hij) hm10.symm
        · rfl
        · exact absurd hij (hne_fg 0 1)
        · exact absurd (hg hij) hm11.symm
        · exact absurd hij (hne_fg (-1) 1).symm
        · exact absurd hij (hne_fg 0 1).symm
        · rfl
      map_rel_iff' := by
        intro i j
        change H.Adj (toV i) (toV j) ↔ (cycleGraph 4).Adj i j
        have hn20 : ¬ H.Adj (g (-1)) (f 0) := fun h ↦ hn_f0_gm1 h.symm
        have hn31 : ¬ H.Adj (g 1) (f (-1)) := fun h ↦ hn_fm1_g1 h.symm
        have hcg : ∀ a b : Fin 4, (cycleGraph 4).Adj a b ↔ a - b = 1 ∨ b - a = 1 :=
          fun _ _ ↦ cycleGraph_adj
        fin_cases i <;> fin_cases j <;> rw [hcg] <;> dsimp [toV]
        · exact ⟨fun h ↦ (H.irrefl h).elim, fun h ↦ absurd h (by decide)⟩
        · exact iff_of_true hf_gm1.symm (by decide)
        · exact iff_of_false hn20 (by decide)
        · exact iff_of_true hg_adj (by decide)
        · exact iff_of_true hf_gm1 (by decide)
        · exact ⟨fun h ↦ (H.irrefl h).elim, fun h ↦ absurd h (by decide)⟩
        · exact iff_of_true hf_adj (by decide)
        · exact iff_of_false hn_fm1_g1 (by decide)
        · exact iff_of_false hn_f0_gm1 (by decide)
        · exact iff_of_true hf_adj.symm (by decide)
        · exact ⟨fun h ↦ (H.irrefl h).elim, fun h ↦ absurd h (by decide)⟩
        · exact iff_of_true hf_g1 (by decide)
        · exact iff_of_true hg_adj.symm (by decide)
        · exact iff_of_false hn31 (by decide)
        · exact iff_of_true hf_g1.symm (by decide)
        · exact ⟨fun h ↦ (H.irrefl h).elim, fun h ↦ absurd h (by decide)⟩ }
  exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hH 4 le_rfl).false emb

private lemma bipartite_cycle_simplicial_step {W : Type*} {H : SimpleGraph W}
    (hH : H.IsChordal) {k : ℕ} [NeZero k] (hk : 3 ≤ k) {f g : Fin k → W}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hfg : ∀ i j : Fin k, H.Adj (f i) (g j) ↔ j = i ∨ j = i + 1)
    (hsimp : (H.induce (Set.range f ∪ Set.range g)).IsSimplicial
      ⟨g 0, Or.inr ⟨0, rfl⟩⟩) :
    H.Adj (f (-1)) (f 0) ∧ (∀ j : Fin k, ¬ H.Adj (g 0) (g j)) ∧
      ¬ H.Adj (g (-1)) (g 1) := by
  let S : Set W := Set.range f ∪ Set.range g
  let x₀ : S := ⟨g 0, Or.inr ⟨0, rfl⟩⟩
  let a₀ : S := ⟨f (-1), Or.inl ⟨-1, rfl⟩⟩
  let b₀ : S := ⟨f 0, Or.inl ⟨0, rfl⟩⟩
  have hxa : (H.induce S).Adj x₀ a₀ :=
    ((hfg (-1) 0).mpr (Or.inr (neg_add_cancel 1).symm)).symm
  have hxb : (H.induce S).Adj x₀ b₀ := ((hfg 0 0).mpr (Or.inl rfl)).symm
  have hab_ne : a₀ ≠ b₀ :=
    fun h ↦ fin_neg_one_ne_zero hk (hf (congrArg Subtype.val h))
  have hf_adj : H.Adj (f (-1)) (f 0) := hsimp hxa hxb hab_ne
  have hg0_nadj : ∀ j : Fin k, ¬ H.Adj (g 0) (g j) := by
    intro j hadj
    by_cases hj0 : j = 0
    · subst hj0; exact H.irrefl hadj
    · let y₀ : S := ⟨g j, Or.inr ⟨j, rfl⟩⟩
      have hxy : (H.induce S).Adj x₀ y₀ := hadj
      have hya : a₀ ≠ y₀ :=
        fun h ↦ Set.disjoint_left.mp hdisj ⟨-1, rfl⟩ ⟨j, (congrArg Subtype.val h).symm⟩
      have hyb : b₀ ≠ y₀ :=
        fun h ↦ Set.disjoint_left.mp hdisj ⟨0, rfl⟩ ⟨j, (congrArg Subtype.val h).symm⟩
      have hadj_a : H.Adj (f (-1)) (g j) := hsimp hxa hxy hya
      have hadj_b : H.Adj (f 0) (g j) := hsimp hxb hxy hyb
      rcases (hfg (-1) j).mp hadj_a with hjm1 | hj0'
      · rcases (hfg 0 j).mp hadj_b with hj0'' | hj1
        · exact hj0 hj0''
        · rw [zero_add] at hj1
          exact fin_neg_one_ne_one hk (hjm1.symm.trans hj1)
      · rw [neg_add_cancel] at hj0'
        exact hj0 hj0'
  exact ⟨hf_adj, hg0_nadj, c4_forbid hH hk hf hg hdisj hfg hf_adj⟩

private lemma rot_bipartite_cycle {W : Type*} {H : SimpleGraph W}
    {k : ℕ} [NeZero k] {f g : Fin k → W}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hfg : ∀ i j : Fin k, H.Adj (f i) (g j) ↔ j = i ∨ j = i + 1)
    (r : Fin k) :
    Function.Injective (fun i ↦ f (i + r)) ∧
      Function.Injective (fun j ↦ g (j + r)) ∧
      Disjoint (Set.range (fun i ↦ f (i + r))) (Set.range (fun j ↦ g (j + r))) ∧
      (∀ i j : Fin k, H.Adj (f (i + r)) (g (j + r)) ↔ j = i ∨ j = i + 1) ∧
      Set.range (fun i ↦ f (i + r)) ∪ Set.range (fun j ↦ g (j + r)) =
        Set.range f ∪ Set.range g := by
  have hrf : Set.range (fun i ↦ f (i + r)) = Set.range f := by
    ext w
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + r, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i - r, by simpa using hi⟩⟩
  have hrg : Set.range (fun j ↦ g (j + r)) = Set.range g := by
    ext w
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j + r, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j - r, by simpa using hj⟩⟩
  refine ⟨fun _ _ h ↦ add_right_cancel (hf h), fun _ _ h ↦ add_right_cancel (hg h),
    by rwa [hrf, hrg], fun i j ↦ ?_, by rw [hrf, hrg]⟩
  rw [hfg]
  refine ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (add_right_cancel h')) (fun h' ↦ Or.inr ?_),
    fun h ↦ h.elim (fun h' ↦ Or.inl (congrArg (· + r) h'))
      (fun h' ↦ Or.inr (by rw [h']; abel))⟩
  exact eq_of_sub_eq_zero (by
    rw [show j - (i + 1) = (j + r) - (i + r + 1) by abel, h', sub_self])

private lemma swap_bipartite_cycle {W : Type*} {H : SimpleGraph W}
    {k : ℕ} [NeZero k] {f g : Fin k → W}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hfg : ∀ i j : Fin k, H.Adj (f i) (g j) ↔ j = i ∨ j = i + 1) :
    Function.Injective (fun i ↦ g (-i)) ∧
      Function.Injective (fun j ↦ f (-j)) ∧
      Disjoint (Set.range (fun i ↦ g (-i))) (Set.range (fun j ↦ f (-j))) ∧
      (∀ i j : Fin k, H.Adj (g (-i)) (f (-j)) ↔ j = i ∨ j = i + 1) ∧
      Set.range (fun i ↦ g (-i)) ∪ Set.range (fun j ↦ f (-j)) =
        Set.range f ∪ Set.range g := by
  have hrf : Set.range (fun i ↦ g (-i)) = Set.range g := by
    ext w
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨-i, by simpa using hi⟩⟩
  have hrg : Set.range (fun j ↦ f (-j)) = Set.range f := by
    ext w
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨-j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨-j, by simpa using hj⟩⟩
  refine ⟨fun _ _ h ↦ neg_inj.mp (hg h), fun _ _ h ↦ neg_inj.mp (hf h),
    by rwa [hrf, hrg, disjoint_comm], fun i j ↦ ?_, by rw [hrf, hrg, Set.union_comm]⟩
  rw [H.adj_comm, hfg]
  refine ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (neg_inj.mp h').symm) (fun h' ↦ Or.inr ?_),
    fun h ↦ h.elim (fun h' ↦ Or.inl (by rw [h'])) (fun h' ↦ Or.inr ?_)⟩
  · exact eq_of_sub_eq_zero (by
      rw [show j - (i + 1) = (-i) - (-j + 1) by abel, h', sub_self])
  · exact eq_of_sub_eq_zero (by
      rw [show (-i) - (-j + 1) = j - (i + 1) by abel, h', sub_self])

private lemma isSimplicial_induce_congr {W : Type*} {H : SimpleGraph W} {S S' : Set W}
    (hSS' : S = S') {x y : W} (hxy : x = y) {hx : x ∈ S} {hy : y ∈ S'}
    (hsimp : (H.induce S).IsSimplicial ⟨x, hx⟩) :
    (H.induce S').IsSimplicial ⟨y, hy⟩ := by
  subst hxy
  intro a ha b hb hab
  exact hsimp (x := ⟨a.1, hSS' ▸ a.2⟩) ha (y := ⟨b.1, hSS' ▸ b.2⟩) hb
    (fun heq ↦ hab (Subtype.ext (congrArg (Subtype.val : S → W) heq)))

private lemma exists_simplicial_g0_form {W : Type*} {H : SimpleGraph W} (hH : H.IsChordal)
    {k : ℕ} [NeZero k] {f g : Fin k → W}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hfg : ∀ i j : Fin k, H.Adj (f i) (g j) ↔ j = i ∨ j = i + 1) :
    ∃ f' g' : Fin k → W,
      Function.Injective f' ∧ Function.Injective g' ∧
      Disjoint (Set.range f') (Set.range g') ∧
      (∀ i j : Fin k, H.Adj (f' i) (g' j) ↔ j = i ∨ j = i + 1) ∧
      (H.induce (Set.range f' ∪ Set.range g')).IsSimplicial ⟨g' 0, Or.inr ⟨0, rfl⟩⟩ ∧
      (((∀ i₁ i₂ : Fin k, ¬ H.Adj (f' i₁) (f' i₂)) ∨
          (∀ j₁ j₂ : Fin k, ¬ H.Adj (g' j₁) (g' j₂))) →
        (∀ i₁ i₂ : Fin k, ¬ H.Adj (f i₁) (f i₂)) ∨
          (∀ j₁ j₂ : Fin k, ¬ H.Adj (g j₁) (g j₂))) := by
  let S : Set W := Set.range f ∪ Set.range g
  have hfin : S.Finite := (Set.finite_range f).union (Set.finite_range g)
  have : Finite S := hfin.to_subtype
  have : Nonempty S := ⟨⟨f 0, Or.inl ⟨0, rfl⟩⟩⟩
  obtain ⟨⟨x, hxS⟩, hsimp⟩ := (hH.induce S).exists_isSimplicial
  rcases hxS with ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩
  · obtain ⟨hf_r, hg_r, hdisj_r, hfg_r, hS_r⟩ := swap_bipartite_cycle hf hg hdisj hfg
    let f_r := fun i ↦ g (-i)
    let g_r := fun j ↦ f (-j)
    obtain ⟨hf', hg', hdisj', hfg', hS'⟩ :=
      rot_bipartite_cycle hf_r hg_r hdisj_r hfg_r (-i₀)
    refine ⟨_, _, hf', hg', hdisj', hfg',
      isSimplicial_induce_congr (hS'.trans hS_r).symm
        (show f i₀ = g_r (0 + -i₀) by simp [g_r]) hsimp,
      fun h ↦ h.symm.imp
        (fun h' j₁ j₂ hadj ↦ h' (-j₁ - -i₀) (-j₂ - -i₀) (by simpa [g_r] using hadj))
        (fun h' i₁ i₂ hadj ↦ h' (-i₁ - -i₀) (-i₂ - -i₀) (by simpa [f_r] using hadj))⟩
  · obtain ⟨hf', hg', hdisj', hfg', hS'⟩ := rot_bipartite_cycle hf hg hdisj hfg j₀
    refine ⟨_, _, hf', hg', hdisj', hfg',
      isSimplicial_induce_congr hS'.symm (show g j₀ = g (0 + j₀) by simp) hsimp,
      fun h ↦ h.imp
        (fun h' i₁ i₂ hadj ↦ h' (i₁ - j₀) (i₂ - j₀) (by simpa using hadj))
        (fun h' j₁ j₂ hadj ↦ h' (j₁ - j₀) (j₂ - j₀) (by simpa using hadj))⟩

private lemma reachable_bipartite_chain {W : Type*} {H : SimpleGraph W} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) {f g : Fin k → W}
    (hfg : ∀ i j : Fin k, H.Adj (f i) (g j) ↔ j = i ∨ j = i + 1)
    {S : Set W} (hf_mem : ∀ i : Fin k, i ≠ 0 → f i ∈ S)
    (hg_mem : ∀ j : Fin k, g j ∈ S) :
    (H.induce S).Reachable ⟨g 1, hg_mem 1⟩ ⟨g 0, hg_mem 0⟩ := by
  have h1_lt : 1 < k := by omega
  have h_chain : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm : m < k) →
      (H.induce S).Reachable ⟨g ⟨1, h1_lt⟩, hg_mem ⟨1, h1_lt⟩⟩
        ⟨f ⟨m, hm⟩, hf_mem ⟨m, hm⟩ (fin_mk_ne_zero hm1 hm)⟩ := by
    intro m hm1 hm_lt
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        exact Adj.reachable (((hfg ⟨1, h1_lt⟩ ⟨1, hm_lt⟩).mpr (Or.inl rfl)).symm)
      · have hm1' : 1 ≤ m := by omega
        have hm_lt' : m < k := by omega
        have hm_ne : (⟨m, hm_lt'⟩ : Fin k) ≠ 0 := fin_mk_ne_zero hm1' hm_lt'
        have hm1_ne : (⟨m + 1, hm_lt⟩ : Fin k) ≠ 0 := fin_mk_ne_zero hm1 hm_lt
        have hsucc : (⟨m, hm_lt'⟩ : Fin k) + 1 = ⟨m + 1, hm_lt⟩ := by
          ext
          rw [Fin.val_add, fin_val_one hk]
          exact Nat.mod_eq_of_lt hm_lt
        have step1 : (H.induce S).Reachable
            ⟨f ⟨m, hm_lt'⟩, hf_mem ⟨m, hm_lt'⟩ hm_ne⟩
            ⟨g ⟨m + 1, hm_lt⟩, hg_mem ⟨m + 1, hm_lt⟩⟩ :=
          Adj.reachable ((hfg _ _).mpr (Or.inr hsucc.symm))
        have step2 : (H.induce S).Reachable
            ⟨g ⟨m + 1, hm_lt⟩, hg_mem ⟨m + 1, hm_lt⟩⟩
            ⟨f ⟨m + 1, hm_lt⟩, hf_mem ⟨m + 1, hm_lt⟩ hm1_ne⟩ :=
          Adj.reachable (((hfg _ _).mpr (Or.inl rfl)).symm)
        exact ((ih hm1' hm_lt').trans step1).trans step2
  have hk1_lt : k - 1 < k := by omega
  have hk1_ge : 1 ≤ k - 1 := by omega
  have h1_eq : (⟨1, h1_lt⟩ : Fin k) = 1 := Fin.ext (fin_val_one hk).symm
  have hm1_eq : (⟨k - 1, hk1_lt⟩ : Fin k) = -1 := Fin.ext (fin_val_neg_one hk).symm
  have hmid := h_chain (k - 1) hk1_ge hk1_lt
  have hadj_last : H.Adj (f ⟨k - 1, hk1_lt⟩) (g 0) :=
    hm1_eq.symm ▸ (hfg (-1) 0).mpr (Or.inr (neg_add_cancel 1).symm)
  have hlast : (H.induce S).Reachable
      ⟨f ⟨k - 1, hk1_lt⟩, hf_mem ⟨k - 1, hk1_lt⟩ (fin_mk_ne_zero hk1_ge hk1_lt)⟩
      ⟨g 0, hg_mem 0⟩ :=
    Adj.reachable hadj_last
  have hr := hmid.trans hlast
  simpa only [h1_eq] using hr

private lemma bipartite_cycle_indep_or_indep_aux :
    ∀ d : ℕ, ∀ {W : Type*} {H : SimpleGraph W}, H.IsChordal →
      ∀ (f g : Fin (d + 3) → W), Function.Injective f → Function.Injective g →
        Disjoint (Set.range f) (Set.range g) →
        (∀ i j : Fin (d + 3), H.Adj (f i) (g j) ↔ j = i ∨ j = i + 1) →
        (∀ i₁ i₂ : Fin (d + 3), ¬ H.Adj (f i₁) (f i₂)) ∨
          (∀ j₁ j₂ : Fin (d + 3), ¬ H.Adj (g j₁) (g j₂))
  | 0, W, H, hH, f, g, hf, hg, hdisj, hfg => by
    obtain ⟨f', g', hf', hg', hdisj', hfg', hsimp, hback⟩ :=
      exists_simplicial_g0_form hH hf hg hdisj hfg
    obtain ⟨_, hg'0, hg'_m1_1⟩ :=
      bipartite_cycle_simplicial_step hH le_rfl hf' hg' hdisj' hfg' hsimp
    refine hback (Or.inr fun j₁ j₂ hadj ↦ ?_)
    fin_cases j₁ <;> fin_cases j₂
    · exact H.irrefl hadj
    · exact hg'0 1 hadj
    · exact hg'0 2 hadj
    · exact hg'0 1 hadj.symm
    · exact H.irrefl hadj
    · exact hg'_m1_1 hadj.symm
    · exact hg'0 2 hadj.symm
    · exact hg'_m1_1 hadj
    · exact H.irrefl hadj
  | d + 1, W, H, hH, f, g, hf, hg, hdisj, hfg => by
    obtain ⟨f', g', hf', hg', hdisj', hfg', hsimp, hback⟩ :=
      exists_simplicial_g0_form hH hf hg hdisj hfg
    obtain ⟨hf'_adj, hg'0, hg'_m1_1⟩ :=
      bipartite_cycle_simplicial_step hH (by omega) hf' hg' hdisj' hfg' hsimp
    refine hback ?_
    let H₁ := H.deleteVertex (g' 0)
    have hH₁ : H₁.IsChordal := by
      rw [show H₁ = H.induce {v | v ≠ g' 0} from SimpleGraph.deleteVertex_def H (g' 0)]
      exact hH.induce _
    have hf'_ne_g0 : ∀ i : Fin (d + 4), f' i ≠ g' 0 :=
      fun i heq ↦ Set.disjoint_left.mp hdisj' ⟨i, rfl⟩ ⟨0, heq.symm⟩
    have hg'_ne_f0 : ∀ j : Fin (d + 4), g' j ≠ f' 0 :=
      fun j heq ↦ Set.disjoint_left.mp hdisj' ⟨0, rfl⟩ ⟨j, heq⟩
    have hg'_ne_fm1 : ∀ j : Fin (d + 4), g' j ≠ f' (-1) :=
      fun j heq ↦ Set.disjoint_left.mp hdisj' ⟨-1, rfl⟩ ⟨j, heq⟩
    let a : {x : W // x ≠ g' 0} := ⟨f' (-1), hf'_ne_g0 (-1)⟩
    let b : {x : W // x ≠ g' 0} := ⟨f' 0, hf'_ne_g0 0⟩
    have hab : H₁.Adj a b := (SimpleGraph.deleteVertex_adj H (g' 0) a b).mpr hf'_adj
    let H₂ := contractEdgeGraph H₁ a b
    have hH₂ : H₂.IsChordal := isChordal_contractEdgeGraph hH₁ hab
    let f'' : Fin (d + 3) → {y : {x : W // x ≠ g' 0} // y ≠ b} := fun r ↦
      if hr : r = 0 then ⟨a, hab.ne⟩
      else ⟨⟨f' (liftSucc r), hf'_ne_g0 (liftSucc r)⟩,
        fun h ↦ liftSucc_ne_zero hr (hf' (congrArg Subtype.val h))⟩
    let g'' : Fin (d + 3) → {y : {x : W // x ≠ g' 0} // y ≠ b} := fun s ↦
      if hs : s = 0 then
        ⟨⟨g' (-1), hg'.ne (fin_neg_one_ne_zero (by omega))⟩,
          fun h ↦ hg'_ne_f0 (-1) (congrArg Subtype.val h)⟩
      else
        ⟨⟨g' (liftSucc s), hg'.ne (liftSucc_ne_zero hs)⟩,
          fun h ↦ hg'_ne_f0 (liftSucc s) (congrArg Subtype.val h)⟩
    have hf''_val : ∀ r : Fin (d + 3),
        (f'' r).1.1 = if r = 0 then f' (-1) else f' (liftSucc r) := by
      intro r; by_cases hr : r = 0 <;> simp [f'', hr, a]
    have hg''_val : ∀ s : Fin (d + 3),
        (g'' s).1.1 = if s = 0 then g' (-1) else g' (liftSucc s) := by
      intro s; by_cases hs : s = 0 <;> simp [g'', hs]
    have hf''_inj : Function.Injective f'' := by
      intro r₁ r₂ heq
      have hv := congrArg (fun y ↦ y.1.1) heq
      rw [hf''_val, hf''_val] at hv
      by_cases h1 : r₁ = 0 <;> by_cases h2 : r₂ = 0
      · exact h1.trans h2.symm
      · simp only [h1, ↓reduceIte, h2] at hv
        exact absurd (hf' hv).symm (liftSucc_ne_neg_one r₂)
      · simp only [h1, ↓reduceIte, h2] at hv
        exact absurd (hf' hv) (liftSucc_ne_neg_one r₁)
      · simp only [h1, ↓reduceIte, h2] at hv
        exact liftSucc_inj (hf' hv)
    have hg''_inj : Function.Injective g'' := by
      intro s₁ s₂ heq
      have hv := congrArg (fun y ↦ y.1.1) heq
      rw [hg''_val, hg''_val] at hv
      by_cases h1 : s₁ = 0 <;> by_cases h2 : s₂ = 0
      · exact h1.trans h2.symm
      · simp only [h1, ↓reduceIte, h2] at hv
        exact absurd (hg' hv).symm (liftSucc_ne_neg_one s₂)
      · simp only [h1, ↓reduceIte, h2] at hv
        exact absurd (hg' hv) (liftSucc_ne_neg_one s₁)
      · simp only [h1, ↓reduceIte, h2] at hv
        exact liftSucc_inj (hg' hv)
    have hdisj'' : Disjoint (Set.range f'') (Set.range g'') := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, rfl⟩ ⟨s, hs⟩
      have hv := congrArg (fun y ↦ y.1.1) hs
      rw [hf''_val, hg''_val] at hv
      by_cases hr : r = 0 <;> by_cases hs' : s = 0 <;> simp only [hr, hs', ↓reduceIte] at hv
      · exact Set.disjoint_left.mp hdisj' ⟨-1, rfl⟩ ⟨-1, hv⟩
      · exact Set.disjoint_left.mp hdisj' ⟨-1, rfl⟩ ⟨liftSucc s, hv⟩
      · exact Set.disjoint_left.mp hdisj' ⟨liftSucc r, rfl⟩ ⟨-1, hv⟩
      · exact Set.disjoint_left.mp hdisj' ⟨liftSucc r, rfl⟩ ⟨liftSucc s, hv⟩
    have hf''_ne_zero : ∀ {r : Fin (d + 3)}, r ≠ 0 → (f'' r).1.1 = f' (liftSucc r) := by
      intro r hr; simp [f'', hr]
    have hg''_zero : (g'' 0).1.1 = g' (-1) := by simp [g'']
    have hg''_ne_zero : ∀ {s : Fin (d + 3)}, s ≠ 0 → (g'' s).1.1 = g' (liftSucc s) := by
      intro s hs; simp [g'', hs]
    have hf''_ne_a : ∀ {r : Fin (d + 3)}, r ≠ 0 → (f'' r).1 ≠ a := by
      intro r hr heq
      have hv := congrArg Subtype.val heq
      rw [hf''_ne_zero hr] at hv
      exact liftSucc_ne_neg_one r (hf' hv)
    have hg''_ne_a : ∀ s : Fin (d + 3), (g'' s).1 ≠ a := by
      intro s heq
      have hv := congrArg Subtype.val heq
      rw [hg''_val] at hv
      by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte] at hv
      · exact hg'_ne_fm1 (-1) hv
      · exact hg'_ne_fm1 (liftSucc s) hv
    have hH2_adj_ne_a :
        ∀ {y₁ y₂ : {y : {x : W // x ≠ g' 0} // y ≠ b}}, y₁.1 ≠ a → y₂.1 ≠ a →
          (H₂.Adj y₁ y₂ ↔ H.Adj y₁.1.1 y₂.1.1) := by
      intro y₁ y₂ hy₁ hy₂
      rw [contractEdgeGraph_adj, SimpleGraph.deleteVertex_adj]
      refine ⟨?_, fun h ↦ ⟨fun heq ↦ h.ne (by rw [heq]), Or.inl h⟩⟩
      rintro ⟨_, h | ⟨ha, _⟩ | ⟨ha, _⟩⟩
      exacts [h, absurd ha hy₁, absurd ha hy₂]
    have hH2_adj_a :
        ∀ {y₂ : {y : {x : W // x ≠ g' 0} // y ≠ b}}, y₂.1 ≠ a →
          (H₂.Adj ⟨a, hab.ne⟩ y₂ ↔ H.Adj (f' (-1)) y₂.1.1 ∨ H.Adj (f' 0) y₂.1.1) := by
      intro y₂ hy₂
      rw [contractEdgeGraph_adj, SimpleGraph.deleteVertex_adj, SimpleGraph.deleteVertex_adj,
        SimpleGraph.deleteVertex_adj]
      refine ⟨?_, fun h ↦ ⟨fun heq ↦ hy₂ (congrArg Subtype.val heq).symm, ?_⟩⟩
      · rintro ⟨_, h | ⟨_, h⟩ | ⟨ha, _⟩⟩
        exacts [Or.inl h, Or.inr h, absurd ha hy₂]
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
    have hfg'' : ∀ i j : Fin (d + 3), H₂.Adj (f'' i) (g'' j) ↔ j = i ∨ j = i + 1 := by
      intro i j
      by_cases hi : i = 0
      · subst hi
        have hf0 : f'' 0 = ⟨a, hab.ne⟩ := by simp [f'']
        rw [hf0, hH2_adj_a (hg''_ne_a j)]
        by_cases hj : j = 0
        · subst hj
          rw [hg''_zero]
          have h1 : H.Adj (f' (-1)) (g' (-1)) := (hfg' (-1) (-1)).mpr (Or.inl rfl)
          simp [h1]
        · rw [hg''_ne_zero hj, hfg', hfg', neg_add_cancel, zero_add]
          have hne0 := liftSucc_ne_zero hj
          have hnem1 := liftSucc_ne_neg_one j
          simp only [hnem1, hne0, or_self, false_or, liftSucc_eq_one_iff]
          tauto
      · rw [hH2_adj_ne_a (hf''_ne_a hi) (hg''_ne_a j), hf''_ne_zero hi]
        by_cases hj : j = 0
        · subst hj
          rw [hg''_zero, hfg']
          have hnem1 := (liftSucc_ne_neg_one i).symm
          simp only [hnem1, false_or, eq_comm (a := (-1 : Fin (d + 4))),
            liftSucc_add_one_eq_neg_one_iff]
          tauto
        · rw [hg''_ne_zero hj, hfg', liftSucc_inj.eq_iff, liftSucc_eq_add_one_iff hj]
    rcases bipartite_cycle_indep_or_indep_aux d hH₂ f'' g'' hf''_inj hg''_inj hdisj'' hfg'' with
      hf''_ind | hg''_ind
    · exfalso
      let S₂ : Set {y : {x : W // x ≠ g' 0} // y ≠ b} :=
        (f'' '' {i : Fin (d + 3) | i ≠ 0}) ∪ Set.range g''
      have hx_notS : f'' 0 ∉ S₂ := by
        rintro (⟨i, hi, heq⟩ | ⟨j, heq⟩)
        · exact hi (hf''_inj heq)
        · exact Set.disjoint_left.mp hdisj'' ⟨0, rfl⟩ ⟨j, heq⟩
      have hadj_u : H₂.Adj (f'' 0) (g'' 1) := (hfg'' 0 1).mpr (Or.inr (zero_add 1).symm)
      have hadj_v : H₂.Adj (f'' 0) (g'' 0) := (hfg'' 0 0).mpr (Or.inl rfl)
      have huv_ne : g'' 1 ≠ g'' 0 := hg''_inj.ne (fin_one_ne_zero (by omega))
      have huv_nadj : ¬ H₂.Adj (g'' 1) (g'' 0) := by
        rw [hH2_adj_ne_a (hg''_ne_a 1) (hg''_ne_a 0),
          hg''_ne_zero (fin_one_ne_zero (by omega)), hg''_zero]
        have hls1 : liftSucc (1 : Fin (d + 3)) = 1 := liftSucc_eq_one_iff.mpr rfl
        rw [hls1]
        exact fun h ↦ hg'_m1_1 h.symm
      have honly : ∀ z ∈ S₂, H₂.Adj (f'' 0) z → z = g'' 1 ∨ z = g'' 0 := by
        rintro z (⟨i, _, rfl⟩ | ⟨j, rfl⟩) hadj
        · exact (hf''_ind 0 i hadj).elim
        · rcases (hfg'' 0 j).mp hadj with rfl | hj1
          · exact Or.inr rfl
          · exact Or.inl (by rw [hj1, zero_add])
      have hreach : (H₂.induce S₂).Reachable
          ⟨g'' 1, Or.inr ⟨1, rfl⟩⟩ ⟨g'' 0, Or.inr ⟨0, rfl⟩⟩ :=
        reachable_bipartite_chain (by omega) hfg''
          (fun i hi ↦ Or.inl ⟨i, hi, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩)
      exact shortest_chordless_cycle_of_two_nbrs hH₂ hx_notS hadj_u hadj_v huv_ne huv_nadj
        honly hreach
    · refine Or.inr fun j₁ j₂ hadj ↦ ?_
      have hg'_in_g'' : ∀ j : Fin (d + 4), j ≠ 0 → ∃ s : Fin (d + 3), (g'' s).1.1 = g' j := by
        intro j hj0
        by_cases hjm1 : j = -1
        · subst hjm1; exact ⟨0, hg''_zero⟩
        · have hj_val0 : j.val ≠ 0 := Fin.val_ne_of_ne hj0
          have hneg_val : (-1 : Fin (d + 4)).val = d + 3 := fin_val_neg_one (by omega)
          have hj_lt : j.val < d + 3 := by
            have := j.isLt
            have hne : j.val ≠ d + 3 := fun heq ↦ hjm1 (Fin.ext (heq.trans hneg_val.symm))
            omega
          let s : Fin (d + 3) := ⟨j.val, hj_lt⟩
          have hs0 : s ≠ 0 := Fin.ne_of_val_ne (by simp [s, hj_val0])
          exact ⟨s, by rw [hg''_ne_zero hs0]; rfl⟩
      by_cases hj₁ : j₁ = 0
      · subst hj₁; exact hg'0 j₂ hadj
      · by_cases hj₂ : j₂ = 0
        · subst hj₂; exact hg'0 j₁ hadj.symm
        · obtain ⟨s₁, hs₁⟩ := hg'_in_g'' j₁ hj₁
          obtain ⟨s₂, hs₂⟩ := hg'_in_g'' j₂ hj₂
          refine hg''_ind s₁ s₂ ?_
          rw [hH2_adj_ne_a (hg''_ne_a s₁) (hg''_ne_a s₂), hs₁, hs₂]
          exact hadj

/-- In a chordal graph `G`, if injective disjoint vertex families `f, g : Fin k → V` (`3 ≤ k`)
satisfy `G.Adj (f i) (g j) ↔ j = i ∨ j = i + 1`, then at least one of `f` or `g` is an
independent set in `G`. -/
theorem bipartite_cycle_indep_or_indep {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) {f g : Fin k → V}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hfg : ∀ i j : Fin k, G.Adj (f i) (g j) ↔ j = i ∨ j = i + 1) :
    (∀ i₁ i₂ : Fin k, ¬ G.Adj (f i₁) (f i₂)) ∨
      (∀ j₁ j₂ : Fin k, ¬ G.Adj (g j₁) (g j₂)) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  exact bipartite_cycle_indep_or_indep_aux d hG f g hf hg hdisj hfg

end ChordalBalanced

/-! ### 2. Induced Suns, Odd-Cycle Submatrices, and Balancedness -/

section SunAndBalanced

private lemma reachable_sun_chain {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) {f g : Fin k → V}
    (hfg : ∀ i j : Fin k, G.Adj (f i) (g j) ↔ j = i ∨ j = i + 1)
    {S : Set V} (hf_mem : ∀ i : Fin k, f i ∈ S)
    (hg_mem : ∀ j : Fin k, j ≠ 1 → g j ∈ S) :
    (G.induce S).Reachable ⟨f 0, hf_mem 0⟩ ⟨f 1, hf_mem 1⟩ := by
  have h1_lt : 1 < k := by omega
  have h_chain : ∀ m : ℕ, 1 ≤ m → (hm : m < k) →
      (G.induce S).Reachable ⟨f ⟨1, h1_lt⟩, hf_mem ⟨1, h1_lt⟩⟩
        ⟨f ⟨m, hm⟩, hf_mem ⟨m, hm⟩⟩ := by
    intro m hm1 hm_lt
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact Reachable.refl _
      · have hm_lt' : m < k := by omega
        have hm1_ne1 : (⟨m + 1, hm_lt⟩ : Fin k) ≠ 1 := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [fin_val_one hk] at hv
          dsimp at hv
          omega
        have hsucc : (⟨m, hm_lt'⟩ : Fin k) + 1 = ⟨m + 1, hm_lt⟩ := by
          ext
          rw [Fin.val_add, fin_val_one hk]
          exact Nat.mod_eq_of_lt hm_lt
        have step1 : (G.induce S).Reachable
            ⟨f ⟨m, hm_lt'⟩, hf_mem ⟨m, hm_lt'⟩⟩
            ⟨g ⟨m + 1, hm_lt⟩, hg_mem ⟨m + 1, hm_lt⟩ hm1_ne1⟩ :=
          Adj.reachable ((hfg _ _).mpr (Or.inr hsucc.symm))
        have step2 : (G.induce S).Reachable
            ⟨g ⟨m + 1, hm_lt⟩, hg_mem ⟨m + 1, hm_lt⟩ hm1_ne1⟩
            ⟨f ⟨m + 1, hm_lt⟩, hf_mem ⟨m + 1, hm_lt⟩⟩ :=
          Adj.reachable (((hfg _ _).mpr (Or.inl rfl)).symm)
        exact ((ih (by omega) hm_lt').trans step1).trans step2
  have hk1_lt : k - 1 < k := by omega
  have h1_eq : (⟨1, h1_lt⟩ : Fin k) = 1 := Fin.ext (fin_val_one hk).symm
  have hm1_eq : (⟨k - 1, hk1_lt⟩ : Fin k) = -1 := Fin.ext (fin_val_neg_one hk).symm
  have hmid := h_chain (k - 1) (by omega) hk1_lt
  rw [h1_eq, hm1_eq] at hmid
  have h0_ne1 : (0 : Fin k) ≠ 1 := (fin_one_ne_zero hk).symm
  have step_m1_g0 : (G.induce S).Reachable
      ⟨f (-1), hf_mem (-1)⟩ ⟨g 0, hg_mem 0 h0_ne1⟩ :=
    Adj.reachable ((hfg (-1) 0).mpr (Or.inr (neg_add_cancel 1).symm))
  have step_g0_f0 : (G.induce S).Reachable
      ⟨g 0, hg_mem 0 h0_ne1⟩ ⟨f 0, hf_mem 0⟩ :=
    Adj.reachable (((hfg 0 0).mpr (Or.inl rfl)).symm)
  exact ((hmid.trans step_m1_g0).trans step_g0_f0).symm

/-- If `f, g : Fin k → V` (`3 ≤ k`) form a chordal bipartite-cycle configuration and `g` is an
independent set, then `Set.range f ∪ Set.range g` induces a $k$-sun in `G`. -/
theorem isSun_of_bipartite_cycle_g_indep {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) {f g : Fin k → V}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hfg : ∀ i j : Fin k, G.Adj (f i) (g j) ↔ j = i ∨ j = i + 1)
    (hg_ind : ∀ j₁ j₂ : Fin k, ¬ G.Adj (g j₁) (g j₂)) :
    IsSun (G.induce (Set.range f ∪ Set.range g)) k := by
  have hf_cycle : ∀ i : Fin k, G.Adj (f i) (f (i + 1)) := by
    intro i
    by_contra hnadj
    obtain ⟨hf', hg', hdisj', hfg', _⟩ := rot_bipartite_cycle hf hg hdisj hfg i
    let f' : Fin k → V := fun r ↦ f (r + i)
    let g' : Fin k → V := fun s ↦ g (s + i)
    have hf'0 : f' 0 = f i := by simp [f']
    have hf'1 : f' 1 = f (i + 1) := by simp [f', add_comm 1 i]
    have hnadj' : ¬ G.Adj (f' 0) (f' 1) := by rwa [hf'0, hf'1]
    let S' : Set V := Set.range f' ∪ (g' '' {j : Fin k | j ≠ 1})
    have hx_notS : g' 1 ∉ S' := by
      rintro (⟨r, heq⟩ | ⟨j, hj, heq⟩)
      · exact Set.disjoint_left.mp hdisj' ⟨r, heq⟩ ⟨1, rfl⟩
      · exact hj (hg' heq)
    have hxu : G.Adj (g' 1) (f' 0) := ((hfg' 0 1).mpr (Or.inr (zero_add 1).symm)).symm
    have hxv : G.Adj (g' 1) (f' 1) := ((hfg' 1 1).mpr (Or.inl rfl)).symm
    have huv_ne : f' 0 ≠ f' 1 := hf'.ne (fin_one_ne_zero hk).symm
    have honly : ∀ z ∈ S', G.Adj (g' 1) z → z = f' 0 ∨ z = f' 1 := by
      rintro z (⟨r, rfl⟩ | ⟨j, _, rfl⟩) hadj
      · rcases (hfg' r 1).mp hadj.symm with h1 | h1
        · exact Or.inr (congrArg f' h1.symm)
        · exact Or.inl (congrArg f' (add_right_cancel
            (show r + 1 = 0 + 1 by rw [← h1, zero_add])))
      · exact (hg_ind (1 + i) (j + i) hadj).elim
    have hreach : (G.induce S').Reachable
        ⟨f' 0, Or.inl ⟨0, rfl⟩⟩ ⟨f' 1, Or.inl ⟨1, rfl⟩⟩ :=
      reachable_sun_chain hk hfg' (fun r ↦ Or.inl ⟨r, rfl⟩) (fun j hj ↦ Or.inr ⟨j, hj, rfl⟩)
    exact shortest_chordless_cycle_of_two_nbrs hG hx_notS hxu hxv huv_ne hnadj' honly hreach
  let S : Set V := Set.range f ∪ Set.range g
  let vH : Fin k → S := fun i ↦ ⟨f i, Or.inl ⟨i, rfl⟩⟩
  let uH : Fin k → S := fun i ↦ ⟨g (i + 1), Or.inr ⟨i + 1, rfl⟩⟩
  refine (isSun_iff _ _).mpr ⟨hk, vH, uH, ⟨?_, ?_⟩, fun i ↦ hf_cycle i, fun i w ↦ ?_⟩
  · rintro (i | i) (j | j) heq
    · exact congrArg Sum.inl (hf (congrArg Subtype.val heq))
    · exact absurd ⟨j + 1, (congrArg Subtype.val heq).symm⟩
        (Set.disjoint_left.mp hdisj ⟨i, rfl⟩)
    · exact absurd ⟨i + 1, congrArg Subtype.val heq⟩
        (Set.disjoint_left.mp hdisj ⟨j, rfl⟩)
    · exact congrArg Sum.inr (add_right_cancel (hg (congrArg Subtype.val heq)))
  · rintro ⟨w, ⟨i, rfl⟩ | ⟨j, rfl⟩⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (j - 1), Subtype.ext (by simp [uH])⟩
  · rcases w with ⟨w, ⟨r, rfl⟩ | ⟨s, rfl⟩⟩
    · simp only [induce_adj, Subtype.ext_iff, vH, uH]
      rw [G.adj_comm, hfg, hf.eq_iff, hf.eq_iff]
      refine ⟨fun h ↦ h.elim (fun hr ↦ Or.inr hr.symm)
          (fun hr ↦ Or.inl (add_right_cancel hr).symm),
        fun h ↦ h.elim (fun hr ↦ Or.inr (by rw [hr])) (fun hr ↦ Or.inl hr.symm)⟩
    · simp only [induce_adj, Subtype.ext_iff, vH, uH]
      refine ⟨fun h ↦ (hg_ind (i + 1) s h).elim, fun h ↦ ?_⟩
      rcases h with h | h
      · exact absurd ⟨s, h⟩ (Set.disjoint_left.mp hdisj ⟨i, rfl⟩)
      · exact absurd ⟨s, h⟩ (Set.disjoint_left.mp hdisj ⟨i + 1, rfl⟩)

/-- Every odd-cycle submatrix of `closedNeighborMatrix G` in a chordal graph `G` yields an
induced $k$-sun in `G`. -/
theorem hasInducedSun_of_isOddCycleSubmatrix_closedNeighborMatrix {V : Type*}
    {G : SimpleGraph V} (hG : G.IsChordal) {k : ℕ} {f g : Fin k → V}
    (hC : (closedNeighborMatrix G).IsOddCycleSubmatrix k f g) :
    HasInducedSun G k := by
  have hk : 3 ≤ k := hC.2.1
  let _ : NeZero k := ⟨by omega⟩
  have hdisj : Disjoint (Set.range f) (Set.range g) :=
    disjoint_range_of_isOddCycleSubmatrix_closedNeighborMatrix hG hk hC
  rw [Matrix.isOddCycleSubmatrix_iff_add_one] at hC
  rcases hC with ⟨_, _, hf, hg, hent⟩
  have hfg : ∀ i j : Fin k, G.Adj (f i) (g j) ↔ j = i ∨ j = i + 1 := by
    intro i j
    have hmem : g j ∈ G.closedNeighborSet (f i) ↔ j = i ∨ j = i + 1 := by
      rw [← closedNeighborMatrix_apply_eq_one_iff G, hent i j]
      split_ifs with h <;> simp [h]
    rw [← hmem, G.mem_closedNeighborSet]
    have hne : g j ≠ f i := fun heq ↦ Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, heq⟩
    exact ⟨Or.inr, fun h ↦ h.resolve_left hne⟩
  rcases bipartite_cycle_indep_or_indep hG hk hf hg hdisj hfg with hf_ind | hg_ind
  · obtain ⟨hf', hg', hdisj', hfg', _⟩ := swap_bipartite_cycle hf hg hdisj hfg
    exact (hasInducedSun_iff _ _).mpr
      ⟨_, isSun_of_bipartite_cycle_g_indep hG hk hf' hg' hdisj' hfg'
        fun j₁ j₂ ↦ hf_ind (-j₁) (-j₂)⟩
  · exact (hasInducedSun_iff _ _).mpr
      ⟨_, isSun_of_bipartite_cycle_g_indep hG hk hf hg hdisj hfg hg_ind⟩

/-- Every odd sun-free chordal graph has a balanced closed-neighborhood matrix. -/
theorem isBalanced_closedNeighborMatrix_of_isOddSunFree {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) (hsun : IsOddSunFree G) :
    (closedNeighborMatrix G).IsBalanced :=
  Matrix.isBalanced_iff.mpr ⟨isZeroOne_closedNeighborMatrix G, fun k _ _ hC ↦
    hsun k hC.1 (hasInducedSun_of_isOddCycleSubmatrix_closedNeighborMatrix hG hC)⟩

end SunAndBalanced

end Papers.arxiv_2305_03540
