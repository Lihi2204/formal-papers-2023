module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Papers.arxiv_2305_12772.RankTwoBipartite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shortest Odd-Cycle Neighbourhood Bounds in `G₃[X]` for `r = 2`

Cycle-neighbourhood subclaims and shared finite-set/cycle helpers for the first half of
Lemma  in Section 2.3 (`r = 2`) of `arXiv:2305.12772`, proved
under standard Lean axioms:

1. **Disjoint-neighbourhood & cycle helpers**: `sum_three_disjoint_le`, `sum_four_disjoint_le`,
   `sum_three_deg_le_card_r`, `zmodFiveCast`, `zmodFiveCast_props`, `sum_degree_ge_card_mul`,
   `oddGirth_cycle_props_two`, `card_inter_image_cycle_eq_filter`, and
   `gallai_cycle_zero_add_one_bounds`.
2. **Cycle neighbourhood bounds in `G₃[X]` (`X = (G 0 ⊓ G 1).support`)**:
   - :
     `card_cycle_neighbors_one_le_two_of_minDegree_ge_quarter_two` ($\le 2$ colour-`2` neighbours
     and no cyclically adjacent pair when $\delta(G_3) \ge |V|/4$).
   - :
     `card_cycle_neighbors_one_le_four_of_seven_le_two` ($\le 4$ colour-`2` neighbours when
     $|C| \ge 7$).
   - :
     `card_cycle_neighbors_zero_add_one_le_two` (at most $|C|$ edges in colours `1, 2` total,
     strictly fewer if sending a colour-`2` edge).

## Main declarations

* `Papers.arxiv_2305_12772.sum_three_disjoint_le`
* `Papers.arxiv_2305_12772.sum_four_disjoint_le`
* `Papers.arxiv_2305_12772.sum_three_deg_le_card_r`
* `Papers.arxiv_2305_12772.zmodFiveCast`,
  `Papers.arxiv_2305_12772.zmodFiveCast_props`
* `Papers.arxiv_2305_12772.sum_degree_ge_card_mul`
* `Papers.arxiv_2305_12772.oddGirth_cycle_props_two`
* `Papers.arxiv_2305_12772.card_inter_image_cycle_eq_filter`
* `Papers.arxiv_2305_12772.gallai_cycle_zero_add_one_bounds`
* `Papers.arxiv_2305_12772.card_cycle_neighbors_one_le_two_of_minDegree_ge_quarter_two`
* `Papers.arxiv_2305_12772.card_cycle_neighbors_one_le_four_of_seven_le_two`
* `Papers.arxiv_2305_12772.card_cycle_neighbors_zero_add_one_le_two`

## Source correspondence

* `main.tex` (`arXiv:2305.12772`, Section 2.3, lines 970–1035):
  - Claim :
    `card_cycle_neighbors_one_le_two_of_minDegree_ge_quarter_two`.
  - Claim :
    `card_cycle_neighbors_one_le_four_of_seven_le_two`.
  - Claim :
    `card_cycle_neighbors_zero_add_one_le_two`.
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

universe u

/-! ### 1. Disjointness, Counting, and Cycle-Indexing Helpers -/

/-- Three pairwise disjoint finsets have total cardinality at most `Fintype.card V`. -/
lemma sum_three_disjoint_le {V : Type u} [Fintype V] {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    #A + #B + #C ≤ Fintype.card V := by
  classical
  have hle := Finset.card_le_univ ((A ∪ B) ∪ C)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB] at hle
  exact hle

/-- Four pairwise disjoint finsets have total cardinality at most `Fintype.card V`. -/
lemma sum_four_disjoint_le {V : Type u} [Fintype V] {A B C D : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    #A + #B + #C + #D ≤ Fintype.card V := by
  classical
  have hle := Finset.card_le_univ ((A ∪ B) ∪ (C ∪ D))
  have hd : Disjoint (A ∪ B) (C ∪ D) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hAC, hAD⟩,
        Finset.disjoint_union_right.mpr ⟨hBC, hBD⟩⟩
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hAB,
    Finset.card_union_of_disjoint hCD] at hle
  omega

/-- Three pairwise disjoint neighbourhoods of `x, y, z` in `G₁, G₂, G₃` imply
`(G₁.minDegree : ℝ) + G₂.minDegree + G₃.minDegree ≤ Fintype.card V`. -/
lemma sum_three_deg_le_card_r {V : Type u} [Fintype V]
    {G₁ G₂ G₃ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel G₃.Adj] {x y z : V}
    (h12 : Disjoint (G₁.neighborFinset x) (G₂.neighborFinset y))
    (h13 : Disjoint (G₁.neighborFinset x) (G₃.neighborFinset z))
    (h23 : Disjoint (G₂.neighborFinset y) (G₃.neighborFinset z)) :
    (G₁.minDegree : ℝ) + G₂.minDegree + G₃.minDegree ≤ Fintype.card V := by
  have hle := sum_three_disjoint_le h12 h13 h23
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
  exact_mod_cast le_trans (Nat.add_le_add (Nat.add_le_add (G₁.minDegree_le_degree x)
    (G₂.minDegree_le_degree y)) (G₃.minDegree_le_degree z)) hle

/-- Canonical cast from `ZMod 5` into `ZMod m` via `ZMod.val`. -/
def zmodFiveCast {m : ℕ} : ZMod 5 → ZMod m := fun i ↦ (i.val : ZMod m)

/-- Definitional equation for `zmodFiveCast`. -/
lemma zmodFiveCast_def {m : ℕ} : zmodFiveCast (m := m) = fun i ↦ (i.val : ZMod m) := by rfl

/-- Evaluation equation for `zmodFiveCast`. -/
@[simp]
lemma zmodFiveCast_apply {m : ℕ} (i : ZMod 5) :
    zmodFiveCast (m := m) i = (i.val : ZMod m) := by rfl

/-- Injectivity and additive homomorphism properties of `zmodFiveCast` when `m = 5`. -/
lemma zmodFiveCast_props {m : ℕ} (hm5 : m = 5) :
    Function.Injective (zmodFiveCast (m := m)) ∧
      (∀ i j : ZMod 5, zmodFiveCast (m := m) (i + j) = zmodFiveCast i + zmodFiveCast j) ∧
      zmodFiveCast (m := m) 1 = 1 ∧ zmodFiveCast (m := m) 2 = 2 := by
  subst hm5
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_, ?_, ?_⟩
  · have hv : ∀ x : ZMod 5, ((x.val : ZMod 5)).val = x.val := fun x ↦ by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.val_lt]
    exact ZMod.val_injective 5 ((hv i).symm.trans ((congrArg ZMod.val hij).trans (hv j)))
  · dsimp [zmodFiveCast]
    rw [ZMod.val_add, ZMod.natCast_mod, Nat.cast_add]
  · dsimp [zmodFiveCast]; rw [show (1 : ZMod 5).val = 1 from rfl, Nat.cast_one]
  · dsimp [zmodFiveCast]; rw [show (2 : ZMod 5).val = 2 from rfl, Nat.cast_ofNat]

private def oddCycleArc {W : Type*} {H : SimpleGraph W} {m : ℕ} {c : ZMod m → W}
    (hc : ∀ i : ZMod m, H.Adj (c i) (c (i + 1))) (i : ZMod m) :
    ∀ k : ℕ, H.Walk (c i) (c (i + k))
  | 0 => (Walk.nil : H.Walk (c i) (c i)).copy rfl (by simp)
  | k + 1 =>
      ((oddCycleArc hc i k).append
        (Walk.cons (hc (i + k)) Walk.nil)).copy rfl (by push_cast; ring_nf)

private lemma length_oddCycleArc {W : Type*} {H : SimpleGraph W} {m : ℕ} {c : ZMod m → W}
    (hc : ∀ i : ZMod m, H.Adj (c i) (c (i + 1))) (i : ZMod m) :
    ∀ k : ℕ, (oddCycleArc hc i k).length = k
  | 0 => by simp [oddCycleArc]
  | k + 1 => by simp [oddCycleArc, length_oddCycleArc hc i k]

/-- The sum of degrees over a vertex subset `C` is at least `#C * H.minDegree`. -/
lemma sum_degree_ge_card_mul {V : Type u} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (C : Finset V) :
    #C * H.minDegree ≤ ∑ x ∈ C, H.degree x :=
  (Finset.sum_const_nat (fun _ _ ↦ rfl)).symm.trans_le
    (Finset.sum_le_sum fun x _ ↦ H.minDegree_le_degree x)

private lemma zmod_odd_even_ne_zero {m n : ℕ} (hodd : Odd m) (heven : n % 2 = 0)
    (hpos : 0 < n) (hlt : n < 2 * m) : ((n : ℕ) : ZMod m) ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff n m).mp h0
  obtain ⟨k, hk⟩ := hodd
  rcases q with _ | _ | q <;> [omega; omega; nlinarith]

/-- A shortest odd cycle `c` of length `m` in `G₃[X]` satisfies `5 ≤ m`, `Odd m`, and any
vertex `w` adjacent in `G₃` to two distinct cycle vertices `c i` and `c j` satisfies
`j = i + 2 ∨ i = j + 2`. -/
lemma oddGirth_cycle_props_two {V : Type u} [Fintype V]
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hnbip : ¬ ((G 2).induce (G 0 ⊓ G 1).support).IsBipartite)
    {m : ℕ} [NeZero m] (hm : m = ((G 2).induce (G 0 ⊓ G 1).support).oddGirth)
    (c : ZMod m → (G 0 ⊓ G 1).support)
    (hc_adj : ∀ i : ZMod m, (G 2).Adj (c i).1 (c (i + 1)).1) :
    5 ≤ m ∧ Odd m ∧
      ∀ (w : V) {i j : ZMod m}, i ≠ j → (G 2).Adj w (c i).1 → (G 2).Adj w (c j).1 →
        j = i + 2 ∨ i = j + 2 := by
  classical
  let H := (G 2).induce (G 0 ⊓ G 1).support
  have htri : H.CliqueFree 3 := cliqueFree_three_induce_two_support_two G hG h1 h3_pos h32 h23
  have h5 : 5 ≤ m := ENat.natCast_le_natCast.mp
    ((hm ▸ H.natCast_oddGirth_eq_eoddGirth hnbip).symm ▸
      H.cliqueFree_three_iff_five_le_eoddGirth.mp htri)
  have hodd : Odd m := hm ▸ H.odd_oddGirth hnbip
  refine ⟨h5, hodd, fun w i j hij hwi hwj ↦ ?_⟩
  have hw_mem : w ∈ (G 0 ⊓ G 1).support := by
    by_contra hw_not
    exact not_adj_two_of_mem_support_inf_zero_one_two G hG h1 h3_pos h32 h23
      (c i).2 hw_not hwi.symm
  let v : (G 0 ⊓ G 1).support := ⟨w, hw_mem⟩
  have hvi : H.Adj v (c i) := hwi
  have hvj : H.Adj v (c j) := hwj
  have hc_adj' : ∀ k : ZMod m, H.Adj (c k) (c (k + 1)) := hc_adj
  let d : ℕ := (j - i).val
  have hd_lt : d < m := (j - i).val_lt
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hij
    (sub_eq_zero.mp (ZMod.val_injective m (by simpa [d, ZMod.val_zero] using hd0))).symm
  have hij_add : i + (d : ZMod m) = j := by simp [d]
  have hji_add : j + ((m - d : ℕ) : ZMod m) = i := by
    rw [Nat.cast_sub (le_of_lt hd_lt), ZMod.natCast_self, zero_sub, ← hij_add]; ring
  obtain ⟨km, hkm⟩ := hodd
  rcases Nat.even_or_odd d with ⟨kd, hkd⟩ | ⟨kd, hkd⟩
  · let closed : H.Walk (c j) (c j) :=
      ((oddCycleArc hc_adj' j (m - d)).copy rfl (congrArg c hji_add)).append
        (Walk.cons hvi.symm (Walk.cons hvj Walk.nil))
    have hlen : closed.length = (m - d) + 2 := by simp [closed, length_oddCycleArc hc_adj']
    have hm_le : m ≤ (m - d) + 2 := hlen ▸ hm ▸
      closed.oddGirth_le_length_of_odd (hlen ▸ ⟨km - kd + 1, by omega⟩)
    exact Or.inl (hij_add.symm.trans (by rw [show d = 2 by omega]; norm_num))
  · let closed : H.Walk (c i) (c i) :=
      ((oddCycleArc hc_adj' i d).copy rfl (congrArg c hij_add)).append
        (Walk.cons hvj.symm (Walk.cons hvi Walk.nil))
    have hlen : closed.length = d + 2 := by simp [closed, length_oddCycleArc hc_adj']
    have hm_le : m ≤ d + 2 := hlen ▸ hm ▸
      closed.oddGirth_le_length_of_odd (hlen ▸ ⟨kd + 1, by omega⟩)
    exact Or.inr (hji_add.symm.trans (by rw [show m - d = 2 by omega]; norm_num))

/-- Reindexing `v`'s `H`-neighbours on an injective `ZMod m`-cycle via `ZMod m` indices. -/
lemma card_inter_image_cycle_eq_filter {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Set V} {m : ℕ} [NeZero m]
    (c : ZMod m → S) (hc_inj : Function.Injective c) (v : V) :
    #(H.neighborFinset v ∩ Finset.univ.image (fun i : ZMod m ↦ (c i).1)) =
      #(Finset.univ.filter fun i : ZMod m ↦ H.Adj v (c i).1) := by
  refine (Finset.card_bij (fun i _ ↦ (c i).1)
    (fun i hi ↦ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr (mem_filter.mp hi).2,
        mem_image_of_mem (fun i : ZMod m ↦ (c i).1) (mem_univ i)⟩)
    (fun _ _ _ _ h ↦ hc_inj (Subtype.ext h)) fun x hx ↦ ?_).symm
  obtain ⟨hx_nb, hx_im⟩ := Finset.mem_inter.mp hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx_im
  exact ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, (mem_neighborFinset _ _ _).mp hx_nb⟩, rfl⟩

/-! ### 2. Cycle Neighbourhood Bounds in `G₃[X]` -/

/-- If $\delta(G_3) \ge |V| / 4$ in an $r = 2$ counterexample and `c` parametrizes a shortest odd
cycle in `G₃[X]` (`X = (G 0 ⊓ G 1).support`), then every vertex `v` sends at most `2` edges of
colour `2` (`G 1`) into `C` and sends no edges of colour `2` to cyclically adjacent vertices of
`C`. -/
theorem card_cycle_neighbors_one_le_two_of_minDegree_ge_quarter_two {V : Type u} [Fintype V]
    [DecidableEq V] (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj]
    [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hnbip : ¬ ((G 2).induce (G 0 ⊓ G 1).support).IsBipartite)
    {m : ℕ} [NeZero m] (hm : m = ((G 2).induce (G 0 ⊓ G 1).support).oddGirth)
    (c : ZMod m → (G 0 ⊓ G 1).support) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : ZMod m, (G 2).Adj (c i).1 (c (i + 1)).1)
    (hdeg3 : (Fintype.card V : ℝ) / 4 ≤ (G 2).minDegree) (v : V) :
    #((G 1).neighborFinset v ∩ Finset.univ.image (fun i : ZMod m ↦ (c i).1)) ≤ 2 ∧
      ∀ i : ZMod m, ¬ ((G 1).Adj v (c i).1 ∧ (G 1).Adj v (c (i + 1)).1) := by
  obtain ⟨h5, hodd, hdist⟩ :=
    oddGirth_cycle_props_two G hG h1 h3_pos h32 h23 hnbip hm c hc_adj
  have hno_non2 : ∀ {i j : ZMod m}, i ≠ j → j ≠ i + 2 → i ≠ j + 2 →
      ¬ ((G 1).Adj v (c i).1 ∧ (G 1).Adj v (c j).1) := by
    rintro i j hij hji2 hij2 ⟨hvi, hvj⟩
    have hd_ij : Disjoint ((G 2).neighborFinset (c i).1) ((G 2).neighborFinset (c j).1) :=
      Finset.disjoint_left.mpr fun w hwi hwj ↦ (hdist w hij
        ((mem_neighborFinset _ _ _).mp hwi).symm
        ((mem_neighborFinset _ _ _).mp hwj).symm).elim hji2 hij2
    have := sum_three_deg_le_card_r (hG.disjoint_neighborFinset₀₂ hvi)
      (hG.disjoint_neighborFinset₀₂ hvj) hd_ij
    linarith
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [card_inter_image_cycle_eq_filter (G 1) c hc_inj v]
    by_contra hgt
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i : ZMod m ↦ (G 1).Adj v (c i).1) (not_le.mp hgt)
    obtain ⟨i₁, i₂, i₃, h12, h13, h23_ne, rfl⟩ := Finset.card_eq_three.mp hs_card
    have hi₁ : (G 1).Adj v (c i₁).1 := (Finset.mem_filter.mp (hs_sub (by simp))).2
    have hi₂ : (G 1).Adj v (c i₂).1 := (Finset.mem_filter.mp (hs_sub (by simp))).2
    have hi₃ : (G 1).Adj v (c i₃).1 := (Finset.mem_filter.mp (hs_sub (by simp))).2
    have hsix_ne : (6 : ZMod m) ≠ 0 := by
      exact_mod_cast zmod_odd_even_ne_zero (n := 6) hodd (by decide) (by omega) (by omega)
    have hpair : ∀ {a b : ZMod m}, a ≠ b → (G 1).Adj v (c a).1 → (G 1).Adj v (c b).1 →
        b = a + 2 ∨ a = b + 2 := fun hab ha hb ↦ by
      by_contra hnot; push Not at hnot; exact hno_non2 hab hnot.1 hnot.2 ⟨ha, hb⟩
    rcases hpair h12 hi₁ hi₂ with h12_eq | h21_eq
    · rcases hpair h13 hi₁ hi₃ with h13_eq | h31_eq
      · exact h23_ne (h12_eq.trans h13_eq.symm)
      · rcases hpair h23_ne hi₂ hi₃ with h23_eq | h32_eq
        · exact hsix_ne ((by ring : (6 : ZMod m) = (i₁ + 2 + 2 + 2) - i₁).trans
            (sub_eq_zero.mpr (by rw [← h12_eq, ← h23_eq, ← h31_eq])))
        · exact h13 (add_right_cancel (h12_eq.symm.trans h32_eq))
    · rcases hpair h23_ne hi₂ hi₃ with h23_eq | h32_eq
      · exact h13 (h21_eq.trans h23_eq.symm)
      · rcases hpair h13 hi₁ hi₃ with h13_eq | h31_eq
        · exact hsix_ne ((by ring : (6 : ZMod m) = (i₂ + 2 + 2 + 2) - i₂).trans
            (sub_eq_zero.mpr (by rw [← h21_eq, ← h13_eq, ← h32_eq])))
        · exact h12 (h31_eq.trans h32_eq.symm)
  · have hlt_ne : ∀ {n : ℕ}, 0 < n → n < m → ((n : ℕ) : ZMod m) ≠ 0 := fun hn hnm h0 ↦ by
      have := Nat.le_of_dvd (Nat.succ_le_of_lt hn) ((ZMod.natCast_eq_zero_iff _ m).mp h0)
      omega
    have h1_ne : (1 : ZMod m) ≠ 0 := by simpa using hlt_ne (by omega : 0 < 1) (by omega : 1 < m)
    have h3_ne : (3 : ZMod m) ≠ 0 := by simpa using hlt_ne (by omega : 0 < 3) (by omega : 3 < m)
    exact hno_non2 (fun h ↦ h1_ne (by simpa using sub_eq_zero.mpr h.symm))
      (fun h ↦ h1_ne
        ((by ring : (1 : ZMod m) = (i + 2) - (i + 1)).trans (sub_eq_zero.mpr h.symm)))
      (fun h ↦ h3_ne
        ((by ring : (3 : ZMod m) = (i + 1 + 2) - i).trans (sub_eq_zero.mpr h.symm)))

/-- If a shortest odd cycle `C` in `G₃[X]` (`X = (G 0 ⊓ G 1).support`) has length `m ≥ 7` in an
$r = 2$ counterexample, then every vertex `v` sends at most `4` edges of colour `2` (`G 1`) into
`C`. -/
theorem card_cycle_neighbors_one_le_four_of_seven_le_two {V : Type u} [Fintype V]
    [DecidableEq V] (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj]
    [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hnbip : ¬ ((G 2).induce (G 0 ⊓ G 1).support).IsBipartite)
    {m : ℕ} [NeZero m] (hm : m = ((G 2).induce (G 0 ⊓ G 1).support).oddGirth)
    (h7 : 7 ≤ m) (c : ZMod m → (G 0 ⊓ G 1).support) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : ZMod m, (G 2).Adj (c i).1 (c (i + 1)).1) (v : V) :
    #((G 1).neighborFinset v ∩ Finset.univ.image (fun i : ZMod m ↦ (c i).1)) ≤ 4 := by
  obtain ⟨_, hodd, hdist⟩ :=
    oddGirth_cycle_props_two G hG h1 h3_pos h32 h23 hnbip hm c hc_adj
  obtain ⟨_, _, hsum133⟩ := sum_minDegree_gt_card_two G hG h1 h3_pos h32 h23
  rw [card_inter_image_cycle_eq_filter (G 1) c hc_inj v]
  by_contra hgt
  obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i : ZMod m ↦ (G 1).Adj v (c i).1) (not_le.mp hgt)
  obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp
    (by rw [Finset.card_compl, ZMod.card, hU₀_card]; omega : 0 < #U₀ᶜ)
  have hi₀_not : i₀ ∉ U₀ := Finset.mem_compl.mp hi₀_mem
  let φ : Fin m → ZMod m := fun t ↦ i₀ + 2 * (t.1 : ZMod m)
  have hφ_inj : Function.Injective φ := by
    have haux : ∀ {a b : ℕ} (hab : a ≤ b) (hbm : b < m),
        φ ⟨a, lt_of_le_of_lt hab hbm⟩ = φ ⟨b, hbm⟩ → a = b := fun {a b} hab hbm heq ↦ by
      by_contra hne
      have hd0 : ((2 * (b - a) : ℕ) : ZMod m) = 0 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hab, mul_sub,
          add_left_cancel heq, sub_self]
      exact zmod_odd_even_ne_zero hodd (by omega) (by omega) (by omega) hd0
    exact fun t₁ t₂ heq ↦ Fin.ext <| (le_total t₁.1 t₂.1).elim
      (fun hle ↦ haux hle t₂.2 heq) (fun hle ↦ (haux hle t₁.2 heq.symm).symm)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [ZMod.card]⟩
  let T₀ : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ φ t ∈ U₀
  have hT₀_card : #T₀ = 5 := by
    refine (Finset.card_bij (fun t _ ↦ φ t) (fun t ht ↦ (Finset.mem_filter.mp ht).2)
      (fun _ _ _ _ h ↦ hφ_inj h) fun u hu ↦ ?_).trans hU₀_card
    obtain ⟨t, rfl⟩ := hφ_bij.2 u; exact ⟨t, Finset.mem_filter.mpr ⟨mem_univ t, hu⟩, rfl⟩
  have hT₀_pos : ∀ t ∈ T₀, 1 ≤ t.1 := fun t ht ↦ by
    by_contra h0
    exact hi₀_not
      ((show φ t = i₀ by simp [φ, show t.1 = 0 by omega]) ▸ (mem_filter.mp ht).2)
  have hpart_parity :=
    Finset.card_filter_add_card_filter_not (fun t : Fin m ↦ t.1 % 2 = 0) (s := T₀)
  have hex_three : ∃ S : Finset (Fin m), S ⊆ T₀ ∧ #S = 3 ∧
      ∀ a ∈ S, ∀ b ∈ S, a.1 % 2 = b.1 % 2 := by
    by_cases hev : 3 ≤ #(T₀.filter fun t : Fin m ↦ t.1 % 2 = 0)
    · obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hev
      exact ⟨S, hS_sub.trans (filter_subset _ _), hS_card, fun a ha b hb ↦ by
        rw [(mem_filter.mp (hS_sub ha)).2, (mem_filter.mp (hS_sub hb)).2]⟩
    · obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (by omega :
        3 ≤ #(T₀.filter fun t : Fin m ↦ ¬ t.1 % 2 = 0))
      refine ⟨S, hS_sub.trans (filter_subset _ _), hS_card, fun a ha b hb ↦ ?_⟩
      have := (mem_filter.mp (hS_sub ha)).2; have := (mem_filter.mp (hS_sub hb)).2; omega
  obtain ⟨S, hS_sub, hS_card, hS_par⟩ := hex_three
  have hno_diff2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → φ b ≠ φ a + 2 ∧ φ a ≠ φ b + 2 := by
    have hlt_case : ∀ {a b : Fin m}, a ∈ S → b ∈ S → a.1 < b.1 →
        φ b ≠ φ a + 2 ∧ φ a ≠ φ b + 2 := fun {a b} ha hb hlt ↦ by
      have ha1 := hT₀_pos a (hS_sub ha); have hbm := b.2; have hpar := hS_par a ha b hb
      obtain ⟨k, hk⟩ := hodd
      let r := (b.1 - a.1) / 2
      have hr_eq : b.1 - a.1 = 2 * r := by omega
      have hr_pos : 1 ≤ r := by omega
      have hr_lt : 2 * r < m := by omega
      have hr_lt2 : 4 * r + 2 < 2 * m := by omega
      have hφ_diff : φ b - φ a = ((4 * r : ℕ) : ZMod m) := by
        calc φ b - φ a = 2 * ((b.1 : ZMod m) - (a.1 : ZMod m)) := by dsimp [φ]; ring
          _ = 2 * ((2 * r : ℕ) : ZMod m) := by rw [← Nat.cast_sub (le_of_lt hlt), hr_eq]
          _ = ((4 * r : ℕ) : ZMod m) := by push_cast; ring
      refine ⟨fun h1' ↦ zmod_odd_even_ne_zero (n := 4 * r - 2) ⟨k, hk⟩ (by omega)
          (by omega) (by omega) ?_,
        fun h2' ↦ zmod_odd_even_ne_zero (n := 4 * r + 2) ⟨k, hk⟩ (by omega)
          (by omega) hr_lt2 ?_⟩
      · rw [Nat.cast_sub (by omega), hφ_diff.symm, Nat.cast_ofNat, h1']; ring
      · rw [Nat.cast_add, hφ_diff.symm, Nat.cast_ofNat, h2']; ring
    intro a ha b hb hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
    · exact hlt_case ha hb hlt
    · exact (hlt_case hb ha hgt').symm
  obtain ⟨t₁, t₂, t₃, ht12, ht13, ht23, rfl⟩ := Finset.card_eq_three.mp hS_card
  have hmem_adj : ∀ t ∈ ({t₁, t₂, t₃} : Finset (Fin m)), (G 1).Adj v (c (φ t)).1 :=
    fun t ht ↦ (mem_filter.mp (hU₀_sub (mem_filter.mp (hS_sub ht)).2)).2
  have hpair_disj : ∀ {a b : Fin m}, a ∈ ({t₁, t₂, t₃} : Finset (Fin m)) →
      b ∈ ({t₁, t₂, t₃} : Finset (Fin m)) → a ≠ b →
      Disjoint ((G 2).neighborFinset (c (φ a)).1) ((G 2).neighborFinset (c (φ b)).1) := by
    intro a b ha hb hab
    obtain ⟨hn1, hn2⟩ := hno_diff2 a ha b hb hab
    refine Finset.disjoint_left.mpr fun w hwa hwb ↦ ?_
    rw [mem_neighborFinset] at hwa hwb
    exact (hdist w (hφ_inj.ne hab) hwa.symm hwb.symm).elim hn1 hn2
  have hle := sum_four_disjoint_le
    (hG.disjoint_neighborFinset₀₂ (hmem_adj t₁ (by simp)))
    (hG.disjoint_neighborFinset₀₂ (hmem_adj t₂ (by simp)))
    (hG.disjoint_neighborFinset₀₂ (hmem_adj t₃ (by simp)))
    (hpair_disj (by simp) (by simp) ht12) (hpair_disj (by simp) (by simp) ht13)
    (hpair_disj (by simp) (by simp) ht23)
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hle
  have := (G 0).minDegree_le_degree v
  have := (G 2).minDegree_le_degree (c (φ t₁)).1
  have := (G 2).minDegree_le_degree (c (φ t₂)).1
  have := (G 2).minDegree_le_degree (c (φ t₃)).1
  omega

/-- Combined `(G 0)` and `(G 1)` degree bounds from a vertex `v` into a `G 2`-cycle `z` of odd
length `m ≥ 5` in a Gallai `3`-colouring template. -/
lemma gallai_cycle_zero_add_one_bounds {V : Type u}
    (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj] [DecidableRel (G 1).Adj]
    (hG : G.IsGallai) {m : ℕ} [NeZero m] (h5 : 5 ≤ m) (hodd : Odd m) (z : ZMod m → V)
    (hz_adj : ∀ i : ZMod m, (G 2).Adj (z i) (z (i + 1))) (v : V) :
    ((∃ i₀ : ZMod m, (G 0).Adj v (z i₀) ∧ (G 1).Adj v (z i₀)) →
        #(Finset.univ.filter fun i : ZMod m ↦ (G 0).Adj v (z i)) +
          #(Finset.univ.filter fun i : ZMod m ↦ (G 1).Adj v (z i)) ≤ m - 1) ∧
      #(Finset.univ.filter fun i : ZMod m ↦ (G 0).Adj v (z i)) +
        #(Finset.univ.filter fun i : ZMod m ↦ (G 1).Adj v (z i)) ≤ m ∧
      (#(Finset.univ.filter fun i : ZMod m ↦ (G 0).Adj v (z i)) +
          #(Finset.univ.filter fun i : ZMod m ↦ (G 1).Adj v (z i)) = m →
        (∃ i₀ : ZMod m, (G 1).Adj v (z i₀)) →
        #(Finset.univ.filter fun i : ZMod m ↦ (G 1).Adj v (z i)) = m) := by
  classical
  set F₀ : Finset (ZMod m) := Finset.univ.filter fun i : ZMod m ↦ (G 0).Adj v (z i)
  set F₁ : Finset (ZMod m) := Finset.univ.filter fun i : ZMod m ↦ (G 1).Adj v (z i)
  let wt : ZMod m → ℕ := fun i ↦
    (if (G 0).Adj v (z i) then 1 else 0) + (if (G 1).Adj v (z i) then 1 else 0)
  have hsum_wt : ∑ i : ZMod m, wt i = #F₀ + #F₁ := by
    dsimp [wt]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  have hwt_pair : ∀ i : ZMod m, wt i + wt (i + 1) ≤ 2 := fun i ↦ by
    dsimp [wt]; have hadj2 := hz_adj i
    by_cases ha0 : (G 0).Adj v (z i) <;> by_cases ha1 : (G 1).Adj v (z i) <;>
      by_cases hb0 : (G 0).Adj v (z (i + 1)) <;> by_cases hb1 : (G 1).Adj v (z (i + 1))
    all_goals simp only [ha0, ha1, hb0, hb1, ite_true, ite_false]
    all_goals first
      | omega | exact (hG.not_adj₂ ha0.symm hb1 hadj2).elim
      | exact (hG.not_adj₂ hb0.symm ha1 hadj2.symm).elim
  have hbichrom : (∃ i₀ : ZMod m, (G 0).Adj v (z i₀) ∧ (G 1).Adj v (z i₀)) →
      #F₀ + #F₁ ≤ m - 1 := by
    rintro ⟨i₀, hi₀0, hi₀1⟩
    rw [← hsum_wt]
    let ψ : Fin m → ZMod m := fun t ↦ i₀ + (t.1 : ZMod m)
    have hψ_inj : Function.Injective ψ := fun t₁ t₂ heq ↦ Fin.ext <| by
      have h1 : ((t₁.1 : ZMod m)).val = t₁.1 := ZMod.val_natCast_of_lt t₁.2
      have h2 : ((t₂.1 : ZMod m)).val = t₂.1 := ZMod.val_natCast_of_lt t₂.2
      exact h1.symm.trans ((congrArg ZMod.val (add_left_cancel heq)).trans h2)
    have hψ_bij : Function.Bijective ψ :=
      (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp [ZMod.card]⟩
    have hsum_eq : ∑ i : ZMod m, wt i = ∑ n ∈ Finset.range m, wt (i₀ + n) := by
      rw [← Fintype.sum_bijective ψ hψ_bij _ _ (fun _ ↦ rfl)]
      exact Fin.sum_univ_eq_sum_range (fun n ↦ wt (i₀ + n)) m
    rw [hsum_eq]
    obtain ⟨k, hk⟩ := hodd
    have hwt0 : wt (i₀ + (0 : ℕ)) ≤ 2 := by dsimp [wt]; split_ifs <;> omega
    have hwt1 : wt (i₀ + (1 : ℕ)) = 0 := by
      have hadj2 : (G 2).Adj (z i₀) (z (i₀ + 1)) := hz_adj i₀
      have hn0 : ¬ (G 0).Adj v (z (i₀ + 1)) := fun h ↦ hG.not_adj₂ h.symm hi₀1 hadj2.symm
      have hn1 : ¬ (G 1).Adj v (z (i₀ + 1)) := fun h ↦ hG.not_adj₂ hi₀0.symm h hadj2
      dsimp [wt]; rw [Nat.cast_one]; simp [hn0, hn1]
    have hwt_last : wt (i₀ + (2 * k : ℕ)) = 0 := by
      let j_last : ZMod m := i₀ + (2 * k : ℕ)
      have hstep : j_last + 1 = i₀ := by
        calc j_last + 1 = i₀ + ((2 * k + 1 : ℕ) : ZMod m) := by
              dsimp [j_last]; push_cast; ring
          _ = i₀ := by rw [← hk, ZMod.natCast_self, add_zero]
      have hadj2 : (G 2).Adj (z j_last) (z i₀) := hstep ▸ hz_adj j_last
      have hn0 : ¬ (G 0).Adj v (z j_last) := fun h ↦ hG.not_adj₂ h.symm hi₀1 hadj2
      have hn1 : ¬ (G 1).Adj v (z j_last) := fun h ↦ hG.not_adj₂ hi₀0.symm h hadj2.symm
      change wt j_last = 0; dsimp [wt]; simp [hn0, hn1]
    have hind : ∀ j : ℕ, ∑ n ∈ Finset.range (2 + 2 * j), wt (i₀ + n) ≤ 2 + 2 * j := by
      intro j
      induction j with
      | zero => simp only [mul_zero, add_zero, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add]; omega
      | succ j ih =>
          rw [show 2 + 2 * (j + 1) = (2 + 2 * j) + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, show (i₀ + ((2 + 2 * j + 1 : ℕ) : ZMod m)) =
              (i₀ + ((2 + 2 * j : ℕ) : ZMod m)) + 1 by push_cast; ring]
          have := hwt_pair (i₀ + ((2 + 2 * j : ℕ) : ZMod m)); omega
    have h2k : ∑ n ∈ Finset.range (2 * k), wt (i₀ + n) ≤ 2 * k := by
      have h := hind (k - 1); rwa [show 2 + 2 * (k - 1) = 2 * k by omega] at h
    rw [congrArg Finset.range hk, Finset.sum_range_succ, hwt_last]; omega
  have hle_m : #F₀ + #F₁ ≤ m := by
    by_cases hex : ∃ i₀ : ZMod m, (G 0).Adj v (z i₀) ∧ (G 1).Adj v (z i₀)
    · have := hbichrom hex; omega
    · push Not at hex
      have hdisj : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun i hi0 hi1 ↦
        hex i (mem_filter.mp hi0).2 (mem_filter.mp hi1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      exact le_trans (Finset.card_le_univ _) (by simp [ZMod.card])
  refine ⟨hbichrom, hle_m, fun heq_m ⟨i₀, hi₀1⟩ ↦ ?_⟩
  have hno_bi : ∀ i : ZMod m, ¬ ((G 0).Adj v (z i) ∧ (G 1).Adj v (z i)) := fun i hex ↦ by
    have := hbichrom ⟨i, hex⟩; omega
  have hdisj : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun i hi0 hi1 ↦
    hno_bi i ⟨(mem_filter.mp hi0).2, (mem_filter.mp hi1).2⟩
  have hunion : F₀ ∪ F₁ = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, ZMod.card, heq_m])
  have hall_step : ∀ n : ℕ, (G 1).Adj v (z (i₀ + n)) := fun n ↦ by
    induction n with
    | zero => simpa using hi₀1
    | succ n ih =>
        have hadj2 : (G 2).Adj (z (i₀ + n)) (z (i₀ + (n + 1 : ℕ))) := by
          rw [show (i₀ + (n + 1 : ℕ) : ZMod m) = (i₀ + n) + 1 by push_cast; ring]
          exact hz_adj _
        have hn0 : ¬ (G 0).Adj v (z (i₀ + (n + 1 : ℕ))) :=
          fun h ↦ hG.not_adj₂ h.symm ih hadj2.symm
        rcases Finset.mem_union.mp
            (hunion ▸ mem_univ (i₀ + (n + 1 : ℕ) : ZMod m)) with hm0 | hm1
        · exact (hn0 (mem_filter.mp hm0).2).elim
        · exact (mem_filter.mp hm1).2
  have hF₁_univ : F₁ = Finset.univ := by
    ext i; simp only [F₁, mem_filter, mem_univ, true_and, iff_true]
    rw [show i = i₀ + ((i - i₀).val : ZMod m) by simp]; exact hall_step (i - i₀).val
  rw [hF₁_univ, Finset.card_univ, ZMod.card]

/-- If a shortest odd cycle `C` in `G₃[X]` (`X = (G 0 ⊓ G 1).support`) has length `m ≥ 7` in an
$r = 2$ counterexample, then every vertex `v` sends at most `m` edges of colours `1` and `2` in
total into `C`, and strictly fewer than `m` if `v` sends at least one edge of colour `2` into
`C`. -/
theorem card_cycle_neighbors_zero_add_one_le_two {V : Type u} [Fintype V]
    [DecidableEq V] (G : ColouringTemplate V 3) [DecidableRel (G 0).Adj]
    [DecidableRel (G 1).Adj] [DecidableRel (G 2).Adj] (hG : G.IsGallai)
    (h1 : (Fintype.card V : ℝ) / 2 < (G 0).minDegree) (h3_pos : 0 < (G 2).minDegree)
    (h32 : (G 2).minDegree ≤ (G 1).minDegree)
    (h23 : 2 * (Fintype.card V : ℝ) / 3 < (G 1).minDegree + (G 2).minDegree)
    (hnbip : ¬ ((G 2).induce (G 0 ⊓ G 1).support).IsBipartite)
    {m : ℕ} [NeZero m] (hm : m = ((G 2).induce (G 0 ⊓ G 1).support).oddGirth)
    (h7 : 7 ≤ m) (c : ZMod m → (G 0 ⊓ G 1).support) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : ZMod m, (G 2).Adj (c i).1 (c (i + 1)).1) (v : V) :
    let C := Finset.univ.image (fun i : ZMod m ↦ (c i).1)
    #((G 0).neighborFinset v ∩ C) + #((G 1).neighborFinset v ∩ C) ≤ m ∧
      (0 < #((G 1).neighborFinset v ∩ C) →
        #((G 0).neighborFinset v ∩ C) + #((G 1).neighborFinset v ∩ C) < m) := by
  obtain ⟨h5, hodd, _⟩ := oddGirth_cycle_props_two G hG h1 h3_pos h32 h23 hnbip hm c hc_adj
  obtain ⟨_, hle_m, hall_m⟩ :=
    gallai_cycle_zero_add_one_bounds G hG h5 hodd (fun i ↦ (c i).1) hc_adj v
  have hle4 :=
    card_cycle_neighbors_one_le_four_of_seven_le_two G hG h1 h3_pos h32 h23 hnbip hm h7
      c hc_inj hc_adj v
  dsimp only
  rw [card_inter_image_cycle_eq_filter (G 1) c hc_inj v] at hle4
  rw [card_inter_image_cycle_eq_filter (G 0) c hc_inj v,
    card_inter_image_cycle_eq_filter (G 1) c hc_inj v]
  refine ⟨hle_m, fun hpos ↦ ?_⟩
  by_contra hge
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  have := hall_m (by omega) ⟨i₀, (mem_filter.mp hi₀).2⟩
  omega

end Papers.arxiv_2305_12772
