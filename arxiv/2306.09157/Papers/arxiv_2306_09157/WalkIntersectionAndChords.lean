module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Abhishek Methuku, David
   Munhá Correia, Benny Sudakov, "Cycles with many chords", arXiv:2306.09157,
   https://arxiv.org/abs/2306.09157, DOI: https://doi.org/10.1002/rsa.21207. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09157.Defs
public import Papers.arxiv_2306_09157.RandomWalkMixing
public import Papers.arxiv_2306_09157.StarForests
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Walk Intersections, Markov Segment Splitting, and Chords (Sections 3.2–3.3)

This module formalizes Sections 3.2 and 3.3 of Draganić–Methuku–Munhá Correia–Sudakov (2024),
*Cycles with many chords*, under standard Lean axioms:

* `obs_randomwalk_step_lower` (Section 3.2 observation): one-block (`oddStep k`) transition-matrix
  lower bounds into `A` and `B` for `100`-almost-regular bipartite graphs with mixing time `k`.
* `lemma_randomwalkintersection_counterexample`: counterexample on `K_{50, 50}` with `k = 1`,
  `t = 1`, `v₀ ∈ A`, `X = A` showing that the literal statement of Lemma 3.4 fails without the
  lower bound `2 * oddStep k ≤ t`.
* `lemma_randomwalkintersection` (sharp repaired Lemma 3.4): exponential tail bound on
  `|sampledWalkVertices k t w ∩ X|` via an exponential supermartingale over `oddStep k`-blocks.
* `walkSegment`, `rwProb2`, `rwProb_segment_le`, and `rwProb_two_segments_le`: two-walk
  probability and Markov segment-splitting bounds for single-walk applications.
* `claim_star_forest_leaves_hit` and `lemma_many_edges` (Lemma 3.5, plus single-walk segment
  corollary `lemma_many_edges_segments`): high-probability lower bound on the number of edges
  between two sampled random walks.
-/

public section

namespace Papers.arxiv_2306_09157

open Finset SimpleGraph

section BipartiteAndWalkHelpers

variable {V : Type*}

/-- Symmetry of bipartite mixing time under swapping the two bipartition parts `A` and `B`. -/
theorem hasMixingTime_symm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k : ℕ} (hmix : HasMixingTime G A B k) :
    HasMixingTime G B A k := by
  rw [hasMixingTime_def] at hmix ⊢
  obtain ⟨hbip, hdisj, hcov, hd, hbound⟩ := hmix
  refine ⟨⟨hbip.disjoint.symm, fun _ _ h => (hbip.mem_of_adj h).symm⟩,
    hdisj.symm, by rw [Finset.union_comm, hcov], hd, fun v u => ?_⟩
  have hmem : ∀ x : V, x ∈ B ↔ x ∉ A := fun x =>
    ⟨fun hxB hxA => Finset.disjoint_left.mp hdisj hxA hxB,
     fun hxA => (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ x)).resolve_left hxA⟩
  have hpow :
      (-1 : ℝ) ^ (k + (if v ∈ B then 1 else 0) + (if u ∈ B then 1 else 0)) =
        (-1 : ℝ) ^ (k + (if v ∈ A then 1 else 0) + (if u ∈ A then 1 else 0)) := by
    simp only [hmem]; by_cases hv : v ∈ A <;> by_cases hu : u ∈ A <;> simp [hv, hu, pow_add]
  rw [hpow]; exact hbound v u

private theorem card_filter_adj_eq_degree_left [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V)) {a : V} (ha : a ∈ A) :
    (B.filter (G.Adj a)).card = G.degree a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext b
  simp only [mem_filter, SimpleGraph.mem_neighborFinset]
  refine ⟨fun h => h.2, fun hadj => ⟨?_, hadj⟩⟩
  rcases hbip.mem_of_adj hadj with ⟨_, hb⟩ | ⟨haB, _⟩
  · exact hb
  · exact absurd haB (Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbip.disjoint) ha)

private theorem bipart_card_le_mul_part [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (hne : Nonempty V) (hd : ∀ v : V, 0 < G.degree v)
    (hreg : IsKAlmostRegular G 100) :
    Fintype.card V ≤ 101 * A.card ∧ Fintype.card V ≤ 101 * B.card := by
  have hmin_pos : 0 < G.minDegree := by
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex; rw [hv₀]; exact hd v₀
  have hmax : ∀ v : V, G.degree v ≤ 100 * G.minDegree := fun v => by
    have h1 : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree v
    have h2 : (G.degree v : ℝ) ≤ ((100 * G.minDegree : ℕ) : ℝ) := by
      push_cast; exact h1.trans ((isKAlmostRegular_iff G 100).mp hreg)
    exact_mod_cast h2
  have hbip' : G.IsBipartiteWith (B : Set V) (A : Set V) :=
    ⟨hbip.disjoint.symm, fun _ _ h => (hbip.mem_of_adj h).symm⟩
  have hsum_eq : ∑ a ∈ A, G.degree a = ∑ b ∈ B, G.degree b := by
    have h1 : edgeCut G A B = ∑ a ∈ A, G.degree a := by
      rw [edgeCut_eq_sum_card_filter]
      exact Finset.sum_congr rfl fun a ha => card_filter_adj_eq_degree_left G hbip ha
    have h2 : edgeCut G B A = ∑ b ∈ B, G.degree b := by
      rw [edgeCut_eq_sum_card_filter]
      exact Finset.sum_congr rfl fun b hb => card_filter_adj_eq_degree_left G hbip' hb
    rw [← h1, edgeCut_comm, h2]
  have hcard_ab : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  have hbound : ∀ (X Y : Finset V), (∑ x ∈ X, G.degree x = ∑ y ∈ Y, G.degree y) →
      X.card ≤ 100 * Y.card := fun X Y heq => by
    have hmul : X.card * G.minDegree ≤ (100 * Y.card) * G.minDegree :=
      calc X.card * G.minDegree = ∑ _x ∈ X, G.minDegree := by simp
        _ ≤ ∑ x ∈ X, G.degree x := Finset.sum_le_sum fun x _ => G.minDegree_le_degree x
        _ = ∑ y ∈ Y, G.degree y := heq
        _ ≤ ∑ _y ∈ Y, (100 * G.minDegree) := Finset.sum_le_sum fun y _ => hmax y
        _ = (100 * Y.card) * G.minDegree := by simp; ring
    exact Nat.le_of_mul_le_mul_right hmul hmin_pos
  have hB_le := hbound B A hsum_eq.symm
  have hA_le := hbound A B hsum_eq
  exact ⟨by omega, by omega⟩

private theorem walkWeight_pos_adj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ : V} {t : ℕ} {w : Fin (t + 1) → V}
    (hw : 0 < walkWeight G v₀ w) :
    w 0 = v₀ ∧ ∀ i : Fin t, G.Adj (w i.castSucc) (w i.succ) := by
  rw [walkWeight_def] at hw
  refine ⟨by by_contra hne; simp [hne] at hw, fun i => by
    by_contra hnadj
    have hprod0 : ∏ j : Fin t, walkMatrix G (w j.castSucc) (w j.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [walkMatrix_apply, hnadj])
    rw [hprod0, mul_zero] at hw; exact lt_irrefl 0 hw⟩

private theorem walkWeight_pos_mem_bipart [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hbip : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hdisj : Disjoint A B) {v₀ : V} {t : ℕ} {w : Fin (t + 1) → V}
    (hw : 0 < walkWeight G v₀ w) :
    ∀ j : Fin (t + 1), w j ∈ A ↔ Even (j.1 + if v₀ ∈ A then 0 else 1) := by
  obtain ⟨hw0, hadj⟩ := walkWeight_pos_adj G hw
  have hflip : ∀ i : Fin t, (w i.succ ∈ A ↔ w i.castSucc ∉ A) := fun i => by
    rcases hbip.mem_of_adj (hadj i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : w i.castSucc ∈ A := h1
      have h2' : w i.succ ∉ A := Finset.disjoint_right.mp hdisj h2
      simp [h1', h2']
    · have h1' : w i.castSucc ∉ A := Finset.disjoint_right.mp hdisj h1
      have h2' : w i.succ ∈ A := h2
      simp [h1', h2']
  intro ⟨j, hj⟩
  induction j with
  | zero =>
    change w 0 ∈ A ↔ Even (0 + if v₀ ∈ A then 0 else 1)
    rw [hw0]; by_cases hv : v₀ ∈ A <;> simp [hv]
  | succ j ih =>
    have hj' : j < t := by omega
    have hstep : w ⟨j + 1, hj⟩ ∈ A ↔ w ⟨j, by omega⟩ ∉ A := by
      simpa [Fin.castSucc, Fin.succ] using hflip ⟨j, hj'⟩
    have hprev : w ⟨j, by omega⟩ ∈ A ↔ Even (j + if v₀ ∈ A then 0 else 1) := ih (by omega)
    dsimp only
    rw [hstep, hprev, show j + 1 + (if v₀ ∈ A then 0 else 1) =
      (j + if v₀ ∈ A then 0 else 1) + 1 by omega, Nat.even_add_one]

/-- Contiguous length-`L` subwalk `i ↦ w (s + i)` of a length-`t` walk `w`. -/
def walkSegment {t : ℕ} (s L : ℕ) (h : s + L ≤ t)
    (w : Fin (t + 1) → V) : Fin (L + 1) → V :=
  fun i => w ⟨s + i.1, by omega⟩

theorem walkSegment_def {t : ℕ} (s L : ℕ) (h : s + L ≤ t) (w : Fin (t + 1) → V) :
    walkSegment s L h w = fun i => w ⟨s + i.1, by omega⟩ := by rfl

@[simp]
theorem walkSegment_apply {t : ℕ} (s L : ℕ) (h : s + L ≤ t)
    (w : Fin (t + 1) → V) (i : Fin (L + 1)) :
    walkSegment s L h w i = w ⟨s + i.1, by omega⟩ := by rfl

private def walkGlue (s r : ℕ) (w₁ : Fin (s + 1) → V) (tail : Fin r → V) :
    Fin (s + r + 1) → V :=
  fun i => if h : i.1 ≤ s then w₁ ⟨i.1, by omega⟩ else tail ⟨i.1 - (s + 1), by omega⟩

private def walkSplitEquiv (s r : ℕ) :
    (Fin (s + 1) → V) × (Fin r → V) ≃ (Fin (s + r + 1) → V) where
  toFun p := walkGlue s r p.1 p.2
  invFun w := (walkSegment 0 s (by omega) w, fun j => w ⟨s + 1 + j.1, by omega⟩)
  left_inv := fun ⟨w₁, tail⟩ => by
    ext i
    · simp only [walkSegment_apply, walkGlue, Nat.zero_add]
      split_ifs with h <;> [rfl; exact absurd (Nat.le_of_lt_succ i.2) h]
    · simp only [walkGlue]
      split_ifs with h <;> [omega; (congr 1; ext; dsimp; omega)]
  right_inv w := by
    ext i; dsimp [walkGlue]
    split_ifs with h <;> [simp [walkSegment_apply]; (congr 1; ext; dsimp; omega)]

private theorem walkSegment_walkGlue_left (s r : ℕ) (w₁ : Fin (s + 1) → V) (tail : Fin r → V) :
    walkSegment 0 s (by omega) (walkGlue s r w₁ tail) = w₁ := by
  ext i; simp only [walkSegment_apply, walkGlue, Nat.zero_add]
  split_ifs with h <;> [rfl; exact absurd (Nat.le_of_lt_succ i.2) h]

private theorem walkSegment_walkGlue_right (s r : ℕ) (w₁ : Fin (s + 1) → V) (tail : Fin r → V) :
    walkSegment s r (by omega) (walkGlue s r w₁ tail) =
      Fin.cons (α := fun _ => V) (w₁ (Fin.last s)) tail := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [walkSegment_apply, walkGlue, Fin.val_zero, add_zero, le_refl, ↓reduceDIte,
      Fin.cons_zero]; rfl
  · simp only [walkSegment_apply, walkGlue, Fin.val_succ, Fin.cons_succ]
    split_ifs with h <;> [omega; (congr 1; ext; dsimp; omega)]

private theorem walkWeight_walkGlue [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (s r : ℕ)
    (w₁ : Fin (s + 1) → V) (tail : Fin r → V) :
    walkWeight G v₀ (walkGlue s r w₁ tail) =
      walkWeight G v₀ w₁ *
        walkWeight G (w₁ (Fin.last s)) (Fin.cons (α := fun _ => V) (w₁ (Fin.last s)) tail) := by
  simp only [walkWeight_def]
  have h0 : walkGlue s r w₁ tail 0 = w₁ 0 := by
    simp only [walkGlue, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; rfl
  have hcons0 : Fin.cons (α := fun _ => V) (w₁ (Fin.last s)) tail 0 = w₁ (Fin.last s) := by simp
  simp only [h0, hcons0, ↓reduceIte, one_mul]
  rw [Fin.prod_univ_add, mul_assoc]
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : walkGlue s r w₁ tail (Fin.castAdd r i).castSucc = w₁ i.castSucc := by
      simp only [walkGlue, Fin.val_castSucc, Fin.val_castAdd]; split_ifs with h <;> [rfl; omega]
    have h2 : walkGlue s r w₁ tail (Fin.castAdd r i).succ = w₁ i.succ := by
      simp only [walkGlue, Fin.val_succ, Fin.val_castAdd]; split_ifs with h <;> [rfl; omega]
    rw [h1, h2]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : walkGlue s r w₁ tail (Fin.natAdd s j).castSucc =
        Fin.cons (α := fun _ => V) (w₁ (Fin.last s)) tail j.castSucc := by
      rw [show (Fin.natAdd s j).castSucc = (⟨s + j.1, by omega⟩ : Fin (s + r + 1)) by ext; simp]
      simpa [walkSegment_apply] using
        congrArg (fun f => f j.castSucc) (walkSegment_walkGlue_right s r w₁ tail)
    have h2 : walkGlue s r w₁ tail (Fin.natAdd s j).succ =
        Fin.cons (α := fun _ => V) (w₁ (Fin.last s)) tail j.succ := by
      rw [show (Fin.natAdd s j).succ = (⟨s + (j.1 + 1), by omega⟩ : Fin (s + r + 1)) by
        ext; simp; omega]
      simpa [walkSegment_apply] using
        congrArg (fun f => f j.succ) (walkSegment_walkGlue_right s r w₁ tail)
    rw [h1, h2]

private theorem sum_walkWeight_split [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) (s r : ℕ)
    (f : (Fin (s + 1) → V) → (Fin (r + 1) → V) → ℝ) :
    ∑ w : Fin (s + r + 1) → V,
        walkWeight G v₀ w *
          f (walkSegment 0 s (by omega) w) (walkSegment s r (by omega) w) =
      ∑ w₁ : Fin (s + 1) → V, walkWeight G v₀ w₁ *
        ∑ w₂ : Fin (r + 1) → V, walkWeight G (w₁ (Fin.last s)) w₂ * f w₁ w₂ := by
  rw [← Equiv.sum_comp (walkSplitEquiv s r), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [Finset.mul_sum]
  let e₂ : V × (Fin r → V) ≃ (Fin (r + 1) → V) :=
    { toFun := fun p => Fin.cons (α := fun _ => V) p.1 p.2
      invFun := fun w₂ => (w₂ 0, Fin.tail w₂)
      left_inv := fun ⟨v, tail⟩ => by ext <;> simp [Fin.tail]
      right_inv := fun w₂ => Fin.cons_self_tail w₂ }
  rw [← Equiv.sum_comp e₂, Fintype.sum_prod_type, Finset.sum_eq_single (w₁ (Fin.last s))]
  · refine Finset.sum_congr rfl fun tail _ => ?_
    change walkWeight G v₀ (walkGlue s r w₁ tail) *
        f (walkSegment 0 s (by omega) (walkGlue s r w₁ tail))
          (walkSegment s r (by omega) (walkGlue s r w₁ tail)) =
      walkWeight G v₀ w₁ *
        (walkWeight G (w₁ (Fin.last s)) (Fin.cons (α := fun _ => V) (w₁ (Fin.last s)) tail) *
          f w₁ (Fin.cons (α := fun _ => V) (w₁ (Fin.last s)) tail))
    rw [walkWeight_walkGlue, walkSegment_walkGlue_left, walkSegment_walkGlue_right, mul_assoc]
  · intro v _ hv
    refine Finset.sum_eq_zero fun tail _ => ?_
    have h0 : walkWeight G (w₁ (Fin.last s)) (e₂ (v, tail)) = 0 := by
      rw [walkWeight_def]; simp [e₂, hv]
    rw [h0, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sum_walkWeight_split_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) {t s r : ℕ} (h : s + r = t)
    (f : (Fin (s + 1) → V) → (Fin (r + 1) → V) → ℝ) :
    ∑ w : Fin (t + 1) → V,
        walkWeight G v₀ w *
          f (walkSegment 0 s (by omega) w) (walkSegment s r (by omega) w) =
      ∑ w₁ : Fin (s + 1) → V, walkWeight G v₀ w₁ *
        ∑ w₂ : Fin (r + 1) → V, walkWeight G (w₁ (Fin.last s)) w₂ * f w₁ w₂ := by
  subst h; exact sum_walkWeight_split G v₀ s r f

private theorem sum_walkWeight_eq_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v)
    (v₀ : V) (t : ℕ) :
    ∑ w : Fin (t + 1) → V, walkWeight G v₀ w = 1 := by
  have h := rwProb_true G hd v₀ t; rw [rwProb_def] at h; simpa using h

private theorem rwProb_drop_suffix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v)
    {t m : ℕ} (hm : m ≤ t) (P : (Fin (m + 1) → V) → Prop) (v₀ : V) :
    rwProb G v₀ t (fun w => P (walkSegment 0 m (by omega) w)) = rwProb G v₀ m P := by
  classical
  rw [rwProb_def, rwProb_def]
  have hsplit : m + (t - m) = t := by omega
  let g : (Fin (m + 1) → V) → (Fin (t - m + 1) → V) → ℝ := fun w₁ _ => if P w₁ then 1 else 0
  have hrew :
      (∑ w : Fin (t + 1) → V,
          if P (walkSegment 0 m (by omega) w) then walkWeight G v₀ w else 0) =
      ∑ w : Fin (t + 1) → V,
        walkWeight G v₀ w *
          g (walkSegment 0 m (by omega) w) (walkSegment m (t - m) (by omega) w) :=
    Finset.sum_congr rfl fun _ _ => by dsimp only [g]; split_ifs <;> ring
  rw [hrew, sum_walkWeight_split_eq G v₀ hsplit g]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  dsimp only [g]
  rw [← Finset.sum_mul, sum_walkWeight_eq_one G hd, one_mul]
  split_ifs <;> ring

end BipartiteAndWalkHelpers

section ObservationAndCounterexample

variable {V : Type*}

/-- **Observation** (Section 3.2, `main.tex:324-331`): for a `100`-almost-regular bipartite graph
`G` on `n ≥ 100` vertices with bipartition `(A, B)` and mixing time `k`, taking `k' = oddStep k`
steps from any vertex in `B` reaches every `a ∈ A` with probability at least
`1 / (100 n) ≥ 10⁻⁵ / |A|`, and symmetrically from `A` into `B` with probability at least
`1 / (100 n) ≥ 10⁻⁵ / |B|`. -/
theorem obs_randomwalk_step_lower [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {k : ℕ}
    (hn : 100 ≤ Fintype.card V)
    (hreg : IsKAlmostRegular G 100) (hmix : HasMixingTime G A B k) :
    (∀ v ∈ B, ∀ a ∈ A,
      (10 : ℝ) ^ (-5 : ℝ) / (A.card : ℝ) ≤ 1 / (100 * (Fintype.card V : ℝ)) ∧
      1 / (100 * (Fintype.card V : ℝ)) ≤ ((walkMatrix G) ^ oddStep k) v a) ∧
    (∀ v ∈ A, ∀ b ∈ B,
      (10 : ℝ) ^ (-5 : ℝ) / (B.card : ℝ) ≤ 1 / (100 * (Fintype.card V : ℝ)) ∧
      1 / (100 * (Fintype.card V : ℝ)) ≤ ((walkMatrix G) ^ oddStep k) v b) := by
  have hmix_raw := hmix; rw [hasMixingTime_def] at hmix_raw
  obtain ⟨hbip, hdisj, hcov, hd, _⟩ := hmix_raw
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hA_card, hB_card⟩ := bipart_card_le_mul_part G hbip hdisj hcov hne hd hreg
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have h100_le : (100 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have h10_neg5 : (10 : ℝ) ^ (-5 : ℝ) = 1 / (100000 : ℝ) := by
    rw [show (-5 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hmix_symm : HasMixingTime G B A k := hasMixingTime_symm G hmix
  refine ⟨fun v hv a ha => ⟨?_, ?_⟩, fun v hv b hb => ⟨?_, ?_⟩⟩
  · rw [h10_neg5, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (Fintype.card V : ℝ) ≤ 101 * (A.card : ℝ) by exact_mod_cast hA_card]
  · exact mixing_time_point_lower G (by norm_num) h100_le hreg hmix_symm (le_oddStep k)
      hv (Or.inr ⟨oddStep_odd k, ha⟩)
  · rw [h10_neg5, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (Fintype.card V : ℝ) ≤ 101 * (B.card : ℝ) by exact_mod_cast hB_card]
  · exact mixing_time_point_lower G (by norm_num) h100_le hreg hmix (le_oddStep k)
      hv (Or.inr ⟨oddStep_odd k, hb⟩)

/-- **Counterexample to the literal statement of Lemma 3.4** (`main.tex:334-337`): without the
lower bound `2 * oddStep k ≤ t`, the literal inequality fails on `K_{50, 50}` with `k = 1`,
`t = 1`, `v₀ = Sum.inl 0`, and `X = A`, because every length-`1` walk starting in `A` lands in
`B` and hence `sampledWalkVertices 1 1 w ∩ A = ∅` with probability `1 > exp(-1 / (2 · 10⁹))`. -/
theorem lemma_randomwalkintersection_counterexample :
    let G : SimpleGraph (Fin 50 ⊕ Fin 50) := completeBipartiteGraph (Fin 50) (Fin 50)
    let _ : DecidableRel G.Adj := fun u v =>
      inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))
    let A : Finset (Fin 50 ⊕ Fin 50) := Finset.univ.image Sum.inl
    let B : Finset (Fin 50 ⊕ Fin 50) := Finset.univ.image Sum.inr
    G.Connected ∧
    IsKAlmostRegular G 100 ∧
    HasMixingTime G A B 1 ∧
    1 ≤ 10 * Fintype.card (Fin 50 ⊕ Fin 50) ∧
    ¬ (rwProb G (Sum.inl 0) 1 (fun w =>
        ((sampledWalkVertices 1 1 w ∩ A).card : ℝ) ≤
          ((A.card : ℝ) * (1 : ℝ)) /
            (10 ^ 9 * (1 : ℝ) * (Fintype.card (Fin 50 ⊕ Fin 50) : ℝ))) ≤
      Real.exp (-(((A.card : ℝ) * (1 : ℝ)) /
        (10 ^ 9 * (1 : ℝ) * (Fintype.card (Fin 50 ⊕ Fin 50) : ℝ))))) := by
  intro G inst A B
  have hadj_iff : ∀ u v : Fin 50 ⊕ Fin 50,
      G.Adj u v ↔ (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := fun _ _ => Iff.rfl
  have hmemA : ∀ x : Fin 50 ⊕ Fin 50, x ∈ A ↔ x.isLeft := fun x => by cases x <;> simp [A]
  have hmemB : ∀ x : Fin 50 ⊕ Fin 50, x ∈ B ↔ x.isRight := fun x => by cases x <;> simp [B]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hA hB => by
    rw [hmemA] at hA; rw [hmemB] at hB; cases x <;> simp at hA hB
  have hcov : A ∪ B = Finset.univ := by
    ext x; simp only [Finset.mem_union, hmemA, hmemB, Finset.mem_univ, iff_true]; cases x <;> simp
  have hbip : G.IsBipartiteWith (A : Set (Fin 50 ⊕ Fin 50)) (B : Set (Fin 50 ⊕ Fin 50)) :=
    ⟨Finset.disjoint_coe.mpr hdisj, fun u v h => by simpa [hmemA, hmemB] using (hadj_iff u v).mp h⟩
  have hcardV : Fintype.card (Fin 50 ⊕ Fin 50) = 100 := by decide
  have hcardA : A.card = 50 := by
    dsimp [A]; rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
    exact Fintype.card_fin 50
  have hcardB : B.card = 50 := by
    dsimp [B]; rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
    exact Fintype.card_fin 50
  have hdeg : ∀ v : Fin 50 ⊕ Fin 50, G.degree v = 50 := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases v with
    | inl i =>
      rw [show G.neighborFinset (Sum.inl i) = B by
        ext u; simp [SimpleGraph.mem_neighborFinset, hadj_iff, hmemB], hcardB]
    | inr j =>
      rw [show G.neighborFinset (Sum.inr j) = A by
        ext u; simp [SimpleGraph.mem_neighborFinset, hadj_iff, hmemA], hcardA]
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl 0, fun x => ?_⟩
    cases x with
    | inl i =>
      exact (show G.Adj (Sum.inl 0) (Sum.inr 0) by simp [hadj_iff]).reachable.trans
        (show G.Adj (Sum.inr 0) (Sum.inl i) by simp [hadj_iff]).reachable
    | inr j => exact (show G.Adj (Sum.inl 0) (Sum.inr j) by simp [hadj_iff]).reachable
  have hreg : IsKAlmostRegular G 100 := by
    rw [isKAlmostRegular_iff]
    obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
    obtain ⟨v₂, hv₂⟩ := G.exists_minimal_degree_vertex
    rw [hv₁, hv₂, hdeg v₁, hdeg v₂]; norm_num
  have hedge : G.edgeFinset.card = 2500 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul] at hsum; omega
  have hmix : HasMixingTime G A B 1 := by
    rw [hasMixingTime_def]
    refine ⟨hbip, hdisj, hcov, fun v => by rw [hdeg v]; omega, fun v u => ?_⟩
    rw [pow_one, walkMatrix_apply, hdeg v, hdeg u, hedge]
    rcases v with i | i <;> rcases u with j | j <;> simp [hadj_iff, hmemA] <;> norm_num
  refine ⟨hconn, hreg, hmix, by omega, ?_⟩
  have hprob_eq_one :
      rwProb G (Sum.inl 0) 1 (fun w =>
        ((sampledWalkVertices 1 1 w ∩ A).card : ℝ) ≤
          ((A.card : ℝ) * (1 : ℝ)) /
            (10 ^ 9 * (1 : ℝ) * (Fintype.card (Fin 50 ⊕ Fin 50) : ℝ))) = 1 := by
    have htrue := rwProb_true G (fun v => by rw [hdeg v]; omega) (Sum.inl 0) 1
    apply le_antisymm ((rwProb_mono G _ _ fun _ _ => trivial).trans_eq htrue)
    calc (1 : ℝ) = rwProb G (Sum.inl 0) 1 (fun _ => True) := htrue.symm
      _ ≤ rwProb G (Sum.inl 0) 1 _ := by
          classical
          rw [rwProb_def, rwProb_def]
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hpos : 0 < walkWeight G (Sum.inl 0) w
          · obtain ⟨hw0, hadj1⟩ := walkWeight_pos_adj G hpos
            have hw1B : w ⟨1, by omega⟩ ∈ B := by
              have hadj' : G.Adj (Sum.inl 0) (w ⟨1, by omega⟩) := by
                simpa [Fin.castSucc, Fin.succ, hw0] using hadj1 ⟨0, by omega⟩
              exact (hmemB _).mpr (by simpa [hadj_iff] using hadj')
            have hemp : sampledWalkVertices 1 1 w ∩ A = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
              obtain ⟨hxS, hxA⟩ := Finset.mem_inter.mp hx
              rw [sampledWalkVertices_def] at hxS
              obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hxS
              dsimp only at hxA
              have hodd1 : oddStep 1 = 1 := by rw [oddStep_def]; norm_num
              have hi1 : i = 1 := by simp only [hodd1, Nat.div_one, Finset.mem_Icc] at hi; omega
              have hidx : (⟨i * oddStep 1, by
                  have h1 := (Finset.mem_Icc.mp hi).2
                  have := (Nat.mul_le_mul_right (oddStep 1) h1).trans
                    (Nat.div_mul_le_self 1 (oddStep 1)); omega⟩ : Fin 2) = ⟨1, by omega⟩ := by
                ext; simp [hi1, hodd1]
              rw [hidx] at hxA; exact Finset.disjoint_right.mp hdisj hw1B hxA
            have hcond : ((sampledWalkVertices 1 1 w ∩ A).card : ℝ) ≤
                ((A.card : ℝ) * (1 : ℝ)) /
                  (10 ^ 9 * (1 : ℝ) * (Fintype.card (Fin 50 ⊕ Fin 50) : ℝ)) := by
              rw [hemp, Finset.card_empty, Nat.cast_zero, hcardA, hcardV]; norm_num
            simp only [↓reduceIte, hcond, le_rfl]
          · have h0 : walkWeight G (Sum.inl 0) w = 0 :=
              le_antisymm (not_lt.mp hpos) (walkWeight_nonneg G (Sum.inl 0) w)
            simp [h0]
  rw [hprob_eq_one, hcardA, hcardV]
  have hexp_lt : Real.exp (-(((50 : ℝ) * 1) / (10 ^ 9 * 1 * 100))) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

end ObservationAndCounterexample

section WalkIntersection

variable {V : Type*}

private def visitedUpTo [DecidableEq V] (k' m : ℕ) (w : Fin (m * k' + 1) → V) : Finset V :=
  (Finset.Icc 1 m).attach.image fun ⟨j, hj⟩ =>
    w ⟨j * k', Nat.lt_succ_of_le (Nat.mul_le_mul_right k' (Finset.mem_Icc.mp hj).2)⟩

private theorem visitedUpTo_zero [DecidableEq V] (k' : ℕ) (w : Fin (0 * k' + 1) → V) :
    visitedUpTo k' 0 w = ∅ := by simp [visitedUpTo]

private theorem visitedUpTo_succ [DecidableEq V] (k' m : ℕ) (w : Fin ((m + 1) * k' + 1) → V) :
    visitedUpTo k' (m + 1) w =
      insert (walkSegment (m * k') k' (by rw [Nat.add_mul, one_mul]) w (Fin.last k'))
        (visitedUpTo k' m (walkSegment 0 (m * k') (by rw [zero_add, Nat.add_mul, one_mul]; omega)
          w)) := by
  ext v
  simp only [visitedUpTo, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_Icc, walkSegment_apply, Fin.val_last, Nat.zero_add]
  constructor
  · rintro ⟨j, ⟨hj1, hjm⟩, rfl⟩
    by_cases hjeq : j = m + 1
    · left; subst hjeq; congr 1; ext; dsimp; ring
    · right; exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
  · rintro (rfl | ⟨j, ⟨hj1, hjm⟩, rfl⟩)
    · exact ⟨m + 1, ⟨by omega, le_rfl⟩, by congr 1; ext; dsimp; ring⟩
    · exact ⟨j, ⟨hj1, by omega⟩, rfl⟩

private theorem sampledWalkVertices_eq_visitedUpTo [DecidableEq V] (k t : ℕ)
    (w : Fin (t + 1) → V) :
    sampledWalkVertices k t w =
      visitedUpTo (oddStep k) (t / oddStep k)
        (walkSegment 0 (t / oddStep k * oddStep k)
          (by simpa using Nat.div_mul_le_self t (oddStep k)) w) := by
  ext v
  simp only [sampledWalkVertices_def, visitedUpTo, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, walkSegment_apply, Nat.zero_add]

private noncomputable def walkSupermart [DecidableEq V] (k' : ℕ) (X₀ : Finset V) (J : Finset ℕ)
    (C p₀ : ℝ) (m : ℕ) (w : Fin (m * k' + 1) → V) : ℝ :=
  if ((visitedUpTo k' m w ∩ X₀).card : ℝ) ≤ C then
    Real.exp (-Real.log 2 * ((visitedUpTo k' m w ∩ X₀).card : ℝ) +
      ((J.filter (· ≤ m)).card : ℝ) * (p₀ / 2))
  else 0

private theorem walkSupermart_nonneg [DecidableEq V] (k' : ℕ) (X₀ : Finset V) (J : Finset ℕ)
    (C p₀ : ℝ) (m : ℕ) (w : Fin (m * k' + 1) → V) :
    0 ≤ walkSupermart k' X₀ J C p₀ m w := by
  unfold walkSupermart; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]

private theorem walkSupermart_step_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {k L : ℕ}
    (hn : 100 ≤ Fintype.card V) (hreg : IsKAlmostRegular G 100) (hmix : HasMixingTime G A B k)
    (v₀ : V) (X X₀ : Finset V) (hX₀_A : X₀ ⊆ A) (hX₀_half : (X.card : ℝ) / 2 ≤ (X₀.card : ℝ))
    {C p₀ : ℝ} (hC_le : C ≤ (X.card : ℝ) / 4)
    (hp₀_eq : p₀ = (X.card : ℝ) / (400 * (Fintype.card V : ℝ))) (m : ℕ) :
    let k' := oddStep k
    let J : Finset ℕ :=
      if v₀ ∈ A then (Finset.Icc 1 L).filter (fun j => Even j)
      else (Finset.Icc 1 L).filter (fun j => Odd j)
    ∑ w : Fin ((m + 1) * k' + 1) → V,
        walkWeight G v₀ w * walkSupermart k' X₀ J C p₀ (m + 1) w ≤
      ∑ w₁ : Fin (m * k' + 1) → V,
        walkWeight G v₀ w₁ * walkSupermart k' X₀ J C p₀ m w₁ := by
  intro k' J
  have hmix_raw := hmix; rw [hasMixingTime_def] at hmix_raw
  obtain ⟨hbip, hdisj, hcov, hd, _⟩ := hmix_raw
  have hobs := (obs_randomwalk_step_lower G hn hreg hmix).1
  have hk'_odd : Odd k' := oddStep_odd k
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hstep_eq : m * k' + k' = (m + 1) * k' := by ring
  let stepFn : (Fin (m * k' + 1) → V) → (Fin (k' + 1) → V) → ℝ := fun w₁ w₂ =>
    if ((insert (w₂ (Fin.last k')) (visitedUpTo k' m w₁) ∩ X₀).card : ℝ) ≤ C then
      Real.exp (-Real.log 2 *
        ((insert (w₂ (Fin.last k')) (visitedUpTo k' m w₁) ∩ X₀).card : ℝ) +
        ((J.filter (· ≤ m + 1)).card : ℝ) * (p₀ / 2))
    else 0
  have hΦ_split :
      ∑ w : Fin ((m + 1) * k' + 1) → V,
          walkWeight G v₀ w * walkSupermart k' X₀ J C p₀ (m + 1) w =
        ∑ w₁ : Fin (m * k' + 1) → V, walkWeight G v₀ w₁ *
          ∑ w₂ : Fin (k' + 1) → V, walkWeight G (w₁ (Fin.last (m * k'))) w₂ * stepFn w₁ w₂ := by
    have hrew :
        (∑ w : Fin ((m + 1) * k' + 1) → V,
          walkWeight G v₀ w * walkSupermart k' X₀ J C p₀ (m + 1) w) =
        ∑ w : Fin ((m + 1) * k' + 1) → V,
          walkWeight G v₀ w *
            stepFn (walkSegment 0 (m * k') (by omega) w)
              (walkSegment (m * k') k' (by omega) w) :=
      Finset.sum_congr rfl fun w _ => by
        dsimp only [walkSupermart, stepFn]; simp only [visitedUpTo_succ k' m w]
    rw [hrew, sum_walkWeight_split_eq G v₀ hstep_eq stepFn]
  rw [hΦ_split]
  refine Finset.sum_le_sum fun w₁ _ => ?_
  by_cases hw1_pos : 0 < walkWeight G v₀ w₁
  · refine mul_le_mul_of_nonneg_left ?_ hw1_pos.le
    set Zm : ℝ := ((visitedUpTo k' m w₁ ∩ X₀).card : ℝ)
    have hmono_Z : ∀ w₂ : Fin (k' + 1) → V,
        Zm ≤ ((insert (w₂ (Fin.last k')) (visitedUpTo k' m w₁) ∩ X₀).card : ℝ) := fun w₂ => by
      dsimp [Zm]
      exact_mod_cast Finset.card_le_card
        (Finset.inter_subset_inter_right (Finset.subset_insert _ _))
    by_cases hmemJ : m + 1 ∈ J
    · have hJ_succ : ((J.filter (· ≤ m + 1)).card : ℝ) = ((J.filter (· ≤ m)).card : ℝ) + 1 := by
        have hset : J.filter (· ≤ m + 1) = insert (m + 1) (J.filter (· ≤ m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hj, hle⟩ => if h : j = m + 1 then Or.inl h else Or.inr ⟨hj, by omega⟩,
            fun h => h.elim (fun he => by subst he; exact ⟨hmemJ, le_rfl⟩)
              (fun ⟨hj, hle⟩ => ⟨hj, by omega⟩)⟩
        have hnot : m + 1 ∉ J.filter (· ≤ m) := by simp only [Finset.mem_filter]; omega
        rw [hset, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
      by_cases hZle : Zm ≤ C
      · let U : Finset V := X₀ \ visitedUpTo k' m w₁
        have hU_card : (X.card : ℝ) / 4 ≤ (U.card : ℝ) := by
          have hpart : U.card + (visitedUpTo k' m w₁ ∩ X₀).card = X₀.card := by
            have hdU : Disjoint U (visitedUpTo k' m w₁ ∩ X₀) :=
              Finset.disjoint_left.mpr fun _ hU hI =>
                (Finset.mem_sdiff.mp hU).2 (Finset.mem_inter.mp hI).1
            rw [← Finset.card_union_of_disjoint hdU]
            congr 1; ext x; simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            tauto
          have hpartR : (U.card : ℝ) + Zm = (X₀.card : ℝ) := by dsimp [Zm]; exact_mod_cast hpart
          linarith
        have hv_memB : w₁ (Fin.last (m * k')) ∈ B := by
          have hnotA : w₁ (Fin.last (m * k')) ∉ A := by
            rw [walkWeight_pos_mem_bipart G hbip hdisj hw1_pos (Fin.last (m * k'))]
            simp only [Fin.val_last]; dsimp [J] at hmemJ
            by_cases hv₀A : v₀ ∈ A
            · simp only [hv₀A, ↓reduceIte, Finset.mem_filter, Finset.mem_Icc] at hmemJ ⊢
              rw [add_zero]; rcases hmemJ.2 with ⟨r, hr⟩
              exact Nat.not_even_iff_odd.mpr ((show Odd m from ⟨r - 1, by omega⟩).mul hk'_odd)
            · simp only [hv₀A, ↓reduceIte, Finset.mem_filter, Finset.mem_Icc] at hmemJ ⊢
              rcases hmemJ.2 with ⟨r, hr⟩
              rw [Nat.even_add_one]
              exact not_not.mpr ((show Even m from ⟨r, by omega⟩).mul_right k')
          exact (Finset.mem_union.mp (hcov.symm ▸ Finset.mem_univ _)).resolve_left hnotA
        have hprob_U : p₀ ≤ rwProb G (w₁ (Fin.last (m * k'))) k'
            (fun w₂ => w₂ (Fin.last k') ∈ U) := by
          rw [rwProb_last_mem_eq_sum_pow]
          have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
            exact_mod_cast (by omega : 0 < Fintype.card V)
          calc p₀ = ((X.card : ℝ) / 4) / (100 * (Fintype.card V : ℝ)) := by rw [hp₀_eq]; ring
            _ ≤ (U.card : ℝ) / (100 * (Fintype.card V : ℝ)) :=
                div_le_div_of_nonneg_right hU_card (by positivity)
            _ = ∑ _u ∈ U, (1 / (100 * (Fintype.card V : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            _ ≤ ∑ u ∈ U, ((walkMatrix G) ^ k') (w₁ (Fin.last (m * k'))) u :=
                Finset.sum_le_sum fun u hu =>
                  (hobs _ hv_memB u (hX₀_A (Finset.mem_sdiff.mp hu).1)).2
        have hΦm_nn := walkSupermart_nonneg k' X₀ J C p₀ m w₁
        have hΦm_eq : walkSupermart k' X₀ J C p₀ m w₁ =
            Real.exp (-Real.log 2 * Zm + ((J.filter (· ≤ m)).card : ℝ) * (p₀ / 2)) := by
          unfold walkSupermart; exact ite_eq_left_iff.mpr fun h => absurd hZle h
        have hpt : ∀ w₂ : Fin (k' + 1) → V,
            stepFn w₁ w₂ ≤ walkSupermart k' X₀ J C p₀ m w₁ * Real.exp (p₀ / 2) *
              (1 - if w₂ (Fin.last k') ∈ U then (1 / 2 : ℝ) else 0) := fun w₂ => by
          dsimp only [stepFn]
          split_ifs with hle hmemU
          · have hins : insert (w₂ (Fin.last k')) (visitedUpTo k' m w₁) ∩ X₀ =
                insert (w₂ (Fin.last k')) (visitedUpTo k' m w₁ ∩ X₀) := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hx, hx0⟩ => hx.elim Or.inl fun h => Or.inr ⟨h, hx0⟩,
                fun h => h.elim (fun he => ⟨Or.inl he, he ▸ (Finset.mem_sdiff.mp hmemU).1⟩)
                  (fun ⟨hx, hx0⟩ => ⟨Or.inr hx, hx0⟩)⟩
            have hnotI : w₂ (Fin.last k') ∉ visitedUpTo k' m w₁ ∩ X₀ := fun h =>
              (Finset.mem_sdiff.mp hmemU).2 (Finset.mem_inter.mp h).1
            have hcard_inc :
                ((insert (w₂ (Fin.last k')) (visitedUpTo k' m w₁) ∩ X₀).card : ℝ) = Zm + 1 := by
              rw [hins, Finset.card_insert_of_notMem hnotI, Nat.cast_add, Nat.cast_one]
            rw [hcard_inc, hJ_succ, hΦm_eq]
            have hhalf : Real.exp (-Real.log 2) = 1 - (1 / 2 : ℝ) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
            rw [← hhalf, ← Real.exp_add, ← Real.exp_add]
            exact le_of_eq (congrArg Real.exp (by ring))
          · rw [hJ_succ, hΦm_eq, sub_zero, mul_one, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by have := hmono_Z w₂; nlinarith)
          · exact mul_nonneg (mul_nonneg hΦm_nn (Real.exp_pos _).le) (by norm_num)
          · rw [sub_zero, mul_one]; exact mul_nonneg hΦm_nn (Real.exp_pos _).le
        have hsum_eq1 := sum_walkWeight_eq_one G hd (w₁ (Fin.last (m * k'))) k'
        calc ∑ w₂ : Fin (k' + 1) → V, walkWeight G (w₁ (Fin.last (m * k'))) w₂ * stepFn w₁ w₂
            ≤ ∑ w₂ : Fin (k' + 1) → V, walkWeight G (w₁ (Fin.last (m * k'))) w₂ *
                (walkSupermart k' X₀ J C p₀ m w₁ * Real.exp (p₀ / 2) *
                  (1 - if w₂ (Fin.last k') ∈ U then (1 / 2 : ℝ) else 0)) :=
              Finset.sum_le_sum fun w₂ _ =>
                mul_le_mul_of_nonneg_left (hpt w₂) (walkWeight_nonneg G _ w₂)
          _ = walkSupermart k' X₀ J C p₀ m w₁ * Real.exp (p₀ / 2) *
                ((∑ w₂ : Fin (k' + 1) → V, walkWeight G (w₁ (Fin.last (m * k'))) w₂) -
                  (1 / 2 : ℝ) *
                    rwProb G (w₁ (Fin.last (m * k'))) k' (fun w₂ => w₂ (Fin.last k') ∈ U)) := by
              rw [rwProb_def, mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum,
                ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun w₂ _ => by split_ifs <;> ring
          _ = walkSupermart k' X₀ J C p₀ m w₁ * Real.exp (p₀ / 2) *
                (1 - (1 / 2 : ℝ) *
                  rwProb G (w₁ (Fin.last (m * k'))) k' (fun w₂ => w₂ (Fin.last k') ∈ U)) := by
              rw [hsum_eq1]
          _ ≤ walkSupermart k' X₀ J C p₀ m w₁ * Real.exp (p₀ / 2) * (1 - p₀ / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hΦm_nn (Real.exp_pos _).le)
          _ ≤ walkSupermart k' X₀ J C p₀ m w₁ * Real.exp (p₀ / 2) * Real.exp (-p₀ / 2) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-p₀ / 2)])
                (mul_nonneg hΦm_nn (Real.exp_pos _).le)
          _ = walkSupermart k' X₀ J C p₀ m w₁ := by
              rw [mul_assoc, ← Real.exp_add, show p₀ / 2 + -p₀ / 2 = 0 by ring, Real.exp_zero,
                mul_one]
      · have hΦm0 : walkSupermart k' X₀ J C p₀ m w₁ = 0 := by
          unfold walkSupermart; exact ite_eq_right_iff.mpr fun h => absurd h hZle
        rw [hΦm0]
        refine (Finset.sum_eq_zero fun w₂ _ => ?_).le
        have hnotle : ¬ (((insert (w₂ (Fin.last k')) (visitedUpTo k' m w₁) ∩ X₀).card : ℝ) ≤
            C) := fun h => hZle ((hmono_Z w₂).trans h)
        dsimp only [stepFn]
        rw [ite_eq_right_iff.mpr fun h => absurd h hnotle, mul_zero]
    · have hJ_same : J.filter (· ≤ m + 1) = J.filter (· ≤ m) := by
        ext j; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hj, hle⟩ => ⟨hj, by have : j ≠ m + 1 := fun h => hmemJ (h ▸ hj); omega⟩,
          fun ⟨hj, hle⟩ => ⟨hj, by omega⟩⟩
      have hpt : ∀ w₂ : Fin (k' + 1) → V, stepFn w₁ w₂ ≤ walkSupermart k' X₀ J C p₀ m w₁ := by
        intro w₂; dsimp only [stepFn, walkSupermart]; rw [hJ_same]
        split_ifs with h1 h2
        · exact Real.exp_le_exp.mpr (by have := hmono_Z w₂; nlinarith)
        · exact absurd ((hmono_Z w₂).trans h1) h2
        · exact (Real.exp_pos _).le
        · exact le_rfl
      calc ∑ w₂ : Fin (k' + 1) → V, walkWeight G (w₁ (Fin.last (m * k'))) w₂ * stepFn w₁ w₂
          ≤ ∑ w₂ : Fin (k' + 1) → V, walkWeight G (w₁ (Fin.last (m * k'))) w₂ *
              walkSupermart k' X₀ J C p₀ m w₁ :=
            Finset.sum_le_sum fun w₂ _ =>
              mul_le_mul_of_nonneg_left (hpt w₂) (walkWeight_nonneg G _ w₂)
        _ = (∑ w₂ : Fin (k' + 1) → V, walkWeight G (w₁ (Fin.last (m * k'))) w₂) *
              walkSupermart k' X₀ J C p₀ m w₁ := (Finset.sum_mul ..).symm
        _ = walkSupermart k' X₀ J C p₀ m w₁ := by rw [sum_walkWeight_eq_one G hd, one_mul]
  · have hw1_zero : walkWeight G v₀ w₁ = 0 :=
      le_antisymm (not_lt.mp hw1_pos) (walkWeight_nonneg G v₀ w₁)
    simp [hw1_zero]

private theorem lemma_randomwalkintersection_half [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {k t : ℕ}
    (hk : 1 ≤ k) (hn : 100 ≤ Fintype.card V)
    (hreg : IsKAlmostRegular G 100) (hmix : HasMixingTime G A B k)
    (ht_lo : 2 * oddStep k ≤ t) (ht_hi : t ≤ 10 * Fintype.card V)
    (v₀ : V) (X X₀ : Finset V) (hX₀_sub : X₀ ⊆ X) (hX₀_A : X₀ ⊆ A)
    (hX₀_half : (X.card : ℝ) / 2 ≤ (X₀.card : ℝ)) :
    rwProb G v₀ t (fun w =>
      ((sampledWalkVertices k t w ∩ X).card : ℝ) ≤
        ((X.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (Fintype.card V : ℝ))) ≤
      Real.exp (-(((X.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (Fintype.card V : ℝ)))) := by
  have hd : ∀ v : V, 0 < G.degree v := ((hasMixingTime_def G A B k) ▸ hmix).2.2.2.1
  set n : ℕ := Fintype.card V
  set k' : ℕ := oddStep k
  set L : ℕ := t / k'
  have hk'_pos : 0 < k' := oddStep_pos k
  have hk'_le : k' ≤ 2 * k := by have := oddStep_le_succ k; omega
  have hL_ge2 : 2 ≤ L := (Nat.le_div_iff_mul_le hk'_pos).mpr ht_lo
  have ht_le_3Lk : t ≤ 3 * L * k := by
    have hlt : t < (L + 1) * k' := by
      have := Nat.lt_mul_div_succ t hk'_pos; rw [mul_comm] at this; exact this
    have h1 : 2 * (L + 1) ≤ 3 * L := by omega
    nlinarith
  let J : Finset ℕ :=
    if v₀ ∈ A then (Finset.Icc 1 L).filter (fun j => Even j)
    else (Finset.Icc 1 L).filter (fun j => Odd j)
  have hJ_sub : J ⊆ Finset.Icc 1 L := by dsimp [J]; split_ifs <;> exact Finset.filter_subset _ _
  have hL_le_3J : L ≤ 3 * J.card := by
    have hhalf_le : L / 2 ≤ J.card := by
      dsimp [J]; split_ifs
      · have hle : (Finset.univ : Finset (Fin (L / 2))).card ≤
            ((Finset.Icc 1 L).filter (fun j => Even j)).card :=
          Finset.card_le_card_of_injOn (fun i => 2 * (i.1 + 1))
            (fun i _ => by
              dsimp only; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨i.1 + 1, by omega⟩⟩))
            (fun _ _ _ _ h => Fin.ext (by dsimp only at h; omega))
        simpa using hle
      · have hle : (Finset.univ : Finset (Fin (L / 2))).card ≤
            ((Finset.Icc 1 L).filter (fun j => Odd j)).card :=
          Finset.card_le_card_of_injOn (fun i => 2 * i.1 + 1)
            (fun i _ => by
              dsimp only; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨i.1, by omega⟩⟩))
            (fun _ _ _ _ h => Fin.ext (by dsimp only at h; omega))
        simpa using hle
    omega
  have ht_le_9Jk : t ≤ 9 * J.card * k := by nlinarith
  set p₀ : ℝ := (X.card : ℝ) / (400 * (n : ℝ))
  set C : ℝ := ((X.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hC_nn : 0 ≤ C := by positivity
  have hC_le : C ≤ (X.card : ℝ) / 4 := by
    have htR : (t : ℝ) ≤ 10 * (n : ℝ) := by exact_mod_cast ht_hi
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h4t : (t : ℝ) * 4 ≤ 10 ^ 9 * (k : ℝ) * (n : ℝ) := by nlinarith
    dsimp [C]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4), mul_assoc]
    exact mul_le_mul_of_nonneg_left h4t (Nat.cast_nonneg _)
  have hmart : ∀ m : ℕ,
      ∑ w : Fin (m * k' + 1) → V, walkWeight G v₀ w * walkSupermart k' X₀ J C p₀ m w ≤ 1 := by
    intro m; induction m with
    | zero =>
      have hJ0 : J.filter (· ≤ 0) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
        have := (Finset.mem_Icc.mp (hJ_sub (Finset.mem_filter.mp hj).1)).1
        have := (Finset.mem_filter.mp hj).2; omega
      have hΦ0 : ∀ w : Fin (0 * k' + 1) → V, walkSupermart k' X₀ J C p₀ 0 w = 1 := fun w => by
        unfold walkSupermart
        simp only [visitedUpTo_zero, Finset.empty_inter, Finset.card_empty, Nat.cast_zero,
          hC_nn, ↓reduceIte, hJ0, mul_zero, zero_mul, add_zero, Real.exp_zero]
      simp_rw [hΦ0, mul_one]; exact (sum_walkWeight_eq_one G hd v₀ (0 * k')).le
    | succ m ih =>
      exact (walkSupermart_step_le G hn hreg hmix v₀ X X₀ hX₀_A hX₀_half hC_le rfl m).trans ih
  have hJL : J.filter (· ≤ L) = J := by
    ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hj => (Finset.mem_Icc.mp (hJ_sub hj)).2
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hprob_Z :
      Real.exp (-Real.log 2 * C + (J.card : ℝ) * (p₀ / 2)) *
        rwProb G v₀ t (fun w => ((sampledWalkVertices k t w ∩ X).card : ℝ) ≤ C) ≤ 1 := by
    classical
    have hLk_le : L * k' ≤ t := Nat.div_mul_le_self t k'
    have hmono_prob :
        rwProb G v₀ t (fun w => ((sampledWalkVertices k t w ∩ X).card : ℝ) ≤ C) ≤
          rwProb G v₀ (L * k') (fun w₁ => ((visitedUpTo k' L w₁ ∩ X₀).card : ℝ) ≤ C) := by
      rw [← rwProb_drop_suffix G hd hLk_le
        (fun w₁ => ((visitedUpTo k' L w₁ ∩ X₀).card : ℝ) ≤ C) v₀]
      refine rwProb_mono G v₀ t fun w hw => ?_
      rw [← sampledWalkVertices_eq_visitedUpTo k t w]
      have hcard_le : (sampledWalkVertices k t w ∩ X₀).card ≤
          (sampledWalkVertices k t w ∩ X).card :=
        Finset.card_le_card (Finset.inter_subset_inter_left hX₀_sub)
      exact (by exact_mod_cast hcard_le : ((sampledWalkVertices k t w ∩ X₀).card : ℝ) ≤ _).trans hw
    calc Real.exp (-Real.log 2 * C + (J.card : ℝ) * (p₀ / 2)) *
            rwProb G v₀ t (fun w => ((sampledWalkVertices k t w ∩ X).card : ℝ) ≤ C)
        ≤ Real.exp (-Real.log 2 * C + (J.card : ℝ) * (p₀ / 2)) *
            rwProb G v₀ (L * k') (fun w₁ => ((visitedUpTo k' L w₁ ∩ X₀).card : ℝ) ≤ C) :=
          mul_le_mul_of_nonneg_left hmono_prob (Real.exp_pos _).le
      _ = ∑ w₁ : Fin (L * k' + 1) → V, walkWeight G v₀ w₁ *
            (if ((visitedUpTo k' L w₁ ∩ X₀).card : ℝ) ≤ C then
              Real.exp (-Real.log 2 * C + (J.card : ℝ) * (p₀ / 2))
            else 0) := by
          rw [rwProb_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ ≤ ∑ w₁ : Fin (L * k' + 1) → V,
            walkWeight G v₀ w₁ * walkSupermart k' X₀ J C p₀ L w₁ := by
          refine Finset.sum_le_sum fun w₁ _ =>
            mul_le_mul_of_nonneg_left ?_ (walkWeight_nonneg G _ _)
          unfold walkSupermart; rw [hJL]
          split_ifs with hle
          · exact Real.exp_le_exp.mpr (by nlinarith)
          · exact le_rfl
      _ ≤ 1 := hmart L
  have hprob_exp :
      rwProb G v₀ t (fun w => ((sampledWalkVertices k t w ∩ X).card : ℝ) ≤ C) ≤
        Real.exp (Real.log 2 * C - (J.card : ℝ) * (p₀ / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hprob_Z
      (Real.exp_pos (Real.log 2 * C - (J.card : ℝ) * (p₀ / 2))).le
    rw [← mul_assoc, ← Real.exp_add, mul_one,
      show Real.log 2 * C - (J.card : ℝ) * (p₀ / 2) +
        (-Real.log 2 * C + (J.card : ℝ) * (p₀ / 2)) = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    exact hmul
  refine hprob_exp.trans (Real.exp_le_exp.mpr ?_)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hJ_lb : (t : ℝ) / (9 * (k : ℝ)) ≤ (J.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hcast : (t : ℝ) ≤ 9 * (J.card : ℝ) * (k : ℝ) := by exact_mod_cast ht_le_9Jk
    linarith
  have hJp_lb : 2 * C ≤ (J.card : ℝ) * (p₀ / 2) := by
    have hp₀_nn : 0 ≤ p₀ / 2 := div_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (by norm_num)
    have hstep1 := mul_le_mul_of_nonneg_right hJ_lb hp₀_nn
    have hstep2 : 2 * C ≤ ((t : ℝ) / (9 * (k : ℝ))) * (p₀ / 2) := by
      have hfrac_nn : 0 ≤ (X.card : ℝ) * (t : ℝ) / ((k : ℝ) * (n : ℝ)) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_pos hk_pos hn_pos).le
      rw [show 2 * C = ((X.card : ℝ) * (t : ℝ) / ((k : ℝ) * (n : ℝ))) * (2 / 10 ^ 9) by
          dsimp [C]; ring,
        show (t : ℝ) / (9 * (k : ℝ)) * (p₀ / 2) =
          ((X.card : ℝ) * (t : ℝ) / ((k : ℝ) * (n : ℝ))) * (1 / 7200) by dsimp [p₀]; ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hfrac_nn
    exact hstep2.trans hstep1
  nlinarith

/-- **Lemma 3.4** (sharp repaired form, `main.tex:334-354`): for a `100`-almost-regular bipartite
graph `G` on `n ≥ 100` vertices with mixing time `k ≥ 1`, any walk length `t` satisfying
`2 * oddStep k ≤ t ≤ 10 n`, any starting vertex `v₀`, and any vertex set `X ⊆ V`, the sampled
vertex set `sampledWalkVertices k t w` intersects `X` in at most `|X| t / (10⁹ k n)` vertices
with probability at most `exp(-|X| t / (10⁹ k n))`. -/
theorem lemma_randomwalkintersection [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {k t : ℕ}
    (hk : 1 ≤ k) (hn : 100 ≤ Fintype.card V)
    (hreg : IsKAlmostRegular G 100) (hmix : HasMixingTime G A B k)
    (ht_lo : 2 * oddStep k ≤ t) (ht_hi : t ≤ 10 * Fintype.card V)
    (v₀ : V) (X : Finset V) :
    rwProb G v₀ t (fun w =>
      ((sampledWalkVertices k t w ∩ X).card : ℝ) ≤
        ((X.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (Fintype.card V : ℝ))) ≤
      Real.exp (-(((X.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (Fintype.card V : ℝ)))) := by
  have hmix_raw := hmix; rw [hasMixingTime_def] at hmix_raw
  obtain ⟨_, hdisj, hcov, hd, _⟩ := hmix_raw
  by_cases hX : X = ∅
  · subst hX
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero]
    exact (rwProb_mono G v₀ t fun _ _ => trivial).trans_eq (rwProb_true G hd v₀ t)
  · have hsplit : (X ∩ A).card + (X ∩ B).card = X.card := by
      have hdAB : Disjoint (X ∩ A) (X ∩ B) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hdAB, ← Finset.inter_union_distrib_left, hcov,
        Finset.inter_univ]
    have hsplitR : ((X ∩ A).card : ℝ) + ((X ∩ B).card : ℝ) = (X.card : ℝ) := by
      exact_mod_cast hsplit
    rcases le_total ((X ∩ B).card : ℝ) ((X ∩ A).card : ℝ) with hle | hle
    · exact lemma_randomwalkintersection_half G hk hn hreg hmix ht_lo ht_hi v₀ X (X ∩ A)
        Finset.inter_subset_left Finset.inter_subset_right (by linarith)
    · exact lemma_randomwalkintersection_half G hk hn hreg (hasMixingTime_symm G hmix)
        ht_lo ht_hi v₀ X (X ∩ B) Finset.inter_subset_left Finset.inter_subset_right (by linarith)

end WalkIntersection

section TwoWalksAndMarkovBridge

variable {V : Type*}

/-- Joint probability of an event `P w₁ w₂` for two independent length-`t` nearest-neighbor
random walks in `G` starting at `v₁` and `v₂`. -/
noncomputable def rwProb2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₁ v₂ : V) (t : ℕ) (P : (Fin (t + 1) → V) → (Fin (t + 1) → V) → Prop) : ℝ :=
  ∑ w₁ : Fin (t + 1) → V, ∑ w₂ : Fin (t + 1) → V,
    by classical exact if P w₁ w₂ then walkWeight G v₁ w₁ * walkWeight G v₂ w₂ else 0

theorem rwProb2_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₁ v₂ : V) (t : ℕ) (P : (Fin (t + 1) → V) → (Fin (t + 1) → V) → Prop)
    [∀ w₁, DecidablePred (P w₁)] :
    rwProb2 G v₁ v₂ t P =
      ∑ w₁ : Fin (t + 1) → V, ∑ w₂ : Fin (t + 1) → V,
        if P w₁ w₂ then walkWeight G v₁ w₁ * walkWeight G v₂ w₂ else 0 := by
  unfold rwProb2
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

theorem rwProb2_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₁ v₂ : V) (t : ℕ) (P : (Fin (t + 1) → V) → (Fin (t + 1) → V) → Prop) :
    0 ≤ rwProb2 G v₁ v₂ t P := by
  classical
  rw [rwProb2_def]
  exact Finset.sum_nonneg fun w₁ _ => Finset.sum_nonneg fun w₂ _ => by
    split_ifs <;> [exact mul_nonneg (walkWeight_nonneg G v₁ w₁) (walkWeight_nonneg G v₂ w₂);
      exact le_rfl]

theorem rwProb2_mono [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₁ v₂ : V) (t : ℕ) {P Q : (Fin (t + 1) → V) → (Fin (t + 1) → V) → Prop}
    (h : ∀ w₁ w₂, P w₁ w₂ → Q w₁ w₂) :
    rwProb2 G v₁ v₂ t P ≤ rwProb2 G v₁ v₂ t Q := by
  classical
  rw [rwProb2_def, rwProb2_def]
  refine Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h w₁ w₂ h1) h2
  · exact mul_nonneg (walkWeight_nonneg G v₁ w₁) (walkWeight_nonneg G v₂ w₂)
  · exact le_rfl

/-- Two-stage bound for `rwProb2`: if `w₁` satisfies `Good` except with probability `≤ q₁`, and
for every good `w₁` the second walk `w₂` satisfies `P w₁ w₂` with probability `≤ q₂` (`0 ≤ q₂`),
then `rwProb2 G v₁ v₂ t P ≤ q₁ + q₂`. -/
theorem rwProb2_le_of_good [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v : V, 0 < G.degree v) (v₁ v₂ : V) (t : ℕ)
    {P : (Fin (t + 1) → V) → (Fin (t + 1) → V) → Prop}
    {Good : (Fin (t + 1) → V) → Prop} {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂)
    (h1 : rwProb G v₁ t (fun w₁ => ¬ Good w₁) ≤ q₁)
    (h2 : ∀ w₁ : Fin (t + 1) → V, Good w₁ → rwProb G v₂ t (fun w₂ => P w₁ w₂) ≤ q₂) :
    rwProb2 G v₁ v₂ t P ≤ q₁ + q₂ := by
  classical
  have hsum_le :
      rwProb2 G v₁ v₂ t P ≤
        ∑ w₁ : Fin (t + 1) → V,
          ((if ¬ Good w₁ then walkWeight G v₁ w₁ else 0) + walkWeight G v₁ w₁ * q₂) := by
    rw [rwProb2_def]
    refine Finset.sum_le_sum fun w₁ _ => ?_
    have hinner :
        (∑ w₂ : Fin (t + 1) → V,
            if P w₁ w₂ then walkWeight G v₁ w₁ * walkWeight G v₂ w₂ else 0) =
          walkWeight G v₁ w₁ * rwProb G v₂ t (fun w₂ => P w₁ w₂) := by
      rw [rwProb_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hinner]
    by_cases hg : Good w₁
    · simp only [hg, not_true_eq_false, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_left (h2 w₁ hg) (walkWeight_nonneg G v₁ w₁)
    · simp only [hg, not_false_eq_true, ↓reduceIte]
      have hle1 : rwProb G v₂ t (fun w₂ => P w₁ w₂) ≤ 1 :=
        (rwProb_mono G v₂ t fun _ _ => trivial).trans_eq (rwProb_true G hd v₂ t)
      nlinarith [walkWeight_nonneg G v₁ w₁]
  calc rwProb2 G v₁ v₂ t P
      ≤ ∑ w₁ : Fin (t + 1) → V,
          ((if ¬ Good w₁ then walkWeight G v₁ w₁ else 0) + walkWeight G v₁ w₁ * q₂) := hsum_le
    _ = rwProb G v₁ t (fun w₁ => ¬ Good w₁) +
          (∑ w₁ : Fin (t + 1) → V, walkWeight G v₁ w₁) * q₂ := by
        rw [Finset.sum_add_distrib, rwProb_def, Finset.sum_mul]
    _ = rwProb G v₁ t (fun w₁ => ¬ Good w₁) + q₂ := by
        rw [sum_walkWeight_eq_one G hd v₁ t, one_mul]
    _ ≤ q₁ + q₂ := by linarith

/-- Markov shift bound for a single contiguous segment of a length-`t` walk. -/
theorem rwProb_segment_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v : V, 0 < G.degree v)
    {t s L : ℕ} (h : s + L ≤ t) {P : (Fin (L + 1) → V) → Prop} {q : ℝ}
    (hq : ∀ v₁ : V, rwProb G v₁ L P ≤ q) (v₀ : V) :
    rwProb G v₀ t (fun w => P (walkSegment s L h w)) ≤ q := by
  classical
  have hfun : (fun w : Fin (t + 1) → V => P (walkSegment s L h w)) =
      fun w => P (walkSegment s L le_rfl (walkSegment 0 (s + L) (by omega) w)) :=
    funext fun w => congrArg P (by ext i; simp [walkSegment_apply])
  rw [hfun, rwProb_drop_suffix G hd h (fun w₁ => P (walkSegment s L le_rfl w₁)) v₀, rwProb_def]
  let g : (Fin (s + 1) → V) → (Fin (L + 1) → V) → ℝ := fun _ w₂ => if P w₂ then 1 else 0
  have hrew2 :
      (∑ w₁ : Fin (s + L + 1) → V,
          if P (walkSegment s L le_rfl w₁) then walkWeight G v₀ w₁ else 0) =
      ∑ w₁ : Fin (s + L + 1) → V,
        walkWeight G v₀ w₁ * g (walkSegment 0 s (by omega) w₁) (walkSegment s L (by omega) w₁) :=
    Finset.sum_congr rfl fun _ _ => by dsimp only [g]; split_ifs <;> ring
  rw [hrew2, sum_walkWeight_split G v₀ s L g]
  calc ∑ w₁ : Fin (s + 1) → V, walkWeight G v₀ w₁ *
        ∑ w₂ : Fin (L + 1) → V, walkWeight G (w₁ (Fin.last s)) w₂ * g w₁ w₂
      = ∑ w₁ : Fin (s + 1) → V, walkWeight G v₀ w₁ * rwProb G (w₁ (Fin.last s)) L P :=
        Finset.sum_congr rfl fun w₁ _ => congrArg _ (by
          rw [rwProb_def]
          exact Finset.sum_congr rfl fun _ _ => by dsimp only [g]; split_ifs <;> ring)
    _ ≤ ∑ w₁ : Fin (s + 1) → V, walkWeight G v₀ w₁ * q :=
        Finset.sum_le_sum fun w₁ _ =>
          mul_le_mul_of_nonneg_left (hq (w₁ (Fin.last s))) (walkWeight_nonneg G v₀ w₁)
    _ = (∑ w₁ : Fin (s + 1) → V, walkWeight G v₀ w₁) * q := (Finset.sum_mul ..).symm
    _ = q := by rw [sum_walkWeight_eq_one G hd v₀ s, one_mul]

/-- Markov two-stage segment-splitting bound for two non-overlapping length-`L` segments
`[a, a + L]` and `[b, b + L]` (`a + L ≤ b`, `b + L ≤ t`) of a single length-`t` walk. -/
theorem rwProb_two_segments_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v : V, 0 < G.degree v)
    {t a b L : ℕ} (hab : a + L ≤ b) (hb : b + L ≤ t)
    {P : (Fin (L + 1) → V) → (Fin (L + 1) → V) → Prop}
    {Good : (Fin (L + 1) → V) → Prop} {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂)
    (h1 : ∀ v₁ : V, rwProb G v₁ L (fun w₁ => ¬ Good w₁) ≤ q₁)
    (h2 : ∀ w₁ : Fin (L + 1) → V, Good w₁ →
      ∀ v₂ : V, rwProb G v₂ L (fun w₂ => P w₁ w₂) ≤ q₂)
    (v₀ : V) :
    rwProb G v₀ t (fun w => P (walkSegment a L (by omega) w) (walkSegment b L hb w)) ≤
      q₁ + q₂ := by
  classical
  have hsplit_ev :=
    (rwProb_mono G v₀ t fun w hw =>
      if hg : Good (walkSegment a L (by omega) w) then Or.inr ⟨hg, hw⟩ else Or.inl hg).trans
      (rwProb_or_le G v₀ t (fun w => ¬ Good (walkSegment a L (by omega) w))
        (fun w => Good (walkSegment a L (by omega) w) ∧
          P (walkSegment a L (by omega) w) (walkSegment b L hb w)))
  have hfirst := rwProb_segment_le G hd (t := t) (s := a) (by omega) h1 v₀
  have hsecond : rwProb G v₀ t (fun w => Good (walkSegment a L (by omega) w) ∧
      P (walkSegment a L (by omega) w) (walkSegment b L hb w)) ≤ q₂ := by
    let Q : (Fin (b + L + 1) → V) → Prop := fun w' =>
      Good (walkSegment a L (by omega) w') ∧
        P (walkSegment a L (by omega) w') (walkSegment b L le_rfl w')
    have hfun : (fun w : Fin (t + 1) → V => Good (walkSegment a L (by omega) w) ∧
        P (walkSegment a L (by omega) w) (walkSegment b L hb w)) =
        fun w => Q (walkSegment 0 (b + L) (by omega) w) := by
      funext w; dsimp only [Q]
      rw [show walkSegment a L (by omega) (walkSegment 0 (b + L) (by omega) w) =
            walkSegment a L (by omega) w by ext i; simp [walkSegment_apply],
        show walkSegment b L le_rfl (walkSegment 0 (b + L) (by omega) w) =
            walkSegment b L hb w by ext i; simp [walkSegment_apply]]
    rw [hfun, rwProb_drop_suffix G hd hb Q v₀, rwProb_def]
    let g : (Fin (b + 1) → V) → (Fin (L + 1) → V) → ℝ := fun w₁ w₂ =>
      if Good (walkSegment a L hab w₁) ∧ P (walkSegment a L hab w₁) w₂ then 1 else 0
    have hrew2 : (∑ w' : Fin (b + L + 1) → V, if Q w' then walkWeight G v₀ w' else 0) =
        ∑ w' : Fin (b + L + 1) → V, walkWeight G v₀ w' *
          g (walkSegment 0 b (by omega) w') (walkSegment b L (by omega) w') := by
      refine Finset.sum_congr rfl fun w' _ => ?_
      dsimp only [Q, g]
      rw [show walkSegment a L hab (walkSegment 0 b (by omega) w') =
          walkSegment a L (by omega) w' by ext i; simp [walkSegment_apply]]
      split_ifs <;> ring
    rw [hrew2, sum_walkWeight_split G v₀ b L g]
    calc ∑ w₁ : Fin (b + 1) → V, walkWeight G v₀ w₁ *
          ∑ w₂ : Fin (L + 1) → V, walkWeight G (w₁ (Fin.last b)) w₂ * g w₁ w₂
        ≤ ∑ w₁ : Fin (b + 1) → V, walkWeight G v₀ w₁ * q₂ := by
          refine Finset.sum_le_sum fun w₁ _ => mul_le_mul_of_nonneg_left ?_
            (walkWeight_nonneg G v₀ w₁)
          dsimp only [g]
          by_cases hg : Good (walkSegment a L hab w₁)
          · have heq : (∑ w₂ : Fin (L + 1) → V, walkWeight G (w₁ (Fin.last b)) w₂ *
                (if Good (walkSegment a L hab w₁) ∧ P (walkSegment a L hab w₁) w₂ then 1 else 0)) =
                rwProb G (w₁ (Fin.last b)) L (fun w₂ => P (walkSegment a L hab w₁) w₂) := by
              rw [rwProb_def]; exact Finset.sum_congr rfl fun _ _ => by simp [hg]
            rw [heq]; exact h2 (walkSegment a L hab w₁) hg (w₁ (Fin.last b))
          · simp [hg, hq₂]
      _ = (∑ w₁ : Fin (b + 1) → V, walkWeight G v₀ w₁) * q₂ := (Finset.sum_mul ..).symm
      _ = q₂ := by rw [sum_walkWeight_eq_one G hd v₀ b, one_mul]
  linarith

end TwoWalksAndMarkovBridge

section StarForestHitsAndManyEdges

variable {V : Type*}

/-- **Claim** (Section 3.3, `main.tex:372-385`): for an `AB`-star-forest `F` with at least
`n / (10⁵ d)` stars, each having at least `d / 10⁷` leaves, and sampling density
`p = t / (10⁹ k n) ≥ 10⁸ / d`, the event that fewer than half of the stars of `F` have at least
`d p / 10⁷` leaves in `sampledWalkVertices k t w` has probability at most
`exp(-(n p) / 10¹³)`. -/
theorem claim_star_forest_leaves_hit [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {k t : ℕ}
    (hk : 1 ≤ k) (hn : 100 ≤ Fintype.card V)
    (hreg : IsKAlmostRegular G 100) (hd : 10 ^ 8 ≤ G.minDegree)
    (hmix : HasMixingTime G A B k)
    (ht_lo : 2 * oddStep k ≤ t) (ht_hi : t ≤ 10 * Fintype.card V)
    (hp : (10 ^ 8 : ℝ) / (G.minDegree : ℝ) ≤
      (t : ℝ) / (10 ^ 9 * (k : ℝ) * (Fintype.card V : ℝ)))
    (F : ABStarForest G A B)
    (hroots : (Fintype.card V : ℝ) / (10 ^ 5 * (G.minDegree : ℝ)) ≤ (F.roots.card : ℝ))
    (hleaves : ∀ r ∈ F.roots, (G.minDegree : ℝ) / (10 ^ 7 : ℝ) ≤ ((F.leaves r).card : ℝ))
    (v₀ : V) :
    let p : ℝ := (t : ℝ) / (10 ^ 9 * (k : ℝ) * (Fintype.card V : ℝ))
    rwProb G v₀ t (fun w =>
      ((F.roots.filter (fun r =>
          (G.minDegree : ℝ) * p / (10 ^ 7 : ℝ) ≤
            ((sampledWalkVertices k t w ∩ F.leaves r).card : ℝ))).card : ℝ) <
        (F.roots.card : ℝ) / 2) ≤
      Real.exp (-((Fintype.card V : ℝ) * p / (10 ^ 13 : ℝ))) := by
  intro p
  set n : ℕ := Fintype.card V
  set d : ℕ := G.minDegree
  set m₀ : ℕ := F.roots.card
  set s : ℕ := (m₀ + 1) / 2
  have hp' : (10 ^ 8 : ℝ) / (d : ℝ) ≤ p := hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp'
  have hm₀_le_2s : (m₀ : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : m₀ ≤ 2 * s)
  have hcover_ev :
      rwProb G v₀ t (fun w =>
        ((F.roots.filter (fun r =>
            (d : ℝ) * p / (10 ^ 7 : ℝ) ≤
              ((sampledWalkVertices k t w ∩ F.leaves r).card : ℝ))).card : ℝ) <
          (m₀ : ℝ) / 2) ≤
      rwProb G v₀ t (fun w =>
        ∃ T ∈ F.roots.powersetCard s,
          ∀ r ∈ T, ((sampledWalkVertices k t w ∩ F.leaves r).card : ℝ) <
            (d : ℝ) * p / (10 ^ 7 : ℝ)) := by
    refine rwProb_mono G v₀ t fun w hw => ?_
    let good := F.roots.filter (fun r =>
      (d : ℝ) * p / (10 ^ 7 : ℝ) ≤ ((sampledWalkVertices k t w ∩ F.leaves r).card : ℝ))
    let bad := F.roots \ good
    have hgood_sub : good ⊆ F.roots := Finset.filter_subset _ _
    have hsplit : good.card + bad.card = m₀ := by
      have := Finset.card_sdiff_add_card_eq_card hgood_sub; dsimp [bad, m₀]; omega
    have hw' : (good.card : ℝ) < (m₀ : ℝ) / 2 := hw
    have h2g_lt : 2 * good.card < m₀ := by
      exact_mod_cast (by linarith : (2 * good.card : ℝ) < (m₀ : ℝ))
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (by omega : s ≤ bad.card)
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub.trans Finset.sdiff_subset, hTcard⟩,
      fun r hr => ?_⟩
    have hr_bad := hTsub hr
    have hng : r ∉ good := (Finset.mem_sdiff.mp hr_bad).2
    simpa [good, (Finset.mem_sdiff.mp hr_bad).1] using hng
  have hsingle : ∀ T ∈ F.roots.powersetCard s,
      rwProb G v₀ t (fun w =>
          ∀ r ∈ T, ((sampledWalkVertices k t w ∩ F.leaves r).card : ℝ) <
            (d : ℝ) * p / (10 ^ 7 : ℝ)) ≤
        Real.exp (-((m₀ : ℝ) * (d : ℝ) * p / (2 * 10 ^ 7 : ℝ))) := by
    intro T hT; obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    let X_T : Finset V := T.biUnion F.leaves
    have hdisj_T : (T : Set V).PairwiseDisjoint F.leaves :=
      F.leaves_disjoint.subset (Finset.coe_subset.mpr hTsub)
    have hXT_card_lb : (s : ℝ) * ((d : ℝ) / (10 ^ 7 : ℝ)) ≤ (X_T.card : ℝ) := by
      rw [Finset.card_biUnion hdisj_T, Nat.cast_sum]
      calc (s : ℝ) * ((d : ℝ) / (10 ^ 7 : ℝ))
          = ∑ _r ∈ T, ((d : ℝ) / (10 ^ 7 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, hTcard]
        _ ≤ ∑ r ∈ T, ((F.leaves r).card : ℝ) := Finset.sum_le_sum fun r hr => hleaves r (hTsub hr)
    have hmono :
        rwProb G v₀ t (fun w =>
            ∀ r ∈ T, ((sampledWalkVertices k t w ∩ F.leaves r).card : ℝ) <
              (d : ℝ) * p / (10 ^ 7 : ℝ)) ≤
          rwProb G v₀ t (fun w =>
            ((sampledWalkVertices k t w ∩ X_T).card : ℝ) ≤
              ((X_T.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (n : ℝ))) := by
      refine rwProb_mono G v₀ t fun w hw => ?_
      have hinter_eq : sampledWalkVertices k t w ∩ X_T =
          T.biUnion (fun r => sampledWalkVertices k t w ∩ F.leaves r) := by
        ext x; simp only [X_T, Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨h1, r, hr, h2⟩ => ⟨r, hr, h1, h2⟩, fun ⟨r, hr, h1, h2⟩ => ⟨h1, r, hr, h2⟩⟩
      have hdisj_inter :
          (T : Set V).PairwiseDisjoint (fun r => sampledWalkVertices k t w ∩ F.leaves r) :=
        fun r₁ hr₁ r₂ hr₂ hne =>
          (hdisj_T hr₁ hr₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hinter_eq, Finset.card_biUnion hdisj_inter, Nat.cast_sum]
      calc ∑ r ∈ T, ((sampledWalkVertices k t w ∩ F.leaves r).card : ℝ)
          ≤ ∑ _r ∈ T, ((d : ℝ) * p / (10 ^ 7 : ℝ)) := Finset.sum_le_sum fun r hr => (hw r hr).le
        _ = (s : ℝ) * ((d : ℝ) / (10 ^ 7 : ℝ)) * p := by
            rw [Finset.sum_const, nsmul_eq_mul, hTcard]; ring
        _ ≤ (X_T.card : ℝ) * p := mul_le_mul_of_nonneg_right hXT_card_lb hp_pos.le
        _ = ((X_T.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (n : ℝ)) := by dsimp [p]; ring
    refine (hmono.trans (lemma_randomwalkintersection G hk hn hreg hmix ht_lo ht_hi v₀ X_T)).trans
      (Real.exp_le_exp.mpr ?_)
    rw [show ((X_T.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (n : ℝ)) = (X_T.card : ℝ) * p by
      dsimp [p]; ring]
    have h1 : (m₀ : ℝ) * (d : ℝ) * p / (2 * 10 ^ 7 : ℝ) ≤
        (s : ℝ) * ((d : ℝ) / (10 ^ 7 : ℝ)) * p := by
      have hdp_nn : 0 ≤ (d : ℝ) * p / (10 ^ 7 : ℝ) := by positivity
      calc (m₀ : ℝ) * (d : ℝ) * p / (2 * 10 ^ 7 : ℝ)
          = ((m₀ : ℝ) / 2) * ((d : ℝ) * p / (10 ^ 7 : ℝ)) := by ring
        _ ≤ (s : ℝ) * ((d : ℝ) * p / (10 ^ 7 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hdp_nn
        _ = (s : ℝ) * ((d : ℝ) / (10 ^ 7 : ℝ)) * p := by ring
    linarith [mul_le_mul_of_nonneg_right hXT_card_lb hp_pos.le]
  have hcard_pow : ((F.roots.powersetCard s).card : ℝ) ≤ Real.exp (m₀ : ℝ) := by
    have hcast : ((F.roots.powersetCard s).card : ℝ) ≤ (2 : ℝ) ^ m₀ := by
      exact_mod_cast (by rw [Finset.card_powersetCard]; exact Nat.choose_le_two_pow m₀ s)
    calc ((F.roots.powersetCard s).card : ℝ) ≤ (2 : ℝ) ^ m₀ := hcast
      _ ≤ (Real.exp 1) ^ m₀ :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) m₀
      _ = Real.exp (m₀ : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  calc rwProb G v₀ t _
      ≤ ∑ T ∈ F.roots.powersetCard s, rwProb G v₀ t (fun w =>
            ∀ r ∈ T, ((sampledWalkVertices k t w ∩ F.leaves r).card : ℝ) <
              (d : ℝ) * p / (10 ^ 7 : ℝ)) := hcover_ev.trans (rwProb_exists_le_sum G v₀ t _ _)
    _ ≤ ∑ _T ∈ F.roots.powersetCard s,
          Real.exp (-((m₀ : ℝ) * (d : ℝ) * p / (2 * 10 ^ 7 : ℝ))) := Finset.sum_le_sum hsingle
    _ = ((F.roots.powersetCard s).card : ℝ) *
          Real.exp (-((m₀ : ℝ) * (d : ℝ) * p / (2 * 10 ^ 7 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (m₀ : ℝ) * Real.exp (-((m₀ : ℝ) * (d : ℝ) * p / (2 * 10 ^ 7 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_pow (Real.exp_pos _).le
    _ = Real.exp ((m₀ : ℝ) - (m₀ : ℝ) * (d : ℝ) * p / (2 * 10 ^ 7 : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-((n : ℝ) * p / (10 ^ 13 : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hdp : (10 ^ 8 : ℝ) ≤ (d : ℝ) * p := by linarith [(div_le_iff₀ hd_pos).mp hp']
        have hm₀_le : (m₀ : ℝ) ≤ (m₀ : ℝ) * (d : ℝ) * p / (10 ^ 8 : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 8)]
          nlinarith [Nat.cast_nonneg (α := ℝ) m₀]
        have hnp_le : (n : ℝ) * p / (10 ^ 13 : ℝ) ≤ (m₀ : ℝ) * (d : ℝ) * p / (10 ^ 8 : ℝ) := by
          have h1 : (n : ℝ) / (10 ^ 5 : ℝ) ≤ (m₀ : ℝ) * (d : ℝ) := by
            linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 10 ^ 5 * (d : ℝ))).mp hroots]
          linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp_pos.le)
            (by positivity : (0 : ℝ) ≤ 10 ^ 8)]
        linarith

private theorem lemma_many_edges_core [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {k t : ℕ}
    (hk : 1 ≤ k)
    (hreg : IsKAlmostRegular G 100) (hd : 10 ^ 8 ≤ G.minDegree)
    (hmix : HasMixingTime G A B k)
    (ht_hi : t ≤ Fintype.card V)
    (ht_lo1 : 10 ^ 17 * (k : ℝ) * (Fintype.card V : ℝ) / (G.minDegree : ℝ) ≤ (t : ℝ))
    (ht_lo2 : 10 ^ 25 * (k : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (t : ℝ)) :
    ∃ Good : (Fin (t + 1) → V) → Prop,
      (∀ v₁ : V,
        rwProb G v₁ t (fun w₁ => ¬ Good w₁) ≤
          Real.exp (-((t : ℝ) / (10 ^ 23 * (k : ℝ))))) ∧
      (∀ w₁ : Fin (t + 1) → V, Good w₁ → ∀ v₂ : V,
        rwProb G v₂ t (fun w₂ =>
          ((edgesBetween G (sampledWalkVertices k t w₁) (sampledWalkVertices k t w₂)).card : ℝ) ≤
            ((t : ℝ) ^ 2 * (G.minDegree : ℝ)) /
              (10 ^ 32 * (k : ℝ) ^ 2 * (Fintype.card V : ℝ))) ≤
          Real.exp (-((t : ℝ) / (10 ^ 16 * (k : ℝ))))) ∧
      Real.exp (-((t : ℝ) / (10 ^ 23 * (k : ℝ)))) +
        Real.exp (-((t : ℝ) / (10 ^ 16 * (k : ℝ)))) ≤
          Real.exp (-((t : ℝ) / (10 ^ 24 * (k : ℝ)))) := by
  classical
  have hmix_raw := hmix; rw [hasMixingTime_def] at hmix_raw
  obtain ⟨hbip, hdisj, hcov, _, _⟩ := hmix_raw
  set n : ℕ := Fintype.card V
  set d : ℕ := G.minDegree
  have hne : Nonempty V := by
    by_contra h; have : IsEmpty V := not_nonempty_iff.mp h
    have h0 : G.minDegree = 0 := by rw [SimpleGraph.minDegree, WithTop.untopD_eq_iff]; right; simp
    omega
  obtain ⟨v_init⟩ := hne
  have hd_lt_n : d < n :=
    lt_of_le_of_lt (G.minDegree_le_degree v_init) (G.degree_lt_card_verts v_init)
  have hn100 : 100 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_hi10 : t ≤ 10 * n := by omega
  have ht_lo_odd : 2 * oddStep k ≤ t := by
    have hodd_le : oddStep k ≤ 2 * k := by have := oddStep_le_succ k; omega
    have hnd : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by rw [one_le_div hd_pos]; exact_mod_cast hd_lt_n.le
    have h1 : (10 ^ 17 : ℝ) * (k : ℝ) ≤ (t : ℝ) :=
      calc (10 ^ 17 : ℝ) * (k : ℝ) = (10 ^ 17 * (k : ℝ)) * 1 := by ring
        _ ≤ (10 ^ 17 * (k : ℝ)) * ((n : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hnd (by positivity)
        _ = 10 ^ 17 * (k : ℝ) * (n : ℝ) / (d : ℝ) := by ring
        _ ≤ (t : ℝ) := ht_lo1
    have h4kN : 4 * k ≤ t := by exact_mod_cast (by linarith : (4 * k : ℝ) ≤ (t : ℝ))
    omega
  set p : ℝ := (t : ℝ) / (10 ^ 9 * (k : ℝ) * (n : ℝ))
  have hp_lb : (10 ^ 8 : ℝ) / (d : ℝ) ≤ p := by
    dsimp [p]; rw [div_le_div_iff₀ hd_pos (by positivity)]
    linarith [(div_le_iff₀ hd_pos).mp ht_lo1]
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lb
  have hnp_eq : (n : ℝ) * p = (t : ℝ) / (10 ^ 9 * (k : ℝ)) := by
    dsimp [p]; field_simp [hn_pos.ne', hk_pos.ne']
  have hnp_log : (10 ^ 16 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * p := by
    rw [hnp_eq, le_div_iff₀ (by positivity)]; linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have hnR : (10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10 ^ 8 ≤ n)
    linarith [Real.exp_one_lt_d9]
  obtain ⟨m, Fs, hm_lb, hFs_disj, hFs_prop⟩ :=
    cor_star_forests G hbip hdisj hcov hreg (by omega : 10 ^ 7 ≤ G.minDegree)
  have hFs_disj' : ∀ i j : Fin m, i ≠ j → Disjoint (Fs i).roots (Fs j).roots := fun i j hij => by
    have h := hFs_disj i j hij; rwa [rootDisjoint_def] at h
  have hm_le_n : m ≤ n := by
    have hcard_pos : ∀ i : Fin m, 1 ≤ (Fs i).roots.card := fun i => by
      exact_mod_cast (lt_of_lt_of_le (by positivity) (hFs_prop i).1 : (0 : ℝ) < _)
    have hpw : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun i => (Fs i).roots) := fun i _ j _ hij => hFs_disj' i j hij
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, (Fs i).roots.card := Finset.sum_le_sum fun i _ => hcard_pos i
      _ = (Finset.univ.biUnion fun i : Fin m => (Fs i).roots).card :=
          (Finset.card_biUnion hpw).symm
      _ ≤ n := Finset.card_le_univ _
  let goodRoots : Fin m → (Fin (t + 1) → V) → Finset V := fun i w₁ =>
    (Fs i).roots.filter (fun r =>
      (d : ℝ) * p / (10 ^ 7 : ℝ) ≤
        ((sampledWalkVertices k t w₁ ∩ (Fs i).leaves r).card : ℝ))
  let Good : (Fin (t + 1) → V) → Prop := fun w₁ =>
    ∀ i : Fin m, ((Fs i).roots.card : ℝ) / 2 ≤ ((goodRoots i w₁).card : ℝ)
  refine ⟨Good, ?_, ?_, ?_⟩
  · intro v₁
    have hnot : (fun w₁ => ¬ Good w₁) =
        fun w₁ => ∃ i ∈ (Finset.univ : Finset (Fin m)),
          ((goodRoots i w₁).card : ℝ) < ((Fs i).roots.card : ℝ) / 2 := by
      ext w₁; simp [Good]
    rw [hnot]
    calc rwProb G v₁ t (fun w₁ => ∃ i ∈ (Finset.univ : Finset (Fin m)),
            ((goodRoots i w₁).card : ℝ) < ((Fs i).roots.card : ℝ) / 2)
        ≤ ∑ i : Fin m, rwProb G v₁ t (fun w₁ =>
            ((goodRoots i w₁).card : ℝ) < ((Fs i).roots.card : ℝ) / 2) :=
          rwProb_exists_le_sum G v₁ t _ _
      _ ≤ ∑ _i : Fin m, Real.exp (-((n : ℝ) * p / (10 ^ 13 : ℝ))) :=
          Finset.sum_le_sum fun i _ =>
            claim_star_forest_leaves_hit G hk hn100 hreg hd hmix ht_lo_odd ht_hi10 hp_lb
              (Fs i) (hFs_prop i).1 (hFs_prop i).2 v₁
      _ = (m : ℝ) * Real.exp (-((n : ℝ) * p / (10 ^ 13 : ℝ))) := by simp
      _ ≤ (n : ℝ) * Real.exp (-((n : ℝ) * p / (10 ^ 13 : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_n) (Real.exp_pos _).le
      _ = Real.exp (Real.log (n : ℝ)) * Real.exp (-((n : ℝ) * p / (10 ^ 13 : ℝ))) := by
          rw [Real.exp_log hn_pos]
      _ = Real.exp (Real.log (n : ℝ) - (n : ℝ) * p / (10 ^ 13 : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-((t : ℝ) / (10 ^ 23 * (k : ℝ)))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show (t : ℝ) / (10 ^ 23 * (k : ℝ)) = (n : ℝ) * p / (10 ^ 14 : ℝ) by rw [hnp_eq]; ring]
          linarith
  · intro w₁ hgood v₂
    let U : Finset V := Finset.univ.biUnion (fun i : Fin m => goodRoots i w₁)
    have hU_sub_A : U ⊆ A :=
      Finset.biUnion_subset.mpr fun i _ => (Finset.filter_subset _ _).trans (Fs i).roots_subset
    have hdisj_g : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun i => goodRoots i w₁) := fun i _ j _ hij =>
      (hFs_disj' i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hU_card : (n : ℝ) / (10 ^ 7 : ℝ) ≤ (U.card : ℝ) := by
      rw [Finset.card_biUnion hdisj_g, Nat.cast_sum]
      calc (n : ℝ) / (10 ^ 7 : ℝ)
          ≤ ((d : ℝ) / 10) * ((n : ℝ) / (2 * 10 ^ 5 * (d : ℝ))) := by
            rw [show ((d : ℝ) / 10) * ((n : ℝ) / (2 * 10 ^ 5 * (d : ℝ))) =
              (n : ℝ) / (2 * 10 ^ 6 : ℝ) by field_simp [hd_pos.ne']]
            linarith
        _ ≤ (m : ℝ) * ((n : ℝ) / (2 * 10 ^ 5 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hm_lb (by positivity)
        _ = ∑ _i : Fin m, ((n : ℝ) / (2 * 10 ^ 5 * (d : ℝ))) := by simp
        _ ≤ ∑ i : Fin m, ((goodRoots i w₁).card : ℝ) :=
            Finset.sum_le_sum fun i _ => by
              have h1 : (n : ℝ) / (10 ^ 5 * (d : ℝ)) ≤ ((Fs i).roots.card : ℝ) := (hFs_prop i).1
              have h2 : ((Fs i).roots.card : ℝ) / 2 ≤ ((goodRoots i w₁).card : ℝ) := hgood i
              have hdiv : (n : ℝ) / (2 * 10 ^ 5 * (d : ℝ)) =
                  ((n : ℝ) / (10 ^ 5 * (d : ℝ))) / 2 := by ring
              linarith
    have hmono :
        rwProb G v₂ t (fun w₂ =>
            ((edgesBetween G (sampledWalkVertices k t w₁)
              (sampledWalkVertices k t w₂)).card : ℝ) ≤
              ((t : ℝ) ^ 2 * (d : ℝ)) / (10 ^ 32 * (k : ℝ) ^ 2 * (n : ℝ))) ≤
          rwProb G v₂ t (fun w₂ =>
            ((sampledWalkVertices k t w₂ ∩ U).card : ℝ) ≤
              ((U.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (n : ℝ))) := by
      refine rwProb_mono G v₂ t fun w₂ hw₂ => ?_
      by_contra hgt; push Not at hgt
      have hR2U_gt : (n : ℝ) * p / (10 ^ 7 : ℝ) < ((sampledWalkVertices k t w₂ ∩ U).card : ℝ) := by
        rw [show ((U.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (n : ℝ)) = (U.card : ℝ) * p by
          dsimp [p]; ring] at hgt
        calc (n : ℝ) * p / (10 ^ 7 : ℝ) = ((n : ℝ) / (10 ^ 7 : ℝ)) * p := by ring
          _ ≤ (U.card : ℝ) * p := mul_le_mul_of_nonneg_right hU_card hp_pos.le
          _ < ((sampledWalkVertices k t w₂ ∩ U).card : ℝ) := hgt
      have hex_idx : ∀ r ∈ sampledWalkVertices k t w₂ ∩ U,
          ∃ i : Fin m, r ∈ goodRoots i w₁ := fun r hr => by
        obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hr).2; exact ⟨i, hri⟩
      let idx : V → Fin m := fun r =>
        if h : ∃ i : Fin m, r ∈ goodRoots i w₁ then Classical.choose h
        else ⟨0, by exact_mod_cast (lt_of_lt_of_le (by positivity) hm_lb : (0 : ℝ) < (m : ℝ))⟩
      have hidx_spec : ∀ r ∈ sampledWalkVertices k t w₂ ∩ U, r ∈ goodRoots (idx r) w₁ :=
        fun r hr => by
          have hex := hex_idx r hr; dsimp only [idx]; split_ifs
          exact Classical.choose_spec hex
      let pairs : Finset (Σ _r : V, V) :=
        (sampledWalkVertices k t w₂ ∩ U).sigma (fun r =>
          sampledWalkVertices k t w₁ ∩ (Fs (idx r)).leaves r)
      have hcard_edges : pairs.card ≤
          (edgesBetween G (sampledWalkVertices k t w₁) (sampledWalkVertices k t w₂)).card := by
        refine Finset.card_le_card_of_injOn (fun q => s(q.2, q.1)) ?_ ?_
        · intro q hq; rw [Finset.mem_coe, Finset.mem_sigma] at hq
          have hr_roots := (Finset.mem_filter.mp (hidx_spec q.1 hq.1)).1
          have hadj := G.adj_symm
            ((Fs (idx q.1)).leaves_adj q.1 hr_roots q.2 (Finset.mem_inter.mp hq.2).2)
          simp only [Finset.mem_coe, edgesBetween_def, Finset.mem_filter,
            SimpleGraph.mem_edgeFinset]
          exact ⟨hadj, q.2, (Finset.mem_inter.mp hq.2).1, q.1, (Finset.mem_inter.mp hq.1).1, rfl⟩
        · intro q₁ hq₁ q₂ hq₂ heq; rw [Finset.mem_coe, Finset.mem_sigma] at hq₁ hq₂
          have h2A : q₂.1 ∈ A := hU_sub_A (Finset.mem_inter.mp hq₂.1).2
          have h1B : q₁.2 ∈ B :=
            (Fs (idx q₁.1)).leaves_subset q₁.1 (Finset.mem_filter.mp (hidx_spec q₁.1 hq₁.1)).1
              (Finset.mem_inter.mp hq₁.2).2
          rcases Sym2.eq_iff.mp heq with ⟨hb_eq, hr_eq⟩ | ⟨hcross, _⟩
          · cases q₁; cases q₂; simp only at hb_eq hr_eq; subst hb_eq; subst hr_eq; rfl
          · exact absurd (hcross ▸ h2A) (Finset.disjoint_right.mp hdisj h1B)
      have hpairs_lb :
          ((t : ℝ) ^ 2 * (d : ℝ)) / (10 ^ 32 * (k : ℝ) ^ 2 * (n : ℝ)) < (pairs.card : ℝ) := by
        rw [Finset.card_sigma, Nat.cast_sum]
        have hsum_ge :
            ((sampledWalkVertices k t w₂ ∩ U).card : ℝ) * ((d : ℝ) * p / (10 ^ 7 : ℝ)) ≤
              ∑ r ∈ sampledWalkVertices k t w₂ ∩ U,
                ((sampledWalkVertices k t w₁ ∩ (Fs (idx r)).leaves r).card : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp (hidx_spec r hr)).2
        have hstrict := mul_lt_mul_of_pos_right hR2U_gt (by positivity : 0 < (d : ℝ) * p / 10 ^ 7)
        have hrew : ((n : ℝ) * p / (10 ^ 7 : ℝ)) * ((d : ℝ) * p / (10 ^ 7 : ℝ)) =
            ((t : ℝ) ^ 2 * (d : ℝ)) / (10 ^ 32 * (k : ℝ) ^ 2 * (n : ℝ)) := by
          dsimp [p]; field_simp [hk_pos.ne', hn_pos.ne']
        linarith
      have hcast_edges : (pairs.card : ℝ) ≤
          ((edgesBetween G (sampledWalkVertices k t w₁)
            (sampledWalkVertices k t w₂)).card : ℝ) := by exact_mod_cast hcard_edges
      linarith
    have hlem34 := lemma_randomwalkintersection G hk hn100 hreg hmix ht_lo_odd ht_hi10 v₂ U
    refine (hmono.trans hlem34).trans (Real.exp_le_exp.mpr ?_)
    have hrew1 : ((U.card : ℝ) * (t : ℝ)) / (10 ^ 9 * (k : ℝ) * (n : ℝ)) = (U.card : ℝ) * p := by
      dsimp [p]; ring
    have hrew2 : (t : ℝ) / (10 ^ 16 * (k : ℝ)) = ((n : ℝ) / (10 ^ 7 : ℝ)) * p := by
      dsimp [p]; field_simp [hn_pos.ne', hk_pos.ne']
    rw [hrew1, hrew2]; linarith [mul_le_mul_of_nonneg_right hU_card hp_pos.le]
  · set x : ℝ := (n : ℝ) * p
    have hx_ge : (10 ^ 16 : ℝ) ≤ x := by nlinarith
    rw [show (t : ℝ) / (10 ^ 23 * (k : ℝ)) = x / (10 ^ 14 : ℝ) by rw [hnp_eq]; ring,
      show (t : ℝ) / (10 ^ 16 * (k : ℝ)) = x / (10 ^ 7 : ℝ) by rw [hnp_eq]; ring,
      show (t : ℝ) / (10 ^ 24 * (k : ℝ)) = x / (10 ^ 15 : ℝ) by rw [hnp_eq]; ring]
    have hle : Real.exp (-(x / (10 ^ 7 : ℝ))) ≤ Real.exp (-(x / (10 ^ 14 : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-(x / (10 ^ 14 : ℝ))) + Real.exp (-(x / (10 ^ 7 : ℝ)))
        ≤ 2 * Real.exp (-(x / (10 ^ 14 : ℝ))) := by linarith
      _ ≤ Real.exp 1 * Real.exp (-(x / (10 ^ 14 : ℝ))) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (1 - x / (10 ^ 14 : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(x / (10 ^ 15 : ℝ))) := Real.exp_le_exp.mpr (by linarith)

/-- **Lemma 3.5** (`main.tex:365-388`): for a `100`-almost-regular bipartite graph `G` on `n`
vertices with minimum degree `d ≥ 10⁸`, mixing time `k ≥ 1`, and walk length `t ≤ n` satisfying
`t ≥ max(10¹⁷ k n / d, 10²⁵ k log n)`, two independent random walks `w₁, w₂` of length `t`
starting at arbitrary `v₁, v₂` have at most `t² d / (10³² k² n)` edges between
`sampledWalkVertices k t w₁` and `sampledWalkVertices k t w₂` with probability at most
`exp(-t / (10²⁴ k))`. -/
theorem lemma_many_edges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {k t : ℕ}
    (hk : 1 ≤ k)
    (hreg : IsKAlmostRegular G 100) (hd : 10 ^ 8 ≤ G.minDegree)
    (hmix : HasMixingTime G A B k)
    (ht_hi : t ≤ Fintype.card V)
    (ht_lo1 : 10 ^ 17 * (k : ℝ) * (Fintype.card V : ℝ) / (G.minDegree : ℝ) ≤ (t : ℝ))
    (ht_lo2 : 10 ^ 25 * (k : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (t : ℝ))
    (v₁ v₂ : V) :
    rwProb2 G v₁ v₂ t (fun w₁ w₂ =>
      ((edgesBetween G (sampledWalkVertices k t w₁) (sampledWalkVertices k t w₂)).card : ℝ) ≤
        ((t : ℝ) ^ 2 * (G.minDegree : ℝ)) /
          (10 ^ 32 * (k : ℝ) ^ 2 * (Fintype.card V : ℝ))) ≤
      Real.exp (-((t : ℝ) / (10 ^ 24 * (k : ℝ)))) := by
  have hdeg_pos : ∀ v : V, 0 < G.degree v := ((hasMixingTime_def G A B k) ▸ hmix).2.2.2.1
  obtain ⟨Good, hGood1, hGood2, hsum⟩ :=
    lemma_many_edges_core G hk hreg hd hmix ht_hi ht_lo1 ht_lo2
  exact (rwProb2_le_of_good G hdeg_pos v₁ v₂ t (Real.exp_pos _).le (hGood1 v₁)
    (fun w₁ hg => hGood2 w₁ hg v₂)).trans hsum

/-- Single-walk two-segment corollary of Lemma 3.5: for any two non-overlapping length-`L`
segments `[a, a + L]` and `[b, b + L]` (`a + L ≤ b`, `b + L ≤ t`) of a single length-`t` walk
starting at `v₀`, the probability that their sampled vertex sets have at most
`L² d / (10³² k² n)` edges between them is at most `exp(-L / (10²⁴ k))`. -/
theorem lemma_many_edges_segments [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {k t a b L : ℕ}
    (hk : 1 ≤ k)
    (hreg : IsKAlmostRegular G 100) (hd : 10 ^ 8 ≤ G.minDegree)
    (hmix : HasMixingTime G A B k)
    (hab : a + L ≤ b) (hb : b + L ≤ t)
    (hL_hi : L ≤ Fintype.card V)
    (hL_lo1 : 10 ^ 17 * (k : ℝ) * (Fintype.card V : ℝ) / (G.minDegree : ℝ) ≤ (L : ℝ))
    (hL_lo2 : 10 ^ 25 * (k : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (L : ℝ))
    (v₀ : V) :
    rwProb G v₀ t (fun w =>
      ((edgesBetween G
        (sampledWalkVertices k L (walkSegment a L (by omega) w))
        (sampledWalkVertices k L (walkSegment b L hb w))).card : ℝ) ≤
        ((L : ℝ) ^ 2 * (G.minDegree : ℝ)) /
          (10 ^ 32 * (k : ℝ) ^ 2 * (Fintype.card V : ℝ))) ≤
      Real.exp (-((L : ℝ) / (10 ^ 24 * (k : ℝ)))) := by
  have hdeg_pos : ∀ v : V, 0 < G.degree v := ((hasMixingTime_def G A B k) ▸ hmix).2.2.2.1
  obtain ⟨Good, hGood1, hGood2, hsum⟩ :=
    lemma_many_edges_core G hk hreg hd hmix hL_hi hL_lo1 hL_lo2
  exact (rwProb_two_segments_le G hdeg_pos hab hb (Real.exp_pos _).le hGood1 hGood2 v₀).trans hsum

end StarForestHitsAndManyEdges

end Papers.arxiv_2306_09157
