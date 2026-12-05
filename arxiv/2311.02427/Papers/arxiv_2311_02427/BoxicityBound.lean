module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boxicity and Interval Number Upper Bounds (for Corollary 12)

This module proves self-contained, unconditional combinatorial upper bounds under standard Lean
axioms needed for Corollary 12 (`main.tex:453-461`):

1. **Bounded-edge boxicity (`exists_hasDBoxRep_sqrt_m_log_m`)**: every finite simple graph with `m`
   edges has boxicity at most `boxicityBound m = O(√(m log m))` (Esperet 2016 bound, proved via
   high-degree vertex deletion and greedy permutation interval supergraphs using pure natural-number
   double counting).
2. **Bounded-degree interval number (`exists_hasTIntervalRep_maxDegree`)**: every finite simple
   graph of maximum degree at most `Δ` has interval number at most `⌈(Δ + 1) / 2⌉ = (Δ + 2) / 2`
   (Griggs–West 1980 bound, proved via closed Eulerian trails on an odd-degree-augmented graph).

## Main definitions

* `Papers.arxiv_2311_02427.HasExactBoxRep`: single-box (`t = 1`) intersection representation.
* `Papers.arxiv_2311_02427.boxicityBound`: explicit `O(√(m log m))` boxicity bound function.

## Main results

* `Papers.arxiv_2311_02427.exists_hasDBoxRep_sqrt_m_log_m`: every finite graph with `m` edges
  admits a `boxicityBound m`-dimensional box representation (`HasDBoxRep`).
* `Papers.arxiv_2311_02427.exists_hasTIntervalRep_maxDegree`: every finite graph of maximum
  degree `≤ Δ` admits a `((Δ + 2) / 2)`-interval representation (`HasTIntervalRep`).
-/

public section

namespace Papers.arxiv_2311_02427

/-! ### Part 1: Single-Box Representations and Esperet-Type `O(√(m log m))` Boxicity -/

/-- Exact `d`-dimensional box representation (`t = 1` without singleton-finset boilerplate). -/
def HasExactBoxRep {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ b : V → Box d, ∀ u v : V, u ≠ v → ((b u).Intersects (b v) ↔ G.Adj u v)

/-- Characterization of `HasExactBoxRep`. -/
theorem hasExactBoxRep_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    HasExactBoxRep G d ↔
      ∃ b : V → Box d, ∀ u v : V, u ≠ v → ((b u).Intersects (b v) ↔ G.Adj u v) :=
  Iff.rfl

/-- Every `HasExactBoxRep G d` gives a `HasDBoxRep G d` (`HasTDRep G 1 d`). -/
theorem HasExactBoxRep.hasDBoxRep {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (h : HasExactBoxRep G d) : HasDBoxRep G d := by
  classical
  rw [hasDBoxRep_iff, hasTDRep_iff]
  rcases h with ⟨b, hb⟩
  refine ⟨{ boxes := fun v ↦ {b v}
            card_le := fun _ ↦ by simp
            pairwise_disjoint := fun _ _ h₁ _ h₂ hne ↦ by simp_all }, ?_⟩
  ext u v
  simp only [TDRep.toGraph_adj, Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨hne, hint⟩; exact (hb u v hne).mp hint
  · intro hadj; exact ⟨G.ne_of_adj hadj, (hb u v (G.ne_of_adj hadj)).mpr hadj⟩

/-- `HasExactBoxRep` is monotone in the dimension `d ≤ d'`. -/
theorem HasExactBoxRep.mono {V : Type*} {G : SimpleGraph V} {d d' : ℕ} (hle : d ≤ d')
    (h : HasExactBoxRep G d) : HasExactBoxRep G d' := by
  rcases h with ⟨b, hb⟩
  let extBox : Box d → Box d' := fun c ↦
    ⟨fun j ↦ if hj : j.val < d then c.left ⟨j.val, hj⟩ else 0,
     fun j ↦ if hj : j.val < d then c.right ⟨j.val, hj⟩ else 0,
     fun j ↦ by
       split_ifs with hj
       · exact c.le ⟨j.val, hj⟩
       · exact le_rfl⟩
  refine ⟨fun v ↦ extBox (b v), fun u v huv ↦ ?_⟩
  rw [← hb u v huv, Box.intersects_iff, Box.intersects_iff]
  constructor
  · intro H j
    have := H ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
    simpa [extBox, j.isLt] using this
  · intro H j
    dsimp only [extBox]
    split_ifs with hj
    · exact H ⟨j.val, hj⟩
    · exact ⟨le_rfl, le_rfl⟩

/-- `HasExactBoxRep` transports across graph isomorphisms. -/
theorem HasExactBoxRep.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (e : G ≃g H) (hH : HasExactBoxRep H d) : HasExactBoxRep G d := by
  rcases hH with ⟨b, hb⟩
  refine ⟨fun v ↦ b (e v), fun u v huv ↦ ?_⟩
  rw [hb (e u) (e v) (fun heq ↦ huv (e.injective heq)), e.map_rel_iff]

/-- The empty graph on any finite type has a 1-dimensional box representation. -/
theorem hasExactBoxRep_bot {V : Type*} [Finite V] :
    HasExactBoxRep (⊥ : SimpleGraph V) 1 := by
  have : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun v ↦ ⟨fun _ ↦ 2 * (e v : ℝ), fun _ ↦ 2 * (e v : ℝ) + 1, fun _ ↦ by linarith⟩,
    fun u v huv ↦ ?_⟩
  simp only [SimpleGraph.bot_adj, iff_false]
  rw [Box.intersects_iff]
  intro h
  obtain ⟨h1, h2⟩ := h 0
  have hne : (e u).val ≠ (e v).val := fun heq ↦ huv (e.injective (Fin.ext heq))
  have hneR : (e u : ℝ) ≠ (e v : ℝ) := by exact_mod_cast hne
  rcases lt_or_gt_of_ne hneR with hlt | hgt
  · have : ((e u).val + 1 : ℕ) ≤ (e v).val := by
      have : (e u).val < (e v).val := by exact_mod_cast hlt
      omega
    have hstep : (e u : ℝ) + 1 ≤ (e v : ℝ) := by exact_mod_cast this
    linarith
  · have : ((e v).val + 1 : ℕ) ≤ (e u).val := by
      have : (e v).val < (e u).val := by exact_mod_cast hgt
      omega
    have hstep : (e v : ℝ) + 1 ≤ (e u : ℝ) := by exact_mod_cast this
    linarith

/-- Adding one vertex `v0` to an induced subgraph adds at most `1` boxicity dimension. -/
private theorem hasExactBoxRep_induce_insert {V : Type*} [Finite V]
    {G : SimpleGraph V} {T : Set V}
    {v0 : V} {d : ℕ}
    (hT : HasExactBoxRep (G.induce T) d) :
    HasExactBoxRep (G.induce (insert v0 T)) (d + 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases hT with ⟨b, hb⟩
  let M : ℝ := 1 + ∑ x : T, ∑ j : Fin d, (|(b x).left j| + |(b x).right j|)
  have hM_left : ∀ (x : T) (j : Fin d), -M ≤ (b x).left j := by
    intro x j
    have h1 : |(b x).left j| ≤ ∑ j' : Fin d, (|(b x).left j'| + |(b x).right j'|) :=
      le_trans (le_add_of_nonneg_right (abs_nonneg ((b x).right j)))
        (Finset.single_le_sum (f := fun j' : Fin d ↦ |(b x).left j'| + |(b x).right j'|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j))
    have h2 : ∑ j' : Fin d, (|(b x).left j'| + |(b x).right j'|) ≤
        ∑ x' : T, ∑ j' : Fin d, (|(b x').left j'| + |(b x').right j'|) :=
      Finset.single_le_sum
        (f := fun x' : T ↦ ∑ j' : Fin d, (|(b x').left j'| + |(b x').right j'|))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ x)
    have h3 : |(b x).left j| ≤ M := by dsimp [M]; linarith
    exact (abs_le.mp h3).1
  have hM_right : ∀ (x : T) (j : Fin d), (b x).right j ≤ M := by
    intro x j
    have h1 : |(b x).right j| ≤ ∑ j' : Fin d, (|(b x).left j'| + |(b x).right j'|) :=
      le_trans (le_add_of_nonneg_left (abs_nonneg ((b x).left j)))
        (Finset.single_le_sum (f := fun j' : Fin d ↦ |(b x).left j'| + |(b x).right j'|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ j))
    have h2 : ∑ j' : Fin d, (|(b x).left j'| + |(b x).right j'|) ≤
        ∑ x' : T, ∑ j' : Fin d, (|(b x').left j'| + |(b x').right j'|) :=
      Finset.single_le_sum
        (f := fun x' : T ↦ ∑ j' : Fin d, (|(b x').left j'| + |(b x').right j'|))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ x)
    have h3 : |(b x).right j| ≤ M := by dsimp [M]; linarith
    exact (abs_le.mp h3).2
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ x : T, ∑ j : Fin d, (|(b x).left j| + |(b x).right j|) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [M]; linarith
  let b' : ↥(insert v0 T) → Box (d + 1) := fun x ↦
    if hx : x.val = v0 then
      ⟨fun j ↦ if j.val < d then -M else 0,
       fun j ↦ if j.val < d then M else 0,
       fun j ↦ by split_ifs <;> linarith⟩
    else
      have hxT : x.val ∈ T := by
        rcases x.property with h | h
        · exact (hx h).elim
        · exact h
      ⟨fun j ↦ if hj : j.val < d then (b ⟨x.val, hxT⟩).left ⟨j.val, hj⟩
                else (if G.Adj v0 x.val then 0 else 1),
       fun j ↦ if hj : j.val < d then (b ⟨x.val, hxT⟩).right ⟨j.val, hj⟩ else 2,
       fun j ↦ by
         split_ifs with hj hadj
         · exact (b ⟨x.val, hxT⟩).le ⟨j.val, hj⟩
         · norm_num
         · norm_num⟩
  refine ⟨b', fun u v huv ↦ ?_⟩
  rw [Box.intersects_iff]
  change (∀ j : Fin (d + 1), (b' u).left j ≤ (b' v).right j ∧ (b' v).left j ≤ (b' u).right j) ↔
    G.Adj u.val v.val
  by_cases hu : u.val = v0
  · have hv : v.val ≠ v0 := fun h ↦ huv (Subtype.ext (hu.trans h.symm))
    have hvT : v.val ∈ T := v.property.resolve_left hv
    rw [hu]
    constructor
    · intro h
      have hlast := h ⟨d, Nat.lt_succ_self d⟩
      dsimp only [b'] at hlast
      simp only [hu, hv, ↓reduceDIte, lt_self_iff_false] at hlast
      by_contra hna
      simp only [hna, ↓reduceIte] at hlast
      linarith
    · intro hadj j
      dsimp only [b']
      simp only [hu, hv, ↓reduceDIte]
      by_cases hj : j.val < d
      · simp only [hj, ↓reduceDIte, ↓reduceIte]
        exact ⟨(hM_left ⟨v.val, hvT⟩ ⟨j.val, hj⟩).trans ((b ⟨v.val, hvT⟩).le _),
          ((b ⟨v.val, hvT⟩).le _).trans (hM_right ⟨v.val, hvT⟩ ⟨j.val, hj⟩)⟩
      · simp only [hj, ↓reduceDIte, ↓reduceIte, hadj]
        norm_num
  · by_cases hv : v.val = v0
    · have huT : u.val ∈ T := u.property.resolve_left hu
      rw [hv]
      constructor
      · intro h
        have hlast := h ⟨d, Nat.lt_succ_self d⟩
        dsimp only [b'] at hlast
        simp only [hu, hv, ↓reduceDIte, lt_self_iff_false] at hlast
        by_contra hna
        have hna' : ¬ G.Adj v0 u.val := fun h' ↦ hna h'.symm
        simp only [hna', ↓reduceIte] at hlast
        linarith
      · intro hadj j
        dsimp only [b']
        simp only [hu, hv, ↓reduceDIte]
        by_cases hj : j.val < d
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
          exact ⟨((b ⟨u.val, huT⟩).le _).trans (hM_right ⟨u.val, huT⟩ ⟨j.val, hj⟩),
            (hM_left ⟨u.val, huT⟩ ⟨j.val, hj⟩).trans ((b ⟨u.val, huT⟩).le _)⟩
        · simp only [hj, ↓reduceDIte, ↓reduceIte, hadj.symm]
          norm_num
    · have huT : u.val ∈ T := u.property.resolve_left hu
      have hvT : v.val ∈ T := v.property.resolve_left hv
      have hneT : (⟨u.val, huT⟩ : T) ≠ ⟨v.val, hvT⟩ := fun h ↦
        huv (Subtype.ext (congrArg (Subtype.val : T → V) h))
      have hiff := hb ⟨u.val, huT⟩ ⟨v.val, hvT⟩ hneT
      rw [Box.intersects_iff] at hiff
      change _ ↔ (G.induce T).Adj ⟨u.val, huT⟩ ⟨v.val, hvT⟩
      rw [← hiff]
      constructor
      · intro h j
        have := h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        dsimp only [b'] at this
        simpa [hu, hv, j.isLt] using this
      · intro h j
        dsimp only [b']
        simp only [hu, hv, ↓reduceDIte]
        by_cases hj : j.val < d
        · simp only [hj, ↓reduceDIte]
          exact h ⟨j.val, hj⟩
        · simp only [hj, ↓reduceDIte]
          split_ifs <;> norm_num

/-- Deleting a vertex subset `S : Finset V` adds at most `S.card` boxicity dimensions. -/
theorem hasExactBoxRep_of_delete_finset {V : Type*} [Finite V]
    {G : SimpleGraph V} (S : Finset V) {d : ℕ}
    (hcompl : HasExactBoxRep (G.induce (Sᶜ : Set V)) d) :
    HasExactBoxRep G (d + S.card) := by
  classical
  have hind : ∀ (F : Finset V) (T : Set V), (∀ x ∈ F, x ∉ T) →
      HasExactBoxRep (G.induce T) d →
      HasExactBoxRep (G.induce (T ∪ (F : Set V))) (d + F.card) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro T _ hT
      have hU : T ∪ ((∅ : Finset V) : Set V) = T := by simp
      rw [hU, Finset.card_empty, add_zero]
      exact hT
    | @insert a F ha ih =>
      intro T hdisj hT
      have hFT : ∀ x ∈ F, x ∉ T := fun x hx ↦ hdisj x (Finset.mem_insert_of_mem hx)
      have hstep := ih T hFT hT
      have hadd := hasExactBoxRep_induce_insert (v0 := a) hstep
      have hset : insert a (T ∪ (F : Set V)) = T ∪ ((insert a F : Finset V) : Set V) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Finset.mem_insert]
        tauto
      rw [Finset.card_insert_of_notMem ha, ← Nat.add_assoc]
      rwa [hset] at hadd
  have hfull := hind S (Sᶜ : Set V) (fun x hx hxc ↦ hxc hx) hcompl
  have huniv : (Sᶜ : Set V) ∪ (S : Set V) = Set.univ := Set.compl_union_self _
  rw [huniv] at hfull
  let e : G ≃g G.induce (Set.univ : Set V) :=
    { toFun := fun v ↦ ⟨v, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact hfull.of_iso e

/-- Isolated vertices can be placed disjointly without increasing any dimension `d ≥ 1`. -/
theorem hasExactBoxRep_of_nonIsolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hA : HasExactBoxRep (G.induce {v : V | 0 < G.degree v}) d) :
    HasExactBoxRep G d := by
  classical
  let A : Set V := {v : V | 0 < G.degree v}
  rcases hA with ⟨b, hb⟩
  let M : ℝ := 1 + ∑ x : A, ∑ j : Fin d, |(b x).right j|
  have hM_right : ∀ (x : A) (j : Fin d), (b x).right j < M := by
    intro x j
    have h1 : |(b x).right j| ≤ ∑ j' : Fin d, |(b x).right j'| :=
      Finset.single_le_sum (f := fun j' : Fin d ↦ |(b x).right j'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, |(b x).right j'| ≤ ∑ x' : A, ∑ j' : Fin d, |(b x').right j'| :=
      Finset.single_le_sum (f := fun x' : A ↦ ∑ j' : Fin d, |(b x').right j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    have h3 : (b x).right j ≤ |(b x).right j| := le_abs_self _
    dsimp [M]; linarith
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let b' : V → Box d := fun v ↦
    if hv : v ∈ A then b ⟨v, hv⟩
    else ⟨fun _ ↦ M + 2 * (e v : ℝ) + 1, fun _ ↦ M + 2 * (e v : ℝ) + 2, fun _ ↦ by linarith⟩
  have hdeg_pos : ∀ {u v : V}, G.Adj u v → u ∈ A := by
    intro u v hadj
    change 0 < G.degree u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hadj⟩
  refine ⟨b', fun u v huv ↦ ?_⟩
  by_cases hu : u ∈ A
  · by_cases hv : v ∈ A
    · dsimp only [b']; simp only [hu, hv, ↓reduceDIte]
      exact hb ⟨u, hu⟩ ⟨v, hv⟩ (fun h ↦ huv (congrArg Subtype.val h))
    · have hna : ¬ G.Adj u v := fun h ↦ hv (hdeg_pos h.symm)
      simp only [hna, iff_false]
      rw [Box.intersects_iff]
      intro H
      have h0 := H ⟨0, hd⟩
      dsimp only [b'] at h0
      simp only [hu, hv, ↓reduceDIte] at h0
      have hlt := hM_right ⟨u, hu⟩ ⟨0, hd⟩
      have hev : (0 : ℝ) ≤ (e v : ℝ) := Nat.cast_nonneg _
      linarith
  · have hna : ¬ G.Adj u v := fun h ↦ hu (hdeg_pos h)
    simp only [hna, iff_false]
    rw [Box.intersects_iff]
    intro H
    have h0 := H ⟨0, hd⟩
    dsimp only [b'] at h0
    by_cases hv : v ∈ A
    · simp only [hu, hv, ↓reduceDIte] at h0
      have hlt := hM_right ⟨v, hv⟩ ⟨0, hd⟩
      have heu : (0 : ℝ) ≤ (e u : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [hu, hv, ↓reduceDIte] at h0
      have hne : (e u).val ≠ (e v).val := fun heq ↦ huv (e.injective (Fin.ext heq))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : (e u : ℝ) + 1 ≤ (e v : ℝ) := by exact_mod_cast hlt
        linarith
      · have hstep : (e v : ℝ) + 1 ≤ (e u : ℝ) := by exact_mod_cast hgt
        linarith

private lemma bernoulli_nat_pow (a m : ℕ) : a ^ m * (a + m) ≤ (a + 1) ^ m * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc a ^ (m + 1) * (a + (m + 1))
        = a ^ m * (a * a + a * m + a) := by ring
      _ ≤ a ^ m * (a * a + a * m + a + m) := Nat.mul_le_mul_left _ (by omega)
      _ = (a + 1) * (a ^ m * (a + m)) := by ring
      _ ≤ (a + 1) * ((a + 1) ^ m * a) := Nat.mul_le_mul_left (a + 1) ih
      _ = (a + 1) ^ (m + 1) * a := by ring

private lemma two_mul_pow_le_succ_pow {a : ℕ} (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
  have h := bernoulli_nat_pow a a
  have h1 : (2 * a ^ a) * a ≤ (a + 1) ^ a * a := by
    calc (2 * a ^ a) * a = a ^ a * (a + a) := by ring
      _ ≤ (a + 1) ^ a * a := h
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

/-- Greedy permutation interval supergraph bound: any finite graph on `N` vertices with maximum
degree `≤ Δ` has boxicity at most `(Δ + 1) * (Nat.log 2 (N * N + 1) + 1)`. -/
theorem hasExactBoxRep_of_maxDegree {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) :
    HasExactBoxRep H ((Δ + 1) * (Nat.log 2 (Fintype.card W * Fintype.card W + 1) + 1)) := by
  classical
  let N := Fintype.card W
  let e : W ≃ Fin N := Fintype.equivFin W
  let rank : Equiv.Perm W → W → ℕ := fun σ w ↦ (e (σ w)).val
  have hrank_inj : ∀ σ : Equiv.Perm W, Function.Injective (rank σ) := fun σ a b h ↦
    σ.injective (e.injective (Fin.ext h))
  let closedNb (u : W) : Finset W := insert u (H.neighborFinset u)
  let rEnd (σ : Equiv.Perm W) (u : W) : ℕ :=
    (closedNb u).sup' ⟨u, Finset.mem_insert_self u _⟩ (rank σ)
  have hle_rEnd : ∀ σ u w, w ∈ closedNb u → rank σ w ≤ rEnd σ u := fun σ u w hw ↦
    Finset.le_sup' (rank σ) hw
  have hrEnd_le : ∀ σ u c, (∀ w ∈ closedNb u, rank σ w ≤ c) → rEnd σ u ≤ c := fun σ u c hc ↦
    Finset.sup'_le _ _ hc
  -- Separation predicate: `σ` strictly separates non-edge `(u, v)` (`rEnd σ u < rank σ v`).
  let sepPred (σ : Equiv.Perm W) (p : W × W) : Prop := rEnd σ p.1 < rank σ p.2
  have hgood_card : ∀ u v : W, u ≠ v → ¬ H.Adj u v →
      Fintype.card (Equiv.Perm W) ≤
        (Δ + 2) * (Finset.univ.filter fun σ : Equiv.Perm W ↦ sepPred σ (u, v)).card := by
    intro u v huv hna
    let S : Finset W := insert v (closedNb u)
    have hS_card : S.card ≤ Δ + 2 := by
      have h1 : (closedNb u).card ≤ Δ + 1 := by
        calc (closedNb u).card ≤ (H.neighborFinset u).card + 1 := Finset.card_insert_le _ _
          _ = H.degree u + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ Δ + 1 := by have := hΔ u; omega
      calc S.card ≤ (closedNb u).card + 1 := Finset.card_insert_le _ _
        _ ≤ Δ + 2 := by omega
    let good : Finset (Equiv.Perm W) := Finset.univ.filter fun σ ↦ sepPred σ (u, v)
    have hvS : v ∈ S := Finset.mem_insert_self v _
    let pickMax (σ : Equiv.Perm W) : W := (Finset.exists_max_image S (rank σ) ⟨v, hvS⟩).choose
    have hpick_mem : ∀ σ, pickMax σ ∈ S := fun σ ↦
      (Finset.exists_max_image S (rank σ) ⟨v, hvS⟩).choose_spec.1
    have hpick_max : ∀ σ w, w ∈ S → rank σ w ≤ rank σ (pickMax σ) := fun σ w hw ↦
      (Finset.exists_max_image S (rank σ) ⟨v, hvS⟩).choose_spec.2 w hw
    let phi : Equiv.Perm W → W × Equiv.Perm W := fun σ ↦ (pickMax σ, σ * Equiv.swap v (pickMax σ))
    have hphi_mem : ∀ σ, phi σ ∈ S ×ˢ good := by
      intro σ
      rw [Finset.mem_product]
      refine ⟨hpick_mem σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      let x := pickMax σ
      let σ' := σ * Equiv.swap v x
      have hv_val : rank σ' v = rank σ x := by
        dsimp only [rank, σ']; simp [Equiv.Perm.mul_apply]
      have hlt_all : ∀ w ∈ closedNb u, rank σ' w < rank σ' v := by
        intro w hw
        have hwS : w ∈ S := Finset.mem_insert_of_mem hw
        have hne_v : w ≠ v := by
          intro h
          rcases Finset.mem_insert.mp hw with rfl | hnb
          · exact huv h
          · exact hna ((SimpleGraph.mem_neighborFinset H u v).mp (h ▸ hnb))
        have hle : rank σ' w ≤ rank σ' v := by
          rw [hv_val]
          by_cases hwx : w = x
          · have : rank σ' w = rank σ v := by
              rw [hwx]; dsimp only [rank, σ']; simp [Equiv.Perm.mul_apply]
            rw [this]; exact hpick_max σ v hvS
          · have : rank σ' w = rank σ w := by
              dsimp only [rank, σ']
              rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_v hwx]
            rw [this]; exact hpick_max σ w hwS
        have hne_rank : rank σ' w ≠ rank σ' v := fun h ↦ hne_v (hrank_inj σ' h)
        omega
      dsimp only [sepPred]
      have hmax_lt : rEnd σ' u < rank σ' v := by
        obtain ⟨w0, hw0, hEq⟩ := Finset.exists_mem_eq_sup' ⟨u, Finset.mem_insert_self u _⟩ (rank σ')
        change rEnd σ' u = rank σ' w0 at hEq
        rw [hEq]
        exact hlt_all w0 hw0
      exact hmax_lt
    have hphi_inj : Function.Injective phi := by
      intro σ₁ σ₂ h
      have hx : pickMax σ₁ = pickMax σ₂ := congrArg Prod.fst h
      have hp : σ₁ * Equiv.swap v (pickMax σ₁) = σ₂ * Equiv.swap v (pickMax σ₂) :=
        congrArg Prod.snd h
      rw [hx] at hp
      exact mul_right_cancel hp
    have hcard_le : Fintype.card (Equiv.Perm W) ≤ (S ×ˢ good).card := by
      rw [← Finset.card_univ]
      calc (Finset.univ : Finset (Equiv.Perm W)).card
          = (Finset.univ.image phi).card := (Finset.card_image_of_injective _ hphi_inj).symm
        _ ≤ (S ×ˢ good).card := Finset.card_le_card fun z hz ↦ by
            rcases Finset.mem_image.mp hz with ⟨σ, _, rfl⟩; exact hphi_mem σ
    rw [Finset.card_product] at hcard_le
    exact hcard_le.trans (Nat.mul_le_mul_right _ hS_card)
  -- Greedy step: given any `U` of non-edges, pick `σ` shrinking `U` by `(Δ + 1) / (Δ + 2)`.
  have hgreedy : ∀ (U : Finset (W × W)), (∀ p ∈ U, p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2) →
      ∃ σ : Equiv.Perm W,
        (Δ + 2) * (U.filter fun p ↦ ¬ sepPred σ p).card ≤ (Δ + 1) * U.card := by
    intro U hU
    have hsum : U.card * Fintype.card (Equiv.Perm W) ≤
        (Δ + 2) * ∑ σ : Equiv.Perm W, (U.filter fun p ↦ sepPred σ p).card := by
      have hswap : ∑ σ : Equiv.Perm W, (U.filter fun p ↦ sepPred σ p).card =
          ∑ p ∈ U, (Finset.univ.filter fun σ : Equiv.Perm W ↦ sepPred σ p).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      calc U.card * Fintype.card (Equiv.Perm W)
          = ∑ _p ∈ U, Fintype.card (Equiv.Perm W) := by simp
        _ ≤ ∑ p ∈ U, (Δ + 2) * (Finset.univ.filter fun σ : Equiv.Perm W ↦ sepPred σ p).card :=
            Finset.sum_le_sum fun p hp ↦ hgood_card p.1 p.2 (hU p hp).1 (hU p hp).2
    have hnePerm : (Finset.univ : Finset (Equiv.Perm W)).Nonempty := ⟨1, Finset.mem_univ _⟩
    obtain ⟨σ, _, hσ_max⟩ := Finset.exists_max_image Finset.univ
      (fun σ : Equiv.Perm W ↦ (U.filter fun p ↦ sepPred σ p).card) hnePerm
    have hsum_le : ∑ τ : Equiv.Perm W, (U.filter fun p ↦ sepPred τ p).card ≤
        Fintype.card (Equiv.Perm W) * (U.filter fun p ↦ sepPred σ p).card := by
      calc ∑ τ : Equiv.Perm W, (U.filter fun p ↦ sepPred τ p).card
          ≤ ∑ _τ : Equiv.Perm W, (U.filter fun p ↦ sepPred σ p).card :=
            Finset.sum_le_sum fun τ _ ↦ hσ_max τ (Finset.mem_univ τ)
        _ = Fintype.card (Equiv.Perm W) * (U.filter fun p ↦ sepPred σ p).card := by simp
    have hmul : U.card * Fintype.card (Equiv.Perm W) ≤
        ((Δ + 2) * (U.filter fun p ↦ sepPred σ p).card) * Fintype.card (Equiv.Perm W) := by
      calc U.card * Fintype.card (Equiv.Perm W)
          ≤ (Δ + 2) * (Fintype.card (Equiv.Perm W) * (U.filter fun p ↦ sepPred σ p).card) :=
            hsum.trans (Nat.mul_le_mul_left _ hsum_le)
        _ = ((Δ + 2) * (U.filter fun p ↦ sepPred σ p).card) * Fintype.card (Equiv.Perm W) := by ring
    have hcard_pos : 0 < Fintype.card (Equiv.Perm W) := Fintype.card_pos_iff.mpr ⟨1⟩
    have hsep_ge : U.card ≤ (Δ + 2) * (U.filter fun p ↦ sepPred σ p).card :=
      Nat.le_of_mul_le_mul_right hmul hcard_pos
    have hpart := Finset.card_filter_add_card_filter_not (s := U) (p := sepPred σ)
    refine ⟨σ, ?_⟩
    have h1 : (Δ + 2) * (U.filter fun p ↦ sepPred σ p).card +
        (Δ + 2) * (U.filter fun p ↦ ¬ sepPred σ p).card = (Δ + 2) * U.card := by
      rw [← Nat.mul_add, hpart]
    have h2 : (Δ + 2) * U.card = U.card + (Δ + 1) * U.card := by ring
    omega
  -- Iterate `k` greedy steps.
  let U0 : Finset (W × W) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : W × W ↦ p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2
  have hiter : ∀ k : ℕ, ∃ σs : Fin k → Equiv.Perm W,
      (Δ + 2) ^ k * (U0.filter fun p ↦ ∀ j : Fin k, ¬ sepPred (σs j) p).card ≤
        (Δ + 1) ^ k * U0.card := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨σs, hσs⟩
      let Uk : Finset (W × W) := U0.filter fun p ↦ ∀ j : Fin k, ¬ sepPred (σs j) p
      have hUk_sub : ∀ p ∈ Uk, p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2 := fun p hp ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      obtain ⟨σnew, hnew⟩ := hgreedy Uk hUk_sub
      let σs' : Fin (k + 1) → Equiv.Perm W := Fin.snoc σs σnew
      refine ⟨σs', ?_⟩
      have hfilt_eq : (U0.filter fun p ↦ ∀ j : Fin (k + 1), ¬ sepPred (σs' j) p) =
          (Uk.filter fun p ↦ ¬ sepPred σnew p) := by
        ext p
        simp only [Uk, Finset.mem_filter, and_assoc]
        constructor
        · rintro ⟨hp0, hall⟩
          refine ⟨hp0, fun j ↦ ?_, ?_⟩
          · simpa [σs', Fin.snoc_castSucc] using hall j.castSucc
          · simpa [σs', Fin.snoc_last] using hall (Fin.last k)
        · rintro ⟨hp0, hprev, hlast⟩
          refine ⟨hp0, fun j ↦ ?_⟩
          refine Fin.lastCases ?_ ?_ j
          · simpa [σs', Fin.snoc_last] using hlast
          · intro i; simpa [σs', Fin.snoc_castSucc] using hprev i
      rw [hfilt_eq]
      calc (Δ + 2) ^ (k + 1) * (Uk.filter fun p ↦ ¬ sepPred σnew p).card
          = (Δ + 2) ^ k * ((Δ + 2) * (Uk.filter fun p ↦ ¬ sepPred σnew p).card) := by ring
        _ ≤ (Δ + 2) ^ k * ((Δ + 1) * Uk.card) := Nat.mul_le_mul_left _ hnew
        _ = (Δ + 1) * ((Δ + 2) ^ k * Uk.card) := by ring
        _ ≤ (Δ + 1) * ((Δ + 1) ^ k * U0.card) := Nat.mul_le_mul_left _ hσs
        _ = (Δ + 1) ^ (k + 1) * U0.card := by ring
  let r := Nat.log 2 (N * N + 1) + 1
  let k := (Δ + 1) * r
  obtain ⟨σs, hσs⟩ := hiter k
  have hU0_lt : U0.card < 2 ^ r := by
    have hle1 : U0.card ≤ N * N := by
      calc U0.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (W × W)).card := Finset.card_filter_le _ _
        _ = N * N := by simp [N]
    have hlt2 : N * N + 1 < 2 ^ r := Nat.lt_pow_succ_log_self (by omega) _
    omega
  have hpow_ge : 2 ^ r * (Δ + 1) ^ k ≤ (Δ + 2) ^ k := by
    calc 2 ^ r * (Δ + 1) ^ k
        = 2 ^ r * ((Δ + 1) ^ (Δ + 1)) ^ r := by dsimp only [k]; rw [pow_mul]
      _ = (2 * (Δ + 1) ^ (Δ + 1)) ^ r := (mul_pow _ _ _).symm
      _ ≤ ((Δ + 2) ^ (Δ + 1)) ^ r :=
          Nat.pow_le_pow_left (two_mul_pow_le_succ_pow (Nat.succ_pos Δ)) r
      _ = (Δ + 2) ^ k := (pow_mul _ _ _).symm
  have hall_sep : (U0.filter fun p ↦ ∀ j : Fin k, ¬ sepPred (σs j) p).card = 0 := by
    by_contra hne0
    have hpos : 1 ≤ (U0.filter fun p ↦ ∀ j : Fin k, ¬ sepPred (σs j) p).card := by omega
    have h1 : (Δ + 2) ^ k ≤ (Δ + 1) ^ k * U0.card :=
      le_trans (Nat.le_mul_of_pos_right _ hpos) hσs
    have h2 : (Δ + 1) ^ k * U0.card < 2 ^ r * (Δ + 1) ^ k := by
      rw [mul_comm (2 ^ r)]
      exact Nat.mul_lt_mul_of_pos_left hU0_lt (Nat.pow_pos (Nat.succ_pos Δ))
    omega
  refine ⟨fun u ↦ ⟨fun j ↦ (rank (σs j) u : ℝ), fun j ↦ (rEnd (σs j) u : ℝ),
    fun j ↦ by exact_mod_cast hle_rEnd (σs j) u u (Finset.mem_insert_self u _)⟩,
    fun u v huv ↦ ?_⟩
  rw [Box.intersects_iff]
  constructor
  · intro hint
    by_contra hna
    have hmemU0 : (u, v) ∈ U0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        huv, hna⟩
    have hex : ∃ j : Fin k, sepPred (σs j) (u, v) := by
      by_contra hall
      push Not at hall
      have hmem : (u, v) ∈ U0.filter fun p ↦ ∀ j : Fin k, ¬ sepPred (σs j) p :=
        Finset.mem_filter.mpr ⟨hmemU0, hall⟩
      have := Finset.card_pos.mpr ⟨(u, v), hmem⟩
      omega
    rcases hex with ⟨j, hsep⟩
    have hj : (rank (σs j) v : ℝ) ≤ (rEnd (σs j) u : ℝ) := (hint j).2
    have hlt : (rEnd (σs j) u : ℝ) < (rank (σs j) v : ℝ) := by exact_mod_cast hsep
    linarith
  · intro hadj j
    have hv_nb : v ∈ closedNb u :=
      Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset H u v).mpr hadj)
    have hu_nb : u ∈ closedNb v :=
      Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset H v u).mpr hadj.symm)
    dsimp only
    exact ⟨by exact_mod_cast hle_rEnd (σs j) v u hu_nb,
      by exact_mod_cast hle_rEnd (σs j) u v hv_nb⟩

/-- Explicit `O(√(m log m))` boxicity bound for graphs with `m` edges. -/
@[expose] def boxicityBound (m : ℕ) : ℕ :=
  if m = 0 then 1 else 12 * Nat.sqrt (m * (Nat.log 2 (2 * m) + 1)) + 8

/-- `1 ≤ boxicityBound m` for every `m`. -/
theorem one_le_boxicityBound (m : ℕ) : 1 ≤ boxicityBound m := by
  dsimp only [boxicityBound]
  split_ifs <;> omega

/-- **Esperet-type bounded-edge boxicity bound (used in Corollary 12 Part 1, `main.tex:458`)**:
Every finite simple graph with `m = G.edgeFinset.card` edges admits a `d`-dimensional box
representation (`HasDBoxRep G d`) with `d = boxicityBound m ≤ 12 * √(m * (log₂(2m) + 1)) + 8`. -/
theorem exists_hasDBoxRep_sqrt_m_log_m {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasDBoxRep G (boxicityBound G.edgeFinset.card) := by
  classical
  set m := G.edgeFinset.card
  by_cases hm : m = 0
  · have hbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hadj
      have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      have := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
      omega
    subst hbot
    have hbd : boxicityBound m = 1 := by simp [boxicityBound, hm]
    rw [hbd]
    exact hasExactBoxRep_bot.hasDBoxRep
  · have hm1 : 1 ≤ m := by omega
    let A : Finset V := Finset.univ.filter fun v ↦ 0 < G.degree v
    have hA_card : A.card ≤ 2 * m := by
      have h1 : A.card ≤ ∑ v ∈ A, G.degree v := by
        calc A.card = ∑ _v ∈ A, 1 := by simp
          _ ≤ ∑ v ∈ A, G.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      have h2 : ∑ v ∈ A, G.degree v ≤ ∑ v : V, G.degree v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have h3 := G.sum_degrees_eq_twice_card_edges
      omega
    let L : ℕ := Nat.log 2 (2 * m) + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    let Δ : ℕ := Nat.sqrt (m / L)
    let S : Finset A := Finset.univ.filter fun v : A ↦ Δ < G.degree v.val
    have hS_card : (Δ + 1) * S.card ≤ 2 * m := by
      have h1 : (Δ + 1) * S.card ≤ ∑ v ∈ S, G.degree v.val := by
        calc (Δ + 1) * S.card = ∑ _v ∈ S, (Δ + 1) := by simp [mul_comm]
          _ ≤ ∑ v ∈ S, G.degree v.val := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      have h2 : ∑ v ∈ S, G.degree v.val ≤ ∑ v : V, G.degree v := by
        have hinj : Function.Injective (Subtype.val : A → V) := Subtype.val_injective
        rw [← Finset.sum_image (f := fun v : V ↦ G.degree v) (fun a _ b _ h ↦ hinj h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have h3 := G.sum_degrees_eq_twice_card_edges
      omega
    let G_A : SimpleGraph A := G.induce (A : Set V)
    let H := G_A.induce (Sᶜ : Set A)
    have hH_deg : ∀ x : (Sᶜ : Set A), H.degree x ≤ Δ := by
      intro x
      have hx_not : x.val ∉ S := x.property
      have hdeg_le : G.degree x.val.val ≤ Δ := by
        by_contra hgt
        exact hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hsub : H.degree x ≤ G.degree x.val.val := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        let f : ↥(Sᶜ : Set A) → V := fun y ↦ y.val.val
        have hfinj : Function.Injective f := fun a b h ↦ Subtype.ext (Subtype.ext h)
        calc (H.neighborFinset x).card
            = ((H.neighborFinset x).image f).card := (Finset.card_image_of_injective _ hfinj).symm
          _ ≤ (G.neighborFinset x.val.val).card := Finset.card_le_card fun w hw ↦ by
              rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
              exact (SimpleGraph.mem_neighborFinset G _ _).mpr
                ((SimpleGraph.mem_neighborFinset H x y).mp hy)
      omega
    have hH_card : Fintype.card (Sᶜ : Set A) ≤ 2 * m := by
      calc Fintype.card (Sᶜ : Set A) ≤ Fintype.card A := Fintype.card_subtype_le _
        _ = A.card := Fintype.card_coe A
        _ ≤ 2 * m := hA_card
    have hH_box := hasExactBoxRep_of_maxDegree hH_deg
    have hGA_box := hasExactBoxRep_of_delete_finset S hH_box
    have hGA_set : (A : Set V) = {v : V | 0 < G.degree v} := by ext v; simp [A]
    have hG_box : HasExactBoxRep G
        ((Δ + 1) * (Nat.log 2 (Fintype.card (Sᶜ : Set A) * Fintype.card (Sᶜ : Set A) + 1) + 1) +
          S.card) := by
      apply hasExactBoxRep_of_nonIsolated (Nat.le_add_right_of_le (Nat.mul_pos (Nat.succ_pos Δ)
        (Nat.succ_pos _)))
      rw [← hGA_set]
      exact hGA_box
    -- Bound the dimension by `boxicityBound m`.
    set k := (Δ + 1) * (Nat.log 2 (Fintype.card (Sᶜ : Set A) * Fintype.card (Sᶜ : Set A) + 1) + 1)
    have hlog_le : Nat.log 2 (Fintype.card (Sᶜ : Set A) * Fintype.card (Sᶜ : Set A) + 1) + 1 ≤
        3 * L := by
      have h2m_lt : 2 * m < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) (2 * m)
      have hsq_le : Fintype.card (Sᶜ : Set A) * Fintype.card (Sᶜ : Set A) + 1 ≤ 2 ^ (2 * L) := by
        have h1 : Fintype.card (Sᶜ : Set A) ≤ 2 ^ L - 1 := by omega
        have h2 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        have h3 : (2 ^ L - 1) * (2 ^ L - 1) + 1 ≤ 2 ^ L * 2 ^ L := by
          have : (2 ^ L - 1) * (2 ^ L - 1) + 2 ^ L + (2 ^ L - 1) = 2 ^ L * 2 ^ L := by
            zify [h2]; ring
          omega
        calc Fintype.card (Sᶜ : Set A) * Fintype.card (Sᶜ : Set A) + 1
            ≤ (2 ^ L - 1) * (2 ^ L - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul h1 h1) 1
          _ ≤ 2 ^ L * 2 ^ L := h3
          _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
      have hlog : Nat.log 2 (Fintype.card (Sᶜ : Set A) * Fintype.card (Sᶜ : Set A) + 1) ≤ 2 * L :=
        (Nat.log_mono_right hsq_le).trans (by rw [Nat.log_pow (by omega)])
      omega
    have hΔL : Δ * L ≤ Nat.sqrt (m * L) := by
      rw [Nat.le_sqrt]
      calc Δ * L * (Δ * L) = (Δ * Δ) * (L * L) := by ring
        _ ≤ (m / L) * (L * L) := Nat.mul_le_mul_right _ (Nat.sqrt_le (m / L))
        _ = (m / L * L) * L := by ring
        _ ≤ m * L := Nat.mul_le_mul_right _ (Nat.div_mul_le_self m L)
    have hS_le : S.card ≤ 2 * Nat.sqrt (m * L) + 2 := by
      have hm_lt : m < (Δ + 1) * (Δ + 1) * L := by
        have h1 : m / L < (Δ + 1) * (Δ + 1) := Nat.lt_succ_sqrt (m / L)
        have h2 : m < (m / L + 1) * L := by
          have := Nat.div_add_mod m L
          have := Nat.mod_lt m (by omega : 0 < L)
          nlinarith
        have h3 : (m / L + 1) * L ≤ (Δ + 1) * (Δ + 1) * L := Nat.mul_le_mul_right L (by omega)
        omega
      have hsq_gt : m * L < (Nat.sqrt (m * L) + 1) * (Nat.sqrt (m * L) + 1) :=
        Nat.lt_succ_sqrt (m * L)
      have h2m_lt : 2 * m < (Δ + 1) * (2 * Nat.sqrt (m * L) + 2) := by
        by_contra hge
        push Not at hge
        have hsq1 : ((Δ + 1) * (2 * Nat.sqrt (m * L) + 2)) ^ 2 ≤ (2 * m) ^ 2 :=
          Nat.pow_le_pow_left hge 2
        have hsq2 : (2 * m) ^ 2 < ((Δ + 1) * (2 * Nat.sqrt (m * L) + 2)) ^ 2 := by
          calc (2 * m) ^ 2 = 4 * (m * m) := by ring
            _ < 4 * (m * ((Δ + 1) * (Δ + 1) * L)) := by
                have := Nat.mul_lt_mul_of_pos_left hm_lt (by omega : 0 < m)
                omega
            _ = 4 * ((Δ + 1) * (Δ + 1)) * (m * L) := by ring
            _ < 4 * ((Δ + 1) * (Δ + 1)) *
                  ((Nat.sqrt (m * L) + 1) * (Nat.sqrt (m * L) + 1)) :=
                Nat.mul_lt_mul_of_pos_left hsq_gt (by positivity)
            _ = ((Δ + 1) * (2 * Nat.sqrt (m * L) + 2)) ^ 2 := by ring
        omega
      have hmul_lt : (Δ + 1) * S.card < (Δ + 1) * (2 * Nat.sqrt (m * L) + 2) :=
        lt_of_le_of_lt hS_card h2m_lt
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_lt)
    have hL_le : L ≤ 2 * Nat.sqrt (m * L) + 2 := by
      have hL3m : L ≤ 3 * m := by
        have := Nat.log_le_self 2 (2 * m); omega
      have hsq : L * L < (2 * Nat.sqrt (m * L) + 2) * (2 * Nat.sqrt (m * L) + 2) := by
        have hgt := Nat.lt_succ_sqrt (m * L)
        calc L * L ≤ 3 * m * L := Nat.mul_le_mul_right L hL3m
          _ < 4 * (m * L) := by nlinarith
          _ < 4 * ((Nat.sqrt (m * L) + 1) * (Nat.sqrt (m * L) + 1)) :=
              Nat.mul_lt_mul_of_pos_left hgt (by omega)
          _ = (2 * Nat.sqrt (m * L) + 2) * (2 * Nat.sqrt (m * L) + 2) := by ring
      by_contra hgt
      push Not at hgt
      have := Nat.mul_le_mul hgt.le hgt.le
      omega
    have hdim_le : k + S.card ≤ boxicityBound m := by
      have hk_le : k ≤ 3 * (Δ * L) + 3 * L := by
        calc k ≤ (Δ + 1) * (3 * L) := Nat.mul_le_mul_left _ hlog_le
          _ = 3 * (Δ * L) + 3 * L := by ring
      dsimp only [boxicityBound]
      simp only [hm, ↓reduceIte]
      dsimp only [L] at hΔL hS_le hL_le hk_le
      omega
    exact (hG_box.mono hdim_le).hasDBoxRep

/-! ### Part 2: Griggs–West Interval Number Bound `i(G) ≤ (Δ + 2) / 2` -/

/-- For any walk `q : H.Walk a b`, counting edges incident to `x` satisfies
`q.edges.countP (x ∈ ·) + [x = b] = 2 * q.support.tail.count x + [x = a]`. -/
private lemma walk_edges_countP_mem {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {a b : W} (q : H.Walk a b) (x : W) :
    q.edges.countP (fun e ↦ decide (x ∈ e)) + (if x = b then 1 else 0) =
      2 * q.support.tail.count x + (if x = a then 1 else 0) := by
  induction q with
  | nil => simp
  | @cons a u b h q' ih =>
    have hau : a ≠ u := H.ne_of_adj h
    have htail : (SimpleGraph.Walk.cons h q').support.tail = u :: q'.support.tail := by
      cases q' <;> rfl
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons, htail, List.count_cons]
    have hmem : (if decide (x ∈ s(a, u)) then 1 else 0) =
        (if x = a then 1 else 0) + (if x = u then 1 else 0) := by
      by_cases hxa : x = a
      · subst hxa; simp [hau]
      · by_cases hxu : x = u
        · subst hxu; simp [hxa]
        · simp [Sym2.mem_iff, hxa, hxu]
    have hbeq : (if (u == x) then 1 else 0) = (if x = u then 1 else 0) := by
      by_cases hxu : x = u
      · subst hxu; simp
      · have hne : u ≠ x := Ne.symm hxu
        simp [hxu, hne]
    omega

/-- In a closed Eulerian trail `p : H.Walk u u`, the number of visits to `x` in `p.support`
equals `(if x = u then 1 else 0) + H.degree x / 2`. -/
private lemma eulerian_closed_support_count {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {u : W} (p : H.Walk u u) (hp : p.IsEulerian)
    (x : W) :
    p.support.count x = (if x = u then 1 else 0) + H.degree x / 2 := by
  have h1 := walk_edges_countP_mem p x
  have hcnt_edges : p.edges.countP (fun e ↦ decide (x ∈ e)) = H.degree x := by
    have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
    have htoFinset : p.edges.toFinset = H.edgeFinset := by
      ext e
      simp only [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
      exact Set.ext_iff.mp hp.edgeSet_eq e
    have hdeg_eq : H.degree x = (H.edgeFinset.filter fun e ↦ x ∈ e).card := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree]
      congr 1
      ext e
      simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
        SimpleGraph.mem_edgeFinset]
    rw [hdeg_eq, ← htoFinset, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hnodup.filter _)]
    congr 1
    ext e
    simp
  have hsupp_cons : p.support = u :: p.support.tail := by cases p <;> rfl
  have hcnt_cons : p.support.count x = (if x = u then 1 else 0) + p.support.tail.count x := by
    rw [hsupp_cons, List.count_cons]
    by_cases hxu : x = u
    · subst hxu; simp [add_comm]
    · have hne : u ≠ x := Ne.symm hxu
      simp [hxu, hne]
  omega

private lemma mem_support_of_edge_mem {W : Type*} {H : SimpleGraph W} {a b : W}
    (r : H.Walk a b) {x y : W} (h : s(x, y) ∈ r.edges) : y ∈ r.support := by
  induction r with
  | nil => simp at h
  | @cons a u b hadj r' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support r')
      · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons_of_mem a (ih hmem)

/-- Every finite connected graph with all even degrees admits a closed Eulerian trail starting at
any vertex `u`. -/
private theorem exists_closed_eulerian_of_connected_even {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (heven : ∀ w : W, Even (H.degree w)) (u : W) :
    ∃ p : H.Walk u u, p.IsEulerian := by
  classical
  have htrail_len : ∀ {a b : W} (q : H.Walk a b), q.IsTrail → q.length ≤ H.edgeFinset.card := by
    intro a b q hq
    rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hq.edges_nodup]
    exact Finset.card_le_card fun e he ↦
      H.mem_edgeFinset.mpr (q.edges_subset_edgeSet (List.mem_toFinset.mp he))
  let S : Finset ℕ := (Finset.range (H.edgeFinset.card + 1)).filter fun k ↦
    ∃ p : H.Walk u u, p.IsTrail ∧ p.length = k
  have hS0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), SimpleGraph.Walk.nil,
      SimpleGraph.Walk.IsTrail.nil, rfl⟩
  let m := S.max' ⟨0, hS0⟩
  obtain ⟨p, hp_trail, hp_len⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, hS0⟩)).2
  have hp_max : ∀ p' : H.Walk u u, p'.IsTrail → p'.length ≤ p.length := by
    intro p' hp'
    have hmem : p'.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (htrail_len p' hp')), p', hp', rfl⟩
    rw [hp_len]
    exact Finset.le_max' S p'.length hmem
  refine ⟨p, hp_trail.isEulerian_of_forall_mem fun e he ↦ ?_⟩
  by_contra he_not
  let H' : SimpleGraph W := H.deleteEdges p.edgeSet
  have hleH : H' ≤ H := fun _ _ h ↦ h.1
  have hH'_even : ∀ w : W, Even (H'.degree w) := by
    intro w
    have hinc_p : p.edges.countP (fun e ↦ decide (w ∈ e)) =
        (H.edgeFinset.filter fun e ↦ w ∈ e ∧ e ∈ p.edgeSet).card := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hp_trail.edges_nodup.filter _)]
      congr 1; ext e
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.Walk.mem_edgeSet]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨p.edges_subset_edgeSet h1, h2, h1⟩, fun ⟨_, h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    have hdeg_H : H.degree w = (H.edgeFinset.filter fun e ↦ w ∈ e).card := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree]
      congr 1; ext e
      simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
        SimpleGraph.mem_edgeFinset]
    have hdeg_H' : H'.degree w = (H.edgeFinset.filter fun e ↦ w ∈ e ∧ e ∉ p.edgeSet).card := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree]
      congr 1; ext e
      simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
        Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset, Finset.mem_filter, H',
        SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
      tauto
    have hpart := Finset.card_filter_add_card_filter_not
      (s := H.edgeFinset.filter fun e ↦ w ∈ e) (p := fun e ↦ e ∈ p.edgeSet)
    rw [Finset.filter_filter, Finset.filter_filter] at hpart
    have h1 := walk_edges_countP_mem p w
    rcases heven w with ⟨k, hk⟩
    have hdeg_sum : (H.edgeFinset.filter fun e ↦ w ∈ e ∧ e ∈ p.edgeSet).card + H'.degree w =
        H.degree w := by rw [hdeg_H, hdeg_H']; exact hpart
    rw [← hinc_p] at hdeg_sum
    exact ⟨k - p.support.tail.count w, by omega⟩
  have hv_exists : ∃ v ∈ p.support, ∃ z : W, H'.Adj v z := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab' : H'.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨he, he_not⟩
      obtain ⟨w⟩ := hconn u a
      have hfind : ∀ {x y : W} (r : H.Walk x y), x ∈ p.support →
          (∃ v ∈ p.support, ∃ z : W, H'.Adj v z) ∨ y ∈ p.support := by
        intro x y r
        induction r with
        | nil => intro hx; exact Or.inr hx
        | @cons x y z hxy _ ih =>
          intro hx
          by_cases hin : s(x, y) ∈ p.edgeSet
          · exact ih (mem_support_of_edge_mem p hin)
          · exact Or.inl ⟨x, hx, y, SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hin⟩⟩
      rcases hfind w (SimpleGraph.Walk.start_mem_support p) with h | ha
      · exact h
      · exact ⟨a, ha, b, hab'⟩
  obtain ⟨v, hv_supp, z0, hz0⟩ := hv_exists
  let Q : Finset ℕ := (Finset.range (H'.edgeFinset.card + 1)).filter fun k ↦
    ∃ (w : W) (q : H'.Walk v w), q.IsTrail ∧ q.length = k
  have hQ1 : 1 ∈ Q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, z0,
      SimpleGraph.Walk.cons hz0 SimpleGraph.Walk.nil,
      SimpleGraph.Walk.IsTrail.cons SimpleGraph.Walk.IsTrail.nil hz0 (by simp), rfl⟩
    exact Nat.lt_succ_of_le (Finset.card_pos.mpr ⟨s(v, z0), H'.mem_edgeFinset.mpr hz0⟩)
  obtain ⟨w, q, hq_trail, hq_len⟩ := (Finset.mem_filter.mp (Finset.max'_mem Q ⟨1, hQ1⟩)).2
  have hq_pos : 1 ≤ q.length := by rw [hq_len]; exact Finset.le_max' Q 1 hQ1
  have hq_max : ∀ (w' : W) (q' : H'.Walk v w'), q'.IsTrail → q'.length ≤ q.length := by
    intro w' q' hq'
    have hlen_le : q'.length ≤ H'.edgeFinset.card := by
      rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hq'.edges_nodup]
      exact Finset.card_le_card fun e he ↦
        H'.mem_edgeFinset.mpr (q'.edges_subset_edgeSet (List.mem_toFinset.mp he))
    rw [hq_len]
    exact Finset.le_max' Q q'.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlen_le), w', q', hq', rfl⟩)
  have hwv : w = v := by
    by_contra hwne
    have h1 := walk_edges_countP_mem q w
    simp only [↓reduceIte, hwne] at h1
    have hused_lt : q.edges.countP (fun e ↦ decide (w ∈ e)) < H'.degree w := by
      have hle : q.edges.countP (fun e ↦ decide (w ∈ e)) ≤ H'.degree w := by
        rw [List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (hq_trail.edges_nodup.filter _),
          ← SimpleGraph.card_incidenceFinset_eq_degree]
        exact Finset.card_le_card fun e he ↦ by
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
          exact SimpleGraph.mem_incidenceFinset.mpr ⟨q.edges_subset_edgeSet he.1, he.2⟩
      rcases hH'_even w with ⟨kw, hkw⟩
      omega
    have hex_edge : ∃ e ∈ H'.incidenceFinset w, e ∉ q.edges := by
      by_contra hall; push Not at hall
      have hcard_le : (H'.incidenceFinset w).card ≤
          (q.edges.filter fun e ↦ decide (w ∈ e)).toFinset.card :=
        Finset.card_le_card fun e he ↦ by
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact ⟨hall e he, (SimpleGraph.mem_incidenceFinset.mp he).2⟩
      rw [SimpleGraph.card_incidenceFinset_eq_degree,
        List.toFinset_card_of_nodup (hq_trail.edges_nodup.filter _),
        ← List.countP_eq_length_filter] at hcard_le
      omega
    obtain ⟨e', he'_inc, he'_not⟩ := hex_edge
    obtain ⟨he'_edge, hw_mem⟩ := SimpleGraph.mem_incidenceFinset.mp he'_inc
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hw_mem
    have hwz : H'.Adj w z := he'_edge
    let q' : H'.Walk v z := q.concat hwz
    have hq'_trail : q'.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat, List.concat_eq_append]
      exact List.nodup_append.mpr ⟨hq_trail.edges_nodup, List.nodup_singleton _,
        fun a ha b hb h ↦ by
          simp only [List.mem_singleton] at hb
          rw [hb] at h
          exact he'_not (h ▸ ha)⟩
    have := hq_max z q' hq'_trail
    rw [SimpleGraph.Walk.length_concat] at this
    omega
  subst w
  let qH : H.Walk v v := q.mapLe hleH
  have hmap_edges : ∀ {a b : W} (r : H'.Walk a b), (r.mapLe hleH).edges = r.edges := by
    intro a b r
    induction r with
    | nil => rfl
    | cons _ _ ih => simp [SimpleGraph.Walk.mapLe, ih]
  have hmap_len : qH.length = q.length := SimpleGraph.Walk.length_map _ _
  let p1 : H.Walk u v := p.takeUntil v hv_supp
  let p2 : H.Walk v u := p.dropUntil v hv_supp
  let p' : H.Walk u u := p1.append (qH.append p2)
  have hp_split : p1.append p2 = p := SimpleGraph.Walk.take_spec p hv_supp
  have hp'_edges_nodup : p'.edges.Nodup := by
    have hp_nodup : (p1.edges ++ p2.edges).Nodup := by
      rw [← SimpleGraph.Walk.edges_append, hp_split]; exact hp_trail.edges_nodup
    have hqH_nodup : qH.edges.Nodup := by
      rw [hmap_edges q]; exact hq_trail.edges_nodup
    have hqH_disj : ∀ e ∈ qH.edges, e ∉ p1.edges ∧ e ∉ p2.edges := by
      intro e he
      rw [hmap_edges q] at he
      have heH' : e ∈ H'.edgeSet := q.edges_subset_edgeSet he
      have he_not_p : e ∉ p.edges := by
        rw [SimpleGraph.edgeSet_deleteEdges] at heH'; exact heH'.2
      rw [← hp_split, SimpleGraph.Walk.edges_append, List.mem_append] at he_not_p
      tauto
    simp only [p', SimpleGraph.Walk.edges_append]
    rw [List.nodup_append] at hp_nodup ⊢
    refine ⟨hp_nodup.1, List.nodup_append.mpr ⟨hqH_nodup, hp_nodup.2.1, fun a ha b hb h ↦
      (hqH_disj a ha).2 (h ▸ hb)⟩, fun a ha b hb h ↦ ?_⟩
    rcases List.mem_append.mp hb with hbq | hbp2
    · exact (hqH_disj b hbq).1 (h.symm ▸ ha)
    · exact hp_nodup.2.2 a ha b hbp2 h
  have hp'_len : p'.length = p.length + q.length := by
    have h1 : p1.length + p2.length = p.length := by
      rw [← SimpleGraph.Walk.length_append, hp_split]
    simp only [p', SimpleGraph.Walk.length_append, hmap_len]; omega
  have := hp_max p' ⟨hp'_edges_nodup⟩
  omega

/-- Auxiliary augmented graph `G'` on `Option V` adding a dummy vertex `none` joined to all
odd-degree vertices of `G`. -/
private def oddAugGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : SimpleGraph (Option V) where
  Adj a b :=
    match a, b with
    | some u, some v => G.Adj u v
    | none, some v => Odd (G.degree v)
    | some u, none => Odd (G.degree u)
    | none, none => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | none => exact h
    | some v => exact G.loopless.irrefl v h⟩

private lemma oddAugGraph_even_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (oddAugGraph G).Adj]
    (x : Option V) : Even ((oddAugGraph G).degree x) := by
  classical
  cases x with
  | some v =>
    have hcard : (oddAugGraph G).degree (some v) =
        G.degree v + if Odd (G.degree v) then 1 else 0 := by
      conv_lhs => rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let f : V → Option V := Option.some
      have hnb : (oddAugGraph G).neighborFinset (some v) =
          (G.neighborFinset v).image f ∪
            (if Odd (G.degree v) then {none} else ∅) := by
        ext w
        cases w with
        | none =>
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
            reduceCtorEq, and_false, exists_false, false_or, f]
          split_ifs with h <;> simp [oddAugGraph, h]
        | some u =>
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
            Option.some.injEq, exists_eq_right, f]
          split_ifs <;> simp [oddAugGraph]
      have hdisj : Disjoint ((G.neighborFinset v).image f)
          (if Odd (G.degree v) then {none} else ∅) := by
        rw [Finset.disjoint_left]
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩
        split_ifs <;> simp
      rw [hnb, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Option.some_injective V),
        SimpleGraph.card_neighborFinset_eq_degree]
      split_ifs <;> simp
    rw [hcard]
    rcases Nat.even_or_odd (G.degree v) with he | ho
    · have hno : ¬ Odd (G.degree v) := Nat.not_odd_iff_even.mpr he
      simp [hno, he]
    · simp only [ho, ↓reduceIte]
      rcases ho with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
  | none =>
    have hcard : (oddAugGraph G).degree none =
        (Finset.univ.filter fun v : V ↦ Odd (G.degree v)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let f : V → Option V := Option.some
      have hnb : (oddAugGraph G).neighborFinset none =
          (Finset.univ.filter fun v : V ↦ Odd (G.degree v)).image f := by
        ext w
        cases w with
        | none =>
          rw [SimpleGraph.mem_neighborFinset]
          simp [oddAugGraph, f]
        | some u =>
          rw [SimpleGraph.mem_neighborFinset]
          simp [oddAugGraph, f]
      rw [hnb, Finset.card_image_of_injective _ (Option.some_injective V)]
    rw [hcard]
    have hsum_even : Even (∑ v : V, G.degree v) := by
      rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨G.edgeFinset.card, by ring⟩
    have hmod2 : (∑ v : V, G.degree v) % 2 =
        (Finset.univ.filter fun v : V ↦ Odd (G.degree v)).card % 2 := by
      have hmod : ∀ s : Finset V, (∑ v ∈ s, G.degree v) % 2 =
          (s.filter fun v ↦ Odd (G.degree v)).card % 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.filter_insert]
          split_ifs with ho
          · rw [Finset.card_insert_of_notMem (by simp [ha])]
            rcases ho with ⟨k, hk⟩
            omega
          · have he : Even (G.degree a) := Nat.not_odd_iff_even.mp ho
            rcases he with ⟨k, hk⟩
            omega
      exact hmod Finset.univ
    rw [Nat.even_iff] at hsum_even ⊢
    omega

/-- **Griggs–West (1980) bounded-degree interval number bound (used in Corollary 12 Part 2,
`main.tex:459`)**: Every finite simple graph `G` with maximum degree at most `Δ` has interval
number at most `⌈(Δ + 1) / 2⌉ = (Δ + 2) / 2` (`HasTIntervalRep G ((Δ + 2) / 2)`). -/
theorem exists_hasTIntervalRep_maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    HasTIntervalRep G ((Δ + 2) / 2) := by
  classical
  let G' := oddAugGraph G
  have : Finite G'.ConnectedComponent :=
    Finite.of_surjective G'.connectedComponentMk Quot.exists_rep
  have : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  -- For every connected component `C` of `G'`, choose base `u_C` (preferring `none` if present)
  -- and obtain a closed Eulerian trail `p_C : C.toSimpleGraph.Walk u_C u_C`.
  let baseOf (C : G'.ConnectedComponent) : C.supp :=
    if h : none ∈ C.supp then ⟨none, h⟩
    else ⟨C.nonempty_supp.choose, C.nonempty_supp.choose_spec⟩
  have hdeg_comp : ∀ (C : G'.ConnectedComponent) (x : C.supp),
      C.toSimpleGraph.degree x = G'.degree x.val := by
    intro C x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : (C.toSimpleGraph.neighborFinset x).image Subtype.val =
        G'.neighborFinset x.val := by
      ext w
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Subtype.exists]
      constructor
      · rintro ⟨y, _, hadj, rfl⟩; exact hadj
      · intro hadj
        have hwC : w ∈ C.supp := by
          have hxC : G'.connectedComponentMk x.val = C := x.property
          have hmk : G'.connectedComponentMk x.val = G'.connectedComponentMk w :=
            SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
          exact hmk.symm.trans hxC
        exact ⟨w, hwC, hadj, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hex_euler : ∀ C : G'.ConnectedComponent,
      ∃ p : C.toSimpleGraph.Walk (baseOf C) (baseOf C), p.IsEulerian := fun C ↦
    exists_closed_eulerian_of_connected_even C.connected_toSimpleGraph
      (fun w ↦ by rw [hdeg_comp C w]; exact oddAugGraph_even_degree G w.val) (baseOf C)
  let trailOf (C : G'.ConnectedComponent) : C.toSimpleGraph.Walk (baseOf C) (baseOf C) :=
    (hex_euler C).choose
  have htrail_eul : ∀ C, (trailOf C).IsEulerian := fun C ↦ (hex_euler C).choose_spec
  let compIdx : G'.ConnectedComponent ≃ Fin (Fintype.card G'.ConnectedComponent) :=
    Fintype.equivFin _
  let M : ℕ := 3 * (∑ C : G'.ConnectedComponent, (trailOf C).length) + 10
  have hlen_lt_M : ∀ C, 3 * (trailOf C).length + 3 < M := by
    intro C
    have hle : (trailOf C).length ≤ ∑ C' : G'.ConnectedComponent, (trailOf C').length :=
      Finset.single_le_sum (f := fun C' : G'.ConnectedComponent ↦ (trailOf C').length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C)
    dsimp only [M]; omega
  let slot (C : G'.ConnectedComponent) (i : ℕ) : Box 1 :=
    ⟨fun _ ↦ ((compIdx C).val * M + 3 * i : ℕ),
     fun _ ↦ ((compIdx C).val * M + 3 * i + 3 : ℕ),
     fun _ ↦ by exact_mod_cast (by omega : (compIdx C).val * M + 3 * i ≤ _)⟩
  let compOf (v : V) : G'.ConnectedComponent := G'.connectedComponentMk (some v)
  have hv_mem : ∀ v : V, some v ∈ (compOf v).supp := fun _ ↦ rfl
  let visits (v : V) : Finset (Fin ((trailOf (compOf v)).length + 1)) :=
    Finset.univ.filter fun i ↦ (trailOf (compOf v)).getVert i.val = ⟨some v, hv_mem v⟩
  have hvisits_card : ∀ v : V,
      (visits v).card = (trailOf (compOf v)).support.count ⟨some v, hv_mem v⟩ := by
    intro v
    let p := trailOf (compOf v)
    let x : (compOf v).supp := ⟨some v, hv_mem v⟩
    have hsupp_len : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
    have h1 : p.support.count x =
        ((List.finRange (p.length + 1)).filter fun i ↦ decide (p.getVert i.val = x)).length := by
      have hmap : p.support = (List.finRange (p.length + 1)).map fun i ↦ p.getVert i.val := by
        apply List.ext_getElem (by simp [hsupp_len])
        intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_finRange]
        exact SimpleGraph.Walk.support_getElem_eq_getVert p hk1
      rw [hmap, List.count_eq_length_filter, List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro i _
      by_cases h : p.getVert i.val = x
      · simp [h]
      · have hne : (p.getVert i.val).val ≠ x.val := fun hv ↦ h (Subtype.ext hv)
        simp [h, hne]
    rw [h1]
    have h2 : (visits v).card =
        ((List.finRange (p.length + 1)).filter fun i ↦ decide (p.getVert i.val = x)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext i
      simp [visits, p, x]
    exact h2
  have hvisits_le : ∀ v : V, (visits v).card ≤ (Δ + 2) / 2 := by
    intro v
    have heul := eulerian_closed_support_count (trailOf (compOf v))
      (htrail_eul (compOf v)) ⟨some v, hv_mem v⟩
    have hcnt_eq : (visits v).card =
        (if (⟨some v, hv_mem v⟩ : (compOf v).supp) = baseOf (compOf v) then 1 else 0) +
          (compOf v).toSimpleGraph.degree ⟨some v, hv_mem v⟩ / 2 := by
      rw [hvisits_card v, ← heul]
      rw [@List.count_eq_countP _ Subtype.instBEq, @List.count_eq_countP _ instBEqOfDecidableEq]
      apply List.countP_congr
      intro y _
      by_cases hy : y = ⟨some v, hv_mem v⟩
      · subst hy; simp
      · have hne : y.val ≠ some v := fun h ↦ hy (Subtype.ext h)
        simp [hy, hne]
    rw [hcnt_eq, hdeg_comp (compOf v) ⟨some v, hv_mem v⟩]
    have hdeg_eq : G'.degree (some v) = G.degree v + if Odd (G.degree v) then 1 else 0 := by
      conv_lhs => rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let f : V → Option V := Option.some
      have hnb : G'.neighborFinset (some v) =
          (G.neighborFinset v).image f ∪ (if Odd (G.degree v) then {none} else ∅) := by
        ext w
        cases w with
        | none =>
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
            reduceCtorEq, and_false, exists_false, false_or, f]
          split_ifs with h <;> simp [G', oddAugGraph, h]
        | some u =>
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
            Option.some.injEq, exists_eq_right, f]
          split_ifs <;> simp [G', oddAugGraph]
      have hdisj : Disjoint ((G.neighborFinset v).image f)
          (if Odd (G.degree v) then {none} else ∅) := by
        rw [Finset.disjoint_left]
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩
        split_ifs <;> simp
      rw [hnb, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Option.some_injective V),
        SimpleGraph.card_neighborFinset_eq_degree]
      split_ifs <;> simp
    have hdv := hΔ v
    by_cases hnone : none ∈ (compOf v).supp
    · have hbase : baseOf (compOf v) = ⟨none, hnone⟩ := by dsimp [baseOf]; simp [hnone]
      have hne : (⟨some v, hv_mem v⟩ : (compOf v).supp) ≠ baseOf (compOf v) := by
        rw [hbase]; intro h
        have hv : (some v : Option V) = none := congrArg Subtype.val h
        exact Option.some_ne_none v hv
      simp only [hne, ↓reduceIte, zero_add, hdeg_eq]
      split_ifs <;> omega
    · have hnot_odd : ¬ Odd (G.degree v) := by
        intro ho
        have hadj : G'.Adj (some v) none := ho
        have hmk : G'.connectedComponentMk (some v) = G'.connectedComponentMk none :=
          SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        exact hnone hmk.symm
      have heven : Even (G.degree v) := Nat.not_odd_iff_even.mp hnot_odd
      rcases heven with ⟨k, hk⟩
      rw [hdeg_eq]; simp only [hnot_odd, ↓reduceIte, add_zero]
      split_ifs <;> omega
  let T : TDRep V ((Δ + 2) / 2) 1 :=
    { boxes := fun v ↦ (visits v).image fun i ↦ slot (compOf v) i.val
      card_le := fun v ↦ (Finset.card_image_le).trans (hvisits_le v)
      pairwise_disjoint := fun v b₁ hb₁ b₂ hb₂ hne ↦ by
        rcases Finset.mem_image.mp hb₁ with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hb₂ with ⟨j, hj, rfl⟩
        have hij_ne : i.val ≠ j.val := fun h ↦ hne (by congr 1)
        have hvi : (trailOf (compOf v)).getVert i.val = ⟨some v, hv_mem v⟩ :=
          (Finset.mem_filter.mp hi).2
        have hvj : (trailOf (compOf v)).getVert j.val = ⟨some v, hv_mem v⟩ :=
          (Finset.mem_filter.mp hj).2
        have hnot_adj : ∀ a b : ℕ, a + 1 = b → b ≤ (trailOf (compOf v)).length →
            (trailOf (compOf v)).getVert a ≠ (trailOf (compOf v)).getVert b := by
          intro a b hab hbl heq
          have hadj := SimpleGraph.Walk.adj_getVert_succ (trailOf (compOf v))
            (by omega : a < (trailOf (compOf v)).length)
          rw [hab] at hadj
          exact (compOf v).toSimpleGraph.loopless.irrefl _ (heq ▸ hadj)
        have hsep : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := by
          rcases lt_or_gt_of_ne hij_ne with hlt | hgt
          · left; by_contra h; have h1 : i.val + 1 = j.val := by omega
            exact hnot_adj i.val j.val h1 (by omega) (hvi.trans hvj.symm)
          · right; by_contra h; have h1 : j.val + 1 = i.val := by omega
            exact hnot_adj j.val i.val h1 (by omega) (hvj.trans hvi.symm)
        rw [Box.not_intersects_iff]
        refine ⟨0, ?_⟩
        dsimp only [slot]
        rcases hsep with h | h
        · left; exact_mod_cast (by omega :
            (compIdx (compOf v)).val * M + 3 * i.val + 3 <
              (compIdx (compOf v)).val * M + 3 * j.val)
        · right; exact_mod_cast (by omega :
            (compIdx (compOf v)).val * M + 3 * j.val + 3 <
              (compIdx (compOf v)).val * M + 3 * i.val) }
  rw [hasTIntervalRep_iff, hasTDRep_iff]
  refine ⟨T, ?_⟩
  ext u v
  rw [T.toGraph_adj]
  constructor
  · rintro ⟨huv, b₁, hb₁, b₂, hb₂, hint⟩
    rcases Finset.mem_image.mp hb₁ with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨j, hj, rfl⟩
    have hui : (trailOf (compOf u)).getVert i.val = ⟨some u, hv_mem u⟩ :=
      (Finset.mem_filter.mp hi).2
    have hvj : (trailOf (compOf v)).getVert j.val = ⟨some v, hv_mem v⟩ :=
      (Finset.mem_filter.mp hj).2
    rw [Box.intersects_iff] at hint
    obtain ⟨h1R, h2R⟩ := hint 0
    dsimp only [slot] at h1R h2R
    have h1 : (compIdx (compOf u)).val * M + 3 * i.val ≤
        (compIdx (compOf v)).val * M + 3 * j.val + 3 := by exact_mod_cast h1R
    have h2 : (compIdx (compOf v)).val * M + 3 * j.val ≤
        (compIdx (compOf u)).val * M + 3 * i.val + 3 := by exact_mod_cast h2R
    have hsame_idx : (compIdx (compOf u)).val = (compIdx (compOf v)).val := by
      have hiM := hlen_lt_M (compOf u)
      have hjM := hlen_lt_M (compOf v)
      have hi_le : 3 * i.val + 3 < M := by have := i.isLt; omega
      have hj_le : 3 * j.val + 3 < M := by have := j.isLt; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((compIdx (compOf u)).val + 1) * M ≤ (compIdx (compOf v)).val * M :=
          Nat.mul_le_mul_right M hlt
        nlinarith
      · have : ((compIdx (compOf v)).val + 1) * M ≤ (compIdx (compOf u)).val * M :=
          Nat.mul_le_mul_right M hgt
        nlinarith
    have hgetVert_congr : ∀ {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ = C₂) (k : ℕ),
        ((trailOf C₁).getVert k).val = ((trailOf C₂).getVert k).val := by
      rintro C _ rfl _; rfl
    have hlen_congr : ∀ {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ = C₂),
        (trailOf C₁).length = (trailOf C₂).length := by
      rintro C _ rfl; rfl
    have hcomp_eq : compOf u = compOf v := compIdx.injective (Fin.ext hsame_idx)
    rw [hsame_idx] at h1 h2
    have hne_ij : i.val ≠ j.val := by
      intro heq
      have h1' : ((trailOf (compOf u)).getVert i.val).val = some u := congrArg Subtype.val hui
      have h2' : ((trailOf (compOf v)).getVert j.val).val = some v := congrArg Subtype.val hvj
      have h3' : ((trailOf (compOf u)).getVert i.val).val = some v := by
        rw [heq, hgetVert_congr hcomp_eq j.val]; exact h2'
      exact huv (Option.some.inj (h1'.symm.trans h3'))
    have hdist1 : i.val + 1 = j.val ∨ j.val + 1 = i.val := by omega
    rcases hdist1 with h1' | h2'
    · have hi_lt : i.val < (trailOf (compOf u)).length := by
        have := j.isLt; have := hlen_congr hcomp_eq; omega
      have hadj := SimpleGraph.Walk.adj_getVert_succ (trailOf (compOf u)) hi_lt
      have hstep : ((trailOf (compOf u)).getVert (i.val + 1)).val = some v := by
        rw [h1', hgetVert_congr hcomp_eq j.val]; exact congrArg Subtype.val hvj
      change G'.Adj ((trailOf (compOf u)).getVert i.val).val
        ((trailOf (compOf u)).getVert (i.val + 1)).val at hadj
      rw [congrArg Subtype.val hui, hstep] at hadj
      exact hadj
    · have hj_lt : j.val < (trailOf (compOf v)).length := by
        have := i.isLt; have := hlen_congr hcomp_eq; omega
      have hadj := SimpleGraph.Walk.adj_getVert_succ (trailOf (compOf v)) hj_lt
      have hstep : ((trailOf (compOf v)).getVert (j.val + 1)).val = some u := by
        rw [h2', hgetVert_congr hcomp_eq.symm i.val]; exact congrArg Subtype.val hui
      change G'.Adj ((trailOf (compOf v)).getVert j.val).val
        ((trailOf (compOf v)).getVert (j.val + 1)).val at hadj
      rw [congrArg Subtype.val hvj, hstep] at hadj
      exact hadj.symm
  · intro hadj
    have hgetVert_congr : ∀ {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ = C₂) (k : ℕ),
        ((trailOf C₁).getVert k).val = ((trailOf C₂).getVert k).val := by
      rintro C _ rfl _; rfl
    have hlen_congr : ∀ {C₁ C₂ : G'.ConnectedComponent} (hC : C₁ = C₂),
        (trailOf C₁).length = (trailOf C₂).length := by
      rintro C _ rfl; rfl
    have huv : u ≠ v := G.ne_of_adj hadj
    have hadj' : G'.Adj (some u) (some v) := hadj
    have hcomp_eq : compOf u = compOf v :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj'
    have huC : some u ∈ (compOf u).supp := hv_mem u
    have hvC : some v ∈ (compOf u).supp := hcomp_eq.symm ▸ hv_mem v
    have he_mem : s(⟨some u, huC⟩, ⟨some v, hvC⟩) ∈ (trailOf (compOf u)).edges :=
      (Set.ext_iff.mp (htrail_eul (compOf u)).edgeSet_eq _).mpr hadj'
    rw [SimpleGraph.Walk.edges_eq_zipWith_support] at he_mem
    obtain ⟨k, hk1, hk2⟩ := List.mem_iff_getElem.mp he_mem
    have hk_lt : k < (trailOf (compOf u)).length := by
      simp only [List.length_zipWith, SimpleGraph.Walk.length_support, List.length_tail,
        Nat.add_sub_cancel] at hk1
      omega
    have hlen_uv : (trailOf (compOf u)).length = (trailOf (compOf v)).length :=
      hlen_congr hcomp_eq
    have hk_eq : s((trailOf (compOf u)).getVert k, (trailOf (compOf u)).getVert (k + 1)) =
        s(⟨some u, huC⟩, ⟨some v, hvC⟩) := by
      rw [List.getElem_zipWith] at hk2
      have h1 : (trailOf (compOf u)).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          (trailOf (compOf u)).getVert k := SimpleGraph.Walk.support_getElem_eq_getVert _ _
      have h2 : (trailOf (compOf u)).support.tail[k]'(by
          rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
          (trailOf (compOf u)).getVert (k + 1) := by
        rw [List.getElem_tail]
        exact SimpleGraph.Walk.support_getElem_eq_getVert _ _
      rw [h1, h2] at hk2
      exact hk2
    have hcase := Sym2.eq_iff.mp hk_eq
    refine ⟨huv, ?_⟩
    rcases hcase with ⟨hu_k, hv_k1⟩ | ⟨hv_k, hu_k1⟩
    · refine ⟨slot (compOf u) k, Finset.mem_image.mpr ⟨⟨k, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_k⟩, rfl⟩,
        slot (compOf v) (k + 1), Finset.mem_image.mpr ⟨⟨k + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          apply Subtype.ext
          rw [← hgetVert_congr hcomp_eq (k + 1)]
          exact congrArg Subtype.val hv_k1⟩, rfl⟩, ?_⟩
      rw [Box.intersects_iff]
      intro _; dsimp only [slot]; rw [← hcomp_eq]
      constructor <;> exact_mod_cast (by omega)
    · refine ⟨slot (compOf u) (k + 1), Finset.mem_image.mpr ⟨⟨k + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_k1⟩, rfl⟩,
        slot (compOf v) k, Finset.mem_image.mpr ⟨⟨k, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          apply Subtype.ext
          rw [← hgetVert_congr hcomp_eq k]
          exact congrArg Subtype.val hv_k⟩, rfl⟩, ?_⟩
      rw [Box.intersects_iff]
      intro _; dsimp only [slot]; rw [← hcomp_eq]
      constructor <;> exact_mod_cast (by omega)

end Papers.arxiv_2311_02427
