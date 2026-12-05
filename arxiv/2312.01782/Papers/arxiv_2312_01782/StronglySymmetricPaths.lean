module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01782.StronglySymmetricGraph
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Path Characterization of Strongly Symmetric Graphs

Formalization of walk counts `pathCount`, the one-step neighbor recurrence `pathCount_succ`,
identification with powers of the adjacency matrix `pathCount_eq_adjMatrix_pow`, the path-count
characterization of strongly symmetric graphs (`isStronglySymmetric_iff_pathCount`, Proposition
4.2 `\ref{path-characterization}` of `arXiv:2312.01782`, Section 4), and distance invariance of
polynomials in the adjacency matrix (`aeval_adjMatrix_apply_eq_of_dist_eq`).

## Main declarations

* `Papers.arxiv_2312_01782.pathCount`, `Papers.arxiv_2312_01782.pathCount_def`,
  `Papers.arxiv_2312_01782.pathCount_eq_card_subtype`,
  `Papers.arxiv_2312_01782.pathCount_zero_self`,
  `Papers.arxiv_2312_01782.pathCount_zero_of_ne`, `Papers.arxiv_2312_01782.pathCount_zero`,
  `Papers.arxiv_2312_01782.pathCount_one_of_adj`,
  `Papers.arxiv_2312_01782.pathCount_one_of_not_adj`, `Papers.arxiv_2312_01782.pathCount_one`
* `Papers.arxiv_2312_01782.pathCount_succ`,
  `Papers.arxiv_2312_01782.pathCount_eq_adjMatrix_pow`,
  `Papers.arxiv_2312_01782.pathCount_eq_zero_of_dist_lt`,
  `Papers.arxiv_2312_01782.one_le_pathCount_of_dist_eq`
* `Papers.arxiv_2312_01782.isStronglySymmetric_iff_pathCount`,
  `Papers.arxiv_2312_01782.aeval_adjMatrix_apply_eq_of_dist_eq`

## Source correspondence (`HafVer-final.tex`)

* Section 4, Proposition `\ref{path-characterization}` (lines 737–767): `pathCount`,
  `pathCount_zero`, `pathCount_one`, `pathCount_succ`, `pathCount_eq_adjMatrix_pow`,
  `isStronglySymmetric_iff_pathCount`, `aeval_adjMatrix_apply_eq_of_dist_eq`.

## Formalization Notes

None for the statements in this module (see `SourceErrata` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2312_01782

open Polynomial

section PathCharacterization

variable {V : Type*} [Fintype V]

/-- Number of walks of length `m` from `i` to `j` in `G`. -/
noncomputable def pathCount (G : SimpleGraph V) (m : ℕ) (i j : V) : ℕ := by
  classical exact Fintype.card {w : G.Walk i j // w.length = m}

/-- Definitional formula for `pathCount`. -/
theorem pathCount_def (G : SimpleGraph V) (m : ℕ) (i j : V) :
    pathCount G m i j = by classical exact Fintype.card {w : G.Walk i j // w.length = m} := by
  rfl

/-- Agreement of `pathCount G m i j` with `Fintype.card` for any `Fintype` instance on walks of
length `m`. -/
theorem pathCount_eq_card_subtype (G : SimpleGraph V) (m : ℕ) (i j : V)
    [inst : Fintype {w : G.Walk i j // w.length = m}] :
    pathCount G m i j = @Fintype.card {w : G.Walk i j // w.length = m} inst := by
  classical
  rw [pathCount_def]
  convert rfl

/-- There is a unique walk of length `0` from `i` to `i`. -/
theorem pathCount_zero_self (G : SimpleGraph V) (i : V) : pathCount G 0 i i = 1 := by
  classical
  rw [pathCount_def]
  have huniq : Unique {w : G.Walk i i // w.length = 0} :=
    { default := ⟨.nil, rfl⟩
      uniq := fun ⟨w, hw⟩ ↦ by
        cases w with
        | nil => rfl
        | cons _ _ => simp at hw }
  exact Fintype.card_unique

/-- There are no walks of length `0` between distinct vertices. -/
theorem pathCount_zero_of_ne (G : SimpleGraph V) {i j : V} (hij : i ≠ j) :
    pathCount G 0 i j = 0 := by
  classical
  rw [pathCount_def]
  have hemp : IsEmpty {w : G.Walk i j // w.length = 0} :=
    ⟨fun ⟨w, hw⟩ ↦ hij (SimpleGraph.Walk.eq_of_length_eq_zero hw)⟩
  exact Fintype.card_eq_zero

/-- Length-`0` walk count in terms of vertex equality. -/
@[simp]
theorem pathCount_zero (G : SimpleGraph V) [DecidableEq V] (i j : V) :
    pathCount G 0 i j = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact pathCount_zero_self G i
  · exact pathCount_zero_of_ne G hij

/-- There is a unique walk of length `1` along an edge `G.Adj i j`. -/
theorem pathCount_one_of_adj (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) :
    pathCount G 1 i j = 1 := by
  classical
  rw [pathCount_def]
  have huniq : Unique {w : G.Walk i j // w.length = 1} :=
    { default := ⟨hij.toWalk, rfl⟩
      uniq := fun ⟨w, hw⟩ ↦ by
        cases w with
        | nil => simp at hw
        | @cons _ k _ hik q =>
          obtain rfl : k = j := SimpleGraph.Walk.eq_of_length_eq_zero (by simpa using hw)
          obtain rfl : q = .nil := SimpleGraph.Walk.eq_nil_iff_nil.mpr (by simpa using hw)
          rfl }
  exact Fintype.card_unique

/-- There are no walks of length `1` between non-adjacent vertices. -/
theorem pathCount_one_of_not_adj (G : SimpleGraph V) {i j : V} (hij : ¬ G.Adj i j) :
    pathCount G 1 i j = 0 := by
  classical
  rw [pathCount_def]
  have hemp : IsEmpty {w : G.Walk i j // w.length = 1} :=
    ⟨fun ⟨w, hw⟩ ↦ hij (SimpleGraph.Walk.adj_of_length_eq_one hw)⟩
  exact Fintype.card_eq_zero

/-- Length-`1` walk count in terms of adjacency. -/
@[simp]
theorem pathCount_one (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    pathCount G 1 i j = if G.Adj i j then 1 else 0 := by
  split_ifs with hij
  · exact pathCount_one_of_adj G hij
  · exact pathCount_one_of_not_adj G hij

private def walkSuccToFun {G : SimpleGraph V} {m : ℕ} {i j : V} :
    ∀ w : G.Walk i j, w.length = m + 1 →
      Σ k : G.neighborSet i, {w' : G.Walk k.1 j // w'.length = m}
  | .nil, h => by simp at h
  | .cons hik w', h => ⟨⟨_, hik⟩, ⟨w', by simpa using h⟩⟩

private def walkSuccInvFun {G : SimpleGraph V} {m : ℕ} {i j : V} :
    (Σ k : G.neighborSet i, {w' : G.Walk k.1 j // w'.length = m}) →
      {w : G.Walk i j // w.length = m + 1}
  | ⟨⟨_, hik⟩, ⟨w', hw'⟩⟩ => ⟨.cons ((G.mem_neighborSet i _).mp hik) w', by simp [hw']⟩

private def walkSuccEquiv (G : SimpleGraph V) (m : ℕ) (i j : V) :
    {w : G.Walk i j // w.length = m + 1} ≃
      Σ k : G.neighborSet i, {w' : G.Walk k.1 j // w'.length = m} where
  toFun p := walkSuccToFun p.1 p.2
  invFun := walkSuccInvFun
  left_inv p := by
    rcases p with ⟨w, h⟩
    cases w with
    | nil => simp at h
    | cons _ _ => rfl
  right_inv
    | ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

/-- One-step recurrence for walk counts: `pathCount G (m + 1) i j` equals the sum of
`pathCount G m k j` over neighbors `k` of `i`. -/
theorem pathCount_succ (G : SimpleGraph V) {i : V} [Fintype (G.neighborSet i)]
    (m : ℕ) (j : V) :
    pathCount G (m + 1) i j = ∑ k ∈ G.neighborFinset i, pathCount G m k j := by
  classical
  rw [pathCount_def, Fintype.card_congr (walkSuccEquiv G m i j), Fintype.card_sigma]
  have hcard :
      (fun k : G.neighborSet i ↦ Fintype.card {w' : G.Walk k.1 j // w'.length = m}) =
        fun k : G.neighborSet i ↦ pathCount G m k.1 j :=
    funext fun k ↦ (pathCount_eq_card_subtype G m k.1 j).symm
  rw [hcard]
  let heq : G.neighborSet i ≃ G.neighborFinset i :=
    { toFun := fun k ↦ ⟨k.1, (G.mem_neighborFinset i k.1).mpr k.2⟩
      invFun := fun k ↦ ⟨k.1, (G.mem_neighborFinset i k.1).mp k.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum :
      (∑ k : G.neighborSet i, pathCount G m k.1 j) =
        ∑ k : G.neighborFinset i, pathCount G m k.1 j :=
    Fintype.sum_equiv heq (fun k ↦ pathCount G m k.1 j) (fun k ↦ pathCount G m k.1 j)
      (fun _ ↦ rfl)
  rw [hsum]
  exact Finset.sum_coe_sort (G.neighborFinset i) (fun k ↦ pathCount G m k j)

/-- Over any semiring `R`, the `(i, j)` entry of `(G.adjMatrix R) ^ m` equals `pathCount G m i j`.
-/
theorem pathCount_eq_adjMatrix_pow (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (R : Type*) [Semiring R] (m : ℕ) (i j : V) :
    (G.adjMatrix R ^ m) i j = (pathCount G m i j : R) := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  congr 1
  exact (pathCount_eq_card_subtype G m i j).symm

/-- If `m < G.dist u v`, then there is no walk of length `m` from `u` to `v`. -/
theorem pathCount_eq_zero_of_dist_lt {G : SimpleGraph V} {m : ℕ} {u v : V}
    (hm : m < G.dist u v) :
    pathCount G m u v = 0 := by
  classical
  rw [pathCount_def]
  have hemp : IsEmpty {w : G.Walk u v // w.length = m} :=
    ⟨fun ⟨w, hw⟩ ↦ absurd (hw ▸ SimpleGraph.dist_le w) (Nat.not_le_of_gt hm)⟩
  exact Fintype.card_eq_zero

/-- In a connected graph `G`, if `G.dist u v = s`, then `1 ≤ pathCount G s u v`. -/
theorem one_le_pathCount_of_dist_eq {G : SimpleGraph V} (hconn : G.Connected)
    {s : ℕ} {u v : V} (huv : G.dist u v = s) :
    1 ≤ pathCount G s u v := by
  classical
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
  rw [pathCount_def]
  exact Fintype.card_pos_iff.mpr ⟨⟨w, hw.trans huv⟩⟩

private lemma pathCount_succ_fiberwise {G : SimpleGraph V} (hconn : G.Connected)
    (m : ℕ) (i j : V) :
    pathCount G (m + 1) i j =
      by
        classical
        let S : Finset ℕ := if 0 < G.dist i j then
          {G.dist i j - 1, G.dist i j, G.dist i j + 1} else {1}
        exact ∑ s ∈ S,
          ∑ k ∈ (G.neighborFinset i).filter (fun k ↦ G.dist k j = s), pathCount G m k j := by
  classical
  rw [pathCount_succ]
  let S : Finset ℕ := if 0 < G.dist i j then
    {G.dist i j - 1, G.dist i j, G.dist i j + 1} else {1}
  refine (Finset.sum_fiberwise_of_maps_to (s := G.neighborFinset i) (t := S)
    (g := fun k ↦ G.dist k j) (fun k hk ↦ ?_) (fun k ↦ pathCount G m k j)).symm
  have hadj : G.Adj i k := (G.mem_neighborFinset i k).mp hk
  rcases eq_or_ne (G.dist i j) 0 with h0 | hpos
  · obtain rfl : i = j := hconn.dist_eq_zero_iff.mp h0
    simp only [S, h0, lt_self_iff_false, ↓reduceIte, Finset.mem_singleton]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
  · have hpos' : 0 < G.dist i j := Nat.pos_of_ne_zero hpos
    have hcases := dist_neighbor_cases hconn (j := j) hadj
    simp only [S, hpos', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    omega

private lemma pathCount_depends_of_isStronglySymmetric {G : SimpleGraph V}
    (hG : IsStronglySymmetric G) (m : ℕ) :
    ∀ i j v w : V, G.dist i j = G.dist v w → pathCount G m i j = pathCount G m v w := by
  classical
  induction m with
  | zero =>
    intro i j v w hd
    have hij : i = j ↔ v = w := by
      rw [← hG.connected.dist_eq_zero_iff, ← hG.connected.dist_eq_zero_iff, hd]
    simp [hij]
  | succ m ih =>
    intro i j v w hd
    rw [pathCount_succ_fiberwise hG.connected m i j, pathCount_succ_fiberwise hG.connected m v w]
    simp only [hd]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hex : ∃ a b : V, G.dist a b = s
    · obtain ⟨a, b, hab⟩ := hex
      have hterm : ∀ u t : V,
          (∑ k ∈ (G.neighborFinset u).filter (fun k ↦ G.dist k t = s), pathCount G m k t) =
            alpha G s u t * pathCount G m a b := fun u t ↦ by
        rw [alpha_eq_card_filter hG.connected, ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun k hk ↦
          ih k t a b ((Finset.mem_filter.mp hk).2.trans hab.symm)
      rw [hterm i j, hterm v w, hG.alpha_eq hd]
    · have hemp : ∀ u t : V, (G.neighborFinset u).filter (fun k ↦ G.dist k t = s) = ∅ :=
        fun u t ↦ Finset.filter_eq_empty_iff.mpr fun k _ hk ↦ hex ⟨k, t, hk⟩
      rw [hemp i j, hemp v w, Finset.sum_empty, Finset.sum_empty]

private lemma sum_fiber_eq_alpha_mul {G : SimpleGraph V} {i : V}
    [Fintype (G.neighborSet i)] (hconn : G.Connected)
    (hp : ∀ m : ℕ, ∀ a b c d : V, G.dist a b = G.dist c d → pathCount G m a b = pathCount G m c d)
    (m s : ℕ) (j a b : V) (hab : G.dist a b = s) :
    (∑ k ∈ (G.neighborFinset i).filter (fun k ↦ G.dist k j = s), pathCount G m k j) =
      alpha G s i j * pathCount G m a b := by
  rw [alpha_eq_card_filter hconn, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun k hk ↦
    hp m k j a b ((Finset.mem_filter.mp hk).2.trans hab.symm)

private lemma alpha_eq_of_pathCount_succ_step {G : SimpleGraph V} (hconn : G.Connected)
    (hp : ∀ m : ℕ, ∀ a b c d : V, G.dist a b = G.dist c d → pathCount G m a b = pathCount G m c d)
    {r : ℕ} {i j v w : V} (hij : G.dist i j = r + 1) (hvw : G.dist v w = r + 1) :
    (∀ s ≤ r + 2, alpha G s i j = alpha G s v w) := by
  classical
  have hne : Nonempty V := ⟨i⟩
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hrle : r ≤ G.diam := by have := SimpleGraph.dist_le_diam hed (u := i) (v := j); omega
  obtain ⟨a, b, hab⟩ := exists_dist_eq_of_le_diam hconn hrle
  have hexpand : ∀ (m : ℕ) (x y : V), G.dist x y = r + 1 →
      pathCount G (m + 1) x y =
        alpha G r x y * pathCount G m a b + alpha G (r + 1) x y * pathCount G m x y +
          (if hr2 : r + 2 ≤ G.diam then
            alpha G (r + 2) x y *
              pathCount G m (exists_dist_eq_of_le_diam hconn hr2).choose
                (exists_dist_eq_of_le_diam hconn hr2).choose_spec.choose
          else 0) := fun m x y hxy ↦ by
    rw [pathCount_succ_fiberwise hconn m x y, hxy]
    have hif :
        (if 0 < r + 1 then ({r + 1 - 1, r + 1, r + 1 + 1} : Finset ℕ) else {1}) =
          {r, r + 1, r + 2} := by simp
    have h12 : r ∉ ({r + 1, r + 2} : Finset ℕ) := by simp
    have h23 : r + 1 ∉ ({r + 2} : Finset ℕ) := by simp
    rw [hif, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton, ← add_assoc,
      sum_fiber_eq_alpha_mul hconn hp m r y a b hab,
      sum_fiber_eq_alpha_mul hconn hp m (r + 1) y x y hxy]
    congr 1
    split_ifs with hr2
    · exact sum_fiber_eq_alpha_mul hconn hp m (r + 2) y _ _
        (exists_dist_eq_of_le_diam hconn hr2).choose_spec.choose_spec
    · have hf : (G.neighborFinset x).filter (fun k ↦ G.dist k y = r + 2) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun k _ hk ↦ by
          have := SimpleGraph.dist_le_diam hed (u := k) (v := y); omega
      rw [hf, Finset.sum_empty]
  have htail_zero : ∀ (m : ℕ) (hm : m < r + 2) (x y : V),
      (if hr2 : r + 2 ≤ G.diam then
        alpha G (r + 2) x y *
          pathCount G m (exists_dist_eq_of_le_diam hconn hr2).choose
            (exists_dist_eq_of_le_diam hconn hr2).choose_spec.choose
      else 0) = 0 := fun m hm x y ↦ by
    split_ifs with hr2
    · rw [pathCount_eq_zero_of_dist_lt, mul_zero]
      rw [(exists_dist_eq_of_le_diam hconn hr2).choose_spec.choose_spec]; exact hm
    · rfl
  have har : alpha G r i j = alpha G r v w := by
    have h1 := hexpand r i j hij
    have h2 := hexpand r v w hvw
    have hlt1 : r < G.dist i j := by omega
    have hlt2 : r < G.dist v w := by omega
    rw [pathCount_eq_zero_of_dist_lt hlt1, mul_zero, add_zero,
      htail_zero r (by omega) i j, add_zero] at h1
    rw [pathCount_eq_zero_of_dist_lt hlt2, mul_zero, add_zero,
      htail_zero r (by omega) v w, add_zero] at h2
    have hmul : alpha G r i j * pathCount G r a b = alpha G r v w * pathCount G r a b := by
      rw [← h1, ← h2]; exact hp (r + 1) i j v w (hij.trans hvw.symm)
    exact Nat.eq_of_mul_eq_mul_right (one_le_pathCount_of_dist_eq hconn hab) hmul
  have har1 : alpha G (r + 1) i j = alpha G (r + 1) v w := by
    have h1 := hexpand (r + 1) i j hij
    have h2 := hexpand (r + 1) v w hvw
    rw [htail_zero (r + 1) (by omega) i j, add_zero] at h1
    rw [htail_zero (r + 1) (by omega) v w, add_zero] at h2
    have hpc := hp (r + 2) i j v w (hij.trans hvw.symm)
    rw [h1, h2, har, hp (r + 1) i j v w (hij.trans hvw.symm)] at hpc
    exact Nat.eq_of_mul_eq_mul_right (one_le_pathCount_of_dist_eq hconn hvw)
      (Nat.add_left_cancel hpc)
  have har2 : alpha G (r + 2) i j = alpha G (r + 2) v w := by
    by_cases hr2 : r + 2 ≤ G.diam
    · have h1 := hexpand (r + 2) i j hij
      have h2 := hexpand (r + 2) v w hvw
      simp only [hr2, ↓reduceDIte] at h1 h2
      have hpc := hp (r + 3) i j v w (hij.trans hvw.symm)
      rw [h1, h2, har, har1, hp (r + 2) i j v w (hij.trans hvw.symm)] at hpc
      exact Nat.eq_of_mul_eq_mul_right (one_le_pathCount_of_dist_eq hconn
        (exists_dist_eq_of_le_diam hconn hr2).choose_spec.choose_spec) (Nat.add_left_cancel hpc)
    · have h0 : ∀ x y : V, alpha G (r + 2) x y = 0 := fun x y ↦ by
        rw [alpha_eq_zero_iff hconn]; intro k _
        have := SimpleGraph.dist_le_diam hed (u := k) (v := y); omega
      rw [h0 i j, h0 v w]
  intro s _
  rcases eq_or_ne s r with rfl | hsr
  · exact har
  · rcases eq_or_ne s (r + 1) with rfl | hsr1
    · exact har1
    · rcases eq_or_ne s (r + 2) with rfl | hsr2
      · exact har2
      · have h0 : ∀ x y : V, G.dist x y = r + 1 → alpha G s x y = 0 := fun x y hxy ↦ by
          rw [alpha_eq_zero_iff hconn]; intro k hxk
          have := dist_neighbor_cases hconn (j := y) hxk; omega
        rw [h0 i j hij, h0 v w hvw]

/-- **Path characterization of strongly symmetric graphs**: a finite connected graph `G` with at
least one edge is strongly symmetric iff for every `m`, `pathCount G m i j` depends only on
`G.dist i j`. -/
theorem isStronglySymmetric_iff_pathCount {G : SimpleGraph V}
    (hconn : G.Connected) (hadj : ∃ u v : V, G.Adj u v) :
    IsStronglySymmetric G ↔
      ∀ m : ℕ, ∀ i j v w : V, G.dist i j = G.dist v w →
        pathCount G m i j = pathCount G m v w := by
  classical
  refine ⟨fun hG m i j v w hd ↦ pathCount_depends_of_isStronglySymmetric hG m i j v w hd,
    fun hp ↦ isStronglySymmetric_iff.mpr ⟨hconn, hadj, fun s i j v w hd ↦ ?_⟩⟩
  rcases eq_or_ne (G.dist i j) 0 with h0 | hpos
  · obtain rfl : i = j := hconn.dist_eq_zero_iff.mp h0
    obtain rfl : v = w := hconn.dist_eq_zero_iff.mp (h0.symm.trans hd).symm
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [alpha_self_one, alpha_self_one]
      have hdeg : ∀ x : V, G.degree x = pathCount G 2 x x := fun x ↦ by
        rw [pathCount_succ, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun k hk ↦
          (pathCount_one_of_adj G ((G.mem_neighborFinset x k).mp hk).symm).symm
      rw [hdeg i, hdeg v]
      exact hp 2 i i v v (by simp)
    · rw [alpha_self_of_ne_one hconn hs1 i, alpha_self_of_ne_one hconn hs1 v]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hvw : G.dist v w = r + 1 := hd.symm.trans hr
    by_cases hs : s ≤ r + 2
    · exact alpha_eq_of_pathCount_succ_step hconn hp hr hvw s hs
    · have h0 : ∀ x y : V, G.dist x y = r + 1 → alpha G s x y = 0 := fun x y hxy ↦ by
        rw [alpha_eq_zero_iff hconn]
        intro k hxk
        have hcases := dist_neighbor_cases hconn (j := y) hxk
        omega
      rw [h0 i j hr, h0 v w hvw]

/-- Entry `(i, j)` of `aeval (G.adjMatrix R) P` depends only on `G.dist i j` when `G` is
strongly symmetric. -/
theorem aeval_adjMatrix_apply_eq_of_dist_eq {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] (hG : IsStronglySymmetric G) {R : Type*} [CommSemiring R]
    (P : R[X]) {i j v w : V} (hd : G.dist i j = G.dist v w) :
    (aeval (G.adjMatrix R) P) i j = (aeval (G.adjMatrix R) P) v w := by
  rw [aeval_eq_sum_range, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, pathCount_eq_adjMatrix_pow,
    pathCount_eq_adjMatrix_pow,
    (isStronglySymmetric_iff_pathCount hG.connected hG.exists_adj).mp hG m i j v w hd]

end PathCharacterization

end Papers.arxiv_2312_01782
