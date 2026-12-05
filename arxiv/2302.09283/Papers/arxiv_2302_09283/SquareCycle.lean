module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

/-!
# Square Cycles, Frames, Windows, and Triangles

This module formalizes the square cycle $C_n^2$ on $\mathbb{Z}/n\mathbb{Z}$ (`ZMod n`), its
cyclic translation automorphisms, and its decomposition into frames, windows, and triangles from
Section 2 of Akihiro Munemasa and Yuuho Tanaka, *Convex subgraphs and spanning trees of the square
cycles* (`arXiv:2302.09283v1`).

## Main declarations

- `Papers.arxiv_2302_09283.squareCycleGraph`: the square cycle $C_n^2$ as the circulant graph on
  `ZMod n` with jumps `{1, 2}`, together with `squareCycleGraph_eq_graphPower` identifying it with
  the second distance power of the cycle circulant graph.
- `Papers.arxiv_2302_09283.squareCycleTranslateIso`: cyclic translation `x ↦ x + d` as an
  automorphism of `squareCycleGraph n`.
- `Papers.arxiv_2302_09283.frameEdge`, `Papers.arxiv_2302_09283.windowEdge`,
  `Papers.arxiv_2302_09283.frameFinset`, `Papers.arxiv_2302_09283.windowFinset`,
  `Papers.arxiv_2302_09283.squareCycleTriangle`: frames $e_i$, windows $f_i$, $\mathcal{F}(n)$,
  $\mathcal{W}(n)$, and triangles $T_i = \{e_i, e_{i+1}, f_i\}$, with injectivity, disjointness,
  cardinalities, and edge-set decompositions for $n \ge 5$.

## Source correspondence

- `arXiv:2302.09283v1`, Section 2 (`\label{sec:2}`, Preliminaries, lines 143–177):
  - Square cycle $C_n^2$ (lines 154–157): `squareCycleGraph`, `mem_edgeSet_squareCycleGraph_iff`,
    `squareCycleGraph_eq_graphPower`.
  - Frames $e_i$, windows $f_i$, $\mathcal{F}(n)$, $\mathcal{W}(n)$, and triangles $T_i$
    (lines 159–177): `frameEdge`, `windowEdge`, `frameFinset`, `windowFinset`,
    `squareCycleTriangle`, `edgeFinset_squareCycleGraph_eq_union`,
    `edgeFinset_squareCycleGraph_eq_biUnion_triangle`,
    `edgeSet_squareCycleGraph_eq_iUnion_triangle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### Arithmetic helpers on `ZMod n` and integer intervals -/

private lemma natCast_zmod_ne_zero {n k : ℕ} (hk₀ : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at hval
  omega

private lemma intCast_zmod_eq_iff_of_Icc {n : ℕ} {a i j : ℤ}
    (hi : i ∈ Finset.Icc a (a + (n : ℤ) - 1)) (hj : j ∈ Finset.Icc a (a + (n : ℤ) - 1)) :
    (i : ZMod n) = (j : ZMod n) ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [Finset.mem_Icc] at hi hj
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨q, hq⟩ := h
  have hn_pos : (0 : ℤ) < n := by omega
  have hlt₁ : -(n : ℤ) < j - i := by omega
  have hlt₂ : j - i < (n : ℤ) := by omega
  rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
  · nlinarith
  · omega
  · nlinarith

/-! ### The square cycle $C_n^2$ -/

/-- The square cycle $C_n^2$ on $\mathbb{Z}/n\mathbb{Z}$, defined as the circulant graph with jumps
$\{1, 2\}$. -/
def squareCycleGraph (n : ℕ) : SimpleGraph (ZMod n) := circulantGraph ({1, 2} : Set (ZMod n))

/-- Definitional unfolding of `squareCycleGraph` as a circulant graph. -/
theorem squareCycleGraph_def (n : ℕ) :
    squareCycleGraph n = circulantGraph ({1, 2} : Set (ZMod n)) := by rfl

/-- Two vertices in `squareCycleGraph n` are adjacent iff they are distinct and differ by $\pm 1$
or $\pm 2$ in `ZMod n`. -/
@[simp, grind =]
theorem squareCycleGraph_adj {n : ℕ} {u v : ZMod n} :
    (squareCycleGraph n).Adj u v ↔
      u ≠ v ∧ (u - v = 1 ∨ u - v = 2 ∨ v - u = 1 ∨ v - u = 2) := by
  simp only [squareCycleGraph_def, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Adjacency in `squareCycleGraph n` is decidable for every `n : ℕ`. -/
scoped instance instDecidableRelSquareCycleGraphAdj (n : ℕ) :
    DecidableRel (squareCycleGraph n).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (u - v = 1 ∨ u - v = 2 ∨ v - u = 1 ∨ v - u = 2))
    squareCycleGraph_adj.symm

/-- The second distance power of the cycle circulant graph on `ZMod n` equals
`squareCycleGraph n`. -/
theorem squareCycleGraph_eq_graphPower (n : ℕ) :
    (circulantGraph ({1} : Set (ZMod n))).graphPower 2 = squareCycleGraph n := by
  let C : SimpleGraph (ZMod n) := circulantGraph ({1} : Set (ZMod n))
  ext u v
  rw [graphPower_adj, squareCycleGraph_adj]
  refine and_congr_right fun huv ↦ ⟨fun hed ↦ ?_, fun hdiff ↦ ?_⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (by simp : ((2 : ℕ) : ℕ∞) ≠ ⊤) hed)
    have hlen : p.length ≤ 2 := Nat.cast_le.mp (hp ▸ hed)
    match p with
    | .nil => exact False.elim (huv rfl)
    | .cons h₁ .nil =>
      simp only [circulantGraph_adj, Set.mem_singleton_iff] at h₁
      exact h₁.2.elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h)))
    | .cons (v := w) h₁ (.cons h₂ .nil) =>
      simp only [circulantGraph_adj, Set.mem_singleton_iff] at h₁ h₂
      rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂
      · exact Or.inr (Or.inl (by linear_combination h₁ + h₂))
      · exact False.elim (huv (by linear_combination h₁ - h₂))
      · exact False.elim (huv (by linear_combination h₂ - h₁))
      · exact Or.inr (Or.inr (Or.inr (by linear_combination h₁ + h₂)))
    | .cons _ (.cons _ (.cons _ _)) =>
      simp only [Walk.length_cons] at hlen; omega
  · have h1 : (1 : ZMod n) ≠ 0 := by
      intro h0
      rcases hdiff with h | h | h | h
      · exact huv (by linear_combination h + h0)
      · exact huv (by linear_combination h + 2 * h0)
      · exact huv (by linear_combination -h - h0)
      · exact huv (by linear_combination -h - 2 * h0)
    have hadj_of_sub {x y : ZMod n} (hxy : x - y = 1) : C.Adj x y := by
      simp only [C, circulantGraph_adj, Set.mem_singleton_iff]
      exact ⟨fun heq ↦ h1 (by rw [← hxy, heq, sub_self]), Or.inl hxy⟩
    rcases hdiff with h | h | h | h
    · exact (edist_le (Walk.cons (hadj_of_sub h) Walk.nil)).trans (by norm_num)
    · have huw : C.Adj u (v + 1) := hadj_of_sub (by linear_combination h)
      have hwv : C.Adj (v + 1) v := hadj_of_sub (add_sub_cancel_left v 1)
      exact (edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))).trans (by norm_num)
    · exact (edist_le (Walk.cons (hadj_of_sub h).symm Walk.nil)).trans (by norm_num)
    · have huw : C.Adj u (u + 1) := (hadj_of_sub (add_sub_cancel_left u 1)).symm
      have hwv : C.Adj (u + 1) v := (hadj_of_sub (by linear_combination h)).symm
      exact (edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))).trans (by norm_num)

/-- Cyclic translation `x ↦ x + d` as a graph automorphism of `squareCycleGraph n`. -/
def squareCycleTranslateIso (n : ℕ) (d : ℤ) : squareCycleGraph n ≃g squareCycleGraph n where
  toFun x := x + (d : ZMod n)
  invFun x := x - (d : ZMod n)
  left_inv x := add_sub_cancel_right x (d : ZMod n)
  right_inv x := sub_add_cancel x (d : ZMod n)
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, squareCycleGraph_def, circulantGraph_adj_translate]

@[simp, grind =]
theorem squareCycleTranslateIso_apply (n : ℕ) (d : ℤ) (x : ZMod n) :
    squareCycleTranslateIso n d x = x + (d : ZMod n) := by rfl

@[simp, grind =]
theorem squareCycleTranslateIso_symm_apply (n : ℕ) (d : ℤ) (x : ZMod n) :
    (squareCycleTranslateIso n d).symm x = x - (d : ZMod n) := by rfl

/-- The inverse of `squareCycleTranslateIso n d` is translation by `-d`. -/
theorem squareCycleTranslateIso_symm (n : ℕ) (d : ℤ) :
    (squareCycleTranslateIso n d).symm = squareCycleTranslateIso n (-d) := by
  ext x; simp [sub_eq_add_neg]

@[simp]
theorem squareCycleTranslateIso_zero (n : ℕ) : squareCycleTranslateIso n 0 = Iso.refl := by
  ext x; simp

/-- Composition of cyclic translation automorphisms adds integer shifts. -/
theorem squareCycleTranslateIso_add (n : ℕ) (d₁ d₂ : ℤ) :
    (squareCycleTranslateIso n d₂).comp (squareCycleTranslateIso n d₁) =
      squareCycleTranslateIso n (d₁ + d₂) := by
  ext x; simp [add_assoc]

/-- Pushing any graph on `ZMod n` forward along `squareCycleTranslateIso n d` agrees with pulling
back along `squareCycleTranslateIso n (-d)`. -/
theorem map_squareCycleTranslateIso_eq_comap (n : ℕ) (G : SimpleGraph (ZMod n)) (d : ℤ) :
    G.map (squareCycleTranslateIso n d) = G.comap (squareCycleTranslateIso n (-d)) := by
  ext u v
  simp only [map_adj', comap_adj, squareCycleTranslateIso_apply, Int.cast_neg, ← sub_eq_add_neg]
  refine ⟨fun ⟨_, u', v', hadj, hu, hv⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · subst hu hv; simpa only [add_sub_cancel_right] using hadj
  · exact ⟨fun huv ↦ hadj.ne (by rw [huv]), u - (d : ZMod n), v - (d : ZMod n), hadj,
      sub_add_cancel u _, sub_add_cancel v _⟩

@[simp]
theorem comap_squareCycleTranslateIso_squareCycleGraph (n : ℕ) (d : ℤ) :
    (squareCycleGraph n).comap (squareCycleTranslateIso n d) = squareCycleGraph n :=
  (squareCycleTranslateIso n d).toEmbedding.comap_eq

@[simp]
theorem map_squareCycleTranslateIso_squareCycleGraph (n : ℕ) (d : ℤ) :
    (squareCycleGraph n).map (squareCycleTranslateIso n d) = squareCycleGraph n := by
  rw [map_squareCycleTranslateIso_eq_comap, comap_squareCycleTranslateIso_squareCycleGraph]

/-- For $n \ge 3$, the edges of `squareCycleGraph n` are precisely the unordered pairs
$\{v_i, v_j\}$ of residue classes of integers $i, j \in \mathbb{Z}$ with $i - j \in \{1, 2\}$. -/
theorem mem_edgeSet_squareCycleGraph_iff {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (ZMod n)} :
    e ∈ (squareCycleGraph n).edgeSet ↔
      ∃ i j : ℤ, (i - j = 1 ∨ i - j = 2) ∧ e = s((i : ZMod n), (j : ZMod n)) := by
  have h1 : (1 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero (k := 1) (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero (k := 2) (by omega) (by omega)
  have hne0 : NeZero n := ⟨by omega⟩
  induction e with
  | h u v =>
    rw [mem_edgeSet, squareCycleGraph_adj]
    refine ⟨fun ⟨_, hdiff⟩ ↦ ?_, fun ⟨i, j, hij, heq⟩ ↦ ?_⟩
    · have hv : ((v.val : ℤ) : ZMod n) = v := by simp
      have hu : ((u.val : ℤ) : ZMod n) = u := by simp
      rcases hdiff with h | h | h | h
      · refine ⟨(v.val : ℤ) + 1, v.val, Or.inl (by ring), ?_⟩
        rw [Int.cast_add, Int.cast_one, hv, show v + 1 = u by linear_combination -h]
      · refine ⟨(v.val : ℤ) + 2, v.val, Or.inr (by ring), ?_⟩
        rw [Int.cast_add, Int.cast_ofNat, hv, show v + 2 = u by linear_combination -h]
      · refine ⟨(u.val : ℤ) + 1, u.val, Or.inl (by ring), ?_⟩
        rw [Int.cast_add, Int.cast_one, hu, show u + 1 = v by linear_combination -h, Sym2.eq_swap]
      · refine ⟨(u.val : ℤ) + 2, u.val, Or.inr (by ring), ?_⟩
        rw [Int.cast_add, Int.cast_ofNat, hu, show u + 2 = v by linear_combination -h, Sym2.eq_swap]
    · have hij_adj : s((i : ZMod n), (j : ZMod n)) ∈ (squareCycleGraph n).edgeSet := by
        rw [mem_edgeSet, squareCycleGraph_adj]
        rcases hij with h | h
        · have hsub : (i : ZMod n) - (j : ZMod n) = 1 := by rw [← Int.cast_sub, h, Int.cast_one]
          exact ⟨fun he ↦ h1 (by rw [← hsub, he, sub_self]), Or.inl hsub⟩
        · have hsub : (i : ZMod n) - (j : ZMod n) = 2 := by rw [← Int.cast_sub, h, Int.cast_ofNat]
          exact ⟨fun he ↦ h2 (by rw [← hsub, he, sub_self]), Or.inr (Or.inl hsub)⟩
      rw [← squareCycleGraph_adj, ← mem_edgeSet, heq]
      exact hij_adj

/-! ### Frames, windows, and triangles of $C_n^2$ -/

/-- The $i$-th frame edge $e_i = \{v_i, v_{i+1}\}$ on `ZMod n`. -/
def frameEdge (n : ℕ) (i : ℤ) : Sym2 (ZMod n) := s((i : ZMod n), ((i + 1 : ℤ) : ZMod n))

/-- Definitional unfolding of `frameEdge`. -/
theorem frameEdge_def (n : ℕ) (i : ℤ) :
    frameEdge n i = s((i : ZMod n), ((i + 1 : ℤ) : ZMod n)) := by rfl

/-- The $i$-th window edge $f_i = \{v_i, v_{i+2}\}$ on `ZMod n`. -/
def windowEdge (n : ℕ) (i : ℤ) : Sym2 (ZMod n) := s((i : ZMod n), ((i + 2 : ℤ) : ZMod n))

/-- Definitional unfolding of `windowEdge`. -/
theorem windowEdge_def (n : ℕ) (i : ℤ) :
    windowEdge n i = s((i : ZMod n), ((i + 2 : ℤ) : ZMod n)) := by rfl

/-- The finite set $\mathcal{F}(n) = \{e_i \mid 1 \le i \le n\}$ of frame edges on `ZMod n`. -/
def frameFinset (n : ℕ) : Finset (Sym2 (ZMod n)) := (Finset.Icc (1 : ℤ) n).image (frameEdge n)

/-- Definitional unfolding of `frameFinset`. -/
theorem frameFinset_def (n : ℕ) :
    frameFinset n = (Finset.Icc (1 : ℤ) n).image (frameEdge n) := by rfl

/-- The finite set $\mathcal{W}(n) = \{f_i \mid 0 \le i \le n - 1\}$ of window edges on `ZMod n`. -/
def windowFinset (n : ℕ) : Finset (Sym2 (ZMod n)) :=
  (Finset.Icc (0 : ℤ) ((n : ℤ) - 1)).image (windowEdge n)

/-- Definitional unfolding of `windowFinset`. -/
theorem windowFinset_def (n : ℕ) :
    windowFinset n = (Finset.Icc (0 : ℤ) ((n : ℤ) - 1)).image (windowEdge n) := by rfl

/-- The $i$-th triangle $T_i = \{e_i, e_{i+1}, f_i\}$ of `squareCycleGraph n`. -/
def squareCycleTriangle (n : ℕ) (i : ℤ) : Finset (Sym2 (ZMod n)) :=
  {frameEdge n i, frameEdge n (i + 1), windowEdge n i}

/-- Definitional unfolding of `squareCycleTriangle`. -/
theorem squareCycleTriangle_def (n : ℕ) (i : ℤ) :
    squareCycleTriangle n i = {frameEdge n i, frameEdge n (i + 1), windowEdge n i} := by rfl

/-- `frameEdge n i` depends only on the residue class `(i : ZMod n)`. -/
theorem frameEdge_congr {n : ℕ} {i j : ℤ} (h : (i : ZMod n) = (j : ZMod n)) :
    frameEdge n i = frameEdge n j := by
  simp only [frameEdge_def, Int.cast_add, Int.cast_one, h]

/-- `windowEdge n i` depends only on the residue class `(i : ZMod n)`. -/
theorem windowEdge_congr {n : ℕ} {i j : ℤ} (h : (i : ZMod n) = (j : ZMod n)) :
    windowEdge n i = windowEdge n j := by
  simp only [windowEdge_def, Int.cast_add, Int.cast_ofNat, h]

/-- `squareCycleTriangle n i` depends only on the residue class `(i : ZMod n)`. -/
theorem squareCycleTriangle_congr {n : ℕ} {i j : ℤ} (h : (i : ZMod n) = (j : ZMod n)) :
    squareCycleTriangle n i = squareCycleTriangle n j := by
  have h1 : ((i + 1 : ℤ) : ZMod n) = ((j + 1 : ℤ) : ZMod n) := by simp [h]
  rw [squareCycleTriangle_def, squareCycleTriangle_def, frameEdge_congr h, frameEdge_congr h1,
    windowEdge_congr h]

@[simp, grind =]
theorem frameEdge_add_natCast (n : ℕ) (i : ℤ) : frameEdge n (i + n) = frameEdge n i :=
  frameEdge_congr (by simp)

@[simp, grind =]
theorem windowEdge_add_natCast (n : ℕ) (i : ℤ) : windowEdge n (i + n) = windowEdge n i :=
  windowEdge_congr (by simp)

@[simp, grind =]
theorem squareCycleTriangle_add_natCast (n : ℕ) (i : ℤ) :
    squareCycleTriangle n (i + n) = squareCycleTriangle n i := squareCycleTriangle_congr (by simp)

@[simp, grind =]
theorem frameEdge_natCast (n : ℕ) : frameEdge n n = frameEdge n 0 := frameEdge_congr (by simp)

@[simp, grind =]
theorem windowEdge_natCast (n : ℕ) : windowEdge n n = windowEdge n 0 := windowEdge_congr (by simp)

@[simp, grind =]
theorem squareCycleTriangle_natCast (n : ℕ) :
    squareCycleTriangle n n = squareCycleTriangle n 0 := squareCycleTriangle_congr (by simp)

@[simp, grind =]
theorem frameEdge_emod (n : ℕ) (i : ℤ) : frameEdge n (i % n) = frameEdge n i :=
  frameEdge_congr (by simp)

@[simp, grind =]
theorem windowEdge_emod (n : ℕ) (i : ℤ) : windowEdge n (i % n) = windowEdge n i :=
  windowEdge_congr (by simp)

@[simp, grind =]
theorem squareCycleTriangle_emod (n : ℕ) (i : ℤ) :
    squareCycleTriangle n (i % n) = squareCycleTriangle n i := squareCycleTriangle_congr (by simp)

@[grind =]
theorem map_frameEdge_squareCycleTranslateIso (n : ℕ) (d i : ℤ) :
    Sym2.map (squareCycleTranslateIso n d) (frameEdge n i) = frameEdge n (i + d) := by
  simp only [frameEdge_def, Sym2.map_mk, squareCycleTranslateIso_apply, Int.cast_add, Int.cast_one]
  congr 1; ring

@[grind =]
theorem map_frameEdge_squareCycleTranslateIso_symm (n : ℕ) (d i : ℤ) :
    Sym2.map (squareCycleTranslateIso n d).symm (frameEdge n i) = frameEdge n (i - d) := by
  rw [squareCycleTranslateIso_symm, map_frameEdge_squareCycleTranslateIso, sub_eq_add_neg]

@[grind =]
theorem map_windowEdge_squareCycleTranslateIso (n : ℕ) (d i : ℤ) :
    Sym2.map (squareCycleTranslateIso n d) (windowEdge n i) = windowEdge n (i + d) := by
  simp only [windowEdge_def, Sym2.map_mk, squareCycleTranslateIso_apply, Int.cast_add,
    Int.cast_ofNat]
  congr 1; ring

@[grind =]
theorem map_windowEdge_squareCycleTranslateIso_symm (n : ℕ) (d i : ℤ) :
    Sym2.map (squareCycleTranslateIso n d).symm (windowEdge n i) = windowEdge n (i - d) := by
  rw [squareCycleTranslateIso_symm, map_windowEdge_squareCycleTranslateIso, sub_eq_add_neg]

@[simp, grind =]
theorem image_squareCycleTriangle_squareCycleTranslateIso (n : ℕ) (d i : ℤ) :
    (squareCycleTriangle n i).image (Sym2.map (squareCycleTranslateIso n d)) =
      squareCycleTriangle n (i + d) := by
  simp only [squareCycleTriangle_def, Finset.image_insert, Finset.image_singleton,
    map_frameEdge_squareCycleTranslateIso, map_windowEdge_squareCycleTranslateIso]
  rw [show i + 1 + d = i + d + 1 by ring]

@[simp, grind =]
theorem image_squareCycleTriangle_squareCycleTranslateIso_symm (n : ℕ) (d i : ℤ) :
    (squareCycleTriangle n i).image (Sym2.map (squareCycleTranslateIso n d).symm) =
      squareCycleTriangle n (i - d) := by
  rw [squareCycleTranslateIso_symm, image_squareCycleTriangle_squareCycleTranslateIso,
    sub_eq_add_neg]

/-- For $n \ge 5$, every frame edge $e_i$ belongs to the edge set of `squareCycleGraph n`. -/
theorem frameEdge_mem_edgeSet {n : ℕ} (hn : 5 ≤ n) (i : ℤ) :
    frameEdge n i ∈ (squareCycleGraph n).edgeSet := by
  rw [mem_edgeSet_squareCycleGraph_iff (by omega)]
  exact ⟨i + 1, i, Or.inl (by ring), Sym2.eq_swap⟩

/-- For $n \ge 5$, every window edge $f_i$ belongs to the edge set of `squareCycleGraph n`. -/
theorem windowEdge_mem_edgeSet {n : ℕ} (hn : 5 ≤ n) (i : ℤ) :
    windowEdge n i ∈ (squareCycleGraph n).edgeSet := by
  rw [mem_edgeSet_squareCycleGraph_iff (by omega)]
  exact ⟨i + 2, i, Or.inr (by ring), Sym2.eq_swap⟩

/-- For $n \ge 5$, two frame edges $e_i$ and $e_j$ are equal iff $i \equiv j \pmod n$. -/
theorem frameEdge_eq_frameEdge_iff {n : ℕ} (hn : 5 ≤ n) {i j : ℤ} :
    frameEdge n i = frameEdge n j ↔ (i : ZMod n) = (j : ZMod n) := by
  refine ⟨fun h ↦ ?_, frameEdge_congr⟩
  have h2 : (2 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero (k := 2) (by omega) (by omega)
  simp only [frameEdge_def, Sym2.eq_iff, Int.cast_add, Int.cast_one] at h
  rcases h with ⟨h, _⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact False.elim (h2 (by linear_combination h₂ - h₁))

/-- For $n \ge 5$, two window edges $f_i$ and $f_j$ are equal iff $i \equiv j \pmod n$. -/
theorem windowEdge_eq_windowEdge_iff {n : ℕ} (hn : 5 ≤ n) {i j : ℤ} :
    windowEdge n i = windowEdge n j ↔ (i : ZMod n) = (j : ZMod n) := by
  refine ⟨fun h ↦ ?_, windowEdge_congr⟩
  have h4 : (4 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero (k := 4) (by omega) (by omega)
  simp only [windowEdge_def, Sym2.eq_iff, Int.cast_add, Int.cast_ofNat] at h
  rcases h with ⟨h, _⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact False.elim (h4 (by linear_combination h₂ - h₁))

/-- For $n \ge 5$, no frame edge $e_i$ coincides with any window edge $f_j$. -/
theorem frameEdge_ne_windowEdge {n : ℕ} (hn : 5 ≤ n) (i j : ℤ) :
    frameEdge n i ≠ windowEdge n j := by
  have h1 : (1 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero (k := 1) (by omega) (by omega)
  have h3 : (3 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero (k := 3) (by omega) (by omega)
  intro h
  simp only [frameEdge_def, windowEdge_def, Sym2.eq_iff, Int.cast_add, Int.cast_one,
    Int.cast_ofNat] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h1 (by linear_combination h₁ - h₂)
  · exact h3 (by linear_combination h₂ - h₁)

/-- For $n \ge 5$, `frameFinset n` consists precisely of all frame edges $e_i$ ($i \in \mathbb{Z}$).
-/
theorem mem_frameFinset_iff {n : ℕ} (hn : 5 ≤ n) {e : Sym2 (ZMod n)} :
    e ∈ frameFinset n ↔ ∃ i : ℤ, frameEdge n i = e := by
  rw [frameFinset_def, Finset.mem_image]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  have hn₀ : (0 : ℤ) < n := by omega
  refine ⟨(i - 1) % (n : ℤ) + 1, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have := Int.emod_nonneg (i - 1) hn₀.ne'; omega
  · have := Int.emod_lt_of_pos (i - 1) hn₀; omega
  · rw [← hi]
    apply frameEdge_congr
    calc
      (((i - 1) % (n : ℤ) + 1 : ℤ) : ZMod n) = (((i - 1) % (n : ℤ) : ℤ) : ZMod n) + 1 := by
        push_cast; rfl
      _ = ((i - 1 : ℤ) : ZMod n) + 1 := by simp
      _ = (i : ZMod n) := by push_cast; ring

/-- For $n \ge 5$, `windowFinset n` consists precisely of all window edges $f_i$
($i \in \mathbb{Z}$). -/
theorem mem_windowFinset_iff {n : ℕ} (hn : 5 ≤ n) {e : Sym2 (ZMod n)} :
    e ∈ windowFinset n ↔ ∃ i : ℤ, windowEdge n i = e := by
  rw [windowFinset_def, Finset.mem_image]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  have hn₀ : (0 : ℤ) < n := by omega
  refine ⟨i % (n : ℤ), Finset.mem_Icc.mpr ⟨Int.emod_nonneg i hn₀.ne', ?_⟩, ?_⟩
  · have := Int.emod_lt_of_pos i hn₀; omega
  · rw [← hi, windowEdge_emod]

/-- For $n \ge 5$, the sets $\mathcal{F}(n)$ of frames and $\mathcal{W}(n)$ of windows are
disjoint. -/
theorem disjoint_frameFinset_windowFinset {n : ℕ} (hn : 5 ≤ n) :
    Disjoint (frameFinset n) (windowFinset n) := by
  rw [Finset.disjoint_left]
  intro e hf hw
  obtain ⟨i, rfl⟩ := (mem_frameFinset_iff hn).mp hf
  obtain ⟨j, hj⟩ := (mem_windowFinset_iff hn).mp hw
  exact frameEdge_ne_windowEdge hn i j hj.symm

/-- For $n \ge 5$, there are exactly $n$ frame edges in $\mathcal{F}(n)$. -/
theorem card_frameFinset {n : ℕ} (hn : 5 ≤ n) : (frameFinset n).card = n := by
  rw [frameFinset_def, Finset.card_image_of_injOn]
  · rw [Int.card_Icc]; omega
  · intro i hi j hj hij
    rw [Finset.mem_coe] at hi hj
    have hi' : i ∈ Finset.Icc (1 : ℤ) (1 + (n : ℤ) - 1) := by simpa [add_sub_cancel_left] using hi
    have hj' : j ∈ Finset.Icc (1 : ℤ) (1 + (n : ℤ) - 1) := by simpa [add_sub_cancel_left] using hj
    exact (intCast_zmod_eq_iff_of_Icc hi' hj').mp ((frameEdge_eq_frameEdge_iff hn).mp hij)

/-- For $n \ge 5$, there are exactly $n$ window edges in $\mathcal{W}(n)$. -/
theorem card_windowFinset {n : ℕ} (hn : 5 ≤ n) : (windowFinset n).card = n := by
  rw [windowFinset_def, Finset.card_image_of_injOn]
  · rw [Int.card_Icc]; omega
  · intro i hi j hj hij
    rw [Finset.mem_coe] at hi hj
    have hi' : i ∈ Finset.Icc (0 : ℤ) (0 + (n : ℤ) - 1) := by simpa only [zero_add] using hi
    have hj' : j ∈ Finset.Icc (0 : ℤ) (0 + (n : ℤ) - 1) := by simpa only [zero_add] using hj
    exact (intCast_zmod_eq_iff_of_Icc hi' hj').mp ((windowEdge_eq_windowEdge_iff hn).mp hij)

/-- For $n \ge 5$, every triangle $T_i = \{e_i, e_{i+1}, f_i\}$ has cardinality $3$. -/
theorem card_squareCycleTriangle {n : ℕ} (hn : 5 ≤ n) (i : ℤ) :
    (squareCycleTriangle n i).card = 3 := by
  have h1 : (1 : ZMod n) ≠ 0 := by simpa using natCast_zmod_ne_zero (k := 1) (by omega) (by omega)
  have hne01 : frameEdge n i ≠ frameEdge n (i + 1) := by
    rw [ne_eq, frameEdge_eq_frameEdge_iff hn, Int.cast_add, Int.cast_one]
    exact fun h ↦ h1 (by linear_combination -h)
  rw [squareCycleTriangle_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [frameEdge_ne_windowEdge hn (i + 1) i]
  · simp [hne01, frameEdge_ne_windowEdge hn i i]

/-- For $n \ge 5$, an unordered pair belongs to the edge set of `squareCycleGraph n` iff it is a
frame edge or a window edge. -/
theorem mem_edgeSet_squareCycleGraph_iff_frame_or_window {n : ℕ} (hn : 5 ≤ n)
    {e : Sym2 (ZMod n)} :
    e ∈ (squareCycleGraph n).edgeSet ↔
      (∃ i : ℤ, frameEdge n i = e) ∨ (∃ i : ℤ, windowEdge n i = e) := by
  refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, j, hij, rfl⟩ := (mem_edgeSet_squareCycleGraph_iff (by omega)).mp he
    rcases hij with hij | hij
    · exact Or.inl ⟨j, by rw [show i = j + 1 by omega, frameEdge_def, Sym2.eq_swap]⟩
    · exact Or.inr ⟨j, by rw [show i = j + 2 by omega, windowEdge_def, Sym2.eq_swap]⟩
  · rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact frameEdge_mem_edgeSet hn i
    · exact windowEdge_mem_edgeSet hn i

/-- For $n \ge 5$, the edge set of `squareCycleGraph n` is the union of $\mathcal{F}(n)$ and
$\mathcal{W}(n)$. -/
theorem edgeSet_squareCycleGraph_eq_union {n : ℕ} (hn : 5 ≤ n) :
    (squareCycleGraph n).edgeSet =
      (frameFinset n : Set (Sym2 (ZMod n))) ∪ (windowFinset n : Set (Sym2 (ZMod n))) := by
  ext e
  simp only [Set.mem_union, Finset.mem_coe, mem_frameFinset_iff hn, mem_windowFinset_iff hn,
    mem_edgeSet_squareCycleGraph_iff_frame_or_window hn]

/-- For $n \ge 5$, the edge finset of `squareCycleGraph n` decomposes as
$\mathcal{F}(n) \cup \mathcal{W}(n)$. -/
theorem edgeFinset_squareCycleGraph_eq_union {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (squareCycleGraph n).edgeFinset = frameFinset n ∪ windowFinset n := by
  rw [← Finset.coe_inj]; push_cast; exact edgeSet_squareCycleGraph_eq_union hn

/-- For $n \ge 5$, the edge finset of `squareCycleGraph n` is the union of the triangles $T_i$ for
$0 \le i \le n - 1$. -/
theorem edgeFinset_squareCycleGraph_eq_biUnion_triangle {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (squareCycleGraph n).edgeFinset =
      (Finset.Icc (0 : ℤ) ((n : ℤ) - 1)).biUnion (squareCycleTriangle n) := by
  rw [edgeFinset_squareCycleGraph_eq_union hn]
  ext e
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨fun h ↦ ?_, fun ⟨i, _, hi⟩ ↦ ?_⟩
  · rcases h with hf | hw
    · rw [frameFinset_def, Finset.mem_image] at hf
      obtain ⟨i, hi, rfl⟩ := hf
      rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, ⟨by omega, by omega⟩, by simp [squareCycleTriangle_def]⟩
    · rw [windowFinset_def, Finset.mem_image] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      exact ⟨i, Finset.mem_Icc.mp hi, by simp [squareCycleTriangle_def]⟩
  · simp only [squareCycleTriangle_def, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Or.inl ((mem_frameFinset_iff hn).mpr ⟨i, rfl⟩)
    · exact Or.inl ((mem_frameFinset_iff hn).mpr ⟨i + 1, rfl⟩)
    · exact Or.inr ((mem_windowFinset_iff hn).mpr ⟨i, rfl⟩)

/-- For $n \ge 5$, the edge set of `squareCycleGraph n` is the union of all triangles $T_i$
($i \in \mathbb{Z}$). -/
theorem edgeSet_squareCycleGraph_eq_iUnion_triangle {n : ℕ} (hn : 5 ≤ n) :
    (squareCycleGraph n).edgeSet =
      ⋃ i : ℤ, (squareCycleTriangle n i : Set (Sym2 (ZMod n))) := by
  ext e
  simp only [Set.mem_iUnion, Finset.mem_coe, mem_edgeSet_squareCycleGraph_iff_frame_or_window hn]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact ⟨i, by simp [squareCycleTriangle_def]⟩
  · simp only [squareCycleTriangle_def, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨i + 1, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

end Papers.arxiv_2302_09283

end
