module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keira Behal, Tien Chih, "Fundamental Groups
   of Hamming Graphs", arXiv:2308.02938 (v3), https://arxiv.org/abs/2308.02938. Original paper
   copyright (c) 2023–2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.TimesHomotopy

/-!
# Shared Hamming Graph Walk Utilities and Ground Walks

This module provides shared basepoint, coordinate-difference, coordinate-step-count, coordinate
slice embedding, and ground-walk infrastructure for uniform Hamming graphs
`SimpleGraph.uniformHammingGraph d q` ($H(d, q)$) used throughout the formalization of
Behal–Chih (`arXiv:2308.02938v3`).

## Main declarations

- `Papers.arxiv_2308_02938.origin`, `Papers.arxiv_2308_02938.origin_apply`: the all-zero
  basepoint $\mathbf{0} \in V(H(d, q))$.
- `Papers.arxiv_2308_02938.diffCoord`, `Papers.arxiv_2308_02938.diffCoord_ne`,
  `Papers.arxiv_2308_02938.eq_of_ne_diffCoord`, `Papers.arxiv_2308_02938.diffCoord_eq_of_ne`,
  `Papers.arxiv_2308_02938.diffCoord_eq_iff`, `Papers.arxiv_2308_02938.diffCoord_symm`,
  `Papers.arxiv_2308_02938.diffCoord_update`, `Papers.arxiv_2308_02938.update_eq_of_adj`:
  extraction of the unique coordinate changed across an edge of $H(d, q)$.
- `Papers.arxiv_2308_02938.coordStepCount`, `Papers.arxiv_2308_02938.coordStepCount_append`,
  `Papers.arxiv_2308_02938.coordStepCount_reverse`,
  `Papers.arxiv_2308_02938.sum_coordStepCount_eq_length`,
  `Papers.arxiv_2308_02938.eq_of_coordStepCount_eq_zero`,
  `Papers.arxiv_2308_02938.coordStepCount_eq_zero_of_all_eq`: number of walk steps modifying a
  given coordinate.
- `Papers.arxiv_2308_02938.coordSliceHom`, `Papers.arxiv_2308_02938.groundWalkOf`,
  `Papers.arxiv_2308_02938.IsGroundWalk`,
  `Papers.arxiv_2308_02938.isGroundWalk_iff_length_three_and_support`,
  `Papers.arxiv_2308_02938.topThreeLoop`, `Papers.arxiv_2308_02938.groundWalk`,
  `Papers.arxiv_2308_02938.groundWalk_eq_map_coordSliceHom`,
  `Papers.arxiv_2308_02938.groundWalkClass`: coordinate $K_q$-slices and length-$3$ ground walks
  $U_i$ at the origin.

## Source correspondence

Formalized from `Template.tex` (`arXiv:2308.02938v3`):
- Section 2: `origin`, `diffCoord`, `coordStepCount`, `coordSliceHom`.
- Section 4: `groundWalkOf`, `IsGroundWalk`,
  `isGroundWalk_iff_length_three_and_support`, `topThreeLoop`, `groundWalk`, `groundWalkClass`.
-/

public section

namespace Papers.arxiv_2308_02938

open SimpleGraph

/-! ### 1. Origin Basepoint -/

section Origin

/-- The all-zero basepoint vertex $\mathbf{0} = (0, \dots, 0)$ in `uniformHammingGraph d q`. -/
def origin (d : ℕ) {q : ℕ} [NeZero q] : Fin d → Fin q :=
  fun _ ↦ 0

/-- Definitional expansion of `origin`. -/
theorem origin_def (d : ℕ) {q : ℕ} [NeZero q] :
    origin d (q := q) = fun _ ↦ 0 := by rfl

/-- Every coordinate of `origin d` is `0`. -/
@[simp] theorem origin_apply {d q : ℕ} [NeZero q] (i : Fin d) :
    origin d (q := q) i = 0 := by rfl

end Origin

/-! ### 2. Edge Coordinate-Difference Extraction -/

section DiffCoord

/-- The unique coordinate at which two adjacent vertices of `uniformHammingGraph d q` differ. -/
noncomputable def diffCoord {d q : ℕ} {x y : Fin d → Fin q}
    (h : (uniformHammingGraph d q).Adj x y) : Fin d :=
  Classical.choose (uniformHammingGraph_adj.mp h)

/-- Two adjacent vertices in `uniformHammingGraph d q` differ at `diffCoord h`. -/
theorem diffCoord_ne {d q : ℕ} {x y : Fin d → Fin q}
    (h : (uniformHammingGraph d q).Adj x y) : x (diffCoord h) ≠ y (diffCoord h) :=
  (Classical.choose_spec (uniformHammingGraph_adj.mp h)).1

/-- Two adjacent vertices in `uniformHammingGraph d q` agree at every coordinate other than
`diffCoord h`. -/
theorem eq_of_ne_diffCoord {d q : ℕ} {x y : Fin d → Fin q}
    (h : (uniformHammingGraph d q).Adj x y) {j : Fin d} (hj : j ≠ diffCoord h) : x j = y j :=
  (Classical.choose_spec (uniformHammingGraph_adj.mp h)).2 j hj

/-- If adjacent vertices `x` and `y` differ at coordinate `j`, then `diffCoord h = j`. -/
theorem diffCoord_eq_of_ne {d q : ℕ} {x y : Fin d → Fin q}
    (h : (uniformHammingGraph d q).Adj x y) {j : Fin d} (hj : x j ≠ y j) : diffCoord h = j := by
  by_contra hne
  exact hj (eq_of_ne_diffCoord h (Ne.symm hne))

/-- `diffCoord h = j` holds if and only if `x` and `y` differ at coordinate `j`. -/
theorem diffCoord_eq_iff {d q : ℕ} {x y : Fin d → Fin q}
    (h : (uniformHammingGraph d q).Adj x y) (j : Fin d) : diffCoord h = j ↔ x j ≠ y j :=
  ⟨fun hij ↦ hij ▸ diffCoord_ne h, diffCoord_eq_of_ne h⟩

/-- Reversing an edge preserves its differing coordinate. -/
theorem diffCoord_symm {d q : ℕ} {x y : Fin d → Fin q}
    (h : (uniformHammingGraph d q).Adj x y) : diffCoord h.symm = diffCoord h :=
  diffCoord_eq_of_ne h.symm (diffCoord_ne h).symm

/-- Updating coordinate `i` of `x` to a distinct value `a` produces an edge with `diffCoord = i`. -/
theorem diffCoord_update {d q : ℕ} (x : Fin d → Fin q) (i : Fin d) {a : Fin q}
    (ha : x i ≠ a) (h : (uniformHammingGraph d q).Adj x (Function.update x i a)) :
    diffCoord h = i :=
  diffCoord_eq_of_ne h (by simpa using ha)

/-- Updating `x` at `diffCoord h` to `y (diffCoord h)` recovers the neighbor `y`. -/
theorem update_eq_of_adj {d q : ℕ} {x y : Fin d → Fin q}
    (h : (uniformHammingGraph d q).Adj x y) :
    Function.update x (diffCoord h) (y (diffCoord h)) = y := by
  funext j
  by_cases hj : j = diffCoord h
  · subst hj; simp
  · simp [hj, eq_of_ne_diffCoord h hj]

end DiffCoord

/-! ### 3. Coordinate Step Counts on Walks -/

section CoordStepCount

/-- The number of steps in a walk in `uniformHammingGraph d q` that modify coordinate `i`. -/
noncomputable def coordStepCount {d q : ℕ} (i : Fin d) :
    ∀ {u v : Fin d → Fin q}, (uniformHammingGraph d q).Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons h w => (if diffCoord h = i then 1 else 0) + coordStepCount i w

/-- The trivial walk makes `0` steps in every coordinate. -/
@[simp] theorem coordStepCount_nil {d q : ℕ} (i : Fin d) (u : Fin d → Fin q) :
    coordStepCount i (.nil : (uniformHammingGraph d q).Walk u u) = 0 := by rfl

/-- Step-count recurrence along `Walk.cons`. -/
@[simp] theorem coordStepCount_cons {d q : ℕ} (i : Fin d) {u v w : Fin d → Fin q}
    (h : (uniformHammingGraph d q).Adj u v) (p : (uniformHammingGraph d q).Walk v w) :
    coordStepCount i (.cons h p) =
      (if diffCoord h = i then 1 else 0) + coordStepCount i p := by rfl

/-- Coordinate step counts are additive under walk concatenation. -/
@[simp] theorem coordStepCount_append {d q : ℕ} (i : Fin d) {u v w : Fin d → Fin q}
    (p : (uniformHammingGraph d q).Walk u v) (r : (uniformHammingGraph d q).Walk v w) :
    coordStepCount i (p.append r) = coordStepCount i p + coordStepCount i r := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, Nat.add_assoc]

/-- Reversing a walk preserves the number of steps modifying coordinate `i`. -/
@[simp] theorem coordStepCount_reverse {d q : ℕ} (i : Fin d) {u v : Fin d → Fin q}
    (p : (uniformHammingGraph d q).Walk u v) :
    coordStepCount i p.reverse = coordStepCount i p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [Walk.reverse_cons, coordStepCount_append, coordStepCount_cons,
      coordStepCount_nil, Nat.add_zero, ih]
    rw [diffCoord_symm h, Nat.add_comm]

/-- Endpoint-transport `Walk.copy` preserves coordinate step counts. -/
@[simp] theorem coordStepCount_copy {d q : ℕ} (i : Fin d) {u v u' v' : Fin d → Fin q}
    (p : (uniformHammingGraph d q).Walk u v) (hu : u = u') (hv : v = v') :
    coordStepCount i (p.copy hu hv) = coordStepCount i p := by
  subst hu; subst hv; rfl

/-- The sum of coordinate step counts across all `d` coordinates equals the walk length. -/
@[simp] theorem sum_coordStepCount_eq_length {d q : ℕ} {u v : Fin d → Fin q}
    (w : (uniformHammingGraph d q).Walk u v) :
    ∑ i : Fin d, coordStepCount i w = w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    simp [Finset.sum_add_distrib, ih, Nat.add_comm]

/-- If a walk takes no steps in coordinate `i`, then every vertex on the walk has the same `i`-th
coordinate as its start vertex. -/
theorem eq_of_mem_support_of_coordStepCount_eq_zero {d q : ℕ} {i : Fin d}
    {u v : Fin d → Fin q} {w : (uniformHammingGraph d q).Walk u v}
    (hw : coordStepCount i w = 0) {x : Fin d → Fin q} (hx : x ∈ w.support) : x i = u i := by
  induction w with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    rw [hx]
  | @cons u y v h p ih =>
    simp only [coordStepCount_cons, Nat.add_eq_zero_iff] at hw
    have hne : diffCoord h ≠ i := by
      intro heq
      simp [heq] at hw
    have huy : u i = y i := eq_of_ne_diffCoord h hne.symm
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxp
    · rfl
    · exact (ih hw.2 hxp).trans huy.symm

/-- If a walk takes no steps in coordinate `i`, then its endpoints agree in coordinate `i`. -/
theorem eq_of_coordStepCount_eq_zero {d q : ℕ} {i : Fin d}
    {u v : Fin d → Fin q} {w : (uniformHammingGraph d q).Walk u v}
    (hw : coordStepCount i w = 0) : u i = v i :=
  (eq_of_mem_support_of_coordStepCount_eq_zero hw w.end_mem_support).symm

/-- If every vertex in a walk has the same `i`-th coordinate as its start vertex, then the walk
takes zero steps in coordinate `i`. -/
theorem coordStepCount_eq_zero_of_all_eq {d q : ℕ} {i : Fin d}
    {u v : Fin d → Fin q} {w : (uniformHammingGraph d q).Walk u v}
    (h : ∀ x ∈ w.support, x i = u i) : coordStepCount i w = 0 := by
  induction w with
  | nil => simp
  | @cons u y v hadj p ih =>
    have hy : y i = u i := h y (by simp [Walk.support_cons, p.start_mem_support])
    have hne : diffCoord hadj ≠ i := by
      rw [ne_eq, diffCoord_eq_iff]
      exact not_not.mpr hy.symm
    have hp : coordStepCount i p = 0 := by
      refine ih fun x hx ↦ ?_
      exact (h x (by simp [Walk.support_cons, hx])).trans hy.symm
    simp [hne, hp]

/-- A walk takes zero steps in coordinate `i` if and only if every vertex in its support shares the
`i`-th coordinate of its starting vertex. -/
theorem coordStepCount_eq_zero_iff {d q : ℕ} {i : Fin d}
    {u v : Fin d → Fin q} {w : (uniformHammingGraph d q).Walk u v} :
    coordStepCount i w = 0 ↔ ∀ x ∈ w.support, x i = u i :=
  ⟨fun hw _ hx ↦ eq_of_mem_support_of_coordStepCount_eq_zero hw hx,
    coordStepCount_eq_zero_of_all_eq⟩

end CoordStepCount

/-! ### 4. Coordinate Slices and Ground Walks -/

section GroundWalks

/-- The graph homomorphism embedding the complete graph $K_q$ as the `i`-th coordinate slice
through the origin of `uniformHammingGraph d q`. -/
def coordSliceHom {d q : ℕ} [NeZero q] (i : Fin d) :
    (⊤ : SimpleGraph (Fin q)) →g uniformHammingGraph d q where
  toFun a := Function.update (origin d) i a
  map_rel' {a b} hab := by
    rw [top_adj] at hab
    rw [uniformHammingGraph_adj]
    exact ⟨i, by simpa using hab, fun j hj ↦ by simp [hj]⟩

/-- Evaluation of `coordSliceHom`. -/
@[simp] theorem coordSliceHom_apply {d q : ℕ} [NeZero q] (i : Fin d) (a : Fin q) :
    coordSliceHom i a = Function.update (origin d) i a := by rfl

/-- `coordSliceHom i` maps `0` to the origin vertex. -/
theorem coordSliceHom_zero {d q : ℕ} [NeZero q] (i : Fin d) :
    coordSliceHom i (0 : Fin q) = origin d := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- `coordSliceHom i` maps `⟨0, hq⟩` to the origin vertex. -/
theorem coordSliceHom_mk_zero {d q : ℕ} [NeZero q] (hq : 0 < q) (i : Fin d) :
    coordSliceHom i ⟨0, hq⟩ = origin d := by
  have h0 : (⟨0, hq⟩ : Fin q) = 0 := Fin.ext (by simp)
  rw [h0, coordSliceHom_zero]

/-- `coordSliceHom i` is injective on vertices. -/
theorem coordSliceHom_injective {d q : ℕ} [NeZero q] (i : Fin d) :
    Function.Injective (coordSliceHom (d := d) (q := q) i) := by
  intro a b hab
  have := congrFun hab i
  simpa using this

/-- Every step of a walk mapped through `coordSliceHom i` modifies coordinate `i`. -/
theorem coordStepCount_map_coordSliceHom_self {d q : ℕ} [NeZero q] (i : Fin d) {a b : Fin q}
    (w : (⊤ : SimpleGraph (Fin q)).Walk a b) :
    coordStepCount i (w.map (coordSliceHom i)) = w.length := by
  induction w with
  | nil => simp
  | @cons a x b h p ih =>
    simp only [Walk.map_cons, coordStepCount_cons, Walk.length_cons, ih]
    have hax : a ≠ x := by rwa [top_adj] at h
    rw [diffCoord_eq_of_ne _ (j := i) (by simpa using hax)]
    simp [Nat.add_comm]

/-- A walk mapped through `coordSliceHom i` takes zero steps in every coordinate `j ≠ i`. -/
theorem coordStepCount_map_coordSliceHom_of_ne {d q : ℕ} [NeZero q] {i j : Fin d} (hji : j ≠ i)
    {a b : Fin q} (w : (⊤ : SimpleGraph (Fin q)).Walk a b) :
    coordStepCount j (w.map (coordSliceHom i)) = 0 := by
  induction w with
  | nil => simp
  | @cons a x b h p ih =>
    simp only [Walk.map_cons, coordStepCount_cons, ih, Nat.add_zero]
    have hax : a ≠ x := by rwa [top_adj] at h
    rw [diffCoord_eq_of_ne _ (j := i) (by simpa using hax)]
    simp [hji.symm]

/-- The explicit length-$3$ ground walk
$\mathbf{0} \to (0, \dots, a_i, \dots, 0) \to (0, \dots, b_i, \dots, 0) \to \mathbf{0}$
in coordinate `i` of `uniformHammingGraph d q`. -/
def groundWalkOf {d q : ℕ} [NeZero q] (i : Fin d) {a b : Fin q}
    (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0) :
    (uniformHammingGraph d q).Walk (origin d) (origin d) :=
  Walk.cons (adj_uniformHammingGraph_update (origin d) i (by simpa using ha))
    (Walk.cons (uniformHammingGraph_adj.mpr
        ⟨i, by simpa using hab, fun j hj ↦ by simp [hj]⟩)
      (Walk.cons (adj_uniformHammingGraph_update (origin d) i (by simpa using hb)).symm .nil))

/-- Every `groundWalkOf` has length `3`. -/
@[simp] theorem groundWalkOf_length {d q : ℕ} [NeZero q] (i : Fin d) {a b : Fin q}
    (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0) :
    (groundWalkOf i ha hab hb).length = 3 := by rfl

/-- Support vertex list of `groundWalkOf`. -/
theorem groundWalkOf_support {d q : ℕ} [NeZero q] (i : Fin d) {a b : Fin q}
    (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0) :
    (groundWalkOf i ha hab hb).support =
      [origin d, Function.update (origin d) i a, Function.update (origin d) i b, origin d] := by
  rfl

/-- Reversing `groundWalkOf i ha hab hb` swaps `a` and `b`. -/
theorem groundWalkOf_reverse {d q : ℕ} [NeZero q] (i : Fin d) {a b : Fin q}
    (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0) :
    (groundWalkOf i ha hab hb).reverse = groundWalkOf i hb hab.symm ha := by
  apply Walk.ext_support
  simp [Walk.support_reverse, groundWalkOf_support]

/-- `groundWalkOf` is the image of the corresponding length-$3$ triangle in $K_q$ under
`coordSliceHom i`, transported to `origin d`. -/
theorem groundWalkOf_eq_map_coordSliceHom {d q : ℕ} [NeZero q] (i : Fin d) {a b : Fin q}
    (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0) :
    groundWalkOf i ha hab hb =
      ((Walk.cons (ha.symm : (⊤ : SimpleGraph (Fin q)).Adj 0 a)
          (Walk.cons (hab : (⊤ : SimpleGraph (Fin q)).Adj a b)
            (Walk.cons (hb : (⊤ : SimpleGraph (Fin q)).Adj b 0) .nil))).map (coordSliceHom i)).copy
        (coordSliceHom_zero i) (coordSliceHom_zero i) := by
  apply Walk.ext_support
  simp [groundWalkOf_support, Walk.support_copy]

/-- `groundWalkOf i` takes `3` steps in coordinate `i`. -/
theorem coordStepCount_groundWalkOf_self {d q : ℕ} [NeZero q] (i : Fin d) {a b : Fin q}
    (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0) :
    coordStepCount i (groundWalkOf i ha hab hb) = 3 := by
  rw [groundWalkOf_eq_map_coordSliceHom, coordStepCount_copy,
    coordStepCount_map_coordSliceHom_self]
  rfl

/-- `groundWalkOf i` takes `0` steps in every coordinate `j ≠ i`. -/
theorem coordStepCount_groundWalkOf_of_ne {d q : ℕ} [NeZero q] {i j : Fin d} (hji : j ≠ i)
    {a b : Fin q} (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0) :
    coordStepCount j (groundWalkOf i ha hab hb) = 0 := by
  rw [groundWalkOf_eq_map_coordSliceHom, coordStepCount_copy,
    coordStepCount_map_coordSliceHom_of_ne hji]

/-- A closed walk at the origin in `uniformHammingGraph d q` is a *ground walk* in coordinate `i`
if it has the form $\mathbf{0} \to (0, \dots, a_i, \dots, 0) \to (0, \dots, b_i, \dots, 0) \to
\mathbf{0}$ with distinct nonzero entries $a, b \in \mathrm{Fin}\ q$. -/
def IsGroundWalk {d q : ℕ} [NeZero q] (i : Fin d)
    (w : (uniformHammingGraph d q).Walk (origin d) (origin d)) : Prop :=
  ∃ (a b : Fin q) (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0), w = groundWalkOf i ha hab hb

/-- Definitional expansion of `IsGroundWalk`. -/
theorem isGroundWalk_def {d q : ℕ} [NeZero q] (i : Fin d)
    (w : (uniformHammingGraph d q).Walk (origin d) (origin d)) :
    IsGroundWalk i w =
      ∃ (a b : Fin q) (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0), w = groundWalkOf i ha hab hb := by
  rfl

/-- Characterization of `IsGroundWalk`. -/
theorem isGroundWalk_iff {d q : ℕ} [NeZero q] (i : Fin d)
    (w : (uniformHammingGraph d q).Walk (origin d) (origin d)) :
    IsGroundWalk i w ↔
      ∃ (a b : Fin q) (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0), w = groundWalkOf i ha hab hb := by
  rfl

/-- Every `groundWalkOf` satisfies `IsGroundWalk`. -/
theorem isGroundWalk_groundWalkOf {d q : ℕ} [NeZero q] (i : Fin d) {a b : Fin q}
    (ha : a ≠ 0) (hab : a ≠ b) (hb : b ≠ 0) :
    IsGroundWalk i (groundWalkOf i ha hab hb) :=
  ⟨a, b, ha, hab, hb, rfl⟩

/-- A closed walk at the origin is a ground walk in coordinate `i` if and only if it has length `3`
and every vertex on the walk vanishes in all coordinates `j ≠ i`. -/
theorem isGroundWalk_iff_length_three_and_support {d q : ℕ} [NeZero q] (i : Fin d)
    (w : (uniformHammingGraph d q).Walk (origin d) (origin d)) :
    IsGroundWalk i w ↔ w.length = 3 ∧ ∀ v ∈ w.support, ∀ j : Fin d, j ≠ i → v j = 0 := by
  constructor
  · rintro ⟨a, b, ha, hab, hb, rfl⟩
    refine ⟨groundWalkOf_length i ha hab hb, fun v hv j hj ↦ ?_⟩
    rw [groundWalkOf_support] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [hj]
  · rintro ⟨hlen, hsupp⟩
    cases w with
    | nil => simp at hlen
    | @cons _ x _ h1 w1 =>
      cases w1 with
      | nil => simp at hlen
      | @cons _ y _ h2 w2 =>
        cases w2 with
        | nil => simp at hlen
        | @cons _ z _ h3 w3 =>
          cases w3 with
          | cons _ _ => simp at hlen
          | nil =>
            have hx_eq : x = Function.update (origin d) i (x i) := by
              funext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [hj, hsupp x (by simp) j hj]
            have hy_eq : y = Function.update (origin d) i (y i) := by
              funext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [hj, hsupp y (by simp) j hj]
            have ha : x i ≠ 0 := by
              obtain ⟨k, hne, _⟩ := uniformHammingGraph_adj.mp h1
              by_cases hk : k = i
              · subst hk; exact Ne.symm (by simpa using hne)
              · exact absurd (by simpa using (hsupp x (by simp) k hk).symm) hne
            have hab : x i ≠ y i := by
              obtain ⟨k, hne, _⟩ := uniformHammingGraph_adj.mp h2
              by_cases hk : k = i
              · subst hk; exact hne
              · exact absurd ((hsupp x (by simp) k hk).trans (hsupp y (by simp) k hk).symm) hne
            have hb : y i ≠ 0 := by
              obtain ⟨k, hne, _⟩ := uniformHammingGraph_adj.mp h3
              by_cases hk : k = i
              · subst hk; exact by simpa using hne
              · exact absurd (by simpa using hsupp y (by simp) k hk) hne
            refine ⟨x i, y i, ha, hab, hb, ?_⟩
            apply Walk.ext_support
            simp [groundWalkOf_support, ← hx_eq, ← hy_eq]

/-- The explicit $3$-cycle `(0, 1, 2, 0)` in the complete graph `⊤ : SimpleGraph (Fin q)` for
`3 ≤ q`. -/
def topThreeLoop {q : ℕ} (hq : 3 ≤ q) :
    (⊤ : SimpleGraph (Fin q)).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  Walk.cons (by simp [Fin.ext_iff] : (⊤ : SimpleGraph (Fin q)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (Walk.cons (by simp [Fin.ext_iff] : (⊤ : SimpleGraph (Fin q)).Adj ⟨1, by omega⟩ ⟨2, by omega⟩)
      (Walk.cons (by simp [Fin.ext_iff] :
        (⊤ : SimpleGraph (Fin q)).Adj ⟨2, by omega⟩ ⟨0, by omega⟩) .nil))

/-- Support vertex list of `topThreeLoop`. -/
theorem topThreeLoop_support {q : ℕ} (hq : 3 ≤ q) :
    (topThreeLoop hq).support = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩] := by
  rfl

/-- `topThreeLoop hq` has length `3`. -/
@[simp] theorem topThreeLoop_length {q : ℕ} (hq : 3 ≤ q) :
    (topThreeLoop hq).length = 3 := by rfl

/-- The canonical ground walk $U_i = (\mathbf{0}, (0, \dots, 1_i, \dots, 0),
(0, \dots, 2_i, \dots, 0), \mathbf{0})$ in coordinate `i` of `uniformHammingGraph d q` for
`3 ≤ q`. -/
def groundWalk {d q : ℕ} (hq : 3 ≤ q) (i : Fin d) :
    (uniformHammingGraph d q).Walk (@origin d q ⟨by omega⟩) (@origin d q ⟨by omega⟩) :=
  have : NeZero q := ⟨by omega⟩
  groundWalkOf i
    (a := ⟨1, by omega⟩) (b := ⟨2, by omega⟩)
    (fun h ↦ by have := congrArg Fin.val h; simp at this)
    (fun h ↦ by have := congrArg Fin.val h; simp at this)
    (fun h ↦ by have := congrArg Fin.val h; simp at this)

/-- `groundWalk hq i` is a ground walk in coordinate `i`. -/
theorem isGroundWalk_groundWalk {d q : ℕ} (hq : 3 ≤ q) (i : Fin d) :
    @IsGroundWalk d q ⟨by omega⟩ i (groundWalk hq i) := by
  have : NeZero q := ⟨by omega⟩
  dsimp only [groundWalk]
  exact isGroundWalk_groundWalkOf i _ _ _

/-- `groundWalk hq i` has length `3`. -/
@[simp] theorem groundWalk_length {d q : ℕ} (hq : 3 ≤ q) (i : Fin d) :
    (groundWalk hq i).length = 3 := by
  have : NeZero q := ⟨by omega⟩
  dsimp only [groundWalk]
  exact groundWalkOf_length i _ _ _

/-- `groundWalk hq i` takes `3` steps in coordinate `i`. -/
theorem coordStepCount_groundWalk_self {d q : ℕ} (hq : 3 ≤ q) (i : Fin d) :
    coordStepCount i (groundWalk hq i) = 3 := by
  have : NeZero q := ⟨by omega⟩
  dsimp only [groundWalk]
  exact coordStepCount_groundWalkOf_self i _ _ _

/-- `groundWalk hq i` takes `0` steps in every coordinate `j ≠ i`. -/
theorem coordStepCount_groundWalk_of_ne {d q : ℕ} (hq : 3 ≤ q) {i j : Fin d} (hji : j ≠ i) :
    coordStepCount j (groundWalk hq i) = 0 := by
  have : NeZero q := ⟨by omega⟩
  dsimp only [groundWalk]
  exact coordStepCount_groundWalkOf_of_ne hji _ _ _

/-- `groundWalk hq i` equals the image of `topThreeLoop hq` under `coordSliceHom i`, copied to
`origin d`. -/
theorem groundWalk_eq_map_coordSliceHom {d q : ℕ} (hq : 3 ≤ q) (i : Fin d) :
    groundWalk hq i =
      ((topThreeLoop hq).map (@coordSliceHom d q ⟨by omega⟩ i)).copy
        (@coordSliceHom_mk_zero d q ⟨by omega⟩ (by omega) i)
        (@coordSliceHom_mk_zero d q ⟨by omega⟩ (by omega) i) := by
  have : NeZero q := ⟨by omega⟩
  apply Walk.ext_support
  dsimp only [groundWalk]
  rw [groundWalkOf_support, Walk.support_copy, Walk.support_map, topThreeLoop_support]
  simp

/-- The $\times$-homotopy class of `groundWalk hq i` in
`timesFundamentalGroup (uniformHammingGraph d q) (origin d)`. -/
def groundWalkClass {d q : ℕ} (hq : 3 ≤ q) (i : Fin d) :
    timesFundamentalGroup (uniformHammingGraph d q) (@origin d q ⟨by omega⟩) :=
  RelHomotopyClass.mk (groundWalk hq i)

/-- Definitional expansion of `groundWalkClass`. -/
theorem groundWalkClass_def {d q : ℕ} (hq : 3 ≤ q) (i : Fin d) :
    groundWalkClass hq i = RelHomotopyClass.mk (groundWalk hq i) := by rfl

/-- `groundWalkClass hq i` equals the image of the $3$-cycle class of `topThreeLoop hq` under the
coordinate-slice homomorphism `coordSliceHom i` (transported to `origin d`). -/
theorem groundWalkClass_eq_map_topThreeLoop {d q : ℕ} (hq : 3 ≤ q) (i : Fin d) :
    groundWalkClass hq i =
      timesFundamentalGroupCast (@coordSliceHom_mk_zero d q ⟨by omega⟩ (by omega) i)
        ((@coordSliceHom d q ⟨by omega⟩ i).mapTimesFundamentalGroup ⟨0, by omega⟩
          (RelHomotopyClass.mk (topThreeLoop hq))) := by
  have : NeZero q := ⟨by omega⟩
  rw [groundWalkClass_def, Hom.mapTimesFundamentalGroup_mk, timesFundamentalGroupCast_mk,
    groundWalk_eq_map_coordSliceHom hq i]

end GroundWalks

end Papers.arxiv_2308_02938
