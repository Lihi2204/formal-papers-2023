module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Krachun, Rozalina Mirgalimova,
   "Strong greedoid structure of $r$-removed $P$-orderings", arXiv:2309.10104,
   https://arxiv.org/abs/2309.10104. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

/-!
# Ultra Triples and Projections onto Finite Sets

This module develops the foundational notions of ultra triples, point-to-set projections, and
ordered set projections, together with their core distance and disjointness properties, anchored
to `main.tex` (Section 2, "Basic definitions and constructions"). All declarations reside in
`namespace Papers.arxiv_2309_10104.UltraTriple`.

## Main declarations

- **Ultra triples**: `IsUltraTriple`, `isUltraTriple_def`,
  `isUltraTriple_iff`, `IsUltraTriple.symm_of_ne`,
  `IsUltraTriple.ultrametric_of_ne`, `IsUltraTriple.comp_monotone`,
  `IsUltraTriple.comp_equiv`.
- **Point-to-set projection**: `projSet`, `projSet_def`,
  `projSet_eq_singleton_of_mem`, `mem_projSet_of_notMem`,
  `projSet_subset`, `projSet_nonempty`, `le_of_mem_projSet`,
  `IsUltraTriple.dist_proj_le`, `IsUltraTriple.dist_proj_le'`.
- **Ordered set projection**: `IsListProj`, `isListProj_def`,
  `isListProj_iff`, `isListProj_nil`, `IsListProj.length_eq`,
  `IsListProj.mem_projSet`, `IsListProj.take`,
  `IsListProj.nodup`, `IsListProj.mem_subset`,
  `IsListProj.toFinset_subset`, `IsListProj.card_toFinset`,
  `exists_isListProj`, `listProj`, `listProj_def`,
  `listProj_isListProj`, `listProj_eq_nil_of_lt`,
  `listProj_nil`, `listProj_length_eq`, `listProj_nodup`,
  `listProj_toFinset_subset`, `IsListProj.disjoint_sdiff_take`,
  `IsListProj.notMem_sdiff_take`, `IsListProj.disjoint_sdiff`,
  `IsListProj.last_notMem_take`, `IsListProj.getElem_notMem_take`.
- **Concrete witness on `Fin 3`**: `finThreeUltraDist`,
  `isUltraTriple_finThreeUltraDist`, `finThreeUltraDist_zero_one`,
  `projSet_finThree_pair_zero`, `projSet_finThree_pair_two`,
  `isListProj_finThree_one_two`, `isListProj_finThree_zero_one`,
  `isListProj_finThree_one_zero`, `witness_finThree_proj_and_disjoint`,
  `not_isUltraTriple_abs_finThree`.

## Source correspondence

Anchored to `main.tex` (Section 2):

- Definition 1: `IsUltraTriple` and its symmetry, ultrametric, monotonicity, and
  equivalence transport API.
- Definition 5: `projSet` and its membership, subset, nonemptiness, and minimality API.
- Definition 6: `IsListProj`, `exists_isListProj`, `listProj`,
  and prefix, nodup, subset, and cardinality API.
- Proposition 1: `IsUltraTriple.dist_proj_le`, `IsUltraTriple.dist_proj_le'`.
- Proposition 2: `IsListProj.disjoint_sdiff_take`,
  `IsListProj.notMem_sdiff_take`, `IsListProj.disjoint_sdiff`,
  `IsListProj.last_notMem_take`, `IsListProj.getElem_notMem_take`.
-/

@[expose] public section

namespace Papers.arxiv_2309_10104.UltraTriple

/-! ### 1. Ultra Triple Distance Mixin -/

section UltraTriple

/-- An ultra triple distance on `E`: a real-valued function `d : E → E → ℝ` (possibly taking
negative values and unconstrained on the diagonal) that is symmetric on distinct points and
satisfies the ultrametric triangle inequality `d a b ≤ max (d a c) (d b c)` on any three pairwise
distinct points. -/
class IsUltraTriple (E : Type*) (d : E → E → ℝ) : Prop where
  /-- Symmetry on distinct points. -/
  symm : ∀ ⦃a b : E⦄, a ≠ b → d a b = d b a
  /-- Ultrametric triangle inequality on three pairwise distinct points. -/
  ultrametric : ∀ ⦃a b c : E⦄, a ≠ b → b ≠ c → a ≠ c → d a b ≤ max (d a c) (d b c)

/-- Definitional equality for `UltraTriple.IsUltraTriple`. -/
theorem isUltraTriple_def {E : Type*} (d : E → E → ℝ) :
    IsUltraTriple E d =
      ((∀ ⦃a b : E⦄, a ≠ b → d a b = d b a) ∧
        ∀ ⦃a b c : E⦄, a ≠ b → b ≠ c → a ≠ c → d a b ≤ max (d a c) (d b c)) :=
  propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Logical characterization of `UltraTriple.IsUltraTriple`. -/
@[simp, grind =]
theorem isUltraTriple_iff {E : Type*} (d : E → E → ℝ) :
    IsUltraTriple E d ↔
      (∀ ⦃a b : E⦄, a ≠ b → d a b = d b a) ∧
        ∀ ⦃a b c : E⦄, a ≠ b → b ≠ c → a ≠ c → d a b ≤ max (d a c) (d b c) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Symmetry of an ultra triple distance on distinct points. -/
theorem IsUltraTriple.symm_of_ne {E : Type*} {d : E → E → ℝ} [IsUltraTriple E d]
    {a b : E} (hab : a ≠ b) : d a b = d b a :=
  IsUltraTriple.symm hab

/-- Ultrametric triangle inequality of an ultra triple distance on three pairwise distinct
points. -/
theorem IsUltraTriple.ultrametric_of_ne {E : Type*} {d : E → E → ℝ} [IsUltraTriple E d]
    {a b c : E} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : d a b ≤ max (d a c) (d b c) :=
  IsUltraTriple.ultrametric hab hbc hac

/-- Post-composing an ultra triple distance with a monotone function `g : ℝ → ℝ` yields an
ultra triple distance. -/
theorem IsUltraTriple.comp_monotone {E : Type*} {d : E → E → ℝ} [IsUltraTriple E d]
    {g : ℝ → ℝ} (hg : Monotone g) : IsUltraTriple E (fun a b ↦ g (d a b)) where
  symm _ _ hab := congrArg g (IsUltraTriple.symm hab)
  ultrametric _ _ _ hab hbc hac := by
    calc
      g (d _ _) ≤ g (max (d _ _) (d _ _)) := hg (IsUltraTriple.ultrametric hab hbc hac)
      _ = max (g (d _ _)) (g (d _ _)) := hg.map_max

/-- Pulling back an ultra triple distance along a bijection `e : E' ≃ E` yields an ultra triple
distance on `E'`. -/
theorem IsUltraTriple.comp_equiv {E E' : Type*} {d : E → E → ℝ} [IsUltraTriple E d]
    (e : E' ≃ E) : IsUltraTriple E' (fun a b ↦ d (e a) (e b)) where
  symm _ _ hab := IsUltraTriple.symm (e.injective.ne hab)
  ultrametric _ _ _ hab hbc hac :=
    IsUltraTriple.ultrametric (e.injective.ne hab) (e.injective.ne hbc) (e.injective.ne hac)

end UltraTriple

/-! ### 2. Point-to-Set Projection -/

section ProjSet

/-- The projection set of a point `c` onto a finite subset `A`: if `c ∈ A`, the singleton `{c}`;
otherwise, the set of points `a ∈ A` minimizing `d c a`. -/
noncomputable def projSet {E : Type*} [DecidableEq E] (d : E → E → ℝ) (A : Finset E) (c : E) :
    Finset E :=
  if c ∈ A then {c} else A.filter fun a ↦ ∀ x ∈ A, d c a ≤ d c x

/-- Definitional unfolding of `UltraTriple.projSet`. -/
lemma projSet_def {E : Type*} [DecidableEq E] (d : E → E → ℝ) (A : Finset E) (c : E) :
    projSet d A c = if c ∈ A then {c} else A.filter fun a ↦ ∀ x ∈ A, d c a ≤ d c x :=
  rfl

/-- When `c ∈ A`, the projection set of `c` onto `A` is `{c}`. -/
@[simp, grind =]
lemma projSet_eq_singleton_of_mem {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    {A : Finset E} {c : E} (hc : c ∈ A) : projSet d A c = {c} := by
  simp [projSet_def, hc]

/-- Membership characterization of `UltraTriple.projSet` when `c ∉ A`. -/
lemma mem_projSet_of_notMem {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {A : Finset E} {c b : E} (hc : c ∉ A) :
    b ∈ projSet d A c ↔ b ∈ A ∧ ∀ x ∈ A, d c b ≤ d c x := by
  simp [projSet_def, hc]

/-- Every element of `projSet d A c` lies in `A`. -/
lemma projSet_subset {E : Type*} [DecidableEq E] (d : E → E → ℝ) (A : Finset E) (c : E) :
    projSet d A c ⊆ A := by
  by_cases hc : c ∈ A
  · simp [hc]
  · intro b hb
    exact ((mem_projSet_of_notMem hc).mp hb).1

/-- For any nonempty finite set `A` and point `c`, `projSet d A c` is nonempty. -/
theorem projSet_nonempty {E : Type*} [DecidableEq E] (d : E → E → ℝ)
    {A : Finset E} (hA : A.Nonempty) (c : E) : (projSet d A c).Nonempty := by
  by_cases hc : c ∈ A
  · simp [hc]
  · obtain ⟨a, haA, hmin⟩ := A.exists_min_image (d c) hA
    exact ⟨a, (mem_projSet_of_notMem hc).mpr ⟨haA, hmin⟩⟩

/-- Minimality of a projection point when `c ∉ A`: for `b ∈ projSet d A c` and `x ∈ A`,
`d c b ≤ d c x`. -/
lemma le_of_mem_projSet {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    {A : Finset E} {c b x : E} (hc : c ∉ A) (hb : b ∈ projSet d A c) (hx : x ∈ A) :
    d c b ≤ d c x :=
  ((mem_projSet_of_notMem hc).mp hb).2 x hx

/-- For an ultra triple distance `d`, if `b ∈ projSet d A c` and `x ∈ A.erase b`, then
`d b x ≤ d c x`. -/
theorem IsUltraTriple.dist_proj_le {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    [IsUltraTriple E d] {A : Finset E} {c b x : E} (hb : b ∈ projSet d A c)
    (hx : x ∈ A.erase b) : d b x ≤ d c x := by
  by_cases hc : c ∈ A
  · rw [projSet_eq_singleton_of_mem d hc, Finset.mem_singleton] at hb
    subst hb
    exact le_rfl
  · obtain ⟨hxb, hxA⟩ := Finset.mem_erase.mp hx
    have hbA : b ∈ A := projSet_subset d A c hb
    have hbc : b ≠ c := fun h ↦ hc (h ▸ hbA)
    have hxc : x ≠ c := fun h ↦ hc (h ▸ hxA)
    have htri : d b x ≤ max (d b c) (d x c) := IsUltraTriple.ultrametric hxb.symm hxc hbc
    rw [IsUltraTriple.symm (d := d) hbc, IsUltraTriple.symm (d := d) hxc,
      max_eq_right (le_of_mem_projSet hc hb hxA)] at htri
    exact htri

/-- Variant of `IsUltraTriple.dist_proj_le` taking `x ∈ A` and `x ≠ b` separately. -/
theorem IsUltraTriple.dist_proj_le' {E : Type*} [DecidableEq E] {d : E → E → ℝ}
    [IsUltraTriple E d] {A : Finset E} {c b x : E} (hb : b ∈ projSet d A c)
    (hxA : x ∈ A) (hxb : x ≠ b) : d b x ≤ d c x :=
  IsUltraTriple.dist_proj_le hb (Finset.mem_erase.mpr ⟨hxb, hxA⟩)

end ProjSet

/-! ### 3. Ordered Set Projection -/

section ListProj

/-- `IsListProj d C A V` holds when `V` is a valid iterative projection of the list `C` onto the
finite set `A`: `V.length = C.length`, and each entry `V[i]` lies in
`projSet d (A \ (V.take i).toFinset) C[i]`. -/
def IsListProj {E : Type*} [DecidableEq E] (d : E → E → ℝ) (C : List E) (A : Finset E)
    (V : List E) : Prop :=
  V.length = C.length ∧
    ∀ (i : ℕ) (hiV : i < V.length) (hiC : i < C.length),
      V[i] ∈ projSet d (A \ (V.take i).toFinset) C[i]

/-- Definitional equality for `UltraTriple.IsListProj`. -/
theorem isListProj_def {E : Type*} [DecidableEq E] (d : E → E → ℝ) (C : List E) (A : Finset E)
    (V : List E) :
    IsListProj d C A V =
      (V.length = C.length ∧
        ∀ (i : ℕ) (hiV : i < V.length) (hiC : i < C.length),
          V[i] ∈ projSet d (A \ (V.take i).toFinset) C[i]) :=
  rfl

/-- Logical characterization of `UltraTriple.IsListProj`. -/
@[simp, grind =]
theorem isListProj_iff {E : Type*} [DecidableEq E] (d : E → E → ℝ) (C : List E) (A : Finset E)
    (V : List E) :
    IsListProj d C A V ↔
      V.length = C.length ∧
        ∀ (i : ℕ) (hiV : i < V.length) (hiC : i < C.length),
          V[i] ∈ projSet d (A \ (V.take i).toFinset) C[i] :=
  Iff.rfl

/-- The empty list `[]` is a valid projection of `[]` onto any finite set `A`. -/
theorem isListProj_nil {E : Type*} [DecidableEq E] (d : E → E → ℝ) (A : Finset E) :
    IsListProj d [] A [] :=
  ⟨rfl, fun _ hi _ ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- The projection list `V` has the same length as `C`. -/
lemma IsListProj.length_eq {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) : V.length = C.length :=
  h.1

/-- Each entry `V[i]` belongs to `projSet d (A \ (V.take i).toFinset) C[i]`. -/
lemma IsListProj.mem_projSet {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) {i : ℕ} (hi : i < V.length) :
    V[i] ∈ projSet d (A \ (V.take i).toFinset) (C[i]'(h.length_eq ▸ hi)) :=
  h.2 i hi (h.length_eq ▸ hi)

/-- Taking a prefix of length `j` preserves `UltraTriple.IsListProj`. -/
theorem IsListProj.take {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) (j : ℕ) :
    IsListProj d (C.take j) A (V.take j) := by
  refine ⟨by simp [h.length_eq], fun i hiV hiC ↦ ?_⟩
  have hij : i < j := lt_of_lt_of_le hiV (List.length_take_le j V)
  have hiV₀ : i < V.length := lt_of_lt_of_le hiV (List.length_take_le' j V)
  have hiC₀ : i < C.length := lt_of_lt_of_le hiC (List.length_take_le' j C)
  have htake : (V.take j).take i = V.take i := by
    rw [List.take_take, Nat.min_eq_left hij.le]
  rw [List.getElem_take, List.getElem_take, htake]
  exact h.2 i hiV₀ hiC₀

/-- Every ordered projection list `V` has pairwise distinct elements. -/
theorem IsListProj.nodup {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) : V.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij hEq
  have hjmem : V[j] ∈ A \ (V.take j).toFinset := projSet_subset d _ _ (h.mem_projSet hj)
  have hjnot : V[j] ∉ (V.take j).toFinset := (Finset.mem_sdiff.mp hjmem).2
  have himem : V[i] ∈ (V.take j).toFinset := by
    rw [List.mem_toFinset, List.mem_iff_getElem]
    refine ⟨i, lt_of_lt_of_eq (lt_min hij hi) (List.length_take).symm, ?_⟩
    exact List.getElem_take
  exact hjnot (hEq ▸ himem)

/-- Every element of a projection list `V` belongs to `A`. -/
theorem IsListProj.mem_subset {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) {v : E} (hv : v ∈ V) : v ∈ A := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact Finset.sdiff_subset (projSet_subset d _ _ (h.mem_projSet hi))

/-- The underlying finite set `V.toFinset` of a projection list is contained in `A`. -/
theorem IsListProj.toFinset_subset {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) : V.toFinset ⊆ A :=
  fun _ hv ↦ h.mem_subset (List.mem_toFinset.mp hv)

/-- The cardinality of `V.toFinset` equals `C.length`. -/
theorem IsListProj.card_toFinset {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) : V.toFinset.card = C.length := by
  rw [List.toFinset_card_of_nodup h.nodup, h.length_eq]

/-- Existence of an ordered projection list `V` whenever `C.length ≤ A.card`. -/
theorem exists_isListProj {E : Type*} [DecidableEq E] (d : E → E → ℝ) (C : List E)
    {A : Finset E} (hcard : C.length ≤ A.card) : ∃ V, IsListProj d C A V := by
  induction C using List.reverseRecOn with
  | nil => exact ⟨[], isListProj_nil d A⟩
  | append_singleton C' c ih =>
    have hcard' : C'.length ≤ A.card := by
      simp only [List.length_append, List.length_singleton] at hcard
      omega
    obtain ⟨V', hV'⟩ := ih hcard'
    have hlt : V'.toFinset.card < A.card := by
      rw [hV'.card_toFinset]
      simp only [List.length_append, List.length_singleton] at hcard
      omega
    have hne : (A \ V'.toFinset).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : A ⊆ V'.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact hlt.not_ge (Finset.card_le_card hsub)
    obtain ⟨v, hv⟩ := projSet_nonempty d hne c
    refine ⟨V' ++ [v], ?_⟩
    refine ⟨by simp [hV'.length_eq], fun i hiV hiC ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hiV hiC
    by_cases hi : i < V'.length
    · have hiC' : i < C'.length := hV'.length_eq ▸ hi
      have htake : (V' ++ [v]).take i = V'.take i := List.take_append_of_le_length hi.le
      rw [List.getElem_append_left hi, List.getElem_append_left hiC', htake]
      exact hV'.2 i hi hiC'
    · have hieq : i = V'.length := by omega
      have hieqC : i = C'.length := hieq.trans hV'.length_eq
      subst hieq
      have htake : (V' ++ [v]).take V'.length = V' := by
        rw [List.take_append_of_le_length le_rfl, List.take_length]
      have hl : (V' ++ [v])[V'.length] = v := by simp
      have hr : (C' ++ [c])[V'.length] = c := by simp [hieqC]
      rw [htake, hl, hr]
      exact hv

/-- Canonical noncomputable choice of an ordered projection list of `C` onto `A` when
`C.length ≤ A.card`, defaulted to `[]` otherwise. -/
noncomputable def listProj {E : Type*} [DecidableEq E] (d : E → E → ℝ) (C : List E)
    (A : Finset E) : List E :=
  if h : C.length ≤ A.card then (exists_isListProj d C h).choose else []

/-- Definitional unfolding of `UltraTriple.listProj`. -/
lemma listProj_def {E : Type*} [DecidableEq E] (d : E → E → ℝ) (C : List E) (A : Finset E) :
    listProj d C A = if h : C.length ≤ A.card then (exists_isListProj d C h).choose else [] :=
  rfl

/-- `UltraTriple.listProj` satisfies `UltraTriple.IsListProj` whenever `C.length ≤ A.card`. -/
theorem listProj_isListProj {E : Type*} [DecidableEq E] (d : E → E → ℝ) {C : List E}
    {A : Finset E} (hcard : C.length ≤ A.card) : IsListProj d C A (listProj d C A) := by
  simp only [listProj_def, hcard, ↓reduceDIte]
  exact (exists_isListProj d C hcard).choose_spec

/-- When `A.card < C.length`, `listProj d C A` evaluates to the guarded default `[]`. -/
@[simp]
lemma listProj_eq_nil_of_lt {E : Type*} [DecidableEq E] (d : E → E → ℝ) {C : List E}
    {A : Finset E} (h : A.card < C.length) : listProj d C A = [] := by
  simp [listProj_def, h.not_ge]

/-- The projection of the empty list onto any finite set is `[]`. -/
@[simp]
lemma listProj_nil {E : Type*} [DecidableEq E] (d : E → E → ℝ) (A : Finset E) :
    listProj d [] A = [] := by
  have h := (listProj_isListProj d (C := []) (A := A) (Nat.zero_le _)).length_eq
  exact List.eq_nil_of_length_eq_zero h

/-- Length of `listProj d C A` when `C.length ≤ A.card`. -/
lemma listProj_length_eq {E : Type*} [DecidableEq E] (d : E → E → ℝ) {C : List E}
    {A : Finset E} (hcard : C.length ≤ A.card) : (listProj d C A).length = C.length :=
  (listProj_isListProj d hcard).length_eq

/-- `listProj d C A` always has pairwise distinct elements. -/
lemma listProj_nodup {E : Type*} [DecidableEq E] (d : E → E → ℝ) (C : List E) (A : Finset E) :
    (listProj d C A).Nodup := by
  by_cases hcard : C.length ≤ A.card
  · exact (listProj_isListProj d hcard).nodup
  · rw [listProj_eq_nil_of_lt d (Nat.lt_of_not_ge hcard)]
    exact List.nodup_nil

/-- `(listProj d C A).toFinset` is always contained in `A`. -/
lemma listProj_toFinset_subset {E : Type*} [DecidableEq E] (d : E → E → ℝ) (C : List E)
    (A : Finset E) : (listProj d C A).toFinset ⊆ A := by
  by_cases hcard : C.length ≤ A.card
  · exact (listProj_isListProj d hcard).toFinset_subset
  · rw [listProj_eq_nil_of_lt d (Nat.lt_of_not_ge hcard)]
    simp

/-- For any ordered projection `V` of `C` onto `A` and any prefix index `j`, the remaining
set `A \ (V.take j).toFinset` is disjoint from `(C.take j).toFinset`. -/
theorem IsListProj.disjoint_sdiff_take {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) (j : ℕ) :
    Disjoint (A \ (V.take j).toFinset) (C.take j).toFinset := by
  rw [Finset.disjoint_left]
  intro x hxA hxC
  rw [Finset.mem_sdiff] at hxA
  rw [List.mem_toFinset, List.mem_iff_getElem] at hxC
  obtain ⟨i, hiCj, rfl⟩ := hxC
  have hij : i < j := lt_of_lt_of_le hiCj (List.length_take_le j C)
  have hiC : i < C.length := lt_of_lt_of_le hiCj (List.length_take_le' j C)
  have hiV : i < V.length := h.length_eq ▸ hiC
  have hsub : (V.take i).toFinset ⊆ (V.take j).toFinset := by
    intro y hy
    rw [List.mem_toFinset, List.mem_iff_getElem] at hy ⊢
    obtain ⟨m, hm, rfl⟩ := hy
    have hmi : m < i := lt_of_lt_of_le hm (List.length_take_le i V)
    have hmV : m < V.length := lt_of_lt_of_le hm (List.length_take_le' i V)
    have hmj : m < (V.take j).length := by
      rw [List.length_take]
      exact lt_min (lt_trans hmi hij) hmV
    refine ⟨m, hmj, ?_⟩
    rw [List.getElem_take, List.getElem_take]
  have hci_mem : (C.take j)[i] ∈ A \ (V.take i).toFinset :=
    Finset.mem_sdiff.mpr ⟨hxA.1, fun hm ↦ hxA.2 (hsub hm)⟩
  rw [List.getElem_take] at hci_mem
  have hvi_mem : V[i] ∈ projSet d (A \ (V.take i).toFinset) C[i] := h.2 i hiV hiC
  rw [projSet_eq_singleton_of_mem d hci_mem, Finset.mem_singleton] at hvi_mem
  have hmem_vj : (C.take j)[i] ∈ (V.take j).toFinset := by
    rw [List.mem_toFinset, List.mem_iff_getElem]
    have hijV : i < (V.take j).length := by rw [List.length_take]; exact lt_min hij hiV
    refine ⟨i, hijV, ?_⟩
    rw [List.getElem_take, List.getElem_take, hvi_mem]
  exact hxA.2 hmem_vj

/-- Any element of `(C.take j).toFinset` does not belong to `A \ (V.take j).toFinset`. -/
theorem IsListProj.notMem_sdiff_take {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) {j : ℕ} {c : E}
    (hc : c ∈ (C.take j).toFinset) : c ∉ A \ (V.take j).toFinset :=
  Finset.disjoint_right.mp (h.disjoint_sdiff_take j) hc

/-- The remaining set `A \ V.toFinset` is disjoint from `C.toFinset`. -/
theorem IsListProj.disjoint_sdiff {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) :
    Disjoint (A \ V.toFinset) C.toFinset := by
  have htakeV : V.take C.length = V := by rw [← h.length_eq, List.take_length]
  have htakeC : C.take C.length = C := List.take_length
  simpa [htakeV, htakeC] using h.disjoint_sdiff_take C.length

/-- Any element `v ∈ A \ (V.take k).toFinset` does not lie in `(C.take k).toFinset`. -/
theorem IsListProj.last_notMem_take {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) {k : ℕ} {v : E}
    (hv : v ∈ A \ (V.take k).toFinset) : v ∉ (C.take k).toFinset :=
  Finset.disjoint_left.mp (h.disjoint_sdiff_take k) hv

/-- For `k < V.length`, the `k`-th projected element `V[k]` does not belong to
`(C.take k).toFinset`. -/
theorem IsListProj.getElem_notMem_take {E : Type*} [DecidableEq E] {d : E → E → ℝ} {C : List E}
    {A : Finset E} {V : List E} (h : IsListProj d C A V) {k : ℕ} (hk : k < V.length) :
    V[k] ∉ (C.take k).toFinset :=
  h.last_notMem_take (projSet_subset d _ _ (h.mem_projSet hk))

end ListProj

/-! ### 4. Concrete Non-Vacuity Benchmark Witness -/

section Witness

/-- A concrete distance function on `Fin 3` taking negative value `-1` between `0` and `1` and `0`
elsewhere. -/
def finThreeUltraDist (a b : Fin 3) : ℝ :=
  match a.1, b.1 with
  | 0, 1 => -1
  | 1, 0 => -1
  | _, _ => 0

/-- `finThreeUltraDist` is an ultra triple distance on `Fin 3`, witnessing joint consistency and
allowing negative distances. -/
theorem isUltraTriple_finThreeUltraDist : IsUltraTriple (Fin 3) finThreeUltraDist where
  symm a b hab := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hab
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => rfl
    | _ + 3, _ | _, _ + 3 => omega
  ultrametric a b c hab hbc hac := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    rcases c with ⟨c, hc⟩
    match a, b, c with
    | 0, 0, _ | 1, 1, _ | 2, 2, _ => exact absurd rfl hab
    | _, 0, 0 | _, 1, 1 | _, 2, 2 => exact absurd rfl hbc
    | 0, _, 0 | 1, _, 1 | 2, _, 2 => exact absurd rfl hac
    | 0, 1, 2 | 1, 0, 2 => simp [finThreeUltraDist]
    | 0, 2, 1 | 2, 0, 1 | 1, 2, 0 | 2, 1, 0 => simp [finThreeUltraDist]
    | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega

/-- `finThreeUltraDist` takes a negative value on `(0, 1)`. -/
lemma finThreeUltraDist_zero_one : finThreeUltraDist 0 1 = -1 := rfl

/-- Projection of `0` onto `{1, 2}` under `finThreeUltraDist` is the singleton `{1}`. -/
theorem projSet_finThree_pair_zero :
    projSet finThreeUltraDist ({1, 2} : Finset (Fin 3)) 0 = {1} := by
  ext ⟨x, hx⟩
  have hc : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  rw [mem_projSet_of_notMem hc]
  match x with
  | 0 => simp
  | 1 =>
    refine iff_of_true ⟨by simp, fun ⟨y, _⟩ hy ↦ ?_⟩ (by simp)
    match y with
    | 0 => simp at hy
    | 1 => exact le_rfl
    | 2 => norm_num [finThreeUltraDist]
    | _ + 3 => omega
  | 2 =>
    refine iff_of_false ?_ (by simp)
    rintro ⟨_, hmin⟩
    have hle := hmin 1 (by decide)
    simp only [finThreeUltraDist] at hle
    exact absurd hle (by norm_num)
  | _ + 3 => omega

/-- Projection of `2` onto `{0, 1}` under `finThreeUltraDist` is the two-element set `{0, 1}`,
witnessing non-uniqueness of projections. -/
theorem projSet_finThree_pair_two :
    projSet finThreeUltraDist ({0, 1} : Finset (Fin 3)) 2 = {0, 1} := by
  ext ⟨x, hx⟩
  have hc : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  rw [mem_projSet_of_notMem hc]
  match x with
  | 0 =>
    refine iff_of_true ⟨by simp, fun ⟨y, _⟩ hy ↦ ?_⟩ (by simp)
    match y with
    | 0 | 1 => exact le_rfl
    | 2 => simp at hy
    | _ + 3 => omega
  | 1 =>
    refine iff_of_true ⟨by simp, fun ⟨y, _⟩ hy ↦ ?_⟩ (by simp)
    match y with
    | 0 | 1 => exact le_rfl
    | 2 => simp at hy
    | _ + 3 => omega
  | 2 => simp
  | _ + 3 => omega

/-- `[1, 2]` is a valid ordered projection of `[0, 2]` onto `{1, 2}` under `finThreeUltraDist`. -/
theorem isListProj_finThree_one_two :
    IsListProj finThreeUltraDist [0, 2] ({1, 2} : Finset (Fin 3)) [1, 2] := by
  refine ⟨rfl, fun i hiV _ ↦ ?_⟩
  match i with
  | 0 => simp [projSet_finThree_pair_zero]
  | 1 =>
    have hmem : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) \ ({1} : Finset (Fin 3)) := by decide
    simp [List.take, hmem]
  | _ + 2 => simp at hiV

/-- `[0, 1]` is a valid ordered projection of `[2, 1]` onto `{0, 1}` under `finThreeUltraDist`. -/
theorem isListProj_finThree_zero_one :
    IsListProj finThreeUltraDist [2, 1] ({0, 1} : Finset (Fin 3)) [0, 1] := by
  refine ⟨rfl, fun i hiV _ ↦ ?_⟩
  match i with
  | 0 => simp [projSet_finThree_pair_two]
  | 1 =>
    have hmem : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) \ ({0} : Finset (Fin 3)) := by decide
    simp [List.take, hmem]
  | _ + 2 => simp at hiV

/-- `[1, 0]` is also a valid ordered projection of `[2, 1]` onto `{0, 1}` under
`finThreeUltraDist`, witnessing non-uniqueness of `IsListProj`. -/
theorem isListProj_finThree_one_zero :
    IsListProj finThreeUltraDist [2, 1] ({0, 1} : Finset (Fin 3)) [1, 0] := by
  refine ⟨rfl, fun i hiV _ ↦ ?_⟩
  match i with
  | 0 => simp [projSet_finThree_pair_two]
  | 1 =>
    have hc : (1 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) \ ({1} : Finset (Fin 3)) := by decide
    simpa [List.take] using (mem_projSet_of_notMem hc).mpr
      ⟨by decide, fun ⟨y, hy⟩ hy' ↦ by
        match y with
        | 0 => exact le_rfl
        | 1 | 2 => simp at hy'
        | _ + 3 => omega⟩
  | _ + 2 => simp at hiV

/-- Joint non-vacuity check: instantiating the projection distance inequality and prefix
disjointness on the `Fin 3` ultra triple `finThreeUltraDist`. -/
theorem witness_finThree_proj_and_disjoint :
    finThreeUltraDist 1 2 ≤ finThreeUltraDist 0 2 ∧
      Disjoint (({1, 2} : Finset (Fin 3)) \ ([1, 2].take 1).toFinset)
        ([0, 2].take 1).toFinset := by
  have hUT : IsUltraTriple (Fin 3) finThreeUltraDist := isUltraTriple_finThreeUltraDist
  have hb : (1 : Fin 3) ∈ projSet finThreeUltraDist ({1, 2} : Finset (Fin 3)) 0 := by
    rw [projSet_finThree_pair_zero]; exact Finset.mem_singleton_self 1
  have hx : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)).erase 1 := by decide
  exact ⟨IsUltraTriple.dist_proj_le hb hx, isListProj_finThree_one_two.disjoint_sdiff_take 1⟩

/-- Euclidean distance `fun a b : Fin 3 ↦ |(a : ℝ) - b|` fails `IsUltraTriple`, showing the
predicate is non-tautological. -/
theorem not_isUltraTriple_abs_finThree :
    ¬ IsUltraTriple (Fin 3) (fun a b : Fin 3 ↦ |(a : ℝ) - b|) := by
  intro h
  have htri := IsUltraTriple.ultrametric (d := fun a b : Fin 3 ↦ |(a : ℝ) - b|)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at htri
  rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num), abs_of_pos (by norm_num)] at htri
  exact absurd htri (by norm_num)

end Witness

end Papers.arxiv_2309_10104.UltraTriple
