module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Xianfeng David Gu,
   Tzu-Chieh Wei, "Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach",
   arXiv:2309.10800, https://arxiv.org/abs/2309.10800. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10800.DiscreteMatrices
public import Papers.arxiv_2309_10800.SimplicialHodge
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat 6-Regular Triangulated Torus / Klein Bottle Family

This module constructs the explicit family of closed, connected, uniform (6-regular), flat
triangulated 2-manifolds `torusOrKlein M x : AbstractSimplicialComplex (TKVert M)` indexed by
bitstrings `x : Fin M → Bool` (`M ≥ 3`), with:

- `|S₀| = 3M` vertices (`TKVert M = Fin M ×ₗ Fin 3`),
- `|S₁| = 9M` edges, `|S₂| = 6M` triangular faces, `|S₃| = 0`,
- Exact closed-surface triangulation property (`IsClosedSurfaceTriangulation (torusOrKlein M x)`),
- Connectivity
  (`TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization (torusOrKlein M x)) 0 = 1`).

The exact `β₁` and `β₂` computations separating the torus (`x = 0`, `β₁ = 2`, `β₂ = 1`) from the
Klein bottle (`x = marked z`, `β₁ = 1`, `β₂ = 0`) are proved in `TorusKleinHomology.lean`, and the
resulting `Ω(√|S₁|)` quantum query lower bound refuting Theorems 1 and 2 of `arXiv:2309.10800` is
proved in `QueryLowerBound.lean`.
-/

public section

namespace Papers.arxiv_2309_10800

noncomputable section

section TorusOrKleinTriangulation

/-- Vertices of the `M`-ring flat 6-regular triangulated surface (`3M` vertices, ordered
lexicographically). -/
abbrev TKVert (M : ℕ) := Fin M ×ₗ Fin 3

/-- Helper constructor for a vertex `(i, j)` in `TKVert M`. -/
@[expose] def tkv {M : ℕ} (i : Fin M) (j : Fin 3) : TKVert M := toLex (i, j)

/-- Ring-gluing permutation on `Fin 3`: identity for `false` (orientation-preserving) and
`swap 1 2` for `true` (orientation-reversing reflection). -/
def stripPerm (b : Bool) : Equiv.Perm (Fin 3) :=
  if b then Equiv.swap (1 : Fin 3) (2 : Fin 3) else Equiv.refl (Fin 3)

@[simp]
theorem stripPerm_false (j : Fin 3) : stripPerm false j = j := by rfl

@[simp]
theorem stripPerm_true (j : Fin 3) : stripPerm true j = Equiv.swap (1 : Fin 3) (2 : Fin 3) j := by
  rfl

theorem stripPerm_involutive (b : Bool) (j : Fin 3) : stripPerm b (stripPerm b j) = j := by
  cases b <;> fin_cases j <;> decide

/-- Index type for the `6M` triangular faces of `torusOrKlein M x`. -/
abbrev TKFaceIdx (M : ℕ) := Fin M × Fin 3 × Bool

/-- Index type for the `9M` edges of `torusOrKlein M x` (`0` = ring edge, `1` = vertical edge,
`2` = diagonal edge). -/
abbrev TKEdgeIdx (M : ℕ) := Fin M × Fin 3 × Fin 3

/-- The `6M` triangular faces of `torusOrKlein M x`:
- `(i, j, false)` (`T⁺_{i,j}`) = `{(i, j), (i, j+1), (i+1, π(xᵢ) j)}`
- `(i, j, true)` (`T⁻_{i,j}`) = `{(i, j+1), (i+1, π(xᵢ)(j+1)), (i+1, π(xᵢ) j)}`. -/
def tkFace {M : ℕ} [NeZero M] (x : Fin M → Bool) (p : TKFaceIdx M) :
    Finset (TKVert M) :=
  match p with
  | (i, j, false) => {tkv i j, tkv i (j + 1), tkv (i + 1) (stripPerm (x i) j)}
  | (i, j, true) =>
      {tkv i (j + 1), tkv (i + 1) (stripPerm (x i) (j + 1)), tkv (i + 1) (stripPerm (x i) j)}

theorem tkFace_false {M : ℕ} [NeZero M] (x : Fin M → Bool) (i : Fin M) (j : Fin 3) :
    tkFace x (i, j, false) = {tkv i j, tkv i (j + 1), tkv (i + 1) (stripPerm (x i) j)} := by
  rfl

theorem tkFace_true {M : ℕ} [NeZero M] (x : Fin M → Bool) (i : Fin M) (j : Fin 3) :
    tkFace x (i, j, true) =
      {tkv i (j + 1), tkv (i + 1) (stripPerm (x i) (j + 1)), tkv (i + 1) (stripPerm (x i) j)} := by
  rfl

/-- The `9M` edges of `torusOrKlein M x`. -/
def tkEdge {M : ℕ} [NeZero M] (x : Fin M → Bool) (p : TKEdgeIdx M) :
    Finset (TKVert M) :=
  match p with
  | (i, j, 0) => {tkv i j, tkv i (j + 1)}
  | (i, j, 1) => {tkv i j, tkv (i + 1) (stripPerm (x i) j)}
  | (i, j, 2) => {tkv i (j + 1), tkv (i + 1) (stripPerm (x i) j)}

theorem tkEdge_ring {M : ℕ} [NeZero M] (x : Fin M → Bool) (i : Fin M) (j : Fin 3) :
    tkEdge x (i, j, 0) = {tkv i j, tkv i (j + 1)} := by rfl

theorem tkEdge_vert {M : ℕ} [NeZero M] (x : Fin M → Bool) (i : Fin M) (j : Fin 3) :
    tkEdge x (i, j, 1) = {tkv i j, tkv (i + 1) (stripPerm (x i) j)} := by rfl

theorem tkEdge_diag {M : ℕ} [NeZero M] (x : Fin M → Bool) (i : Fin M) (j : Fin 3) :
    tkEdge x (i, j, 2) = {tkv i (j + 1), tkv (i + 1) (stripPerm (x i) j)} := by rfl

/-- Set of all `6M` facet finsets of `torusOrKlein M x`. -/
def tkFacets {M : ℕ} [NeZero M] (x : Fin M → Bool) : Finset (Finset (TKVert M)) :=
  Finset.univ.image (tkFace x)

/-- **The `M`-ring flat 6-regular closed connected triangulated 2-manifold `torusOrKlein M x`**:
homeomorphic to the torus `T²` when `x` has even Hamming weight (in particular `x = 0`) and to
the Klein bottle `K²` when `x` has odd Hamming weight (in particular `x = marked z`). -/
def torusOrKlein (M : ℕ) [NeZero M] (x : Fin M → Bool) : AbstractSimplicialComplex (TKVert M) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ tkFacets x, s ⊆ t}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun {_} hsub hne => ⟨hne, let ⟨t, ht, hst⟩ := hs.2; ⟨t, ht, hsub.trans hst⟩⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    let i := (ofLex v).1
    let j := (ofLex v).2
    refine ⟨tkFace x (i, j, false), Finset.mem_image.mpr ⟨(i, j, false), Finset.mem_univ _, rfl⟩,
      ?_⟩
    intro w hw
    simp only [Finset.mem_singleton] at hw
    subst hw
    have hwv : w = tkv i j := by simp [tkv, i, j]
    rw [hwv]
    simp [tkFace]

theorem tk_fin_ne_add_one {M : ℕ} (hM : 3 ≤ M) [NeZero M] (i : Fin M) : i ≠ i + 1 := by
  intro h
  have hv : i.val = (i.val + 1) % M := by
    have := congrArg Fin.val h
    simpa [Fin.val_add] using this
  by_cases hlt : i.val + 1 < M
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.val + 1 = M := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma tk_fin_add_two_ne {M : ℕ} (hM : 3 ≤ M) [NeZero M] (i : Fin M) : i + 1 + 1 ≠ i := by
  intro h
  have hv : ((i.val + 1) % M + 1) % M = i.val := by
    have := congrArg Fin.val h
    simpa [Fin.val_add] using this
  have hlt : i.val < M := i.isLt
  by_cases h1 : i.val + 1 < M
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : i.val + 1 + 1 < M
    · rw [Nat.mod_eq_of_lt h2] at hv; omega
    · have : i.val + 1 + 1 = M := by omega
      rw [this, Nat.mod_self] at hv; omega
  · have hk1 : i.val + 1 = M := by omega
    rw [hk1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma tk_fin_pair_succ_inj {M : ℕ} (hM : 3 ≤ M) [NeZero M] {a b : Fin M}
    (heq : ({a, a + 1} : Finset (Fin M)) = {b, b + 1}) : a = b := by
  have ha : a ∈ ({b, b + 1} : Finset (Fin M)) := by rw [← heq]; simp
  have ha1 : a + 1 ∈ ({b, b + 1} : Finset (Fin M)) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha1
  rcases ha with rfl | rfl
  · rfl
  · rcases ha1 with h | h
    · exact absurd h (tk_fin_add_two_ne hM b)
    · exact absurd h.symm (tk_fin_ne_add_one hM (b + 1))

private lemma fin3_ne_add_one (j : Fin 3) : j ≠ j + 1 := by fin_cases j <;> decide

private lemma fin3_pair_succ_inj {a b : Fin 3}
    (h : ({a, a + 1} : Finset (Fin 3)) = {b, b + 1}) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem tkv_inj {M : ℕ} {i₁ i₂ : Fin M} {j₁ j₂ : Fin 3}
    (h : tkv i₁ j₁ = tkv i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have := Equiv.injective toLex h
  exact Prod.mk.inj this

theorem tkFace_card {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) (p : TKFaceIdx M) :
    (tkFace x p).card = 3 := by
  rcases p with ⟨i, j, b⟩
  have hi : i ≠ i + 1 := tk_fin_ne_add_one hM i
  have hj : j ≠ j + 1 := fin3_ne_add_one j
  have hpj : stripPerm (x i) j ≠ stripPerm (x i) (j + 1) :=
    fun h => hj ((stripPerm (x i)).injective h)
  cases b
  · simp only [tkFace]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact hi (tkv_inj h).1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hj (tkv_inj h).2, fun h => hi (tkv_inj h).1⟩
  · simp only [tkFace]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact hpj.symm (tkv_inj h).2
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hi (tkv_inj h).1, fun h => hi (tkv_inj h).1⟩

theorem tkFace_injective {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) :
    Function.Injective (tkFace x) := by
  rintro ⟨i₁, j₁, b₁⟩ ⟨i₂, j₂, b₂⟩ heq
  have himg : (tkFace x (i₁, j₁, b₁)).image (fun v : TKVert M => (ofLex v).1) = {i₁, i₁ + 1} := by
    cases b₁ <;> (ext r; simp [tkFace, tkv])
  have himg2 : (tkFace x (i₂, j₂, b₂)).image (fun v : TKVert M => (ofLex v).1) = {i₂, i₂ + 1} := by
    cases b₂ <;> (ext r; simp [tkFace, tkv])
  have hi_eq : i₁ = i₂ := tk_fin_pair_succ_inj hM (by rw [← himg, heq, himg2])
  subst hi_eq
  have hi : i₁ ≠ i₁ + 1 := tk_fin_ne_add_one hM i₁
  have hcnt : ∀ (j : Fin 3) (b : Bool),
      ((tkFace x (i₁, j, b)).filter fun v : TKVert M => (ofLex v).1 = i₁).card =
        if b then 1 else 2 := by
    intro j b
    cases b
    · have hfilt : ((tkFace x (i₁, j, false)).filter fun v : TKVert M => (ofLex v).1 = i₁) =
          {tkv i₁ j, tkv i₁ (j + 1)} := by
        ext v
        simp only [Finset.mem_filter, tkFace, Finset.mem_insert, Finset.mem_singleton, tkv]
        constructor
        · rintro ⟨rfl | rfl | rfl, hv⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hv.symm hi
        · rintro (rfl | rfl) <;> simp
      rw [hfilt, Finset.card_pair (fun h => fin3_ne_add_one j (tkv_inj h).2)]
      rfl
    · have hfilt : ((tkFace x (i₁, j, true)).filter fun v : TKVert M => (ofLex v).1 = i₁) =
          {tkv i₁ (j + 1)} := by
        ext v
        simp only [Finset.mem_filter, tkFace, Finset.mem_insert, Finset.mem_singleton, tkv]
        constructor
        · rintro ⟨rfl | rfl | rfl, hv⟩
          · rfl
          · exact absurd hv.symm hi
          · exact absurd hv.symm hi
        · rintro rfl; simp
      rw [hfilt, Finset.card_singleton]
      rfl
  have hb_eq : b₁ = b₂ := by
    have h1 := congrArg (fun s : Finset (TKVert M) =>
      (s.filter fun v : TKVert M => (ofLex v).1 = i₁).card) heq
    rw [hcnt j₁ b₁, hcnt j₂ b₂] at h1
    cases b₁ <;> cases b₂ <;> simp at h1 ⊢
  subst hb_eq
  cases b₁
  · have hv : tkv (i₁ + 1) (stripPerm (x i₁) j₁) ∈ tkFace x (i₁, j₂, false) := by
      rw [← heq]; simp [tkFace]
    simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · exact absurd (tkv_inj h).1.symm hi
    · exact absurd (tkv_inj h).1.symm hi
    · have hj : j₁ = j₂ := (stripPerm (x i₁)).injective (tkv_inj h).2
      subst hj; rfl
  · have hv : tkv i₁ (j₁ + 1) ∈ tkFace x (i₁, j₂, true) := by
      rw [← heq]; simp [tkFace]
    simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · have hj : j₁ = j₂ := add_right_cancel (tkv_inj h).2
      subst hj; rfl
    · exact absurd (tkv_inj h).1 hi
    · exact absurd (tkv_inj h).1 hi

/-- Helper constructing the `2`-cell of `torusOrKlein M x` indexed by `p : TKFaceIdx M`. -/
def tkFaceCell {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) (p : TKFaceIdx M) :
    AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 2 :=
  ⟨⟨tkFace x p, ⟨Finset.card_pos.mp (by rw [tkFace_card hM x p]; omega),
    tkFace x p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩, Finset.Subset.refl _⟩⟩,
    tkFace_card hM x p⟩

@[simp]
theorem tkFaceCell_val {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) (p : TKFaceIdx M) :
    (tkFaceCell hM x p).1.1 = tkFace x p := by
  rfl

/-- Bijection between `TKFaceIdx M` and the `2`-cells of `torusOrKlein M x`. -/
def tkFaceEquiv {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) :
    TKFaceIdx M ≃ AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 2 :=
  Equiv.ofBijective (tkFaceCell hM x)
    ⟨fun p q h => tkFace_injective hM x (congrArg (fun c => c.1.1) h),
     fun c => by
       rcases c.1.2.2 with ⟨t, ht, hsub⟩
       rcases Finset.mem_image.mp ht with ⟨p, _, rfl⟩
       refine ⟨p, AbstractSimplicialComplex.RealizationCell.ext ?_⟩
       exact (Finset.eq_of_subset_of_card_le hsub (by rw [c.2, tkFace_card hM x p])).symm⟩

@[simp]
theorem tkFaceEquiv_apply {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) (p : TKFaceIdx M) :
    tkFaceEquiv hM x p = tkFaceCell hM x p := by
  rfl

theorem tkEdge_card {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) (p : TKEdgeIdx M) :
    (tkEdge x p).card = 2 := by
  rcases p with ⟨i, j, t⟩
  have hi : i ≠ i + 1 := tk_fin_ne_add_one hM i
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
  rcases ht with rfl | rfl | rfl
  · exact Finset.card_pair (fun h => fin3_ne_add_one j (tkv_inj h).2)
  · exact Finset.card_pair (fun h => hi (tkv_inj h).1)
  · exact Finset.card_pair (fun h => hi (tkv_inj h).1)

theorem tkEdge_mem_complex {M : ℕ} [NeZero M] (x : Fin M → Bool) (p : TKEdgeIdx M) :
    tkEdge x p ∈ torusOrKlein M x := by
  rcases p with ⟨i, j, t⟩
  refine ⟨?_, tkFace x (i, j, false), Finset.mem_image.mpr ⟨(i, j, false), Finset.mem_univ _, rfl⟩,
    ?_⟩
  · fin_cases t <;> simp [tkEdge]
  · fin_cases t <;> (intro v hv; simp only [tkEdge, Finset.mem_insert,
      Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> simp [tkFace])

/-- Helper constructing the `1`-cell of `torusOrKlein M x` indexed by `p : TKEdgeIdx M`. -/
def tkEdgeCell {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) (p : TKEdgeIdx M) :
    AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 1 :=
  ⟨⟨tkEdge x p, tkEdge_mem_complex x p⟩, tkEdge_card hM x p⟩

@[simp]
theorem tkEdgeCell_val {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) (p : TKEdgeIdx M) :
    (tkEdgeCell hM x p).1.1 = tkEdge x p := by
  rfl

/-- Inverse ring-edge partner index: for a ring edge `(i+1, j, 0)`, which `k : Fin 3` satisfies
`{stripPerm b k, stripPerm b (k+1)} = {j, j+1}`? -/
@[expose] def ringPartner (b : Bool) (j : Fin 3) : Fin 3 :=
  if b then -(j + 1) else j

private lemma stripPerm_ringPartner (b : Bool) (j : Fin 3) :
    ({stripPerm b (ringPartner b j), stripPerm b (ringPartner b j + 1)} : Finset (Fin 3)) =
      {j, j + 1} := by
  cases b <;> fin_cases j <;> decide

private lemma ringPartner_involutive (b : Bool) (j : Fin 3) :
    ringPartner b (ringPartner b j) = j := by
  cases b <;> fin_cases j <;> decide

theorem tkEdge_injective {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) :
    Function.Injective (tkEdge x) := by
  rintro ⟨i₁, j₁, t₁⟩ ⟨i₂, j₂, t₂⟩ heq
  have hi1 : i₁ ≠ i₁ + 1 := tk_fin_ne_add_one hM i₁
  have hi2 : i₂ ≠ i₂ + 1 := tk_fin_ne_add_one hM i₂
  have himg_ring : ∀ (i : Fin M) (j : Fin 3),
      (tkEdge x (i, j, 0)).image (fun v : TKVert M => (ofLex v).1) = {i} := by
    intro i j; ext r; simp [tkEdge, tkv]
  have himg_cross : ∀ (i : Fin M) (j : Fin 3) (t : Fin 3), t = 1 ∨ t = 2 →
      (tkEdge x (i, j, t)).image (fun v : TKVert M => (ofLex v).1) = {i, i + 1} := by
    intro i j t ht
    rcases ht with rfl | rfl <;> (ext r; simp [tkEdge, tkv])
  have ht1 : t₁ = 0 ∨ t₁ = 1 ∨ t₁ = 2 := by fin_cases t₁ <;> simp
  have ht2 : t₂ = 0 ∨ t₂ = 1 ∨ t₂ = 2 := by fin_cases t₂ <;> simp
  rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl
  · have h1 := congrArg (fun s : Finset (TKVert M) => s.image (fun v => (ofLex v).1)) heq
    rw [himg_ring, himg_ring] at h1
    have hi : i₁ = i₂ := Finset.singleton_injective h1
    subst hi
    have h2 := congrArg (fun s : Finset (TKVert M) => s.image (fun v => (ofLex v).2)) heq
    have hs : ∀ j : Fin 3, (tkEdge x (i₁, j, 0)).image (fun v => (ofLex v).2) = {j, j + 1} := by
      intro j; ext r; simp [tkEdge, tkv]
    rw [hs, hs] at h2
    rw [fin3_pair_succ_inj h2]
  · exfalso
    have h1 := congrArg (fun s : Finset (TKVert M) => (s.image (fun v => (ofLex v).1)).card) heq
    rw [himg_ring, himg_cross _ _ _ (Or.inl rfl), Finset.card_singleton, Finset.card_pair hi2] at h1
    omega
  · exfalso
    have h1 := congrArg (fun s : Finset (TKVert M) => (s.image (fun v => (ofLex v).1)).card) heq
    rw [himg_ring, himg_cross _ _ _ (Or.inr rfl), Finset.card_singleton, Finset.card_pair hi2] at h1
    omega
  · exfalso
    have h1 := congrArg (fun s : Finset (TKVert M) => (s.image (fun v => (ofLex v).1)).card) heq
    rw [himg_cross _ _ _ (Or.inl rfl), himg_ring, Finset.card_singleton, Finset.card_pair hi1] at h1
    omega
  · have h1 := congrArg (fun s : Finset (TKVert M) => s.image (fun v => (ofLex v).1)) heq
    rw [himg_cross _ _ _ (Or.inl rfl), himg_cross _ _ _ (Or.inl rfl)] at h1
    have hi : i₁ = i₂ := tk_fin_pair_succ_inj hM h1
    subst hi
    have hm : tkv i₁ j₁ ∈ tkEdge x (i₁, j₂, 1) := by rw [← heq]; simp [tkEdge]
    simp only [tkEdge, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · rw [(tkv_inj h).2]
    · exact absurd (tkv_inj h).1 hi1
  · exfalso
    have h1 := congrArg (fun s : Finset (TKVert M) => s.image (fun v => (ofLex v).1)) heq
    rw [himg_cross _ _ _ (Or.inl rfl), himg_cross _ _ _ (Or.inr rfl)] at h1
    have hi : i₁ = i₂ := tk_fin_pair_succ_inj hM h1
    subst hi
    have hm1 : tkv i₁ j₁ ∈ tkEdge x (i₁, j₂, 2) := by rw [← heq]; simp [tkEdge]
    have hm2 : tkv (i₁ + 1) (stripPerm (x i₁) j₁) ∈ tkEdge x (i₁, j₂, 2) := by
      rw [← heq]; simp [tkEdge]
    simp only [tkEdge, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h | h
    · have hj1 : j₁ = j₂ + 1 := (tkv_inj h).2
      rcases hm2 with h' | h'
      · exact hi1 (tkv_inj h').1.symm
      · have hj2 : j₁ = j₂ := (stripPerm (x i₁)).injective (tkv_inj h').2
        exact fin3_ne_add_one j₂ (hj2.symm.trans hj1)
    · exact hi1 (tkv_inj h).1
  · exfalso
    have h1 := congrArg (fun s : Finset (TKVert M) => (s.image (fun v => (ofLex v).1)).card) heq
    rw [himg_cross _ _ _ (Or.inr rfl), himg_ring, Finset.card_singleton, Finset.card_pair hi1] at h1
    omega
  · exfalso
    have h1 := congrArg (fun s : Finset (TKVert M) => s.image (fun v => (ofLex v).1)) heq
    rw [himg_cross _ _ _ (Or.inr rfl), himg_cross _ _ _ (Or.inl rfl)] at h1
    have hi : i₁ = i₂ := tk_fin_pair_succ_inj hM h1
    subst hi
    have hm1 : tkv i₁ (j₁ + 1) ∈ tkEdge x (i₁, j₂, 1) := by rw [← heq]; simp [tkEdge]
    have hm2 : tkv (i₁ + 1) (stripPerm (x i₁) j₁) ∈ tkEdge x (i₁, j₂, 1) := by
      rw [← heq]; simp [tkEdge]
    simp only [tkEdge, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h | h
    · have hj1 : j₁ + 1 = j₂ := (tkv_inj h).2
      rcases hm2 with h' | h'
      · exact hi1 (tkv_inj h').1.symm
      · have hj2 : j₁ = j₂ := (stripPerm (x i₁)).injective (tkv_inj h').2
        exact fin3_ne_add_one j₁ (hj2.trans hj1.symm)
    · exact hi1 (tkv_inj h).1
  · have h1 := congrArg (fun s : Finset (TKVert M) => s.image (fun v => (ofLex v).1)) heq
    rw [himg_cross _ _ _ (Or.inr rfl), himg_cross _ _ _ (Or.inr rfl)] at h1
    have hi : i₁ = i₂ := tk_fin_pair_succ_inj hM h1
    subst hi
    have hm : tkv i₁ (j₁ + 1) ∈ tkEdge x (i₁, j₂, 2) := by rw [← heq]; simp [tkEdge]
    simp only [tkEdge, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · rw [add_right_cancel (tkv_inj h).2]
    · exact absurd (tkv_inj h).1 hi1

theorem tkEdge_subset_tkFace_iff {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    (e : TKEdgeIdx M) (f : TKFaceIdx M) :
    tkEdge x e ⊆ tkFace x f ↔
      match e with
      | (i, j, 0) => f = (i, j, false) ∨ f = (i - 1, ringPartner (x (i - 1)) j, true)
      | (i, j, 1) => f = (i, j, false) ∨ f = (i, j - 1, true)
      | (i, j, 2) => f = (i, j, false) ∨ f = (i, j, true) := by
  rcases e with ⟨i, j, t⟩
  rcases f with ⟨i', j', b'⟩
  have hi : i ≠ i + 1 := tk_fin_ne_add_one hM i
  have hi' : i' ≠ i' + 1 := tk_fin_ne_add_one hM i'
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
  rcases ht with rfl | rfl | rfl
  · constructor
    · intro hsub
      have hm1 : tkv i j ∈ tkFace x (i', j', b') := hsub (by simp [tkEdge])
      have hm2 : tkv i (j + 1) ∈ tkFace x (i', j', b') := hsub (by simp [tkEdge])
      cases b'
      · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        have hii' : i = i' := by
          rcases hm1 with h1 | h1 | h1
          · exact (tkv_inj h1).1
          · exact (tkv_inj h1).1
          · rcases hm2 with h2 | h2 | h2
            · exact (tkv_inj h2).1
            · exact (tkv_inj h2).1
            · exfalso
              exact fin3_ne_add_one j ((tkv_inj h1).2.trans (tkv_inj h2).2.symm)
        subst hii'
        have hpair : ({j, j + 1} : Finset (Fin 3)) = {j', j' + 1} := by
          apply Finset.eq_of_subset_of_card_le
          · intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
            rcases hk with rfl | rfl
            · rcases hm1 with h | h | h
              · exact Or.inl (tkv_inj h).2
              · exact Or.inr (tkv_inj h).2
              · exact absurd (tkv_inj h).1 hi'
            · rcases hm2 with h | h | h
              · exact Or.inl (tkv_inj h).2
              · exact Or.inr (tkv_inj h).2
              · exact absurd (tkv_inj h).1 hi'
          · rw [Finset.card_pair (fin3_ne_add_one j), Finset.card_pair (fin3_ne_add_one j')]
        left; rw [fin3_pair_succ_inj hpair]
      · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        have hii' : i = i' + 1 := by
          rcases hm1 with h1 | h1 | h1
          · rcases hm2 with h2 | h2 | h2
            · exfalso; exact fin3_ne_add_one j ((tkv_inj h1).2.trans (tkv_inj h2).2.symm)
            · exact (tkv_inj h2).1
            · exact (tkv_inj h2).1
          · exact (tkv_inj h1).1
          · exact (tkv_inj h1).1
        have hi'eq : i' = i - 1 := by rw [hii']; simp
        subst hi'eq
        have hadd : i - 1 + 1 = i := sub_add_cancel i 1
        rw [hadd] at hm1 hm2 hi'
        have hpair :
            ({stripPerm (x (i - 1)) j', stripPerm (x (i - 1)) (j' + 1)} : Finset (Fin 3)) =
            {j, j + 1} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
            rcases hk with rfl | rfl
            · rcases hm1 with h | h | h
              · exact absurd (tkv_inj h).1.symm hi'
              · exact Or.inr (tkv_inj h).2
              · exact Or.inl (tkv_inj h).2
            · rcases hm2 with h | h | h
              · exact absurd (tkv_inj h).1.symm hi'
              · exact Or.inr (tkv_inj h).2
              · exact Or.inl (tkv_inj h).2
          · rw [Finset.card_pair (fin3_ne_add_one j),
              Finset.card_pair (fun h => fin3_ne_add_one j' ((stripPerm _).injective h))]
        have hj'eq : j' = ringPartner (x (i - 1)) j := by
          have h0 := stripPerm_ringPartner (x (i - 1)) j
          have h1 := hpair.trans h0.symm
          have hbij : ({j', j' + 1} : Finset (Fin 3)) =
              {ringPartner (x (i - 1)) j, ringPartner (x (i - 1)) j + 1} := by
            have := congrArg (Finset.image (stripPerm (x (i - 1)))) h1
            simpa [Finset.image_insert, Finset.image_singleton, stripPerm_involutive] using this
          exact fin3_pair_succ_inj hbij
        right
        simp [hj'eq]
    · rintro (h | h)
      · rcases Prod.mk.inj h with ⟨rfl, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        intro v hv
        simp only [tkEdge, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [tkFace]
      · rcases Prod.mk.inj h with ⟨rfl, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        intro v hv
        simp only [tkEdge, Finset.mem_insert, Finset.mem_singleton] at hv
        have hsp := stripPerm_ringPartner (x (i - 1)) j
        have hadd : i - 1 + 1 = i := sub_add_cancel i 1
        rcases hv with rfl | rfl
        · have hjmem : j ∈ ({stripPerm (x (i - 1)) (ringPartner (x (i - 1)) j),
              stripPerm (x (i - 1)) (ringPartner (x (i - 1)) j + 1)} : Finset (Fin 3)) := by
            rw [hsp]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
          rcases hjmem with hj | hj
          · simp only [tkFace, hadd, Finset.mem_insert, Finset.mem_singleton]
            rw [← hj]; exact Or.inr (Or.inr rfl)
          · simp only [tkFace, hadd, Finset.mem_insert, Finset.mem_singleton]
            rw [← hj]; exact Or.inr (Or.inl rfl)
        · have hjmem : j + 1 ∈ ({stripPerm (x (i - 1)) (ringPartner (x (i - 1)) j),
              stripPerm (x (i - 1)) (ringPartner (x (i - 1)) j + 1)} : Finset (Fin 3)) := by
            rw [hsp]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
          rcases hjmem with hj | hj
          · simp only [tkFace, hadd, Finset.mem_insert, Finset.mem_singleton]
            rw [← hj]; exact Or.inr (Or.inr rfl)
          · simp only [tkFace, hadd, Finset.mem_insert, Finset.mem_singleton]
            rw [← hj]; exact Or.inr (Or.inl rfl)
  · constructor
    · intro hsub
      have hrings : ({i, i + 1} : Finset (Fin M)) = {i', i' + 1} := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr
          have hv : ∃ v ∈ tkEdge x (i, j, 1), (ofLex v).1 = r := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hr | hr
            · rw [hr]; exact ⟨tkv i j, by simp [tkEdge], rfl⟩
            · rw [hr]; exact ⟨tkv (i + 1) (stripPerm (x i) j), by simp [tkEdge], rfl⟩
          obtain ⟨v, hv1, rfl⟩ := hv
          have hv2 := hsub hv1
          cases b'
          · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl <;> simp [tkv]
          · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl <;> simp [tkv]
        · rw [Finset.card_pair hi, Finset.card_pair hi']
      have hii' : i = i' := tk_fin_pair_succ_inj hM hrings
      subst hii'
      have hm1 : tkv i j ∈ tkFace x (i, j', b') := hsub (by simp [tkEdge])
      have hm2 : tkv (i + 1) (stripPerm (x i) j) ∈ tkFace x (i, j', b') := hsub (by simp [tkEdge])
      cases b'
      · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hm2
        rcases hm2 with h | h | h
        · exact absurd (tkv_inj h).1.symm hi
        · exact absurd (tkv_inj h).1.symm hi
        · left; rw [(stripPerm (x i)).injective (tkv_inj h).2]
      · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hm1
        rcases hm1 with h | h | h
        · right
          have hj' : j' = j - 1 := by rw [(tkv_inj h).2]; simp
          rw [hj']
        · exact absurd (tkv_inj h).1 hi
        · exact absurd (tkv_inj h).1 hi
    · rintro (h | h)
      · rcases Prod.mk.inj h with ⟨rfl, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        intro v hv
        simp only [tkEdge, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [tkFace]
      · rcases Prod.mk.inj h with ⟨rfl, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        intro v hv
        simp only [tkEdge, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [tkFace]
  · constructor
    · intro hsub
      have hrings : ({i, i + 1} : Finset (Fin M)) = {i', i' + 1} := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr
          have hv : ∃ v ∈ tkEdge x (i, j, 2), (ofLex v).1 = r := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hr | hr
            · rw [hr]; exact ⟨tkv i (j + 1), by simp [tkEdge], rfl⟩
            · rw [hr]; exact ⟨tkv (i + 1) (stripPerm (x i) j), by simp [tkEdge], rfl⟩
          obtain ⟨v, hv1, rfl⟩ := hv
          have hv2 := hsub hv1
          cases b'
          · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl <;> simp [tkv]
          · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl | rfl <;> simp [tkv]
        · rw [Finset.card_pair hi, Finset.card_pair hi']
      have hii' : i = i' := tk_fin_pair_succ_inj hM hrings
      subst hii'
      have hm1 : tkv i (j + 1) ∈ tkFace x (i, j', b') := hsub (by simp [tkEdge])
      have hm2 : tkv (i + 1) (stripPerm (x i) j) ∈ tkFace x (i, j', b') := hsub (by simp [tkEdge])
      cases b'
      · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hm2
        rcases hm2 with h | h | h
        · exact absurd (tkv_inj h).1.symm hi
        · exact absurd (tkv_inj h).1.symm hi
        · left; rw [(stripPerm (x i)).injective (tkv_inj h).2]
      · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hm1
        rcases hm1 with h | h | h
        · right; rw [add_right_cancel (tkv_inj h).2]
        · exact absurd (tkv_inj h).1 hi
        · exact absurd (tkv_inj h).1 hi
    · rintro (h | h) <;>
      · rcases Prod.mk.inj h with ⟨rfl, h'⟩
        rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
        intro v hv
        simp only [tkEdge, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [tkFace]

/-- Bijection between `TKEdgeIdx M` and the `1`-cells of `torusOrKlein M x`. -/
def tkEdgeEquiv {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) :
    TKEdgeIdx M ≃ AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 1 :=
  Equiv.ofBijective (tkEdgeCell hM x)
    ⟨fun p q h => tkEdge_injective hM x (congrArg (fun c => c.1.1) h),
     fun c => by
       rcases c.1.2.2 with ⟨t, ht, hsub⟩
       rcases Finset.mem_image.mp ht with ⟨⟨i, j, b⟩, _, rfl⟩
       have hdiff : (tkFace x (i, j, b) \ c.1.1).card = 1 := by
         rw [Finset.card_sdiff_of_subset hsub, tkFace_card hM x _, c.2]
       obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
       have hw_mem : w ∈ tkFace x (i, j, b) :=
         (Finset.mem_sdiff.mp (by rw [hw]; simp)).1
       have hc_eq : c.1.1 = (tkFace x (i, j, b)).erase w := by
         ext v
         simp only [Finset.mem_erase]
         constructor
         · intro hv
           refine ⟨fun hvw => (Finset.mem_sdiff.mp (by rw [hw]; simp)).2 (hvw ▸ hv), hsub hv⟩
         · rintro ⟨hvw, hvf⟩
           by_contra hnot
           have : v ∈ tkFace x (i, j, b) \ c.1.1 := Finset.mem_sdiff.mpr ⟨hvf, hnot⟩
           rw [hw, Finset.mem_singleton] at this
           exact hvw this
       have hi : i ≠ i + 1 := tk_fin_ne_add_one hM i
       have hj : j ≠ j + 1 := fin3_ne_add_one j
       have hpj : stripPerm (x i) j ≠ stripPerm (x i) (j + 1) :=
         fun h => hj ((stripPerm (x i)).injective h)
       cases b
       · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hw_mem
         rcases hw_mem with rfl | rfl | rfl
         · refine ⟨(i, j, 2), AbstractSimplicialComplex.RealizationCell.ext ?_⟩
           rw [hc_eq]; ext v
           simp only [tkEdgeCell, tkEdge, tkFace, Finset.mem_erase, Finset.mem_insert,
             Finset.mem_singleton]
           constructor
           · rintro (rfl | rfl)
             · exact ⟨fun h => hj (tkv_inj h).2.symm, Or.inr (Or.inl rfl)⟩
             · exact ⟨fun h => hi (tkv_inj h).1.symm, Or.inr (Or.inr rfl)⟩
           · rintro ⟨hne, rfl | rfl | rfl⟩
             · exact absurd rfl hne
             · exact Or.inl rfl
             · exact Or.inr rfl
         · refine ⟨(i, j, 1), AbstractSimplicialComplex.RealizationCell.ext ?_⟩
           rw [hc_eq]; ext v
           simp only [tkEdgeCell, tkEdge, tkFace, Finset.mem_erase, Finset.mem_insert,
             Finset.mem_singleton]
           constructor
           · rintro (rfl | rfl)
             · exact ⟨fun h => hj (tkv_inj h).2, Or.inl rfl⟩
             · exact ⟨fun h => hi (tkv_inj h).1.symm, Or.inr (Or.inr rfl)⟩
           · rintro ⟨hne, rfl | rfl | rfl⟩
             · exact Or.inl rfl
             · exact absurd rfl hne
             · exact Or.inr rfl
         · refine ⟨(i, j, 0), AbstractSimplicialComplex.RealizationCell.ext ?_⟩
           rw [hc_eq]; ext v
           simp only [tkEdgeCell, tkEdge, tkFace, Finset.mem_erase, Finset.mem_insert,
             Finset.mem_singleton]
           constructor
           · rintro (rfl | rfl)
             · exact ⟨fun h => hi (tkv_inj h).1, Or.inl rfl⟩
             · exact ⟨fun h => hi (tkv_inj h).1, Or.inr (Or.inl rfl)⟩
           · rintro ⟨hne, rfl | rfl | rfl⟩
             · exact Or.inl rfl
             · exact Or.inr rfl
             · exact absurd rfl hne
       · simp only [tkFace, Finset.mem_insert, Finset.mem_singleton] at hw_mem
         rcases hw_mem with rfl | rfl | rfl
         · refine ⟨(i + 1, ringPartner (x i) j, 0),
             AbstractSimplicialComplex.RealizationCell.ext ?_⟩
           rw [hc_eq]
           have hsp := stripPerm_ringPartner (x i) (ringPartner (x i) j)
           rw [ringPartner_involutive] at hsp
           ext v
           simp only [tkEdgeCell, tkEdge, tkFace, Finset.mem_erase, Finset.mem_insert,
             Finset.mem_singleton]
           constructor
           · rintro (rfl | rfl)
             · have hmem : ringPartner (x i) j ∈ ({stripPerm (x i) j, stripPerm (x i) (j + 1)} :
                   Finset (Fin 3)) := by rw [hsp]; simp
               simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
               refine ⟨fun h => hi (tkv_inj h).1.symm, ?_⟩
               rcases hmem with h | h
               · exact Or.inr (Or.inr (by rw [h]))
               · exact Or.inr (Or.inl (by rw [h]))
             · have hmem : ringPartner (x i) j + 1 ∈ ({stripPerm (x i) j,
                   stripPerm (x i) (j + 1)} : Finset (Fin 3)) := by rw [hsp]; simp
               simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
               refine ⟨fun h => hi (tkv_inj h).1.symm, ?_⟩
               rcases hmem with h | h
               · exact Or.inr (Or.inr (by rw [h]))
               · exact Or.inr (Or.inl (by rw [h]))
           · rintro ⟨hne, rfl | rfl | rfl⟩
             · exact absurd rfl hne
             · have hmem : stripPerm (x i) (j + 1) ∈
                   ({ringPartner (x i) j, ringPartner (x i) j + 1} : Finset (Fin 3)) := by
                 rw [← hsp]; simp
               simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
               rcases hmem with h | h
               · exact Or.inl (by rw [h])
               · exact Or.inr (by rw [h])
             · have hmem : stripPerm (x i) j ∈
                   ({ringPartner (x i) j, ringPartner (x i) j + 1} : Finset (Fin 3)) := by
                 rw [← hsp]; simp
               simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
               rcases hmem with h | h
               · exact Or.inl (by rw [h])
               · exact Or.inr (by rw [h])
         · refine ⟨(i, j, 2), AbstractSimplicialComplex.RealizationCell.ext ?_⟩
           rw [hc_eq]; ext v
           simp only [tkEdgeCell, tkEdge, tkFace, Finset.mem_erase, Finset.mem_insert,
             Finset.mem_singleton]
           constructor
           · rintro (rfl | rfl)
             · exact ⟨fun h => hi (tkv_inj h).1, Or.inl rfl⟩
             · exact ⟨fun h => hpj (tkv_inj h).2, Or.inr (Or.inr rfl)⟩
           · rintro ⟨hne, rfl | rfl | rfl⟩
             · exact Or.inl rfl
             · exact absurd rfl hne
             · exact Or.inr rfl
         · refine ⟨(i, j + 1, 1), AbstractSimplicialComplex.RealizationCell.ext ?_⟩
           rw [hc_eq]; ext v
           simp only [tkEdgeCell, tkEdge, tkFace, Finset.mem_erase, Finset.mem_insert,
             Finset.mem_singleton]
           constructor
           · rintro (rfl | rfl)
             · exact ⟨fun h => hi (tkv_inj h).1, Or.inl rfl⟩
             · exact ⟨fun h => hpj.symm (tkv_inj h).2, Or.inr (Or.inl rfl)⟩
           · rintro ⟨hne, rfl | rfl | rfl⟩
             · exact Or.inl rfl
             · exact Or.inr rfl
             · exact absurd rfl hne⟩

/-- `torusOrKlein M x` has no `3`-simplices. -/
@[simp]
theorem tkEdgeEquiv_apply {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) (p : TKEdgeIdx M) :
    tkEdgeEquiv hM x p = tkEdgeCell hM x p := by
  rfl

/-- `torusOrKlein M x` has no `3`-simplices. -/
theorem isEmpty_torusOrKlein_three {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) :
    IsEmpty (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 3) := by
  refine ⟨fun c => ?_⟩
  rcases c.1.2.2 with ⟨t, ht, hsub⟩
  rcases Finset.mem_image.mp ht with ⟨p, _, rfl⟩
  have hle := (Finset.card_le_card hsub).trans_eq (tkFace_card hM x p)
  have h4 : c.1.1.card = 4 := c.2
  omega

/-- Exact simplex counts of `torusOrKlein M x`: `|S₀| = 3M`, `|S₁| = 9M`, `|S₂| = 6M`, `|S₃| = 0`.
-/
theorem card_torusOrKlein_cells {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool)
    [Fintype (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 0)]
    [Fintype (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 1)]
    [Fintype (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 2)] :
    Fintype.card (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 0) = 3 * M ∧
    Fintype.card (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 1) = 9 * M ∧
    Fintype.card (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 2) = 6 * M ∧
    IsEmpty (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 3) := by
  have h0 :
      Fintype.card (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 0) = 3 * M := by
    let e : TKVert M ≃ AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 0 :=
      Equiv.ofBijective (AbstractSimplicialComplex.RealizationCell.vertex (torusOrKlein M x))
        ⟨fun u v h => Finset.singleton_injective (by
            simpa only [AbstractSimplicialComplex.RealizationCell.vertex_val] using
              congrArg (fun c => c.1.1) h),
         fun c => ⟨c.vertexEmbedding 0, (c.eq_vertex).symm⟩⟩
    rw [← Fintype.card_congr e]
    simp [TKVert, mul_comm]
  have h1 :
      Fintype.card (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 1) = 9 * M := by
    rw [← Fintype.card_congr (tkEdgeEquiv hM x)]
    simp [TKEdgeIdx]
    ring
  have h2 :
      Fintype.card (AbstractSimplicialComplex.RealizationCell (torusOrKlein M x) 2) = 6 * M := by
    rw [← Fintype.card_congr (tkFaceEquiv hM x)]
    simp [TKFaceIdx]
    ring
  exact ⟨h0, h1, h2, isEmpty_torusOrKlein_three hM x⟩

/-- `torusOrKlein M x` is a genuine closed triangulated 2-manifold (`IsClosedSurfaceTriangulation`)
for every `M ≥ 3` and every bitstring `x : Fin M → Bool`. -/
theorem isClosedSurfaceTriangulation_torusOrKlein {M : ℕ} (hM : 3 ≤ M) [NeZero M]
    (x : Fin M → Bool) :
    IsClosedSurfaceTriangulation (torusOrKlein M x) := by
  refine ⟨⟨tkFaceCell hM x (0, 0, false)⟩, isEmpty_torusOrKlein_three hM x, ?_⟩
  intro e
  obtain ⟨⟨i, j, t⟩, rfl⟩ := (tkEdgeEquiv hM x).surjective e
  have hinj : Function.Injective (tkFaceCell hM x) := (tkFaceEquiv hM x).injective
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
  rcases ht with rfl | rfl | rfl
  · refine ⟨tkFaceCell hM x (i, j, false),
        tkFaceCell hM x (i - 1, ringPartner (x (i - 1)) j, true), ?_, ?_⟩
    · intro h
      have h' := hinj h
      simp at h'
    · intro f
      obtain ⟨p, rfl⟩ := (tkFaceEquiv hM x).surjective f
      rw [tkEdgeEquiv_apply, tkFaceEquiv_apply]
      change tkEdge x (i, j, 0) ⊆ tkFace x p ↔
        tkFaceCell hM x p = tkFaceCell hM x (i, j, false) ∨
        tkFaceCell hM x p = tkFaceCell hM x (i - 1, ringPartner (x (i - 1)) j, true)
      simpa only [hinj.eq_iff] using tkEdge_subset_tkFace_iff hM x (i, j, 0) p
  · refine ⟨tkFaceCell hM x (i, j, false), tkFaceCell hM x (i, j - 1, true), ?_, ?_⟩
    · intro h
      have h' := hinj h
      simp at h'
    · intro f
      obtain ⟨p, rfl⟩ := (tkFaceEquiv hM x).surjective f
      rw [tkEdgeEquiv_apply, tkFaceEquiv_apply]
      change tkEdge x (i, j, 1) ⊆ tkFace x p ↔
        tkFaceCell hM x p = tkFaceCell hM x (i, j, false) ∨
        tkFaceCell hM x p = tkFaceCell hM x (i, j - 1, true)
      simpa only [hinj.eq_iff] using tkEdge_subset_tkFace_iff hM x (i, j, 1) p
  · refine ⟨tkFaceCell hM x (i, j, false), tkFaceCell hM x (i, j, true), ?_, ?_⟩
    · intro h
      have h' := hinj h
      simp at h'
    · intro f
      obtain ⟨p, rfl⟩ := (tkFaceEquiv hM x).surjective f
      rw [tkEdgeEquiv_apply, tkFaceEquiv_apply]
      change tkEdge x (i, j, 2) ⊆ tkFace x p ↔
        tkFaceCell hM x p = tkFaceCell hM x (i, j, false) ∨
        tkFaceCell hM x p = tkFaceCell hM x (i, j, true)
      simpa only [hinj.eq_iff] using tkEdge_subset_tkFace_iff hM x (i, j, 2) p

/-- Connectivity: `β₀(torusOrKlein M x) = 1` for every `M ≥ 3` and every `x : Fin M → Bool`. -/
theorem bettiNumber_zero_torusOrKlein {M : ℕ} (hM : 3 ≤ M) [NeZero M] (x : Fin M → Bool) :
    TauCeti.bettiNumber ℝ (AbstractSimplicialComplex.Realization (torusOrKlein M x)) 0 = 1 := by
  rw [← finrank_simplicialHarmonicSpace_eq_bettiNumber (torusOrKlein M x) 0]
  have hker : simplicialHarmonicSpace (torusOrKlein M x) 0 =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : SimplexSet (torusOrKlein M x) 0 => (1 : ℝ))} := by
    ext ω
    rw [mem_simplicialHarmonicSpace_zero_iff]
    simp only [Submodule.mem_span_singleton]
    constructor
    · intro hd0
      have hedge_eq : ∀ u v : TKVert M, ({u, v} : Finset (TKVert M)) ∈ torusOrKlein M x → u ≠ v →
          ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex (torusOrKlein M x) u) =
            ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex (torusOrKlein M x) v) := by
        intro u v hmem huv
        let e : SimplexSet (torusOrKlein M x) 1 := ⟨⟨{u, v}, hmem⟩, Finset.card_pair huv⟩
        have h0 : (simplicialCoboundary (torusOrKlein M x) 0 ω).ofLp e = 0 := by
          rw [hd0]; rfl
        rw [simplicialCoboundary_apply, Fin.sum_univ_two] at h0
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul] at h0
        have hpair : e.1.1 = {e.vertexEmbedding 0, e.vertexEmbedding 1} := by
          ext z
          rw [← e.image_vertexEmbedding]
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, eq_comm]
          exact Fin.exists_fin_two (p := fun a : Fin 2 => z = e.vertexEmbedding a)
        have he0 : e.face 0 = AbstractSimplicialComplex.RealizationCell.vertex _
            (e.vertexEmbedding 1) := by
          apply AbstractSimplicialComplex.RealizationCell.ext
          rw [AbstractSimplicialComplex.RealizationCell.face_val,
            AbstractSimplicialComplex.RealizationCell.vertex_val, hpair, Finset.erase_insert]
          intro h
          have := Finset.mem_singleton.mp h
          exact (e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne this
        have he1 : e.face 1 = AbstractSimplicialComplex.RealizationCell.vertex _
            (e.vertexEmbedding 0) := by
          apply AbstractSimplicialComplex.RealizationCell.ext
          rw [AbstractSimplicialComplex.RealizationCell.face_val,
            AbstractSimplicialComplex.RealizationCell.vertex_val, hpair, Finset.pair_comm,
            Finset.erase_insert]
          intro h
          have := Finset.mem_singleton.mp h
          exact (e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne this.symm
        rw [he0, he1] at h0
        have hsub : ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _
            (e.vertexEmbedding 1)) =
            ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _
            (e.vertexEmbedding 0)) := by linarith
        have hu : u ∈ ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Finset (TKVert M)) := by
          rw [← hpair]; simp [e]
        have hv : v ∈ ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Finset (TKVert M)) := by
          rw [← hpair]; simp [e]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
        · exact hsub.symm
        · exact hsub
      have hring : ∀ (i : Fin M) (j : Fin 3),
          ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _ (tkv i j)) =
            ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _ (tkv i 0)) := by
        intro i j
        have h01 := hedge_eq (tkv i 0) (tkv i 1) (tkEdge_mem_complex x (i, 0, 0))
          (fun h => absurd (tkv_inj h).2 (by decide))
        have h12 := hedge_eq (tkv i 1) (tkv i 2) (tkEdge_mem_complex x (i, 1, 0))
          (fun h => absurd (tkv_inj h).2 (by decide))
        fin_cases j
        · rfl
        · exact h01.symm
        · exact h12.symm.trans h01.symm
      have hstep : ∀ i : Fin M,
          ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _ (tkv (i + 1) 0)) =
            ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _ (tkv i 0)) := by
        intro i
        have hv := hedge_eq (tkv i 0) (tkv (i + 1) (stripPerm (x i) 0))
          (tkEdge_mem_complex x (i, 0, 1))
          (fun h => tk_fin_ne_add_one hM i (tkv_inj h).1)
        rw [← hring (i + 1) (stripPerm (x i) 0), hv]
      have hall : ∀ n : ℕ, (hn : n < M) →
          ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _ (tkv ⟨n, hn⟩ 0)) =
            ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _ (tkv 0 0)) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hk' : k < M := Nat.lt_of_succ_lt hk
          have hsucc : (⟨k + 1, hk⟩ : Fin M) = ⟨k, hk'⟩ + 1 := by
            ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk]
          rw [hsucc, hstep, ih hk']
      refine ⟨ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _ (tkv 0 0)), ?_⟩
      ext c
      rw [c.eq_vertex]
      rcases c.vertexEmbedding 0 with ⟨i, j⟩
      change _ = ω.ofLp (AbstractSimplicialComplex.RealizationCell.vertex _ (tkv i j))
      rw [hring i j, hall i.val i.isLt]
      simp [PiLp.smul_apply]
    · rintro ⟨a, rfl⟩
      ext e
      rw [simplicialCoboundary_apply, Fin.sum_univ_two]
      simp [PiLp.smul_apply]
  rw [hker, finrank_span_singleton]
  intro h0
  have := congrArg (fun v : SimplicialCochain (torusOrKlein M x) 0 =>
    v.ofLp (AbstractSimplicialComplex.RealizationCell.vertex (torusOrKlein M x) (tkv 0 0))) h0
  simp at this

end TorusOrKleinTriangulation

end

end Papers.arxiv_2309_10800
