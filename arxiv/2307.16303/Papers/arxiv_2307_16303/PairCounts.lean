module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16303.InteractionList

import Mathlib.Tactic.Ring

/-!
# Level-wise Octree Pair Counts and Leaf Dense Block Counts

Establishes 1D/3D coordinate-difference enumerations, parent-child monotonicity invariants for
hierarchical admissibility schemes, exact level-`l` counts of ordered octree cube pairs by
interaction kind (`pairSetSelf`, `pairSetFace`, `pairSetEdge`, `pairSetVertex`, `pairSetNear`,
`pairSetWellSep`), exact leaf dense block counts (`\label{tab:dense3d}`), and parent-child fiber
counting lemmas used to evaluate cumulative interaction-list counts.

## Main declarations

- `axisDiff1`, `octreePairAxisEquiv`, `card_prod_three`, `card_equiv_filter`,
  `card_axisPerm3_union`: 1D axis distance and 3D coordinate-product enumeration helpers.
- `classify_parent_ev`, `classify_parent_h3d`, `classify_parent_near`: parent-child admissibility
  monotonicity laws.
- `pairSetSelf`, `pairSetFace`, `pairSetEdge`, `pairSetVertex`, `pairSetNear`, `pairSetWellSep`,
  `card_pairSetSelf`, `card_pairSetFace_int`, `card_pairSetEdge_int`, `card_pairSetVertex_int`,
  `card_pairSetNear_int`, `card_pairSetWellSep_int`: exact level-`l` pair counts.
- `densePairsEVF`, `densePairsEV`, `densePairsHODLR3D`, `densePairsHMat`, `card_densePairsEVF`,
  `card_densePairsEV_int`, `card_densePairsHODLR3D_int`, `card_densePairsHMat_int`: exact leaf
  dense block counts (`\label{tab:dense3d}`).
- `card_parent_child_fiber`, `card_1d_parent_one_child_one`, `card_1d_parent_zero_child_one`,
  `card_1d_parent_zero_child_le_one`, `card_1d_parent_one_child_ge_two`: 1D and 3D parent-child
  counting identities.

## Source correspondence

- `mainArticle.tex`: Section `\label{sec:HODLR3D}`,
  Table `\label{tab:dense3d}`.

## Formalization notes

The true ordered leaf dense block counts for depth `L` are `8^L` (HODLR(EVF)),
`7 * 8^L - 6 * 4^L` (HODLR(EV)), `19 * 8^L - 30 * 4^L + 12 * 2^L` (HODLR3D), and
`27 * 8^L - 54 * 4^L + 36 * 2^L - 8` ($\mathcal{H}$-matrix, $\eta = \sqrt{3}$); three of the
four closed-form expressions printed in Table `\label{tab:dense3d}` disagree with these exact
counts. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

section PairCounts

/-! ### 1. Exact 1D difference and 3D product helpers -/

/-- Absolute integer difference $|p_1 - p_2|$ between two 1D indices in `Fin n`. -/
def axisDiff1 (n : ℕ) (p : Fin n × Fin n) : ℕ :=
  Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))

/-- Definitional expansion of `axisDiff1`. -/
theorem axisDiff1_def (n : ℕ) (p : Fin n × Fin n) :
    axisDiff1 n p = Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) := rfl

/-- Number of 1D index pairs `(a, b) : Fin n × Fin n` with `axisDiff1 n (a, b) = 0`. -/
theorem card_axisDiff1_eq_zero (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p = 0)).card = n := by
  have hflt : Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p = 0) =
      Finset.univ.image (fun a : Fin n ↦ (a, a)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    simp only [axisDiff1, Int.natAbs_eq_zero, sub_eq_zero, Int.ofNat_inj, Prod.mk.injEq,
      Fin.ext_iff]
    exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨c, hc1, hc2⟩ ↦ hc1 ▸ hc2 ▸ rfl⟩
  rw [hflt, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ,
    Fintype.card_fin]

/-- Number of 1D index pairs `(a, b) : Fin n × Fin n` with `axisDiff1 n (a, b) = 1`. -/
theorem card_axisDiff1_eq_one (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p = 1)).card = 2 * (n - 1) := by
  let up : Fin (n - 1) → Fin n × Fin n := fun k ↦
    (⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩)
  let dn : Fin (n - 1) → Fin n × Fin n := fun k ↦
    (⟨k.val + 1, by omega⟩, ⟨k.val, by omega⟩)
  have hup_inj : Function.Injective up := fun a b h ↦ by
    ext; exact congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
  have hdn_inj : Function.Injective dn := fun a b h ↦ by
    ext; exact congrArg (fun p : Fin n × Fin n ↦ p.2.val) h
  let S1 := Finset.univ.image up
  let S2 := Finset.univ.image dn
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, _, hb⟩
    have h1 := congrArg (fun q : Fin n × Fin n ↦ q.1.val) hb
    have h2 := congrArg (fun q : Fin n × Fin n ↦ q.2.val) hb
    dsimp only [up, dn] at h1 h2
    omega
  have hunion : Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p = 1) = S1 ∪ S2 := by
    ext ⟨a, b⟩
    dsimp only [S1, S2]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    have ha := a.isLt
    have hb := b.isLt
    constructor
    · intro h
      dsimp only [axisDiff1] at h
      rcases lt_or_gt_of_ne (show a.val ≠ b.val by omega) with hlt | hgt
      · left
        refine ⟨⟨a.val, by omega⟩, ?_⟩
        refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
        dsimp only [up]; omega
      · right
        refine ⟨⟨b.val, by omega⟩, ?_⟩
        refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
        dsimp only [dn]; omega
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · have h1 := congrArg (fun q : Fin n × Fin n ↦ q.1.val) hk
        have h2 := congrArg (fun q : Fin n × Fin n ↦ q.2.val) hk
        dsimp only [up, axisDiff1] at h1 h2 ⊢
        omega
      · have h1 := congrArg (fun q : Fin n × Fin n ↦ q.1.val) hk
        have h2 := congrArg (fun q : Fin n × Fin n ↦ q.2.val) hk
        dsimp only [dn, axisDiff1] at h1 h2 ⊢
        omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hup_inj,
    Finset.card_image_of_injective _ hdn_inj,
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Number of 1D index pairs `(a, b) : Fin n × Fin n` with `axisDiff1 n (a, b) ≤ 1`. -/
theorem card_axisDiff1_le_one (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p ≤ 1)).card = 3 * n - 2 := by
  have hpart : Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p ≤ 1) =
      Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p = 0) ∪
        Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p = 1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p = 0))
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ axisDiff1 n p = 1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp_all
  rw [hpart, Finset.card_union_of_disjoint hdisj, card_axisDiff1_eq_zero, card_axisDiff1_eq_one]
  omega

private lemma pow_two_pos (l : ℕ) : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)

/-- Equivalence splitting a pair of 3D octree coordinates `(i, j)` into its three 1D coordinate
pairs along axes `0`, `1`, and `2`. -/
def octreePairAxisEquiv (l : ℕ) :
    OctreeCoord l × OctreeCoord l ≃
      (Fin (2 ^ l) × Fin (2 ^ l)) × (Fin (2 ^ l) × Fin (2 ^ l)) ×
        (Fin (2 ^ l) × Fin (2 ^ l)) where
  toFun p := ((p.1 0, p.2 0), (p.1 1, p.2 1), (p.1 2, p.2 2))
  invFun q := (fun d ↦ match d with | 0 => q.1.1 | 1 => q.2.1.1 | 2 => q.2.2.1,
    fun d ↦ match d with | 0 => q.1.2 | 1 => q.2.1.2 | 2 => q.2.2.2)
  left_inv p := by ext d <;> fin_cases d <;> rfl
  right_inv q := rfl

/-- Evaluation of `octreePairAxisEquiv`. -/
@[simp, grind =]
theorem octreePairAxisEquiv_apply (l : ℕ) (p : OctreeCoord l × OctreeCoord l) :
    octreePairAxisEquiv l p = ((p.1 0, p.2 0), (p.1 1, p.2 1), (p.1 2, p.2 2)) := rfl

/-- Cardinality of a triple Cartesian product expressed as a filter on `α × α × α`. -/
theorem card_prod_three {α : Type*} [Fintype α] [DecidableEq α] (S0 S1 S2 : Finset α) :
    (Finset.univ.filter (fun q : α × α × α ↦ q.1 ∈ S0 ∧ q.2.1 ∈ S1 ∧ q.2.2 ∈ S2)).card =
      S0.card * S1.card * S2.card := by
  have heq : Finset.univ.filter (fun q : α × α × α ↦ q.1 ∈ S0 ∧ q.2.1 ∈ S1 ∧ q.2.2 ∈ S2) =
      S0 ×ˢ (S1 ×ˢ S2) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [heq, Finset.card_product, Finset.card_product]
  ring

/-- Transfers the cardinality of a filtered finite type across an equivalence `e : α ≃ β`. -/
theorem card_equiv_filter {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a ↔ Q (e a)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun a _ ↦ e a) ?_ (fun _ _ _ _ h1 ↦ e.injective h1) ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (h a).mp ha
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h (e.symm b)).mpr (by simpa using hb)

/-- Cardinality of the symmetric 3-axis union `(A × B × B) ∪ (B × A × B) ∪ (B × B × A)` for
disjoint subsets `A` and `B`. -/
theorem card_axisPerm3_union {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α)
    (hdisj : Disjoint A B) :
    (Finset.univ.filter (fun q : α × α × α ↦
      (q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2 ∈ B) ∨
      (q.1 ∈ B ∧ q.2.1 ∈ A ∧ q.2.2 ∈ B) ∨
      (q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2 ∈ A))).card = 3 * A.card * B.card ^ 2 := by
  let A0 := Finset.univ.filter (fun q : α × α × α ↦ q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2 ∈ B)
  let A1 := Finset.univ.filter (fun q : α × α × α ↦ q.1 ∈ B ∧ q.2.1 ∈ A ∧ q.2.2 ∈ B)
  let A2 := Finset.univ.filter (fun q : α × α × α ↦ q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2 ∈ A)
  have hd01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro q h0 h1
    simp only [A0, A1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact Finset.disjoint_left.mp hdisj h0.1 h1.1
  have hd02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]; intro q h0 h2
    simp only [A0, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h2
    exact Finset.disjoint_left.mp hdisj h0.1 h2.1
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.mp hdisj h1.2.1 h2.2.1
  have hun : Finset.univ.filter (fun q : α × α × α ↦
      (q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2 ∈ B) ∨
      (q.1 ∈ B ∧ q.2.1 ∈ A ∧ q.2.2 ∈ B) ∨
      (q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2 ∈ A)) = A0 ∪ (A1 ∪ A2) := by
    ext q; simp only [A0, A1, A2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
    Finset.card_union_of_disjoint hd12]
  dsimp only [A0, A1, A2]
  rw [card_prod_three, card_prod_three, card_prod_three]
  ring

/-! ### 2. Parent-child monotonicity laws -/

private lemma coordAbsDiff_parent_le {l : ℕ} (a b : OctreeCoord (l + 1)) (d : Fin 3) :
    coordAbsDiff (parentCoord a) (parentCoord b) d ≤ coordAbsDiff a b d := by
  rw [coordAbsDiff_def, coordAbsDiff_def]
  simp only [parentCoord_apply]
  omega

private lemma coordLinfDist_parent_le {l : ℕ} (a b : OctreeCoord (l + 1)) :
    coordLinfDist (parentCoord a) (parentCoord b) ≤ coordLinfDist a b := by
  rw [coordLinfDist_le_iff]
  intro d
  exact (coordAbsDiff_parent_le a b d).trans (Finset.le_sup (Finset.mem_univ d))

private lemma coordL1Dist_parent_le {l : ℕ} (a b : OctreeCoord (l + 1)) :
    coordL1Dist (parentCoord a) (parentCoord b) ≤ coordL1Dist a b :=
  Finset.sum_le_sum fun d _ ↦ coordAbsDiff_parent_le a b d

/-- Parent-child monotonicity for HODLR(EV): self and face-sharing pairs inherit `.self` or
`.face` on parents. -/
theorem classify_parent_ev {l : ℕ} {a b : OctreeCoord (l + 1)}
    (h : classify a b = .self ∨ classify a b = .face) :
    classify (parentCoord a) (parentCoord b) = .self ∨
      classify (parentCoord a) (parentCoord b) = .face := by
  have h1 : coordLinfDist a b ≤ 1 := by
    rcases h with hs | hf
    · rw [(classify_eq_self_iff a b).mp hs, coordLinfDist_self]; omega
    · rw [(classify_eq_face_iff a b).mp hf |>.1]
  have h2 : coordL1Dist a b ≤ 1 := by
    rcases h with hs | hf
    · rw [(classify_eq_self_iff a b).mp hs, coordL1Dist_self]; omega
    · rw [(classify_eq_face_iff a b).mp hf |>.2]
  have hp1 : coordLinfDist (parentCoord a) (parentCoord b) ≤ 1 :=
    (coordLinfDist_parent_le a b).trans h1
  have hp2 : coordL1Dist (parentCoord a) (parentCoord b) ≤ 1 :=
    (coordL1Dist_parent_le a b).trans h2
  rcases Nat.eq_zero_or_pos (coordLinfDist (parentCoord a) (parentCoord b)) with hz | hpos
  · left; rwa [classify_eq_self_iff, ← coordLinfDist_eq_zero_iff]
  · have hlinf1 : coordLinfDist (parentCoord a) (parentCoord b) = 1 := by omega
    have hl1_pos := (coordL1Dist_bounds_of_linf_eq_one hlinf1).1
    right; exact (classify_eq_face_iff _ _).mpr ⟨hlinf1, by omega⟩

/-- Parent-child monotonicity for HODLR3D: self, face-, and edge-sharing pairs inherit `.self`,
`.face`, or `.edge` on parents. -/
theorem classify_parent_h3d {l : ℕ} {a b : OctreeCoord (l + 1)}
    (h : classify a b = .self ∨ classify a b = .face ∨ classify a b = .edge) :
    classify (parentCoord a) (parentCoord b) = .self ∨
      classify (parentCoord a) (parentCoord b) = .face ∨
      classify (parentCoord a) (parentCoord b) = .edge := by
  have h1 : coordLinfDist a b ≤ 1 := by
    rcases h with hs | hf | he
    · rw [(classify_eq_self_iff a b).mp hs, coordLinfDist_self]; omega
    · rw [(classify_eq_face_iff a b).mp hf |>.1]
    · rw [(classify_eq_edge_iff a b).mp he |>.1]
  have h2 : coordL1Dist a b ≤ 2 := by
    rcases h with hs | hf | he
    · rw [(classify_eq_self_iff a b).mp hs, coordL1Dist_self]; omega
    · rw [(classify_eq_face_iff a b).mp hf |>.2]; omega
    · rw [(classify_eq_edge_iff a b).mp he |>.2]
  have hp1 : coordLinfDist (parentCoord a) (parentCoord b) ≤ 1 :=
    (coordLinfDist_parent_le a b).trans h1
  have hp2 : coordL1Dist (parentCoord a) (parentCoord b) ≤ 2 :=
    (coordL1Dist_parent_le a b).trans h2
  rcases Nat.eq_zero_or_pos (coordLinfDist (parentCoord a) (parentCoord b)) with hz | hpos
  · left; rwa [classify_eq_self_iff, ← coordLinfDist_eq_zero_iff]
  · have hlinf1 : coordLinfDist (parentCoord a) (parentCoord b) = 1 := by omega
    have hl1_pos := (coordL1Dist_bounds_of_linf_eq_one hlinf1).1
    rcases Nat.lt_trichotomy (coordL1Dist (parentCoord a) (parentCoord b)) 2 with hl | heq | hg
    · right; left; exact (classify_eq_face_iff _ _).mpr ⟨hlinf1, by omega⟩
    · right; right; exact (classify_eq_edge_iff _ _).mpr ⟨hlinf1, heq⟩
    · omega

/-- Parent-child monotonicity for $\mathcal{H}$-matrix: non-well-separated pairs have
non-well-separated parents. -/
theorem classify_parent_near {l : ℕ} {a b : OctreeCoord (l + 1)}
    (h : classify a b ≠ .wellSeparated) :
    classify (parentCoord a) (parentCoord b) ≠ .wellSeparated := by
  rw [ne_eq, classify_eq_wellSeparated_iff, ← coordLinfDist_ge_two_iff] at h ⊢
  have hp := coordLinfDist_parent_le a b
  omega

/-! ### 3. Exact level-`l` pair counts -/

/-- Set of ordered level-`l` self-interaction pairs `(i, i)`. -/
def pairSetSelf (l : ℕ) : Finset (OctreeCoord l × OctreeCoord l) :=
  Finset.univ.filter (fun p ↦ classify p.1 p.2 = .self)

/-- Set of ordered level-`l` face-sharing neighbor pairs `(i, j)`. -/
def pairSetFace (l : ℕ) : Finset (OctreeCoord l × OctreeCoord l) :=
  Finset.univ.filter (fun p ↦ classify p.1 p.2 = .face)

/-- Set of ordered level-`l` edge-sharing neighbor pairs `(i, j)`. -/
def pairSetEdge (l : ℕ) : Finset (OctreeCoord l × OctreeCoord l) :=
  Finset.univ.filter (fun p ↦ classify p.1 p.2 = .edge)

/-- Set of ordered level-`l` vertex-sharing neighbor pairs `(i, j)`. -/
def pairSetVertex (l : ℕ) : Finset (OctreeCoord l × OctreeCoord l) :=
  Finset.univ.filter (fun p ↦ classify p.1 p.2 = .vertex)

/-- Set of ordered level-`l` pairs `(i, j)` that share at least a vertex (not well-separated). -/
def pairSetNear (l : ℕ) : Finset (OctreeCoord l × OctreeCoord l) :=
  Finset.univ.filter (fun p ↦ classify p.1 p.2 ≠ .wellSeparated)

/-- Set of ordered level-`l` well-separated pairs `(i, j)`. -/
def pairSetWellSep (l : ℕ) : Finset (OctreeCoord l × OctreeCoord l) :=
  Finset.univ.filter (fun p ↦ classify p.1 p.2 = .wellSeparated)

@[simp, grind =]
theorem mem_pairSetSelf {l : ℕ} {p : OctreeCoord l × OctreeCoord l} :
    p ∈ pairSetSelf l ↔ p.1 = p.2 := by
  simp [pairSetSelf]

@[simp, grind =]
theorem mem_pairSetFace {l : ℕ} {p : OctreeCoord l × OctreeCoord l} :
    p ∈ pairSetFace l ↔ classify p.1 p.2 = .face := by
  simp only [pairSetFace, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_pairSetEdge {l : ℕ} {p : OctreeCoord l × OctreeCoord l} :
    p ∈ pairSetEdge l ↔ classify p.1 p.2 = .edge := by
  simp only [pairSetEdge, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_pairSetVertex {l : ℕ} {p : OctreeCoord l × OctreeCoord l} :
    p ∈ pairSetVertex l ↔ classify p.1 p.2 = .vertex := by
  simp only [pairSetVertex, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_pairSetNear {l : ℕ} {p : OctreeCoord l × OctreeCoord l} :
    p ∈ pairSetNear l ↔ classify p.1 p.2 ≠ .wellSeparated := by
  simp only [pairSetNear, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_pairSetWellSep {l : ℕ} {p : OctreeCoord l × OctreeCoord l} :
    p ∈ pairSetWellSep l ↔ classify p.1 p.2 = .wellSeparated := by
  simp only [pairSetWellSep, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma int_cast_two_pow_sub_one (l : ℕ) :
    ((2 ^ l - 1 : ℕ) : ℤ) = (2 : ℤ) ^ l - 1 := by
  have hp : 1 ≤ 2 ^ l := pow_two_pos l
  rw [Nat.cast_sub hp]
  push_cast
  rfl

private lemma int_four_pow_eq (l : ℕ) :
    (4 : ℤ) ^ l = (2 : ℤ) ^ l * (2 : ℤ) ^ l := by
  rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]

private lemma int_eight_pow_eq (l : ℕ) :
    (8 : ℤ) ^ l = (2 : ℤ) ^ l * (2 : ℤ) ^ l * (2 : ℤ) ^ l := by
  rw [show (8 : ℤ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]

/-- Number of level-`l` self-interaction pairs: $8^l$. -/
theorem card_pairSetSelf (l : ℕ) : (pairSetSelf l).card = 8 ^ l := by
  have hflt : pairSetSelf l = Finset.univ.image (fun i : OctreeCoord l ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [mem_pairSetSelf, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨c, hc1, hc2⟩ ↦ hc1 ▸ hc2 ▸ rfl⟩
  rw [hflt, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ,
    card_octreeCoord]

/-- Number of level-`l` face-sharing pairs (integer form): $6 \cdot 8^l - 6 \cdot 4^l$. -/
theorem card_pairSetFace_int (l : ℕ) :
    ((pairSetFace l).card : ℤ) = 6 * (8 : ℤ) ^ l - 6 * (4 : ℤ) ^ l := by
  let S0 := Finset.univ.filter (fun p : Fin (2 ^ l) × Fin (2 ^ l) ↦ axisDiff1 (2 ^ l) p = 0)
  let S1 := Finset.univ.filter (fun p : Fin (2 ^ l) × Fin (2 ^ l) ↦ axisDiff1 (2 ^ l) p = 1)
  have h0 : S0.card = 2 ^ l := card_axisDiff1_eq_zero _
  have h1 : S1.card = 2 * (2 ^ l - 1) := card_axisDiff1_eq_one _
  have hSdisj : Disjoint S1 S0 := by
    rw [Finset.disjoint_left]; intro p hp1 hp0
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp0
    omega
  have hcard : (pairSetFace l).card =
      (Finset.univ.filter (fun q : (Fin (2 ^ l) × Fin (2 ^ l)) ×
          (Fin (2 ^ l) × Fin (2 ^ l)) × (Fin (2 ^ l) × Fin (2 ^ l)) ↦
        (q.1 ∈ S1 ∧ q.2.1 ∈ S0 ∧ q.2.2 ∈ S0) ∨
        (q.1 ∈ S0 ∧ q.2.1 ∈ S1 ∧ q.2.2 ∈ S0) ∨
        (q.1 ∈ S0 ∧ q.2.1 ∈ S0 ∧ q.2.2 ∈ S1))).card := by
    refine card_equiv_filter (octreePairAxisEquiv l) _ _ fun ⟨i, j⟩ ↦ ?_
    rw [classify_eq_face_iff_existsUnique]
    dsimp only [S0, S1]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, octreePairAxisEquiv_apply]
    have h0_iff : ∀ d : Fin 3, axisDiff1 (2 ^ l) (i d, j d) = 0 ↔ i d = j d := fun d ↦ by
      rw [axisDiff1_def, ← coordAbsDiff_def, coordAbsDiff_eq_zero_iff]
    have h1_iff : ∀ d : Fin 3, axisDiff1 (2 ^ l) (i d, j d) = 1 ↔ coordAbsDiff i j d = 1 :=
      fun d ↦ by rw [axisDiff1_def, coordAbsDiff_def]
    simp only [h0_iff, h1_iff]
    constructor
    · rintro ⟨d₀, ⟨hd₀, hother⟩, _⟩
      fin_cases d₀
      · left; exact ⟨hd₀, hother 1 (by decide), hother 2 (by decide)⟩
      · right; left; exact ⟨hother 0 (by decide), hd₀, hother 2 (by decide)⟩
      · right; right; exact ⟨hother 0 (by decide), hother 1 (by decide), hd₀⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · refine ⟨0, ⟨h0, fun d hd ↦ by fin_cases d <;> simp_all⟩, fun d ⟨hd1, _⟩ ↦ ?_⟩
        have h1' := (coordAbsDiff_eq_zero_iff i j 1).mpr h1
        have h2' := (coordAbsDiff_eq_zero_iff i j 2).mpr h2
        fin_cases d <;> simp_all
      · refine ⟨1, ⟨h1, fun d hd ↦ by fin_cases d <;> simp_all⟩, fun d ⟨hd1, _⟩ ↦ ?_⟩
        have h0' := (coordAbsDiff_eq_zero_iff i j 0).mpr h0
        have h2' := (coordAbsDiff_eq_zero_iff i j 2).mpr h2
        fin_cases d <;> simp_all
      · refine ⟨2, ⟨h2, fun d hd ↦ by fin_cases d <;> simp_all⟩, fun d ⟨hd1, _⟩ ↦ ?_⟩
        have h0' := (coordAbsDiff_eq_zero_iff i j 0).mpr h0
        have h1' := (coordAbsDiff_eq_zero_iff i j 1).mpr h1
        fin_cases d <;> simp_all
  rw [hcard, card_axisPerm3_union S1 S0 hSdisj, h0, h1]
  push_cast
  rw [int_cast_two_pow_sub_one, int_four_pow_eq, int_eight_pow_eq]
  ring

/-- Number of level-`l` edge-sharing pairs (integer form):
$12 \cdot 8^l - 24 \cdot 4^l + 12 \cdot 2^l$. -/
theorem card_pairSetEdge_int (l : ℕ) :
    ((pairSetEdge l).card : ℤ) = 12 * (8 : ℤ) ^ l - 24 * (4 : ℤ) ^ l + 12 * (2 : ℤ) ^ l := by
  let S0 := Finset.univ.filter (fun p : Fin (2 ^ l) × Fin (2 ^ l) ↦ axisDiff1 (2 ^ l) p = 0)
  let S1 := Finset.univ.filter (fun p : Fin (2 ^ l) × Fin (2 ^ l) ↦ axisDiff1 (2 ^ l) p = 1)
  have h0 : S0.card = 2 ^ l := card_axisDiff1_eq_zero _
  have h1 : S1.card = 2 * (2 ^ l - 1) := card_axisDiff1_eq_one _
  have hSdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro p hp0 hp1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp0 hp1
    omega
  have hcard : (pairSetEdge l).card =
      (Finset.univ.filter (fun q : (Fin (2 ^ l) × Fin (2 ^ l)) ×
          (Fin (2 ^ l) × Fin (2 ^ l)) × (Fin (2 ^ l) × Fin (2 ^ l)) ↦
        (q.1 ∈ S0 ∧ q.2.1 ∈ S1 ∧ q.2.2 ∈ S1) ∨
        (q.1 ∈ S1 ∧ q.2.1 ∈ S0 ∧ q.2.2 ∈ S1) ∨
        (q.1 ∈ S1 ∧ q.2.1 ∈ S1 ∧ q.2.2 ∈ S0))).card := by
    refine card_equiv_filter (octreePairAxisEquiv l) _ _ fun ⟨i, j⟩ ↦ ?_
    rw [classify_eq_edge_iff_existsUnique]
    dsimp only [S0, S1]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, octreePairAxisEquiv_apply]
    have h0_iff : ∀ d : Fin 3, axisDiff1 (2 ^ l) (i d, j d) = 0 ↔ i d = j d := fun d ↦ by
      rw [axisDiff1_def, ← coordAbsDiff_def, coordAbsDiff_eq_zero_iff]
    have h1_iff : ∀ d : Fin 3, axisDiff1 (2 ^ l) (i d, j d) = 1 ↔ coordAbsDiff i j d = 1 :=
      fun d ↦ by rw [axisDiff1_def, coordAbsDiff_def]
    simp only [h0_iff, h1_iff]
    constructor
    · rintro ⟨d₀, ⟨hd₀, hother⟩, _⟩
      fin_cases d₀
      · left; exact ⟨hd₀, hother 1 (by decide), hother 2 (by decide)⟩
      · right; left; exact ⟨hother 0 (by decide), hd₀, hother 2 (by decide)⟩
      · right; right; exact ⟨hother 0 (by decide), hother 1 (by decide), hd₀⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · refine ⟨0, ⟨h0, fun d hd ↦ by fin_cases d <;> simp_all⟩, fun d ⟨hd0, _⟩ ↦ ?_⟩
        have h0' := (coordAbsDiff_eq_zero_iff i j 0).mpr h0
        fin_cases d <;> simp_all
      · refine ⟨1, ⟨h1, fun d hd ↦ by fin_cases d <;> simp_all⟩, fun d ⟨hd0, _⟩ ↦ ?_⟩
        have h1' := (coordAbsDiff_eq_zero_iff i j 1).mpr h1
        fin_cases d <;> simp_all
      · refine ⟨2, ⟨h2, fun d hd ↦ by fin_cases d <;> simp_all⟩, fun d ⟨hd0, _⟩ ↦ ?_⟩
        have h2' := (coordAbsDiff_eq_zero_iff i j 2).mpr h2
        fin_cases d <;> simp_all
  rw [hcard, card_axisPerm3_union S0 S1 hSdisj, h0, h1]
  push_cast
  rw [int_cast_two_pow_sub_one, int_four_pow_eq, int_eight_pow_eq]
  ring

/-- Number of level-`l` vertex-sharing pairs (integer form):
$8 \cdot 8^l - 24 \cdot 4^l + 24 \cdot 2^l - 8$. -/
theorem card_pairSetVertex_int (l : ℕ) :
    ((pairSetVertex l).card : ℤ) =
      8 * (8 : ℤ) ^ l - 24 * (4 : ℤ) ^ l + 24 * (2 : ℤ) ^ l - 8 := by
  let S1 := Finset.univ.filter (fun p : Fin (2 ^ l) × Fin (2 ^ l) ↦ axisDiff1 (2 ^ l) p = 1)
  have h1 : S1.card = 2 * (2 ^ l - 1) := card_axisDiff1_eq_one _
  have hcard : (pairSetVertex l).card =
      (Finset.univ.filter (fun q : (Fin (2 ^ l) × Fin (2 ^ l)) ×
          (Fin (2 ^ l) × Fin (2 ^ l)) × (Fin (2 ^ l) × Fin (2 ^ l)) ↦
        q.1 ∈ S1 ∧ q.2.1 ∈ S1 ∧ q.2.2 ∈ S1)).card := by
    refine card_equiv_filter (octreePairAxisEquiv l) _ _ fun ⟨i, j⟩ ↦ ?_
    rw [classify_eq_vertex_iff_forall]
    dsimp only [S1]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, octreePairAxisEquiv_apply]
    have h1_iff : ∀ d : Fin 3, axisDiff1 (2 ^ l) (i d, j d) = 1 ↔ coordAbsDiff i j d = 1 :=
      fun d ↦ by rw [axisDiff1_def, coordAbsDiff_def]
    simp only [h1_iff]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ d ↦ by fin_cases d <;> simp_all⟩
  rw [hcard, card_prod_three, h1]
  push_cast
  rw [int_cast_two_pow_sub_one, int_four_pow_eq, int_eight_pow_eq]
  ring

/-- Number of level-`l` non-well-separated pairs (integer form):
$27 \cdot 8^l - 54 \cdot 4^l + 36 \cdot 2^l - 8$. -/
theorem card_pairSetNear_int (l : ℕ) :
    ((pairSetNear l).card : ℤ) =
      27 * (8 : ℤ) ^ l - 54 * (4 : ℤ) ^ l + 36 * (2 : ℤ) ^ l - 8 := by
  let Sle := Finset.univ.filter (fun p : Fin (2 ^ l) × Fin (2 ^ l) ↦ axisDiff1 (2 ^ l) p ≤ 1)
  have hle : Sle.card = 3 * 2 ^ l - 2 := card_axisDiff1_le_one _ (pow_two_pos l)
  have hcard : (pairSetNear l).card =
      (Finset.univ.filter (fun q : (Fin (2 ^ l) × Fin (2 ^ l)) ×
          (Fin (2 ^ l) × Fin (2 ^ l)) × (Fin (2 ^ l) × Fin (2 ^ l)) ↦
        q.1 ∈ Sle ∧ q.2.1 ∈ Sle ∧ q.2.2 ∈ Sle)).card := by
    refine card_equiv_filter (octreePairAxisEquiv l) _ _ fun ⟨i, j⟩ ↦ ?_
    rw [ne_eq, classify_eq_wellSeparated_iff, isWellSeparated_iff]
    push Not
    dsimp only [Sle]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, octreePairAxisEquiv_apply]
    have hle_iff : ∀ d : Fin 3,
        axisDiff1 (2 ^ l) (i d, j d) ≤ 1 ↔ Int.natAbs ((i d : ℤ) - (j d : ℤ)) < 2 := fun d ↦ by
      rw [axisDiff1_def]; dsimp only; omega
    simp only [hle_iff]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ d ↦ by fin_cases d <;> simp_all⟩
  rw [hcard, card_prod_three, hle]
  have hp : 2 ≤ 3 * 2 ^ l := by have := pow_two_pos l; omega
  have hz : ((3 * 2 ^ l - 2 : ℕ) : ℤ) = 3 * (2 : ℤ) ^ l - 2 := by
    rw [Nat.cast_sub hp]; push_cast; rfl
  push_cast
  rw [hz, int_four_pow_eq, int_eight_pow_eq]
  ring

/-- Number of level-`l` well-separated pairs (integer form):
$64^l - (27 \cdot 8^l - 54 \cdot 4^l + 36 \cdot 2^l - 8)$. -/
theorem card_pairSetWellSep_int (l : ℕ) :
    ((pairSetWellSep l).card : ℤ) =
      (64 : ℤ) ^ l - (27 * (8 : ℤ) ^ l - 54 * (4 : ℤ) ^ l + 36 * (2 : ℤ) ^ l - 8) := by
  have hun : pairSetNear l ∪ pairSetWellSep l = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_pairSetNear, mem_pairSetWellSep, Finset.mem_univ, iff_true]
    exact ne_or_eq (classify p.1 p.2) .wellSeparated
  have hdisj : Disjoint (pairSetNear l) (pairSetWellSep l) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rw [mem_pairSetNear] at hp1
    rw [mem_pairSetWellSep] at hp2
    exact hp1 hp2
  have hsum : (pairSetNear l).card + (pairSetWellSep l).card = 64 ^ l := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_prod,
      card_octreeCoord]
    rw [show (64 : ℕ) = 8 * 8 by norm_num, mul_pow]
  have hnear := card_pairSetNear_int l
  have hsum_z : ((pairSetNear l).card : ℤ) + ((pairSetWellSep l).card : ℤ) = (64 : ℤ) ^ l := by
    exact_mod_cast hsum
  omega

/-! ### 4. Leaf dense block counts (`\label{tab:dense3d}`) -/

/-- Leaf dense interaction pairs for HODLR(EVF) at depth `L`. -/
def densePairsEVF (L : ℕ) : Finset (OctreeCoord L × OctreeCoord L) :=
  pairSetSelf L

/-- Leaf dense interaction pairs for HODLR(EV) at depth `L`. -/
def densePairsEV (L : ℕ) : Finset (OctreeCoord L × OctreeCoord L) :=
  Finset.univ.filter (fun p ↦ p.1 = p.2 ∨ p.2 ∈ finsetF p.1)

/-- Leaf dense interaction pairs for HODLR3D at depth `L`. -/
def densePairsHODLR3D (L : ℕ) : Finset (OctreeCoord L × OctreeCoord L) :=
  Finset.univ.filter (fun p ↦ p.1 = p.2 ∨ p.2 ∈ finsetE p.1 ∨ p.2 ∈ finsetF p.1)

/-- Leaf dense interaction pairs for $\mathcal{H}$-matrix ($\eta = \sqrt{3}$) at depth `L`. -/
def densePairsHMat (L : ℕ) : Finset (OctreeCoord L × OctreeCoord L) :=
  pairSetNear L

@[simp, grind =]
theorem mem_densePairsEVF {L : ℕ} {p : OctreeCoord L × OctreeCoord L} :
    p ∈ densePairsEVF L ↔ p.1 = p.2 :=
  mem_pairSetSelf

@[simp, grind =]
theorem mem_densePairsEV {L : ℕ} {p : OctreeCoord L × OctreeCoord L} :
    p ∈ densePairsEV L ↔ p.1 = p.2 ∨ p.2 ∈ finsetF p.1 := by
  simp only [densePairsEV, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_densePairsHODLR3D {L : ℕ} {p : OctreeCoord L × OctreeCoord L} :
    p ∈ densePairsHODLR3D L ↔ p.1 = p.2 ∨ p.2 ∈ finsetE p.1 ∨ p.2 ∈ finsetF p.1 := by
  simp only [densePairsHODLR3D, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_densePairsHMat {L : ℕ} {p : OctreeCoord L × OctreeCoord L} :
    p ∈ densePairsHMat L ↔ classify p.1 p.2 ≠ .wellSeparated :=
  mem_pairSetNear

/-- Exact leaf dense block count for HODLR(EVF): $8^L$. -/
theorem card_densePairsEVF (L : ℕ) : (densePairsEVF L).card = 8 ^ L :=
  card_pairSetSelf L

private lemma disjoint_pairSetSelf_face (L : ℕ) : Disjoint (pairSetSelf L) (pairSetFace L) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  rw [mem_pairSetSelf] at h1
  rw [mem_pairSetFace, h1, classify_self] at h2
  cases h2

private lemma disjoint_pairSetSelf_edge (L : ℕ) : Disjoint (pairSetSelf L) (pairSetEdge L) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  rw [mem_pairSetSelf] at h1
  rw [mem_pairSetEdge, h1, classify_self] at h2
  cases h2

private lemma disjoint_pairSetFace_edge (L : ℕ) : Disjoint (pairSetFace L) (pairSetEdge L) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  rw [mem_pairSetFace] at h1
  rw [mem_pairSetEdge, h1] at h2
  cases h2

/-- Exact leaf dense block count for HODLR(EV) (integer form): $7 \cdot 8^L - 6 \cdot 4^L$. -/
theorem card_densePairsEV_int (L : ℕ) :
    ((densePairsEV L).card : ℤ) = 7 * (8 : ℤ) ^ L - 6 * (4 : ℤ) ^ L := by
  have hun : densePairsEV L = pairSetSelf L ∪ pairSetFace L := by
    ext p; simp [mem_densePairsEV, mem_pairSetSelf, mem_pairSetFace, mem_finsetF]
  rw [hun, Finset.card_union_of_disjoint (disjoint_pairSetSelf_face L)]
  push_cast
  rw [card_pairSetSelf, card_pairSetFace_int]
  push_cast
  ring

/-- Exact leaf dense block count for HODLR3D (integer form):
$19 \cdot 8^L - 30 \cdot 4^L + 12 \cdot 2^L$. -/
theorem card_densePairsHODLR3D_int (L : ℕ) :
    ((densePairsHODLR3D L).card : ℤ) =
      19 * (8 : ℤ) ^ L - 30 * (4 : ℤ) ^ L + 12 * (2 : ℤ) ^ L := by
  have hun : densePairsHODLR3D L = pairSetSelf L ∪ (pairSetEdge L ∪ pairSetFace L) := by
    ext p
    simp [mem_densePairsHODLR3D, mem_pairSetSelf, mem_pairSetEdge, mem_pairSetFace,
      mem_finsetE, mem_finsetF]
  have hd : Disjoint (pairSetSelf L) (pairSetEdge L ∪ pairSetFace L) :=
    Finset.disjoint_union_right.mpr ⟨disjoint_pairSetSelf_edge L, disjoint_pairSetSelf_face L⟩
  rw [hun, Finset.card_union_of_disjoint hd,
    Finset.card_union_of_disjoint (disjoint_pairSetFace_edge L).symm]
  push_cast
  rw [card_pairSetSelf, card_pairSetEdge_int, card_pairSetFace_int]
  push_cast
  ring

/-- Exact leaf dense block count for $\mathcal{H}$-matrix ($\eta = \sqrt{3}$) (integer form):
$27 \cdot 8^L - 54 \cdot 4^L + 36 \cdot 2^L - 8 = (3 \cdot 2^L - 2)^3$. -/
theorem card_densePairsHMat_int (L : ℕ) :
    ((densePairsHMat L).card : ℤ) =
      27 * (8 : ℤ) ^ L - 54 * (4 : ℤ) ^ L + 36 * (2 : ℤ) ^ L - 8 :=
  card_pairSetNear_int L

/-! ### 5. Parent-child fiber identities -/

/-- Exact level-`(l + 1)` interaction-list count in terms of level-`l` and level-`(l + 1)` kept
pairs for any hereditary near-interaction predicate `keep`. -/
theorem card_parent_child_fiber {l : ℕ}
    (keep : ∀ {k : ℕ}, OctreeCoord k → OctreeCoord k → Prop)
    [∀ k, DecidableRel (@keep k)]
    (ilist : ∀ {k : ℕ}, OctreeCoord (k + 1) → Finset (OctreeCoord (k + 1)))
    (hdown : ∀ {k : ℕ} (a b : OctreeCoord (k + 1)),
      keep a b → keep (parentCoord a) (parentCoord b))
    (hiff : ∀ {k : ℕ} (a b : OctreeCoord (k + 1)),
      b ∈ ilist a ↔ keep (parentCoord a) (parentCoord b) ∧ ¬ keep a b) :
    ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
        p.2 ∈ ilist p.1)).card : ℤ) =
      64 * ((Finset.univ.filter (fun q : OctreeCoord l × OctreeCoord l ↦ keep q.1 q.2)).card : ℤ) -
        ((Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
          keep p.1 p.2)).card : ℤ) := by
  let Pset := Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
    keep (parentCoord p.1) (parentCoord p.2))
  let Knext := Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
    keep p.1 p.2)
  let Iset := Finset.univ.filter (fun p : OctreeCoord (l + 1) × OctreeCoord (l + 1) ↦
    p.2 ∈ ilist p.1)
  have hun : Iset ∪ Knext = Pset := by
    ext ⟨a, b⟩
    simp only [Iset, Knext, Pset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      hiff]
    constructor
    · rintro (⟨hp, _⟩ | hk)
      · exact hp
      · exact hdown a b hk
    · intro hp; by_cases hk : keep a b <;> [exact Or.inr hk; exact Or.inl ⟨hp, hk⟩]
  have hdisj : Disjoint Iset Knext := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ hi hk
    simp only [Iset, Knext, Finset.mem_filter, Finset.mem_univ, true_and, hiff] at hi hk
    exact hi.2 hk
  have hPset : Pset.card = 64 *
      (Finset.univ.filter (fun q : OctreeCoord l × OctreeCoord l ↦ keep q.1 q.2)).card := by
    let Kprev := Finset.univ.filter (fun q : OctreeCoord l × OctreeCoord l ↦ keep q.1 q.2)
    let e : (Kprev × (Fin 3 → Fin 2) × (Fin 3 → Fin 2)) ≃ Pset :=
      { toFun := fun ⟨⟨q, hq⟩, o1, o2⟩ ↦
          ⟨(childCoord q.1 o1, childCoord q.2 o2), by
            simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, parentCoord_childCoord]
            exact (Finset.mem_filter.mp hq).2⟩
        invFun := fun ⟨p, hp⟩ ↦
          ⟨⟨(parentCoord p.1, parentCoord p.2), by
              simp only [Kprev, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (Finset.mem_filter.mp hp).2⟩,
            fun d ↦ ⟨(p.1 d).val % 2, Nat.mod_lt _ (by decide)⟩,
            fun d ↦ ⟨(p.2 d).val % 2, Nat.mod_lt _ (by decide)⟩⟩
        left_inv := by
          rintro ⟨⟨⟨q1, q2⟩, hq⟩, o1, o2⟩
          ext d
          · simp
          · simp
          · have hlt := (o1 d).isLt; simp [childCoord_apply]; omega
          · have hlt := (o2 d).isLt; simp [childCoord_apply]; omega
        right_inv := by
          rintro ⟨⟨a, b⟩, hp⟩
          ext d
          · simp only [childCoord_apply, parentCoord_apply]; exact Nat.div_add_mod (a d).val 2
          · simp only [childCoord_apply, parentCoord_apply]; exact Nat.div_add_mod (b d).val 2 }
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ] at hcard
    rw [← hcard]
    norm_num [Kprev]
    ring
  have hsum : Iset.card + Knext.card = Pset.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  rw [hPset] at hsum
  have hsum_z : (Iset.card : ℤ) + (Knext.card : ℤ) =
      64 * ((Finset.univ.filter (fun q : OctreeCoord l × OctreeCoord l ↦ keep q.1 q.2)).card : ℤ) :=
    by exact_mod_cast hsum
  dsimp only [Iset, Knext] at hsum_z
  omega

private def div2Fin {l : ℕ} (x : Fin (2 ^ (l + 1))) : Fin (2 ^ l) :=
  ⟨x.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (pow_succ' 2 l))⟩

/-- Number of 1D pairs at level `l + 1` with parent difference `1` and child difference `1`. -/
theorem card_1d_parent_one_child_one (l : ℕ) :
    (Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
      axisDiff1 (2 ^ l)
        (⟨p.1.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (pow_succ' 2 l))⟩,
         ⟨p.2.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (pow_succ' 2 l))⟩) = 1 ∧
      axisDiff1 (2 ^ (l + 1)) p = 1)).card = 2 * (2 ^ l - 1) := by
  let S := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l) (div2Fin p.1, div2Fin p.2) = 1 ∧ axisDiff1 (2 ^ (l + 1)) p = 1)
  change S.card = 2 * (2 ^ l - 1)
  let up : Fin (2 ^ l - 1) → Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) := fun k ↦
    (⟨2 * k.val + 1, by rw [pow_succ']; omega⟩, ⟨2 * k.val + 2, by rw [pow_succ']; omega⟩)
  let dn : Fin (2 ^ l - 1) → Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) := fun k ↦
    (⟨2 * k.val + 2, by rw [pow_succ']; omega⟩, ⟨2 * k.val + 1, by rw [pow_succ']; omega⟩)
  have hup_inj : Function.Injective up := fun a b h ↦ by
    ext; have := congrArg (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ p.1.val) h
    dsimp only [up] at this; omega
  have hdn_inj : Function.Injective dn := fun a b h ↦ by
    ext; have := congrArg (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ p.2.val) h
    dsimp only [dn] at this; omega
  let S1 := Finset.univ.image up
  let S2 := Finset.univ.image dn
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; rintro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, _, hb⟩
    have h1 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.1.val) hb
    dsimp only [up, dn] at h1; omega
  have hun : S = S1 ∪ S2 := by
    ext ⟨a, b⟩
    dsimp only [S, S1, S2]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    have ha := a.isLt
    have hb := b.isLt
    have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
    constructor
    · rintro ⟨hp, hc⟩
      dsimp only [axisDiff1, div2Fin] at hp hc
      have hpa : a.val / 2 < 2 ^ l := by omega
      have hpb : b.val / 2 < 2 ^ l := by omega
      rcases lt_or_gt_of_ne (show a.val / 2 ≠ b.val / 2 by omega) with hlt | hgt
      · left; refine ⟨⟨a.val / 2, by omega⟩, ?_⟩
        ext <;> dsimp only [up] <;> omega
      · right; refine ⟨⟨b.val / 2, by omega⟩, ?_⟩
        ext <;> dsimp only [dn] <;> omega
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · have h1 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.1.val) hk
        have h2 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.2.val) hk
        dsimp only [up, axisDiff1, div2Fin] at h1 h2 ⊢
        exact ⟨by omega, by omega⟩
      · have h1 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.1.val) hk
        have h2 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.2.val) hk
        dsimp only [dn, axisDiff1, div2Fin] at h1 h2 ⊢
        exact ⟨by omega, by omega⟩
  rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hup_inj,
    Finset.card_image_of_injective _ hdn_inj, Finset.card_univ, Fintype.card_fin]
  omega

/-- Number of 1D pairs at level `l + 1` with equal parents and child difference `1`. -/
theorem card_1d_parent_zero_child_one (l : ℕ) :
    (Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
      axisDiff1 (2 ^ l)
        (⟨p.1.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (pow_succ' 2 l))⟩,
         ⟨p.2.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (pow_succ' 2 l))⟩) = 0 ∧
      axisDiff1 (2 ^ (l + 1)) p = 1)).card = 2 * 2 ^ l := by
  let S := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l) (div2Fin p.1, div2Fin p.2) = 0 ∧ axisDiff1 (2 ^ (l + 1)) p = 1)
  change S.card = 2 * 2 ^ l
  let up : Fin (2 ^ l) → Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) := fun k ↦
    (⟨2 * k.val, by rw [pow_succ']; omega⟩, ⟨2 * k.val + 1, by rw [pow_succ']; omega⟩)
  let dn : Fin (2 ^ l) → Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) := fun k ↦
    (⟨2 * k.val + 1, by rw [pow_succ']; omega⟩, ⟨2 * k.val, by rw [pow_succ']; omega⟩)
  have hup_inj : Function.Injective up := fun a b h ↦ by
    ext; have := congrArg (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ p.1.val) h
    dsimp only [up] at this; omega
  have hdn_inj : Function.Injective dn := fun a b h ↦ by
    ext; have := congrArg (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ p.2.val) h
    dsimp only [dn] at this; omega
  let S1 := Finset.univ.image up
  let S2 := Finset.univ.image dn
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; rintro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨b, _, hb⟩
    have h1 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.1.val) hb
    dsimp only [up, dn] at h1; omega
  have hun : S = S1 ∪ S2 := by
    ext ⟨a, b⟩
    dsimp only [S, S1, S2]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    have ha := a.isLt
    have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
    constructor
    · rintro ⟨hp, hc⟩
      dsimp only [axisDiff1, div2Fin] at hp hc
      have hpa : a.val / 2 < 2 ^ l := by omega
      rcases lt_or_gt_of_ne (show a.val ≠ b.val by omega) with hlt | hgt
      · left; refine ⟨⟨a.val / 2, hpa⟩, ?_⟩
        ext <;> dsimp only [up] <;> omega
      · right; refine ⟨⟨a.val / 2, hpa⟩, ?_⟩
        ext <;> dsimp only [dn] <;> omega
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · have h1 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.1.val) hk
        have h2 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.2.val) hk
        dsimp only [up, axisDiff1, div2Fin] at h1 h2 ⊢
        exact ⟨by omega, by omega⟩
      · have h1 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.1.val) hk
        have h2 := congrArg (fun q : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦ q.2.val) hk
        dsimp only [dn, axisDiff1, div2Fin] at h1 h2 ⊢
        exact ⟨by omega, by omega⟩
  rw [hun, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hup_inj,
    Finset.card_image_of_injective _ hdn_inj, Finset.card_univ, Fintype.card_fin]
  ring

/-- Number of 1D pairs at level `l + 1` with equal parents. -/
theorem card_1d_parent_zero_child_le_one (l : ℕ) :
    (Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
      axisDiff1 (2 ^ l)
        (⟨p.1.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (pow_succ' 2 l))⟩,
         ⟨p.2.val / 2,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (pow_succ' 2 l))⟩) = 0)).card =
      4 * 2 ^ l := by
  let S := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l) (div2Fin p.1, div2Fin p.2) = 0)
  change S.card = 4 * 2 ^ l
  let e : Fin (2 ^ l) × Fin 2 × Fin 2 ≃ S :=
    { toFun := fun ⟨k, b1, b2⟩ ↦
        ⟨(⟨2 * k.val + b1.val, by have := k.isLt; have := b1.isLt; rw [pow_succ']; omega⟩,
          ⟨2 * k.val + b2.val, by have := k.isLt; have := b2.isLt; rw [pow_succ']; omega⟩), by
          dsimp only [S]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [axisDiff1, div2Fin]
          have := b1.isLt; have := b2.isLt; omega⟩
      invFun := fun ⟨⟨a, b⟩, h⟩ ↦
        ⟨div2Fin a,
         ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩,
         ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩⟩
      left_inv := fun ⟨k, b1, b2⟩ ↦ by
        have h1 := b1.isLt; have h2 := b2.isLt
        ext <;> dsimp only [div2Fin] <;> omega
      right_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
        dsimp only [S] at h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        dsimp only [axisDiff1, div2Fin] at h
        ext
        · dsimp only [div2Fin]; exact Nat.div_add_mod a.val 2
        · dsimp only [div2Fin]; omega }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
  rw [← hcard]
  ring

/-- Number of 1D pairs at level `l + 1` with parent difference `1` and child difference `≥ 2`. -/
theorem card_1d_parent_one_child_ge_two (l : ℕ) :
    (Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
      axisDiff1 (2 ^ l)
        (⟨p.1.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (pow_succ' 2 l))⟩,
         ⟨p.2.val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.isLt (pow_succ' 2 l))⟩) = 1 ∧
      2 ≤ axisDiff1 (2 ^ (l + 1)) p)).card = 6 * (2 ^ l - 1) := by
  let P1 := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l) (div2Fin p.1, div2Fin p.2) = 1)
  let P1_c1 := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l) (div2Fin p.1, div2Fin p.2) = 1 ∧ axisDiff1 (2 ^ (l + 1)) p = 1)
  let P1_c2 := Finset.univ.filter (fun p : Fin (2 ^ (l + 1)) × Fin (2 ^ (l + 1)) ↦
    axisDiff1 (2 ^ l) (div2Fin p.1, div2Fin p.2) = 1 ∧ 2 ≤ axisDiff1 (2 ^ (l + 1)) p)
  change P1_c2.card = 6 * (2 ^ l - 1)
  have hP1 : P1.card = 8 * (2 ^ l - 1) := by
    let Q1 := Finset.univ.filter (fun q : Fin (2 ^ l) × Fin (2 ^ l) ↦ axisDiff1 (2 ^ l) q = 1)
    let e : Q1 × Fin 2 × Fin 2 ≃ P1 :=
      { toFun := fun ⟨⟨⟨a, b⟩, h⟩, b1, b2⟩ ↦
          ⟨(⟨2 * a.val + b1.val, by have := a.isLt; have := b1.isLt; rw [pow_succ']; omega⟩,
            ⟨2 * b.val + b2.val, by have := b.isLt; have := b2.isLt; rw [pow_succ']; omega⟩), by
            dsimp only [P1]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := b1.isLt; have h2 := b2.isLt
            dsimp only [Q1] at h
            have hq := (Finset.mem_filter.mp h).2
            simpa only [div2Fin, Nat.mul_add_div zero_lt_two, Nat.div_eq_of_lt h1,
              Nat.div_eq_of_lt h2, add_zero] using hq⟩
        invFun := fun ⟨⟨x, y⟩, h⟩ ↦
          (⟨(div2Fin x, div2Fin y), by
            dsimp only [Q1]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [P1] at h
            exact (Finset.mem_filter.mp h).2⟩,
           ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩,
           ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨⟨⟨a, b⟩, h⟩, b1, b2⟩ ↦ by
          have h1 := b1.isLt; have h2 := b2.isLt
          ext <;> dsimp only [div2Fin] <;> omega
        right_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
          ext <;> simp only [div2Fin, Nat.div_add_mod] }
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
    rw [← hcard, card_axisDiff1_eq_one]
    ring
  have hun : P1_c1 ∪ P1_c2 = P1 := by
    ext ⟨a, b⟩
    dsimp only [P1, P1_c1, P1_c2]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      dsimp only [axisDiff1, div2Fin] at h ⊢
      have hne : Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≠ 0 := by omega
      rcases lt_or_eq_of_le (show 1 ≤ Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) by omega) with
        hgt | heq
      · exact Or.inr ⟨h, hgt⟩
      · exact Or.inl ⟨h, heq.symm⟩
  have hdisj : Disjoint P1_c1 P1_c2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P1_c1, P1_c2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hsum : P1_c1.card + P1_c2.card = P1.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hc1 : P1_c1.card = 2 * (2 ^ l - 1) := card_1d_parent_one_child_one l
  rw [hP1, hc1] at hsum
  omega

end PairCounts

end Papers.arxiv_2307_16303
