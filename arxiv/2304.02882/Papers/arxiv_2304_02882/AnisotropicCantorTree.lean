module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882v1 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02882.AnisotropicBoxes

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Anisotropic Cantor Space, Cylinder Tree, and Canonical Projection

This module constructs the anisotropic Cantor space `AnisoCantor n` and cylinder tree
`CantorNode n`, together with the continuous projection `cantorEval n : AnisoCantor n → ℝ^d` and
measurable section `cantorSection n : ℝ^d → AnisoCantor n`, identifying `halfOpenUnitCube d`
(and any closed subset thereof) with a `G_δ` subset of `AnisoCantor n`.

## Main declarations

- `Papers.arxiv_2304_02882.AnisoDigit`, `AnisoCantor`, `CantorNode`: cylinder tree of the
  anisotropic dyadic system inside `[0, 1)^d`.
- `Papers.arxiv_2304_02882.cantorEval`, `cantorSection`, `goodSet`: projection, section, and
  canonical `G_δ` full-domain encoding of `[0, 1)^d`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2304_02882

/-! ### 1. Anisotropic Cantor space and cylinder tree -/

section CantorTree

/-- Digit alphabet at each level of the anisotropic dyadic tree for exponent tuple `n`. -/
abbrev AnisoDigit {d : ℕ} (n : Fin d → ℕ) := ∀ i : Fin d, Fin (2 ^ n i)

/-- Anisotropic Cantor space of infinite paths in `[0, 1)^d`. -/
abbrev AnisoCantor {d : ℕ} (n : Fin d → ℕ) := ℕ → AnisoDigit n

/-- A node (cylinder) of the anisotropic Cantor tree at depth `level : ℕ`. -/
@[ext]
structure CantorNode {d : ℕ} (n : Fin d → ℕ) where
  /-- Depth of the cylinder in the tree. -/
  level : ℕ
  /-- Finite prefix of digits up to `level`. -/
  pref : Fin level → AnisoDigit n
  deriving DecidableEq

instance instCountableCantorNode {d : ℕ} (n : Fin d → ℕ) :
    Countable (CantorNode n) := by
  let f : CantorNode n → Σ m : ℕ, Fin m → AnisoDigit n := fun v ↦ ⟨v.level, v.pref⟩
  refine Function.Injective.countable (f := f) fun v₁ v₂ h ↦ ?_
  rcases v₁ with ⟨l₁, p₁⟩; rcases v₂ with ⟨l₂, p₂⟩
  injection h with hl hp
  subst hl
  simp only [heq_eq_eq] at hp
  subst hp
  rfl

/-- Cylinder set in `AnisoCantor n` corresponding to node `v`. -/
def CantorNode.toSet {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    Set (AnisoCantor n) :=
  {y | ∀ k : Fin v.level, y k.1 = v.pref k}

/-- Every cylinder set `v.toSet` is clopen. -/
lemma CantorNode.isClopen_toSet {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    IsClopen v.toSet := by
  have heq : v.toSet = ⋂ k : Fin v.level, (fun y : AnisoCantor n ↦ y k.1) ⁻¹' {v.pref k} := by
    ext y; simp [CantorNode.toSet]
  rw [heq]
  refine isClopen_iInter_of_finite fun k ↦ ?_
  exact (isClopen_discrete {v.pref k}).preimage (continuous_apply k.1)

/-- Every cylinder set `v.toSet` is open. -/
lemma CantorNode.isOpen_toSet {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    IsOpen v.toSet := v.isClopen_toSet.isOpen

/-- Every cylinder set `v.toSet` is closed. -/
lemma CantorNode.isClosed_toSet {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    IsClosed v.toSet := v.isClopen_toSet.isClosed

/-- Every cylinder set `v.toSet` is measurable. -/
lemma CantorNode.measurableSet_toSet {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    MeasurableSet v.toSet := v.isOpen_toSet.measurableSet

/-- Root node of the anisotropic Cantor tree. -/
@[expose] def CantorNode.root {d : ℕ} (n : Fin d → ℕ) : CantorNode n :=
  ⟨0, Fin.elim0⟩

/-- Level of the root node is `0`. -/
lemma CantorNode.root_level {d : ℕ} (n : Fin d → ℕ) : (CantorNode.root n).level = 0 := by
  dsimp [CantorNode.root]

/-- The root cylinder equals `Set.univ`. -/
lemma CantorNode.root_toSet {d : ℕ} (n : Fin d → ℕ) :
    (CantorNode.root n).toSet = Set.univ := by
  ext y; simp [CantorNode.root, CantorNode.toSet]

/-- Child of node `v` obtained by appending digit `a`. -/
@[expose] def CantorNode.child {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) (a : AnisoDigit n) :
    CantorNode n :=
  ⟨v.level + 1, Fin.snoc v.pref a⟩

/-- Level of `v.child a` is `v.level + 1`. -/
lemma CantorNode.child_level {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) (a : AnisoDigit n) :
    (v.child a).level = v.level + 1 := rfl

/-- Any child cylinder is a subset of its parent cylinder. -/
lemma CantorNode.child_toSet_subset {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n)
    (a : AnisoDigit n) : (v.child a).toSet ⊆ v.toSet := by
  rcases v with ⟨l, p⟩
  exact fun y hy k ↦ by simpa [CantorNode.child, Fin.snoc_castSucc] using hy k.castSucc

/-- Distinct child cylinders of `v` are disjoint. -/
lemma CantorNode.child_toSet_disjoint {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n)
    {a₁ a₂ : AnisoDigit n} (hne : a₁ ≠ a₂) :
    Disjoint (v.child a₁).toSet (v.child a₂).toSet := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have h1 : y v.level = a₁ := by simpa [CantorNode.child, Fin.snoc_last] using hy₁ (Fin.last _)
  have h2 : y v.level = a₂ := by simpa [CantorNode.child, Fin.snoc_last] using hy₂ (Fin.last _)
  exact hne (h1.symm.trans h2)

/-- Union of all child cylinders of `v` equals `v.toSet`. -/
lemma CantorNode.biUnion_child_toSet {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    (⋃ a : AnisoDigit n, (v.child a).toSet) = v.toSet := by
  ext y
  simp only [mem_iUnion, CantorNode.toSet, mem_ofPred_eq]
  refine ⟨fun ⟨a, ha⟩ k ↦ by simpa [CantorNode.child, Fin.snoc_castSucc] using ha k.castSucc,
    fun hy ↦ ⟨y v.level, fun j ↦ ?_⟩⟩
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [CantorNode.child, Fin.snoc_last]
  · simpa [CantorNode.child, Fin.snoc_castSucc] using hy k

/-- Level-`m` cylinder containing a point `y : AnisoCantor n`. -/
@[expose] def CantorNode.ofPoint {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (y : AnisoCantor n) :
    CantorNode n :=
  ⟨m, fun k ↦ y k.1⟩

/-- Level of `CantorNode.ofPoint n m y` is `m`. -/
lemma CantorNode.ofPoint_level {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (y : AnisoCantor n) :
    (CantorNode.ofPoint n m y).level = m := by
  dsimp [CantorNode.ofPoint]

/-- `y` lies in `CantorNode.ofPoint n m y`. -/
lemma CantorNode.mem_ofPoint {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (y : AnisoCantor n) :
    y ∈ (CantorNode.ofPoint n m y).toSet := fun _ ↦ rfl

/-- Every cylinder set `v.toSet` is nonempty. -/
lemma CantorNode.nonempty_toSet {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    v.toSet.Nonempty := by
  refine ⟨fun k ↦ if h : k < v.level then v.pref ⟨k, h⟩ else fun _ ↦ ⟨0, by positivity⟩, ?_⟩
  intro k; simp [k.2]

/-- Two cylinders of the same level sharing a point are equal. -/
lemma CantorNode.eq_of_level_eq_of_mem {d : ℕ} {n : Fin d → ℕ} {v₁ v₂ : CantorNode n}
    (hl : v₁.level = v₂.level) {y : AnisoCantor n} (hy₁ : y ∈ v₁.toSet) (hy₂ : y ∈ v₂.toSet) :
    v₁ = v₂ := by
  rcases v₁ with ⟨l₁, p₁⟩; rcases v₂ with ⟨l₂, p₂⟩
  dsimp only at hl; subst hl
  refine congrArg (CantorNode.mk l₁) (funext fun k ↦ ?_)
  exact (hy₁ k).symm.trans (hy₂ k)

/-- Ancestor of `v` at depth `k ≤ v.level`. -/
@[expose] def CantorNode.ancestor {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) {k : ℕ}
    (hk : k ≤ v.level) : CantorNode n :=
  ⟨k, fun i ↦ v.pref ⟨i.1, lt_of_lt_of_le i.2 hk⟩⟩

/-- Level of `v.ancestor hk` is `k`. -/
lemma CantorNode.ancestor_level {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) {k : ℕ}
    (hk : k ≤ v.level) : (v.ancestor hk).level = k := rfl

/-- Every cylinder is a subset of its ancestor cylinder. -/
lemma CantorNode.toSet_subset_ancestor {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) {k : ℕ}
    (hk : k ≤ v.level) : v.toSet ⊆ (v.ancestor hk).toSet := fun _y hy i ↦
  hy ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- The ancestor of `v` at its own level is `v`. -/
lemma CantorNode.ancestor_self {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    v.ancestor le_rfl = v := by
  cases v; rfl

/-- Ancestor coherence across two truncations. -/
lemma CantorNode.ancestor_ancestor {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) {k₁ k₂ : ℕ}
    (h₁₂ : k₁ ≤ k₂) (h₂ : k₂ ≤ v.level) :
    (v.ancestor h₂).ancestor (k := k₁) (by rw [v.ancestor_level h₂]; exact h₁₂) =
      v.ancestor (h₁₂.trans h₂) := by
  rfl

/-- Disjointness or inclusion for ordered cylinder levels. -/
lemma CantorNode.disjoint_or_subset {d : ℕ} {n : Fin d → ℕ} {v₁ v₂ : CantorNode n}
    (hl : v₁.level ≤ v₂.level) :
    Disjoint v₁.toSet v₂.toSet ∨ v₂.toSet ⊆ v₁.toSet := by
  by_cases hne : (v₁.toSet ∩ v₂.toSet).Nonempty
  · right
    obtain ⟨y, hy₁, hy₂⟩ := hne
    have hsub := v₂.toSet_subset_ancestor hl
    have heq := CantorNode.eq_of_level_eq_of_mem (v₁ := v₁) (v₂ := v₂.ancestor hl) rfl hy₁
      (hsub hy₂)
    rwa [heq]
  · left; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Dichotomy for any two cylinders: disjoint or nested. -/
lemma CantorNode.dichotomy {d : ℕ} {n : Fin d → ℕ} (v₁ v₂ : CantorNode n) :
    Disjoint v₁.toSet v₂.toSet ∨ v₁.toSet ⊆ v₂.toSet ∨ v₂.toSet ⊆ v₁.toSet := by
  rcases le_total v₁.level v₂.level with hle | hle
  · rcases CantorNode.disjoint_or_subset hle with h | h <;> tauto
  · rcases CantorNode.disjoint_or_subset hle with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)

/-- Cylinder inclusion reverses node levels when `1 ≤ d` and `∀ i, 1 ≤ n i`. -/
lemma CantorNode.level_le_of_toSet_subset {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {v₁ v₂ : CantorNode n} (hsub : v₁.toSet ⊆ v₂.toSet) :
    v₂.level ≤ v₁.level := by
  by_contra hlt; push Not at hlt
  obtain ⟨y, hy₁⟩ := v₁.nonempty_toSet
  let i₀ : Fin d := ⟨0, hd⟩
  have h2ge : 2 ≤ 2 ^ n i₀ :=
    (show 2 = 2 ^ 1 by norm_num).symm ▸ Nat.pow_le_pow_right (by omega) (hn i₀)
  let y' : AnisoCantor n := fun k ↦ if k = v₁.level then
    (fun i ↦ ⟨((y v₁.level i : ℕ) + 1) % 2 ^ n i, Nat.mod_lt _ (by positivity)⟩) else y k
  have hy'₁ : y' ∈ v₁.toSet := fun k ↦ by
    dsimp only [y']; simp [k.2.ne, hy₁ k]
  have hy₂ := hsub hy₁ ⟨v₁.level, hlt⟩
  have hy'₂ := hsub hy'₁ ⟨v₁.level, hlt⟩
  have heq : y' v₁.level i₀ = y v₁.level i₀ :=
    congrArg (fun f : AnisoDigit n ↦ f i₀) (hy'₂.trans hy₂.symm)
  have hval : ((y v₁.level i₀ : ℕ) + 1) % 2 ^ n i₀ = (y v₁.level i₀ : ℕ) := by
    have := congrArg Fin.val heq
    simpa [y'] using this
  have hmod : ((y v₁.level i₀ : ℕ) + 1) % 2 ^ n i₀ ≠ (y v₁.level i₀ : ℕ) := by
    have hlt' := (y v₁.level i₀).isLt
    by_cases htop : (y v₁.level i₀ : ℕ) + 1 = 2 ^ n i₀
    · rw [htop, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact hmod hval

/-- Any strict descendant of `u` is contained in `u.child (v.pref ⟨u.level, hlt⟩)`. -/
lemma CantorNode.subset_child_of_subset_of_lt {d : ℕ} {n : Fin d → ℕ} {u v : CantorNode n}
    (huv : v.toSet ⊆ u.toSet) (hlt : u.level < v.level) :
    v.toSet ⊆ (u.child (v.pref ⟨u.level, hlt⟩)).toSet := fun y hy j ↦ by
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simpa [CantorNode.child, Fin.snoc_last] using hy ⟨u.level, hlt⟩
  · simpa [CantorNode.child, Fin.snoc_castSucc] using huv hy k

/-- Cylinders form a neighborhood basis of any open subset of `AnisoCantor n`. -/
lemma CantorNode.exists_isOpen_basis_of_isOpen {d : ℕ} {n : Fin d → ℕ}
    {U : Set (AnisoCantor n)} (hU : IsOpen U) {y : AnisoCantor n} (hy : y ∈ U) :
    ∃ m : ℕ, (CantorNode.ofPoint n m y).toSet ⊆ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hu, hIU⟩ := hU y hy
  let m : ℕ := (I.sup id) + 1
  refine ⟨m, fun z hz ↦ hIU fun k hkI ↦ ?_⟩
  have hkm : k < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hkI)
  have hzk : z k = y k := hz ⟨k, hkm⟩
  rw [hzk]
  exact (hu k hkI).2

/-- Writing a node at successor depth as a `child`. -/
lemma CantorNode.eq_child_of_succ {d : ℕ} {n : Fin d → ℕ} (m : ℕ)
    (p : Fin (m + 1) → AnisoDigit n) :
    (⟨m + 1, p⟩ : CantorNode n) =
      (⟨m, fun k ↦ p k.castSucc⟩ : CantorNode n).child (p (Fin.last m)) := by
  refine CantorNode.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [CantorNode.child, Fin.snoc_last]
  · simp [CantorNode.child, Fin.snoc_castSucc]

private def CantorNode.boxCoord {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) (i : Fin d) : ℕ :=
  ∑ k : Fin v.level, (v.pref k i : ℕ) * 2 ^ (n i * (v.level - 1 - k.1))

private lemma CantorNode.boxCoord_child {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n)
    (a : AnisoDigit n) (i : Fin d) :
    (v.child a).boxCoord i = v.boxCoord i * 2 ^ n i + (a i : ℕ) := by
  dsimp only [CantorNode.boxCoord, CantorNode.child]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last, Nat.add_sub_cancel,
    Nat.sub_self, mul_zero, pow_zero, mul_one]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 < v.level := k.2
  have hexp : v.level - k.1 = (v.level - 1 - k.1) + 1 := by omega
  rw [hexp, mul_add, mul_one, pow_add, mul_assoc]

private lemma CantorNode.boxCoord_lt {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) (i : Fin d) :
    v.boxCoord i < 2 ^ (n i * v.level) := by
  rcases v with ⟨m, p⟩
  induction m with
  | zero => simp [CantorNode.boxCoord]
  | succ m ih =>
    let v' : CantorNode n := ⟨m, fun k ↦ p k.castSucc⟩
    rw [CantorNode.eq_child_of_succ m p, CantorNode.boxCoord_child]
    have ih' := ih (fun k ↦ p k.castSucc)
    have ha := (p (Fin.last m) i).isLt
    have hexp : n i * (m + 1) = n i * m + n i := by ring
    change v'.boxCoord i * 2 ^ n i + ↑(p (Fin.last m) i) < 2 ^ (n i * (m + 1))
    rw [hexp, pow_add]
    nlinarith

private lemma CantorNode.boxCoord_ancestor_eq_div {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n)
    {k : ℕ} (hk : k ≤ v.level) (i : Fin d) :
    (v.ancestor hk).boxCoord i = v.boxCoord i / 2 ^ (n i * (v.level - k)) := by
  rcases v with ⟨m, p⟩
  dsimp only at hk
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [CantorNode.ancestor_self]
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; simp [CantorNode.ancestor_self]
    · have hk_le : k ≤ m := by omega
      let v' : CantorNode n := ⟨m, fun j ↦ p j.castSucc⟩
      have hanc : (⟨m + 1, p⟩ : CantorNode n).ancestor hk = v'.ancestor hk_le := by
        refine CantorNode.ext rfl (heq_of_eq (funext fun r ↦ rfl))
      rw [hanc, ih (fun j ↦ p j.castSucc) hk_le, CantorNode.eq_child_of_succ m p,
        CantorNode.boxCoord_child]
      change v'.boxCoord i / 2 ^ (n i * (m - k)) =
        (v'.boxCoord i * 2 ^ n i + ↑(p (Fin.last m) i)) / 2 ^ (n i * (m + 1 - k))
      have hexp : m + 1 - k = 1 + (m - k) := by omega
      rw [hexp, mul_add, mul_one, pow_add, ← Nat.div_div_eq_div_mul]
      have hpos : 0 < 2 ^ n i := by positivity
      rw [mul_comm (v'.boxCoord i) (2 ^ n i), Nat.mul_add_div hpos,
        Nat.div_eq_of_lt (p (Fin.last m) i).isLt, add_zero]

/-- Anisotropic dyadic box corresponding to cylinder `v`. -/
def CantorNode.toAnisoBox {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) : AnisoBox d :=
  ⟨(v.level : ℤ), fun i ↦ (v.boxCoord i : ℤ)⟩

/-- Side-length scale `ℓ(v.toAnisoBox)` of node `v`. -/
lemma CantorNode.toAnisoBox_length {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    v.toAnisoBox.length = (2 : ℝ) ^ (-(v.level : ℤ)) := by
  rcases v with ⟨l, p⟩
  dsimp [CantorNode.toAnisoBox, AnisoBox.length_def]

/-- Level of `v.toAnisoBox` equals `v.level`. -/
lemma CantorNode.toAnisoBox_level {d : ℕ} {n : Fin d → ℕ} (v : CantorNode n) :
    v.toAnisoBox.level = (v.level : ℤ) := by
  rcases v with ⟨l, p⟩
  dsimp [CantorNode.toAnisoBox]

/-- Every node box `v.toAnisoBox.toSet n` lies inside `halfOpenUnitCube d`. -/
lemma CantorNode.toAnisoBox_toSet_subset_unit {d : ℕ} (n : Fin d → ℕ)
    (v : CantorNode n) : v.toAnisoBox.toSet n ⊆ halfOpenUnitCube d := fun x hx i ↦ by
  have hxi := hx i
  simp only [AnisoBox.origin_apply, AnisoBox.sideLen_def, CantorNode.toAnisoBox, mem_Ico] at hxi ⊢
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * (v.level : ℤ)) := by positivity
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hpos.le) hxi.1, ?_⟩
  have hle : (v.boxCoord i : ℝ) + 1 ≤ ((2 ^ (n i * v.level) : ℕ) : ℝ) := by
    exact_mod_cast v.boxCoord_lt i
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  have hpow : ((2 ^ (n i * v.level) : ℕ) : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * (v.level : ℤ)) = 1 := by
    push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    simp [Nat.cast_mul]
  rw [hpow] at hmul
  rw [Int.cast_natCast] at hxi
  have hadd : ((v.boxCoord i : ℝ) + 1) * (2 : ℝ) ^ (-(n i : ℤ) * (v.level : ℤ)) =
      (v.boxCoord i : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * (v.level : ℤ)) +
        (2 : ℝ) ^ (-(n i : ℤ) * (v.level : ℤ)) := by ring
  have hxi2 : x i < ((v.boxCoord i : ℝ) + 1) * (2 : ℝ) ^ (-(n i : ℤ) * (v.level : ℤ)) := by
    linarith [hxi.2]
  exact hxi2.trans_le hmul

private lemma boxCoord_of_digits {d : ℕ} {n : Fin d → ℕ} (i : Fin d) :
    ∀ (m : ℕ) (x : ℕ), x < 2 ^ (n i * m) →
      (∑ k : Fin m, ((x / 2 ^ (n i * (m - 1 - k.1))) % 2 ^ n i) *
        2 ^ (n i * (m - 1 - k.1))) = x := by
  intro m
  induction m with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ m ih =>
    intro x hx
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, mul_zero,
      pow_zero, Nat.div_one, mul_one]
    have hsum : (∑ k : Fin m, (x / 2 ^ (n i * (m + 1 - 1 - k.1)) % 2 ^ n i) *
        2 ^ (n i * (m + 1 - 1 - k.1))) =
        (∑ k : Fin m, ((x / 2 ^ n i) / 2 ^ (n i * (m - 1 - k.1)) % 2 ^ n i) *
          2 ^ (n i * (m - 1 - k.1))) * 2 ^ n i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.1 < m := k.2
      have h1 : m + 1 - 1 - k.1 = 1 + (m - 1 - k.1) := by omega
      have h2 : n i * (1 + (m - 1 - k.1)) = n i + n i * (m - 1 - k.1) := by ring
      rw [h1, h2, pow_add, ← Nat.div_div_eq_div_mul]
      ring
    have hlt_div : x / 2 ^ n i < 2 ^ (n i * m) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [show n i * (m + 1) = n i * m + n i by ring, pow_add] using hx
    have hgoal_eq : (∑ k : Fin m, (x / 2 ^ (n i * (m + 1 - 1 - k.1)) % 2 ^ n i) *
        2 ^ (n i * (m + 1 - 1 - k.1))) + x % 2 ^ n i = x := by
      rw [hsum, ih (x / 2 ^ n i) hlt_div, mul_comm (x / 2 ^ n i)]
      exact Nat.div_add_mod x (2 ^ n i)
    simpa only [Nat.add_sub_cancel] using hgoal_eq

/-- Every anisotropic box contained in `halfOpenUnitCube d` is `v.toAnisoBox` for some node `v`. -/
lemma CantorNode.exists_toAnisoBox_eq_of_subset {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {Q : AnisoBox d} (hQ : Q.toSet n ⊆ halfOpenUnitCube d) :
    ∃ v : CantorNode n, v.toAnisoBox = Q := by
  have hlev : 0 ≤ Q.level := by
    by_contra hlt; push Not at hlt
    have horig := hQ (Q.origin_mem_toSet n) ⟨0, hd⟩
    have hside := hQ (Q.center_mem_toSet n) ⟨0, hd⟩
    simp only [AnisoBox.origin_apply, AnisoBox.center_apply, AnisoBox.sideLen_def,
      mem_Ico] at horig hside
    have hcoord : 0 ≤ Q.coord ⟨0, hd⟩ := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n ⟨0, hd⟩ : ℤ) * Q.level) := by positivity
      exact_mod_cast nonneg_of_mul_nonneg_left horig.1 hpos
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (-(n ⟨0, hd⟩ : ℤ) * Q.level) := by
      have hexp : (1 : ℤ) ≤ -(n ⟨0, hd⟩ : ℤ) * Q.level := by
        have := hn ⟨0, hd⟩; nlinarith
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hle1 : (1 : ℝ) ≤ ((Q.coord ⟨0, hd⟩ : ℝ) + 1 / 2) *
        (2 : ℝ) ^ (-(n ⟨0, hd⟩ : ℤ) * Q.level) := by
      have : (1 / 2 : ℝ) ≤ (Q.coord ⟨0, hd⟩ : ℝ) + 1 / 2 := by
        have : (0 : ℝ) ≤ (Q.coord ⟨0, hd⟩ : ℝ) := by exact_mod_cast hcoord
        linarith
      nlinarith
    linarith [hside.2]
  let m : ℕ := Q.level.toNat
  have hm_eq : (m : ℤ) = Q.level := Int.toNat_of_nonneg hlev
  have hcoord_nonneg : ∀ i : Fin d, 0 ≤ Q.coord i := fun i ↦ by
    have horig := hQ (Q.origin_mem_toSet n) i
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by positivity
    exact_mod_cast nonneg_of_mul_nonneg_left horig.1 hpos
  have hcoord_lt : ∀ i : Fin d, (Q.coord i).toNat < 2 ^ (n i * m) := fun i ↦ by
    have horig := hQ (Q.origin_mem_toSet n) i
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by positivity
    have hltR : ((Q.coord i).toNat : ℝ) < ((2 ^ (n i * m) : ℕ) : ℝ) := by
      have hnat : ((Q.coord i).toNat : ℝ) = (Q.coord i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hcoord_nonneg i)
      rw [hnat]
      have hmul : (Q.coord i : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) <
          ((2 ^ (n i * m) : ℕ) : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) := by
        have h1 : ((2 ^ (n i * m) : ℕ) : ℝ) * (2 : ℝ) ^ (-(n i : ℤ) * Q.level) = 1 := by
          push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          simp [Nat.cast_mul, hm_eq]
        rw [h1]; exact horig.2
      exact lt_of_mul_lt_mul_right hmul hpos.le
    exact_mod_cast hltR
  let p : Fin m → AnisoDigit n := fun k i ↦
    ⟨((Q.coord i).toNat / 2 ^ (n i * (m - 1 - k.1))) % 2 ^ n i, Nat.mod_lt _ (by positivity)⟩
  refine ⟨⟨m, p⟩, AnisoBox.ext hm_eq (funext fun i ↦ ?_)⟩
  change (((⟨m, p⟩ : CantorNode n).boxCoord i : ℕ) : ℤ) = Q.coord i
  rw [← Int.toNat_of_nonneg (hcoord_nonneg i)]
  congr 1
  exact boxCoord_of_digits i m (Q.coord i).toNat (hcoord_lt i)

end CantorTree

/-! ### 2. Cantor projection, canonical section, and `G_δ` image -/

section CantorMaps

private noncomputable def cantorTerm {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (y : AnisoCantor n)
    (k : ℕ) : ℝ :=
  ((y k i : ℕ) : ℝ) * (2 : ℝ) ^ (-(((k + 1) * n i : ℕ) : ℤ))

private lemma cantorTerm_nonneg {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (y : AnisoCantor n) (k : ℕ) :
    0 ≤ cantorTerm n i y k := by
  dsimp only [cantorTerm]; positivity

private lemma cantorTerm_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) (i : Fin d)
    (y : AnisoCantor n) (k : ℕ) :
    cantorTerm n i y k ≤ ((2 : ℝ)⁻¹) ^ k := by
  dsimp only [cantorTerm]
  have h1 : ((y k i : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n i) := by
    exact_mod_cast (y k i).isLt.le
  have h2 : (2 : ℝ) ^ (-(((k + 1) * n i : ℕ) : ℤ)) =
      ((2 : ℝ) ^ (n i))⁻¹ * ((2 : ℝ) ^ (k * n i))⁻¹ := by
    rw [zpow_neg, zpow_natCast, show (k + 1) * n i = n i + k * n i by ring, pow_add, mul_inv]
  rw [h2, ← mul_assoc]
  have hmul1 : ((y k i : ℕ) : ℝ) * ((2 : ℝ) ^ (n i))⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ (by positivity)).mpr (by simpa using h1)
  have hmul2 : ((2 : ℝ) ^ (k * n i))⁻¹ ≤ ((2 : ℝ)⁻¹) ^ k := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right k (hn i)))
  calc ((y k i : ℕ) : ℝ) * ((2 : ℝ) ^ (n i))⁻¹ * ((2 : ℝ) ^ (k * n i))⁻¹
      ≤ 1 * ((2 : ℝ) ^ (k * n i))⁻¹ := mul_le_mul_of_nonneg_right hmul1 (by positivity)
    _ = ((2 : ℝ) ^ (k * n i))⁻¹ := one_mul _
    _ ≤ ((2 : ℝ)⁻¹) ^ k := hmul2

private lemma summable_cantorTerm {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) (i : Fin d)
    (y : AnisoCantor n) : Summable (cantorTerm n i y) :=
  Summable.of_nonneg_of_le (cantorTerm_nonneg n i y) (cantorTerm_le hn i y)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))

private lemma continuous_cantorTerm {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    Continuous (fun y : AnisoCantor n ↦ cantorTerm n i y k) := by
  refine Continuous.mul ?_ continuous_const
  exact (continuous_of_discreteTopology (f := fun a : Fin (2 ^ n i) ↦ ((a : ℕ) : ℝ))).comp
    ((continuous_apply i).comp (continuous_apply k))

/-- Continuous projection from `AnisoCantor n` onto `[0, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cantorEval {d : ℕ} (n : Fin d → ℕ) (y : AnisoCantor n) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ∑' k : ℕ, cantorTerm n i y k)

private lemma cantorEval_apply {d : ℕ} (n : Fin d → ℕ) (y : AnisoCantor n) (i : Fin d) :
    cantorEval n y i = ∑' k : ℕ, cantorTerm n i y k := rfl

private lemma cantorEval_nonneg {d : ℕ} (n : Fin d → ℕ) (y : AnisoCantor n) (i : Fin d) :
    0 ≤ cantorEval n y i :=
  tsum_nonneg (cantorTerm_nonneg n i y)

/-- Continuity of `cantorEval n`. -/
lemma continuous_cantorEval {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) :
    Continuous (cantorEval n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact continuous_tsum (continuous_cantorTerm n i)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
    (fun k y ↦ by simpa [Real.norm_of_nonneg (cantorTerm_nonneg n i y k)] using
      cantorTerm_le hn i y k)

private lemma cantorEval_tail_sum {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    (i : Fin d) (m : ℕ) :
    (∑' k : ℕ, ((2 ^ n i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((m + k + 1) * n i : ℕ) : ℤ))) =
      (2 : ℝ) ^ (-((m * n i : ℕ) : ℤ)) := by
  let r : ℝ := ((2 : ℝ) ^ (n i))⁻¹
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n i) := by
      exact_mod_cast (show 2 ≤ 2 ^ n i from
        (show 2 = 2 ^ 1 by norm_num).symm ▸ Nat.pow_le_pow_right (by omega) (hn i))
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hfun : (fun k : ℕ ↦ ((2 ^ n i - 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-(((m + k + 1) * n i : ℕ) : ℤ))) =
      fun k : ℕ ↦ ((2 : ℝ) ^ (-((m * n i : ℕ) : ℤ)) * (1 - r)) * r ^ k := by
    ext k
    have hsub1 : ((2 ^ n i - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (n i) - 1 := by
      have h1 : 1 ≤ 2 ^ n i := Nat.one_le_two_pow
      rw [Nat.cast_sub h1]; push_cast; rfl
    have h1r : (2 : ℝ) ^ (n i) * (1 - r) = (2 : ℝ) ^ (n i) - 1 := by
      dsimp only [r]; rw [mul_sub, mul_one, mul_inv_cancel₀ (by positivity)]
    have hexp : (2 : ℝ) ^ (-(((m + k + 1) * n i : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((m * n i : ℕ) : ℤ)) * r * r ^ k := by
      rw [show (m + k + 1) * n i = m * n i + (n i + k * n i) by ring,
        zpow_neg, zpow_natCast, pow_add, pow_add, mul_inv, mul_inv,
        show (2 : ℝ) ^ (k * n i) = ((2 : ℝ) ^ (n i)) ^ k by rw [mul_comm, pow_mul],
        ← inv_pow ((2 : ℝ) ^ n i) k, show ((2 : ℝ) ^ (n i))⁻¹ = r by rfl,
        zpow_neg ((2 : ℝ)) ((m * n i : ℕ) : ℤ), zpow_natCast]
      ring
    rw [hsub1, ← h1r, hexp]
    have h1 : (2 : ℝ) ^ (n i) * r = 1 := mul_inv_cancel₀ (by positivity)
    calc ((2 : ℝ) ^ n i * (1 - r)) * ((2 : ℝ) ^ (-((m * n i : ℕ) : ℤ)) * r * r ^ k)
        = ((2 : ℝ) ^ n i * r) * (((2 : ℝ) ^ (-((m * n i : ℕ) : ℤ)) * (1 - r)) * r ^ k) := by ring
      _ = 1 * (((2 : ℝ) ^ (-((m * n i : ℕ) : ℤ)) * (1 - r)) * r ^ k) := by rw [h1]
      _ = ((2 : ℝ) ^ (-((m * n i : ℕ) : ℤ)) * (1 - r)) * r ^ k := one_mul _
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt,
    mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hr_lt.ne'), mul_one]

private lemma cantorEval_mem_closure_of_mem {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    {v : CantorNode n} {y : AnisoCantor n} (hy : y ∈ v.toSet) :
    ∀ i : Fin d, cantorEval n y i ∈
      Icc (v.toAnisoBox.origin n i) (v.toAnisoBox.origin n i + v.toAnisoBox.sideLen n i) := by
  intro i
  rw [cantorEval_apply, ← (summable_cantorTerm hn i y).sum_add_tsum_nat_add v.level]
  have hhead : (∑ k ∈ Finset.range v.level, cantorTerm n i y k) = v.toAnisoBox.origin n i := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ cantorTerm n i y k)]
    dsimp only [CantorNode.toAnisoBox, AnisoBox.origin_apply, AnisoBox.sideLen_def,
      CantorNode.boxCoord]
    rw [Int.cast_natCast, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cantorTerm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hy k]
    have hk : k.1 < v.level := k.2
    have hpow : ((2 : ℝ) ^ (n i * (v.level - 1 - k.1))) *
        (2 : ℝ) ^ (-(n i : ℤ) * (v.level : ℤ)) =
        (2 : ℝ) ^ (-(((k.1 + 1) * n i : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1
      have hsub : ((v.level - 1 - k.1 : ℕ) : ℤ) = (v.level : ℤ) - 1 - (k.1 : ℤ) := by omega
      rw [Nat.cast_mul, hsub]
      push_cast; ring
    rw [mul_assoc, hpow]; push_cast; rfl
  rw [hhead]
  have htail_nonneg : 0 ≤ ∑' k : ℕ, cantorTerm n i y (k + v.level) :=
    tsum_nonneg fun k ↦ cantorTerm_nonneg n i y (k + v.level)
  have htail_le : (∑' k : ℕ, cantorTerm n i y (k + v.level)) ≤ v.toAnisoBox.sideLen n i := by
    have hterm_le : ∀ k : ℕ, cantorTerm n i y (k + v.level) ≤
        ((2 ^ n i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((v.level + k + 1) * n i : ℕ) : ℤ)) := fun k ↦ by
      dsimp only [cantorTerm]
      have hle : (y (k + v.level) i : ℕ) ≤ 2 ^ n i - 1 := Nat.le_pred_of_lt (y _ i).isLt
      have hpow : (2 : ℝ) ^ (-(((k + v.level + 1) * n i : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-(((v.level + k + 1) * n i : ℕ) : ℤ)) := by
        congr 1; ring_nf
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    have hsum_dom : Summable (fun k : ℕ ↦ ((2 ^ n i - 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ (-(((v.level + k + 1) * n i : ℕ) : ℤ))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
      have h1 : ((2 ^ n i - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n i := by
        exact_mod_cast Nat.sub_le (2 ^ n i) 1
      have h2 : (2 : ℝ) ^ (-(((v.level + k + 1) * n i : ℕ) : ℤ)) ≤
          ((2 : ℝ) ^ n i)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
        rw [zpow_neg, zpow_natCast,
          show (v.level + k + 1) * n i = n i + (v.level + k) * n i by ring,
          pow_add, mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [inv_pow]
        exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ (by norm_num)
          (Nat.le_mul_of_pos_right (v.level + k) (hn i))).trans'
          (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left k v.level)))
      calc ((2 ^ n i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((v.level + k + 1) * n i : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ n i * (((2 : ℝ) ^ n i)⁻¹ * ((2 : ℝ)⁻¹) ^ k) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((2 : ℝ)⁻¹) ^ k := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    refine (((summable_cantorTerm hn i y).comp_injective
      (add_left_injective v.level)).tsum_le_tsum hterm_le hsum_dom).trans_eq ?_
    rw [cantorEval_tail_sum hn i v.level]
    simp only [AnisoBox.sideLen_def, CantorNode.toAnisoBox]
    congr 1; push_cast; ring
  exact ⟨by linarith, by linarith⟩

/-- Canonical base-`2^{n_i}` digit expansion section from `[0, 1)^d` to `AnisoCantor n`. -/
noncomputable def cantorSection {d : ℕ} (n : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : AnisoCantor n :=
  fun k i ↦ ⟨(⌊x i * (2 : ℝ) ^ (((k + 1) * n i : ℕ) : ℤ)⌋.toNat) % 2 ^ n i,
    Nat.mod_lt _ (by positivity)⟩

/-- On `halfOpenUnitCube d`, `cantorSection` maps into `v.toSet` iff `x ∈ v.toAnisoBox.toSet n`. -/
lemma cantorSection_mem_iff {d : ℕ} (n : Fin d → ℕ) (v : CantorNode n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenUnitCube d) :
    cantorSection n x ∈ v.toSet ↔ x ∈ v.toAnisoBox.toSet n := by
  have hx_nonneg : ∀ k i, 0 ≤ ⌊x i * (2 : ℝ) ^ ((k * n i : ℕ) : ℤ)⌋ := fun k i ↦
    Int.floor_nonneg.mpr (mul_nonneg (hx i).1 (by positivity))
  have hfloor_step : ∀ (i : Fin d) (k : ℕ),
      ⌊x i * (2 : ℝ) ^ (((k + 1) * n i : ℕ) : ℤ)⌋.toNat / 2 ^ n i =
        ⌊x i * (2 : ℝ) ^ ((k * n i : ℕ) : ℤ)⌋.toNat := fun i k ↦ by
    have hpow : x i * (2 : ℝ) ^ (((k + 1) * n i : ℕ) : ℤ) =
        (x i * (2 : ℝ) ^ ((k * n i : ℕ) : ℤ)) * ((2 ^ n i : ℕ) : ℝ) := by
      rw [show (k + 1) * n i = k * n i + n i by ring, Nat.cast_add, zpow_add₀ (by norm_num),
        zpow_natCast (2 : ℝ) (n i)]
      push_cast; ring
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ (n i) := by positivity
    have hfl := Int.floor_le (x i * (2 : ℝ) ^ ((k * n i : ℕ) : ℤ))
    have hlt := Int.lt_floor_add_one (x i * (2 : ℝ) ^ ((k * n i : ℕ) : ℤ))
    set a : ℤ := ⌊x i * (2 : ℝ) ^ ((k * n i : ℕ) : ℤ)⌋
    set b : ℤ := ⌊x i * (2 : ℝ) ^ (((k + 1) * n i : ℕ) : ℤ)⌋
    have hdiv_fl : a * (2 ^ n i : ℕ) ≤ b := by
      dsimp only [b]; rw [hpow]; refine Int.le_floor.mpr ?_; push_cast
      exact mul_le_mul_of_nonneg_right hfl hm_pos.le
    have hdiv_lt : b < (a + 1) * (2 ^ n i : ℕ) := by
      dsimp only [b]; rw [hpow]; refine Int.floor_lt.mpr ?_; push_cast
      exact mul_lt_mul_of_pos_right hlt hm_pos
    have h1 := hx_nonneg k i
    have h2 := hx_nonneg (k + 1) i
    have hflN : a.toNat * 2 ^ n i ≤ b.toNat := by
      rw [← Int.ofNat_le, Nat.cast_mul, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
      exact hdiv_fl
    have hltN : b.toNat < (a.toNat + 1) * 2 ^ n i := by
      rw [← Int.ofNat_lt, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h1]
      exact hdiv_lt
    have hq1 : a.toNat ≤ b.toNat / 2 ^ n i := (Nat.le_div_iff_mul_le (by positivity)).mpr hflN
    have hq2 : b.toNat / 2 ^ n i < a.toNat + 1 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hltN
    omega
  have hcoord_ofPoint : ∀ (m : ℕ) (i : Fin d),
      (CantorNode.ofPoint n m (cantorSection n x)).boxCoord i =
        ⌊x i * (2 : ℝ) ^ ((m * n i : ℕ) : ℤ)⌋.toNat := fun m i ↦ by
    induction m with
    | zero =>
      simp only [CantorNode.boxCoord, CantorNode.ofPoint, zero_mul, Nat.cast_zero, zpow_zero,
        mul_one]
      have h0 : ⌊x i⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨(hx i).1, (hx i).2⟩
      simp [h0]
    | succ m ih =>
      let u := CantorNode.ofPoint n m (cantorSection n x)
      have hstep : CantorNode.ofPoint n (m + 1) (cantorSection n x) =
          u.child (cantorSection n x m) := by
        refine CantorNode.ext rfl (heq_of_eq (funext fun r ↦ ?_))
        refine Fin.lastCases ?_ (fun k ↦ ?_) r
        · simp [CantorNode.child, u, CantorNode.ofPoint]
        · simp [CantorNode.child, Fin.snoc_castSucc, u, CantorNode.ofPoint]
      rw [hstep, CantorNode.boxCoord_child, ih, ← hfloor_step i m, mul_comm _ (2 ^ n i)]
      exact Nat.div_add_mod _ _
  constructor
  · intro hy i
    have heq : v = CantorNode.ofPoint n v.level (cantorSection n x) :=
      CantorNode.eq_of_level_eq_of_mem rfl hy (CantorNode.mem_ofPoint n v.level _)
    have hbc : v.boxCoord i = ⌊x i * (2 : ℝ) ^ ((v.level * n i : ℕ) : ℤ)⌋.toNat := by
      rw [heq]; exact hcoord_ofPoint v.level i
    have hmem := AnisoBox.mem_ofPoint n (v.level : ℤ) x i
    simp only [AnisoBox.ofPoint_coord, AnisoBox.ofPoint_level, AnisoBox.origin_apply,
      AnisoBox.sideLen_def, CantorNode.toAnisoBox, mem_Ico] at hmem ⊢
    have hnonneg : 0 ≤ ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * (v.level : ℤ))⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (hx i).1 (by positivity))
    have hbcZ : (v.boxCoord i : ℤ) = ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * (v.level : ℤ))⌋ := by
      rw [hbc, show ((v.level * n i : ℕ) : ℤ) = (n i : ℤ) * (v.level : ℤ) by push_cast; ring]
      exact Int.toNat_of_nonneg hnonneg
    simpa [hbcZ] using hmem
  · intro hxQ
    have hmem_of : x ∈ (CantorNode.ofPoint n v.level (cantorSection n x)).toAnisoBox.toSet n := by
      intro i
      have hbc := hcoord_ofPoint v.level i
      have hmem := AnisoBox.mem_ofPoint n (v.level : ℤ) x i
      simp only [AnisoBox.ofPoint_coord, AnisoBox.ofPoint_level, AnisoBox.origin_apply,
        AnisoBox.sideLen_def, CantorNode.toAnisoBox, mem_Ico] at hmem ⊢
      have hnonneg : 0 ≤ ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * (v.level : ℤ))⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (hx i).1 (by positivity))
      have hbcZ : ((CantorNode.ofPoint n v.level (cantorSection n x)).boxCoord i : ℤ) =
          ⌊x i * (2 : ℝ) ^ ((n i : ℤ) * (v.level : ℤ))⌋ := by
        rw [hbc, show ((v.level * n i : ℕ) : ℤ) = (n i : ℤ) * (v.level : ℤ) by push_cast; ring]
        exact Int.toNat_of_nonneg hnonneg
      dsimp only [CantorNode.ofPoint] at hbcZ ⊢
      simpa [hbcZ] using hmem
    have hbox_eq : v.toAnisoBox = (CantorNode.ofPoint n v.level (cantorSection n x)).toAnisoBox :=
      AnisoBox.eq_of_level_eq_of_mem rfl hxQ hmem_of
    have hcoord_eq : v.boxCoord = (CantorNode.ofPoint n v.level (cantorSection n x)).boxCoord := by
      ext i
      have := congrArg (fun B : AnisoBox d ↦ B.coord i) hbox_eq
      change (v.boxCoord i : ℤ) =
        ((CantorNode.ofPoint n v.level (cantorSection n x)).boxCoord i : ℤ) at this
      exact_mod_cast this
    intro r
    ext i
    have h1 := v.boxCoord_ancestor_eq_div (Nat.succ_le_of_lt r.2) i
    have h2 := (CantorNode.ofPoint n v.level (cantorSection n x)).boxCoord_ancestor_eq_div
      (Nat.succ_le_of_lt r.2) i
    change (v.ancestor _).boxCoord i = v.boxCoord i / 2 ^ (n i * (v.level - (r.1 + 1))) at h1
    change ((CantorNode.ofPoint n v.level (cantorSection n x)).ancestor _).boxCoord i =
        (CantorNode.ofPoint n v.level (cantorSection n x)).boxCoord i /
          2 ^ (n i * (v.level - (r.1 + 1))) at h2
    rw [hcoord_eq] at h1
    have hbox_anc : (v.ancestor (Nat.succ_le_of_lt r.2)).boxCoord i =
        ((CantorNode.ofPoint n v.level (cantorSection n x)).ancestor
          (Nat.succ_le_of_lt r.2)).boxCoord i := h1.trans h2.symm
    have hr1 : v.ancestor (Nat.succ_le_of_lt r.2) =
        (v.ancestor r.2.le).child (v.pref r) := by
      refine CantorNode.ext rfl (heq_of_eq (funext fun j ↦ ?_))
      refine Fin.lastCases ?_ (fun s ↦ ?_) j
      · simp [CantorNode.child, Fin.snoc_last, CantorNode.ancestor]
      · simp [CantorNode.child, Fin.snoc_castSucc, CantorNode.ancestor]
    have hr2 : (CantorNode.ofPoint n v.level (cantorSection n x)).ancestor
          (Nat.succ_le_of_lt r.2) =
        ((CantorNode.ofPoint n v.level (cantorSection n x)).ancestor r.2.le).child
          (cantorSection n x r.1) := by
      refine CantorNode.ext rfl (heq_of_eq (funext fun j ↦ ?_))
      refine Fin.lastCases ?_ (fun s ↦ ?_) j
      · simp [CantorNode.child, Fin.snoc_last, CantorNode.ancestor, CantorNode.ofPoint]
      · simp [CantorNode.child, Fin.snoc_castSucc, CantorNode.ancestor, CantorNode.ofPoint]
    have hanc0 : (v.ancestor r.2.le).boxCoord i =
        ((CantorNode.ofPoint n v.level (cantorSection n x)).ancestor r.2.le).boxCoord i := by
      rw [v.boxCoord_ancestor_eq_div r.2.le i,
        (CantorNode.ofPoint n v.level (cantorSection n x)).boxCoord_ancestor_eq_div r.2.le i]
      change v.boxCoord i / 2 ^ (n i * (v.level - r.1)) =
        (CantorNode.ofPoint n v.level (cantorSection n x)).boxCoord i /
          2 ^ (n i * (v.level - r.1))
      rw [hcoord_eq]
    rw [hr1, hr2, CantorNode.boxCoord_child, CantorNode.boxCoord_child, hanc0] at hbox_anc
    have hlt_a := (v.pref r i).isLt
    have hlt_b := (cantorSection n x r.1 i).isLt
    change _ at hbox_anc
    omega

/-- `cantorEval n (cantorSection n x) = x` on `halfOpenUnitCube d`. -/
lemma cantorEval_cantorSection {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenUnitCube d) :
    cantorEval n (cantorSection n x) = x := by
  ext i
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
  let v := CantorNode.ofPoint n m (cantorSection n x)
  have hy_mem : cantorSection n x ∈ v.toSet := CantorNode.mem_ofPoint n m _
  have hx_mem : x ∈ v.toAnisoBox.toSet n := (cantorSection_mem_iff n v hx).mp hy_mem
  have he_mem := cantorEval_mem_closure_of_mem hn hy_mem i
  have hx_mem_i := hx_mem i
  simp only [mem_Ico, mem_Icc] at hx_mem_i he_mem
  have hdist : dist (cantorEval n (cantorSection n x) i) (x i) ≤ v.toAnisoBox.sideLen n i := by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith
  have hside_le : v.toAnisoBox.sideLen n i ≤ ((2 : ℝ)⁻¹) ^ m := by
    change (2 : ℝ) ^ (-(n i : ℤ) * (m : ℤ)) ≤ ((2 : ℝ)⁻¹) ^ m
    rw [show -(n i : ℤ) * (m : ℤ) = -((n i * m : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_pow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left m (hn i)))
  exact (hdist.trans hside_le).trans hm.le

/-- Subset of `AnisoCantor n` consisting of paths without eventually maximal digits in any
coordinate (`goodSet n`). -/
def goodSet {d : ℕ} (n : Fin d → ℕ) : Set (AnisoCantor n) :=
  {y | ∀ (i : Fin d) (M : ℕ), ∃ k ≥ M, (y k i : ℕ) + 1 < 2 ^ n i}

/-- For `y ∈ goodSet n`, `cantorEval n y` lies in `halfOpenUnitCube d`. -/
lemma cantorEval_mem_halfOpenUnitCube_of_mem_goodSet {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {y : AnisoCantor n} (hy : y ∈ goodSet n) :
    cantorEval n y ∈ halfOpenUnitCube d := fun i ↦ by
  refine ⟨cantorEval_nonneg n y i, ?_⟩
  obtain ⟨k₀, _, hk₀⟩ := hy i 0
  let dom : ℕ → ℝ := fun k ↦
    ((2 ^ n i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((0 + k + 1) * n i : ℕ) : ℤ))
  have hdiff : cantorTerm n i y k₀ < dom k₀ := by
    dsimp only [cantorTerm, dom]
    have hlt : ((y k₀ i : ℕ) : ℝ) < ((2 ^ n i - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ n i := Nat.one_le_two_pow
      exact_mod_cast (by omega : (y k₀ i : ℕ) < 2 ^ n i - 1)
    rw [zero_add]
    exact mul_lt_mul_of_pos_right hlt (by positivity)
  have hdom_sum : Summable dom := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
    dsimp only [dom]
    have h1 : ((2 ^ n i - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n i := by
      exact_mod_cast Nat.sub_le (2 ^ n i) 1
    have h2 : (2 : ℝ) ^ (-(((0 + k + 1) * n i : ℕ) : ℤ)) ≤
        ((2 : ℝ) ^ n i)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
      rw [zero_add, zpow_neg, zpow_natCast, show (k + 1) * n i = n i + k * n i by ring,
        pow_add, mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
        (Nat.le_mul_of_pos_right k (hn i)))
    calc ((2 ^ n i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((0 + k + 1) * n i : ℕ) : ℤ))
        ≤ (2 : ℝ) ^ n i * (((2 : ℝ) ^ n i)⁻¹ * ((2 : ℝ)⁻¹) ^ k) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((2 : ℝ)⁻¹) ^ k := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hlt_tsum : cantorEval n y i < ∑' k : ℕ, dom k := by
    rw [cantorEval_apply]
    refine Summable.tsum_lt_tsum (fun k ↦ ?_) hdiff (summable_cantorTerm hn i y) hdom_sum
    dsimp only [cantorTerm, dom]
    have hle : (y k i : ℕ) ≤ 2 ^ n i - 1 := Nat.le_pred_of_lt (y k i).isLt
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  have hsum1 : (∑' k : ℕ, dom k) = 1 := by
    simpa [dom] using cantorEval_tail_sum hn i 0
  linarith

/-- For `x ∈ halfOpenUnitCube d`, `cantorSection n x ∈ goodSet n`. -/
lemma cantorSection_mem_goodSet {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenUnitCube d) :
    cantorSection n x ∈ goodSet n := by
  intro i M
  by_contra hno; push Not at hno
  have hdigit : ∀ k ≥ M, (cantorSection n x k i : ℕ) = 2 ^ n i - 1 := fun k hk ↦ by
    have hlt := (cantorSection n x k i).isLt
    have hge := hno k hk
    omega
  let v := CantorNode.ofPoint n M (cantorSection n x)
  have hx_mem : x ∈ v.toAnisoBox.toSet n :=
    (cantorSection_mem_iff n v hx).mp (CantorNode.mem_ofPoint n M _)
  have hxi := hx_mem i
  simp only [mem_Ico] at hxi
  have heq_eval : x i = (cantorEval n (cantorSection n x)) i :=
    congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p i) (cantorEval_cantorSection hn hx).symm
  rw [heq_eval, cantorEval_apply, ← (summable_cantorTerm hn i _).sum_add_tsum_nat_add M] at hxi
  have hhead : (∑ k ∈ Finset.range M, cantorTerm n i (cantorSection n x) k) =
      v.toAnisoBox.origin n i := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ cantorTerm n i (cantorSection n x) k)]
    dsimp only [CantorNode.toAnisoBox, AnisoBox.origin_apply, AnisoBox.sideLen_def,
      CantorNode.boxCoord, v, CantorNode.ofPoint]
    rw [Int.cast_natCast, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cantorTerm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hk : k.1 < M := k.2
    have hpow : ((2 : ℝ) ^ (n i * (M - 1 - k.1))) *
        (2 : ℝ) ^ (-(n i : ℤ) * (M : ℤ)) =
        (2 : ℝ) ^ (-(((k.1 + 1) * n i : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1
      have hsub : ((M - 1 - k.1 : ℕ) : ℤ) = (M : ℤ) - 1 - (k.1 : ℤ) := by omega
      rw [Nat.cast_mul, hsub]; push_cast; ring
    rw [mul_assoc, hpow]; push_cast; rfl
  have htail : (∑' k : ℕ, cantorTerm n i (cantorSection n x) (k + M)) =
      v.toAnisoBox.sideLen n i := by
    have hfun : (fun k : ℕ ↦ cantorTerm n i (cantorSection n x) (k + M)) =
        fun k : ℕ ↦ ((2 ^ n i - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(((M + k + 1) * n i : ℕ) : ℤ)) := by
      ext k
      dsimp only [cantorTerm]
      rw [hdigit (k + M) (Nat.le_add_left M k), show k + M + 1 = M + k + 1 by omega]
    rw [hfun, cantorEval_tail_sum hn i M]
    simp only [AnisoBox.sideLen_def, CantorNode.toAnisoBox, v, CantorNode.ofPoint]
    congr 1; push_cast; ring
  rw [hhead, htail] at hxi
  linarith [hxi.2]

private lemma cantorSection_cantorEval_of_mem_goodSet {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    {y : AnisoCantor n} (hy : y ∈ goodSet n) :
    cantorSection n (cantorEval n y) = y := by
  have hx := cantorEval_mem_halfOpenUnitCube_of_mem_goodSet hn hy
  have hmem_box : ∀ m : ℕ, cantorEval n y ∈ (CantorNode.ofPoint n m y).toAnisoBox.toSet n := by
    intro m i
    have hv_mem : y ∈ (CantorNode.ofPoint n m y).toSet := CantorNode.mem_ofPoint n m y
    have he_cl := cantorEval_mem_closure_of_mem hn hv_mem i
    refine ⟨he_cl.1, ?_⟩
    obtain ⟨k₀, hk₀_ge, hk₀⟩ := hy i m
    rw [cantorEval_apply, ← (summable_cantorTerm hn i y).sum_add_tsum_nat_add m]
    have hhead : (∑ k ∈ Finset.range m, cantorTerm n i y k) =
        (CantorNode.ofPoint n m y).toAnisoBox.origin n i := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ cantorTerm n i y k)]
      dsimp only [CantorNode.toAnisoBox, AnisoBox.origin_apply, AnisoBox.sideLen_def,
        CantorNode.boxCoord, CantorNode.ofPoint]
      rw [Int.cast_natCast, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [cantorTerm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hk : k.1 < m := k.2
      have hpow : ((2 : ℝ) ^ (n i * (m - 1 - k.1))) *
          (2 : ℝ) ^ (-(n i : ℤ) * (m : ℤ)) =
          (2 : ℝ) ^ (-(((k.1 + 1) * n i : ℕ) : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 1
        have hsub : ((m - 1 - k.1 : ℕ) : ℤ) = (m : ℤ) - 1 - (k.1 : ℤ) := by omega
        rw [Nat.cast_mul, hsub]; push_cast; ring
      rw [mul_assoc, hpow]; push_cast; rfl
    rw [hhead, add_lt_add_iff_left]
    let t := k₀ - m
    have ht_eq : t + m = k₀ := Nat.sub_add_cancel hk₀_ge
    let dom : ℕ → ℝ := fun k ↦
      ((2 ^ n i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((m + k + 1) * n i : ℕ) : ℤ))
    have hdiff : cantorTerm n i y (t + m) < dom t := by
      dsimp only [cantorTerm, dom]
      rw [ht_eq, show m + t + 1 = k₀ + 1 by omega]
      have hlt : ((y k₀ i : ℕ) : ℝ) < ((2 ^ n i - 1 : ℕ) : ℝ) := by
        have : 1 ≤ 2 ^ n i := Nat.one_le_two_pow
        exact_mod_cast (by omega : (y k₀ i : ℕ) < 2 ^ n i - 1)
      exact mul_lt_mul_of_pos_right hlt (by positivity)
    have hdom_sum : Summable dom := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
      dsimp only [dom]
      have h1 : ((2 ^ n i - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n i := by
        exact_mod_cast Nat.sub_le (2 ^ n i) 1
      have h2 : (2 : ℝ) ^ (-(((m + k + 1) * n i : ℕ) : ℤ)) ≤
          ((2 : ℝ) ^ n i)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
        rw [zpow_neg, zpow_natCast, show (m + k + 1) * n i = n i + (m + k) * n i by ring,
          pow_add, mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [inv_pow]
        exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ (by norm_num)
          (Nat.le_mul_of_pos_right (m + k) (hn i))).trans'
          (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left k m)))
      calc ((2 ^ n i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((m + k + 1) * n i : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ n i * (((2 : ℝ) ^ n i)⁻¹ * ((2 : ℝ)⁻¹) ^ k) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((2 : ℝ)⁻¹) ^ k := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hlt_tsum : (∑' k : ℕ, cantorTerm n i y (k + m)) < ∑' k : ℕ, dom k :=
      Summable.tsum_lt_tsum (fun k ↦ by
        dsimp only [cantorTerm, dom]
        have hle : (y (k + m) i : ℕ) ≤ 2 ^ n i - 1 := Nat.le_pred_of_lt (y _ i).isLt
        rw [show m + k + 1 = k + m + 1 by omega]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity))
        hdiff ((summable_cantorTerm hn i y).comp_injective (add_left_injective m)) hdom_sum
    refine hlt_tsum.trans_eq ?_
    rw [cantorEval_tail_sum hn i m]
    simp only [AnisoBox.sideLen_def, CantorNode.toAnisoBox, CantorNode.ofPoint]
    congr 1; push_cast; ring
  ext m i
  have hsec := (cantorSection_mem_iff n (CantorNode.ofPoint n (m + 1) y) hx).mpr (hmem_box (m + 1))
  have hm := congrArg (fun f : AnisoDigit n ↦ f i) (hsec ⟨m, Nat.lt_succ_self m⟩)
  exact congrArg Fin.val hm

/-- For `y ∈ goodSet n`, `cantorEval n y ∈ v.toAnisoBox.toSet n ↔ y ∈ v.toSet`. -/
lemma cantorEval_mem_toSet_iff_of_mem_goodSet {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    (v : CantorNode n) {y : AnisoCantor n} (hy : y ∈ goodSet n) :
    cantorEval n y ∈ v.toAnisoBox.toSet n ↔ y ∈ v.toSet := by
  have hx := cantorEval_mem_halfOpenUnitCube_of_mem_goodSet hn hy
  rw [← cantorSection_mem_iff n v hx, cantorSection_cantorEval_of_mem_goodSet hn hy]

/-- Any intersection `goodSet n ∩ C` with a closed set `C` is a countable intersection of open
sets (`G_δ`). -/
lemma exists_countable_isOpen_inter_goodSet_inter_closed {d : ℕ} {n : Fin d → ℕ}
    {C : Set (AnisoCantor n)} (hC : IsClosed C) :
    ∃ U : ℕ → Set (AnisoCantor n), (∀ k, IsOpen (U k)) ∧ goodSet n ∩ C = ⋂ k, U k := by
  let U_good : Fin d × ℕ → Set (AnisoCantor n) := fun ⟨i, M⟩ ↦
    ⋃ k ∈ Ici M, {y : AnisoCantor n | (y k i : ℕ) + 1 < 2 ^ n i}
  have hU_good_open : ∀ p, IsOpen (U_good p) := fun ⟨i, M⟩ ↦ by
    refine isOpen_biUnion fun k _ ↦ ?_
    let f : AnisoCantor n → Fin (2 ^ n i) := fun y ↦ y k i
    have hf : Continuous f := (continuous_apply i).comp (continuous_apply k)
    exact (isOpen_discrete {a : Fin (2 ^ n i) | (a : ℕ) + 1 < 2 ^ n i}).preimage hf
  let U_closed : ℕ → Set (AnisoCantor n) := fun m ↦
    ⋃ v ∈ {v : CantorNode n | v.level = m ∧ (C ∩ v.toSet).Nonempty}, v.toSet
  have hU_closed_open : ∀ m, IsOpen (U_closed m) := fun m ↦
    isOpen_biUnion fun v _ ↦ v.isOpen_toSet
  have hgood_eq : goodSet n = ⋂ p : Fin d × ℕ, U_good p := by
    ext y; simp [goodSet, U_good]
  have hC_eq : C = ⋂ m : ℕ, U_closed m := by
    apply Subset.antisymm
    · intro y hyC
      refine mem_iInter.mpr fun m ↦ mem_iUnion₂.mpr
        ⟨CantorNode.ofPoint n m y, ⟨rfl, y, hyC, CantorNode.mem_ofPoint n m y⟩,
          CantorNode.mem_ofPoint n m y⟩
    · intro y hyU
      by_contra hyC
      obtain ⟨m, hm⟩ := CantorNode.exists_isOpen_basis_of_isOpen hC.isOpen_compl hyC
      obtain ⟨v, ⟨hvl, x, hxC, hxv⟩, hyv⟩ := mem_iUnion₂.mp (mem_iInter.mp hyU m)
      have heq := CantorNode.eq_of_level_eq_of_mem hvl hyv (CantorNode.mem_ofPoint n m y)
      rw [heq] at hxv
      exact hm hxv hxC
  obtain ⟨e, he⟩ := exists_surjective_nat ((Fin d × ℕ) ⊕ ℕ)
  refine ⟨fun k ↦ Sum.elim U_good U_closed (e k), fun k ↦ ?_, ?_⟩
  · rcases hek : e k with p | m
    · simpa [hek] using hU_good_open p
    · simpa [hek] using hU_closed_open m
  · rw [hgood_eq, hC_eq]
    ext y
    simp only [mem_inter_iff, mem_iInter]
    constructor
    · intro ⟨h1, h2⟩ k
      cases hk : e k with
      | inl p => simpa [hk] using h1 p
      | inr m => simpa [hk] using h2 m
    · intro h
      refine ⟨fun p ↦ ?_, fun m ↦ ?_⟩
      · obtain ⟨k, hk⟩ := he (Sum.inl p)
        simpa [hk] using h k
      · obtain ⟨k, hk⟩ := he (Sum.inr m)
        simpa [hk] using h k

end CantorMaps

end Papers.arxiv_2304_02882
