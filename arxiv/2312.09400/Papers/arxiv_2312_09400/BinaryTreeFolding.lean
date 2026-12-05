module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Hatami, Kaave Hosseini, Shachar
   Lovett, Anthony Ostuni, "Refuting approaches to the log-rank conjecture for XOR functions",
   arXiv:2312.09400, https://arxiv.org/abs/2312.09400. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09400.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Subcube
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full binary decision tree folding bounds and refutation of Mande–Sanyal (Section 4)

This module formalizes Section 4 (`sec:many`) and Theorem 1.5 (`thm:mainthm`) of
`arXiv:2312.09400`, refuting Conjecture 1.4 (`conj:manydir`, Mande–Sanyal 2020):
* The full binary decision tree `fullBinaryTreeFn` of depth `d` on `n = 2^d - 1` variables
  (indexed canonically by `TreeNode d := Σ r : Fin d, Fin r → Bool` and transported to
  `Fin (2^d - 1)` via `treeNodeEquiv d`), with its leaf-sum expansion Eq. (1) (`fsum`),
  sibling-leaf cancellation, and exact Fourier support
  `𝒮 = ⋃_w {s ⊆ P_w : bottomNode w ∈ s}` of size `|𝒮| = 2 ^ (2 * (d - 1))`.
* **Claim 4.2 (`lcaDepth_ge_of_foldingSize_ge`)**: if `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≥ 2^(k+2)` for
  `γ₁, γ₂ ∈ 𝒮` with distinct bottom nodes, then the lowest common ancestor of their root-to-leaf
  paths lies at depth at least `k`.
* **Theorem 4.1 (`quantifiedMain`, `thm:quantifiedMain`)**: for every `d : ℕ` and `n = 2^d - 1`,
  there exists `f : 𝔽₂ⁿ → {-1, 1}` with
  `Pr_{γ₁, γ₂ ∈ 𝒮}[|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≥ 2^(k+2)] ≤ 2^(-k) + 2^(1-d)` for all `k ≥ 1`.
* **Theorem 1.5 (`mainTheorem`, `thm:mainthm`)**: uniform tail bound
  `Pr_{γ₁, γ₂ ∈ 𝒮}[|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| > k] ≤ 6 / k` for all `k ≥ 1` and infinitely many `n`,
  proved by also bounding the same-bottom-node event cleanly.
* **Refutation of Conjecture 1.4 (`not_mandeSanyalConjecture`)**: `¬ mandeSanyalConjecture`.
* **Section 5 (`sec:conc`)**: `fullBinaryTreeFn` has parity decision tree depth at most `d`.

## Main definitions

* `Papers.arxiv_2312_09400.TreeNode`: internal nodes of the depth-`d` full binary tree.
* `Papers.arxiv_2312_09400.fullBinaryTreeFn`: the Section 4 Boolean function on `TreeNode (m+1)`.
* `Papers.arxiv_2312_09400.lcaDepth`: depth of the lowest common ancestor of two distinct paths.

## Main results

* `Papers.arxiv_2312_09400.fullBinaryTreeFn_eq_leaf_sum`: Equation (1) (`fsum`).
* `Papers.arxiv_2312_09400.mem_fourierSupport_fullBinaryTreeFn_iff`: exact Fourier support `𝒮`.
* `Papers.arxiv_2312_09400.lcaDepth_ge_of_foldingSize_ge`: **Claim 4.2**.
* `Papers.arxiv_2312_09400.quantifiedMain`: **Theorem 4.1 (`thm:quantifiedMain`)**.
* `Papers.arxiv_2312_09400.mainTheorem`: **Theorem 1.5 (`thm:mainthm`)**.
* `Papers.arxiv_2312_09400.not_mandeSanyalConjecture`: refutation of **Conjecture 1.4**.
-/

public section

namespace Papers.arxiv_2312_09400

open Finset Cslib.BitString
open scoped BigOperators

/-! ### Internal nodes and paths of a full binary tree of depth `d` -/

/-- The internal nodes of a full binary tree of depth `d`: pairs `(r, p)` where `r : Fin d` is the
depth (with root at depth `0`) and `p : Fin r → Bool` records the left/right turns from the root. -/
abbrev TreeNode (d : ℕ) : Type :=
  Σ r : Fin d, Fin r → Bool

/-- A full binary tree of depth `d` has `2^d - 1` internal nodes. -/
theorem card_treeNode (d : ℕ) : Fintype.card (TreeNode d) = 2 ^ d - 1 := by
  rw [Fintype.card_sigma]
  have h1 : (∑ r : Fin d, Fintype.card (Fin r → Bool)) = ∑ r ∈ Finset.range d, 2 ^ r := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun r => 2 ^ r) d
  rw [h1]
  clear h1
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Canonical bijection between `TreeNode d` and `Fin (2 ^ d - 1)`. -/
noncomputable def treeNodeEquiv (d : ℕ) : TreeNode d ≃ Fin (2 ^ d - 1) :=
  Fintype.equivFinOfCardEq (card_treeNode d)

/-- The bottom-level internal node (at depth `m`) specified by turn sequence `w : Fin m → Bool`. -/
def bottomNode {m : ℕ} (w : Fin m → Bool) : TreeNode (m + 1) :=
  ⟨Fin.last m, w⟩

/-- The strict ancestor of bottom node `w : Fin m → Bool` at depth `r : Fin m`. -/
def ancestorNode {m : ℕ} (w : Fin m → Bool) (r : Fin m) : TreeNode (m + 1) :=
  ⟨r.castSucc, fun j : Fin r => w ⟨j.val, lt_trans j.isLt r.isLt⟩⟩

/-- The `m` strict ancestors of `w` along the root-to-`w` path. -/
def ancSet {m : ℕ} (w : Fin m → Bool) : Finset (TreeNode (m + 1)) :=
  Finset.univ.image (ancestorNode w)

/-- The full root-to-`w` path `P_w = ancSet w ∪ {bottomNode w}` of `m + 1` internal nodes. -/
def pathSet {m : ℕ} (w : Fin m → Bool) : Finset (TreeNode (m + 1)) :=
  insert (bottomNode w) (ancSet w)

private theorem ancestorNode_ne_bottomNode {m : ℕ} (w w' : Fin m → Bool) (r : Fin m) :
    ancestorNode w r ≠ bottomNode w' := by
  intro h
  have hr : r.castSucc = Fin.last m := congrArg Sigma.fst h
  have hval := congrArg Fin.val hr
  simp only [Fin.val_castSucc, Fin.val_last] at hval
  exact ne_of_lt r.isLt hval

private theorem bottomNode_injective {m : ℕ} : Function.Injective (bottomNode (m := m)) := by
  intro w₁ w₂ h
  have h' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact h'

private theorem bottomNode_notMem_ancSet {m : ℕ} (w w' : Fin m → Bool) :
    bottomNode w' ∉ ancSet w := by
  simp only [ancSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro r hr
  exact ancestorNode_ne_bottomNode w w' r hr

private theorem bottomNode_mem_pathSet_iff {m : ℕ} (w w' : Fin m → Bool) :
    bottomNode w' ∈ pathSet w ↔ w' = w := by
  simp only [pathSet, Finset.mem_insert, bottomNode_notMem_ancSet, or_false]
  exact bottomNode_injective.eq_iff

private theorem ancestorNode_injective {m : ℕ} (w : Fin m → Bool) :
    Function.Injective (ancestorNode w) := by
  intro r₁ r₂ h
  have hr : r₁.castSucc = r₂.castSucc := congrArg Sigma.fst h
  exact Fin.castSucc_injective m hr

private theorem card_ancSet {m : ℕ} (w : Fin m → Bool) : (ancSet w).card = m := by
  rw [ancSet, Finset.card_image_of_injective _ (ancestorNode_injective w), Finset.card_univ,
    Fintype.card_fin]

private theorem ancestorNode_eq_iff {m : ℕ} {w₁ w₂ : Fin m → Bool} {r₁ r₂ : Fin m} :
    ancestorNode w₁ r₁ = ancestorNode w₂ r₂ ↔
      r₁ = r₂ ∧ ∀ j : Fin m, j < r₁ → w₁ j = w₂ j := by
  constructor
  · intro h
    have hr : r₁ = r₂ := Fin.castSucc_injective m (congrArg Sigma.fst h)
    subst hr
    refine ⟨rfl, fun j hj => ?_⟩
    have hf : (fun i : Fin r₁ => w₁ ⟨i.val, lt_trans i.isLt r₁.isLt⟩) =
        (fun i : Fin r₁ => w₂ ⟨i.val, lt_trans i.isLt r₁.isLt⟩) :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrFun hf ⟨j.val, hj⟩
  · rintro ⟨rfl, hpre⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
    exact hpre ⟨j.val, lt_trans j.isLt r₁.isLt⟩ j.isLt

/-! ### Full binary decision tree evaluation, Equation (1), and Fourier support -/

/-- Turn sequence of length `r ≤ m` reached by following input `x` from the root. -/
def reachPrefix (m : ℕ) (x : TreeNode (m + 1) → ZMod 2) :
    (r : ℕ) → r ≤ m → (Fin r → Bool)
  | 0, _ => Fin.elim0
  | r + 1, hr =>
      let prev := reachPrefix m x r (Nat.le_of_succ_le hr)
      Fin.snoc prev (bitEquiv (x ⟨⟨r, by omega⟩, prev⟩))

/-- The bottom-level internal node reached by input `x` in the depth-`(m+1)` full binary tree. -/
def reachBottom (m : ℕ) (x : TreeNode (m + 1) → ZMod 2) : Fin m → Bool :=
  reachPrefix m x m le_rfl

/-- The leaf `∈ Fin (m + 1) → Bool` reached by input `x` (extending `reachBottom m x` by the bit
at the reached bottom-level internal node). -/
def reachLeaf (m : ℕ) (x : TreeNode (m + 1) → ZMod 2) : Fin (m + 1) → Bool :=
  Fin.snoc (reachBottom m x) (bitEquiv (x (bottomNode (reachBottom m x))))

/-- The Section 4 full binary decision tree function of depth `m + 1` on `TreeNode (m + 1)`:
reaches bottom node `w = reachBottom m x` and outputs `-1` if `x_w = 0` and `+1` if `x_w = 1`. -/
def fullBinaryTreeFn (m : ℕ) (x : TreeNode (m + 1) → ZMod 2) : ℝ :=
  -chi (Pi.single (bottomNode (reachBottom m x)) 1) x

/-- `fullBinaryTreeFn m` takes values in `{-1, 1}`. -/
theorem fullBinaryTreeFn_isBooleanSign (m : ℕ) : IsBooleanSign (fullBinaryTreeFn m) := by
  rw [isBooleanSign_iff]
  intro x
  rw [fullBinaryTreeFn, chi_single]
  rcases zmod2_eq_zero_or_one (x (bottomNode (reachBottom m x))) with h | h
  · left; simp [h]
  · right; simp [h, show (1 : ZMod 2).val = 1 from rfl]

/-- **Equation (1) (`fsum`)**: `fullBinaryTreeFn m` is the signed sum of its `2^(m+1)` leaf
indicators, where leaf `l` has sign `+1` if its final turn is `true` (`1`) and `-1` if `false`
(`0`). -/
theorem fullBinaryTreeFn_eq_leaf_sum (m : ℕ) (x : TreeNode (m + 1) → ZMod 2) :
    fullBinaryTreeFn m x =
      ∑ l : Fin (m + 1) → Bool,
        (if l (Fin.last m) then (1 : ℝ) else -1) *
          (if reachLeaf m x = l then (1 : ℝ) else 0) := by
  rw [Finset.sum_eq_single (reachLeaf m x)]
  · simp only [↓reduceIte, mul_one, reachLeaf, Fin.snoc_last, fullBinaryTreeFn, chi_single]
    rcases zmod2_eq_zero_or_one (x (bottomNode (reachBottom m x))) with h | h
    · simp [h, bitEquiv]
    · simp [h, bitEquiv, show (1 : ZMod 2).val = 1 from rfl]
  · intro l _ hne
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Sibling-leaf cancellation (L451–455): grouping each pair of sibling leaves adjacent to bottom
node `w` yields `f(x) = ∑_w (-𝟙_{reachBottom x = w}) * χ_{w}(x)`. -/
theorem fullBinaryTreeFn_eq_bottom_sum (m : ℕ) (x : TreeNode (m + 1) → ZMod 2) :
    fullBinaryTreeFn m x =
      ∑ w : Fin m → Bool,
        -(if reachBottom m x = w then (1 : ℝ) else 0) * chi (Pi.single (bottomNode w) 1) x := by
  rw [Finset.sum_eq_single (reachBottom m x)]
  · simp [fullBinaryTreeFn]
  · intro w _ hne
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem reachPrefix_eq_iff (m : ℕ) (x : TreeNode (m + 1) → ZMod 2) (w : Fin m → Bool) :
    ∀ (r : ℕ) (hr : r ≤ m),
      (∀ j : Fin r, reachPrefix m x r hr j = w ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) ↔
        ∀ j : Fin r, bitEquiv (x (ancestorNode w ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)) =
          w ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := by
  intro r
  induction r with
  | zero =>
    intro hr
    constructor <;> intro _ j <;> exact Fin.elim0 j
  | succ r ih =>
    intro hr
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    have hih := ih hr'
    constructor
    · intro hall
      have hprev : ∀ j : Fin r, reachPrefix m x r hr' j = w ⟨j.val, lt_of_lt_of_le j.isLt hr'⟩ := by
        intro j
        have hj := hall j.castSucc
        simpa only [reachPrefix, Fin.snoc_castSucc, Fin.val_castSucc] using hj
      have hprev_bits := hih.mp hprev
      intro j
      refine Fin.lastCases ?_ (fun i => hprev_bits i) j
      have hlast := hall (Fin.last r)
      simp only [reachPrefix, Fin.snoc_last, Fin.val_last] at hlast ⊢
      have hnode : (⟨⟨r, by omega⟩, reachPrefix m x r hr'⟩ : TreeNode (m + 1)) =
          ancestorNode w ⟨r, hr⟩ := by
        refine Sigma.ext (by ext; simp [ancestorNode]) (heq_of_eq (funext fun i => hprev i))
      simpa only [hnode] using hlast
    · intro hall
      have hprev_bits : ∀ j : Fin r,
          bitEquiv (x (ancestorNode w ⟨j.val, lt_of_lt_of_le j.isLt hr'⟩)) =
            w ⟨j.val, lt_of_lt_of_le j.isLt hr'⟩ := fun j => hall j.castSucc
      have hprev := hih.mpr hprev_bits
      intro j
      refine Fin.lastCases ?_
        (fun i => by simpa only [reachPrefix, Fin.snoc_castSucc, Fin.val_castSucc] using hprev i) j
      have hlast := hall (Fin.last r)
      simp only [reachPrefix, Fin.snoc_last, Fin.val_last] at hlast ⊢
      have hnode : (⟨⟨r, by omega⟩, reachPrefix m x r hr'⟩ : TreeNode (m + 1)) =
          ancestorNode w ⟨r, hr⟩ := by
        refine Sigma.ext (by ext; simp [ancestorNode]) (heq_of_eq (funext fun i => hprev i))
      simpa only [hnode] using hlast

/-- An input `x` reaches bottom node `w` iff it matches `w`'s turns at every strict ancestor of
`w`. -/
theorem reachBottom_eq_iff (m : ℕ) (x : TreeNode (m + 1) → ZMod 2) (w : Fin m → Bool) :
    reachBottom m x = w ↔ ∀ r : Fin m, bitEquiv (x (ancestorNode w r)) = w r := by
  have h := reachPrefix_eq_iff m x w m le_rfl
  constructor
  · intro heq r
    have h1 : ∀ j : Fin m, reachPrefix m x m le_rfl j = w j := fun j => congrFun heq j
    exact h.mp h1 r
  · intro hall
    funext j
    exact h.mpr hall j

/-- Target bit-assignment along the strict ancestors of `w`. -/
private def pathTarget {m : ℕ} (w : Fin m → Bool) (u : TreeNode (m + 1)) : Bool :=
  if h : u.1.val < m then w ⟨u.1.val, h⟩ else false

private theorem reachBottom_eq_iff_agree {m : ℕ} (x : TreeNode (m + 1) → ZMod 2)
    (w : Fin m → Bool) :
    reachBottom m x = w ↔
      ∀ u ∈ ancSet w, (toZModSpace (TreeNode (m + 1))).symm x u = pathTarget w u := by
  rw [reachBottom_eq_iff]
  constructor
  · intro h u hu
    rw [ancSet, Finset.mem_image] at hu
    obtain ⟨r, _, rfl⟩ := hu
    simp only [toZModSpace_symm_apply, pathTarget, ancestorNode, Fin.val_castSucc, r.isLt,
      ↓reduceDIte, Fin.eta]
    exact h r
  · intro h r
    have hu := h (ancestorNode w r) (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    simpa only [toZModSpace_symm_apply, pathTarget, ancestorNode, Fin.val_castSucc, r.isLt,
      ↓reduceDIte, Fin.eta] using hu

/-- Fourier coefficient of the indicator `𝟙_{reachBottom m x = w}` using
`Cslib.BitString.fourierCoeff_ite_forall_mem_eq`. -/
private theorem fourierCoeff_reachBottom_eq {m : ℕ} (w : Fin m → Bool)
    (α : TreeNode (m + 1) → ZMod 2) :
    fourierCoeff (fun x => if reachBottom m x = w then (1 : ℝ) else 0) α =
      if vecSupport α ⊆ ancSet w then
        Cslib.BitString.chi ℝ (vecSupport α) (pathTarget w) / (2 : ℝ) ^ m
      else 0 := by
  rw [fourierCoeff_eq_bitString_fourierCoeff]
  have hfun : (fun b : TreeNode (m + 1) → Bool =>
      if reachBottom m (toZModSpace (TreeNode (m + 1)) b) = w then (1 : ℝ) else 0) =
      fun b => if ∀ u ∈ ancSet w, b u = pathTarget w u then (1 : ℝ) else 0 := by
    funext b
    have hiff := reachBottom_eq_iff_agree (toZModSpace (TreeNode (m + 1)) b) w
    simp only [LinearEquiv.symm_apply_apply] at hiff
    exact if_congr hiff rfl rfl
  rw [hfun, Cslib.BitString.fourierCoeff_ite_forall_mem_eq, card_ancSet]

private theorem vecSupport_add_single_subset_ancSet_iff {m : ℕ} (w : Fin m → Bool)
    (α : TreeNode (m + 1) → ZMod 2) :
    vecSupport (α + Pi.single (bottomNode w) 1) ⊆ ancSet w ↔
      bottomNode w ∈ vecSupport α ∧ vecSupport α ⊆ pathSet w := by
  constructor
  · intro hsub
    have hbw : bottomNode w ∈ vecSupport α := by
      by_contra hnot
      have h1 : bottomNode w ∈ vecSupport (α + Pi.single (bottomNode w) 1) := by
        rw [mem_vecSupport, Pi.add_apply, Pi.single_eq_same]
        rcases zmod2_eq_zero_or_one (α (bottomNode w)) with h0 | h1
        · simp [h0]
        · exact absurd (mem_vecSupport.mpr h1) hnot
      exact bottomNode_notMem_ancSet w w (hsub h1)
    refine ⟨hbw, fun u hu => ?_⟩
    by_cases hub : u = bottomNode w
    · subst hub; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply hsub
      rw [mem_vecSupport, Pi.add_apply, Pi.single_eq_of_ne hub, add_zero]
      exact mem_vecSupport.mp hu
  · rintro ⟨hbw, hsub⟩ u hu
    rw [mem_vecSupport, Pi.add_apply] at hu
    by_cases hub : u = bottomNode w
    · subst hub
      rw [mem_vecSupport.mp hbw, Pi.single_eq_same, zmod2_add_self] at hu
      exact absurd hu (by decide)
    · rw [Pi.single_eq_of_ne hub, add_zero] at hu
      have hup := hsub (mem_vecSupport.mpr hu)
      rw [pathSet, Finset.mem_insert] at hup
      exact hup.resolve_left hub

/-- Exact Fourier support of `fullBinaryTreeFn m` (Equation on L459):
`α ∈ 𝒮` iff there is a (unique) bottom node `w` such that `bottomNode w ∈ vecSupport α` and
`vecSupport α ⊆ pathSet w`. -/
theorem mem_fourierSupport_fullBinaryTreeFn_iff {m : ℕ} (α : TreeNode (m + 1) → ZMod 2) :
    α ∈ fourierSupport (fullBinaryTreeFn m) ↔
      ∃ w : Fin m → Bool, bottomNode w ∈ vecSupport α ∧ vecSupport α ⊆ pathSet w := by
  have hcoeff : fourierCoeff (fullBinaryTreeFn m) α =
      ∑ w : Fin m → Bool,
        -(fourierCoeff (fun x => if reachBottom m x = w then (1 : ℝ) else 0)
            (α + Pi.single (bottomNode w) 1)) := by
    have hfun : fullBinaryTreeFn m =
        fun x => ∑ w : Fin m → Bool,
          (-1 : ℝ) * ((if reachBottom m x = w then (1 : ℝ) else 0) *
            chi (Pi.single (bottomNode w) 1) x) := by
      funext x
      rw [fullBinaryTreeFn_eq_bottom_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hfun, fourierCoeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [fourierCoeff_const_mul, fourierCoeff_mul_chi]
    ring
  rw [mem_fourierSupport, hcoeff]
  simp only [fourierCoeff_reachBottom_eq, vecSupport_add_single_subset_ancSet_iff]
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    refine Finset.sum_eq_zero fun w _ => ?_
    have hcond : ¬ (bottomNode w ∈ vecSupport α ∧ vecSupport α ⊆ pathSet w) :=
      fun ⟨h1, h2⟩ => hnone w h1 h2
    simp only [hcond, ↓reduceIte, neg_zero]
  · rintro ⟨w, hbw, hsub⟩
    rw [Finset.sum_eq_single w]
    · simp only [hbw, hsub, and_self, ↓reduceIte, neg_ne_zero]
      refine div_ne_zero ?_ (by positivity)
      intro h0
      have h1 := Cslib.BitString.abs_chi (vecSupport (α + Pi.single (bottomNode w) 1))
        (pathTarget w)
      rw [h0, abs_zero] at h1
      norm_num at h1
    · intro w' _ hne
      have hnot : ¬ (bottomNode w' ∈ vecSupport α ∧ vecSupport α ⊆ pathSet w') := by
        rintro ⟨hbw', _⟩
        have hw' := (bottomNode_mem_pathSet_iff w w').mp (hsub hbw')
        exact hne hw'
      simp only [hnot, ↓reduceIte, neg_zero]
    · intro hw; exact absurd (Finset.mem_univ w) hw

/-- Bijection between `fourierSupport (fullBinaryTreeFn m)` and `(Fin m → Bool) × (Fin m → Bool)`:
each `γ ∈ 𝒮` is uniquely specified by its bottom node `w : Fin m → Bool` and the subset of
ancestor depths `a : Fin m → Bool` included in `vecSupport γ`. -/
def supportCode {m : ℕ} (w a : Fin m → Bool) : TreeNode (m + 1) → ZMod 2 :=
  finsetToVec (insert (bottomNode w) ((Finset.univ.filter fun r : Fin m => a r = true).image
    (ancestorNode w)))

private theorem supportCode_mem_fourierSupport {m : ℕ} (w a : Fin m → Bool) :
    supportCode w a ∈ fourierSupport (fullBinaryTreeFn m) := by
  rw [mem_fourierSupport_fullBinaryTreeFn_iff]
  refine ⟨w, ?_, ?_⟩
  · simp [supportCode]
  · rw [supportCode, vecSupport_finsetToVec, pathSet]
    refine Finset.insert_subset_insert _ ?_
    exact Finset.image_subset_image (Finset.filter_subset _ _)

private theorem bottomNode_mem_supportCode_iff {m : ℕ} (w a w' : Fin m → Bool) :
    bottomNode w' ∈ vecSupport (supportCode w a) ↔ w' = w := by
  rw [supportCode, vecSupport_finsetToVec, Finset.mem_insert]
  constructor
  · rintro (heq | himg)
    · exact bottomNode_injective heq
    · exfalso
      rw [Finset.mem_image] at himg
      obtain ⟨r, _, hr⟩ := himg
      exact ancestorNode_ne_bottomNode w w' r hr
  · rintro rfl; exact Or.inl rfl

private theorem ancestorNode_mem_supportCode_iff {m : ℕ} (w a : Fin m → Bool) (r : Fin m) :
    ancestorNode w r ∈ vecSupport (supportCode w a) ↔ a r = true := by
  rw [supportCode, vecSupport_finsetToVec, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (heq | ⟨r', hr', heq⟩)
    · exact absurd heq (ancestorNode_ne_bottomNode w w r)
    · have := ancestorNode_injective w heq
      subst this
      exact (Finset.mem_filter.mp hr').2
  · intro hr
    right
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩

private theorem supportCode_injective {m : ℕ} :
    Function.Injective (fun p : (Fin m → Bool) × (Fin m → Bool) => supportCode p.1 p.2) := by
  rintro ⟨w₁, a₁⟩ ⟨w₂, a₂⟩ h
  dsimp only at h
  have hw : w₁ = w₂ := (bottomNode_mem_supportCode_iff w₂ a₂ w₁).mp
    (h ▸ (bottomNode_mem_supportCode_iff w₁ a₁ w₁).mpr rfl)
  subst hw
  refine Prod.ext rfl (funext fun r => ?_)
  have hr : a₁ r = true ↔ a₂ r = true := by
    rw [← ancestorNode_mem_supportCode_iff w₁ a₁ r, h, ancestorNode_mem_supportCode_iff w₁ a₂ r]
  cases ha1 : a₁ r <;> cases ha2 : a₂ r <;> simp_all

private theorem supportCode_surjective {m : ℕ} {γ : TreeNode (m + 1) → ZMod 2}
    (hγ : γ ∈ fourierSupport (fullBinaryTreeFn m)) :
    ∃ p : (Fin m → Bool) × (Fin m → Bool), supportCode p.1 p.2 = γ := by
  rw [mem_fourierSupport_fullBinaryTreeFn_iff] at hγ
  obtain ⟨w, hbw, hsub⟩ := hγ
  let a : Fin m → Bool := fun r => decide (ancestorNode w r ∈ vecSupport γ)
  refine ⟨(w, a), ?_⟩
  rw [← finsetToVec_vecSupport γ, supportCode]
  congr 1
  ext u
  constructor
  · intro hu
    rw [Finset.mem_insert, Finset.mem_image] at hu
    rcases hu with rfl | ⟨r, hr, rfl⟩
    · exact hbw
    · rw [Finset.mem_filter] at hr
      simpa [a] using hr.2
  · intro hu
    have hup := hsub hu
    rw [pathSet, Finset.mem_insert, ancSet, Finset.mem_image] at hup
    rcases hup with rfl | ⟨r, _, rfl⟩
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp only [a, decide_eq_true_iff]; exact hu⟩, rfl⟩

/-- The Fourier support `𝒮` of `fullBinaryTreeFn m` has exact cardinality `2 ^ (2 * m)`. -/
theorem card_fourierSupport_fullBinaryTreeFn (m : ℕ) :
    (fourierSupport (fullBinaryTreeFn m)).card = 2 ^ (2 * m) := by
  have hbij : (fourierSupport (fullBinaryTreeFn m)).card =
      Fintype.card ((Fin m → Bool) × (Fin m → Bool)) := by
    refine (Finset.card_bij (fun p _ => supportCode p.1 p.2)
      (fun p _ => supportCode_mem_fourierSupport p.1 p.2)
      (fun _ _ _ _ h => supportCode_injective h)
      (fun γ hγ => by
        obtain ⟨p, hp⟩ := supportCode_surjective hγ
        exact ⟨p, Finset.mem_univ _, hp⟩)).symm
  rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ← pow_add, two_mul]

/-- The unique bottom node `𝒩(γ)` belonging to `γ ∈ 𝒮`. -/
noncomputable def bottomOfSupport {m : ℕ} (γ : TreeNode (m + 1) → ZMod 2) : Fin m → Bool :=
  if h : ∃ w : Fin m → Bool, bottomNode w ∈ vecSupport γ then h.choose else fun _ => false

private theorem bottomOfSupport_supportCode {m : ℕ} (w a : Fin m → Bool) :
    bottomOfSupport (supportCode w a) = w := by
  have hex : ∃ w' : Fin m → Bool, bottomNode w' ∈ vecSupport (supportCode w a) :=
    ⟨w, (bottomNode_mem_supportCode_iff w a w).mpr rfl⟩
  simp only [bottomOfSupport, hex, ↓reduceDIte]
  exact (bottomNode_mem_supportCode_iff w a hex.choose).mp hex.choose_spec

private theorem supportCode_eq_zero_of_notMem_pathSet {m : ℕ} (w a : Fin m → Bool)
    {x : TreeNode (m + 1)} (hx : x ∉ pathSet w) :
    supportCode w a x = 0 := by
  rcases zmod2_eq_zero_or_one (supportCode w a x) with h0 | h1
  · exact h0
  · exfalso
    obtain ⟨u, hbu, hsubu⟩ := (mem_fourierSupport_fullBinaryTreeFn_iff _).mp
      (supportCode_mem_fourierSupport w a)
    have hu : u = w := (bottomNode_mem_supportCode_iff w a u).mp hbu
    subst hu
    exact hx (hsubu (mem_vecSupport.mpr h1))

/-! ### Claim 4.2: Lowest common ancestor depth and folding size -/

/-- The depth of the lowest common ancestor of two distinct bottom-level paths `w₁ ≠ w₂`
(with the root at depth `0`), i.e., the least coordinate `r : Fin m` where `w₁ r ≠ w₂ r`. -/
def lcaDepth {m : ℕ} {w₁ w₂ : Fin m → Bool} (hne : w₁ ≠ w₂) : ℕ :=
  ((Finset.univ.filter fun j : Fin m => w₁ j ≠ w₂ j).min' (by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)).val

private theorem lcaDepth_congr {m : ℕ} {w₁ w₂ w₁' w₂' : Fin m → Bool}
    (h1 : w₁ = w₁') (h2 : w₂ = w₂') (hne : w₁ ≠ w₂) (hne' : w₁' ≠ w₂') :
    lcaDepth hne = lcaDepth hne' := by
  subst h1; subst h2; rfl

theorem lcaDepth_lt {m : ℕ} {w₁ w₂ : Fin m → Bool} (hne : w₁ ≠ w₂) :
    lcaDepth hne < m :=
  Fin.isLt _

theorem eq_of_lt_lcaDepth {m : ℕ} {w₁ w₂ : Fin m → Bool} (hne : w₁ ≠ w₂)
    {j : Fin m} (hj : j.val < lcaDepth hne) : w₁ j = w₂ j := by
  by_contra hne_j
  have hmem : j ∈ Finset.univ.filter fun i : Fin m => w₁ i ≠ w₂ i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_j⟩
  have hle := Finset.min'_le _ j hmem
  exact not_le.mpr hj hle

theorem ne_at_lcaDepth {m : ℕ} {w₁ w₂ : Fin m → Bool} (hne : w₁ ≠ w₂) :
    w₁ ⟨lcaDepth hne, lcaDepth_lt hne⟩ ≠ w₂ ⟨lcaDepth hne, lcaDepth_lt hne⟩ := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun j : Fin m => w₁ j ≠ w₂ j) (by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

private theorem card_pathSet_inter {m : ℕ} {w₁ w₂ : Fin m → Bool} (hne : w₁ ≠ w₂) :
    (pathSet w₁ ∩ pathSet w₂).card = lcaDepth hne + 1 := by
  let S : Finset (Fin m) := Finset.univ.filter fun r : Fin m => r.val ≤ lcaDepth hne
  have heq : pathSet w₁ ∩ pathSet w₂ = S.image (ancestorNode w₁) := by
    ext u
    simp only [Finset.mem_inter, pathSet, Finset.mem_insert, ancSet, Finset.mem_image,
      Finset.mem_univ, true_and, S, Finset.mem_filter]
    constructor
    · rintro ⟨hu1 | ⟨r₁, rfl⟩, hu2 | ⟨r₂, hr2⟩⟩
      · exact absurd (bottomNode_injective (hu1.symm.trans hu2)) hne
      · exact absurd (hr2.trans hu1) (ancestorNode_ne_bottomNode w₂ w₁ r₂)
      · exact absurd hu2 (ancestorNode_ne_bottomNode w₁ w₂ r₁)
      · obtain ⟨rfl, hpre⟩ := ancestorNode_eq_iff.mp hr2.symm
        refine ⟨r₁, ?_, rfl⟩
        by_contra hgt
        push Not at hgt
        exact ne_at_lcaDepth hne (hpre ⟨lcaDepth hne, lcaDepth_lt hne⟩ hgt)
    · rintro ⟨r, hr, rfl⟩
      refine ⟨Or.inr ⟨r, rfl⟩, Or.inr ⟨r, ?_⟩⟩
      rw [ancestorNode_eq_iff]
      refine ⟨rfl, fun j hj => (eq_of_lt_lcaDepth hne (lt_of_lt_of_le hj hr)).symm⟩
  rw [heq, Finset.card_image_of_injective _ (ancestorNode_injective w₁)]
  have hbij : S.card = (Finset.range (lcaDepth hne + 1)).card := by
    refine Finset.card_bij (fun r _ => (r : ℕ)) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr.2)
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro n hn
      rw [Finset.mem_range] at hn
      refine ⟨⟨n, lt_of_le_of_lt (Nat.le_of_lt_succ hn) (lcaDepth_lt hne)⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hn⟩
  simpa using hbij

/-- Folding size upper bound for two elements of `𝒮` with distinct bottom nodes `w₁ ≠ w₂`:
`|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≤ 2 ^ (lcaDepth hne + 2)`. -/
theorem foldingSize_le_two_pow_lcaDepth_add_two {m : ℕ}
    {γ₁ γ₂ : TreeNode (m + 1) → ZMod 2}
    (hγ₁ : γ₁ ∈ fourierSupport (fullBinaryTreeFn m))
    (hγ₂ : γ₂ ∈ fourierSupport (fullBinaryTreeFn m))
    (hne : bottomOfSupport γ₁ ≠ bottomOfSupport γ₂) :
    foldingSize (fourierSupport (fullBinaryTreeFn m)) γ₁ γ₂ ≤ 2 ^ (lcaDepth hne + 2) := by
  let S := fourierSupport (fullBinaryTreeFn m)
  obtain ⟨⟨w₁, a₁⟩, rfl⟩ := supportCode_surjective hγ₁
  obtain ⟨⟨w₂, a₂⟩, rfl⟩ := supportCode_surjective hγ₂
  dsimp only at hγ₁ hγ₂ hne ⊢
  have hw₁ : bottomOfSupport (supportCode w₁ a₁) = w₁ := bottomOfSupport_supportCode w₁ a₁
  have hw₂ : bottomOfSupport (supportCode w₂ a₂) = w₂ := bottomOfSupport_supportCode w₂ a₂
  have hwne : w₁ ≠ w₂ := by rwa [hw₁, hw₂] at hne
  have hlca : lcaDepth hne = lcaDepth hwne := lcaDepth_congr hw₁ hw₂ hne hwne
  rw [hlca, foldingSize_eq_card_pairs]
  let P := (S ×ˢ S).filter fun p => p.1 + supportCode w₁ a₁ = p.2 + supportCode w₂ a₂
  let inter := pathSet w₁ ∩ pathSet w₂
  let encode (p : (TreeNode (m + 1) → ZMod 2) × (TreeNode (m + 1) → ZMod 2)) :
      Bool × Finset (TreeNode (m + 1)) :=
    (decide (bottomNode w₁ ∈ vecSupport p.1), vecSupport p.1 ∩ inter)
  have hcard_le : P.card ≤ ((Finset.univ : Finset Bool) ×ˢ inter.powerset).card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro p _
      simp only [Finset.mem_coe, encode, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powerset]
      exact Finset.inter_subset_right
    · rintro ⟨β₁, β₂⟩ hp ⟨β₁', β₂'⟩ hp' henc
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at hp hp'
      obtain ⟨⟨⟨hβ₁, hβ₂⟩, hsum⟩, ⟨⟨hβ₁', hβ₂'⟩, hsum'⟩⟩ := And.intro hp hp'
      obtain ⟨⟨u₁, b₁⟩, rfl⟩ := supportCode_surjective hβ₁
      obtain ⟨⟨u₂, b₂⟩, rfl⟩ := supportCode_surjective hβ₂
      obtain ⟨⟨u₁', b₁'⟩, rfl⟩ := supportCode_surjective hβ₁'
      obtain ⟨⟨u₂', b₂'⟩, rfl⟩ := supportCode_surjective hβ₂'
      have hpair_bot : ∀ (v₁ v₂ c₁ c₂ : Fin m → Bool),
          supportCode v₁ c₁ + supportCode w₁ a₁ = supportCode v₂ c₂ + supportCode w₂ a₂ →
          (v₁ = w₁ ∧ v₂ = w₂) ∨ (v₁ = w₂ ∧ v₂ = w₁) := by
        intro v₁ v₂ c₁ c₂ heq
        have hat (z : Fin m → Bool) :
            supportCode v₁ c₁ (bottomNode z) + supportCode v₂ c₂ (bottomNode z) =
              supportCode w₁ a₁ (bottomNode z) + supportCode w₂ a₂ (bottomNode z) := by
          have h1 := congrFun heq (bottomNode z)
          simp only [Pi.add_apply] at h1
          have hcancel : ∀ x y z w : ZMod 2, x + y = z + w → x + z = y + w := by
            intro x y z w hxy
            rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one w with rfl | rfl <;>
              revert hxy <;> decide
          exact hcancel _ _ _ _ h1
        have heval (v c z : Fin m → Bool) :
            supportCode v c (bottomNode z) = if z = v then 1 else 0 := by
          by_cases hzv : z = v
          · simp only [hzv, ↓reduceIte]
            exact mem_vecSupport.mp ((bottomNode_mem_supportCode_iff v c v).mpr rfl)
          · simp only [hzv, ↓reduceIte]
            exact supportCode_eq_zero_of_notMem_pathSet v c
              (by rwa [bottomNode_mem_pathSet_iff])
        have h1 := hat w₁
        have h2 := hat w₂
        simp only [heval, ↓reduceIte, hwne, hwne.symm, add_zero, zero_add] at h1 h2
        by_cases hvw1 : w₁ = v₁
        · subst hvw1
          left
          refine ⟨rfl, ?_⟩
          by_contra hne2
          simp only [Ne.symm hne2, hwne.symm, ↓reduceIte, add_zero] at h2
          exact (by decide : (0 : ZMod 2) ≠ 1) h2
        · right
          have hv2 : w₁ = v₂ := by
            by_contra hvw2
            simp only [hvw1, hvw2, ↓reduceIte, add_zero] at h1
            exact (by decide : (0 : ZMod 2) ≠ 1) h1
          subst hv2
          refine ⟨?_, rfl⟩
          by_contra hne1
          simp only [Ne.symm hne1, hwne.symm, ↓reduceIte, add_zero] at h2
          exact (by decide : (0 : ZMod 2) ≠ 1) h2
      have hsame_u : u₁ = u₁' ∧ u₂ = u₂' := by
        have hdec : (bottomNode w₁ ∈ vecSupport (supportCode u₁ b₁)) ↔
            (bottomNode w₁ ∈ vecSupport (supportCode u₁' b₁')) := by
          have := congrArg Prod.fst henc
          simpa [encode] using this
        rw [bottomNode_mem_supportCode_iff, bottomNode_mem_supportCode_iff] at hdec
        rcases hpair_bot u₁ u₂ b₁ b₂ hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hpair_bot u₁' u₂' b₁' b₂' hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact absurd (hdec.mp rfl) hwne
        · exact absurd (hdec.mpr rfl) hwne
        · exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hsame_u
      have hinter_eq : vecSupport (supportCode u₁ b₁) ∩ inter =
          vecSupport (supportCode u₁ b₁') ∩ inter := congrArg Prod.snd henc
      have h1eq : supportCode u₁ b₁ = supportCode u₁ b₁' := by
        funext x
        by_cases hx : x ∈ inter
        · have hmem : x ∈ vecSupport (supportCode u₁ b₁) ↔
              x ∈ vecSupport (supportCode u₁ b₁') := by
            have := Finset.ext_iff.mp hinter_eq x
            simpa [hx] using this
          rw [mem_vecSupport, mem_vecSupport] at hmem
          rcases zmod2_eq_zero_or_one (supportCode u₁ b₁ x) with h0 | h1 <;>
            rcases zmod2_eq_zero_or_one (supportCode u₁ b₁' x) with h0' | h1' <;>
            simp_all
        · by_cases hxu1 : x ∈ pathSet u₁
          · have hxu2 : x ∉ pathSet u₂ := by
              intro hmem2
              apply hx
              rcases hpair_bot u₁ u₂ b₁ b₂ hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Finset.mem_inter.mpr ⟨hxu1, hmem2⟩
              · exact Finset.mem_inter.mpr ⟨hmem2, hxu1⟩
            have h0_2 := supportCode_eq_zero_of_notMem_pathSet u₂ b₂ hxu2
            have h0_2' := supportCode_eq_zero_of_notMem_pathSet u₂ b₂' hxu2
            have he1 := congrFun hsum x
            have he2 := congrFun hsum' x
            simp only [Pi.add_apply, h0_2, h0_2', zero_add] at he1 he2
            exact add_right_cancel (he1.trans he2.symm)
          · rw [supportCode_eq_zero_of_notMem_pathSet u₁ b₁ hxu1,
              supportCode_eq_zero_of_notMem_pathSet u₁ b₁' hxu1]
      have h2eq : supportCode u₂ b₂ = supportCode u₂ b₂' :=
        add_right_cancel (hsum.symm.trans (h1eq ▸ hsum'))
      exact Prod.ext h1eq h2eq
  calc P.card
      ≤ ((Finset.univ : Finset Bool) ×ˢ inter.powerset).card := hcard_le
    _ = 2 * 2 ^ (lcaDepth hwne + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_powerset,
          card_pathSet_inter hwne]
    _ = 2 ^ (lcaDepth hwne + 2) := by
        rw [show lcaDepth hwne + 2 = (lcaDepth hwne + 1) + 1 by omega, pow_succ]
        ring

/-- **Claim 4.2**: if `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≥ 2^(k+2)` for `γ₁, γ₂ ∈ 𝒮` with distinct bottom
nodes, then the lowest common ancestor of their root-to-leaf paths has depth at least `k`. -/
theorem lcaDepth_ge_of_foldingSize_ge {m k : ℕ}
    {γ₁ γ₂ : TreeNode (m + 1) → ZMod 2}
    (hγ₁ : γ₁ ∈ fourierSupport (fullBinaryTreeFn m))
    (hγ₂ : γ₂ ∈ fourierSupport (fullBinaryTreeFn m))
    (hne : bottomOfSupport γ₁ ≠ bottomOfSupport γ₂)
    (hbig : 2 ^ (k + 2) ≤ foldingSize (fourierSupport (fullBinaryTreeFn m)) γ₁ γ₂) :
    k ≤ lcaDepth hne := by
  by_contra hlt
  push Not at hlt
  have hle := foldingSize_le_two_pow_lcaDepth_add_two hγ₁ hγ₂ hne
  have hpow : 2 ^ (lcaDepth hne + 2) < 2 ^ (k + 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-! ### Same-bottom-node folding bound (for Theorem 1.5 uniform `6 / k` bound) -/

private theorem card_fin_ge (m t : ℕ) :
    Fintype.card {j : Fin m // t ≤ j.val} = m - t := by
  rw [Fintype.card_subtype]
  have hbij : (Finset.univ.filter fun j : Fin m => t ≤ j.val).card =
      (Finset.range (m - t)).card := by
    refine Finset.card_bij (fun j _ => j.val - t) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_filter] at hj₁ hj₂
      exact Fin.ext (by omega)
    · intro n hn
      rw [Finset.mem_range] at hn
      refine ⟨⟨n + t, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change t ≤ n + t; omega⟩,
        by change n + t - t = n; omega⟩
  simpa using hbij

/-- If `γ₁, γ₂ ∈ 𝒮` share the same bottom node `w` and `vecSupport (γ₁ + γ₂)` contains an ancestor
at depth `r ≥ t`, then `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≤ 2 ^ (2 * m - t)`. -/
private theorem foldingSize_same_bottom_le {m t : ℕ} (w a₁ a₂ : Fin m → Bool)
    (r : Fin m) (hrt : t ≤ r.val) (hr : a₁ r ≠ a₂ r) :
    foldingSize (fourierSupport (fullBinaryTreeFn m)) (supportCode w a₁) (supportCode w a₂) ≤
      2 ^ (2 * m - t) := by
  let S := fourierSupport (fullBinaryTreeFn m)
  rw [foldingSize_eq_card_pairs]
  let P := (S ×ˢ S).filter fun p => p.1 + supportCode w a₁ = p.2 + supportCode w a₂
  let agreeW : Finset (Fin m → Bool) :=
    Finset.univ.filter fun u : Fin m → Bool => ∀ j : Fin m, j.val < t → u j = w j
  let encode (p : (TreeNode (m + 1) → ZMod 2) × (TreeNode (m + 1) → ZMod 2)) :
      (Fin m → Bool) × (Fin m → Bool) :=
    (bottomOfSupport p.1,
      fun j : Fin m => decide (ancestorNode (bottomOfSupport p.1) j ∈ vecSupport p.1))
  have hcard_le : P.card ≤ (agreeW ×ˢ (Finset.univ : Finset (Fin m → Bool))).card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · rintro ⟨β₁, β₂⟩ hp
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hβ₁, hβ₂⟩, hsum⟩ := hp
      obtain ⟨⟨u₁, b₁⟩, rfl⟩ := supportCode_surjective hβ₁
      obtain ⟨⟨u₂, b₂⟩, rfl⟩ := supportCode_surjective hβ₂
      have hu12 : u₁ = u₂ := by
        have hbot := congrFun hsum (bottomNode u₁)
        simp only [Pi.add_apply] at hbot
        have hw_same : supportCode w a₁ (bottomNode u₁) = supportCode w a₂ (bottomNode u₁) := by
          by_cases huw : u₁ = w
          · have h1 := mem_vecSupport.mp ((bottomNode_mem_supportCode_iff w a₁ u₁).mpr huw)
            have h2 := mem_vecSupport.mp ((bottomNode_mem_supportCode_iff w a₂ u₁).mpr huw)
            rw [h1, h2]
          · have hnot : bottomNode u₁ ∉ pathSet w := by rwa [bottomNode_mem_pathSet_iff]
            rw [supportCode_eq_zero_of_notMem_pathSet w a₁ hnot,
              supportCode_eq_zero_of_notMem_pathSet w a₂ hnot]
        rw [hw_same] at hbot
        have h1eq := add_right_cancel hbot
        have hmem1 : supportCode u₁ b₁ (bottomNode u₁) = 1 :=
          mem_vecSupport.mp ((bottomNode_mem_supportCode_iff u₁ b₁ u₁).mpr rfl)
        rw [hmem1] at h1eq
        exact (bottomNode_mem_supportCode_iff u₂ b₂ u₁).mp (mem_vecSupport.mpr h1eq.symm)
      subst hu12
      simp only [Finset.mem_coe, encode, Finset.mem_product, Finset.mem_univ, and_true, agreeW,
        Finset.mem_filter, true_and, bottomOfSupport_supportCode]
      have hneq_r : supportCode w a₁ (ancestorNode w r) ≠ supportCode w a₂ (ancestorNode w r) := by
        intro heq
        apply hr
        have hiff : a₁ r = true ↔ a₂ r = true := by
          rw [← ancestorNode_mem_supportCode_iff w a₁ r,
            ← ancestorNode_mem_supportCode_iff w a₂ r, mem_vecSupport, mem_vecSupport, heq]
        cases ha1 : a₁ r <;> cases ha2 : a₂ r <;> simp_all
      have hanc_mem : ancestorNode w r ∈ pathSet u₁ := by
        by_contra hnot
        have hval := congrFun hsum (ancestorNode w r)
        simp only [Pi.add_apply, supportCode_eq_zero_of_notMem_pathSet u₁ b₁ hnot,
          supportCode_eq_zero_of_notMem_pathSet u₁ b₂ hnot, zero_add] at hval
        exact hneq_r hval
      rw [pathSet, Finset.mem_insert, ancSet, Finset.mem_image] at hanc_mem
      rcases hanc_mem with heq | ⟨r', _, heq⟩
      · exact absurd heq (ancestorNode_ne_bottomNode w u₁ r)
      · obtain ⟨rfl, hpre⟩ := ancestorNode_eq_iff.mp heq
        intro j hj
        exact hpre j (Fin.lt_def.mpr (lt_of_lt_of_le hj hrt))
    · rintro ⟨β₁, β₂⟩ hp ⟨β₁', β₂'⟩ hp' henc
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at hp hp'
      obtain ⟨⟨⟨hβ₁, _⟩, hsum⟩, ⟨⟨hβ₁', _⟩, hsum'⟩⟩ := And.intro hp hp'
      obtain ⟨⟨u₁, b₁⟩, rfl⟩ := supportCode_surjective hβ₁
      obtain ⟨⟨u₁', b₁'⟩, rfl⟩ := supportCode_surjective hβ₁'
      have hu : u₁ = u₁' := by
        have := congrArg Prod.fst henc
        simpa [encode, bottomOfSupport_supportCode] using this
      subst hu
      have hb : b₁ = b₁' := by
        funext j
        have h := congrFun (congrArg Prod.snd henc) j
        simp only [encode, bottomOfSupport_supportCode, decide_eq_decide] at h
        rw [ancestorNode_mem_supportCode_iff, ancestorNode_mem_supportCode_iff] at h
        cases h1 : b₁ j <;> cases h2 : b₁' j <;> simp_all
      subst hb
      exact Prod.ext rfl (add_right_cancel (hsum.symm.trans hsum'))
  have hcard_agree : agreeW.card ≤ 2 ^ (m - t) := by
    have hle : agreeW.card ≤ Fintype.card ({j : Fin m // t ≤ j.val} → Bool) := by
      refine Finset.card_le_card_of_injOn (fun u j => u j.1) (fun _ _ => Finset.mem_univ _) ?_
      intro u₁ hu₁ u₂ hu₂ h
      simp only [Finset.mem_coe, agreeW, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      funext j
      by_cases hj : j.val < t
      · rw [hu₁ j hj, hu₂ j hj]
      · exact congrFun h ⟨j, not_lt.mp hj⟩
    rwa [Fintype.card_fun, Fintype.card_bool, card_fin_ge] at hle
  calc P.card
      ≤ (agreeW ×ˢ (Finset.univ : Finset (Fin m → Bool))).card := hcard_le
    _ = agreeW.card * 2 ^ m := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
    _ ≤ 2 ^ (m - t) * 2 ^ m := Nat.mul_le_mul_right _ hcard_agree
    _ = 2 ^ (2 * m - t) := by
        rw [← pow_add]
        congr 1
        have htm : t ≤ m := le_trans hrt (le_of_lt r.isLt)
        omega

/-! ### Probability bounds on `𝒮 × 𝒮`, Theorem 4.1, Theorem 1.5, and Conjecture 1.4 -/

private theorem uniformProb_support_prod_eq {m : ℕ}
    (P : (TreeNode (m + 1) → ZMod 2) × (TreeNode (m + 1) → ZMod 2) → Prop) :
    uniformProb (fourierSupport (fullBinaryTreeFn m) ×ˢ fourierSupport (fullBinaryTreeFn m)) P =
      uniformProb (Finset.univ : Finset (((Fin m → Bool) × (Fin m → Bool)) ×
          ((Fin m → Bool) × (Fin m → Bool))))
        (fun q => P (supportCode q.1.1 q.1.2, supportCode q.2.1 q.2.2)) := by
  classical
  let S := fourierSupport (fullBinaryTreeFn m)
  rw [uniformProb_eq_div, uniformProb_eq_div, Finset.card_product,
    card_fourierSupport_fullBinaryTreeFn, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hden : (2 ^ (2 * m) * 2 ^ (2 * m) : ℕ) = (2 ^ m * 2 ^ m) * (2 ^ m * 2 ^ m) := by
    have h2m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
    rw [h2m]
  rw [hden]
  congr 2
  refine (Finset.card_bij (fun q _ => (supportCode q.1.1 q.1.2, supportCode q.2.1 q.2.2))
    ?_ ?_ ?_).symm
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hq ⊢
    exact ⟨⟨supportCode_mem_fourierSupport _ _, supportCode_mem_fourierSupport _ _⟩, hq⟩
  · intro q₁ _ q₂ _ h
    exact Prod.ext (supportCode_injective (congrArg Prod.fst h))
      (supportCode_injective (congrArg Prod.snd h))
  · rintro ⟨γ₁, γ₂⟩ hγ
    simp only [Finset.mem_filter, Finset.mem_product] at hγ
    obtain ⟨p₁, rfl⟩ := supportCode_surjective hγ.1.1
    obtain ⟨p₂, rfl⟩ := supportCode_surjective hγ.1.2
    exact ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ.2⟩, rfl⟩

/-- Probability that two independent uniform `w₁, w₂ : Fin m → Bool` agree on their first `k` bits
and are distinct is at most `2 ^ (-k)`. -/
private theorem prob_ne_and_lcaDepth_ge_le (m k : ℕ) :
    uniformProb (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool)))
      (fun p => ∃ hne : p.1 ≠ p.2, k ≤ lcaDepth hne) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  classical
  by_cases hkm : m ≤ k
  · have hempty : (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        ∃ hne : p.1 ≠ p.2, k ≤ lcaDepth hne) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hne, hk⟩ := (Finset.mem_filter.mp hp).2
      exact not_lt.mpr (le_trans hkm hk) (lcaDepth_lt hne)
    rw [uniformProb_eq_div, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hkm
    have hsub : uniformProb (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool)))
        (fun p => ∃ hne : p.1 ≠ p.2, k ≤ lcaDepth hne) ≤
      uniformProb (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool)))
        (fun p => ∀ j : Fin m, j.val < k → p.1 j = p.2 j) := by
      refine uniformProb_mono fun p _ ⟨hne, hk⟩ j hj => ?_
      exact eq_of_lt_lcaDepth hne (lt_of_lt_of_le hj hk)
    refine hsub.trans ?_
    refine uniformProb_prod_le _ (by positivity) fun w₁ => ?_
    rw [uniformProb_eq_div, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcard : (Finset.univ.filter fun w₂ : Fin m → Bool =>
        ∀ j : Fin m, j.val < k → w₁ j = w₂ j).card ≤ 2 ^ (m - k) := by
      have hle : (Finset.univ.filter fun w₂ : Fin m → Bool =>
          ∀ j : Fin m, j.val < k → w₁ j = w₂ j).card ≤
          Fintype.card ({j : Fin m // k ≤ j.val} → Bool) := by
        refine Finset.card_le_card_of_injOn (fun w₂ j => w₂ j.1) (fun _ _ => Finset.mem_univ _) ?_
        intro u₁ hu₁ u₂ hu₂ h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        funext j
        by_cases hj : j.val < k
        · rw [← hu₁ j hj, ← hu₂ j hj]
        · exact congrFun h ⟨j, not_lt.mp hj⟩
      rwa [Fintype.card_fun, Fintype.card_bool, card_fin_ge] at hle
    have hcast : ((Finset.univ.filter fun w₂ : Fin m → Bool =>
        ∀ j : Fin m, j.val < k → w₁ j = w₂ j).card : ℝ) ≤ (2 : ℝ) ^ (m - k) := by
      exact_mod_cast hcard
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hkm)]
    rw [Nat.cast_pow, Nat.cast_ofNat, hpow, div_le_iff₀ (by positivity)]
    have hmul : ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k) = (2 : ℝ) ^ (m - k) := by
      field_simp
    linarith

/-- Probability that two independent uniform `w₁, w₂ : Fin m → Bool` are equal is `2 ^ (-m)`. -/
private theorem prob_eq_bottom_le (m : ℕ) :
    uniformProb (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool)))
      (fun p => p.1 = p.2) ≤ ((2 : ℝ) ^ m)⁻¹ := by
  refine uniformProb_prod_le _ (by positivity) fun w₁ => ?_
  classical
  rw [uniformProb_eq_div, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hfilt : (Finset.univ.filter fun w₂ : Fin m → Bool => w₁ = w₂) = {w₁} := by
    ext w₂; simp [eq_comm]
  rw [hfilt, Finset.card_singleton, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div]

private def swapCodePair (m : ℕ) :
    (((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) ≃
      (((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) where
  toFun q := ((q.1.2, q.2.2), (q.1.1, q.2.1))
  invFun q := ((q.2.1, q.1.1), (q.2.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Quantified folding tail bound for `fullBinaryTreeFn m` (depth `d = m + 1`). -/
theorem folding_tail_fullBinaryTreeFn (m k : ℕ) :
    let S := fourierSupport (fullBinaryTreeFn m)
    uniformProb (S ×ˢ S) (fun p => 2 ^ (k + 2) ≤ foldingSize S p.1 p.2) ≤
      ((2 : ℝ) ^ k)⁻¹ + ((2 : ℝ) ^ m)⁻¹ := by
  dsimp only
  let S := fourierSupport (fullBinaryTreeFn m)
  rw [uniformProb_support_prod_eq]
  refine uniformProb_le_of_equiv_prod (swapCodePair m) _ (by positivity) fun a => ?_
  have himp : ∀ p ∈ (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool))),
      2 ^ (k + 2) ≤ foldingSize S (supportCode p.1 a.1) (supportCode p.2 a.2) →
        (∃ hne : p.1 ≠ p.2, k ≤ lcaDepth hne) ∨ p.1 = p.2 := by
    intro p _ hbig
    by_cases heq : p.1 = p.2
    · exact Or.inr heq
    · left
      have hbot_ne : bottomOfSupport (supportCode p.1 a.1) ≠
          bottomOfSupport (supportCode p.2 a.2) := by
        simpa only [bottomOfSupport_supportCode] using heq
      have hlca := lcaDepth_ge_of_foldingSize_ge
        (supportCode_mem_fourierSupport p.1 a.1)
        (supportCode_mem_fourierSupport p.2 a.2) hbot_ne hbig
      have hdep : lcaDepth hbot_ne = lcaDepth heq :=
        lcaDepth_congr (bottomOfSupport_supportCode p.1 a.1)
          (bottomOfSupport_supportCode p.2 a.2) hbot_ne heq
      exact ⟨heq, hdep ▸ hlca⟩
  have h1 := uniformProb_mono himp
  have h2 := uniformProb_or_le (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool)))
    (fun p => ∃ hne : p.1 ≠ p.2, k ≤ lcaDepth hne) (fun p => p.1 = p.2)
  exact h1.trans (h2.trans (add_le_add (prob_ne_and_lcaDepth_ge_le m k) (prob_eq_bottom_le m)))

/-- **Theorem 4.1 (`thm:quantifiedMain`)**: for every `d : ℕ` and `n = 2^d - 1`, there exists a
Boolean function `f : 𝔽₂ⁿ → {-1, 1}` whose Fourier support `𝒮 = supp(f̂)` satisfies
`Pr_{γ₁, γ₂ ∈ 𝒮}[|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≥ 2^(k+2)] ≤ 2^(-k) + 2^(1-d)` for all `k ≥ 1`. -/
theorem quantifiedMain (d : ℕ) :
    ∃ f : (Fin (2 ^ d - 1) → ZMod 2) → ℝ,
      IsBooleanSign f ∧
      ∀ k : ℕ, 1 ≤ k →
        let S := fourierSupport f
        uniformProb (S ×ˢ S) (fun p => 2 ^ (k + 2) ≤ foldingSize S p.1 p.2) ≤
          (2 : ℝ) ^ (-(k : ℤ)) + (2 : ℝ) ^ (1 - (d : ℤ)) := by
  cases d with
  | zero =>
    refine ⟨fun _ => 1, isBooleanSign_iff.mpr fun _ => Or.inr rfl, fun k _ => ?_⟩
    classical
    let S := fourierSupport (fun _ : Fin (2 ^ 0 - 1) → ZMod 2 => (1 : ℝ))
    have hcard : S.card ≤ 1 := by
      have hle : S.card ≤ Fintype.card (Fin (2 ^ 0 - 1) → ZMod 2) := Finset.card_le_univ _
      simpa using hle
    have hempty : (S ×ˢ S).filter (fun p => 2 ^ (k + 2) ≤ foldingSize S p.1 p.2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hbig : 2 ^ (k + 2) ≤ foldingSize S p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hfold_le : foldingSize S p.1 p.2 ≤ S.card := by
        rw [foldingSize_eq_card_inter_add]
        exact Finset.card_le_card Finset.inter_subset_left
      have h4 : 4 ≤ 2 ^ (k + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    dsimp only
    rw [uniformProb_eq_div, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  | succ m =>
    let e : TreeNode (m + 1) ≃ Fin (2 ^ (m + 1) - 1) := treeNodeEquiv (m + 1)
    let f : (Fin (2 ^ (m + 1) - 1) → ZMod 2) → ℝ := fun x => fullBinaryTreeFn m (x ∘ e)
    refine ⟨f, isBooleanSign_comp_equiv e (fullBinaryTreeFn_isBooleanSign m), fun k _ => ?_⟩
    dsimp only
    rw [uniformProb_fourierSupport_prod_comp_equiv e (fullBinaryTreeFn m)
      (fun s => 2 ^ (k + 2) ≤ s)]
    have htail := folding_tail_fullBinaryTreeFn m k
    have hz1 : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hz2 : (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by
      have hexp : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_natCast]
    rw [hz1, hz2]
    exact htail

/-- Uniform `6 / k` tail bound for `fullBinaryTreeFn m`, valid for ALL `m : ℕ` and ALL `k ≥ 1`. -/
theorem uniform_tail_fullBinaryTreeFn (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    let S := fourierSupport (fullBinaryTreeFn m)
    uniformProb (S ×ˢ S) (fun p => k < foldingSize S p.1 p.2) ≤ 6 / (k : ℝ) := by
  dsimp only
  let S := fourierSupport (fullBinaryTreeFn m)
  rw [uniformProb_support_prod_eq]
  dsimp only
  have hsplit := uniformProb_or_le
    (Finset.univ : Finset (((Fin m → Bool) × (Fin m → Bool)) ×
        ((Fin m → Bool) × (Fin m → Bool))))
    (fun q => q.1.1 ≠ q.2.1 ∧
      k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2))
    (fun q => q.1.1 = q.2.1 ∧
      k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2))
  have hcov :
      uniformProb (Finset.univ : Finset (((Fin m → Bool) × (Fin m → Bool)) ×
          ((Fin m → Bool) × (Fin m → Bool))))
        (fun q => k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2)) ≤
      uniformProb (Finset.univ : Finset (((Fin m → Bool) × (Fin m → Bool)) ×
          ((Fin m → Bool) × (Fin m → Bool))))
        (fun q => (q.1.1 ≠ q.2.1 ∧
            k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2)) ∨
          (q.1.1 = q.2.1 ∧
            k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2))) := by
    refine uniformProb_mono fun q _ hlt => ?_
    by_cases h : q.1.1 = q.2.1
    · exact Or.inr ⟨h, hlt⟩
    · exact Or.inl ⟨h, hlt⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Part 1: distinct bottom nodes `q.1.1 ≠ q.2.1` gives at most `4 / k`.
  have hpart1 :
      uniformProb (Finset.univ : Finset (((Fin m → Bool) × (Fin m → Bool)) ×
          ((Fin m → Bool) × (Fin m → Bool))))
        (fun q => q.1.1 ≠ q.2.1 ∧
          k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2)) ≤
      4 / (k : ℝ) := by
    by_cases hk4 : k < 4
    · refine (uniformProb_le_one _ _).trans ?_
      rw [le_div_iff₀ hk_pos]
      have : (k : ℝ) ≤ 4 := by exact_mod_cast (le_of_lt hk4)
      linarith
    · push Not at hk4
      let j : ℕ := Nat.log 2 k - 1
      have hlog2 : 2 ≤ Nat.log 2 k := by
        have := Nat.log_mono_right (b := 2) hk4
        rwa [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by norm_num : 1 < 2)] at this
      have hj_lo : 2 ^ (j + 1) ≤ k := by
        rw [show j + 1 = Nat.log 2 k by omega]
        exact Nat.pow_log_le_self 2 (by omega)
      have hj_hi : k < 2 ^ (j + 2) := by
        rw [show j + 2 = Nat.log 2 k + 1 by omega]
        exact Nat.lt_pow_succ_log_self (by norm_num) k
      have hprob_j :
          uniformProb (Finset.univ : Finset (((Fin m → Bool) × (Fin m → Bool)) ×
              ((Fin m → Bool) × (Fin m → Bool))))
            (fun q => q.1.1 ≠ q.2.1 ∧
              k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2)) ≤
          ((2 : ℝ) ^ j)⁻¹ := by
        refine uniformProb_le_of_equiv_prod (swapCodePair m) _ (by positivity) fun a => ?_
        dsimp only [swapCodePair, Equiv.coe_fn_symm_mk]
        refine (uniformProb_mono fun p _ ⟨hne, hlt⟩ => ?_).trans (prob_ne_and_lcaDepth_ge_le m j)
        refine ⟨hne, ?_⟩
        by_contra hlt_j
        push Not at hlt_j
        have hbot_ne : bottomOfSupport (supportCode p.1 a.1) ≠
            bottomOfSupport (supportCode p.2 a.2) := by
          simpa only [bottomOfSupport_supportCode] using hne
        have hle := foldingSize_le_two_pow_lcaDepth_add_two
          (supportCode_mem_fourierSupport p.1 a.1)
          (supportCode_mem_fourierSupport p.2 a.2) hbot_ne
        have hdep : lcaDepth hbot_ne = lcaDepth hne :=
          lcaDepth_congr (bottomOfSupport_supportCode p.1 a.1)
            (bottomOfSupport_supportCode p.2 a.2) hbot_ne hne
        rw [hdep] at hle
        change foldingSize S (supportCode p.1 a.1) (supportCode p.2 a.2) ≤ _ at hle
        have hpow_le : 2 ^ (lcaDepth hne + 2) ≤ 2 ^ (j + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      refine hprob_j.trans ?_
      have hk_r : (k : ℝ) < (2 : ℝ) ^ (j + 2) := by exact_mod_cast hj_hi
      have h2j : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by
        rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm]
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hk_pos]
      linarith
  -- Part 2: equal bottom nodes `q.1.1 = q.2.1` gives at most `2 / k`.
  have hpart2 :
      uniformProb (Finset.univ : Finset (((Fin m → Bool) × (Fin m → Bool)) ×
          ((Fin m → Bool) × (Fin m → Bool))))
        (fun q => q.1.1 = q.2.1 ∧
          k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2)) ≤
      2 / (k : ℝ) := by
    by_cases hk_hi : 2 ^ (2 * m) ≤ k
    · classical
      have hempty : (Finset.univ.filter fun q :
          ((Fin m → Bool) × (Fin m → Bool)) × ((Fin m → Bool) × (Fin m → Bool)) =>
          q.1.1 = q.2.1 ∧
            k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hlt := (Finset.mem_filter.mp hq).2.2
        have hle : foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2) ≤ S.card := by
          rw [foldingSize_eq_card_inter_add]
          exact Finset.card_le_card Finset.inter_subset_left
        rw [card_fourierSupport_fullBinaryTreeFn] at hle
        omega
      rw [uniformProb_eq_div, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · push Not at hk_hi
      by_cases hk_lo : k < 2 ^ m
      · have hprob_eq :
            uniformProb (Finset.univ : Finset (((Fin m → Bool) × (Fin m → Bool)) ×
                ((Fin m → Bool) × (Fin m → Bool))))
              (fun q => q.1.1 = q.2.1 ∧
                k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2)) ≤
            ((2 : ℝ) ^ m)⁻¹ := by
          refine uniformProb_le_of_equiv_prod (swapCodePair m) _ (by positivity) fun _ => ?_
          exact (uniformProb_mono fun p _ h => h.1).trans (prob_eq_bottom_le m)
        refine hprob_eq.trans ?_
        have hk_r : (k : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hk_lo
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hk_pos]
        linarith
      · push Not at hk_lo
        -- `2 ^ m ≤ k < 2 ^ (2 * m)`: let `j = Nat.log 2 k`, `t = 2 * m - j` (`1 ≤ t ≤ m`).
        let j : ℕ := Nat.log 2 k
        let t : ℕ := 2 * m - j
        have hj_lo : m ≤ j := by
          have := Nat.log_mono_right (b := 2) hk_lo
          rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
        have hj_hi : j < 2 * m := Nat.log_lt_of_lt_pow (by omega) hk_hi
        have ht_le : t ≤ m := by omega
        have h2j_le_k : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
        have hk_lt_2j1 : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
        have h2mt : 2 * m - t = j := by omega
        -- Group coordinates as `(q.1.1, q.1.2)` vs `(q.2.1, q.2.2)`: for fixed `(w₁, a₁)`,
        -- `q.2.1 = w₁` (1 choice) and `∀ r ≥ t, q.2.2 r = a₁ r` (`2^t` choices for `q.2.2`)!
        have hprob_t :
            uniformProb (Finset.univ : Finset (((Fin m → Bool) × (Fin m → Bool)) ×
                ((Fin m → Bool) × (Fin m → Bool))))
              (fun q => q.1.1 = q.2.1 ∧
                k < foldingSize S (supportCode q.1.1 q.1.2) (supportCode q.2.1 q.2.2)) ≤
            ((2 : ℝ) ^ j)⁻¹ := by
          refine uniformProb_prod_le _ (by positivity) fun p₁ => ?_
          classical
          rw [uniformProb_eq_div, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
          have hcard : (Finset.univ.filter fun p₂ : (Fin m → Bool) × (Fin m → Bool) =>
              p₁.1 = p₂.1 ∧
                k < foldingSize S (supportCode p₁.1 p₁.2) (supportCode p₂.1 p₂.2)).card ≤
              2 ^ t := by
            have hle : (Finset.univ.filter fun p₂ : (Fin m → Bool) × (Fin m → Bool) =>
                p₁.1 = p₂.1 ∧
                  k < foldingSize S (supportCode p₁.1 p₁.2) (supportCode p₂.1 p₂.2)).card ≤
                Fintype.card ({r : Fin m // r.val < t} → Bool) := by
              refine Finset.card_le_card_of_injOn (fun p₂ r => p₂.2 r.1)
                (fun _ _ => Finset.mem_univ _) ?_
              intro u₁ hu₁ u₂ hu₂ h
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
              have hw1 : u₁.1 = p₁.1 := hu₁.1.symm
              have hw2 : u₂.1 = p₁.1 := hu₂.1.symm
              refine Prod.ext (hw1.trans hw2.symm) (funext fun r => ?_)
              by_cases hrt : r.val < t
              · exact congrFun h ⟨r, hrt⟩
              · push Not at hrt
                have hagree (u : (Fin m → Bool) × (Fin m → Bool))
                    (hu : p₁.1 = u.1 ∧
                      k < foldingSize S (supportCode p₁.1 p₁.2) (supportCode u.1 u.2)) :
                    u.2 r = p₁.2 r := by
                  by_contra hne_r
                  have hle_f := foldingSize_same_bottom_le p₁.1 p₁.2 u.2 r hrt (Ne.symm hne_r)
                  change foldingSize S (supportCode p₁.1 p₁.2) (supportCode p₁.1 u.2) ≤ _ at hle_f
                  rw [hu.1.symm] at hu
                  rw [h2mt] at hle_f
                  omega
                rw [hagree u₁ hu₁, hagree u₂ hu₂]
            have hidx : Fintype.card {r : Fin m // r.val < t} = t := by
              rw [Fintype.card_subtype]
              have hbij : (Finset.univ.filter fun r : Fin m => r.val < t).card =
                  (Finset.range t).card := by
                refine Finset.card_bij (fun r _ => (r : ℕ)) ?_ ?_ ?_
                · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
                · intro r₁ _ r₂ _ h; exact Fin.ext h
                · intro n hn
                  rw [Finset.mem_range] at hn
                  exact ⟨⟨n, lt_of_lt_of_le hn ht_le⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
              simpa using hbij
            rwa [Fintype.card_fun, Fintype.card_bool, hidx] at hle
          have hcast : ((Finset.univ.filter fun p₂ : (Fin m → Bool) × (Fin m → Bool) =>
              p₁.1 = p₂.1 ∧
                k < foldingSize S (supportCode p₁.1 p₁.2) (supportCode p₂.1 p₂.2)).card : ℝ) ≤
              (2 : ℝ) ^ t := by exact_mod_cast hcard
          have hden : ((2 ^ m * 2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ t * (2 : ℝ) ^ j := by
            push_cast
            rw [← pow_add, ← pow_add, show m + m = t + j by omega]
          rw [hden, div_le_iff₀ (by positivity)]
          have hmul : ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ t * (2 : ℝ) ^ j) = (2 : ℝ) ^ t := by
            field_simp
          linarith
        refine hprob_t.trans ?_
        have hk_r : (k : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hk_lt_2j1
        have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hk_pos]
        linarith
  have htot := hcov.trans (hsplit.trans (add_le_add hpart1 hpart2))
  dsimp only [S] at htot
  rw [← add_div, show (4 : ℝ) + 2 = 6 by norm_num] at htot
  exact htot

/-- **Theorem 1.5 (`thm:mainthm`)**: for infinitely many `n`, there is a Boolean function
`f : 𝔽₂ⁿ → {-1, 1}` whose Fourier support `𝒮 = supp(f̂)` satisfies
`Pr_{γ₁, γ₂ ∈ 𝒮}[|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| > k] ≤ 6 / k` for all `k ≥ 1`. -/
theorem mainTheorem (N : ℕ) :
    ∃ n ≥ N, ∃ f : (Fin n → ZMod 2) → ℝ,
      IsBooleanSign f ∧
      ∀ k : ℕ, 1 ≤ k →
        let S := fourierSupport f
        uniformProb (S ×ˢ S) (fun p => k < foldingSize S p.1 p.2) ≤ 6 / (k : ℝ) := by
  let m := N
  have hN : N ≤ 2 ^ (m + 1) - 1 := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    omega
  let e : TreeNode (m + 1) ≃ Fin (2 ^ (m + 1) - 1) := treeNodeEquiv (m + 1)
  let f : (Fin (2 ^ (m + 1) - 1) → ZMod 2) → ℝ := fun x => fullBinaryTreeFn m (x ∘ e)
  refine ⟨2 ^ (m + 1) - 1, hN, f, isBooleanSign_comp_equiv e (fullBinaryTreeFn_isBooleanSign m),
    fun k hk => ?_⟩
  dsimp only
  rw [uniformProb_fourierSupport_prod_comp_equiv e (fullBinaryTreeFn m) (fun s => k < s)]
  exact uniform_tail_fullBinaryTreeFn m hk

/-- **Refutation of Conjecture 1.4 (`conj:manydir`, Mande–Sanyal 2020)**:
there do not exist `α, β ∈ (0, 1)` such that every Boolean function `f : 𝔽₂ⁿ → {-1, 1}` satisfies
`Pr_{γ₁, γ₂ ∈ 𝒮}[|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| > |𝒮|^β] ≥ α`. -/
theorem not_mandeSanyalConjecture : ¬ mandeSanyalConjecture := by
  rw [mandeSanyalConjecture_iff]
  rintro ⟨α, β, hα0, _, hβ0, _, hconj⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (6 / α)
  let k : ℕ := max 1 k₀
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h6k : 6 / (k : ℝ) < α := by
    have hlt : 6 / α < (k : ℝ) := hk₀.trans_le (by exact_mod_cast le_max_right 1 k₀)
    rwa [div_lt_iff₀ hk_pos, mul_comm, ← div_lt_iff₀ hα0]
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / β)
  let m : ℕ := k * q
  have hmk : (k : ℝ) ≤ ((2 : ℝ) ^ (2 * m)) ^ β := by
    have hq_ge : 1 ≤ (q : ℝ) * β := by
      have := (div_lt_iff₀ hβ0).mp hq
      linarith
    have hexp : (k : ℝ) ≤ (2 * m : ℕ) * β := by
      have hkm : ((2 * m : ℕ) : ℝ) * β = 2 * (k : ℝ) * ((q : ℝ) * β) := by
        simp [m]; ring
      rw [hkm]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hlt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
    have hpow : (2 : ℝ) ^ (k : ℝ) ≤ ((2 : ℝ) ^ (2 * m)) ^ β := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * m), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [Real.rpow_natCast] at hpow
    exact (le_of_lt hlt).trans hpow
  let e : TreeNode (m + 1) ≃ Fin (2 ^ (m + 1) - 1) := treeNodeEquiv (m + 1)
  let f : (Fin (2 ^ (m + 1) - 1) → ZMod 2) → ℝ := fun x => fullBinaryTreeFn m (x ∘ e)
  have hspec := hconj (2 ^ (m + 1) - 1) f
    (isBooleanSign_comp_equiv e (fullBinaryTreeFn_isBooleanSign m))
  have hcard_f : (fourierSupport f).card = 2 ^ (2 * m) := by
    rw [← fourierSparsity_eq_card, fourierSparsity_comp_equiv, fourierSparsity_eq_card]
    exact card_fourierSupport_fullBinaryTreeFn m
  have hmono :
      uniformProb (fourierSupport f ×ˢ fourierSupport f)
        (fun p => ((fourierSupport f).card : ℝ) ^ β <
          (foldingSize (fourierSupport f) p.1 p.2 : ℝ)) ≤
      uniformProb (fourierSupport f ×ˢ fourierSupport f)
        (fun p => k < foldingSize (fourierSupport f) p.1 p.2) := by
    refine uniformProb_mono fun p _ hlt => ?_
    rw [hcard_f, Nat.cast_pow, Nat.cast_ofNat] at hlt
    have hklt : (k : ℝ) < (foldingSize (fourierSupport f) p.1 p.2 : ℝ) :=
      lt_of_le_of_lt hmk hlt
    exact_mod_cast hklt
  have hupper :
      uniformProb (fourierSupport f ×ˢ fourierSupport f)
        (fun p => k < foldingSize (fourierSupport f) p.1 p.2) ≤ 6 / (k : ℝ) := by
    rw [uniformProb_fourierSupport_prod_comp_equiv e (fullBinaryTreeFn m) (fun s => k < s)]
    exact uniform_tail_fullBinaryTreeFn m hk1
  linarith [hspec.trans (hmono.trans hupper)]

/-! ### Section 5 observation: decision tree of depth `m + 1` computes `fullBinaryTreeFn m` -/

private def buildFullTree (m : ℕ) :
    (k : ℕ) → (hk : k ≤ m) → (Fin (m - k) → Bool) → ParityDecisionTree (TreeNode (m + 1)) ℝ
  | 0, _, p =>
      .node (Pi.single ⟨Fin.last m, fun j => p (Fin.cast (Nat.sub_zero m).symm j)⟩ 1)
        (.leaf (-1)) (.leaf 1)
  | k + 1, hk, p =>
      let r : ℕ := m - (k + 1)
      let node : TreeNode (m + 1) := ⟨⟨r, by omega⟩, p⟩
      let hstep : m - k = (m - (k + 1)) + 1 := by omega
      let p0 : Fin (m - k) → Bool := fun j =>
        Fin.snoc (α := fun _ => Bool) p false (Fin.cast hstep j)
      let p1 : Fin (m - k) → Bool := fun j =>
        Fin.snoc (α := fun _ => Bool) p true (Fin.cast hstep j)
      .node (Pi.single node 1)
        (buildFullTree m k (Nat.le_of_succ_le hk) p0)
        (buildFullTree m k (Nat.le_of_succ_le hk) p1)

private theorem depth_buildFullTree (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (p : Fin (m - k) → Bool),
      (buildFullTree m k hk p).depth = k + 1 := by
  intro k
  induction k with
  | zero => intro _ _; simp [buildFullTree]
  | succ k ih =>
    intro hk p
    simp [buildFullTree, ih (Nat.le_of_succ_le hk)]

private theorem eval_buildFullTree (m : ℕ) (x : TreeNode (m + 1) → ZMod 2) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (buildFullTree m k hk (reachPrefix m x (m - k) (Nat.sub_le m k))).eval x =
        fullBinaryTreeFn m x := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [buildFullTree, ParityDecisionTree.eval_node, ParityDecisionTree.eval_leaf,
      dotProduct_single, mul_one, fullBinaryTreeFn, chi_single, reachBottom, bottomNode]
    have hcast :
        (⟨Fin.last m, fun j =>
            reachPrefix m x (m - 0) (Nat.sub_le m 0) (Fin.cast (Nat.sub_zero m).symm j)⟩ :
          TreeNode (m + 1)) = ⟨Fin.last m, reachPrefix m x m le_rfl⟩ := by
      refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
      rfl
    rw [hcast]
    rcases zmod2_eq_zero_or_one (x ⟨Fin.last m, reachPrefix m x m le_rfl⟩) with h | h
    · simp [h]
    · simp [h, show (1 : ZMod 2).val = 1 from rfl]
  | succ k ih =>
    intro hk
    have hstep : m - k = (m - (k + 1)) + 1 := by omega
    simp only [buildFullTree, ParityDecisionTree.eval_node, dotProduct_single, mul_one]
    have hpre_eq :
        (if x ⟨⟨m - (k + 1), by omega⟩, reachPrefix m x (m - (k + 1)) (Nat.sub_le m (k + 1))⟩ = 0
          then (buildFullTree m k (Nat.le_of_succ_le hk) fun j =>
            Fin.snoc (α := fun _ => Bool)
              (reachPrefix m x (m - (k + 1)) (Nat.sub_le m (k + 1))) false
              (Fin.cast hstep j)).eval x
          else (buildFullTree m k (Nat.le_of_succ_le hk) fun j =>
            Fin.snoc (α := fun _ => Bool)
              (reachPrefix m x (m - (k + 1)) (Nat.sub_le m (k + 1))) true
              (Fin.cast hstep j)).eval x) =
        (buildFullTree m k (Nat.le_of_succ_le hk)
          (reachPrefix m x (m - k) (Nat.sub_le m k))).eval x := by
      have hrec : ∀ b : Bool,
          bitEquiv (x ⟨⟨m - (k + 1), by omega⟩,
            reachPrefix m x (m - (k + 1)) (Nat.sub_le m (k + 1))⟩) = b →
          (fun j : Fin (m - k) =>
            Fin.snoc (α := fun _ => Bool)
              (reachPrefix m x (m - (k + 1)) (Nat.sub_le m (k + 1))) b (Fin.cast hstep j)) =
            reachPrefix m x (m - k) (Nat.sub_le m k) := by
        intro b hb
        have hgeneral : ∀ (s : ℕ) (hs : s ≤ m) (heq : s = (m - (k + 1)) + 1),
            (fun j : Fin s =>
              Fin.snoc (α := fun _ => Bool)
                (reachPrefix m x (m - (k + 1)) (Nat.sub_le m (k + 1))) b (Fin.cast heq j)) =
              reachPrefix m x s hs := by
          intro s hs heq
          subst heq
          funext j
          simp only [reachPrefix, Fin.cast_refl, id_eq, hb]
        exact hgeneral (m - k) (Nat.sub_le m k) hstep
      rcases zmod2_eq_zero_or_one
        (x ⟨⟨m - (k + 1), by omega⟩, reachPrefix m x (m - (k + 1)) (Nat.sub_le m (k + 1))⟩)
        with h0 | h1
      · simp only [h0, ↓reduceIte]
        congr 2
        exact hrec false (by simp [h0, bitEquiv])
      · simp only [h1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
        congr 2
        exact hrec true (by simp [h1, bitEquiv])
    rw [hpre_eq]
    exact ih (Nat.le_of_succ_le hk)

/-- **Section 5 (`sec:conc`)**: `fullBinaryTreeFn m` is computed by a decision tree (hence PDT)
of depth `m + 1`, so `PDT(fullBinaryTreeFn m) ≤ m + 1`. -/
theorem fullBinaryTreeFn_pdtComplexity_le (m : ℕ) :
    ParityDecisionTree.complexity (fullBinaryTreeFn m) ≤ m + 1 := by
  let t := buildFullTree m m le_rfl (fun j : Fin (m - m) => Fin.elim0 (Fin.cast (by omega) j))
  have hcomp : t.Computes (fullBinaryTreeFn m) := by
    rw [ParityDecisionTree.computes_iff]
    intro x
    have hp : (fun j : Fin (m - m) => Fin.elim0 (Fin.cast (by omega) j)) =
        reachPrefix m x (m - m) (Nat.sub_le m m) := by
      funext j
      exact absurd j.isLt (by omega)
    simpa only [t, hp] using eval_buildFullTree m x m le_rfl
  exact (ParityDecisionTree.complexity_le_depth hcomp).trans_eq (depth_buildFullTree m m le_rfl _)

end Papers.arxiv_2312_09400
