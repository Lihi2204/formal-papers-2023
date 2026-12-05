module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Geir Agnarsson, Elie Alhajjar, and
Aleyah Dawkins, "On locally finite ordered rooted trees and their rooted subtrees",
arXiv:2312.11379 (v1), https://arxiv.org/abs/2312.11379v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2312_11379.KaryTrees
public import Papers.arxiv_2312_11379.MockInverse
import Mathlib.Analysis.Convex.Deriv

/-!
# Subsequence Asymptotics, Profile Realizations, and Sub-Threshold LFOR-`i`-Trees

Subsequence asymptotic predicates (`AsymptoticallyEquivalentInfinitelyOften`,
`IsThetaInfinitelyOften`), canonical spine-attached realizations of monotone leaf-count profiles
(`realizeLFORITree`), logarithmic leaf-growth bounds, tight subtree-count asymptotics for
sub-threshold mock-inverses, and fractional-polylogarithmic growth examples from Sections 2 and 3.1
of Agnarsson, Alhajjar, and Dawkins (`arXiv:2312.11379v1`), proved under standard Lean axioms.

## Main declarations

- `AsymptoticallyEquivalentInfinitelyOften`, `IsThetaInfinitelyOften`
- `realizeLFORITree`, `isLFORITree_realizeLFORITree`, `trunc_realizeLFORITree_leafCount`
- `ORTree.IsLFORITree.natLog_two_subtreeCount_bounds`, `isEquivalent_natLog_two_bound_ratio`
- `ORTree.IsLFORITree.tendsto_subtreeCount_div_pow_of_isLittleO`,
  `ORTree.IsLFORITree.asymptoticallyEquivalentInfinitelyOften_of_isLittleO`
- `lgEpsThreshold`, `ORTree.IsLFORITree.logb_rpow_subtreeCount_bounds`,
  `ORTree.IsLFORITree.asymptoticallyEquivalentInfinitelyOften_of_logb_rpow`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`):
- Section 2 conventions (lines 350–360): `AsymptoticallyEquivalentInfinitelyOften`,
  `asymptoticallyEquivalentInfinitelyOften_iff_injective`, `IsThetaInfinitelyOften`,
  `isThetaInfinitelyOften_iff_exists_pos_forall`.
- `\label{exa:lg-growth}` (lines 1303–1320): `ORTree.IsLFORITree.natLog_two_subtreeCount_bounds`,
  `ORTree.IsLFORITree.natLog_two_endpoint_subtreeCount_bounds`,
  `isEquivalent_natLog_two_bound_ratio`, `exists_isLFORITree_leafCount_natLog_two`.
- `\label{prp:power-h}` (lines 1379–1413):
  `ORTree.IsLFORITree.width_eq_top_of_mockInverse_strictMonoOn`,
  `ORTree.IsLFORITree.tendsto_subtreeCount_div_pow_of_isLittleO`,
  `ORTree.IsLFORITree.asymptoticallyEquivalentInfinitelyOften_of_isLittleO`.
- `\label{exa:lgeps-growth}`, `\label{eqn:i-tight-e}` (lines 1322–1350): `lgEpsThreshold`,
  `ORTree.IsLFORITree.logb_rpow_subtreeCount_bounds`,
  `ORTree.IsLFORITree.asymptoticallyEquivalentInfinitelyOften_of_logb_rpow`,
  `exists_isLFORITree_leafCount_logb_rpow`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_11379

open Asymptotics Filter Real Set SimpleGraph
open scoped Topology

/-! ### Subsequence Asymptotic Predicates -/

/-- Two sequences $u, v : \mathbb{N} \to \mathbb{R}$ are asymptotically equivalent infinitely
often if $u(n_i) / v(n_i) \to 1$ along a strictly increasing index sequence $(n_i)_{i \ge 0}$. -/
def AsymptoticallyEquivalentInfinitelyOften (u v : ℕ → ℝ) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i : ℕ ↦ u (n i) / v (n i)) atTop (𝓝 1)

theorem asymptoticallyEquivalentInfinitelyOften_def (u v : ℕ → ℝ) :
    AsymptoticallyEquivalentInfinitelyOften u v =
      (∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i : ℕ ↦ u (n i) / v (n i)) atTop (𝓝 1)) := by rfl

@[simp, grind =] theorem asymptoticallyEquivalentInfinitelyOften_iff {u v : ℕ → ℝ} :
    AsymptoticallyEquivalentInfinitelyOften u v ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i : ℕ ↦ u (n i) / v (n i)) atTop (𝓝 1) := by rfl

private lemma exists_strictMono_subseq_of_injective {n : ℕ → ℕ} (hn : Function.Injective n) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ StrictMono (n ∘ k) := by
  have htop : Tendsto n atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    have hfin : (n ⁻¹' Iic M).Finite := (finite_Iic M).preimage hn.injOn
    refine ⟨hfin.toFinset.sup id + 1, fun i hi ↦ ?_⟩
    by_contra hlt
    have hle := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr (Nat.le_of_not_ge hlt))
    dsimp only [id] at hle; omega
  choose step hstep using fun p : ℕ × ℕ ↦
    ((eventually_gt_atTop p.1).and (htop.eventually_gt_atTop p.2)).exists
  let k : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun _ prev ↦ step (prev, n prev)) m
  exact ⟨k, strictMono_nat_of_lt_succ fun m ↦ (hstep (k m, n (k m))).1,
    strictMono_nat_of_lt_succ fun m ↦ (hstep (k m, n (k m))).2⟩

/-- `AsymptoticallyEquivalentInfinitelyOften u v` is equivalent to $u(n_i) / v(n_i) \to 1$ along
an injective sequence $(n_i)_{i \ge 0}$ of distinct natural numbers. -/
theorem asymptoticallyEquivalentInfinitelyOften_iff_injective {u v : ℕ → ℝ} :
    AsymptoticallyEquivalentInfinitelyOften u v ↔
      ∃ n : ℕ → ℕ, Function.Injective n ∧ Tendsto (fun i : ℕ ↦ u (n i) / v (n i)) atTop (𝓝 1) :=
  ⟨fun ⟨n, hn, ht⟩ ↦ ⟨n, hn.injective, ht⟩, fun ⟨n, hn, ht⟩ ↦
    let ⟨k, hk, hnk⟩ := exists_strictMono_subseq_of_injective hn
    ⟨n ∘ k, hnk, ht.comp hk.tendsto_atTop⟩⟩

/-- Two sequences $u, v : \mathbb{N} \to \mathbb{R}$ have the same order of growth infinitely
often if $u(n_i) = \Theta(v(n_i))$ along a strictly increasing sequence $(n_i)_{i \ge 0}$. -/
def IsThetaInfinitelyOften (u v : ℕ → ℝ) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ (fun i : ℕ ↦ u (n i)) =Θ[atTop] (fun i : ℕ ↦ v (n i))

theorem isThetaInfinitelyOften_def (u v : ℕ → ℝ) :
    IsThetaInfinitelyOften u v =
      (∃ n : ℕ → ℕ, StrictMono n ∧ (fun i : ℕ ↦ u (n i)) =Θ[atTop] (fun i : ℕ ↦ v (n i))) := by rfl

@[simp, grind =] theorem isThetaInfinitelyOften_iff {u v : ℕ → ℝ} :
    IsThetaInfinitelyOften u v ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (fun i : ℕ ↦ u (n i)) =Θ[atTop] (fun i : ℕ ↦ v (n i)) := by rfl

/-- Asymptotic equivalence infinitely often implies `IsThetaInfinitelyOften`. -/
theorem AsymptoticallyEquivalentInfinitelyOften.isThetaInfinitelyOften {u v : ℕ → ℝ}
    (h : AsymptoticallyEquivalentInfinitelyOften u v) : IsThetaInfinitelyOften u v :=
  let ⟨n, hn, ht⟩ := h; ⟨n, hn, (isEquivalent_of_tendsto_one ht).isTheta⟩

/-- For nonnegative sequences $u, v : \mathbb{N} \to \mathbb{R}$, `IsThetaInfinitelyOften u v` is
equivalent to uniform positive constant bounds $A v(n_i) \le u(n_i) \le B v(n_i)$ along a strictly
increasing sequence $(n_i)_{i \ge 0}$. -/
theorem isThetaInfinitelyOften_iff_exists_pos_forall {u v : ℕ → ℝ}
    (hu : ∀ h : ℕ, 0 ≤ u h) (hv : ∀ h : ℕ, 0 ≤ v h) :
    IsThetaInfinitelyOften u v ↔ ∃ (n : ℕ → ℕ) (A B : ℝ), StrictMono n ∧ 0 < A ∧ 0 < B ∧
      ∀ i : ℕ, A * v (n i) ≤ u (n i) ∧ u (n i) ≤ B * v (n i) := by
  refine ⟨fun ⟨n, hn, hO₁, hO₂⟩ ↦ ?_, fun ⟨n, A, B, hn, hA, _, hbounds⟩ ↦ ?_⟩
  · obtain ⟨B, hB, hB_ev⟩ := hO₁.exists_pos; obtain ⟨C, hC, hC_ev⟩ := hO₂.exists_pos
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hB_ev.bound.and hC_ev.bound)
    refine ⟨fun i ↦ n (i + N), C⁻¹, B, fun _ _ hlt ↦ hn (by omega), inv_pos.mpr hC, hB, fun i ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN (i + N) (by omega)
    rw [Real.norm_of_nonneg (hu _), Real.norm_of_nonneg (hv _)] at h1 h2
    exact ⟨(inv_mul_le_iff₀ hC).mpr h2, h1⟩
  · refine ⟨n, hn, IsBigO.of_bound B (Eventually.of_forall fun i ↦ ?_),
      IsBigO.of_bound A⁻¹ (Eventually.of_forall fun i ↦ ?_)⟩
    · simpa only [Real.norm_of_nonneg (hu _), Real.norm_of_nonneg (hv _)] using (hbounds i).2
    · simpa only [Real.norm_of_nonneg (hv _), Real.norm_of_nonneg (hu _)] using
        (le_inv_mul_iff₀ hA).mpr (hbounds i).1

/-! ### Spine-Attached Realization of Monotone Leaf-Count Profiles -/

/-- Root vertex `(0, 0)` of the spine-attached realization carrier `{p : ℕ × ℕ // p.2 < L p.1}`. -/
def realizeRoot (L : ℕ → ℕ) (hL0 : L 0 = 1) : {p : ℕ × ℕ // p.2 < L p.1} :=
  ⟨(0, 0), by dsimp only; omega⟩

/-- Underlying pair `(0, 0)` of `realizeRoot L hL0`. -/
@[simp] theorem realizeRoot_val (L : ℕ → ℕ) (hL0 : L 0 = 1) :
    (realizeRoot L hL0).1 = (0, 0) := by rfl

/-- Parent map on `{p : ℕ × ℕ // p.2 < L p.1}` attaching newly born rays `(h + 1, j)` (`j ≥ L h`)
to the spine `(h, 0)` and continuing existing rays `(h, j) → (h + 1, j)` (`j < L h`). -/
def realizeParent (L : ℕ → ℕ) (hL0 : L 0 = 1) (hLmono : Monotone L) :
    {p : ℕ × ℕ // p.2 < L p.1} → {p : ℕ × ℕ // p.2 < L p.1}
  | ⟨(0, _), _⟩ => realizeRoot L hL0
  | ⟨(h + 1, j), _⟩ => ⟨(h, if j < L h then j else 0), by
      dsimp only; split_ifs with hlt; · exact hlt
      · have := hL0 ▸ hLmono (Nat.zero_le h); omega⟩

/-- Underlying pair of `realizeParent L hL0 hLmono` at a positive-level vertex `(h + 1, j)`. -/
@[simp] theorem realizeParent_succ_val (L : ℕ → ℕ) (hL0 : L 0 = 1) (hLmono : Monotone L)
    (h j : ℕ) (hj : j < L (h + 1)) :
    (realizeParent L hL0 hLmono ⟨(h + 1, j), hj⟩).1 = (h, if j < L h then j else 0) := by rfl

private lemma realizeParent_depth (L : ℕ → ℕ) (hL0 : L 0 = 1) (hLmono : Monotone L)
    (v : {p : ℕ × ℕ // p.2 < L p.1}) (hv : v ≠ realizeRoot L hL0) :
    (realizeParent L hL0 hLmono v).1.1 + 1 = v.1.1 := by
  rcases v with ⟨⟨_ | h, j⟩, hj⟩
  · exfalso; apply hv; apply Subtype.ext; apply Prod.ext; · rfl
    · dsimp only [realizeRoot] at hj ⊢; omega
  · rfl

/-- Canonical spine-attached OR-tree realizing any monotone leaf-count profile $L : \mathbb{N} \to
\mathbb{N}$ with $L(0) = 1$: level $h$ consists of $(h, 0), \dots, (h, L(h) - 1)$ ordered left to
right by second coordinate, where ray $j$ attaches to the spine $(h, 0)$ at its birth level and
continues along $(h, j) \to (h + 1, j)$ thereafter. -/
noncomputable def realizeLFORITree (L : ℕ → ℕ) (hL0 : L 0 = 1) (hLmono : Monotone L) :
    ORTree {p : ℕ × ℕ // p.2 < L p.1} :=
  let r := realizeRoot L hL0
  let G := gradedParentGraph r (fun v ↦ v.1.1) (realizeParent L hL0 hLmono)
    (realizeParent_depth L hL0 hLmono)
  ⟨G, r, gradedParent_isTree (depth := fun v : {p : ℕ × ℕ // p.2 < L p.1} ↦ v.1.1)
      (par := realizeParent L hL0 hLmono) rfl rfl (realizeParent_depth L hL0 hLmono),
    fun h ↦ LinearOrder.lift' (fun u : {v // G.dist r v = h} ↦ u.1.1.2) fun u v heq ↦ by
      have hd := gradedParent_dist_eq (depth := fun v : {p : ℕ × ℕ // p.2 < L p.1} ↦ v.1.1)
        (par := realizeParent L hL0 hLmono) rfl rfl (realizeParent_depth L hL0 hLmono)
      exact Subtype.ext (Subtype.ext (Prod.ext (((hd u.1).symm.trans u.2).trans
        (((hd v.1).symm.trans v.2).symm)) heq))⟩

/-- Root vertex of `realizeLFORITree L hL0 hLmono`. -/
@[simp] theorem root_realizeLFORITree (L : ℕ → ℕ) (hL0 : L 0 = 1) (hLmono : Monotone L) :
    (realizeLFORITree L hL0 hLmono).root = realizeRoot L hL0 := by rfl

/-- In `realizeLFORITree L hL0 hLmono`, the level of vertex `(h, j)` is `h`. -/
@[simp] theorem level_realizeLFORITree (L : ℕ → ℕ) (hL0 : L 0 = 1) (hLmono : Monotone L)
    (v : {p : ℕ × ℕ // p.2 < L p.1}) : (realizeLFORITree L hL0 hLmono).level v = v.1.1 :=
  ((realizeLFORITree L hL0 hLmono).level_eq_dist v).trans
    (gradedParent_dist_eq (depth := fun v : {p : ℕ × ℕ // p.2 < L p.1} ↦ v.1.1)
      (par := realizeParent L hL0 hLmono) rfl rfl (realizeParent_depth L hL0 hLmono) v)

/-- Child characterization in `realizeLFORITree L hL0 hLmono` via `realizeParent`. -/
theorem isChild_realizeLFORITree_iff (L : ℕ → ℕ) (hL0 : L 0 = 1) (hLmono : Monotone L)
    {u v : {p : ℕ × ℕ // p.2 < L p.1}} :
    (realizeLFORITree L hL0 hLmono).IsChild u v ↔
      v ≠ realizeRoot L hL0 ∧ u = realizeParent L hL0 hLmono v := by
  rw [ORTree.isChild_iff_adj_and_level_eq, level_realizeLFORITree, level_realizeLFORITree]
  change ((v ≠ realizeRoot L hL0 ∧ u = realizeParent L hL0 hLmono v) ∨
      (u ≠ realizeRoot L hL0 ∧ v = realizeParent L hL0 hLmono u)) ∧ _ ↔ _
  refine ⟨?_, fun ⟨hv, hu⟩ ↦ ⟨Or.inl ⟨hv, hu⟩, by rw [hu, realizeParent_depth L hL0 hLmono v hv]⟩⟩
  rintro ⟨h | ⟨hu, rfl⟩, _⟩; · exact h
  · have := realizeParent_depth L hL0 hLmono u hu; omega

/-- For every monotone $L : \mathbb{N} \to \mathbb{N}$ with $L(0) = 1$,
`realizeLFORITree L hL0 hLmono` is an LFOR-`i`-tree. -/
theorem isLFORITree_realizeLFORITree (L : ℕ → ℕ) (hL0 : L 0 = 1) (hLmono : Monotone L) :
    (realizeLFORITree L hL0 hLmono).IsLFORITree := by
  let T := realizeLFORITree L hL0 hLmono
  have h1 : ∀ d : ℕ, 0 < L d := fun d ↦ by have := hL0 ▸ hLmono (Nat.zero_le d); omega
  have hray : ∀ (u : {p : ℕ × ℕ // p.2 < L p.1}) (k : ℕ), T.IsAncestor u
      ⟨(u.1.1 + k, u.1.2), u.2.trans_le (hLmono (Nat.le_add_right u.1.1 k))⟩ := fun u k ↦ by
    induction k with
    | zero => exact T.isAncestor_refl u
    | succ k ih =>
      let w : {p : ℕ × ℕ // p.2 < L p.1} :=
        ⟨(u.1.1 + k, u.1.2), u.2.trans_le (hLmono (Nat.le_add_right u.1.1 k))⟩
      let w' : {p : ℕ × ℕ // p.2 < L p.1} :=
        ⟨(u.1.1 + k + 1, u.1.2), u.2.trans_le (hLmono (Nat.le_add_right u.1.1 (k + 1)))⟩
      have hchild : T.IsChild w w' := (isChild_realizeLFORITree_iff L hL0 hLmono).mpr
        ⟨fun h ↦ by have := congrArg (fun x ↦ x.1.1) h; dsimp [w', realizeRoot] at this; omega,
          Subtype.ext (Prod.ext rfl (by simp [realizeParent, w, w', w.2]))⟩
      exact T.isAncestor_trans ih hchild.isAncestor
  refine ⟨⟨Infinite.of_injective (fun d : ℕ ↦ (⟨(d, 0), h1 d⟩ : {p : ℕ × ℕ // p.2 < L p.1}))
      (fun _ _ heq ↦ congrArg (fun x ↦ x.1.1) heq), fun h ↦ ?_⟩, fun u ↦
    Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ (⟨(u.1.1 + k, u.1.2), u.2.trans_le (hLmono (Nat.le_add_right u.1.1 k))⟩ :
        {p : ℕ × ℕ // p.2 < L p.1}))
      (fun _ _ heq ↦ by have := congrArg (fun x ↦ x.1.1) heq; dsimp at this; omega) (hray u)⟩
  have : Finite {v // T.level v ≤ h} := Finite.of_injective
    (fun v : {v // T.level v ≤ h} ↦ (⟨⟨v.1.1.1, Nat.lt_succ_of_le
      ((level_realizeLFORITree L hL0 hLmono v.1).symm.trans_le v.2)⟩, ⟨v.1.1.2, v.1.2⟩⟩ :
        Σ i : Fin (h + 1), Fin (L i.1)))
    fun u v heq ↦ Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun s ↦ s.1.1) heq)
      (by have h1 := congrArg (fun s ↦ s.2.1) heq; exact h1)))
  exact Set.toFinite _

/-- At every truncation height $h \in \mathbb{N}$, `(realizeLFORITree L hL0 hLmono).trunc h` has
exactly $L(h)$ leaves. -/
@[simp] theorem trunc_realizeLFORITree_leafCount (L : ℕ → ℕ) (hL0 : L 0 = 1) (hLmono : Monotone L)
    (h : ℕ) : ((realizeLFORITree L hL0 hLmono).trunc h).leafCount = L h := by
  rw [(isLFORITree_realizeLFORITree L hL0 hLmono).trunc_leafCount_eq h]
  exact (Nat.card_congr ⟨fun v ↦ ⟨v.1.1.2,
      v.1.2.trans_eq (congrArg L ((level_realizeLFORITree L hL0 hLmono v.1).symm.trans v.2))⟩,
    fun j ↦ ⟨⟨(h, j.1), j.2⟩, level_realizeLFORITree L hL0 hLmono _⟩,
    fun v ↦ Subtype.ext (Subtype.ext (Prod.ext
      ((level_realizeLFORITree L hL0 hLmono v.1).symm.trans v.2).symm rfl)),
    fun _ ↦ Fin.ext rfl⟩).trans (Nat.card_fin (L h))

namespace ORTree

/-- In any ordered rooted tree `T`, `T.toORTreePoset '' T.levelSet h` is an antichain. -/
theorem isAntichain_image_levelSet {V : Type*} (T : ORTree V) (h : ℕ) :
    IsAntichain (· ≤ ·) (T.toORTreePoset '' T.levelSet h) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hle
  have hlt := T.level_lt_of_isAncestor_ne (T.toORTreePoset_le_iff.mp hle)
    (fun heq ↦ hne (congrArg T.toORTreePoset heq.symm))
  rw [T.mem_levelSet_iff.mp hu, T.mem_levelSet_iff.mp hv] at hlt; exact lt_irrefl h hlt

/-- On an LFOR-`i`-tree `T`, every truncation leaf count `λ(T_h)` is bounded above by `T.width`. -/
theorem IsLFORITree.coe_trunc_leafCount_le_width {V : Type*} {T : ORTree V} (hT : T.IsLFORITree)
    (h : ℕ) : ((T.trunc h).leafCount : ℕ∞) ≤ T.width := by
  rw [T.width_def, hT.trunc_leafCount_eq h]
  have _ : Finite (T.levelSet h) := (hT.1.finite_levelSet h).to_subtype
  have hle := encard_le_posetWidth (T.isAntichain_image_levelSet h)
  rwa [T.toORTreePoset.injective.encard_image, ← ENat.card_coe_set_eq,
    ENat.card_eq_coe_natCard] at hle

/-- If `(T.trunc h).leafCount → ∞` on an LFOR-`i`-tree `T`, then `T.width = ⊤`. -/
theorem IsLFORITree.width_eq_top_of_tendsto_trunc_leafCount {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) (htend : Tendsto (fun h : ℕ ↦ (T.trunc h).leafCount) atTop atTop) :
    T.width = ⊤ := by
  cases hw : T.width with
  | top => rfl
  | coe m =>
    obtain ⟨h, hh⟩ := (htend.eventually_gt_atTop m).exists
    exact absurd (Nat.cast_le.mp (hw ▸ hT.coe_trunc_leafCount_le_width h)) (not_le_of_gt hh)

/-- Strengthened natural lower bound at positive anchor levels: for any LFOR-`i`-tree `T` and
`1 ≤ k ≤ h`, `(h - k + 2) ^ λ(T_k) ≤ s(T_h)`. -/
theorem IsLFORITree.pow_add_two_trunc_leafCount_le_subtreeCount {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) : ∀ {k h : ℕ}, 1 ≤ k → k ≤ h →
      (h - k + 2) ^ (T.trunc k).leafCount ≤ (T.trunc h).subtreeCount
  | 1, h + 1, _, _ => by
    classical
    let _ := hT.1.locallyFinite
    rw [Nat.succ_sub_succ, Nat.sub_zero, T.trunc_succ_subtreeCount_eq_prod_childrenFinset h,
      hT.trunc_succ_leafCount_eq_sum_childrenFinset 0, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun c _ ↦ ?_
    have hb := (hT.sectorTree c).pow_trunc_leafCount_le_subtreeCount (Nat.zero_le h)
    rw [trunc_zero_leafCount, Nat.sub_zero, pow_one] at hb
    rw [trunc_zero_leafCount, pow_one]; omega
  | k + 2, h + 1, _, _ => by
    classical
    let _ := hT.1.locallyFinite
    rw [Nat.succ_sub_succ, T.trunc_succ_subtreeCount_eq_prod_childrenFinset h,
      hT.trunc_succ_leafCount_eq_sum_childrenFinset (k + 1), ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun c _ ↦
      ((hT.sectorTree c).pow_add_two_trunc_leafCount_le_subtreeCount (by omega)
        (by omega)).trans (Nat.le_add_left _ 1)

/-! ### Logarithmic Leaf Growth (`λ_h = ⌊log_2 (h + 2)⌋`) -/

/-- On any LFOR-`i`-tree `T` with $\lambda(T_h) = \lfloor \log_2(h + 2) \rfloor$, for $i \ge 1$
and $2^i - 2 \le h \le 2^{i + 1} - 3$, both $\lambda(T_{2^i - 2})$ and $\lambda(T_h)$ equal $i$,
and $(h + 3 - 2^i)^i \le s(T_h) \le (h + 1)^i$. -/
theorem IsLFORITree.natLog_two_subtreeCount_bounds {V : Type*} {T : ORTree V} (hT : T.IsLFORITree)
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = Nat.log 2 (h + 2)) {i h : ℕ} (hi : 1 ≤ i)
    (hlo : 2 ^ i - 2 ≤ h) (hhi : h ≤ 2 ^ (i + 1) - 3) :
    (T.trunc (2 ^ i - 2)).leafCount = i ∧ (T.trunc h).leafCount = i ∧
      (h + 3 - 2 ^ i) ^ i ≤ (T.trunc h).subtreeCount ∧ (T.trunc h).subtreeCount ≤ (h + 1) ^ i := by
  have h2i : 2 ≤ 2 ^ i := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) hi)
  have h2i1 : 4 ≤ 2 ^ (i + 1) := by rw [pow_succ]; omega
  have hlog : ∀ m : ℕ, 2 ^ i ≤ m → m < 2 ^ (i + 1) → Nat.log 2 m = i := fun m hm₁ hm₂ ↦
    (Nat.log_eq_iff (Or.inl (by omega))).mpr ⟨hm₁, hm₂⟩
  have hLk : (T.trunc (2 ^ i - 2)).leafCount = i := by
    rw [hL, show 2 ^ i - 2 + 2 = 2 ^ i by omega]; exact hlog _ le_rfl (by rw [pow_succ]; omega)
  have hLh : (T.trunc h).leafCount = i := (hL h).trans (hlog (h + 2) (by omega) (by omega))
  obtain ⟨hb₁, hb₂⟩ := hT.easy_subtreeCount_bounds hlo
  rw [hLk, show h - (2 ^ i - 2) + 1 = h + 3 - 2 ^ i by omega] at hb₁
  rw [hLh] at hb₂; exact ⟨hLk, hLh, hb₁, hb₂⟩

/-- Endpoint specialization at $h = 2^{i + 1} - 3$ ($i \ge 1$) for an LFOR-`i`-tree with
$\lambda(T_h) = \lfloor \log_2(h + 2) \rfloor$: $(2^i)^i \le s(T_{2^{i + 1} - 3}) \le
(2^{i + 1} - 2)^i$. -/
theorem IsLFORITree.natLog_two_endpoint_subtreeCount_bounds {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) (hL : ∀ h : ℕ, (T.trunc h).leafCount = Nat.log 2 (h + 2)) {i : ℕ}
    (hi : 1 ≤ i) :
    (2 ^ i) ^ i ≤ (T.trunc (2 ^ (i + 1) - 3)).subtreeCount ∧
      (T.trunc (2 ^ (i + 1) - 3)).subtreeCount ≤ (2 ^ (i + 1) - 2) ^ i := by
  have h2i : 2 ≤ 2 ^ i := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) hi)
  have h2i1 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  obtain ⟨_, _, hb₁, hb₂⟩ := hT.natLog_two_subtreeCount_bounds hL hi (h := 2 ^ (i + 1) - 3)
    (by omega) le_rfl
  rw [show 2 ^ (i + 1) - 3 + 3 - 2 ^ i = 2 ^ i by omega] at hb₁
  rw [show 2 ^ (i + 1) - 3 + 1 = 2 ^ (i + 1) - 2 by omega] at hb₂; exact ⟨hb₁, hb₂⟩

end ORTree

/-- Bernoulli squeeze: if $0 \le x_i \le 1$ eventually and $i x_i \to 0$, then
$(1 - x_i)^i \to 1$. -/
theorem tendsto_one_sub_pow_of_tendsto_mul_zero {x : ℕ → ℝ}
    (hx0 : ∀ᶠ i : ℕ in atTop, 0 ≤ x i) (hx1 : ∀ᶠ i : ℕ in atTop, x i ≤ 1)
    (hmul : Tendsto (fun i : ℕ ↦ (i : ℝ) * x i) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ ↦ (1 - x i) ^ i) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hmul) tendsto_const_nhds
    (hx1.mono fun i hi ↦ by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x i) i)
    ((hx0.and hx1).mono fun _ ⟨hi0, hi1⟩ ↦ pow_le_one₀ (by linarith) (by linarith))

/-- The ratio $((2^{i + 1} - 2)^i) / ((2^i)^i)$ between the natural upper and lower subtree bounds
at $h = 2^{i + 1} - 3$ is asymptotically equivalent to $2^i$ as $i \to \infty$. -/
theorem isEquivalent_natLog_two_bound_ratio :
    (fun i : ℕ ↦ (((2 ^ (i + 1) - 2 : ℕ) ^ i : ℕ) : ℝ) / (((2 ^ i) ^ i : ℕ) : ℝ)) ~[atTop]
      (fun i : ℕ ↦ (2 : ℝ) ^ i) := by
  apply isEquivalent_of_tendsto_one
  have hzero : Tendsto (fun i : ℕ ↦ (i : ℝ) * (1 / 2 : ℝ) ^ i) atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).congr fun i ↦ by
      simp [div_eq_mul_inv]
  refine (tendsto_one_sub_pow_of_tendsto_mul_zero (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)) hzero).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i _
  have h2i_ge : (2 : ℕ) ≤ 2 ^ (i + 1) :=
    (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  rw [Pi.div_apply, Nat.cast_pow, Nat.cast_sub h2i_ge, Nat.cast_pow, Nat.cast_pow, pow_succ]
  push_cast
  have hfac : (2 : ℝ) ^ i * 2 - 2 = 2 * (2 : ℝ) ^ i * (1 - (1 / 2 : ℝ) ^ i) := by
    rw [one_div_pow]; field_simp [h2pos.ne']
  rw [hfac, mul_pow, mul_pow]; field_simp [h2pos.ne', (pow_pos h2pos i).ne']

/-- Concrete existence of an LFOR-`i`-tree satisfying $\lambda(T_h) = \lfloor \log_2(h + 2) \rfloor$
for all $h \in \mathbb{N}$. -/
theorem exists_isLFORITree_leafCount_natLog_two :
    ∃ (V : Type) (T : ORTree V),
      T.IsLFORITree ∧ T.width = ⊤ ∧ ∀ h : ℕ, (T.trunc h).leafCount = Nat.log 2 (h + 2) := by
  let L : ℕ → ℕ := fun h ↦ Nat.log 2 (h + 2)
  have hLmono : Monotone L := fun _ _ _ ↦ Nat.log_mono_right (by omega)
  have hT := isLFORITree_realizeLFORITree L (by decide) hLmono
  have hL := trunc_realizeLFORITree_leafCount L (by decide) hLmono
  exact ⟨_, _, hT, hT.width_eq_top_of_tendsto_trunc_leafCount (tendsto_atTop_atTop.mpr fun m ↦
    ⟨2 ^ m, fun h _ ↦ (hL h).symm ▸ Nat.le_log_of_pow_le (by omega) (by omega)⟩), hL⟩

/-! ### Sub-Threshold Mock-Inverses and Tight Power Asymptotics -/

/-- Normalized lower and upper bounds on $s(T_{f(i + 1) - 1}) / f(i + 1)^i$ when $\lambda(T_h) =
f^*(h)$. -/
theorem eventually_subtreeCount_div_fsucc_bounds {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) {f : ℕ → ℕ} (hlt_ev : ∀ᶠ i : ℕ in atTop, f i < f (i + 1))
    (hlam_ev : ∀ᶠ i : ℕ in atTop, mockInverse f (f i) = i ∧ mockInverse f (f (i + 1) - 1) = i)
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = mockInverse f h) :
    ∀ᶠ i : ℕ in atTop,
      (1 - (f i : ℝ) / (f (i + 1) : ℝ)) ^ i ≤
        ((T.trunc (f (i + 1) - 1)).subtreeCount : ℝ) / ((f (i + 1) : ℝ) ^ i) ∧
      ((T.trunc (f (i + 1) - 1)).subtreeCount : ℝ) / ((f (i + 1) : ℝ) ^ i) ≤ 1 := by
  filter_upwards [hlt_ev, hlam_ev] with i hlt ⟨hlam₁, hlam₂⟩
  obtain ⟨hb₁, hb₂⟩ := hT.easy_subtreeCount_bounds (by omega : f i ≤ f (i + 1) - 1)
  rw [hL (f i), hlam₁, show f (i + 1) - 1 - f i + 1 = f (i + 1) - f i by omega] at hb₁
  rw [hL (f (i + 1) - 1), hlam₂, show f (i + 1) - 1 + 1 = f (i + 1) by omega] at hb₂
  have hf1_pos : (0 : ℝ) < (f (i + 1) : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq : (1 - (f i : ℝ) / (f (i + 1) : ℝ)) ^ i =
      (((f (i + 1) - f i : ℕ) ^ i : ℕ) : ℝ) / ((f (i + 1) : ℝ) ^ i) := by
    rw [Nat.cast_pow, Nat.cast_sub hlt.le, ← div_pow, sub_div, div_self hf1_pos.ne']
  exact ⟨heq ▸ div_le_div_of_nonneg_right (by exact_mod_cast hb₁) (pow_pos hf1_pos i).le,
    (div_le_one (pow_pos hf1_pos i)).mpr (by exact_mod_cast hb₂)⟩

/-- Ratio $((f(i + 1) - 1)^i) / f(i + 1)^i \to 1$ whenever $i / f(i + 1) \to 0$. -/
theorem tendsto_pred_pow_div_pow_one {f : ℕ → ℕ}
    (hf_pos : ∀ᶠ i : ℕ in atTop, 1 ≤ f (i + 1))
    (h1_mul : Tendsto (fun i : ℕ ↦ (i : ℝ) * (1 / (f (i + 1) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ ↦ (((f (i + 1) - 1 : ℕ) : ℝ) ^ i) / ((f (i + 1) : ℝ) ^ i)) atTop (𝓝 1) :=
  (tendsto_one_sub_pow_of_tendsto_mul_zero (Eventually.of_forall fun _ ↦ by positivity)
    (hf_pos.mono fun _ hi ↦ (div_le_one (Nat.cast_pos.mpr hi)).mpr (Nat.one_le_cast.mpr hi))
    h1_mul).congr' <| hf_pos.mono fun i hi ↦ by
      dsimp only
      rw [← div_pow, Nat.cast_sub hi, Nat.cast_one, sub_div, div_self (Nat.cast_pos.mpr hi).ne']

namespace ORTree

/-- Any LFOR-`i`-tree whose truncation leaf-count profile equals `mockInverse f` for `f` strictly
increasing on $\{1, 2, \dots\}$ has infinite poset width `T.width = ⊤`. -/
theorem IsLFORITree.width_eq_top_of_mockInverse_strictMonoOn {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) {f : ℕ → ℕ} (hf : StrictMonoOn f (Ici 1))
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = mockInverse f h) : T.width = ⊤ :=
  hT.width_eq_top_of_tendsto_trunc_leafCount <|
    (tendsto_mockInverse_atTop (tendsto_atTop_of_strictMonoOn_Ici hf)).congr fun h ↦ (hL h).symm

/-- If `T` is an LFOR-`i`-tree with $\lambda(T_h) = f^*(h)$ for $f : \mathbb{N} \to \mathbb{N}$
strictly increasing on $\{1, 2, \dots\}$ and $f(i) / f(i + 1) = o(1 / i)$, then at the jump
predecessors $h_i = f(i + 1) - 1$ we have $s(T_{h_i}) / h_i^{\lambda(T_{h_i})} \to 1$. -/
theorem IsLFORITree.tendsto_subtreeCount_div_pow_of_isLittleO {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) {f : ℕ → ℕ} (hf : StrictMonoOn f (Ici 1))
    (ho : (fun i : ℕ ↦ (f i : ℝ) / (f (i + 1) : ℝ)) =o[atTop] (fun i : ℕ ↦ 1 / (i : ℝ)))
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = mockInverse f h) :
    Tendsto (fun i : ℕ ↦ ((T.trunc (f (i + 1) - 1)).subtreeCount : ℝ) /
      (((f (i + 1) - 1 : ℕ) : ℝ) ^ (T.trunc (f (i + 1) - 1)).leafCount)) atTop (𝓝 1) := by
  have hmul : Tendsto (fun i : ℕ ↦ (i : ℝ) * ((f i : ℝ) / (f (i + 1) : ℝ))) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero.congr' ((eventually_ge_atTop 1).mono fun i hi ↦ by
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hi0])
  have hfi_lt : ∀ i ≥ 1, f i < f (i + 1) := fun i hi ↦ hf hi (mem_Ici.mpr (by omega)) (by omega)
  have hlam_ev : ∀ᶠ i : ℕ in atTop, mockInverse f (f i) = i ∧ mockInverse f (f (i + 1) - 1) = i :=
    (eventually_ge_atTop 1).mono fun i hi ↦ ⟨mockInverse_apply_self hf hi,
      mockInverse_eq_of_mem_Ico hf hi (by have := hfi_lt i hi; omega)
        (by have := hfi_lt i hi; omega)⟩
  have hbounds := eventually_subtreeCount_div_fsucc_bounds hT
    ((eventually_ge_atTop 1).mono hfi_lt) hlam_ev hL
  have hpow : Tendsto (fun i : ℕ ↦ (1 - (f i : ℝ) / (f (i + 1) : ℝ)) ^ i) atTop (𝓝 1) :=
    tendsto_one_sub_pow_of_tendsto_mul_zero ((eventually_ge_atTop 1).mono fun _ _ ↦ by positivity)
      ((eventually_ge_atTop 1).mono fun i hi ↦
        (div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (hfi_lt i hi)))).mpr
          (Nat.cast_le.mpr (hfi_lt i hi).le)) hmul
  have hs_div_f := tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow tendsto_const_nhds
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  have h1_mul : Tendsto (fun i : ℕ ↦ (i : ℝ) * (1 / (f (i + 1) : ℝ))) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop 2).mono fun _ _ ↦ by positivity)
      ((eventually_ge_atTop 2).mono fun i hi ↦ mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr
          (by have := hf self_mem_Ici (mem_Ici.mpr (by omega : 1 ≤ i)) (by omega); omega))
          (Nat.cast_nonneg _)) (Nat.cast_nonneg i)) hmul
  have hh_div_f := tendsto_pred_pow_div_pow_one
    ((eventually_ge_atTop 1).mono fun i hi ↦ by have := hfi_lt i hi; omega) h1_mul
  have hquot := hs_div_f.div hh_div_f one_ne_zero; rw [div_one] at hquot
  refine hquot.congr' ((eventually_ge_atTop 1).and hlam_ev |>.mono fun i ⟨hi, _, hlam₂⟩ ↦ ?_)
  have hf_pos : (0 : ℝ) < ((f (i + 1) : ℝ) ^ i) :=
    pow_pos (Nat.cast_pos.mpr (by have := hfi_lt i hi; omega)) i
  dsimp only; rw [hL (f (i + 1) - 1), hlam₂]; exact div_div_div_cancel_right₀ hf_pos.ne' _ _

/-- Under the hypotheses of `tendsto_subtreeCount_div_pow_of_isLittleO`,
$s(T_h) \sim h^{\lambda(T_h)}$ for infinitely many truncation heights $h \in \mathbb{N}$. -/
theorem IsLFORITree.asymptoticallyEquivalentInfinitelyOften_of_isLittleO {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) {f : ℕ → ℕ} (hf : StrictMonoOn f (Ici 1))
    (ho : (fun i : ℕ ↦ (f i : ℝ) / (f (i + 1) : ℝ)) =o[atTop] (fun i : ℕ ↦ 1 / (i : ℝ)))
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = mockInverse f h) :
    AsymptoticallyEquivalentInfinitelyOften (fun h ↦ ((T.trunc h).subtreeCount : ℝ))
      (fun h ↦ (h : ℝ) ^ (T.trunc h).leafCount) := by
  refine ⟨fun j ↦ f (j + 2) - 1, fun j₁ j₂ hlt ↦ ?_,
    (hT.tendsto_subtreeCount_div_pow_of_isLittleO hf ho hL).comp (tendsto_add_atTop_nat 1)⟩
  have h1 := hf self_mem_Ici (mem_Ici.mpr (by omega : 1 ≤ j₁ + 2)) (by omega)
  have h2 := hf (mem_Ici.mpr (by omega : 1 ≤ j₁ + 2))
    (mem_Ici.mpr (by omega : 1 ≤ j₂ + 2)) (by omega)
  dsimp only; omega

end ORTree

/-! ### Fractional Polylogarithmic Growth (`λ_h = ⌊(log_2(h + 2))^ε⌋`, `0 < ε < 1`) -/

/-- Discrete threshold sequence $f_\varepsilon(i) = \lceil 2^{i^{1/\varepsilon}} \rceil - 2$ for
$i \ge 1$ (and $0$ at $i = 0$), whose mock-inverse is $\lfloor (\log_2(h + 2))^\varepsilon
\rfloor$. -/
noncomputable def lgEpsThreshold (ε : ℝ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else Nat.ceil ((2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹)) - 2

private lemma mul_rpow_sub_one_lt_rpow_add_one_sub {β x : ℝ} (hβ : 1 < β) (hx : 0 < x) :
    β * x ^ (β - 1) < (x + 1) ^ β - x ^ β := by
  let c := β * x ^ (β - 1)
  have hder := fun (t : ℝ) (ht : t ∈ Icc x (x + 1)) ↦
    ((hasDerivAt_id' t).rpow_const (p := β) (Or.inl (hx.trans_le ht.1).ne')).fun_sub
      ((hasDerivAt_id' t).const_mul c)
  have hmono : StrictMonoOn (fun s : ℝ ↦ s ^ β - c * s) (Icc x (x + 1)) :=
    strictMonoOn_of_deriv_pos (convex_Icc x (x + 1))
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hder t ⟨ht.1.le, ht.2.le⟩).deriv]
        have hlt := mul_lt_mul_of_pos_left
          (rpow_lt_rpow hx.le ht.1 (by linarith : 0 < β - 1)) (zero_lt_one.trans hβ)
        dsimp only [c]; linarith
  have := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp only at this; linarith

private lemma rpow_inv_succ_sub_gt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {x : ℝ} (hx : 1 ≤ x) :
    1 < (x + 1) ^ ε⁻¹ - x ^ ε⁻¹ := by
  have hβ : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  have := one_le_rpow hx (by linarith : (0 : ℝ) ≤ ε⁻¹ - 1)
  nlinarith [mul_rpow_sub_one_lt_rpow_add_one_sub hβ (zero_lt_one.trans_le hx)]

private lemma two_le_rpow_lgEps {ε : ℝ} (hε0 : 0 < ε) {i : ℕ} (hi : 1 ≤ i) :
    (2 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) ∧ 2 ≤ Nat.ceil ((2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹)) := by
  have h : (2 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) := (rpow_one (2 : ℝ)).symm.trans_le <|
    rpow_le_rpow_of_exponent_le one_le_two
      (one_le_rpow (Nat.one_le_cast.mpr hi) (inv_pos.mpr hε0).le)
  exact ⟨h, by exact_mod_cast h.trans (Nat.le_ceil _)⟩

/-- For $0 < \varepsilon < 1$, `lgEpsThreshold ε` is strictly increasing on $\{1, 2, \dots\}$. -/
theorem strictMonoOn_lgEpsThreshold {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (lgEpsThreshold ε) (Ici 1) := fun a ha b _ hab ↦ by
  have ha1 : 1 ≤ a := mem_Ici.mp ha
  have hgap : (a : ℝ) ^ ε⁻¹ + 1 < (b : ℝ) ^ ε⁻¹ := by
    have hle : ((a + 1 : ℕ) : ℝ) ^ ε⁻¹ ≤ (b : ℝ) ^ ε⁻¹ :=
      rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : a + 1 ≤ b)) (inv_pos.mpr hε0).le
    push_cast at hle; linarith [rpow_inv_succ_sub_gt_one hε0 hε1 (Nat.one_le_cast.mpr ha1)]
  have htwo : 2 * (2 : ℝ) ^ ((a : ℝ) ^ ε⁻¹) < (2 : ℝ) ^ ((b : ℝ) ^ ε⁻¹) :=
    (show 2 * (2 : ℝ) ^ ((a : ℝ) ^ ε⁻¹) = (2 : ℝ) ^ ((a : ℝ) ^ ε⁻¹ + 1) by
      rw [rpow_add two_pos, rpow_one]; ring).trans_lt (rpow_lt_rpow_of_exponent_lt one_lt_two hgap)
  have hceil_lt :
      Nat.ceil ((2 : ℝ) ^ ((a : ℝ) ^ ε⁻¹)) < Nat.ceil ((2 : ℝ) ^ ((b : ℝ) ^ ε⁻¹)) :=
    Nat.cast_lt.mp <|
      (show (Nat.ceil ((2 : ℝ) ^ ((a : ℝ) ^ ε⁻¹)) : ℝ) < (2 : ℝ) ^ ((b : ℝ) ^ ε⁻¹) by
        linarith [(two_le_rpow_lgEps hε0 ha1).1,
          Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ ((a : ℝ) ^ ε⁻¹))]).trans_le
        (Nat.le_ceil _)
  have h2ceil := (two_le_rpow_lgEps hε0 ha1).2
  simp only [lgEpsThreshold, show a ≠ 0 by omega, show b ≠ 0 by omega, ↓reduceIte]; omega

/-- Equivalence between threshold bounds for `lgEpsThreshold ε` and the floor of
$(\log_2(h + 2))^\varepsilon$. -/
theorem lgEpsThreshold_le_iff {ε : ℝ} (hε0 : 0 < ε) {i h : ℕ} (hi : 1 ≤ i) :
    lgEpsThreshold ε i ≤ h ↔ i ≤ Nat.floor ((Real.logb 2 ((h : ℝ) + 2)) ^ ε) := by
  have h2ceil := (two_le_rpow_lgEps hε0 hi).2
  have hlogb_nn : 0 ≤ Real.logb 2 ((h : ℝ) + 2) :=
    logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) h])
  simp only [lgEpsThreshold, show i ≠ 0 by omega, ↓reduceIte]
  rw [Nat.le_floor_iff (rpow_nonneg hlogb_nn ε)]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hpow_le : (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) ≤ (h : ℝ) + 2 := (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹)) ≤ h + 2))
    have hrpow := rpow_le_rpow (by positivity)
      ((le_logb_iff_rpow_le one_lt_two (by positivity)).mpr hpow_le) hε0.le
    rwa [← rpow_mul (Nat.cast_nonneg i), inv_mul_cancel₀ hε0.ne', rpow_one] at hrpow
  · have hrpow := rpow_le_rpow (Nat.cast_nonneg i) hle (inv_pos.mpr hε0).le
    rw [← rpow_mul hlogb_nn, mul_inv_cancel₀ hε0.ne', rpow_one] at hrpow
    have hpow_le : (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) ≤ ((h + 2 : ℕ) : ℝ) := by
      push_cast; exact (le_logb_iff_rpow_le one_lt_two (by positivity)).mp hrpow
    have := Nat.ceil_le.mpr hpow_le; omega

/-- For $0 < \varepsilon < 1$ and all $h \in \mathbb{N}$,
$\lfloor (\log_2(h + 2))^\varepsilon \rfloor$ equals `mockInverse (lgEpsThreshold ε) h`. -/
theorem floor_logb_rpow_eq_mockInverse {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (h : ℕ) :
    Nat.floor ((Real.logb 2 ((h : ℝ) + 2)) ^ ε) = mockInverse (lgEpsThreshold ε) h := by
  have h1 : lgEpsThreshold ε 1 = 0 := by simp [lgEpsThreshold, rpow_one]
  let m := Nat.floor ((Real.logb 2 ((h : ℝ) + 2)) ^ ε)
  have hm1 : 1 ≤ m := (lgEpsThreshold_le_iff hε0 le_rfl).mp (by omega)
  have hm_hi : h < lgEpsThreshold ε (m + 1) := by
    by_contra hle; push Not at hle
    have := (lgEpsThreshold_le_iff hε0 (by omega : 1 ≤ m + 1)).mp hle; omega
  exact (mockInverse_eq_of_mem_Ico (strictMonoOn_lgEpsThreshold hε0 hε1) hm1
    ((lgEpsThreshold_le_iff hε0 hm1).mpr le_rfl) hm_hi).symm

/-- Sub-threshold decay for `lgEpsThreshold ε`:
$f_\varepsilon(i) / f_\varepsilon(i + 1) = o(1 / i)$ as $i \to \infty$ for $0 < \varepsilon < 1$. -/
theorem isLittleO_lgEpsThreshold {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (fun i : ℕ ↦ (lgEpsThreshold ε i : ℝ) / (lgEpsThreshold ε (i + 1) : ℝ)) =o[atTop]
      (fun i : ℕ ↦ 1 / (i : ℝ)) := by
  have hβ : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
  have hβ0 : 0 < ε⁻¹ - 1 := sub_pos.mpr hβ
  let c : ℝ := ε⁻¹ * Real.log 2
  have hc : 0 < c := mul_pos (inv_pos.mpr hε0) (log_pos one_lt_two)
  let u : ℕ → ℝ := fun i ↦ c * (i : ℝ) ^ (ε⁻¹ - 1)
  have hu_top : Tendsto u atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop)
  let m : ℕ := Nat.ceil (ε⁻¹ - 1)⁻¹
  have hbound : Tendsto (fun i : ℕ ↦ (2 * c⁻¹ ^ m) * (u i ^ m * Real.exp (-u i))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := 2 * c⁻¹ ^ m)).mul
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hu_top)
  have hprod_zero : Tendsto (fun i : ℕ ↦
      (i : ℝ) * ((lgEpsThreshold ε i : ℝ) / (lgEpsThreshold ε (i + 1) : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_ge_atTop 2).mono fun _ _ ↦ by positivity) ?_ hbound
    filter_upwards [eventually_ge_atTop 2] with i hi
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
    have hexp_gap : (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹ - ((i + 1 : ℕ) : ℝ) ^ ε⁻¹) ≤ Real.exp (-u i) := by
      rw [rpow_def_of_pos two_pos, Real.exp_le_exp]; push_cast
      have := mul_lt_mul_of_pos_left (mul_rpow_sub_one_lt_rpow_add_one_sub hβ hi_pos)
        (log_pos one_lt_two)
      dsimp only [u, c]; linarith
    have hb_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ ε⁻¹) := by
      have hstep := rpow_inv_succ_sub_gt_one hε0 hε1 hi1
      have h1r := one_le_rpow hi1 (inv_pos.mpr hε0).le
      exact (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num).trans_le <|
        rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    have hnum_le : (lgEpsThreshold ε i : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) := by
      simp only [lgEpsThreshold, show i ≠ 0 by omega, ↓reduceIte]
      rw [Nat.cast_sub (two_le_rpow_lgEps hε0 (by omega)).2]; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹))]
    have hden_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ ε⁻¹) ≤
        (lgEpsThreshold ε (i + 1) : ℝ) := by
      simp only [lgEpsThreshold, Nat.succ_ne_zero, ↓reduceIte]
      have h4c : 4 ≤ Nat.ceil ((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ ε⁻¹)) := by
        exact_mod_cast hb_ge.trans (Nat.le_ceil _)
      have hle_c := Nat.le_ceil ((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ ε⁻¹))
      rw [Nat.cast_sub (by omega : 2 ≤ Nat.ceil _)]; linarith
    have hrat_le : (lgEpsThreshold ε i : ℝ) / (lgEpsThreshold ε (i + 1) : ℝ) ≤
        2 * Real.exp (-u i) := by
      calc (lgEpsThreshold ε i : ℝ) / (lgEpsThreshold ε (i + 1) : ℝ)
          ≤ (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) /
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ ε⁻¹)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = 2 * (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹ - ((i + 1 : ℕ) : ℝ) ^ ε⁻¹) := by
            rw [rpow_sub two_pos]; ring
        _ ≤ 2 * Real.exp (-u i) := mul_le_mul_of_nonneg_left hexp_gap zero_le_two
    have hi_le : (i : ℝ) ≤ c⁻¹ ^ m * u i ^ m := by
      have hm_ge : (1 : ℝ) ≤ (ε⁻¹ - 1) * (m : ℝ) :=
        (mul_inv_cancel₀ hβ0.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hβ0.le)
      have hr : (i : ℝ) ≤ ((i : ℝ) ^ (ε⁻¹ - 1)) ^ m := by
        simpa only [rpow_one, ← rpow_mul hi_pos.le, ← rpow_natCast] using
          rpow_le_rpow_of_exponent_le hi1 hm_ge
      exact hr.trans_eq
        (by dsimp only [u]; rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
    calc (i : ℝ) * ((lgEpsThreshold ε i : ℝ) / (lgEpsThreshold ε (i + 1) : ℝ))
        ≤ (i : ℝ) * (2 * Real.exp (-u i)) := mul_le_mul_of_nonneg_left hrat_le hi_pos.le
      _ ≤ (c⁻¹ ^ m * u i ^ m) * (2 * Real.exp (-u i)) :=
          mul_le_mul_of_nonneg_right hi_le (by positivity)
      _ = (2 * c⁻¹ ^ m) * (u i ^ m * Real.exp (-u i)) := by ring
  refine (isLittleO_iff_tendsto' ((eventually_ge_atTop 1).mono fun i _ h0 ↦
    by linarith [show (0 : ℝ) < 1 / (i : ℝ) by positivity])).mpr
    (hprod_zero.congr' ((eventually_ge_atTop 1).mono fun i hi ↦ by
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hi0]))

namespace ORTree

/-- Interval subtree-count bounds for an LFOR-`i`-tree `T` with
$\lambda(T_h) = \lfloor (\log_2(h + 2))^\varepsilon \rfloor$ ($0 < \varepsilon < 1$): for $i \ge 1$
and $2^{i^{1/\varepsilon}} - 2 \le h \le 2^{(i + 1)^{1/\varepsilon}} - 3$, we have
$\lambda(T_h) = i$ and $(h - 2^{i^{1/\varepsilon}} + 3)^i \le s(T_h) \le (h + 1)^i$. -/
theorem IsLFORITree.logb_rpow_subtreeCount_bounds {V : Type*} {T : ORTree V} (hT : T.IsLFORITree)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = Nat.floor ((Real.logb 2 ((h : ℝ) + 2)) ^ ε))
    {i h : ℕ} (hi : 1 ≤ i) (hlo : (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) - 2 ≤ (h : ℝ))
    (hhi : (h : ℝ) ≤ (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ ε⁻¹) - 3) :
    (T.trunc h).leafCount = i ∧
      ((h : ℝ) - (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) + 3) ^ i ≤ ((T.trunc h).subtreeCount : ℝ) ∧
        ((T.trunc h).subtreeCount : ℝ) ≤ ((h : ℝ) + 1) ^ i := by
  let f := lgEpsThreshold ε
  have hf : StrictMonoOn f (Ici 1) := strictMonoOn_lgEpsThreshold hε0 hε1
  have hfi_le : f i ≤ h := by
    simp only [f, lgEpsThreshold, show i ≠ 0 by omega, ↓reduceIte]
    have := Nat.ceil_le.mpr
      (by push_cast; linarith : (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) ≤ ((h + 2 : ℕ) : ℝ))
    omega
  have hh_lt : h < f (i + 1) := by
    simp only [f, lgEpsThreshold, Nat.succ_ne_zero, ↓reduceIte]
    have hceil_nat : h + 3 ≤ Nat.ceil ((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ ε⁻¹)) := by
      exact_mod_cast (by linarith : (h : ℝ) + 3 ≤ (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ ε⁻¹)).trans
        (Nat.le_ceil _)
    omega
  have hLh : (T.trunc h).leafCount = i := by
    rw [hL, floor_logb_rpow_eq_mockInverse hε0 hε1, mockInverse_eq_of_mem_Ico hf hi hfi_le hh_lt]
  refine ⟨hLh, ?_, by have hb := hT.subtreeCount_le_pow_trunc_leafCount h; rw [hLh] at hb
                      exact_mod_cast hb⟩
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have h1 := (hT.easy_subtreeCount_bounds (Nat.zero_le h)).1
    rw [T.trunc_zero_leafCount, Nat.sub_zero, pow_one] at h1
    rw [show ((h : ℝ) - (2 : ℝ) ^ (((1 : ℕ) : ℝ) ^ ε⁻¹) + 3) ^ (1 : ℕ) = (h : ℝ) + 1 by
      simp [one_rpow]; ring]
    exact_mod_cast h1
  · have hstep2 : (2 : ℝ) < (2 : ℝ) ^ ε⁻¹ := by
      simpa using rpow_lt_rpow_of_exponent_lt one_lt_two ((one_lt_inv₀ hε0).mpr hε1)
    have h2 : (2 : ℝ) < (i : ℝ) ^ ε⁻¹ := hstep2.trans_le
      (rpow_le_rpow zero_le_two (by exact_mod_cast (by omega : 2 ≤ i)) (inv_pos.mpr hε0).le)
    have ha4 : (4 : ℝ) < (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) :=
      (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num).trans_lt
        (rpow_lt_rpow_of_exponent_lt one_lt_two h2)
    have h3ceil : 3 ≤ Nat.ceil ((2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹)) := by
      exact_mod_cast (by linarith : (3 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹)).trans (Nat.le_ceil _)
    have hfi_pos : 1 ≤ f i := by
      simp only [f, lgEpsThreshold, show i ≠ 0 by omega, ↓reduceIte]; omega
    have hnat := hT.pow_add_two_trunc_leafCount_le_subtreeCount hfi_pos hfi_le
    rw [hL (f i), floor_logb_rpow_eq_mockInverse hε0 hε1, mockInverse_apply_self hf hi] at hnat
    have hbase : (h : ℝ) - (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹) + 3 ≤ ((h - f i + 2 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hfi_le]
      simp only [f, lgEpsThreshold, show i ≠ 0 by omega, ↓reduceIte]
      rw [Nat.cast_sub (by omega : 2 ≤ Nat.ceil _)]
      push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ ((i : ℝ) ^ ε⁻¹))]
    exact (pow_le_pow_left₀ (by linarith) hbase i).trans (by exact_mod_cast hnat)

/-- For $0 < \varepsilon < 1$, any LFOR-`i`-tree `T` with
$\lambda(T_h) = \lfloor (\log_2(h + 2))^\varepsilon \rfloor$ satisfies
$s(T_h) \sim h^{\lambda(T_h)}$ for infinitely many $h \in \mathbb{N}$. -/
theorem IsLFORITree.asymptoticallyEquivalentInfinitelyOften_of_logb_rpow {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : ∀ h : ℕ, (T.trunc h).leafCount = Nat.floor ((Real.logb 2 ((h : ℝ) + 2)) ^ ε)) :
    AsymptoticallyEquivalentInfinitelyOften (fun h ↦ ((T.trunc h).subtreeCount : ℝ))
      (fun h ↦ (h : ℝ) ^ (T.trunc h).leafCount) :=
  hT.asymptoticallyEquivalentInfinitelyOften_of_isLittleO
    (strictMonoOn_lgEpsThreshold hε0 hε1) (isLittleO_lgEpsThreshold hε0 hε1)
    fun h ↦ (hL h).trans (floor_logb_rpow_eq_mockInverse hε0 hε1 h)

end ORTree

/-- Concrete existence of an LFOR-`i`-tree satisfying
$\lambda(T_h) = \lfloor (\log_2(h + 2))^\varepsilon \rfloor$ for every $0 < \varepsilon < 1$. -/
theorem exists_isLFORITree_leafCount_logb_rpow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (V : Type) (T : ORTree V),
      T.IsLFORITree ∧ T.width = ⊤ ∧
        ∀ h : ℕ, (T.trunc h).leafCount = Nat.floor ((Real.logb 2 ((h : ℝ) + 2)) ^ ε) := by
  let L : ℕ → ℕ := fun h ↦ Nat.floor ((Real.logb 2 ((h : ℝ) + 2)) ^ ε)
  have hL0 : L 0 = 1 := by
    dsimp only [L]; norm_num [Real.logb_self_eq_one one_lt_two, Real.one_rpow]
  have hLmono : Monotone L := fun a b hab ↦ Nat.floor_mono <|
    rpow_le_rpow (logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) a]))
      (logb_le_logb_of_le one_lt_two (by positivity)
        (by exact_mod_cast (by omega : a + 2 ≤ b + 2))) hε0.le
  have hT := isLFORITree_realizeLFORITree L hL0 hLmono
  have hL := trunc_realizeLFORITree_leafCount L hL0 hLmono
  exact ⟨_, _, hT, hT.width_eq_top_of_mockInverse_strictMonoOn
    (strictMonoOn_lgEpsThreshold hε0 hε1)
    (fun h ↦ (hL h).trans (floor_logb_rpow_eq_mockInverse hε0 hε1 h)), hL⟩

end Papers.arxiv_2312_11379
