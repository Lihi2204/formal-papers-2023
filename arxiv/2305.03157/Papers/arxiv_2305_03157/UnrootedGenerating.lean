module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira M. Gessel, "Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees",
arXiv:2305.03157 (v1), https://arxiv.org/abs/2305.03157. Original paper copyright (c) 2023
Ira M. Gessel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2305_03157.RootedGenerating
public import Papers.arxiv_2305_03157.UnrootedDecomp

/-!
# Generating Series and Enumeration of Unrooted and Homeomorphically Irreducible Trees

Formalization of Otter's generating-function formula expressing the unrooted-tree series $u(X)$ in
terms of the rooted-tree series $r(X)$, fast quadratic-time dynamic-programming evaluation of
`unrootedTreeCount` and OEIS A000055, together with the Harary–Prins–Gessel generating-function
theorem expressing the homeomorphically irreducible tree series $T_{\mathrm{hi}}(X)$ in terms of
the $S$-tree series $s(X)$, fast quadratic-time evaluation of `hiTreeCount`, OEIS A000014, Good
Will Hunting's $n = 10$ problem, and Gessel's $n = 100$ enumeration from Ira M. Gessel,
*Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees* (`arXiv:2305.03157v1`),
proved under standard Lean axioms.

## Main declarations
- `unrootedTreeSeries`, `edgeRootedTreeSeries`, `vertexEdgeRootedTreeSeries`,
  `unrootedTreeSeries_eq_dissymmetry`, `edgeRootedTreeSeries_eq_homogSymmTwo`,
  `edgeRootedTreeSeries_eq_half_sq_add_expand`, `vertexEdgeRootedTreeSeries_eq_sq`,
  `unrootedTreeSeries_eq_rootedTreeSeries_sub`, `unrootedTreeSeries_and_rootedTreeSeries_eq`:
  generating series for unlabeled unrooted, edge-rooted, and vertex-edge-rooted finite trees and
  the identity $u(X) = r(X) - \frac{1}{2}\bigl(r(X)^2 - r(X^2)\bigr)$.
- `unrootedTreeCount`, `unrootedTreeCount_eq_natCard`,
  `coeff_unrootedTreeSeries_eq_unrootedTreeCount`, `unrootedTreeCount_oeis_a000055`,
  `coeff_unrootedTreeSeries_oeis_a000055`: quadratic-time computable enumeration of unlabeled
  unrooted trees and verification of OEIS A000055 through $n = 21$.
- `hiTreeSeries`, `hiRootedTreeSeries`, `hiEdgeRootedTreeSeries`,
  `hiVertexEdgeRootedTreeSeries`, `hiTreeSeries_eq_dissymmetry`,
  `hasSum_hiRootedTreeSeries_card_ne_two`, `hiRootedTreeSeries_eq_X_mul_tsum_card_ne_two`,
  `hiRootedTreeSeries_eq_X_mul_homogSymmTotal_sub_homogSymmTwo`,
  `hiRootedTreeSeries_eq_one_add_X_mul_sTreeSeries_sub`, `hiEdgeRootedTreeSeries_eq_homogSymmTwo`,
  `hiEdgeRootedTreeSeries_eq_half_sq_add_expand`, `hiVertexEdgeRootedTreeSeries_eq_sq`,
  `hiTreeSeries_eq`, `hiTreeSeries_and_sTreeSeries_eq`: generating series for homeomorphically
  irreducible unrooted and rooted variants and the main identity
  $T_{\mathrm{hi}}(X) = (1 + X) s(X) + \frac{1}{2}(1 - X) s(X^2) - \frac{1}{2}(1 + X) s(X)^2$.
- `hiTreeCount`, `hiTreeCount_eq_natCard`, `hiTreeCount_eq_natCard_subtype`,
  `coeff_hiTreeSeries_eq_hiTreeCount`, `hiTreeCount_oeis_a000014`,
  `coeff_hiTreeSeries_oeis_a000014`, `hiTreeCount_ten`, `natCard_hiTree_size_ten`,
  `hiTreeCount_hundred`, `natCard_hiTree_size_hundred`: quadratic-time computable enumeration of
  homeomorphically irreducible trees, OEIS A000014 through $n = 21$, $n = 10$ (`10`), and $n = 100$
  (`76119905667088547333499833156`).

## Source correspondence
Source file: `hunting-5-2-23-for_arXiv.tex` (`arXiv:2305.03157v1`):
- Section 4.2, Theorem 4.4 (`\label{t-unr}`, lines 507–539):
  `unrootedTreeSeries`, `edgeRootedTreeSeries`, `vertexEdgeRootedTreeSeries`,
  `sizeGeneratingSeries_inTreeClass_true_unlabeledTree`,
  `sizeGeneratingSeries_inTreeClass_true_unlabeledRootedTree`,
  `sizeGeneratingSeries_inTreeClass_true_unlabeledEdgeRootedTree`,
  `sizeGeneratingSeries_inTreeClass_true_unlabeledVertexEdgeRootedTree`,
  `unrootedTreeSeries_eq_dissymmetry`, `edgeRootedTreeSeries_eq_homogSymmTwo`,
  `edgeRootedTreeSeries_eq_half_sq_add_expand`, `vertexEdgeRootedTreeSeries_eq_sq`,
  `unrootedTreeSeries_eq_rootedTreeSeries_sub`, `unrootedTreeSeries_and_rootedTreeSeries_eq`.
- Section 4.2, OEIS A000055 expansion (lines 540–547): `unrootedTreeCount`,
  `unrootedTreeCount_eq_natCard`, `coeff_unrootedTreeSeries_eq_unrootedTreeCount`,
  `unrootedTreeCount_oeis_a000055`, `coeff_unrootedTreeSeries_oeis_a000055`.
- Section 5, Main Theorem and Equations (5)–(7) (`\label{e-hiv}`, lines 568–602):
  `hiTreeSeries`, `hiRootedTreeSeries`, `hiEdgeRootedTreeSeries`,
  `hiVertexEdgeRootedTreeSeries`, `hiTreeSeries_eq_dissymmetry`,
  `hasSum_hiRootedTreeSeries_card_ne_two`, `hiRootedTreeSeries_eq_X_mul_tsum_card_ne_two`,
  `hiRootedTreeSeries_eq_X_mul_homogSymmTotal_sub_homogSymmTwo`,
  `hiRootedTreeSeries_eq_one_add_X_mul_sTreeSeries_sub`,
  `hiEdgeRootedTreeSeries_eq_homogSymmTwo`, `hiEdgeRootedTreeSeries_eq_half_sq_add_expand`,
  `hiVertexEdgeRootedTreeSeries_eq_sq`, `hiTreeSeries_eq`, `hiTreeSeries_and_sTreeSeries_eq`.
- Section 1 (lines 85–88) and Section 5, OEIS A000014, $n = 10$, and $n = 100$ (lines 605–622):
  `hiTreeCount`, `hiTreeCount_eq_natCard`, `hiTreeCount_eq_natCard_subtype`,
  `coeff_hiTreeSeries_eq_hiTreeCount`, `hiTreeCount_oeis_a000014`,
  `coeff_hiTreeSeries_oeis_a000014`, `hiTreeCount_ten`, `natCard_hiTree_size_ten`,
  `hiTreeCount_hundred`, `natCard_hiTree_size_hundred`.

## Formalization Notes
None in the scope of this file (the Footnote 4 substitution remark is analyzed in
`Papers/arxiv_2305_03157/RootedGenerating.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2305_03157

open Combinatorics PowerSeries SimpleGraph
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Unrestricted Unrooted, Edge-Rooted, and Vertex-Edge-Rooted Tree Generating Series -/

private theorem sizeGeneratingSeries_subtype_of_forall (R : Type*) [Semiring R] {A : Type*}
    (s : A → ℕ) {P : A → Prop} (hP : ∀ a, P a) :
    sizeGeneratingSeries R (fun x : {a : A // P a} ↦ s x.1) = sizeGeneratingSeries R s :=
  sizeGeneratingSeries_congr_equiv R
    { toFun := Subtype.val, invFun := fun a ↦ ⟨a, hP a⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    (fun _ ↦ rfl)

private theorem sizeGeneratingSeries_unit_const_one (R : Type*) [Semiring R] :
    sizeGeneratingSeries R (fun _ : Unit ↦ 1) = PowerSeries.X := by
  ext n; rw [coeff_sizeGeneratingSeries, PowerSeries.coeff_X]
  split_ifs with hn
  · subst hn
    have : Unique {u : Unit // 1 = 1} := ⟨⟨(), rfl⟩, fun ⟨(), _⟩ ↦ rfl⟩
    rw [Nat.card_unique, Nat.cast_one]
  · have : IsEmpty {u : Unit // 1 = n} := ⟨fun ⟨_, h⟩ ↦ hn h.symm⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- The formal generating series
$u(X) = \sum_{n=1}^\infty |\{t \in \mathrm{UnlabeledTree} \mid |t| = n\}|\, X^n
\in \mathbb{Q}\llbracket X \rrbracket$ for unlabeled finite unrooted trees by vertex count. -/
noncomputable def unrootedTreeSeries : ℚ⟦X⟧ := sizeGeneratingSeries ℚ UnlabeledTree.size
/-- Definitional unfolding of `Papers.arxiv_2305_03157.unrootedTreeSeries`. -/
theorem unrootedTreeSeries_def :
    unrootedTreeSeries = sizeGeneratingSeries ℚ UnlabeledTree.size := rfl
@[simp, grind =] theorem coeff_unrootedTreeSeries (n : ℕ) :
    PowerSeries.coeff n unrootedTreeSeries =
      (Nat.card {t : UnlabeledTree // t.size = n} : ℚ) := by
  rw [unrootedTreeSeries_def, coeff_sizeGeneratingSeries]
@[simp] theorem constantCoeff_unrootedTreeSeries :
    PowerSeries.constantCoeff unrootedTreeSeries = 0 :=
  constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ UnlabeledTree.size_pos

/-- The formal generating series
$t^-(X) = \sum_{n=2}^\infty |\{t \in \mathrm{UnlabeledEdgeRootedTree} \mid |t| = n\}|\, X^n
\in \mathbb{Q}\llbracket X \rrbracket$ for unlabeled finite edge-rooted trees by vertex count. -/
noncomputable def edgeRootedTreeSeries : ℚ⟦X⟧ := sizeGeneratingSeries ℚ UnlabeledEdgeRootedTree.size
/-- Definitional unfolding of `Papers.arxiv_2305_03157.edgeRootedTreeSeries`. -/
theorem edgeRootedTreeSeries_def :
    edgeRootedTreeSeries = sizeGeneratingSeries ℚ UnlabeledEdgeRootedTree.size := rfl
@[simp, grind =] theorem coeff_edgeRootedTreeSeries (n : ℕ) :
    PowerSeries.coeff n edgeRootedTreeSeries =
      (Nat.card {t : UnlabeledEdgeRootedTree // t.size = n} : ℚ) := by
  rw [edgeRootedTreeSeries_def, coeff_sizeGeneratingSeries]
@[simp] theorem constantCoeff_edgeRootedTreeSeries :
    PowerSeries.constantCoeff edgeRootedTreeSeries = 0 :=
  constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ UnlabeledEdgeRootedTree.size_pos

/-- The formal generating series
$t^{\bullet-}(X) = \sum_{n=2}^\infty
  |\{t \in \mathrm{UnlabeledVertexEdgeRootedTree} \mid |t| = n\}|\, X^n
\in \mathbb{Q}\llbracket X \rrbracket$ for unlabeled finite vertex-edge-rooted trees by vertex
count. -/
noncomputable def vertexEdgeRootedTreeSeries : ℚ⟦X⟧ :=
  sizeGeneratingSeries ℚ UnlabeledVertexEdgeRootedTree.size
/-- Definitional unfolding of `Papers.arxiv_2305_03157.vertexEdgeRootedTreeSeries`. -/
theorem vertexEdgeRootedTreeSeries_def :
    vertexEdgeRootedTreeSeries = sizeGeneratingSeries ℚ UnlabeledVertexEdgeRootedTree.size := rfl
@[simp, grind =] theorem coeff_vertexEdgeRootedTreeSeries (n : ℕ) :
    PowerSeries.coeff n vertexEdgeRootedTreeSeries =
      (Nat.card {t : UnlabeledVertexEdgeRootedTree // t.size = n} : ℚ) := by
  rw [vertexEdgeRootedTreeSeries_def, coeff_sizeGeneratingSeries]
@[simp] theorem constantCoeff_vertexEdgeRootedTreeSeries :
    PowerSeries.constantCoeff vertexEdgeRootedTreeSeries = 0 :=
  constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ UnlabeledVertexEdgeRootedTree.size_pos

/-- Specializing `UnlabeledTree.InTreeClass` to the class of all finite trees recovers
`unrootedTreeSeries`. -/
theorem sizeGeneratingSeries_inTreeClass_true_unlabeledTree.{u} :
    sizeGeneratingSeries ℚ (fun t : {t : UnlabeledTree //
      t.InTreeClass (fun {_ : Type u} _ ↦ True) isIsoClosedTreeClass_true} ↦ t.1.size) =
      unrootedTreeSeries :=
  sizeGeneratingSeries_subtype_of_forall ℚ UnlabeledTree.size
    fun t ↦ (inTreeClass_true_iff t).mpr trivial
/-- Specializing `UnlabeledTree.InTreeClass` on vertex-rooted trees to the class of all finite
trees recovers `rootedTreeSeries`. -/
theorem sizeGeneratingSeries_inTreeClass_true_unlabeledRootedTree.{u} :
    sizeGeneratingSeries ℚ (fun t : {t : UnlabeledRootedTree //
      t.toUnlabeledTree.InTreeClass (fun {_ : Type u} _ ↦ True) isIsoClosedTreeClass_true} ↦
      t.1.size) = rootedTreeSeries :=
  sizeGeneratingSeries_subtype_of_forall ℚ UnlabeledRootedTree.size
    fun t ↦ (inTreeClass_true_iff t.toUnlabeledTree).mpr trivial
/-- Specializing `UnlabeledTree.InTreeClass` on edge-rooted trees to the class of all finite trees
recovers `edgeRootedTreeSeries`. -/
theorem sizeGeneratingSeries_inTreeClass_true_unlabeledEdgeRootedTree.{u} :
    sizeGeneratingSeries ℚ (fun t : {t : UnlabeledEdgeRootedTree //
      t.toUnlabeledTree.InTreeClass (fun {_ : Type u} _ ↦ True) isIsoClosedTreeClass_true} ↦
      t.1.size) = edgeRootedTreeSeries :=
  sizeGeneratingSeries_subtype_of_forall ℚ UnlabeledEdgeRootedTree.size
    fun t ↦ (inTreeClass_true_iff t.toUnlabeledTree).mpr trivial
/-- Specializing `UnlabeledTree.InTreeClass` on vertex-edge-rooted trees to the class of all
finite trees recovers `vertexEdgeRootedTreeSeries`. -/
theorem sizeGeneratingSeries_inTreeClass_true_unlabeledVertexEdgeRootedTree.{u} :
    sizeGeneratingSeries ℚ (fun t : {t : UnlabeledVertexEdgeRootedTree //
      t.toUnlabeledTree.InTreeClass (fun {_ : Type u} _ ↦ True) isIsoClosedTreeClass_true} ↦
      t.1.size) = vertexEdgeRootedTreeSeries :=
  sizeGeneratingSeries_subtype_of_forall ℚ UnlabeledVertexEdgeRootedTree.size
    fun t ↦ (inTreeClass_true_iff t.toUnlabeledTree).mpr trivial

/-- **Dissymmetry identity for all unlabeled finite trees**:
$u(X) = r(X) + t^-(X) - t^{\bullet-}(X)$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem unrootedTreeSeries_eq_dissymmetry :
    unrootedTreeSeries =
      rootedTreeSeries + edgeRootedTreeSeries - vertexEdgeRootedTreeSeries := by
  have h := sizeGeneratingSeries_inTreeClass_eq_sub ℚ
    (fun {_ : Type} _ ↦ True) isIsoClosedTreeClass_true
  rwa [sizeGeneratingSeries_inTreeClass_true_unlabeledTree,
    sizeGeneratingSeries_inTreeClass_true_unlabeledRootedTree,
    sizeGeneratingSeries_inTreeClass_true_unlabeledEdgeRootedTree,
    sizeGeneratingSeries_inTreeClass_true_unlabeledVertexEdgeRootedTree] at h

/-- **Edge-rooted tree generating series (`homogSymmTwo` form)**:
$t^-(X) = h_2[r(X)]$ in $\mathbb{Q}\llbracket X \rrbracket$, obtained by deleting the root edge to
form a $2$-element multiset of rooted trees. -/
theorem edgeRootedTreeSeries_eq_homogSymmTwo :
    edgeRootedTreeSeries = homogSymmTwo rootedTreeSeries := by
  rw [edgeRootedTreeSeries_def,
    sizeGeneratingSeries_congr_equiv ℚ
      (sB := fun m : {m : Multiset UnlabeledRootedTree // m.card = 2} ↦
        multisetSize UnlabeledRootedTree.size m.1)
      unlabeledEdgeRootedTreeEquivMultisetTwo
      (fun t ↦ (size_unlabeledEdgeRootedTreeEquivMultisetTwo t).symm),
    sizeGeneratingSeries_multiset_card_two_eq_homogSymmTwo
      hasFiniteSizeFibers_unlabeledRootedTree_size,
    ← rootedTreeSeries_def]

/-- **Edge-rooted tree generating series (explicit quadratic/plethystic form)**:
$t^-(X) = \frac{1}{2}\bigl(r(X)^2 + r(X^2)\bigr)$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem edgeRootedTreeSeries_eq_half_sq_add_expand :
    edgeRootedTreeSeries =
      (1 / 2 : ℚ) •
        (rootedTreeSeries ^ 2 + PowerSeries.expand 2 two_ne_zero rootedTreeSeries) := by
  rw [edgeRootedTreeSeries_eq_homogSymmTwo, homogSymmTwo_def]

/-- **Vertex-edge-rooted tree generating series**:
$t^{\bullet-}(X) = r(X)^2$ in $\mathbb{Q}\llbracket X \rrbracket$, obtained by deleting the
oriented root edge to form an ordered pair of rooted trees. -/
theorem vertexEdgeRootedTreeSeries_eq_sq :
    vertexEdgeRootedTreeSeries = rootedTreeSeries ^ 2 := by
  rw [vertexEdgeRootedTreeSeries_def,
    sizeGeneratingSeries_congr_equiv ℚ
      (sB := fun p : UnlabeledRootedTree × UnlabeledRootedTree ↦ p.1.size + p.2.size)
      unlabeledVertexEdgeRootedTreeEquivProd
      (fun t ↦ (size_unlabeledVertexEdgeRootedTreeEquivProd t).symm),
    sizeGeneratingSeries_prod ℚ
      hasFiniteSizeFibers_unlabeledRootedTree_size
      hasFiniteSizeFibers_unlabeledRootedTree_size,
    ← sq, ← rootedTreeSeries_def]

/-- **Otter's generating-function formula for unlabeled unrooted trees**:
$$u(X) = r(X) - \frac{1}{2}\bigl(r(X)^2 - r(X^2)\bigr)$$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem unrootedTreeSeries_eq_rootedTreeSeries_sub :
    unrootedTreeSeries =
      rootedTreeSeries -
        (1 / 2 : ℚ) •
          (rootedTreeSeries ^ 2 - PowerSeries.expand 2 two_ne_zero rootedTreeSeries) := by
  rw [unrootedTreeSeries_eq_dissymmetry, edgeRootedTreeSeries_eq_half_sq_add_expand,
    vertexEdgeRootedTreeSeries_eq_sq]
  ext n; simp only [map_add, map_sub, map_smul, smul_eq_mul]; ring

/-- **Complete generating-series characterization of unlabeled unrooted trees**:
$u(X) = r(X) - \frac{1}{2}\bigl(r(X)^2 - r(X^2)\bigr)$, where $r(X)$ satisfies
$r(X) = X \exp\!\bigl(\sum_{k=1}^\infty \frac{r(X^k)}{k}\bigr)$. -/
theorem unrootedTreeSeries_and_rootedTreeSeries_eq :
    unrootedTreeSeries =
        rootedTreeSeries -
          (1 / 2 : ℚ) •
            (rootedTreeSeries ^ 2 - PowerSeries.expand 2 two_ne_zero rootedTreeSeries) ∧
      rootedTreeSeries =
        PowerSeries.X *
          (PowerSeries.exp ℚ).subst
            (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero rootedTreeSeries) :=
  ⟨unrootedTreeSeries_eq_rootedTreeSeries_sub, rootedTreeSeries_eq_X_mul_exp_tsum⟩

/-! ### 2. Shared Quadratic-Time DP Prefix Extraction and `unrootedTreeCount` (OEIS A000055) -/

private def seqOfTreePartitionDP (nextFn : ℕ → ℕ → ℕ) (a₁ : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (treePartitionDP nextFn a₁ m).1

private theorem snd_fst_treePartitionDP_succ (nextFn : ℕ → ℕ → ℕ) (a₁ k : ℕ) :
    (treePartitionDP nextFn a₁ (k + 1)).2.1 =
      (treePartitionDP nextFn a₁ k).1 :: (treePartitionDP nextFn a₁ k).2.1 := by
  change (match treePartitionDP nextFn a₁ k with
    | (aCur, revA, revSig, revH) =>
      withStrictNat (divisorSumRevScan (k + 1) (k + 1) (aCur :: revA) 0) fun sigNew ↦
        withStrictNat (listDotProd (sigNew :: revSig) revH.reverse 0 / (k + 1)) fun hNew ↦
          withStrictNat (nextFn aCur hNew) fun aNext ↦
            (aNext, aCur :: revA, sigNew :: revSig, hNew :: revH)).2.1 = _
  rcases treePartitionDP nextFn a₁ k with ⟨aCur, revA, revSig, revH⟩
  simp only [withStrictNat_eq]

private theorem zero_cons_reverse_snd_fst_treePartitionDP (nextFn : ℕ → ℕ → ℕ) (a₁ m : ℕ) :
    0 :: (treePartitionDP nextFn a₁ m).2.1.reverse =
      (List.range (m + 1)).map (seqOfTreePartitionDP nextFn a₁) := by
  induction m with
  | zero => rw [treePartitionDP_zero]; rfl
  | succ k ih =>
    rw [snd_fst_treePartitionDP_succ, List.reverse_cons, ← List.cons_append, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

private theorem zero_cons_reverse_cons_treePartitionDP (nextFn : ℕ → ℕ → ℕ) (a₁ m : ℕ) :
    0 :: ((treePartitionDP nextFn a₁ m).1 :: (treePartitionDP nextFn a₁ m).2.1).reverse =
      (List.range (m + 2)).map (seqOfTreePartitionDP nextFn a₁) := by
  rw [List.reverse_cons, ← List.cons_append, zero_cons_reverse_snd_fst_treePartitionDP]
  conv_rhs => rw [List.range_succ, List.map_append]
  rfl

private theorem listDotProd_eq_sum_range (xs ys : List ℕ) (hxy : xs.length = ys.length) (acc : ℕ) :
    listDotProd xs ys acc =
      acc + ∑ i ∈ Finset.range xs.length, xs.getD i 0 * ys.getD i 0 := by
  induction xs generalizing ys acc with
  | nil => rw [listDotProd_def]; simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy
      rw [listDotProd_def]; dsimp only
      rw [withStrictNat_eq, ih ys hxy, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]; omega

private theorem getD_map_range (a : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    ((List.range n).map a).getD i 0 = a i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem coeff_sq_eq_listDotProd {f : ℚ⟦X⟧} {a : ℕ → ℕ}
    (ha : ∀ k, PowerSeries.coeff k f = (a k : ℚ)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) =
      (listDotProd ((List.range (n + 1)).map a) ((List.range (n + 1)).map a).reverse 0 : ℚ) := by
  let xs := (List.range (n + 1)).map a
  have hlen : xs.length = xs.reverse.length := by simp [xs]
  rw [listDotProd_eq_sum_range xs xs.reverse hlen 0, zero_add, Nat.cast_sum, sq,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ PowerSeries.coeff i f *
      PowerSeries.coeff j f) n]
  have hxs_len : xs.length = n + 1 := by simp [xs]
  rw [hxs_len]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : i < n + 1 := Finset.mem_range.mp hi
  have hlt' : n - i < n + 1 := by omega
  have hrev : xs.reverse.getD i 0 = a (n - i) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa [xs] using hlt)]
    have hidx : xs.length - 1 - i = n - i := by omega
    rw [hidx, ← List.getD_eq_getElem?_getD]; exact getD_map_range a hlt'
  rw [getD_map_range a hlt, hrev, ha i, ha (n - i), Nat.cast_mul]

private theorem coeff_expand_two_eq_ite_getD {f : ℚ⟦X⟧} {a : ℕ → ℕ}
    (ha : ∀ k, PowerSeries.coeff k f = (a k : ℚ)) {n len : ℕ} (hlen : n / 2 < len) :
    PowerSeries.coeff n (PowerSeries.expand 2 two_ne_zero f) =
      ((if n % 2 = 0 then ((List.range len).map a).getD (n / 2) 0 else 0 : ℕ) : ℚ) := by
  rw [PowerSeries.coeff_expand]
  have hdvd : 2 ∣ n ↔ n % 2 = 0 := Nat.dvd_iff_mod_eq_zero
  by_cases h : n % 2 = 0
  · rw [ite_eq_left (hdvd.mpr h), ite_eq_left h, getD_map_range a hlen, ha]
  · rw [ite_eq_right (fun hd ↦ h (hdvd.mp hd)), ite_eq_right h, Nat.cast_zero]

/-- Fast quadratic-time total computable count of unlabeled finite unrooted trees on $n$ vertices,
evaluating `treePartitionDP` in a single pass and applying
$2 u_n = 2 r_n + [2 \mid n]\, r_{n/2} - \sum_{i=0}^n r_i r_{n-i}$. -/
def unrootedTreeCount : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    match treePartitionDP (fun _ h ↦ h) 1 m with
    | (rCur, revPrev, _, _) =>
      let xs := 0 :: (rCur :: revPrev).reverse
      let rHalf := if (m + 1) % 2 = 0 then xs.getD ((m + 1) / 2) 0 else 0
      let conv := listDotProd xs xs.reverse 0
      (2 * rCur + rHalf - conv) / 2

/-- Definitional unfolding of `Papers.arxiv_2305_03157.unrootedTreeCount`. -/
theorem unrootedTreeCount_def (n : ℕ) :
    unrootedTreeCount n = match n with
      | 0 => 0
      | m + 1 =>
        match treePartitionDP (fun _ h ↦ h) 1 m with
        | (rCur, revPrev, _, _) =>
          let xs := 0 :: (rCur :: revPrev).reverse
          let rHalf := if (m + 1) % 2 = 0 then xs.getD ((m + 1) / 2) 0 else 0
          let conv := listDotProd xs xs.reverse 0
          (2 * rCur + rHalf - conv) / 2 := by
  cases n <;> rfl

/-- `unrootedTreeCount n` equals the exact cardinality of isomorphism classes of $n$-vertex
unrooted trees. -/
theorem unrootedTreeCount_eq_natCard (n : ℕ) :
    unrootedTreeCount n = Nat.card {t : UnlabeledTree // t.size = n} := by
  cases n with
  | zero =>
    have : IsEmpty {t : UnlabeledTree // t.size = 0} := ⟨fun ⟨t, ht⟩ ↦ t.size_pos.ne' ht⟩
    rw [Nat.card_of_isEmpty]; rfl
  | succ m =>
    have hseq : seqOfTreePartitionDP (fun _ h ↦ h) 1 = rootedTreeCount := by
      ext k; cases k <;> simp [seqOfTreePartitionDP, rootedTreeCount_def]
    have hxs : 0 :: ((treePartitionDP (fun _ h ↦ h) 1 m).1 ::
        (treePartitionDP (fun _ h ↦ h) 1 m).2.1).reverse =
        (List.range (m + 2)).map rootedTreeCount := by
      rw [zero_cons_reverse_cons_treePartitionDP, hseq]
    have hrCur : (treePartitionDP (fun _ h ↦ h) 1 m).1 = rootedTreeCount (m + 1) := by
      rw [rootedTreeCount_def]
    rw [unrootedTreeCount_def]; dsimp only
    let rHalf :=
      if (m + 1) % 2 = 0 then
        ((List.range (m + 2)).map rootedTreeCount).getD ((m + 1) / 2) 0
      else 0
    let conv := listDotProd ((List.range (m + 2)).map rootedTreeCount)
      ((List.range (m + 2)).map rootedTreeCount).reverse 0
    rw [hxs, hrCur]
    change (2 * rootedTreeCount (m + 1) + rHalf - conv) / 2 =
      Nat.card {t : UnlabeledTree // t.size = m + 1}
    let u := Nat.card {t : UnlabeledTree // t.size = m + 1}
    have hq : (2 * rootedTreeCount (m + 1) + rHalf : ℚ) = (2 * u + conv : ℚ) := by
      have hc := congrArg (PowerSeries.coeff (m + 1)) unrootedTreeSeries_eq_rootedTreeSeries_sub
      rw [coeff_unrootedTreeSeries, map_sub, map_smul, map_sub, smul_eq_mul,
        coeff_rootedTreeSeries_eq_rootedTreeCount,
        coeff_sq_eq_listDotProd coeff_rootedTreeSeries_eq_rootedTreeCount (m + 1),
        coeff_expand_two_eq_ite_getD coeff_rootedTreeSeries_eq_rootedTreeCount
          (len := m + 2) (by omega)] at hc
      dsimp only [u, rHalf, conv] at hc ⊢; linarith
    have hnat : 2 * rootedTreeCount (m + 1) + rHalf = 2 * u + conv := by exact_mod_cast hq
    omega

/-- The $n$-th coefficient of `unrootedTreeSeries` equals `(unrootedTreeCount n : ℚ)`. -/
theorem coeff_unrootedTreeSeries_eq_unrootedTreeCount (n : ℕ) :
    PowerSeries.coeff n unrootedTreeSeries = (unrootedTreeCount n : ℚ) := by
  rw [coeff_unrootedTreeSeries, unrootedTreeCount_eq_natCard]

/-- Verification of OEIS sequence A000055 for `unrootedTreeCount` across $n = 0, \dots, 21$. -/
theorem unrootedTreeCount_oeis_a000055 :
    List.ofFn (fun i : Fin 22 ↦ unrootedTreeCount i.1) =
      [0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867,
        317955, 823065, 2144505] := by decide

/-- Verification of OEIS sequence A000055 for the initial coefficients ($n = 0, \dots, 21$) of
`unrootedTreeSeries`. -/
theorem coeff_unrootedTreeSeries_oeis_a000055 :
    List.ofFn (fun i : Fin 22 ↦ PowerSeries.coeff i.1 unrootedTreeSeries) =
      [0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867,
        317955, 823065, 2144505] := by
  simp only [coeff_unrootedTreeSeries_eq_unrootedTreeCount]; decide

/-! ### 3. Generating Series for Homeomorphically Irreducible Trees -/

/-- The formal generating series $T_{\mathrm{hi}}(X) \in \mathbb{Q}\llbracket X \rrbracket$ for
unlabeled homeomorphically irreducible finite unrooted trees by vertex count. -/
noncomputable def hiTreeSeries : ℚ⟦X⟧ :=
  sizeGeneratingSeries ℚ (fun t : {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible} ↦ t.1.size)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.hiTreeSeries`. -/
theorem hiTreeSeries_def :
    hiTreeSeries = sizeGeneratingSeries ℚ
      (fun t : {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible} ↦ t.1.size) := rfl
@[simp, grind =] theorem coeff_hiTreeSeries (n : ℕ) :
    PowerSeries.coeff n hiTreeSeries =
      (Nat.card {t : {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible} // t.1.size = n} :
        ℚ) := by
  rw [hiTreeSeries_def, coeff_sizeGeneratingSeries]
@[simp] theorem constantCoeff_hiTreeSeries :
    PowerSeries.constantCoeff hiTreeSeries = 0 :=
  constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ fun t ↦ t.1.size_pos

/-- The formal generating series $t_{\mathrm{hi}}^\bullet(X) \in \mathbb{Q}\llbracket X \rrbracket$
for unlabeled homeomorphically irreducible finite vertex-rooted trees by vertex count. -/
noncomputable def hiRootedTreeSeries : ℚ⟦X⟧ :=
  sizeGeneratingSeries ℚ
    (fun t : {t : UnlabeledRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ↦
      t.1.size)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.hiRootedTreeSeries`. -/
theorem hiRootedTreeSeries_def :
    hiRootedTreeSeries = sizeGeneratingSeries ℚ
      (fun t : {t : UnlabeledRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ↦
        t.1.size) := rfl
@[simp, grind =] theorem coeff_hiRootedTreeSeries (n : ℕ) :
    PowerSeries.coeff n hiRootedTreeSeries =
      (Nat.card {t : {t : UnlabeledRootedTree //
          t.toUnlabeledTree.IsHomeomorphicallyIrreducible} // t.1.size = n} : ℚ) := by
  rw [hiRootedTreeSeries_def, coeff_sizeGeneratingSeries]
@[simp] theorem constantCoeff_hiRootedTreeSeries :
    PowerSeries.constantCoeff hiRootedTreeSeries = 0 :=
  constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ fun t ↦ t.1.size_pos

/-- The formal generating series $t_{\mathrm{hi}}^-(X) \in \mathbb{Q}\llbracket X \rrbracket$ for
unlabeled homeomorphically irreducible finite edge-rooted trees by vertex count. -/
noncomputable def hiEdgeRootedTreeSeries : ℚ⟦X⟧ :=
  sizeGeneratingSeries ℚ
    (fun t : {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ↦
      t.1.size)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.hiEdgeRootedTreeSeries`. -/
theorem hiEdgeRootedTreeSeries_def :
    hiEdgeRootedTreeSeries = sizeGeneratingSeries ℚ
      (fun t : {t : UnlabeledEdgeRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ↦
        t.1.size) := rfl
@[simp, grind =] theorem coeff_hiEdgeRootedTreeSeries (n : ℕ) :
    PowerSeries.coeff n hiEdgeRootedTreeSeries =
      (Nat.card {t : {t : UnlabeledEdgeRootedTree //
          t.toUnlabeledTree.IsHomeomorphicallyIrreducible} // t.1.size = n} : ℚ) := by
  rw [hiEdgeRootedTreeSeries_def, coeff_sizeGeneratingSeries]
@[simp] theorem constantCoeff_hiEdgeRootedTreeSeries :
    PowerSeries.constantCoeff hiEdgeRootedTreeSeries = 0 :=
  constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ fun t ↦ t.1.size_pos

/-- The formal generating series
$t_{\mathrm{hi}}^{\bullet-}(X) \in \mathbb{Q}\llbracket X \rrbracket$ for unlabeled
homeomorphically irreducible finite vertex-edge-rooted trees by vertex count. -/
noncomputable def hiVertexEdgeRootedTreeSeries : ℚ⟦X⟧ :=
  sizeGeneratingSeries ℚ
    (fun t : {t : UnlabeledVertexEdgeRootedTree //
        t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ↦ t.1.size)
/-- Definitional unfolding of `Papers.arxiv_2305_03157.hiVertexEdgeRootedTreeSeries`. -/
theorem hiVertexEdgeRootedTreeSeries_def :
    hiVertexEdgeRootedTreeSeries = sizeGeneratingSeries ℚ
      (fun t : {t : UnlabeledVertexEdgeRootedTree //
          t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ↦ t.1.size) := rfl
@[simp, grind =] theorem coeff_hiVertexEdgeRootedTreeSeries (n : ℕ) :
    PowerSeries.coeff n hiVertexEdgeRootedTreeSeries =
      (Nat.card {t : {t : UnlabeledVertexEdgeRootedTree //
          t.toUnlabeledTree.IsHomeomorphicallyIrreducible} // t.1.size = n} : ℚ) := by
  rw [hiVertexEdgeRootedTreeSeries_def, coeff_sizeGeneratingSeries]
@[simp] theorem constantCoeff_hiVertexEdgeRootedTreeSeries :
    PowerSeries.constantCoeff hiVertexEdgeRootedTreeSeries = 0 :=
  constantCoeff_sizeGeneratingSeries_eq_zero_of_pos ℚ fun t ↦ t.1.size_pos

/-- **Dissymmetry identity for homeomorphically irreducible trees**:
$T_{\mathrm{hi}}(X) =
  t_{\mathrm{hi}}^\bullet(X) + t_{\mathrm{hi}}^-(X) - t_{\mathrm{hi}}^{\bullet-}(X)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem hiTreeSeries_eq_dissymmetry :
    hiTreeSeries =
      hiRootedTreeSeries + hiEdgeRootedTreeSeries - hiVertexEdgeRootedTreeSeries :=
  sizeGeneratingSeries_unlabeledTree_eq_sub ℚ {t | t.IsHomeomorphicallyIrreducible}

private theorem sizeGeneratingSeries_multiset_sTree_card_ne_two :
    sizeGeneratingSeries ℚ
        (fun m : {m : Multiset UnlabeledSTree // m.card ≠ 2} ↦
          multisetSize UnlabeledSTree.size m.1) =
      homogSymmTotal sTreeSeries - homogSymmTwo sTreeSeries := by
  classical
  have hfibAll := hasFiniteSizeFibers_multisetSize_iff.mpr
    ⟨hasFiniteSizeFibers_unlabeledSTree_size, UnlabeledSTree.size_pos⟩
  have hfib2 := hasFiniteSizeFibers_multiset_card hasFiniteSizeFibers_unlabeledSTree_size 2
  have hfibNe2 : HasFiniteSizeFibers
      (fun m : {m : Multiset UnlabeledSTree // m.card ≠ 2} ↦
        multisetSize UnlabeledSTree.size m.1) :=
    fun n ↦ (hfibAll n).preimage fun _ _ _ _ h ↦ Subtype.ext h
  have hsplit : sizeGeneratingSeries ℚ (multisetSize UnlabeledSTree.size) =
      sizeGeneratingSeries ℚ
          (fun m : {m : Multiset UnlabeledSTree // m.card = 2} ↦
            multisetSize UnlabeledSTree.size m.1) +
        sizeGeneratingSeries ℚ
          (fun m : {m : Multiset UnlabeledSTree // m.card ≠ 2} ↦
            multisetSize UnlabeledSTree.size m.1) := by
    rw [← sizeGeneratingSeries_sum ℚ hfib2 hfibNe2]
    exact sizeGeneratingSeries_congr_equiv ℚ
      (Equiv.sumCompl (fun m : Multiset UnlabeledSTree ↦ m.card = 2)).symm
      (fun m ↦ by
        rcases h : (Equiv.sumCompl (fun m : Multiset UnlabeledSTree ↦ m.card = 2)).symm m with
          x | x <;>
          exact congrArg (multisetSize UnlabeledSTree.size)
            (by simpa [h] using
              (Equiv.sumCompl (fun m : Multiset UnlabeledSTree ↦ m.card = 2)).apply_symm_apply m))
  rw [sizeGeneratingSeries_multiset_eq_homogSymmTotal
      hasFiniteSizeFibers_unlabeledSTree_size UnlabeledSTree.size_pos,
    sizeGeneratingSeries_multiset_card_two_eq_homogSymmTwo
      hasFiniteSizeFibers_unlabeledSTree_size,
    ← sTreeSeries_def] at hsplit
  exact eq_sub_of_add_eq' hsplit.symm

/-- **Vertex-rooted homeomorphically irreducible tree series (`homogSymmTotal` minus
`homogSymmTwo` form)**: $t_{\mathrm{hi}}^\bullet(X) = X\bigl(h[s(X)] - h_2[s(X)]\bigr)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem hiRootedTreeSeries_eq_X_mul_homogSymmTotal_sub_homogSymmTwo :
    hiRootedTreeSeries =
      PowerSeries.X * (homogSymmTotal sTreeSeries - homogSymmTwo sTreeSeries) := by
  let sU : Unit → ℕ := fun _ ↦ 1
  let sM : {m : Multiset UnlabeledSTree // m.card ≠ 2} → ℕ :=
    fun m ↦ multisetSize UnlabeledSTree.size m.1
  have hfibAll := hasFiniteSizeFibers_multisetSize_iff.mpr
    ⟨hasFiniteSizeFibers_unlabeledSTree_size, UnlabeledSTree.size_pos⟩
  have hfibNe2 : HasFiniteSizeFibers sM :=
    fun n ↦ (hfibAll n).preimage fun _ _ _ _ h ↦ Subtype.ext h
  let e : {t : UnlabeledRootedTree // t.toUnlabeledTree.IsHomeomorphicallyIrreducible} ≃
      Unit × {m : Multiset UnlabeledSTree // m.card ≠ 2} :=
    unlabeledHIRootedTreeEquivMultiset.trans (Equiv.punitProd _).symm
  have h1 : hiRootedTreeSeries = sizeGeneratingSeries ℚ
      (fun p : Unit × {m : Multiset UnlabeledSTree // m.card ≠ 2} ↦ sU p.1 + sM p.2) := by
    rw [hiRootedTreeSeries_def]
    exact sizeGeneratingSeries_congr_equiv ℚ e
      (fun t ↦ (size_unlabeledHIRootedTreeEquivMultiset t).symm)
  have h2 := sizeGeneratingSeries_prod ℚ (hasFiniteSizeFibers_of_finite sU) hfibNe2
  conv_lhs => rw [h1, h2, sizeGeneratingSeries_unit_const_one]
  dsimp only [sM]; rw [sizeGeneratingSeries_multiset_sTree_card_ne_two]

private theorem hasSum_multiset_sTree_card_ne_two :
    HasSum (fun n : {n : ℕ // n ≠ 2} ↦ sizeGeneratingSeries ℚ
      (fun m : {m : Multiset UnlabeledSTree // m.card = n.1} ↦
        multisetSize UnlabeledSTree.size m.1))
      (homogSymmTotal sTreeSeries - homogSymmTwo sTreeSeries) := by
  classical
  let H : ℕ → ℚ⟦X⟧ := fun k ↦ sizeGeneratingSeries ℚ
    (fun m : {m : Multiset UnlabeledSTree // m.card = k} ↦
      multisetSize UnlabeledSTree.size m.1)
  have hfull : HasSum H (homogSymmTotal sTreeSeries) := by
    have h := hasSum_sizeGeneratingSeries_multiset_card
      hasFiniteSizeFibers_unlabeledSTree_size UnlabeledSTree.size_pos
    rwa [sizeGeneratingSeries_multiset_eq_homogSymmTotal
      hasFiniteSizeFibers_unlabeledSTree_size UnlabeledSTree.size_pos, ← sTreeSeries_def] at h
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hfull ⊢; intro d
  have hvan : ∀ k ∉ Finset.range (d + 3), PowerSeries.coeff d (H k) = 0 := by
    intro k hk; rw [Finset.mem_range, not_lt] at hk; dsimp [H]; rw [coeff_sizeGeneratingSeries]
    have : IsEmpty {m : {m : Multiset UnlabeledSTree // m.card = k} //
        multisetSize UnlabeledSTree.size m.1 = d} :=
      ⟨fun ⟨⟨m, hcard⟩, hsize⟩ ↦ by
        dsimp at hsize; have := card_le_multisetSize UnlabeledSTree.size_pos m; omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have hsum_full := (hasSum_sum_of_ne_finset_zero hvan).unique (hfull d)
  let toNe2 : {x : ℕ // x ∈ (Finset.range (d + 3)).erase 2} → {n : ℕ // n ≠ 2} :=
    fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
  let F : Finset {n : ℕ // n ≠ 2} := ((Finset.range (d + 3)).erase 2).attach.image toNe2
  have hzero : ∀ n ∉ F, PowerSeries.coeff d (H n.1) = 0 := by
    intro n hn; refine hvan n.1 fun hmem ↦ hn ?_
    have herase : n.1 ∈ (Finset.range (d + 3)).erase 2 := Finset.mem_erase.mpr ⟨n.2, hmem⟩
    exact (show toNe2 ⟨n.1, herase⟩ = n from Subtype.ext rfl) ▸
      Finset.mem_image_of_mem toNe2 (Finset.mem_attach _ _)
  have hsum_F : (∑ n ∈ F, PowerSeries.coeff d (H n.1)) =
      PowerSeries.coeff d (homogSymmTotal sTreeSeries - homogSymmTwo sTreeSeries) := by
    have hinj : ∀ a ∈ ((Finset.range (d + 3)).erase 2).attach,
        ∀ b ∈ ((Finset.range (d + 3)).erase 2).attach, toNe2 a = toNe2 b → a = b :=
      fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    rw [Finset.sum_image hinj]; dsimp only [toNe2]
    rw [Finset.sum_attach ((Finset.range (d + 3)).erase 2) (fun k ↦ PowerSeries.coeff d (H k))]
    have hadd := Finset.sum_erase_add (Finset.range (d + 3)) (fun k ↦ PowerSeries.coeff d (H k))
      (a := 2) (Finset.mem_range.mpr (by omega))
    have hH2 : H 2 = homogSymmTwo sTreeSeries := by
      dsimp [H]
      rw [sizeGeneratingSeries_multiset_card_two_eq_homogSymmTwo
        hasFiniteSizeFibers_unlabeledSTree_size, ← sTreeSeries_def]
    rw [hsum_full, hH2] at hadd; rw [map_sub]; linarith
  rw [← hsum_F]; exact hasSum_sum_of_ne_finset_zero hzero

/-- **Cardinality-stratified infinite-sum representation of $t_{\mathrm{hi}}^\bullet(X)$
(`HasSum` form)**: $t_{\mathrm{hi}}^\bullet(X) = \sum_{n \neq 2} X h_n[s(X)]$ in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_hiRootedTreeSeries_card_ne_two :
    HasSum (fun n : {n : ℕ // n ≠ 2} ↦ PowerSeries.X * sizeGeneratingSeries ℚ
      (fun m : {m : Multiset UnlabeledSTree // m.card = n.1} ↦
        multisetSize UnlabeledSTree.size m.1)) hiRootedTreeSeries := by
  have hsub := hasSum_multiset_sTree_card_ne_two
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hsub ⊢
  rw [hiRootedTreeSeries_eq_X_mul_homogSymmTotal_sub_homogSymmTwo]
  intro d; cases d with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
      zero_mul]
    exact hasSum_zero
  | succ m => simp only [PowerSeries.coeff_succ_X_mul]; exact hsub m

/-- **Cardinality-stratified infinite-sum representation of $t_{\mathrm{hi}}^\bullet(X)$
(`tsum` form)**: $t_{\mathrm{hi}}^\bullet(X) = X \sum_{n \neq 2} h_n[s(X)]$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem hiRootedTreeSeries_eq_X_mul_tsum_card_ne_two :
    hiRootedTreeSeries = PowerSeries.X * ∑' n : {n : ℕ // n ≠ 2}, sizeGeneratingSeries ℚ
      (fun m : {m : Multiset UnlabeledSTree // m.card = n.1} ↦
        multisetSize UnlabeledSTree.size m.1) := by
  rw [hasSum_multiset_sTree_card_ne_two.tsum_eq,
    ← hiRootedTreeSeries_eq_X_mul_homogSymmTotal_sub_homogSymmTwo]

/-- **Elimination of $h[s(X)]$ in $t_{\mathrm{hi}}^\bullet(X)$**:
$t_{\mathrm{hi}}^\bullet(X) = (1 + X) s(X) - X h_2[s(X)]$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem hiRootedTreeSeries_eq_one_add_X_mul_sTreeSeries_sub :
    hiRootedTreeSeries =
      (1 + PowerSeries.X) * sTreeSeries - PowerSeries.X * homogSymmTwo sTreeSeries := by
  rw [hiRootedTreeSeries_eq_X_mul_homogSymmTotal_sub_homogSymmTwo, mul_sub,
    ← one_add_X_mul_sTreeSeries]

/-- **Edge-rooted homeomorphically irreducible tree series (`homogSymmTwo` form)**:
$t_{\mathrm{hi}}^-(X) = h_2[s(X)]$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem hiEdgeRootedTreeSeries_eq_homogSymmTwo :
    hiEdgeRootedTreeSeries = homogSymmTwo sTreeSeries := by
  rw [hiEdgeRootedTreeSeries_def,
    sizeGeneratingSeries_congr_equiv ℚ
      (sB := fun m : {m : Multiset UnlabeledSTree // m.card = 2} ↦
        multisetSize UnlabeledSTree.size m.1)
      unlabeledHIEdgeRootedTreeEquivMultisetTwo
      (fun t ↦ (size_unlabeledHIEdgeRootedTreeEquivMultisetTwo t).symm),
    sizeGeneratingSeries_multiset_card_two_eq_homogSymmTwo
      hasFiniteSizeFibers_unlabeledSTree_size,
    ← sTreeSeries_def]

/-- **Edge-rooted homeomorphically irreducible tree series (explicit quadratic/plethystic form)**:
$t_{\mathrm{hi}}^-(X) = \frac{1}{2}\bigl(s(X)^2 + s(X^2)\bigr)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem hiEdgeRootedTreeSeries_eq_half_sq_add_expand :
    hiEdgeRootedTreeSeries =
      (1 / 2 : ℚ) • (sTreeSeries ^ 2 + PowerSeries.expand 2 two_ne_zero sTreeSeries) := by
  rw [hiEdgeRootedTreeSeries_eq_homogSymmTwo, homogSymmTwo_def]

/-- **Vertex-edge-rooted homeomorphically irreducible tree series**:
$t_{\mathrm{hi}}^{\bullet-}(X) = s(X)^2$ in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem hiVertexEdgeRootedTreeSeries_eq_sq :
    hiVertexEdgeRootedTreeSeries = sTreeSeries ^ 2 := by
  rw [hiVertexEdgeRootedTreeSeries_def,
    sizeGeneratingSeries_congr_equiv ℚ
      (sB := fun p : UnlabeledSTree × UnlabeledSTree ↦ p.1.size + p.2.size)
      unlabeledHIVertexEdgeRootedTreeEquivProd
      (fun t ↦ (size_unlabeledHIVertexEdgeRootedTreeEquivProd t).symm),
    sizeGeneratingSeries_prod ℚ
      hasFiniteSizeFibers_unlabeledSTree_size hasFiniteSizeFibers_unlabeledSTree_size,
    ← sq, ← sTreeSeries_def]

/-- **Generating-function theorem for homeomorphically irreducible trees**:
$$T_{\mathrm{hi}}(X) = (1 + X) s(X) + \frac{1}{2}(1 - X) s(X^2) - \frac{1}{2}(1 + X) s(X)^2$$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem hiTreeSeries_eq :
    hiTreeSeries =
      (1 + PowerSeries.X) * sTreeSeries +
        (1 / 2 : ℚ) • ((1 - PowerSeries.X) * PowerSeries.expand 2 two_ne_zero sTreeSeries) -
        (1 / 2 : ℚ) • ((1 + PowerSeries.X) * sTreeSeries ^ 2) := by
  have htwo : (2 : ℚ) • hiTreeSeries =
      (2 : ℚ) • ((1 + PowerSeries.X) * sTreeSeries +
        (1 / 2 : ℚ) • ((1 - PowerSeries.X) * PowerSeries.expand 2 two_ne_zero sTreeSeries) -
        (1 / 2 : ℚ) • ((1 + PowerSeries.X) * sTreeSeries ^ 2)) := by
    rw [hiTreeSeries_eq_dissymmetry, hiRootedTreeSeries_eq_one_add_X_mul_sTreeSeries_sub,
      hiEdgeRootedTreeSeries_eq_homogSymmTwo, hiVertexEdgeRootedTreeSeries_eq_sq, homogSymmTwo_def]
    simp only [smul_sub, smul_add, ← mul_smul_comm, smul_smul,
      show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul]
    have h2smul : ∀ f : ℚ⟦X⟧, (2 : ℚ) • f = 2 * f := fun f ↦ by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul, two_nsmul]; ring
    simp only [h2smul]; ring
  have hcancel := congrArg ((1 / 2 : ℚ) • ·) htwo
  simpa only [smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] using hcancel

/-- **Complete generating-series characterization of homeomorphically irreducible trees**:
$T_{\mathrm{hi}}(X) = (1 + X) s(X) + \frac{1}{2}(1 - X) s(X^2) - \frac{1}{2}(1 + X) s(X)^2$, where
$s(X)$ satisfies $s(X) = X\bigl(\exp\!\bigl(\sum_{k=1}^\infty \frac{s(X^k)}{k}\bigr) - s(X)\bigr)$.
-/
theorem hiTreeSeries_and_sTreeSeries_eq :
    hiTreeSeries =
        (1 + PowerSeries.X) * sTreeSeries +
          (1 / 2 : ℚ) • ((1 - PowerSeries.X) * PowerSeries.expand 2 two_ne_zero sTreeSeries) -
          (1 / 2 : ℚ) • ((1 + PowerSeries.X) * sTreeSeries ^ 2) ∧
      sTreeSeries =
        PowerSeries.X *
          ((PowerSeries.exp ℚ).subst
            (∑' k : ℕ+, ((k : ℚ)⁻¹) • PowerSeries.expand (k : ℕ) k.ne_zero sTreeSeries) -
            sTreeSeries) :=
  ⟨hiTreeSeries_eq, sTreeSeries_eq_X_mul_exp_tsum_sub⟩

/-! ### 4. Quadratic-Time `hiTreeCount`, OEIS A000014, $n = 10$, and $n = 100$ -/

private theorem coeff_succ_one_add_X_mul (g : ℚ⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 1) ((1 + PowerSeries.X) * g) =
      PowerSeries.coeff (m + 1) g + PowerSeries.coeff m g := by
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]
private theorem coeff_succ_one_sub_X_mul (g : ℚ⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 1) ((1 - PowerSeries.X) * g) =
      PowerSeries.coeff (m + 1) g - PowerSeries.coeff m g := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

/-- Fast quadratic-time total computable count of unlabeled homeomorphically irreducible finite
trees on $n$ vertices, evaluating `treePartitionDP` for $S$-trees in a single pass and applying
$2 T_n = 2 (s_n + s_{n-1}) + [2 \mid n]\, s_{n/2} -
  \bigl([2 \mid (n - 1)]\, s_{(n-1)/2} + \mathrm{conv}_n + \mathrm{conv}_{n-1}\bigr)$. -/
def hiTreeCount : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    match treePartitionDP (fun a h ↦ h - a) 1 m with
    | (sCur, revPrev, _, _) =>
      let xsPrev := 0 :: revPrev.reverse
      let xs := 0 :: (sCur :: revPrev).reverse
      let sPrev := xs.getD m 0
      let sHalfCur := if (m + 1) % 2 = 0 then xs.getD ((m + 1) / 2) 0 else 0
      let sHalfPrev := if m % 2 = 0 then xs.getD (m / 2) 0 else 0
      let convCur := listDotProd xs xs.reverse 0
      let convPrev := listDotProd xsPrev xsPrev.reverse 0
      (2 * (sCur + sPrev) + sHalfCur - (sHalfPrev + convCur + convPrev)) / 2
/-- Definitional unfolding of `Papers.arxiv_2305_03157.hiTreeCount`. -/
theorem hiTreeCount_def (n : ℕ) :
    hiTreeCount n = match n with
      | 0 => 0
      | m + 1 =>
        match treePartitionDP (fun a h ↦ h - a) 1 m with
        | (sCur, revPrev, _, _) =>
          let xsPrev := 0 :: revPrev.reverse
          let xs := 0 :: (sCur :: revPrev).reverse
          let sPrev := xs.getD m 0
          let sHalfCur := if (m + 1) % 2 = 0 then xs.getD ((m + 1) / 2) 0 else 0
          let sHalfPrev := if m % 2 = 0 then xs.getD (m / 2) 0 else 0
          let convCur := listDotProd xs xs.reverse 0
          let convPrev := listDotProd xsPrev xsPrev.reverse 0
          (2 * (sCur + sPrev) + sHalfCur - (sHalfPrev + convCur + convPrev)) / 2 := by
  cases n <;> rfl

/-- `hiTreeCount n` equals the exact cardinality of isomorphism classes of $n$-vertex
homeomorphically irreducible finite trees (nested subtype form). -/
theorem hiTreeCount_eq_natCard (n : ℕ) :
    hiTreeCount n =
      Nat.card {t : {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible} // t.1.size = n} := by
  cases n with
  | zero =>
    have : IsEmpty {t : {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible} // t.1.size = 0} :=
      ⟨fun ⟨t, ht⟩ ↦ t.1.size_pos.ne' ht⟩
    rw [Nat.card_of_isEmpty]; rfl
  | succ m =>
    have hseq : seqOfTreePartitionDP (fun a h ↦ h - a) 1 = sTreeCount := by
      ext k; cases k <;> simp [seqOfTreePartitionDP, sTreeCount_def]
    have hxsPrev : 0 :: (treePartitionDP (fun a h ↦ h - a) 1 m).2.1.reverse =
        (List.range (m + 1)).map sTreeCount := by
      rw [zero_cons_reverse_snd_fst_treePartitionDP, hseq]
    have hxs : 0 :: ((treePartitionDP (fun a h ↦ h - a) 1 m).1 ::
        (treePartitionDP (fun a h ↦ h - a) 1 m).2.1).reverse =
        (List.range (m + 2)).map sTreeCount := by
      rw [zero_cons_reverse_cons_treePartitionDP, hseq]
    have hsCur : (treePartitionDP (fun a h ↦ h - a) 1 m).1 = sTreeCount (m + 1) := by
      rw [sTreeCount_def]
    rw [hiTreeCount_def]; dsimp only
    let L := (List.range (m + 2)).map sTreeCount
    let Lprev := (List.range (m + 1)).map sTreeCount
    let sHalfCur := if (m + 1) % 2 = 0 then L.getD ((m + 1) / 2) 0 else 0
    let sHalfPrev := if m % 2 = 0 then L.getD (m / 2) 0 else 0
    let convCur := listDotProd L L.reverse 0
    let convPrev := listDotProd Lprev Lprev.reverse 0
    have hsPrev : L.getD m 0 = sTreeCount m := getD_map_range sTreeCount (by omega)
    rw [hxsPrev, hxs, hsCur]
    change (2 * (sTreeCount (m + 1) + L.getD m 0) + sHalfCur -
        (sHalfPrev + convCur + convPrev)) / 2 =
      Nat.card {t : {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible} // t.1.size = m + 1}
    rw [hsPrev]
    let hi :=
      Nat.card {t : {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible} // t.1.size = m + 1}
    have hq : (2 * (sTreeCount (m + 1) + sTreeCount m) + sHalfCur : ℚ) =
        (2 * hi + (sHalfPrev + convCur + convPrev) : ℚ) := by
      have hc := congrArg (PowerSeries.coeff (m + 1)) hiTreeSeries_eq
      rw [coeff_hiTreeSeries, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        coeff_succ_one_add_X_mul, coeff_succ_one_sub_X_mul, coeff_succ_one_add_X_mul,
        coeff_sTreeSeries_eq_sTreeCount, coeff_sTreeSeries_eq_sTreeCount,
        coeff_sq_eq_listDotProd coeff_sTreeSeries_eq_sTreeCount (m + 1),
        coeff_sq_eq_listDotProd coeff_sTreeSeries_eq_sTreeCount m,
        coeff_expand_two_eq_ite_getD coeff_sTreeSeries_eq_sTreeCount (len := m + 2) (by omega),
        coeff_expand_two_eq_ite_getD coeff_sTreeSeries_eq_sTreeCount (len := m + 2) (by omega)]
        at hc
      dsimp only [hi, L, Lprev, sHalfCur, sHalfPrev, convCur, convPrev] at hc ⊢; linarith
    have hnat : 2 * (sTreeCount (m + 1) + sTreeCount m) + sHalfCur =
        2 * hi + (sHalfPrev + convCur + convPrev) := by exact_mod_cast hq
    omega

/-- `hiTreeCount n` equals the exact cardinality of isomorphism classes of $n$-vertex
homeomorphically irreducible finite trees (conjunctive subtype form). -/
theorem hiTreeCount_eq_natCard_subtype (n : ℕ) :
    hiTreeCount n =
      Nat.card {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible ∧ t.size = n} := by
  rw [hiTreeCount_eq_natCard]
  exact Nat.card_congr
    { toFun := fun ⟨⟨t, h₁⟩, h₂⟩ ↦ ⟨t, h₁, h₂⟩, invFun := fun ⟨t, h₁, h₂⟩ ↦ ⟨⟨t, h₁⟩, h₂⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The $n$-th coefficient of `hiTreeSeries` equals `(hiTreeCount n : ℚ)`. -/
theorem coeff_hiTreeSeries_eq_hiTreeCount (n : ℕ) :
    PowerSeries.coeff n hiTreeSeries = (hiTreeCount n : ℚ) := by
  rw [coeff_hiTreeSeries, hiTreeCount_eq_natCard]
/-- Verification of OEIS sequence A000014 for `hiTreeCount` across $n = 0, \dots, 21$. -/
theorem hiTreeCount_oeis_a000014 :
    List.ofFn (fun i : Fin 22 ↦ hiTreeCount i.1) =
      [0, 1, 1, 0, 1, 1, 2, 2, 4, 5, 10, 14, 26, 42, 78, 132, 249, 445, 842, 1561, 2988,
        5671] := by decide
/-- Verification of OEIS sequence A000014 for the initial coefficients ($n = 0, \dots, 21$) of
`hiTreeSeries`. -/
theorem coeff_hiTreeSeries_oeis_a000014 :
    List.ofFn (fun i : Fin 22 ↦ PowerSeries.coeff i.1 hiTreeSeries) =
      [0, 1, 1, 0, 1, 1, 2, 2, 4, 5, 10, 14, 26, 42, 78, 132, 249, 445, 842, 1561, 2988,
        5671] := by
  simp only [coeff_hiTreeSeries_eq_hiTreeCount]; decide

/-- **Good Will Hunting's problem (`hiTreeCount` form)**: there are $10$ unlabeled homeomorphically
irreducible trees on $10$ vertices. -/
theorem hiTreeCount_ten : hiTreeCount 10 = 10 := by decide
/-- **Good Will Hunting's problem (`Nat.card` form)**: the set of isomorphism classes of
homeomorphically irreducible finite trees on $10$ vertices has cardinality $10$. -/
theorem natCard_hiTree_size_ten :
    Nat.card {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible ∧ t.size = 10} = 10 := by
  rw [← hiTreeCount_eq_natCard_subtype, hiTreeCount_ten]

/-- **Enumeration of $100$-vertex homeomorphically irreducible trees (`hiTreeCount` form)**:
`hiTreeCount 100 = 76119905667088547333499833156`. -/
theorem hiTreeCount_hundred :
    hiTreeCount 100 = 76119905667088547333499833156 := by decide
/-- **Enumeration of $100$-vertex homeomorphically irreducible trees (`Nat.card` form)**:
the set of isomorphism classes of homeomorphically irreducible finite trees on $100$ vertices has
exact cardinality $76119905667088547333499833156$. -/
theorem natCard_hiTree_size_hundred :
    Nat.card {t : UnlabeledTree // t.IsHomeomorphicallyIrreducible ∧ t.size = 100} =
      76119905667088547333499833156 := by
  rw [← hiTreeCount_eq_natCard_subtype, hiTreeCount_hundred]

end Papers.arxiv_2305_03157
end
