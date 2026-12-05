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

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2312_11379.ChainDecomp
public import Papers.arxiv_2312_11379.MockInverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Subtree Polynomials, Finite-Width Characterizations, and Logarithmic Exponents

Polynomial subtree enumeration at finite poset width, four-way equivalence of finite width and
polynomial subtree growth in height and truncation vertex count, tight asymptotic power bounds,
and uniform power-step monotonicity and divergence of logarithmic subtree exponents at infinite
width for Section 3 of Agnarsson, Alhajjar, and Dawkins (`arXiv:2312.11379v1`).

## Main declarations

- `Papers.arxiv_2312_11379.ORTree.IsLFORITree`: `trunc_subtreeCount_eq_of_leafCount_eq_one`,
  `trunc_subtreeCount_eq_add_sectorTree`, `trunc_subtreeCount_eq_add_prod_children`,
  `exists_monic_polynomial_subtreeCount_of_trunc_leafCount_eq`, `width_ne_top_tfae`,
  `exists_min_trunc_leafCount_and_monic_polynomial_subtreeCount`, `tendsto_subtreeCount_div_pow`,
  `two_pow_trunc_leafCount_le_subtreeCount`, `card_level_le_le_mul_trunc_leafCount`,
  `not_eventually_subtreeCount_le_polynomial_card_of_width_eq_top`,
  `width_ne_top_iff_exists_polynomial_subtreeCount_card`, `isEquivalent_subtreeCount_pow`,
  `rpow_le_subtreeCount_succ`, `pow_le_subtreeCount_succ`, `subtreeLogExp_properties`,
  `subtreeCount_rpow_exponent_properties`
- `Papers.arxiv_2312_11379.ORTree.subtreeLogExp`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`), Section 3:
- `\label{eqn:s-poly}`, minimal-`N` remark (lines 1151–1187):
  `IsLFORITree`: `trunc_subtreeCount_eq_of_leafCount_eq_one`,
  `trunc_subtreeCount_eq_add_sectorTree`, `trunc_subtreeCount_eq_add_prod_children`,
  `exists_monic_polynomial_subtreeCount_of_trunc_leafCount_eq`,
  `exists_monic_polynomial_subtreeCount_natFind`, `exists_monic_polynomial_subtreeCount`,
  `exists_min_trunc_leafCount_and_monic_polynomial_subtreeCount`.
- `\label{thm:poly-iff}` (lines 1199–1212): `IsLFORITree`: `width_ne_top_tfae`,
  `width_ne_top_iff_exists_finite_infiniteDescendingChain_cover`,
  `width_ne_top_iff_eventually_subtreeCount_le_polynomial`,
  `width_ne_top_iff_exists_monic_polynomial_subtreeCount`.
- `\label{cor:poly-i-vert}` (lines 1213–1228): `IsLFORITree`:
  `two_pow_trunc_leafCount_le_subtreeCount`, `card_level_le_le_mul_trunc_leafCount`,
  `not_eventually_subtreeCount_le_polynomial_card_of_width_eq_top`,
  `card_level_le_eq_add_mul_sub`, `exists_polynomial_subtreeCount_card_of_trunc_leafCount_eq`,
  `width_ne_top_card_polynomial_tfae`, `width_ne_top_iff_exists_polynomial_subtreeCount_card`,
  `width_ne_top_iff_eventually_subtreeCount_le_polynomial_card`.
- `\label{exa:poly}` (lines 1273–1286): `IsLFORITree`: `tendsto_subtreeCount_div_pow`,
  `pow_le_subtreeCount_and_le_pow_of_asympLeafCount_eq_coe`, `isEquivalent_subtreeCount_pow`.
- `\label{lmm:uniform}`, `\label{thm:lambda-infty}` (lines 1717–1833): `subtreeLogExp`,
  `subtreeLogExp_def`, `rpow_subtreeLogExp`, `rpow_eq_trunc_subtreeCount_iff`,
  `IsLFORITree.rpow_eq_trunc_subtreeCount_iff`, `IsLFORITree.rpow_le_subtreeCount_succ`,
  `IsLFORITree.pow_le_subtreeCount_succ`, `IsLFORITree.subtreeLogExp_le_trunc_leafCount`,
  `IsLFORITree.monotoneOn_subtreeLogExp`, `IsLFORITree.subtreeLogExp_properties`,
  `IsLFORITree.tendsto_subtreeLogExp_atTop_of_width_eq_top`,
  `IsLFORITree.subtreeCount_rpow_exponent_properties`.

## Formalization Notes

None in this module.
-/

public section
namespace Papers.arxiv_2312_11379
open Asymptotics Filter Polynomial SimpleGraph
open scoped Function Topology
namespace ORTree

/-! ### Unary Stems, Level Stabilization, and Subtree Polynomials -/

section SubtreePolynomial
variable {V : Type*}

/-- Every height-`h` truncation of an LFOR-`i`-tree has at least `h + 1` rooted subtrees. -/
theorem IsLFORITree.add_one_le_trunc_subtreeCount {T : ORTree V} (hT : T.IsLFORITree) (h : ℕ) :
    h + 1 ≤ (T.trunc h).subtreeCount := by
  simpa [T.trunc_zero_leafCount] using hT.pow_trunc_leafCount_le_subtreeCount (Nat.zero_le h)
private theorem exists_childrenFinset_eq_singleton_of_leafCount_eq_one {T : ORTree V}
    [T.graph.LocallyFinite] (hT : T.IsLFORITree) {d : ℕ} (hl : (T.trunc (d + 1)).leafCount = 1) :
    ∃ c₀ : V, T.IsChild T.root c₀ ∧ T.isTree.childrenFinset T.root T.root = {c₀} ∧
      ((T.sectorTree c₀).trunc d).leafCount = 1 := by
  classical
  let F := T.isTree.childrenFinset T.root T.root; obtain ⟨c₀, hc₀⟩ := hT.children_nonempty T.root
  have hc₀F : c₀ ∈ F := T.isTree.mem_childrenFinset_iff.mpr hc₀
  have hsum := (hT.trunc_succ_leafCount_eq_sum_childrenFinset d).symm.trans hl
  have hle := Finset.sum_le_sum fun c (_ : c ∈ F) ↦ (hT.sectorTree c).one_le_trunc_leafCount d
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
    (le_antisymm (by simpa [F, hsum] using hle) (Finset.card_pos.mpr ⟨c₀, hc₀F⟩))
  obtain rfl : c₀ = a := Finset.mem_singleton.mp (ha ▸ hc₀F)
  exact ⟨c₀, hc₀, ha, by simpa [F, ha] using hsum⟩
/-- If `(T.trunc h).leafCount = 1` on an LFOR-`i`-tree `T`, then `T.trunc h` is a path of height
`h` and has exactly `h + 1` rooted subtrees. -/
theorem IsLFORITree.trunc_subtreeCount_eq_of_leafCount_eq_one :
    ∀ {W : Type*} {T : ORTree W}, T.IsLFORITree → ∀ {h : ℕ}, (T.trunc h).leafCount = 1 →
      (T.trunc h).subtreeCount = h + 1
  | _, T, _, 0, _ => T.trunc_zero_subtreeCount
  | _, T, hT, d + 1, hl => by
    let _ := hT.1.locallyFinite
    obtain ⟨c₀, _, hF, hlc₀⟩ := exists_childrenFinset_eq_singleton_of_leafCount_eq_one hT hl
    rw [T.trunc_succ_subtreeCount_eq_prod_childrenFinset d, hF, Finset.prod_singleton,
      trunc_subtreeCount_eq_of_leafCount_eq_one (hT.sectorTree c₀) hlc₀]; omega
private theorem sectorTree_root_trunc_subtreeCount (T : ORTree V) (H : ℕ) :
    ((T.sectorTree T.root).trunc H).subtreeCount = (T.trunc H).subtreeCount :=
  subtreeCount_eq_of_graphIso ⟨⟨fun x ↦ ⟨x.1.1, by simpa using x.2⟩,
    fun y ↦ ⟨⟨y.1, T.isAncestor_root y.1⟩, by simpa using y.2⟩,
    fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩, Iff.rfl⟩ (Subtype.ext rfl)
private theorem sectorTree_sectorTree_trunc_subtreeCount (T : ORTree V) (c : V)
    (w : T.closedDescendants c) (d : ℕ) :
    (((T.sectorTree c).sectorTree w).trunc d).subtreeCount =
      ((T.sectorTree w.1).trunc d).subtreeCount := by
  let e : (T.sectorTree c).closedDescendants w ≃ T.closedDescendants w.1 :=
    ⟨fun x ↦ ⟨x.1.1, (T.sectorTree_isAncestor_iff c).mp x.2⟩,
     fun y ↦ ⟨⟨y.1, T.isAncestor_trans w.2 y.2⟩, (T.sectorTree_isAncestor_iff c).mpr y.2⟩,
     fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  have hlev (x : (T.sectorTree c).closedDescendants w) :
      ((T.sectorTree c).sectorTree w).level x = (T.sectorTree w.1).level (e x) := by
    have := T.level_le_of_isAncestor w.2
    have := T.level_le_of_isAncestor ((T.sectorTree_isAncestor_iff c).mp x.2)
    rw [sectorTree_level, sectorTree_level, sectorTree_level, sectorTree_level]
    change T.level x.1.1 - T.level c - (T.level w.1 - T.level c) = T.level x.1.1 - T.level w.1
    omega
  exact subtreeCount_eq_of_graphIso
    ⟨Equiv.subtypeEquiv e fun x ↦ by rw [hlev x], Iff.rfl⟩ (Subtype.ext (Subtype.ext rfl))
/-- Unary stem decomposition: if `(T.trunc ℓ).leafCount = 1` with `u ∈ T.levelSet ℓ`, then for
every `h ≥ ℓ`, `(T.trunc h).subtreeCount = ℓ + ((T.sectorTree u).trunc (h - ℓ)).subtreeCount`. -/
theorem IsLFORITree.trunc_subtreeCount_eq_add_sectorTree :
    ∀ {W : Type*} {T : ORTree W}, T.IsLFORITree → ∀ {ℓ h : ℕ}, (T.trunc ℓ).leafCount = 1 →
      ∀ {u : W}, u ∈ T.levelSet ℓ → ℓ ≤ h →
        (T.trunc h).subtreeCount = ℓ + ((T.sectorTree u).trunc (h - ℓ)).subtreeCount
  | _, T, _, 0, _, _, u, hu, _ =>
    (T.level_eq_zero_iff.mp hu) ▸ by simp [sectorTree_root_trunc_subtreeCount]
  | _, _, _, ℓ + 1, 0, _, _, _, hℓh => absurd hℓh (Nat.not_succ_le_zero ℓ)
  | _, T, hT, ℓ + 1, h + 1, hl, u, hu, hℓh => by
    let _ := hT.1.locallyFinite
    obtain ⟨c₀, hc₀, hF, hlc₀⟩ := exists_childrenFinset_eq_singleton_of_leafCount_eq_one hT hl
    have hu_ne : u ≠ T.root := fun hr ↦ by
      have h0 := T.mem_levelSet_iff.mp hu; rw [hr, T.level_root] at h0; omega
    obtain ⟨c, ⟨hc_ch, huc⟩, -⟩ := T.mem_strictDescendants_iff_existsUnique_child.mp
      (T.mem_strictDescendants_iff.mpr ⟨T.isAncestor_root u, hu_ne⟩)
    obtain rfl : c₀ = c :=
      (Finset.mem_singleton.mp (hF ▸ T.isTree.mem_childrenFinset_iff.mpr hc_ch)).symm
    have hu_lev : (T.sectorTree c₀).level ⟨u, huc⟩ = ℓ := by
      rw [sectorTree_level, T.mem_levelSet_iff.mp hu, hc₀.level_eq, T.level_root,
        Nat.add_sub_cancel]
    rw [T.trunc_succ_subtreeCount_eq_prod_childrenFinset h, hF, Finset.prod_singleton,
      trunc_subtreeCount_eq_add_sectorTree (hT.sectorTree c₀) hlc₀ hu_lev
        (Nat.le_of_succ_le_succ hℓh),
      sectorTree_sectorTree_trunc_subtreeCount T c₀ ⟨u, huc⟩ (h - ℓ), Nat.succ_sub_succ]
    dsimp only; omega
/-- Branching recursion below a unary stem: if `(T.trunc ℓ).leafCount = 1` with `u ∈ T.levelSet ℓ`
and `h ≥ ℓ + 1`, `(T.trunc h).subtreeCount` equals `ℓ` plus the product over `c ∈ T.children u`
of `1 + ((T.sectorTree c).trunc (h - ℓ - 1)).subtreeCount`. -/
theorem IsLFORITree.trunc_subtreeCount_eq_add_prod_children {T : ORTree V} (hT : T.IsLFORITree)
    {ℓ h : ℕ} (hℓ : (T.trunc ℓ).leafCount = 1) {u : V} (hu : u ∈ T.levelSet ℓ) (hℓh : ℓ + 1 ≤ h) :
    (T.trunc h).subtreeCount = ℓ +
      ∏ c ∈ (show (T.children u).Finite by
        let _ := hT.1.locallyFinite; exact T.isTree.finite_children T.root u).toFinset,
        (1 + ((T.sectorTree c).trunc (h - ℓ - 1)).subtreeCount) := by
  classical
  let _ := hT.1.locallyFinite; let _ := (hT.sectorTree u).1.locallyFinite; let d := h - ℓ - 1
  rw [hT.trunc_subtreeCount_eq_add_sectorTree hℓ hu (by omega), show h - ℓ = d + 1 by omega,
    (T.sectorTree u).trunc_succ_subtreeCount_eq_prod_childrenFinset d]
  congr 1; refine Finset.prod_bij (fun c _ ↦ c.1)
    (fun c hc ↦ (Set.Finite.mem_toFinset _).mpr
      ((T.sectorTree_isChild_iff u).mp ((T.sectorTree u).isTree.mem_childrenFinset_iff.mp hc)))
    (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun c hc ↦ ?_)
    (fun c _ ↦ congrArg (1 + ·) (sectorTree_sectorTree_trunc_subtreeCount T u c d))
  have hch : T.IsChild u c := (Set.Finite.mem_toFinset _).mp hc
  exact ⟨⟨c, hch.isAncestor⟩, (T.sectorTree u).isTree.mem_childrenFinset_iff.mpr
    ((T.sectorTree_isChild_iff u).mpr hch), rfl⟩
/-- Stabilization of truncation leaf counts: if `T.asympLeafCount = (m : ℕ∞)` and
`(T.trunc N).leafCount = m`, then `(T.trunc h).leafCount = m` for every `h ≥ N`. -/
theorem IsLFORITree.trunc_leafCount_eq_of_ge {T : ORTree V} (hT : T.IsLFORITree) {m N h : ℕ}
    (hm : T.asympLeafCount = (m : ℕ∞)) (hN : (T.trunc N).leafCount = m) (hNh : N ≤ h) :
    (T.trunc h).leafCount = m :=
  le_antisymm (Nat.cast_le.mp ((T.trunc_leafCount_le_asympLeafCount h).trans_eq hm))
    (hN ▸ hT.monotone_trunc_leafCount hNh)
/-- If `T.asympLeafCount = (m : ℕ∞)` on an LFOR-`i`-tree, some truncation height achieves leaf
count `m`. -/
theorem IsLFORITree.exists_trunc_leafCount_eq {T : ORTree V} (hT : T.IsLFORITree) {m : ℕ}
    (hm : T.asympLeafCount = (m : ℕ∞)) : ∃ N : ℕ, (T.trunc N).leafCount = m :=
  let ⟨N, hN⟩ := (hT.asympLeafCount_eq_coe_iff m).mp hm; ⟨N, hN N le_rfl⟩
/-- For any `N : ℕ` achieving `(T.trunc N).leafCount = m` where `T.asympLeafCount = (m : ℕ∞)`,
there exists a monic integer polynomial `P` of degree `m` such that
`((T.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ)` for all `h ≥ N`. -/
theorem IsLFORITree.exists_monic_polynomial_subtreeCount_of_trunc_leafCount_eq {T : ORTree V}
    (hT : T.IsLFORITree) {m N : ℕ} (hm : T.asympLeafCount = (m : ℕ∞))
    (hN : (T.trunc N).leafCount = m) :
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = m ∧
      ∀ h ≥ N, ((T.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ) := by
  suffices hrec : ∀ (K : ℕ) {W : Type _} (S : ORTree W), S.IsLFORITree →
      ∀ {k : ℕ}, S.asympLeafCount = (k : ℕ∞) → (S.trunc K).leafCount = k →
        ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = k ∧
          ∀ h ≥ K, ((S.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ) from hrec N T hT hm hN
  intro K; induction K with
  | zero =>
    intro W S hS k hk hk0; obtain rfl : k = 1 := hk0.symm.trans S.trunc_zero_leafCount
    exact ⟨X + C 1, monic_X_add_C 1, natDegree_X_add_C 1, fun h _ ↦ by
      simp [hS.trunc_subtreeCount_eq_of_leafCount_eq_one
        (hS.trunc_leafCount_eq_of_ge hk S.trunc_zero_leafCount (Nat.zero_le h))]⟩
  | succ K ih =>
    intro W S hS k hk hkK; classical
    let _ := hS.1.locallyFinite; let F := S.isTree.childrenFinset S.root S.root
    have hsum_N := (hS.trunc_succ_leafCount_eq_sum_childrenFinset K).symm.trans hkK
    have hc_asymp (c : W) (hc : c ∈ F) :
        (S.sectorTree c).asympLeafCount = (((S.sectorTree c).trunc K).leafCount : ℕ∞) :=
      ((hS.sectorTree c).asympLeafCount_eq_coe_iff _).mpr ⟨K, fun d hd ↦ by
        have hsum_d := (hS.trunc_succ_leafCount_eq_sum_childrenFinset d).symm.trans
          (hS.trunc_leafCount_eq_of_ge hk hkK (Nat.succ_le_succ hd))
        exact ((Finset.sum_eq_sum_iff_of_le fun x _ ↦
          (hS.sectorTree x).monotone_trunc_leafCount hd).mp (hsum_N.trans hsum_d.symm) c hc).symm⟩
    have hex_c (c : F) := ih (S.sectorTree c.1) (hS.sectorTree c.1) (hc_asymp c.1 c.2) rfl
    let factor (c : F) : Polynomial ℤ := (hex_c c).choose.comp (X + C (-1)) + C 1
    have hfac (c : F) : (factor c).Monic ∧
        (factor c).natDegree = ((S.sectorTree c.1).trunc K).leafCount := by
      obtain ⟨hQm, hQd, -⟩ := (hex_c c).choose_spec; let Qc := (hex_c c).choose.comp (X + C (-1))
      have hQc_deg : Qc.natDegree = ((S.sectorTree c.1).trunc K).leafCount := by
        dsimp only [Qc]; rw [natDegree_comp, hQd, natDegree_X_add_C, mul_one]
      have hQc_mon := hQm.comp (monic_X_add_C (-1)) (by rw [natDegree_X_add_C]; exact one_ne_zero)
      have hlt : (C (1 : ℤ)).degree < Qc.degree := by
        rw [degree_eq_natDegree hQc_mon.ne_zero, hQc_deg, degree_C one_ne_zero]
        exact WithBot.coe_lt_coe.mpr ((hS.sectorTree c.1).one_le_trunc_leafCount K)
      exact ⟨hQc_mon.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hQc_deg⟩
    refine ⟨∏ c ∈ F.attach, factor c, monic_prod_of_monic _ _ fun c _ ↦ (hfac c).1, ?_,
      fun h hh ↦ ?_⟩
    · rw [natDegree_prod_of_monic _ _ fun c _ ↦ (hfac c).1]
      exact (Finset.sum_congr rfl fun c _ ↦ (hfac c).2).trans
        ((Finset.sum_attach F fun c ↦ ((S.sectorTree c).trunc K).leafCount).trans hsum_N)
    · obtain ⟨d, rfl⟩ : ∃ d, h = d + 1 := ⟨h - 1, by omega⟩
      rw [S.trunc_succ_subtreeCount_eq_prod_childrenFinset d, Nat.cast_prod, ← Finset.prod_attach,
        eval_prod]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      simp only [factor, eval_add, eval_comp, eval_X, eval_C, Nat.cast_add, Nat.cast_one]
      rw [add_comm 1, show (d : ℤ) + 1 + -1 = (d : ℤ) by ring,
        (hex_c c).choose_spec.2.2 d (by omega)]
/-- Sharp `Nat.find` threshold for subtree polynomiality: taking `N` to be the smallest height at
which `(T.trunc N).leafCount = m` (`T.asympLeafCount = (m : ℕ∞)`), `(T.trunc h).subtreeCount` is
given by a monic degree-`m` integer polynomial for all `h ≥ N`. -/
theorem IsLFORITree.exists_monic_polynomial_subtreeCount_natFind {T : ORTree V}
    (hT : T.IsLFORITree) {m : ℕ} (hm : T.asympLeafCount = (m : ℕ∞))
    [DecidablePred fun n : ℕ ↦ (T.trunc n).leafCount = m] :
    let N := Nat.find (hT.exists_trunc_leafCount_eq hm)
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = m ∧
      ∀ h ≥ N, ((T.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ) :=
  hT.exists_monic_polynomial_subtreeCount_of_trunc_leafCount_eq hm
    (Nat.find_spec (hT.exists_trunc_leafCount_eq hm))
/-- Minimal-height subtree polynomiality: if `T.asympLeafCount = (m : ℕ∞)` on an LFOR-`i`-tree,
there exist a smallest `N : ℕ` with `(T.trunc N).leafCount = m` and a monic degree-`m` integer
polynomial agreeing with `(T.trunc h).subtreeCount` for all `h ≥ N`. -/
theorem IsLFORITree.exists_min_trunc_leafCount_and_monic_polynomial_subtreeCount {T : ORTree V}
    (hT : T.IsLFORITree) {m : ℕ} (hm : T.asympLeafCount = (m : ℕ∞)) :
    ∃ (N : ℕ) (P : Polynomial ℤ), (T.trunc N).leafCount = m ∧
      (∀ k < N, (T.trunc k).leafCount < m) ∧ P.Monic ∧ P.natDegree = m ∧
      ∀ h ≥ N, ((T.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ) := by
  classical
  let hex := hT.exists_trunc_leafCount_eq hm; have hN := Nat.find_spec hex
  obtain ⟨P, hmon, hdeg, heval⟩ :=
    hT.exists_monic_polynomial_subtreeCount_of_trunc_leafCount_eq hm hN
  exact ⟨Nat.find hex, P, hN, fun k hk ↦ lt_of_le_of_ne (hN ▸ hT.monotone_trunc_leafCount hk.le)
    (Nat.find_min hex hk), hmon, hdeg, heval⟩
/-- If `T.asympLeafCount = (m : ℕ∞)` on an LFOR-`i`-tree, there exist `N : ℕ` and a monic
degree-`m` integer polynomial `P` agreeing with `(T.trunc h).subtreeCount` for all `h ≥ N`. -/
theorem IsLFORITree.exists_monic_polynomial_subtreeCount {T : ORTree V} (hT : T.IsLFORITree)
    {m : ℕ} (hm : T.asympLeafCount = (m : ℕ∞)) :
    ∃ (N : ℕ) (P : Polynomial ℤ), P.Monic ∧ P.natDegree = m ∧
      ∀ h ≥ N, ((T.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ) :=
  let ⟨N, hN⟩ := hT.exists_trunc_leafCount_eq hm
  let ⟨P, hP⟩ := hT.exists_monic_polynomial_subtreeCount_of_trunc_leafCount_eq hm hN; ⟨N, P, hP⟩

end SubtreePolynomial

/-! ### Four-Way Equivalence of Finite Width and Polynomial Subtree Growth -/

section PolyIff
variable {V : Type*}

/-- Four-way equivalence on an LFOR-`i`-tree `T` between finite poset width, finite infinite-ray
chain decomposition of size `T.width`, polynomial upper bounds on `(T.trunc h).subtreeCount`, and
eventual monic integer polynomiality of `(T.trunc h).subtreeCount` of degree `T.width`. -/
theorem IsLFORITree.width_ne_top_tfae {T : ORTree V} (hT : T.IsLFORITree) :
    List.TFAE [T.width ≠ ⊤,
      ∃ (w : ℕ) (C : Fin w → Set T.ORTreePoset),
        (w : ℕ∞) = T.width ∧ (∀ i, T.IsInfiniteDescendingChain (C i)) ∧ (⋃ i, C i) = Set.univ,
      ∃ P : Polynomial ℝ, ∀ᶠ h : ℕ in Filter.atTop,
        ((T.trunc h).subtreeCount : ℝ) ≤ P.eval (h : ℝ),
      ∃ (w N : ℕ) (P : Polynomial ℤ), (w : ℕ∞) = T.width ∧ P.Monic ∧ P.natDegree = w ∧
        ∀ h ≥ N, ((T.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ)] := by
  tfae_have 1 → 2 := fun hw ↦ by
    have hw_eq : (T.width.toNat : ℕ∞) = T.width := ENat.natCast_toNat hw
    obtain ⟨C₀, hchain, _, hcov⟩ := hT.exists_infiniteDescendingChain_decomp_width
    refine ⟨T.width.toNat, fun i ↦ C₀ ⟨i.1, lt_of_lt_of_eq (Nat.cast_lt.mpr i.2) hw_eq⟩, hw_eq,
      fun _ ↦ hchain _, ?_⟩
    rw [← hcov]; ext p; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hp⟩ ↦ ⟨⟨i.1, lt_of_lt_of_eq (Nat.cast_lt.mpr i.2) hw_eq⟩, hp⟩,
      fun ⟨idx, hp⟩ ↦ ⟨⟨idx.1, Nat.cast_lt.mp (lt_of_lt_of_eq idx.2 hw_eq.symm)⟩, hp⟩⟩
  tfae_have 2 → 4 := fun ⟨w, _, hw_eq, _, _⟩ ↦
    let ⟨N, P, hmon, hdeg, heval⟩ :=
      hT.exists_monic_polynomial_subtreeCount (hT.width_eq_asympLeafCount.symm.trans hw_eq.symm)
    ⟨w, N, P, hw_eq, hmon, hdeg, heval⟩
  tfae_have 4 → 3 := fun ⟨_, N, P, _, _, _, heval⟩ ↦
    ⟨P.map (Int.castRingHom ℝ), Filter.eventually_atTop.mpr ⟨N, fun h hNh ↦ by
      have heq : ((T.trunc h).subtreeCount : ℝ) = ((P.eval (h : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast heval h hNh
      exact (heq.trans (by simp : (P.map (Int.castRingHom ℝ)).eval (h : ℝ) = _).symm).le⟩⟩
  tfae_have 3 → 1 := fun ⟨P, hev⟩ hw ↦
    hT.not_eventually_subtreeCount_le_polynomial_of_width_eq_top hw P hev
  tfae_finish
/-- An LFOR-`i`-tree `T` has finite poset width iff `T.ORTreePoset` can be covered by
`w = T.width` infinite descending chains. -/
theorem IsLFORITree.width_ne_top_iff_exists_finite_infiniteDescendingChain_cover {T : ORTree V}
    (hT : T.IsLFORITree) : T.width ≠ ⊤ ↔ ∃ (w : ℕ) (C : Fin w → Set T.ORTreePoset),
      (w : ℕ∞) = T.width ∧ (∀ i, T.IsInfiniteDescendingChain (C i)) ∧ (⋃ i, C i) = Set.univ :=
  hT.width_ne_top_tfae.out 1 2
/-- An LFOR-`i`-tree `T` has finite poset width iff `(T.trunc h).subtreeCount` is eventually
bounded above by a real polynomial in `h`. -/
theorem IsLFORITree.width_ne_top_iff_eventually_subtreeCount_le_polynomial {T : ORTree V}
    (hT : T.IsLFORITree) : T.width ≠ ⊤ ↔ ∃ P : Polynomial ℝ, ∀ᶠ h : ℕ in Filter.atTop,
      ((T.trunc h).subtreeCount : ℝ) ≤ P.eval (h : ℝ) :=
  hT.width_ne_top_tfae.out 1 3
/-- An LFOR-`i`-tree `T` has finite poset width iff `(T.trunc h).subtreeCount` eventually equals a
monic integer polynomial in `h` of degree `w = T.width`. -/
theorem IsLFORITree.width_ne_top_iff_exists_monic_polynomial_subtreeCount {T : ORTree V}
    (hT : T.IsLFORITree) : T.width ≠ ⊤ ↔ ∃ (w N : ℕ) (P : Polynomial ℤ),
      (w : ℕ∞) = T.width ∧ P.Monic ∧ P.natDegree = w ∧
        ∀ h ≥ N, ((T.trunc h).subtreeCount : ℤ) = P.eval (h : ℤ) :=
  hT.width_ne_top_tfae.out 1 4

end PolyIff

/-! ### Polynomial Subtree Growth in Truncation Vertex Count -/

section PolyInVertexCount
variable {V : Type*}

/-- For any LFOR-`i`-tree `T` and `h ≥ 1`, choosing arbitrary subsets of `T.levelSet h` above the
full height-`(h - 1)` truncation yields `2 ^ (T.trunc h).leafCount ≤ (T.trunc h).subtreeCount`. -/
theorem IsLFORITree.two_pow_trunc_leafCount_le_subtreeCount {T : ORTree V} (hT : T.IsLFORITree)
    {h : ℕ} (hh : 1 ≤ h) : 2 ^ (T.trunc h).leafCount ≤ (T.trunc h).subtreeCount := by
  classical
  have := (hT.1.finite_levelSet h).to_subtype; have := hT.1.finite_level_le h
  let buildSet (S : T.levelSet h → Bool) : Set {v : V // T.level v ≤ h} :=
    {x | T.level x.1 ≤ h - 1 ∨ ∃ u : T.levelSet h, S u = true ∧ x.1 = u.1}
  let φ : (T.levelSet h → Bool) → (T.trunc h).rootedSubtrees := fun S ↦
    (T.trunc h).rootedSubtreesEquiv.symm ⟨buildSet S, Or.inl (by simp), fun x hx y hyx ↦ by
      have hyx' := (T.trunc_isAncestor_iff h).mp hyx
      rcases hx with hl | ⟨u, hSu, hxu⟩
      · exact Or.inl ((T.level_le_of_isAncestor hyx').trans hl)
      · exact if hyu : y.1 = u.1 then Or.inr ⟨u, hSu, hyu⟩ else Or.inl (by
          have := (T.level_lt_of_isAncestor_ne (hxu ▸ hyx') hyu).trans_eq u.2; omega)⟩
  have hφ_inj : Function.Injective φ := fun S₁ S₂ heq ↦ funext fun u ↦ by
    have hset : buildSet S₁ = buildSet S₂ :=
      congrArg Subtype.val ((T.trunc h).rootedSubtreesEquiv.symm.injective heq)
    have hmem (S : T.levelSet h → Bool) :
        (⟨u.1, u.2.le⟩ : {v : V // T.level v ≤ h}) ∈ buildSet S ↔ S u = true :=
      ⟨fun hm ↦ hm.elim
        (fun hl ↦ by change T.level u.1 ≤ h - 1 at hl; have : T.level u.1 = h := u.2; omega)
        (fun ⟨u', hSu', hu'⟩ ↦ (Subtype.ext hu'.symm : u' = u) ▸ hSu'),
        fun hSu ↦ Or.inr ⟨u, hSu, rfl⟩⟩
    exact Bool.eq_iff_iff.mpr ((hmem S₁).symm.trans (hset ▸ hmem S₂))
  let _ := Fintype.ofFinite (T.levelSet h); let _ := Fintype.ofFinite (T.trunc h).rootedSubtrees
  rw [hT.trunc_leafCount_eq h, subtreeCount_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  simpa [Fintype.card_fun, Fintype.card_bool] using Fintype.card_le_of_injective φ hφ_inj
private theorem card_level_le_succ {T : ORTree V} (hT : T.IsLFORTree) (h : ℕ) :
    Nat.card {v : V // T.level v ≤ h + 1} =
      Nat.card {v : V // T.level v ≤ h} + Nat.card (T.levelSet (h + 1)) := by
  classical
  have := hT.finite_level_le h; have := (hT.finite_levelSet (h + 1)).to_subtype
  have := hT.finite_level_le (h + 1); let _ := Fintype.ofFinite {v : V // T.level v ≤ h}
  let _ := Fintype.ofFinite (T.levelSet (h + 1))
  let _ := Fintype.ofFinite {v : V // T.level v ≤ h + 1}
  let e : {v : V // T.level v ≤ h} ⊕ T.levelSet (h + 1) ≃ {v : V // T.level v ≤ h + 1} :=
    ⟨Sum.elim (fun x ↦ ⟨x.1, Nat.le_succ_of_le x.2⟩) (fun x ↦ ⟨x.1, x.2.le⟩),
     fun y ↦ if hy : T.level y.1 ≤ h then Sum.inl ⟨y.1, hy⟩
       else Sum.inr ⟨y.1, by have := y.2; rw [mem_levelSet_iff]; omega⟩,
     fun | .inl x => by simp [x.2]
         | .inr x => by simp [show ¬ T.level x.1 ≤ h by rw [T.mem_levelSet_iff.mp x.2]; omega],
     fun y ↦ by by_cases hy : T.level y.1 ≤ h <;> simp [hy]⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_congr e, Fintype.card_sum]
/-- For any LFOR-`i`-tree `T` and height `h : ℕ`, the number of vertices of `T.trunc h` satisfies
`Nat.card {v : V // T.level v ≤ h} ≤ (h + 1) * (T.trunc h).leafCount`. -/
theorem IsLFORITree.card_level_le_le_mul_trunc_leafCount {T : ORTree V} (hT : T.IsLFORITree) :
    ∀ h : ℕ, Nat.card {v : V // T.level v ≤ h} ≤ (h + 1) * (T.trunc h).leafCount
  | 0 => by
    let _ : Unique {v : V // T.level v ≤ 0} :=
      ⟨⟨⟨T.root, by simp⟩⟩, fun x ↦
        Subtype.ext (T.level_eq_zero_iff.mp (Nat.eq_zero_of_le_zero x.2))⟩
    rw [Nat.card_unique, T.trunc_zero_leafCount]
  | h + 1 => by
    rw [card_level_le_succ hT.1 h, ← hT.trunc_leafCount_eq (h + 1)]
    have ih := hT.card_level_le_le_mul_trunc_leafCount h
    linarith [Nat.mul_le_mul_left (h + 1) (hT.monotone_trunc_leafCount (Nat.le_succ h))]
/-- If an LFOR-`i`-tree `T` has infinite poset width `T.width = ⊤`, then for every real polynomial
`Q`, `(T.trunc h).subtreeCount` is not eventually bounded above by `Q` evaluated at the vertex
count `Nat.card {v : V // T.level v ≤ h}` of `T.trunc h`. -/
theorem IsLFORITree.not_eventually_subtreeCount_le_polynomial_card_of_width_eq_top {T : ORTree V}
    (hT : T.IsLFORITree) (hw : T.width = ⊤) (Q : Polynomial ℝ) :
    ¬ (∀ᶠ h : ℕ in Filter.atTop,
      ((T.trunc h).subtreeCount : ℝ) ≤ Q.eval (Nat.card {v : V // T.level v ≤ h} : ℝ)) := by
  intro hev; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let d : ℕ := Q.natDegree; let C : ℝ := 1 + ∑ i ∈ Finset.range (d + 1), |Q.coeff i|
  have hC_pos : 0 < C := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (d + 1)) ↦ abs_nonneg (Q.coeff i)]
  have hQ_sq {M : ℕ} {x : ℝ} (hx1 : 1 ≤ x) (hxM : x ≤ (M : ℝ) ^ 2) :
      Q.eval x ≤ C * (M : ℝ) ^ (2 * d) := by
    have hsum : Q.eval x ≤ (∑ i ∈ Finset.range (d + 1), |Q.coeff i|) * x ^ d := by
      rw [Q.eval_eq_sum_range, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hpow := pow_le_pow_right₀ hx1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) i)).trans
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
    have hxd : x ^ d ≤ ((M : ℝ) ^ 2) ^ d := pow_le_pow_left₀ (by linarith) hxM d
    rw [← pow_mul] at hxd; have : 0 ≤ x ^ d := pow_nonneg (by linarith) d; nlinarith
  obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atTop.mp
    (hT.asympLeafCount_eq_top_iff.mp (hT.width_eq_asympLeafCount ▸ hw)) (2 * d + 1)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * d) one_lt_two).eventually
      (gt_mem_nhds (inv_pos.mpr hC_pos)))
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C * 2 ^ (2 * d))
  let h : ℕ := 2 * max m₀ (max N (max k (max L₀ 1))) + 1
  let n_h : ℕ := Nat.card {v : V // T.level v ≤ h}
  have := hT.1.finite_level_le h; have : Nonempty {v : V // T.level v ≤ h} := ⟨⟨T.root, by simp⟩⟩
  have hn1 : (1 : ℝ) ≤ (n_h : ℝ) := by exact_mod_cast Nat.succ_le_of_lt Nat.card_pos
  have hn_le := hT.card_level_le_le_mul_trunc_leafCount h
  rcases le_or_gt ((T.trunc h).leafCount) (h + 1) with hlam_le | hlam_gt
  · have hQb := hQ_sq hn1 (by exact_mod_cast (show n_h ≤ (h + 1) ^ 2 by
      rw [sq]; exact hn_le.trans (Nat.mul_le_mul_left _ hlam_le)))
    let a : ℝ := ((h - k + 1 : ℕ) : ℝ); have ha_pos : 0 < a ^ (2 * d) := pow_pos (by positivity) _
    have hpow_nat := (Nat.pow_le_pow_right (by omega) (hk k le_rfl)).trans
      (hT.pow_trunc_leafCount_le_subtreeCount (by omega : k ≤ h))
    have hlow : a * a ^ (2 * d) ≤ ((T.trunc h).subtreeCount : ℝ) := by
      have hc : (((h - k + 1) ^ (2 * d + 1) : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hpow_nat
      simpa [a, pow_succ'] using hc
    have h2_le : ((h + 1 : ℕ) : ℝ) ≤ 2 * a := by
      dsimp only [a]; exact_mod_cast (by omega : h + 1 ≤ 2 * (h - k + 1))
    have hhigh : Q.eval (n_h : ℝ) < a * a ^ (2 * d) := calc
      Q.eval (n_h : ℝ) ≤ C * (2 * a) ^ (2 * d) := hQb.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h2_le _) hC_pos.le)
      _ = (C * 2 ^ (2 * d)) * a ^ (2 * d) := by rw [mul_pow]; ring
      _ < (m₀ : ℝ) * a ^ (2 * d) := mul_lt_mul_of_pos_right hm₀ ha_pos
      _ ≤ a * a ^ (2 * d) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ha_pos.le
    exact not_lt_of_ge (hlow.trans (hN h (by omega))) hhigh
  · let lam := (T.trunc h).leafCount
    have hQb := hQ_sq hn1 (by exact_mod_cast (show n_h ≤ lam ^ 2 by
      rw [sq]; exact hn_le.trans (Nat.mul_le_mul_right lam hlam_gt.le)))
    have h2 := mul_lt_mul_of_pos_left
      ((div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ lam)).mp (hL₀ lam (by omega))) hC_pos
    rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at h2
    have hlow : (2 : ℝ) ^ lam ≤ ((T.trunc h).subtreeCount : ℝ) := by
      exact_mod_cast hT.two_pow_trunc_leafCount_le_subtreeCount (by omega)
    exact not_lt_of_ge (hlow.trans (hN h (by omega))) (hQb.trans_lt h2)
/-- Exact linear growth of truncation vertex counts after leaf stabilization: if
`T.asympLeafCount = (w : ℕ∞)` and `(T.trunc N).leafCount = w`, then for every `h ≥ N`,
`Nat.card {v : V // T.level v ≤ h} = Nat.card {v : V // T.level v ≤ N} + w * (h - N)`. -/
theorem IsLFORITree.card_level_le_eq_add_mul_sub {T : ORTree V} (hT : T.IsLFORITree)
    {w N : ℕ} (hw : T.asympLeafCount = (w : ℕ∞)) (hN : (T.trunc N).leafCount = w) {h : ℕ}
    (hNh : N ≤ h) :
    Nat.card {v : V // T.level v ≤ h} = Nat.card {v : V // T.level v ≤ N} + w * (h - N) := by
  refine Nat.le_induction (by simp) (fun k hk ih ↦ ?_) h hNh
  rw [card_level_le_succ hT.1 k, ih, ← hT.trunc_leafCount_eq (k + 1),
    hT.trunc_leafCount_eq_of_ge hw hN (hk.trans (Nat.le_succ k)),
    show k + 1 - N = (k - N) + 1 by omega, Nat.mul_succ, Nat.add_assoc]
/-- If `T.asympLeafCount = (w : ℕ∞)` and `(T.trunc N).leafCount = w`, there exists a polynomial
`Q : Polynomial ℚ` of degree `w` and leading coefficient `1 / w ^ w` agreeing with
`(T.trunc h).subtreeCount` at `Nat.card {v : V // T.level v ≤ h}` for all `h ≥ N`. -/
theorem IsLFORITree.exists_polynomial_subtreeCount_card_of_trunc_leafCount_eq {T : ORTree V}
    (hT : T.IsLFORITree) {w N : ℕ} (hw : T.asympLeafCount = (w : ℕ∞))
    (hN : (T.trunc N).leafCount = w) :
    ∃ Q : Polynomial ℚ, Q.natDegree = w ∧ Q.leadingCoeff = 1 / ((w : ℚ) ^ w) ∧
      ∀ h ≥ N, ((T.trunc h).subtreeCount : ℚ) =
        Q.eval (Nat.card {v : V // T.level v ≤ h} : ℚ) := by
  have hw_ne : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr <|
    Nat.ne_of_gt (hT.one_le_and_eventually_eq_of_asympLeafCount_eq_coe hw).1
  obtain ⟨P, hP_mon, hP_deg, hP_eval⟩ :=
    hT.exists_monic_polynomial_subtreeCount_of_trunc_leafCount_eq hw hN
  let Pℚ := P.map (Int.castRingHom ℚ); have hPℚ_mon : Pℚ.Monic := hP_mon.map (Int.castRingHom ℚ)
  have hPℚ_deg : Pℚ.natDegree = w := (hP_mon.natDegree_map (Int.castRingHom ℚ)).trans hP_deg
  let L : Polynomial ℚ := C (1 / (w : ℚ)) * X +
    C ((N : ℚ) - (Nat.card {v : V // T.level v ≤ N} : ℚ) / (w : ℚ))
  have hL_deg : L.natDegree = 1 := by
    dsimp only [L]; rw [natDegree_add_C, natDegree_C_mul_X _ (one_div_ne_zero hw_ne)]
  refine ⟨Pℚ.comp L, by rw [natDegree_comp, hPℚ_deg, hL_deg, mul_one], ?_, fun h hNh ↦ ?_⟩
  · rw [leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero), hPℚ_mon.leadingCoeff, one_mul,
      show L.leadingCoeff = 1 / (w : ℚ) by rw [leadingCoeff, hL_deg]; simp [L], hPℚ_deg,
      one_div_pow]
  · have hL_eval : L.eval (Nat.card {v : V // T.level v ≤ h} : ℚ) = (h : ℚ) := by
      rw [hT.card_level_le_eq_add_mul_sub hw hN hNh]
      simp only [L, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sub hNh]; field_simp [hw_ne]; ring
    rw [eval_comp, hL_eval, show Pℚ.eval (h : ℚ) = ((P.eval (h : ℤ) : ℤ) : ℚ) by simp [Pℚ],
      ← hP_eval h hNh]; norm_cast
/-- Four-way equivalence in terms of truncation vertex count
`n_h = Nat.card {v : V // T.level v ≤ h}` between `T.width ≠ ⊤`, polynomial upper bounds on
`(T.trunc h).subtreeCount` in `n_h`, eventual real polynomiality in `n_h`, and eventual rational
polynomiality of degree `w = T.width` and leading coefficient `1 / w ^ w`. -/
theorem IsLFORITree.width_ne_top_card_polynomial_tfae {T : ORTree V} (hT : T.IsLFORITree) :
    List.TFAE [T.width ≠ ⊤,
      ∃ Q : Polynomial ℝ, ∀ᶠ h : ℕ in Filter.atTop,
        ((T.trunc h).subtreeCount : ℝ) ≤ Q.eval (Nat.card {v : V // T.level v ≤ h} : ℝ),
      ∃ (Q : Polynomial ℝ) (N : ℕ), ∀ h ≥ N,
        ((T.trunc h).subtreeCount : ℝ) = Q.eval (Nat.card {v : V // T.level v ≤ h} : ℝ),
      ∃ (Q : Polynomial ℚ) (N : ℕ), (Q.natDegree : ℕ∞) = T.width ∧
        Q.leadingCoeff = 1 / ((T.width.toNat : ℚ) ^ T.width.toNat) ∧
        ∀ h ≥ N, ((T.trunc h).subtreeCount : ℚ) =
          Q.eval (Nat.card {v : V // T.level v ≤ h} : ℚ)] := by
  tfae_have 1 → 4 := fun hw ↦ by
    have hw_eq : (T.width.toNat : ℕ∞) = T.width := ENat.natCast_toNat hw
    have hm := hT.width_eq_asympLeafCount.symm.trans hw_eq.symm
    obtain ⟨N, hN⟩ := hT.exists_trunc_leafCount_eq hm
    obtain ⟨Q, hdeg, hlead, heval⟩ :=
      hT.exists_polynomial_subtreeCount_card_of_trunc_leafCount_eq hm hN
    exact ⟨Q, N, hdeg ▸ hw_eq, hlead, heval⟩
  tfae_have 4 → 3 := fun ⟨Q, N, _, _, heval⟩ ↦
    ⟨Q.map (Rat.castHom ℝ), N, fun h hNh ↦ by
      let n_h := Nat.card {v : V // T.level v ≤ h}
      have heq : ((T.trunc h).subtreeCount : ℝ) = ((Q.eval (n_h : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast heval h hNh
      exact heq.trans (by simp : (Q.map (Rat.castHom ℝ)).eval (n_h : ℝ) = _).symm⟩
  tfae_have 3 → 2 := fun ⟨Q, N, hQ⟩ ↦
    ⟨Q, Filter.eventually_atTop.mpr ⟨N, fun h hNh ↦ (hQ h hNh).le⟩⟩
  tfae_have 2 → 1 := fun ⟨Q, hev⟩ hw ↦
    hT.not_eventually_subtreeCount_le_polynomial_card_of_width_eq_top hw Q hev
  tfae_finish
/-- An LFOR-`i`-tree `T` has finite poset width iff `(T.trunc h).subtreeCount` eventually equals a
rational polynomial of degree `w = T.width` and leading coefficient `1 / w ^ w` in the vertex
count `Nat.card {v : V // T.level v ≤ h}`. -/
theorem IsLFORITree.width_ne_top_iff_exists_polynomial_subtreeCount_card {T : ORTree V}
    (hT : T.IsLFORITree) : T.width ≠ ⊤ ↔ ∃ (Q : Polynomial ℚ) (N : ℕ),
      (Q.natDegree : ℕ∞) = T.width ∧
        Q.leadingCoeff = 1 / ((T.width.toNat : ℚ) ^ T.width.toNat) ∧
        ∀ h ≥ N, ((T.trunc h).subtreeCount : ℚ) =
          Q.eval (Nat.card {v : V // T.level v ≤ h} : ℚ) :=
  hT.width_ne_top_card_polynomial_tfae.out 1 4
/-- An LFOR-`i`-tree `T` has finite poset width iff `(T.trunc h).subtreeCount` is eventually
bounded above by a real polynomial in `Nat.card {v : V // T.level v ≤ h}`. -/
theorem IsLFORITree.width_ne_top_iff_eventually_subtreeCount_le_polynomial_card {T : ORTree V}
    (hT : T.IsLFORITree) : T.width ≠ ⊤ ↔ ∃ Q : Polynomial ℝ, ∀ᶠ h : ℕ in Filter.atTop,
      ((T.trunc h).subtreeCount : ℝ) ≤ Q.eval (Nat.card {v : V // T.level v ≤ h} : ℝ) :=
  hT.width_ne_top_card_polynomial_tfae.out 1 2

end PolyInVertexCount

/-! ### Tight Polynomial Bounds and Asymptotic Equivalence at Finite Width -/

section AsymptoticPolyBounds
variable {V : Type*}

/-- When `T.asympLeafCount = (m : ℕ∞)` and `(T.trunc N).leafCount = m`, for every `k ≥ N` and
`h ≥ k`, `(h - k + 1) ^ m ≤ (T.trunc h).subtreeCount ≤ (h + 1) ^ m`. -/
theorem IsLFORITree.pow_le_subtreeCount_and_le_pow_of_asympLeafCount_eq_coe {T : ORTree V}
    (hT : T.IsLFORITree) {m N k h : ℕ} (hm : T.asympLeafCount = (m : ℕ∞))
    (hN : (T.trunc N).leafCount = m) (hNk : N ≤ k) (hkh : k ≤ h) :
    (h - k + 1) ^ m ≤ (T.trunc h).subtreeCount ∧ (T.trunc h).subtreeCount ≤ (h + 1) ^ m := by
  simpa [hT.trunc_leafCount_eq_of_ge hm hN hNk,
    hT.trunc_leafCount_eq_of_ge hm hN (hNk.trans hkh)] using hT.easy_subtreeCount_bounds hkh
/-- When `T.asympLeafCount = (m : ℕ∞)` on an LFOR-`i`-tree `T`, the ratio
`((T.trunc h).subtreeCount : ℝ) / (h : ℝ) ^ m` converges to `1` as `h → ∞`. -/
theorem IsLFORITree.tendsto_subtreeCount_div_pow {T : ORTree V} (hT : T.IsLFORITree) {m : ℕ}
    (hm : T.asympLeafCount = (m : ℕ∞)) :
    Filter.Tendsto (fun h : ℕ ↦ ((T.trunc h).subtreeCount : ℝ) / ((h : ℝ) ^ m))
      Filter.atTop (nhds 1) := by
  obtain ⟨N, hN⟩ := hT.exists_trunc_leafCount_eq hm
  have hinv : Filter.Tendsto (fun h : ℕ ↦ (h : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow_lim : Filter.Tendsto (fun h : ℕ ↦ (1 - ((N : ℝ) - 1) * (h : ℝ)⁻¹) ^ m)
      Filter.atTop (nhds 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul ((N : ℝ) - 1))).pow m)
  have hhigh_lim : Filter.Tendsto (fun h : ℕ ↦ (1 + (h : ℝ)⁻¹) ^ m) Filter.atTop (nhds 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow m)
  have hbd : ∀ᶠ h : ℕ in Filter.atTop,
      (1 - ((N : ℝ) - 1) * (h : ℝ)⁻¹) ^ m ≤ ((T.trunc h).subtreeCount : ℝ) / ((h : ℝ) ^ m) ∧
        ((T.trunc h).subtreeCount : ℝ) / ((h : ℝ) ^ m) ≤ (1 + (h : ℝ)⁻¹) ^ m :=
    Filter.eventually_atTop.mpr ⟨max N 1, fun h hh ↦ by
      have hNh : N ≤ h := (le_max_left N 1).trans hh
      have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [le_max_right N 1])
      obtain ⟨hb₁, hb₂⟩ :=
        hT.pow_le_subtreeCount_and_le_pow_of_asympLeafCount_eq_coe hm hN le_rfl hNh
      have hp : 0 ≤ (h : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg h) m
      refine ⟨?_, ?_⟩
      · rw [show (1 - ((N : ℝ) - 1) * (h : ℝ)⁻¹) ^ m =
            (((h - N + 1 : ℕ) : ℝ) ^ m) / (h : ℝ) ^ m by
          rw [← div_pow, Nat.cast_add, Nat.cast_sub hNh, Nat.cast_one]; congr 1
          field_simp [hh_ne]; ring]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hb₁) hp
      · rw [show (1 + (h : ℝ)⁻¹) ^ m = (((h + 1 : ℕ) : ℝ) ^ m) / (h : ℝ) ^ m by
          rw [← div_pow, Nat.cast_add, Nat.cast_one]; congr 1; field_simp [hh_ne]]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hb₂) hp⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
/-- When `T.asympLeafCount = (m : ℕ∞)` on an LFOR-`i`-tree `T`, `(T.trunc h).subtreeCount` is
asymptotically equivalent to `h ^ m` as `h → ∞`. -/
theorem IsLFORITree.isEquivalent_subtreeCount_pow {T : ORTree V} (hT : T.IsLFORITree) {m : ℕ}
    (hm : T.asympLeafCount = (m : ℕ∞)) :
    (fun h : ℕ ↦ ((T.trunc h).subtreeCount : ℝ)) ~[Filter.atTop] (fun h : ℕ ↦ (h : ℝ) ^ m) :=
  isEquivalent_of_tendsto_one (hT.tendsto_subtreeCount_div_pow hm)

end AsymptoticPolyBounds

/-! ### Logarithmic Subtree Exponents and Uniform Power-Step Monotonicity -/

section UniformAndLogExp

private theorem rpow_log_div_log {y s : ℝ} (hy : 1 < y) (hs : 0 < s) :
    y ^ (Real.log s / Real.log y) = s := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hy), mul_div_cancel₀ _ (Real.log_pos hy).ne',
    Real.exp_log hs]
private theorem rpow_eq_rpow_iff_of_one_lt {b x y : ℝ} (hb : 1 < b) : b ^ x = b ^ y ↔ x = y :=
  ⟨fun h ↦ le_antisymm ((Real.rpow_le_rpow_left_iff hb).mp h.le)
    ((Real.rpow_le_rpow_left_iff hb).mp h.ge), fun h ↦ h ▸ rfl⟩
/-- Logarithmic subtree exponent $\ell(h) = \ln(s(T_h)) / \ln(h + 1)$ of an ordered rooted tree
`T` at height `h`. -/
noncomputable def subtreeLogExp {V : Type*} (T : ORTree V) (h : ℕ) : ℝ :=
  Real.log ((T.trunc h).subtreeCount : ℝ) / Real.log ((h + 1 : ℕ) : ℝ)
/-- Definitional unfolding of `ORTree.subtreeLogExp`. -/
theorem subtreeLogExp_def {V : Type*} (T : ORTree V) (h : ℕ) :
    T.subtreeLogExp h = Real.log ((T.trunc h).subtreeCount : ℝ) / Real.log ((h + 1 : ℕ) : ℝ) := by
  rfl
/-- For `h ≥ 1` with `Finite {v : V // T.level v ≤ h}`, `((h + 1 : ℕ) : ℝ) ^ T.subtreeLogExp h`
recovers `(T.trunc h).subtreeCount`. -/
theorem rpow_subtreeLogExp {V : Type*} (T : ORTree V) {h : ℕ} [Finite {v : V // T.level v ≤ h}]
    (hh : 1 ≤ h) : ((h + 1 : ℕ) : ℝ) ^ T.subtreeLogExp h = ((T.trunc h).subtreeCount : ℝ) :=
  rpow_log_div_log (by exact_mod_cast (by omega : 1 < h + 1))
    (Nat.cast_pos.mpr (T.trunc h).subtreeCount_pos)
/-- Uniqueness characterization of `ORTree.subtreeLogExp` for `h ≥ 1`: when
`Finite {v : V // T.level v ≤ h}`, `((h + 1 : ℕ) : ℝ) ^ x = (T.trunc h).subtreeCount` holds iff
`x = T.subtreeLogExp h`. -/
theorem rpow_eq_trunc_subtreeCount_iff {V : Type*} (T : ORTree V) {h : ℕ}
    [Finite {v : V // T.level v ≤ h}] (hh : 1 ≤ h) {x : ℝ} :
    ((h + 1 : ℕ) : ℝ) ^ x = ((T.trunc h).subtreeCount : ℝ) ↔ x = T.subtreeLogExp h := by
  rw [← T.rpow_subtreeLogExp hh]
  exact rpow_eq_rpow_iff_of_one_lt (by exact_mod_cast (by omega : 1 < h + 1))
/-- On an LFOR-`i`-tree `T`, for `h ≥ 1`, `((h + 1 : ℕ) : ℝ) ^ x = (T.trunc h).subtreeCount` iff
`x = T.subtreeLogExp h`. -/
theorem IsLFORITree.rpow_eq_trunc_subtreeCount_iff {V : Type*} {T : ORTree V} (hT : T.IsLFORITree)
    {h : ℕ} (hh : 1 ≤ h) {x : ℝ} :
    ((h + 1 : ℕ) : ℝ) ^ x = ((T.trunc h).subtreeCount : ℝ) ↔ x = T.subtreeLogExp h :=
  have := hT.1.finite_level_le h; T.rpow_eq_trunc_subtreeCount_iff hh
private theorem one_le_subtreeLogExp {V : Type*} {T : ORTree V} (hT : T.IsLFORITree) {h : ℕ}
    (hh : 1 ≤ h) : 1 ≤ T.subtreeLogExp h := by
  have := hT.1.finite_level_le h
  have hgt : 1 < ((h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < h + 1)
  refine (Real.rpow_le_rpow_left_iff hgt).mp ?_
  rw [Real.rpow_one, T.rpow_subtreeLogExp hh]
  exact Nat.cast_le.mpr (hT.add_one_le_trunc_subtreeCount h)
/-- Uniform real power-step inequality on an LFOR-`i`-tree `T`: for every `h ≥ 1` and `r : ℝ`,
if `((h + 1 : ℕ) : ℝ) ^ r ≤ ((T.trunc h).subtreeCount : ℝ)`, then
`((h + 2 : ℕ) : ℝ) ^ r ≤ ((T.trunc (h + 1)).subtreeCount : ℝ)`. -/
theorem IsLFORITree.rpow_le_subtreeCount_succ {V : Type*} {T : ORTree V} (hT : T.IsLFORITree)
    {h : ℕ} (hh : 1 ≤ h) {r : ℝ} (hr : ((h + 1 : ℕ) : ℝ) ^ r ≤ ((T.trunc h).subtreeCount : ℝ)) :
    ((h + 2 : ℕ) : ℝ) ^ r ≤ ((T.trunc (h + 1)).subtreeCount : ℝ) := by
  suffices hrec : ∀ (k : ℕ), 1 ≤ k → ∀ (W : Type _) (S : ORTree W), S.IsLFORITree → ∀ {r' : ℝ},
      ((k + 1 : ℕ) : ℝ) ^ r' ≤ ((S.trunc k).subtreeCount : ℝ) →
      ((k + 2 : ℕ) : ℝ) ^ r' ≤ ((S.trunc (k + 1)).subtreeCount : ℝ) from hrec h hh V T hT hr
  refine fun k hk ↦ Nat.le_induction ?_ (fun m hm ih W S hS {r'} hr' ↦ ?_) k hk
  · intro W S hS r' hr'; classical
    let _ := hS.1.locallyFinite; let F := S.isTree.childrenFinset S.root S.root
    have hs1 : (S.trunc 1).subtreeCount = 2 ^ F.card := by
      simpa [F, trunc_zero_subtreeCount] using S.trunc_succ_subtreeCount_eq_prod_childrenFinset 0
    have hr_le : r' ≤ (F.card : ℝ) := (Real.rpow_le_rpow_left_iff (x := 2) one_lt_two).mp <| by
      rw [Real.rpow_natCast]
      exact (by simpa using hr' : (2 : ℝ) ^ r' ≤ _).trans_eq (by exact_mod_cast hs1)
    have hs2 : 3 ^ F.card ≤ (S.trunc 2).subtreeCount := by
      rw [S.trunc_succ_subtreeCount_eq_prod_childrenFinset 1, ← Finset.prod_const]
      exact Finset.prod_le_prod fun c _ ↦ by
        have := (hS.sectorTree c).add_one_le_trunc_subtreeCount 1; omega
    exact ((Real.rpow_le_rpow_left_iff (x := 3) (by norm_num)).mpr hr_le).trans
      ((Real.rpow_natCast 3 F.card).trans_le (by exact_mod_cast hs2))
  · classical
    let _ := hS.1.locallyFinite; let F := S.isTree.childrenFinset S.root S.root
    let y : ℝ := ((m + 2 : ℕ) : ℝ)
    have hy_gt : 1 < y := by dsimp only [y]; exact_mod_cast (by omega : 1 < m + 2)
    have hy1_gt : 1 < ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 3)
    let αc (c : W) : ℝ :=
      Real.log (1 + (((S.sectorTree c).trunc m).subtreeCount : ℝ)) / Real.log y
    have hy_αc (c : W) : y ^ αc c = 1 + (((S.sectorTree c).trunc m).subtreeCount : ℝ) :=
      rpow_log_div_log hy_gt (by positivity)
    have hstep_c (c : W) (_ : c ∈ F) :
        ((m + 3 : ℕ) : ℝ) ^ αc c ≤ 1 + (((S.sectorTree c).trunc (m + 1)).subtreeCount : ℝ) := by
      have := (hS.sectorTree c).1.finite_level_le m
      let β := (S.sectorTree c).subtreeLogExp m
      have hβ1 : 1 ≤ β := one_le_subtreeLogExp (hS.sectorTree c) hm
      have hm_β : ((m + 1 : ℕ) : ℝ) ^ β = (((S.sectorTree c).trunc m).subtreeCount : ℝ) :=
        (S.sectorTree c).rpow_subtreeLogExp hm
      have hm_step := ih _ (S.sectorTree c) (hS.sectorTree c) hm_β.le
      have hy_eq : (1 : ℝ) + ((m + 1 : ℕ) : ℝ) = y := by
        dsimp only [y]; exact_mod_cast (by omega : 1 + (m + 1) = m + 2)
      have hstep := add_add_one_rpow_le_add_add_one_rpow zero_lt_one hβ1
        (by exact_mod_cast (by omega : 1 ≤ m + 1) : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        (by rw [hy_eq, hy_αc, hm_β])
      have hm3_eq : (1 : ℝ) + (((m + 1 : ℕ) : ℝ) + 1) = ((m + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 + (m + 1 + 1) = m + 3)
      have hm2_eq : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hm3_eq, hm2_eq] at hstep; linarith
    have hs_m1 : ((S.trunc (m + 1)).subtreeCount : ℝ) = y ^ (∑ c ∈ F, αc c) := by
      rw [S.trunc_succ_subtreeCount_eq_prod_childrenFinset m,
        Real.rpow_sum_of_pos (zero_lt_one.trans hy_gt), Nat.cast_prod]
      exact Finset.prod_congr rfl fun c _ ↦ by push_cast; exact (hy_αc c).symm
    have hr_sum : r' ≤ ∑ c ∈ F, αc c :=
      (Real.rpow_le_rpow_left_iff hy_gt).mp (hr'.trans_eq hs_m1)
    calc ((m + 1 + 2 : ℕ) : ℝ) ^ r' = ((m + 3 : ℕ) : ℝ) ^ r' := rfl
      _ ≤ ((m + 3 : ℕ) : ℝ) ^ (∑ c ∈ F, αc c) := (Real.rpow_le_rpow_left_iff hy1_gt).mpr hr_sum
      _ = ∏ c ∈ F, ((m + 3 : ℕ) : ℝ) ^ αc c := Real.rpow_sum_of_pos (zero_lt_one.trans hy1_gt) _ _
      _ ≤ ∏ c ∈ F, (1 + (((S.sectorTree c).trunc (m + 1)).subtreeCount : ℝ)) := by
          gcongr with c hc; exact hstep_c c hc
      _ = ((S.trunc (m + 2)).subtreeCount : ℝ) := by
          rw [S.trunc_succ_subtreeCount_eq_prod_childrenFinset (m + 1), Nat.cast_prod]
          push_cast; rfl
/-- Natural-exponent power-step inequality on an LFOR-`i`-tree `T`: for `h ≥ 1` and `k : ℕ`, if
`(h + 1) ^ k ≤ (T.trunc h).subtreeCount`, then `(h + 2) ^ k ≤ (T.trunc (h + 1)).subtreeCount`. -/
theorem IsLFORITree.pow_le_subtreeCount_succ {V : Type*} {T : ORTree V} (hT : T.IsLFORITree)
    {h : ℕ} (hh : 1 ≤ h) {k : ℕ} (hk : (h + 1) ^ k ≤ (T.trunc h).subtreeCount) :
    (h + 2) ^ k ≤ (T.trunc (h + 1)).subtreeCount := by
  have hr : ((h + 1 : ℕ) : ℝ) ^ (k : ℝ) ≤ ((T.trunc h).subtreeCount : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hk
  have hstep := hT.rpow_le_subtreeCount_succ hh hr; rw [Real.rpow_natCast] at hstep
  exact_mod_cast hstep
/-- On any LFOR-`i`-tree `T`, `T.subtreeLogExp h ≤ (T.trunc h).leafCount` for all `h : ℕ`. -/
theorem IsLFORITree.subtreeLogExp_le_trunc_leafCount {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) : ∀ h : ℕ, T.subtreeLogExp h ≤ ((T.trunc h).leafCount : ℝ)
  | 0 => by simp [subtreeLogExp_def]
  | h + 1 => by
    have := hT.1.finite_level_le (h + 1)
    have hgt : 1 < ((h + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < h + 1 + 1)
    refine (Real.rpow_le_rpow_left_iff hgt).mp ?_
    rw [T.rpow_subtreeLogExp (Nat.succ_pos h), Real.rpow_natCast]
    exact_mod_cast hT.subtreeCount_le_pow_trunc_leafCount (h + 1)
/-- On any LFOR-`i`-tree `T`, `T.subtreeLogExp` is monotone on `{h : ℕ | 1 ≤ h}`. -/
theorem IsLFORITree.monotoneOn_subtreeLogExp {V : Type*} {T : ORTree V} (hT : T.IsLFORITree) :
    MonotoneOn T.subtreeLogExp (Set.Ici 1) := by
  intro a ha b _ hab; refine Nat.le_induction le_rfl (fun k hk ih ↦ ih.trans ?_) b hab
  have hk1 : 1 ≤ k := (Set.mem_Ici.mp ha).trans hk
  have := hT.1.finite_level_le k; have := hT.1.finite_level_le (k + 1)
  have hgt : 1 < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
  refine (Real.rpow_le_rpow_left_iff hgt).mp ?_
  rw [T.rpow_subtreeLogExp (Nat.succ_pos k)]
  exact hT.rpow_le_subtreeCount_succ hk1 (T.rpow_subtreeLogExp hk1).le
/-- On an LFOR-`i`-tree `T` of infinite poset width `T.width = ⊤`, `T.subtreeLogExp h → ∞` as
`h → ∞`. -/
theorem IsLFORITree.tendsto_subtreeLogExp_atTop_of_width_eq_top {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) (hw : T.width = ⊤) :
    Filter.Tendsto T.subtreeLogExp Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge B; let P : Polynomial ℝ := (X + 1) ^ k
  obtain ⟨h₀, hh₀_ge, hh₀_gt⟩ := Filter.frequently_atTop.mp (Filter.not_eventually.mp
    (hT.not_eventually_subtreeCount_le_polynomial_of_width_eq_top hw P)) 1
  have := hT.1.finite_level_le h₀
  have hh₀_eval : P.eval (h₀ : ℝ) = ((h₀ + 1 : ℕ) : ℝ) ^ (k : ℝ) := by simp [P, Real.rpow_natCast]
  have hgt_rpow : ((h₀ + 1 : ℕ) : ℝ) ^ (k : ℝ) < ((h₀ + 1 : ℕ) : ℝ) ^ T.subtreeLogExp h₀ := by
    rw [T.rpow_subtreeLogExp hh₀_ge, ← hh₀_eval]; exact lt_of_not_ge hh₀_gt
  have hgt_base : 1 < ((h₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < h₀ + 1)
  have hk_lt : (k : ℝ) < T.subtreeLogExp h₀ :=
    lt_of_not_ge fun hle ↦ not_le_of_gt hgt_rpow ((Real.rpow_le_rpow_left_iff hgt_base).mpr hle)
  exact ⟨h₀, fun h hh ↦ hk.trans <| hk_lt.le.trans <|
    hT.monotoneOn_subtreeLogExp hh₀_ge (hh₀_ge.trans hh) hh⟩
/-- Combined growth properties of `ORTree.subtreeLogExp` on an LFOR-`i`-tree `T` of infinite width
`T.width = ⊤`: leaf-count upper bound, monotonicity on `Set.Ici 1`, and divergence to `+∞`. -/
theorem IsLFORITree.subtreeLogExp_properties {V : Type*} {T : ORTree V} (hT : T.IsLFORITree)
    (hw : T.width = ⊤) :
    (∀ h : ℕ, T.subtreeLogExp h ≤ ((T.trunc h).leafCount : ℝ)) ∧
      MonotoneOn T.subtreeLogExp (Set.Ici 1) ∧
      Filter.Tendsto T.subtreeLogExp Filter.atTop Filter.atTop :=
  ⟨hT.subtreeLogExp_le_trunc_leafCount, hT.monotoneOn_subtreeLogExp,
    hT.tendsto_subtreeLogExp_atTop_of_width_eq_top hw⟩
/-- For any LFOR-`i`-tree `T` of infinite width `T.width = ⊤` and any exponent function
`ℓ : ℕ → ℝ` satisfying `((T.trunc h).subtreeCount : ℝ) = ((h + 1 : ℕ) : ℝ) ^ ℓ h` for all `h ≥ 1`:
(i) `ℓ h ≤ (T.trunc h).leafCount` for all `h ≥ 1`, (ii) `ℓ` is monotone on `Set.Ici 1`, and
(iii) `ℓ h → ∞` as `h → ∞`. -/
theorem IsLFORITree.subtreeCount_rpow_exponent_properties {V : Type*} {T : ORTree V}
    (hT : T.IsLFORITree) (hw : T.width = ⊤) {ℓ : ℕ → ℝ}
    (hℓ : ∀ h ≥ 1, ((T.trunc h).subtreeCount : ℝ) = ((h + 1 : ℕ) : ℝ) ^ ℓ h) :
    (∀ h ≥ 1, ℓ h ≤ ((T.trunc h).leafCount : ℝ)) ∧
      MonotoneOn ℓ (Set.Ici 1) ∧ Filter.Tendsto ℓ Filter.atTop Filter.atTop := by
  have heq : ∀ {h : ℕ}, 1 ≤ h → ℓ h = T.subtreeLogExp h := fun {h} hh ↦
    (hT.rpow_eq_trunc_subtreeCount_iff hh).mp (hℓ h hh).symm
  refine ⟨fun h hh ↦ (heq hh).trans_le (hT.subtreeLogExp_le_trunc_leafCount h),
    fun a ha b hb hab ↦ ?_, (hT.tendsto_subtreeLogExp_atTop_of_width_eq_top hw).congr'
      (Filter.eventually_atTop.mpr ⟨1, fun _ hh ↦ (heq hh).symm⟩)⟩
  rw [heq ha, heq hb]; exact hT.monotoneOn_subtreeLogExp ha hb hab

end UniformAndLogExp
end ORTree
end Papers.arxiv_2312_11379
