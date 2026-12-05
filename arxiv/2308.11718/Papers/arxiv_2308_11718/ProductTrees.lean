module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dillon Snyder, "Products of $p$-Adic
   Valuation Trees", arXiv:2308.11718, https://arxiv.org/abs/2308.11718v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11718.PolynomialTrees
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic

/-!
# Sections 5 and 6: Products of Linear and Higher-Degree Polynomial Trees

This module formalizes the general theorems, lemmas, propositions, and corollaries of Sections 5
and 6 of Dillon Snyder, "Products of $p$-Adic Valuation Trees" (`arXiv:2308.11718v1`, `CC BY 4.0`),
in Lean under standard Lean axioms.

## Main declarations

- `linearProdSeq`, `linearProdPoly`, `polySeq_linearProdPoly`, `polySeqBranchRootEquiv`,
  `polySeq_finite_infiniteBranches_and_roots`, `polySeq_ncard_infiniteBranches`: linear products
  and finite branch–root equivalence in $\mathbb{Z}_p$.
- `linearProd_eq_erase_of_notMem_padicInt`, `linearProd_tree_eq_filter_padicInt`: pruning linear
  factors with roots outside $\mathbb{Z}_p$.
- `linearProd_node_status`, `linearProd_treeNodes_eq`, `const_mul_linearProd_node_status`,
  `linearProd_infiniteBranches_iff_padicIntRoots`, `linearProdBranchRootEquiv`,
  `linearProd_ncard_infiniteBranches`, `const_mul_linearProd_ncard_infiniteBranches`: exact tree
  and branch characterizations for arbitrary linear products and rational multiples thereof.
- `intPolyProd_isInfiniteBranch_of_root`, `intPolyProd_isNonTerminating_of_root`,
  `intPolyProd_isNonTerminating_of_forall_ne_zero`, `seqProd_isTerminatingNode_of_ancestors`,
  `intPolyProd_isTerminatingNode_of_ancestors`: persistence of roots and terminating ancestors in
  products of higher-degree polynomials.

## Source correspondence

- Lemma 5.1 (`Products_of_p-Adic_Valuation_Trees.tex`, lines 588–590):
  `linearProd_eq_erase_of_notMem_padicInt`, `linearProd_tree_eq_filter_padicInt`.
- Theorem 5.2 (`\label{many lin}`, lines 600–607): `linearProd_node_status`,
  `linearProd_treeNodes_eq`, `const_mul_linearProd_node_status`.
- Corollary 5.3 (lines 627–629): `linearProd_infiniteBranches_iff_padicIntRoots`,
  `linearProdBranchRootEquiv`, `linearProd_ncard_infiniteBranches`,
  `const_mul_linearProd_ncard_infiniteBranches`.
- Proposition 6.1 (lines 722–724): `intPolyProd_isInfiniteBranch_of_root`,
  `intPolyProd_isNonTerminating_of_root`, `intPolyProd_isNonTerminating_of_forall_ne_zero`.
- Proposition 6.2 (lines 740–742): `seqProd_isTerminatingNode_of_ancestors`,
  `intPolyProd_isTerminatingNode_of_ancestors`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2308_11718

section LinearProdDefs

/-! ### Finite products of linear integer polynomials and branch-root equivalence -/

/-- The sequence $n \mapsto \prod_{i : \mathrm{Fin}\,r} (a_i n + b_i)$ over $\mathbb{Q}$. -/
def linearProdSeq {r : ℕ} (a b : Fin r → ℤ) (n : ℕ) : ℚ :=
  ∏ i : Fin r, ((a i : ℚ) * (n : ℚ) + (b i : ℚ))

/-- Unfolding identity for `linearProdSeq`. -/
theorem linearProdSeq_def {r : ℕ} (a b : Fin r → ℤ) (n : ℕ) :
    linearProdSeq a b n = ∏ i : Fin r, ((a i : ℚ) * (n : ℚ) + (b i : ℚ)) := rfl

/-- Evaluation of `linearProdSeq`. -/
@[simp, grind =]
theorem linearProdSeq_apply {r : ℕ} (a b : Fin r → ℤ) (n : ℕ) :
    linearProdSeq a b n = ∏ i : Fin r, ((a i : ℚ) * (n : ℚ) + (b i : ℚ)) := rfl

/-- The polynomial $\prod_{i : \mathrm{Fin}\,r} (a_i X + b_i) \in \mathbb{Q}[X]$. -/
noncomputable def linearProdPoly {r : ℕ} (a b : Fin r → ℤ) : ℚ[X] :=
  ∏ i : Fin r, (Polynomial.C (a i : ℚ) * Polynomial.X + Polynomial.C (b i : ℚ))

/-- Unfolding identity for `linearProdPoly`. -/
theorem linearProdPoly_def {r : ℕ} (a b : Fin r → ℤ) :
    linearProdPoly a b =
      ∏ i : Fin r, (Polynomial.C (a i : ℚ) * Polynomial.X + Polynomial.C (b i : ℚ)) := rfl

/-- The polynomial sequence of `linearProdPoly a b` is `linearProdSeq a b`. -/
@[simp, grind =]
theorem polySeq_linearProdPoly {r : ℕ} (a b : Fin r → ℤ) :
    polySeq (linearProdPoly a b) = linearProdSeq a b := by
  ext n; rw [polySeq_apply, linearProdPoly_def, linearProdSeq_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- When all leading coefficients $a_i$ are nonzero, `linearProdPoly a b` is nonzero. -/
theorem linearProdPoly_ne_zero {r : ℕ} {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) :
    linearProdPoly a b ≠ 0 := by
  rw [linearProdPoly_def, Finset.prod_ne_zero_iff]; intro i _ h0
  have h1 := congrArg (fun P : ℚ[X] ↦ P.coeff 1) h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ,
    add_zero, Polynomial.coeff_zero] at h1
  exact ha i (Int.cast_injective h1)

/-- Roots of `linearProdPoly a b` in any $\mathbb{Q}$-field are the roots of its factors. -/
theorem aeval_linearProdPoly_eq_zero_iff {K : Type*} [Field K] [Algebra ℚ K]
    {r : ℕ} (a b : Fin r → ℤ) (x : K) :
    Polynomial.aeval x (linearProdPoly a b) = 0 ↔
      ∃ i : Fin r, (a i : K) * x + (b i : K) = 0 := by
  rw [linearProdPoly_def, map_prod, Finset.prod_eq_zero_iff]; simp

/-- Roots of `linearProdPoly a b` when $a_i \neq 0$ for all $i$. -/
theorem aeval_linearProdPoly_eq_zero_iff_div {K : Type*} [Field K] [Algebra ℚ K]
    {r : ℕ} {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) (x : K) :
    Polynomial.aeval x (linearProdPoly a b) = 0 ↔
      ∃ i : Fin r, x = algebraMap ℚ K (-(b i : ℚ) / (a i : ℚ)) := by
  rw [aeval_linearProdPoly_eq_zero_iff]; refine exists_congr fun i ↦ ?_
  have hai : (a i : K) ≠ 0 := by
    simpa only [map_intCast, map_zero] using
      (RingHom.injective (algebraMap ℚ K)).ne (Int.cast_ne_zero.mpr (ha i))
  rw [map_div₀, map_neg, map_intCast, map_intCast]
  exact ⟨fun h ↦ eq_div_of_mul_eq hai (by linear_combination mul_comm (a i : K) x + h),
    fun h ↦ by rw [h, mul_div_cancel₀ _ hai]; ring⟩

/-- Canonical equivalence between infinite branches of `polySeq f` ($f \neq 0$) and roots in
$\mathbb{Z}_p$. -/
noncomputable def polySeqBranchRootEquiv {p : ℕ} [Fact p.Prime] {f : ℚ[X]} (hf : f ≠ 0) :
    {w : ℕ → ℕ // IsInfiniteBranch (polySeq f) p w} ≃
      {α : ℤ_[p] // Polynomial.aeval (α : ℚ_[p]) f = 0} where
  toFun w := let h := existsUnique_padicInt_root_of_isInfiniteBranch f w.2
    ⟨Classical.choose h.exists, (Classical.choose_spec h.exists).2⟩
  invFun α := ⟨fun k ↦ α.1.appr k, isInfiniteBranch_appr_of_aeval_eq_zero hf α.2⟩
  left_inv w := Subtype.ext <| funext fun k ↦ ((Classical.choose_spec
    (existsUnique_padicInt_root_of_isInfiniteBranch f w.2).exists).1 k).symm
  right_inv α := Subtype.ext <| by
    let h := existsUnique_padicInt_root_of_isInfiniteBranch f
      (isInfiniteBranch_appr_of_aeval_eq_zero hf α.2)
    exact h.unique (Classical.choose_spec h.exists) ⟨fun _ ↦ rfl, α.2⟩

/-- Both the set of $\mathbb{Z}_p$-roots and the set of infinite branches of a nonzero polynomial
$f \in \mathbb{Q}[X]$ are finite. -/
theorem polySeq_finite_infiniteBranches_and_roots {p : ℕ} [Fact p.Prime] {f : ℚ[X]} (hf : f ≠ 0) :
    Finite {α : ℤ_[p] // Polynomial.aeval (α : ℚ_[p]) f = 0} ∧
      Finite {w : ℕ → ℕ // IsInfiniteBranch (polySeq f) p w} := by
  classical
  have hg : f.map (algebraMap ℚ ℚ_[p]) ≠ 0 := Polynomial.map_ne_zero hf
  let S : Finset ℚ_[p] := (f.map (algebraMap ℚ ℚ_[p])).roots.toFinset
  let φ : {α : ℤ_[p] // Polynomial.aeval (α : ℚ_[p]) f = 0} → {x : ℚ_[p] // x ∈ S} :=
    fun α ↦ ⟨(α.1 : ℚ_[p]), by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      exact α.2⟩
  have hfin_roots : Finite {α : ℤ_[p] // Polynomial.aeval (α : ℚ_[p]) f = 0} :=
    Finite.of_injective φ fun a b hab ↦ by
      have hv : (a.1 : ℚ_[p]) = (b.1 : ℚ_[p]) := congrArg (·.1) hab
      exact Subtype.ext (Subtype.ext hv)
  exact ⟨hfin_roots, Finite.of_equiv _ (polySeqBranchRootEquiv hf).symm⟩

/-- The number of infinite branches of `polySeq f` ($f \neq 0$) equals the number of roots in
$\mathbb{Z}_p$. -/
theorem polySeq_ncard_infiniteBranches {p : ℕ} [Fact p.Prime] {f : ℚ[X]} (hf : f ≠ 0) :
    Nat.card {w : ℕ → ℕ // IsInfiniteBranch (polySeq f) p w} =
      Nat.card {α : ℤ_[p] // Polynomial.aeval (α : ℚ_[p]) f = 0} :=
  Nat.card_congr (polySeqBranchRootEquiv hf)

end LinearProdDefs

section CombiningLinearTrees

/-! ### Section 5: Combining three or more linear trees -/

private lemma isUnit_intCast_of_not_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    IsUnit (a : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]; refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt ↦ hpa ?_)
  simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 a).mp <| by
    simpa using (PadicInt.norm_lt_one_iff_dvd (a : ℤ_[p])).mp hlt

private lemma notMem_padicInt_linear_root_props {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (hgcd : Int.gcd a b = 1) (hnot : ¬ ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) :
    ((p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b) ∧
      ∀ n : ℕ, (a : ℚ) * (n : ℚ) + (b : ℚ) ≠ 0 ∧
        ratExtVal p ((a : ℚ) * (n : ℚ) + (b : ℚ)) = 0 := by
  have hp_dvd_a : (p : ℤ) ∣ a := by
    by_contra hna; apply hnot
    have ha1 : ‖(a : ℚ_[p])‖ = 1 := by
      rw [← PadicInt.coe_intCast, PadicInt.norm_coe]
      exact PadicInt.isUnit_iff.mp (isUnit_intCast_of_not_dvd hna)
    rw [show (-(b : ℚ) / (a : ℚ) : ℚ_[p]) = -(b : ℚ_[p]) / (a : ℚ_[p]) by push_cast; rfl,
      norm_div, norm_neg, ha1, div_one, ← PadicInt.coe_intCast, PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  have hp_ndvd_b : ¬ (p : ℤ) ∣ b := fun hpb ↦ by
    have hd := Int.dvd_coe_gcd hp_dvd_a hpb; rw [hgcd, Nat.cast_one] at hd
    have := Int.le_of_dvd one_pos hd; have := hp.out.two_le; omega
  refine ⟨⟨hp_dvd_a, hp_ndvd_b⟩, fun n ↦ ?_⟩
  have hval0 : ratExtVal p ((a : ℚ) * (n : ℚ) + (b : ℚ)) = 0 := by
    rw [show (a : ℚ) * (n : ℚ) + (b : ℚ) = ((a * (n : ℤ) + b : ℤ) : ℚ) by push_cast; ring,
      show (0 : WithTop ℤ) = ((0 : ℕ) : WithTop ℤ) from rfl, ratExtVal_intCast_eq_iff_dvd]
    exact ⟨one_dvd _, fun hpd ↦ hp_ndvd_b <| (Int.dvd_iff_dvd_of_dvd_add
      (pow_one (p : ℤ) ▸ hpd)).mp (dvd_mul_of_dvd_left hp_dvd_a _)⟩
  exact ⟨fun h0 ↦ by rw [h0, ratExtVal_zero] at hval0; exact WithTop.top_ne_coe hval0, hval0⟩

private lemma tree_congr_of_ratExtVal_eq {p : ℕ} {S S' : ℕ → ℚ}
    (hval_eq : ∀ n : ℕ, ratExtVal p (S n) = ratExtVal p (S' n)) :
    (∀ k c, IsTerminatingNode S p k c ↔ IsTerminatingNode S' p k c) ∧
      (∀ k c, IsNonTerminatingNode S p k c ↔ IsNonTerminatingNode S' p k c) ∧
      (∀ k, treeNodes S p k = treeNodes S' p k) ∧
      (∀ k, terminatingTreeNodes S p k = terminatingTreeNodes S' p k) ∧
      (∀ k, nonTerminatingTreeNodes S p k = nonTerminatingTreeNodes S' p k) ∧
      (∀ k u v, IsTerminatingWithVal S p k u v ↔ IsTerminatingWithVal S' p k u v) ∧
      (∀ w, IsInfiniteBranch S p w ↔ IsInfiniteBranch S' p w) :=
  let ⟨ht, hnt, htree, hterm, hnterm⟩ := treeNodes_eq_of_ratExtVal_eq (fun n ↦ (hval_eq n).symm)
  ⟨ht, hnt, htree, hterm, hnterm,
    fun k u v ↦ by simp only [isTerminatingWithVal_iff_ratExtVal, hval_eq],
    fun w ↦ by simp only [isInfiniteBranch_def, hnterm]⟩

/-- Pruning a factor whose root lies outside $\mathbb{Z}_p$ leaves the $p$-adic valuation tree
and all terminating valuations of a linear product unchanged, and the pruned product coincides
with the exact quotient $\frac{f(n)}{a_j n + b_j}$ at every $n \in \mathbb{N}$. -/
theorem linearProd_eq_erase_of_notMem_padicInt {p : ℕ} [Fact p.Prime] {r : ℕ}
    {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) (hgcd : ∀ i, Int.gcd (a i) (b i) = 1)
    {j : Fin r} (hnot : ¬ ‖(-(b j : ℚ) / (a j : ℚ) : ℚ_[p])‖ ≤ 1) :
    let S' : ℕ → ℚ := fun n ↦ ∏ i ∈ Finset.univ.erase j, ((a i : ℚ) * (n : ℚ) + (b i : ℚ))
    ((p : ℤ) ∣ a j ∧ ¬ (p : ℤ) ∣ b j ∧ linearProdPoly a b ≠ 0) ∧
      (∀ n : ℕ, (a j : ℚ) * (n : ℚ) + (b j : ℚ) ≠ 0 ∧
        S' n = linearProdSeq a b n / ((a j : ℚ) * (n : ℚ) + (b j : ℚ)) ∧
        ratExtVal p ((a j : ℚ) * (n : ℚ) + (b j : ℚ)) = 0) ∧
      (∀ n : ℕ, ratExtVal p (linearProdSeq a b n) = ratExtVal p (S' n)) ∧
      (∀ k c, IsTerminatingNode (linearProdSeq a b) p k c ↔ IsTerminatingNode S' p k c) ∧
      (∀ k c, IsNonTerminatingNode (linearProdSeq a b) p k c ↔ IsNonTerminatingNode S' p k c) ∧
      (∀ k, treeNodes (linearProdSeq a b) p k = treeNodes S' p k) ∧
      (∀ k, terminatingTreeNodes (linearProdSeq a b) p k = terminatingTreeNodes S' p k) ∧
      (∀ k, nonTerminatingTreeNodes (linearProdSeq a b) p k = nonTerminatingTreeNodes S' p k) ∧
      (∀ k u v, IsTerminatingWithVal (linearProdSeq a b) p k u v ↔
        IsTerminatingWithVal S' p k u v) ∧
      (∀ w, IsInfiniteBranch (linearProdSeq a b) p w ↔ IsInfiniteBranch S' p w) := by
  intro S'
  obtain ⟨hdvd, hfac⟩ := notMem_padicInt_linear_root_props (hgcd j) hnot
  have hquot : ∀ n : ℕ, S' n = linearProdSeq a b n / ((a j : ℚ) * (n : ℚ) + (b j : ℚ)) :=
    fun n ↦ by
      rw [linearProdSeq_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        mul_div_cancel_left₀ _ (hfac n).1]
  have hval_eq : ∀ n : ℕ, ratExtVal p (linearProdSeq a b n) = ratExtVal p (S' n) := fun n ↦ by
    rw [linearProdSeq_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ratExtVal_mul, (hfac n).2, zero_add]
  exact ⟨⟨hdvd.1, hdvd.2, linearProdPoly_ne_zero ha⟩,
    fun n ↦ ⟨(hfac n).1, hquot n, (hfac n).2⟩, hval_eq, tree_congr_of_ratExtVal_eq hval_eq⟩

/-- Simultaneously retaining only those linear factors whose roots lie in $\mathbb{Z}_p$ leaves
the $p$-adic valuation tree and all terminating valuations unchanged. -/
theorem linearProd_tree_eq_filter_padicInt {p : ℕ} [Fact p.Prime] {r : ℕ}
    {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) (hgcd : ∀ i, Int.gcd (a i) (b i) = 1) :
    ∃! s : Finset (Fin r),
      (∀ i : Fin r, i ∈ s ↔ ∃ α : ℤ_[p], (a i : ℤ_[p]) * α + (b i : ℤ_[p]) = 0) ∧
      (∀ i : Fin r, i ∈ s ↔ ‖(-(b i : ℚ) / (a i : ℚ) : ℚ_[p])‖ ≤ 1) ∧
      let S' : ℕ → ℚ := fun n ↦ ∏ i ∈ s, ((a i : ℚ) * (n : ℚ) + (b i : ℚ))
      (∀ n : ℕ, ratExtVal p (linearProdSeq a b n) = ratExtVal p (S' n)) ∧
      (∀ k c, IsTerminatingNode (linearProdSeq a b) p k c ↔ IsTerminatingNode S' p k c) ∧
      (∀ k c, IsNonTerminatingNode (linearProdSeq a b) p k c ↔ IsNonTerminatingNode S' p k c) ∧
      (∀ k, treeNodes (linearProdSeq a b) p k = treeNodes S' p k) ∧
      (∀ k, terminatingTreeNodes (linearProdSeq a b) p k = terminatingTreeNodes S' p k) ∧
      (∀ k, nonTerminatingTreeNodes (linearProdSeq a b) p k = nonTerminatingTreeNodes S' p k) ∧
      (∀ k u v, IsTerminatingWithVal (linearProdSeq a b) p k u v ↔
        IsTerminatingWithVal S' p k u v) ∧
      (∀ w, IsInfiniteBranch (linearProdSeq a b) p w ↔ IsInfiniteBranch S' p w) := by
  classical
  let s₀ : Finset (Fin r) :=
    Finset.univ.filter (fun i : Fin r ↦ ‖(-(b i : ℚ) / (a i : ℚ) : ℚ_[p])‖ ≤ 1)
  have hs₀ : ∀ i : Fin r, i ∈ s₀ ↔ ‖(-(b i : ℚ) / (a i : ℚ) : ℚ_[p])‖ ≤ 1 := fun i ↦ by
    simp [s₀]
  have hroot : ∀ i : Fin r, i ∈ s₀ ↔ ∃ α : ℤ_[p], (a i : ℤ_[p]) * α + (b i : ℤ_[p]) = 0 :=
    fun i ↦ by
      rw [hs₀]
      have hai : (a i : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (ha i)
      constructor
      · intro hmem
        refine ⟨Padic.lift _ hmem, Subtype.ext ?_⟩
        push_cast [PadicInt.coe_intCast, PadicInt.coe_lift]
        rw [mul_div_cancel₀ _ hai]; ring
      · rintro ⟨α, hα⟩
        have hc : (a i : ℚ_[p]) * (α : ℚ_[p]) + (b i : ℚ_[p]) = 0 := by
          simpa [PadicInt.coe_intCast] using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hα
        have hdiv : (-(b i : ℚ) / (a i : ℚ) : ℚ_[p]) = (α : ℚ_[p]) := by
          push_cast; exact div_eq_of_eq_mul hai (by linear_combination -hc)
        rw [hdiv]; exact PadicInt.norm_le_one α
  have hval_eq : ∀ n : ℕ, ratExtVal p (linearProdSeq a b n) =
      ratExtVal p (∏ i ∈ s₀, ((a i : ℚ) * (n : ℚ) + (b i : ℚ))) := fun n ↦ by
    rw [linearProdSeq_apply, ← Finset.prod_sdiff (Finset.subset_univ s₀), ratExtVal_mul,
      ratExtVal_prod, Finset.sum_eq_zero fun i hi ↦
        ((notMem_padicInt_linear_root_props (hgcd i)
          (by have hni := (Finset.mem_sdiff.mp hi).2; rwa [hs₀] at hni)).2 n).2,
      zero_add]
  refine ⟨s₀, ⟨hroot, hs₀, hval_eq, tree_congr_of_ratExtVal_eq hval_eq⟩,
    fun s' ⟨_, hs', _⟩ ↦ ?_⟩
  ext i; exact (hs' i).trans (hs₀ i).symm

private lemma not_dvd_of_mem_padicInt_linear_root {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1)
    (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1) : ¬ (p : ℤ) ∣ a := fun hpa ↦ by
  have hb_ndvd : ¬ (p : ℤ) ∣ b := fun hpb ↦ by
    have hd := Int.dvd_coe_gcd hpa hpb; rw [hgcd, Nat.cast_one] at hd
    have := Int.le_of_dvd one_pos hd; have := hp.out.two_le; omega
  have hb1 : ‖(b : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_intCast, PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.mp (isUnit_intCast_of_not_dvd hb_ndvd)
  have ha1 : ‖(a : ℚ_[p])‖ < 1 := by
    rw [← PadicInt.coe_intCast, PadicInt.norm_coe]
    exact (PadicInt.norm_lt_one_iff_dvd (a : ℤ_[p])).mpr (by
      simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 a).mpr (by simpa using hpa))
  rw [show (-(b : ℚ) / (a : ℚ) : ℚ_[p]) = -(b : ℚ_[p]) / (a : ℚ_[p]) by push_cast; rfl,
    norm_div, norm_neg, hb1, div_le_one (norm_pos_iff.mpr (Int.cast_ne_zero.mpr ha))] at hmem
  exact ha1.not_ge hmem

private lemma ratExtVal_linear_factor_of_diff {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hgcd : Int.gcd a b = 1) (hmem : ‖(-(b : ℚ) / (a : ℚ) : ℚ_[p])‖ ≤ 1)
    {k : ℕ} {d : ℕ → ℕ} (hd : ∀ m < k, d m < p) {v : ℕ} (hvk : v < k)
    (hv_ne : d v ≠ (Padic.lift (-(b : ℚ) / (a : ℚ) : ℚ_[p]) hmem).digit v)
    (hv_lt : ∀ j < v, d j = (Padic.lift (-(b : ℚ) / (a : ℚ) : ℚ_[p]) hmem).digit j) (n : ℕ) :
    ratExtVal p ((a : ℚ) * ((digitPrefix p k d + n * p ^ k : ℕ) : ℚ) + (b : ℚ)) =
      (v : WithTop ℤ) := by
  let α : ℤ_[p] := Padic.lift (-(b : ℚ) / (a : ℚ) : ℚ_[p]) hmem
  let m : ℕ := digitPrefix p k d + n * p ^ k
  have ha_unit := isUnit_intCast_of_not_dvd (not_dvd_of_mem_padicInt_linear_root ha hgcd hmem)
  have hα_eq : (a : ℤ_[p]) * α + (b : ℤ_[p]) = 0 := by
    apply Subtype.coe_injective; push_cast; rw [PadicInt.coe_lift]; push_cast
    rw [mul_div_cancel₀ _ (Int.cast_ne_zero.mpr ha)]; ring
  have hlin_eq : ((a * (m : ℤ) + b : ℤ) : ℤ_[p]) = (a : ℤ_[p]) * ((m : ℤ_[p]) - α) := by
    push_cast; linear_combination hα_eq
  have hm_mod : ∀ r ≤ k, m % p ^ r = digitPrefix p k d % p ^ r := fun r hr ↦ by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr
    dsimp [m]; rw [ht, pow_add, mul_left_comm, Nat.add_mul_mod_self_left]
  have hmod_dvd : ∀ r : ℕ, (p : ℤ_[p]) ^ r ∣ (m : ℤ_[p]) - ((m % p ^ r : ℕ) : ℤ_[p]) := fun r ↦
    ⟨((m / p ^ r : ℕ) : ℤ_[p]), by
      have hc : ((m % p ^ r : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ r * ((m / p ^ r : ℕ) : ℤ_[p]) =
          (m : ℤ_[p]) := by exact_mod_cast Nat.mod_add_div m (p ^ r)
      linear_combination -hc⟩
  have hdvd_v : (p : ℤ_[p]) ^ v ∣ (m : ℤ_[p]) - α := by
    have hm_mod_v : m % p ^ v = α.appr v := by
      rw [hm_mod v hvk.le, digitPrefix_mod_pow hvk.le (fun i hi ↦ hd i (hi.trans hvk)),
        appr_eq_digitPrefix, digitPrefix_congr hv_lt]
    have h := dvd_add (hm_mod_v ▸ hmod_dvd v)
      (by rw [← dvd_neg, neg_sub]; exact PadicInt.dvd_sub_appr α v)
    rwa [sub_add_sub_cancel] at h
  have hndvd_v1 : ¬ (p : ℤ_[p]) ^ (v + 1) ∣ (m : ℤ_[p]) - α := fun hdvd ↦ by
    have hsub := dvd_add (dvd_sub hdvd (hmod_dvd (v + 1))) (PadicInt.dvd_sub_appr α (v + 1))
    rw [show ((m : ℤ_[p]) - α) - ((m : ℤ_[p]) - ((m % p ^ (v + 1) : ℕ) : ℤ_[p])) +
        (α - ((α.appr (v + 1) : ℕ) : ℤ_[p])) =
        ((((m % p ^ (v + 1) : ℕ) : ℤ) - ((α.appr (v + 1) : ℕ) : ℤ) : ℤ) : ℤ_[p]) by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring,
      PadicInt.pow_p_dvd_int_iff (p := p) (v + 1)] at hsub
    rcases hsub with ⟨t, ht⟩
    have ht0 : t = 0 := by
      nlinarith [show ((m % p ^ (v + 1) : ℕ) : ℤ) < (p : ℤ) ^ (v + 1) from by
          exact_mod_cast Nat.mod_lt m (pow_pos hp.out.pos (v + 1)),
        show ((α.appr (v + 1) : ℕ) : ℤ) < (p : ℤ) ^ (v + 1) from by
          exact_mod_cast α.appr_lt (v + 1),
        pow_pos (show (0 : ℤ) < p from by exact_mod_cast hp.out.pos) (v + 1)]
    have heq_nat : m % p ^ (v + 1) = α.appr (v + 1) := by rw [ht0, mul_zero] at ht; omega
    have h1 : m % p ^ (v + 1) = α.appr v + d v * p ^ v := by
      rw [hm_mod (v + 1) (Nat.succ_le_of_lt hvk),
        digitPrefix_mod_pow (Nat.succ_le_of_lt hvk) (fun i hi ↦ hd i (hi.trans_le hvk)),
        digitPrefix_succ, appr_eq_digitPrefix, digitPrefix_congr hv_lt]
    rw [h1, PadicInt.appr_succ_eq_add_digit_mul_pow α v] at heq_nat
    exact hv_ne (Nat.mul_right_cancel (pow_pos hp.out.pos v) (Nat.add_left_cancel heq_nat))
  rw [show (a : ℚ) * (m : ℚ) + (b : ℚ) = ((a * (m : ℤ) + b : ℤ) : ℚ) by push_cast; ring,
    ratExtVal_intCast_eq_iff_dvd]
  refine ⟨by rw [← PadicInt.pow_p_dvd_int_iff (p := p), hlin_eq]
             exact dvd_mul_of_dvd_right hdvd_v _,
    fun hcontra ↦ hndvd_v1 <| ha_unit.dvd_mul_left.mp ?_⟩
  rwa [← PadicInt.pow_p_dvd_int_iff (p := p), hlin_eq] at hcontra

/-- Exact status and valuation of every level-$k$ node $u = \sum_{j < k} d_j p^j$ for a product of
linear factors whose roots all lie in $\mathbb{Z}_p$. -/
theorem linearProd_node_status {p : ℕ} [Fact p.Prime] {r : ℕ} {a b : Fin r → ℤ}
    (ha : ∀ i, a i ≠ 0) (hgcd : ∀ i, Int.gcd (a i) (b i) = 1)
    (hmem : ∀ i, ‖(-(b i : ℚ) / (a i : ℚ) : ℚ_[p])‖ ≤ 1)
    (k : ℕ) {d : ℕ → ℕ} (hd : ∀ m < k, d m < p) :
    let α : Fin r → ℤ_[p] := fun i ↦ Padic.lift (-(b i : ℚ) / (a i : ℚ) : ℚ_[p]) (hmem i)
    let u := digitPrefix p k d
    ((∃ i : Fin r, ∀ j < k, d j = (α i).digit j) →
      IsNonTerminatingNode (linearProdSeq a b) p k u ∧
        u ∈ nonTerminatingTreeNodes (linearProdSeq a b) p k) ∧
    (∀ hdiff : ∀ i : Fin r, ∃ j < k, d j ≠ (α i).digit j,
      IsTerminatingWithVal (linearProdSeq a b) p k u (∑ i : Fin r, (Nat.find (hdiff i) : ℤ)) ∧
        IsTerminatingNode (linearProdSeq a b) p k u) := by
  intro α u; constructor
  · rintro ⟨i, hi⟩
    have hu_appr : u = (α i).appr k := by rw [appr_eq_digitPrefix]; exact digitPrefix_congr hi
    have hroot : Polynomial.aeval ((α i : ℤ_[p]) : ℚ_[p]) (linearProdPoly a b) = 0 := by
      rw [aeval_linearProdPoly_eq_zero_iff_div ha]
      exact ⟨i, by rw [eq_ratCast, PadicInt.coe_lift]; push_cast; rfl⟩
    have hbr := isInfiniteBranch_appr_of_aeval_eq_zero (linearProdPoly_ne_zero ha) hroot
    rw [polySeq_linearProdPoly] at hbr
    have hnt_mem := hbr.2.1 k; dsimp only at hnt_mem; rw [← hu_appr] at hnt_mem
    exact ⟨hnt_mem.2, hnt_mem⟩
  · intro hdiff
    have htv : IsTerminatingWithVal (linearProdSeq a b) p k u
        (∑ i : Fin r, (Nat.find (hdiff i) : ℤ)) := isTerminatingWithVal_iff_ratExtVal.mpr fun n ↦ by
      rw [linearProdSeq_apply, ratExtVal_prod,
        show (↑(∑ i : Fin r, (Nat.find (hdiff i) : ℤ)) : WithTop ℤ) =
          ∑ i : Fin r, ((Nat.find (hdiff i) : ℤ) : WithTop ℤ) by push_cast; rfl]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have hspec := Nat.find_spec (hdiff i)
        exact ratExtVal_linear_factor_of_diff (ha i) (hgcd i) (hmem i) hd hspec.1 hspec.2
          (fun j hj ↦ by_contra fun hne ↦ Nat.find_min (hdiff i) hj ⟨hj.trans hspec.1, hne⟩) n
    exact ⟨htv, htv.isTerminatingNode⟩

private lemma linearProd_nonTerminating_eq_range {p : ℕ} [hp : Fact p.Prime] {r : ℕ}
    {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) (hgcd : ∀ i, Int.gcd (a i) (b i) = 1)
    (hmem : ∀ i, ‖(-(b i : ℚ) / (a i : ℚ) : ℚ_[p])‖ ≤ 1) (k : ℕ) :
    let α : Fin r → ℤ_[p] := fun i ↦ Padic.lift (-(b i : ℚ) / (a i : ℚ) : ℚ_[p]) (hmem i)
    nonTerminatingTreeNodes (linearProdSeq a b) p k = Set.range (fun i : Fin r ↦ (α i).appr k) := by
  intro α; ext u; constructor
  · intro hu
    obtain ⟨d0, ⟨hd0_lt, hd0_sum⟩, _⟩ :=
      existsUnique_finDigits_eq_of_lt_pow hp.out.pos (lt_pow_of_mem_treeNodes hu.1)
    let d : ℕ → ℕ := fun j ↦ if hj : j < k then d0 ⟨j, hj⟩ else 0
    have hd_lt : ∀ m < k, d m < p := fun m hm ↦ by simp [d, hm, hd0_lt]
    have hu_pref : u = digitPrefix p k d := by
      rw [digitPrefix_def, ← hd0_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [d, j.2]
    by_cases hex : ∃ i : Fin r, ∀ j < k, d j = (α i).digit j
    · rcases hex with ⟨i, hi⟩; refine ⟨i, ?_⟩
      change (α i).appr k = u; rw [appr_eq_digitPrefix, ← digitPrefix_congr hi, ← hu_pref]
    · push Not at hex
      have htv := (linearProd_node_status ha hgcd hmem k hd_lt).2 hex
      rw [← hu_pref] at htv; exact absurd hu.2 (not_isNonTerminatingNode_iff.mpr htv.2)
  · rintro ⟨i, rfl⟩
    have hstat := (linearProd_node_status ha hgcd hmem k
      (fun m _ ↦ (α i).digit_lt m)).1 ⟨i, fun _ _ ↦ rfl⟩
    rw [← appr_eq_digitPrefix] at hstat; exact hstat.2

/-- Level-$k$ characterization of `nonTerminatingTreeNodes`, `treeNodes`, and
`terminatingTreeNodes` for a product of linear factors whose roots lie in $\mathbb{Z}_p$. -/
theorem linearProd_treeNodes_eq {p : ℕ} [Fact p.Prime] {r : ℕ} {a b : Fin r → ℤ}
    (ha : ∀ i, a i ≠ 0) (hgcd : ∀ i, Int.gcd (a i) (b i) = 1)
    (hmem : ∀ i, ‖(-(b i : ℚ) / (a i : ℚ) : ℚ_[p])‖ ≤ 1) (k : ℕ) :
    let α : Fin r → ℤ_[p] := fun i ↦ Padic.lift (-(b i : ℚ) / (a i : ℚ) : ℚ_[p]) (hmem i)
    nonTerminatingTreeNodes (linearProdSeq a b) p k = Set.range (fun i : Fin r ↦ (α i).appr k) ∧
      (∀ u : ℕ, u ∈ treeNodes (linearProdSeq a b) p k ↔
        u < p ^ k ∧ (k = 0 ∨ ∃ i : Fin r, u % p ^ (k - 1) = (α i).appr (k - 1))) ∧
      (∀ u : ℕ, u ∈ terminatingTreeNodes (linearProdSeq a b) p k ↔
        u < p ^ k ∧ (k = 0 ∨ ∃ i : Fin r, u % p ^ (k - 1) = (α i).appr (k - 1)) ∧
          ∀ i : Fin r, u ≠ (α i).appr k) := by
  intro α; have hnt_eq := linearProd_nonTerminating_eq_range ha hgcd hmem k
  have htree_iff : ∀ u : ℕ, u ∈ treeNodes (linearProdSeq a b) p k ↔
      u < p ^ k ∧ (k = 0 ∨ ∃ i : Fin r, u % p ^ (k - 1) = (α i).appr (k - 1)) := fun u ↦ by
    cases k with
    | zero => simp only [treeNodes_zero, Set.mem_singleton_iff, pow_zero, true_or, and_true]; omega
    | succ k =>
      have hnt_k := linearProd_nonTerminating_eq_range ha hgcd hmem k
      simp only [treeNodes_succ, Set.mem_ofPred_eq, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, false_or]
      constructor
      · rintro ⟨c, hc_tree, hc_nt, j, hj, rfl⟩
        have hc_lt : c < p ^ k := lt_pow_of_mem_treeNodes hc_tree
        have hc_mem : c ∈ nonTerminatingTreeNodes (linearProdSeq a b) p k := ⟨hc_tree, hc_nt⟩
        rw [hnt_k] at hc_mem; rcases hc_mem with ⟨i, rfl⟩
        refine ⟨by nlinarith [pow_succ' p k], i,
          by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_lt]⟩
      · rintro ⟨hu_lt, i, hi⟩
        have hmem_k : (α i).appr k ∈ nonTerminatingTreeNodes (linearProdSeq a b) p k :=
          hnt_k ▸ ⟨i, rfl⟩
        refine ⟨(α i).appr k, hmem_k.1, hmem_k.2, u / p ^ k,
          Nat.div_lt_of_lt_mul (by rwa [← pow_succ]), ?_⟩
        rw [← hi, mul_comm (u / p ^ k), Nat.mod_add_div]
  refine ⟨hnt_eq, htree_iff, fun u ↦ ?_⟩
  rw [mem_terminatingTreeNodes_iff, htree_iff u, ← not_isNonTerminatingNode_iff]
  exact ⟨fun ⟨h1, hnot⟩ ↦ ⟨h1.1, h1.2, fun i heq ↦
      hnot (hnt_eq ▸ ⟨i, heq.symm⟩ : u ∈ nonTerminatingTreeNodes _ p k).2⟩,
    fun ⟨h1a, h1b, hne⟩ ↦ ⟨⟨h1a, h1b⟩, fun hnt ↦ by
      have hm_nt : u ∈ nonTerminatingTreeNodes (linearProdSeq a b) p k :=
        ⟨(htree_iff u).mpr ⟨h1a, h1b⟩, hnt⟩
      rw [hnt_eq] at hm_nt; rcases hm_nt with ⟨i, hi⟩; exact hne i hi.symm⟩⟩

/-- Rational-coefficient extension of node status for $c \prod_i (a_i n + b_i)$ ($c \neq 0$). -/
theorem const_mul_linearProd_node_status {p : ℕ} [Fact p.Prime] {r : ℕ} {a b : Fin r → ℤ}
    (ha : ∀ i, a i ≠ 0) (hgcd : ∀ i, Int.gcd (a i) (b i) = 1)
    (hmem : ∀ i, ‖(-(b i : ℚ) / (a i : ℚ) : ℚ_[p])‖ ≤ 1)
    {c : ℚ} (hc : c ≠ 0) (k : ℕ) {d : ℕ → ℕ} (hd : ∀ m < k, d m < p) :
    let S_c : ℕ → ℚ := fun n ↦ c * linearProdSeq a b n
    let α : Fin r → ℤ_[p] := fun i ↦ Padic.lift (-(b i : ℚ) / (a i : ℚ) : ℚ_[p]) (hmem i)
    let u := digitPrefix p k d
    (∀ k', treeNodes S_c p k' = treeNodes (linearProdSeq a b) p k') ∧
    (∀ k', terminatingTreeNodes S_c p k' = terminatingTreeNodes (linearProdSeq a b) p k') ∧
    (∀ k', nonTerminatingTreeNodes S_c p k' = nonTerminatingTreeNodes (linearProdSeq a b) p k') ∧
    ((∃ i : Fin r, ∀ j < k, d j = (α i).digit j) →
      IsNonTerminatingNode S_c p k u ∧ u ∈ nonTerminatingTreeNodes S_c p k) ∧
    (∀ hdiff : ∀ i : Fin r, ∃ j < k, d j ≠ (α i).digit j,
      IsTerminatingWithVal S_c p k u (padicValRat p c + ∑ i : Fin r, (Nat.find (hdiff i) : ℤ)) ∧
        IsTerminatingNode S_c p k u) := by
  intro S_c α u
  obtain ⟨-, hnt_iff, htree_eq, hterm_eq, hnterm_eq⟩ :=
    treeNodes_eq_of_const_mul (S := linearProdSeq a b) (p := p) hc
  have hstat := linearProd_node_status ha hgcd hmem k hd
  refine ⟨fun k' ↦ (htree_eq k').symm, fun k' ↦ (hterm_eq k').symm,
    fun k' ↦ (hnterm_eq k').symm, fun hex ↦ ?_, fun hdiff ↦ ?_⟩
  · have h1 := hstat.1 hex; exact ⟨(hnt_iff k u).mp h1.1, hnterm_eq k ▸ h1.2⟩
  · have htv : IsTerminatingWithVal S_c p k u
        (padicValRat p c + ∑ i : Fin r, (Nat.find (hdiff i) : ℤ)) :=
      isTerminatingWithVal_iff_ratExtVal.mpr fun n ↦ by
        dsimp only [S_c]; rw [ratExtVal_mul, ratExtVal_of_ne_zero p hc,
          isTerminatingWithVal_iff_ratExtVal.mp (hstat.2 hdiff).1 n, ← WithTop.coe_add]
    exact ⟨htv, htv.isTerminatingNode⟩

/-- Infinite branches of `linearProdSeq a b` are base-$p$ expansions of $\mathbb{Z}_p$-roots of
`linearProdPoly a b`. -/
theorem linearProd_infiniteBranches_iff_padicIntRoots {p : ℕ} [Fact p.Prime] {r : ℕ}
    {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) (w : ℕ → ℕ) :
    IsInfiniteBranch (linearProdSeq a b) p w ↔
      ∃ α : ℤ_[p], Polynomial.aeval (α : ℚ_[p]) (linearProdPoly a b) = 0 ∧
        w = fun k ↦ α.appr k := by
  rw [← polySeq_linearProdPoly a b]
  exact ⟨fun hw ↦ let ⟨α, ⟨h1, h2⟩, _⟩ :=
      existsUnique_padicInt_root_of_isInfiniteBranch (linearProdPoly a b) hw; ⟨α, h2, funext h1⟩,
    fun ⟨α, hroot, h⟩ ↦
      h ▸ isInfiniteBranch_appr_of_aeval_eq_zero (linearProdPoly_ne_zero ha) hroot⟩

/-- Canonical bijection between infinite branches of `linearProdSeq a b` and roots of
`linearProdPoly a b` in $\mathbb{Z}_p$. -/
noncomputable def linearProdBranchRootEquiv {p : ℕ} [Fact p.Prime] {r : ℕ}
    {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) :
    {w : ℕ → ℕ // IsInfiniteBranch (linearProdSeq a b) p w} ≃
      {α : ℤ_[p] // Polynomial.aeval (α : ℚ_[p]) (linearProdPoly a b) = 0} :=
  (Equiv.subtypeEquivRight fun w ↦ by rw [← polySeq_linearProdPoly a b]).trans
    (polySeqBranchRootEquiv (linearProdPoly_ne_zero ha))

/-- Both the set of infinite branches of `linearProdSeq a b` and the set of $\mathbb{Z}_p$-roots of
`linearProdPoly a b` are finite, and their cardinalities coincide. -/
theorem linearProd_ncard_infiniteBranches {p : ℕ} [Fact p.Prime] {r : ℕ}
    {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) :
    Finite {w : ℕ → ℕ // IsInfiniteBranch (linearProdSeq a b) p w} ∧
      Finite {α : ℤ_[p] // Polynomial.aeval (α : ℚ_[p]) (linearProdPoly a b) = 0} ∧
      Nat.card {w : ℕ → ℕ // IsInfiniteBranch (linearProdSeq a b) p w} =
        Nat.card {α : ℤ_[p] // Polynomial.aeval (α : ℚ_[p]) (linearProdPoly a b) = 0} := by
  have hfin :=
    polySeq_finite_infiniteBranches_and_roots (p := p) (linearProdPoly_ne_zero (b := b) ha)
  have := hfin.1
  exact ⟨Finite.of_equiv _ (linearProdBranchRootEquiv ha).symm, hfin.1,
    Nat.card_congr (linearProdBranchRootEquiv ha)⟩

/-- For $q \in \mathbb{Q} \setminus \{0\}$, multiplying by $q$ preserves the branch count. -/
theorem const_mul_linearProd_ncard_infiniteBranches {p : ℕ} [Fact p.Prime] {r : ℕ}
    {a b : Fin r → ℤ} (ha : ∀ i, a i ≠ 0) {q : ℚ} (hq : q ≠ 0) :
    Nat.card {w : ℕ → ℕ // IsInfiniteBranch (polySeq (Polynomial.C q * linearProdPoly a b)) p w} =
      Nat.card
        {α : ℤ_[p] // Polynomial.aeval (α : ℚ_[p]) (Polynomial.C q * linearProdPoly a b) = 0} :=
  polySeq_ncard_infiniteBranches (mul_ne_zero (Polynomial.C_ne_zero.mpr hq)
    (linearProdPoly_ne_zero ha))

end CombiningLinearTrees

section HigherDegreeProducts

/-! ### Section 6: Combining higher-degree polynomial trees -/

/-- A $p$-adic integer root of any factor of a nonzero product $f = \prod_i g_i$ generates an
infinite branch in the $p$-adic valuation tree of $f$. -/
theorem intPolyProd_isInfiniteBranch_of_root {p : ℕ} [Fact p.Prime] {r : ℕ} {g : Fin r → ℤ[X]}
    (hf : (∏ i : Fin r, g i) ≠ 0) {j : Fin r} {α : ℤ_[p]}
    (hα : Polynomial.aeval α (g j) = 0) :
    IsInfiniteBranch (polySeq ((∏ i : Fin r, g i).map (algebraMap ℤ ℚ))) p
      (fun k ↦ α.appr k) := by
  have hf_q : (∏ i : Fin r, g i).map (algebraMap ℤ ℚ) ≠ 0 :=
    fun h0 ↦ hf ((Polynomial.map_injective _ Int.cast_injective) (by simpa using h0))
  refine isInfiniteBranch_appr_of_aeval_eq_zero hf_q ?_
  rw [Polynomial.map_prod, map_prod]; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [Polynomial.aeval_map_algebraMap]
  have hhom : PadicInt.Coe.ringHom ((g j).eval₂ (algebraMap ℤ ℤ_[p]) α) =
      (g j).eval₂ (algebraMap ℤ ℚ_[p]) (α : ℚ_[p]) :=
    (g j).hom_eval₂ (algebraMap ℤ ℤ_[p]) PadicInt.Coe.ringHom α
  change (g j).eval₂ (algebraMap ℤ ℚ_[p]) (α : ℚ_[p]) = 0
  rw [← hhom, show (g j).eval₂ (algebraMap ℤ ℤ_[p]) α = 0 by rwa [← Polynomial.aeval_def], map_zero]

/-- A $p$-adic integer root $\alpha$ of a factor $g_j$ of a nonzero product $f = \prod_i g_i$
yields non-terminating nodes $\alpha.\mathrm{appr}\,k$ at every level $k$ (and at $t + 1$). -/
theorem intPolyProd_isNonTerminating_of_root {p : ℕ} [Fact p.Prime] {r : ℕ} {g : Fin r → ℤ[X]}
    (hf : (∏ i : Fin r, g i) ≠ 0) {j : Fin r} {α : ℤ_[p]}
    (hα : Polynomial.aeval α (g j) = 0) :
    (∀ k : ℕ, α.appr k ∈
      nonTerminatingTreeNodes (polySeq ((∏ i : Fin r, g i).map (algebraMap ℤ ℚ))) p k) ∧
    (∀ t : ℕ, digitPrefix p (t + 1) α.digit ∈ nonTerminatingTreeNodes
        (polySeq ((∏ i : Fin r, g i).map (algebraMap ℤ ℚ))) p (t + 1)) := by
  have hbr := intPolyProd_isInfiniteBranch_of_root hf hα
  exact ⟨fun k ↦ hbr.2.1 k, fun t ↦ by rw [← appr_eq_digitPrefix]; exact hbr.2.1 (t + 1)⟩

/-- Corollary of root persistence when every factor $g_i \in \mathbb{Z}[X]$ is nonzero. -/
theorem intPolyProd_isNonTerminating_of_forall_ne_zero {p : ℕ} [Fact p.Prime] {r : ℕ}
    {g : Fin r → ℤ[X]} (hg : ∀ i : Fin r, g i ≠ 0) {j : Fin r} {α : ℤ_[p]}
    (hα : Polynomial.aeval α (g j) = 0) :
    (∀ k : ℕ, α.appr k ∈
      nonTerminatingTreeNodes (polySeq ((∏ i : Fin r, g i).map (algebraMap ℤ ℚ))) p k) ∧
    (∀ t : ℕ, digitPrefix p (t + 1) α.digit ∈ nonTerminatingTreeNodes
        (polySeq ((∏ i : Fin r, g i).map (algebraMap ℤ ℚ))) p (t + 1)) :=
  intPolyProd_isNonTerminating_of_root (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg i) hα

private lemma mod_add_mul_pow_eq_ancestor_term {p k_i k u : ℕ} (hle : k_i ≤ k) (n : ℕ) :
    u + n * p ^ k = u % p ^ k_i + (u / p ^ k_i + n * p ^ (k - k_i)) * p ^ k_i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [Nat.add_sub_cancel_left, pow_add]
  rw [add_mul, ← add_assoc, mul_comm _ (p ^ k_i), Nat.mod_add_div, mul_assoc, mul_comm (p ^ d)]

/-- Terminating ancestor criterion for a finite product of rational sequences: if every factor
sequence $S_i$ terminates at level $k_i \le k$ on the ancestor $u \bmod p^{k_i}$, then the
product terminates at level $k$ on $u$ (with valuation equal to the sum of factor valuations). -/
theorem seqProd_isTerminatingNode_of_ancestors {p : ℕ} [Fact p.Prime] {r : ℕ}
    (S : Fin r → ℕ → ℚ) (k u : ℕ) :
    let prodSeq : ℕ → ℚ := fun n ↦ ∏ i : Fin r, S i n
    ((∀ i : Fin r, ∃ k_i ≤ k, IsTerminatingNode (S i) p k_i (u % p ^ k_i)) →
      IsTerminatingNode prodSeq p k u ∧
        (u ∈ treeNodes prodSeq p k → u ∈ terminatingTreeNodes prodSeq p k)) ∧
    (∀ {k_i : Fin r → ℕ} {v : Fin r → ℤ},
      (∀ i : Fin r, k_i i ≤ k ∧ IsTerminatingWithVal (S i) p (k_i i) (u % p ^ (k_i i)) (v i)) →
      IsTerminatingWithVal prodSeq p k u (∑ i : Fin r, v i) ∧
        (u ∈ treeNodes prodSeq p k → u ∈ terminatingTreeNodes prodSeq p k)) := by
  intro prodSeq; constructor
  · intro hanc; choose k_i hk_le hk_term using hanc; choose v hv using hk_term
    have hterm : IsTerminatingNode prodSeq p k u := ⟨∑ i : Fin r, v i, fun n ↦ by
      dsimp only [prodSeq]; rw [ratExtVal_prod]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mod_add_mul_pow_eq_ancestor_term (hk_le i) n]; exact hv i _⟩
    exact ⟨hterm, fun hu ↦ ⟨hu, hterm⟩⟩
  · intro k_i v hanc
    have htv : IsTerminatingWithVal prodSeq p k u (∑ i : Fin r, v i) :=
      isTerminatingWithVal_iff_ratExtVal.mpr fun n ↦ by
        dsimp only [prodSeq]; rw [ratExtVal_prod,
          show (↑(∑ i : Fin r, v i) : WithTop ℤ) = ∑ i : Fin r, ((v i : ℤ) : WithTop ℤ) by
            push_cast; rfl]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [mod_add_mul_pow_eq_ancestor_term (hanc i).1 n]
          exact isTerminatingWithVal_iff_ratExtVal.mp (hanc i).2 _
    exact ⟨htv, fun hu ↦ ⟨hu, htv.isTerminatingNode⟩⟩

/-- Terminating ancestor criterion specialized to a finite product $f = \prod_i g_i$ of integer
polynomials. -/
theorem intPolyProd_isTerminatingNode_of_ancestors {p : ℕ} [Fact p.Prime] {r : ℕ}
    (g : Fin r → ℤ[X]) (k u : ℕ) :
    let S : Fin r → ℕ → ℚ := fun i ↦ polySeq ((g i).map (algebraMap ℤ ℚ))
    let prodSeq : ℕ → ℚ := polySeq ((∏ i : Fin r, g i).map (algebraMap ℤ ℚ))
    ((∀ i : Fin r, ∃ k_i ≤ k, IsTerminatingNode (S i) p k_i (u % p ^ k_i)) →
      IsTerminatingNode prodSeq p k u ∧
        (u ∈ treeNodes prodSeq p k → u ∈ terminatingTreeNodes prodSeq p k)) ∧
    (∀ {k_i : Fin r → ℕ} {v : Fin r → ℤ},
      (∀ i : Fin r, k_i i ≤ k ∧ IsTerminatingWithVal (S i) p (k_i i) (u % p ^ (k_i i)) (v i)) →
      IsTerminatingWithVal prodSeq p k u (∑ i : Fin r, v i) ∧
        (u ∈ treeNodes prodSeq p k → u ∈ terminatingTreeNodes prodSeq p k)) := by
  intro S prodSeq
  rw [show prodSeq = fun n ↦ ∏ i : Fin r, S i n from funext fun n ↦ by
    dsimp only [prodSeq, S]; rw [polySeq_apply, Polynomial.map_prod, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (polySeq_apply _ n).symm]
  exact seqProd_isTerminatingNode_of_ancestors S k u

end HigherDegreeProducts

end Papers.arxiv_2308_11718
