module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yumoto, Tatsuhiro Misumi, "Equivalence
   of lattice operators and graph matrices", arXiv:2311.11320 (v1),
   https://arxiv.org/abs/2311.11320v1, DOI: https://doi.org/10.1093/ptep/ptae009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.RationalHomotopy.EllipticSpace
public import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.FieldEquiv
public import PaperLib.AlgebraicTopology.RationalHomotopy.SphereHomotopy
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2311_11320.Defs
import Mathlib.Analysis.Convex.Contractible

/-!
# Topological Künneth Betti Numbers of Product Manifolds and Spheres

This module formalizes the topological singular-homology Betti-number identities for products of
circles $T^1$ (`Circle`) and closed unit intervals $B^1 = [0, 1] \subset \mathbb{R}$
(`unitInterval`), as well as the total Betti-number identities for $D$-dimensional spheres,
cylinders, tori, and hypercubes, from Jun Yumoto and Tatsuhiro Misumi, *"Equivalence of lattice
operators and graph matrices"* (`arXiv:2311.11320v1`), under standard Lean axioms.

Every manifold is represented as a genuine topological space equipped with its standard Euclidean
or product topology, and all Betti numbers are genuine rational singular homology ranks
`TauCeti.bettiNumber ℚ`.

## Main declarations

- `Papers.arxiv_2311_11320.factorManifold`: one-dimensional factor manifold assigning `Circle`
  ($T^1$) to `true` and `unitInterval` ($B^1 = [0, 1]$) to `false`.
- `Papers.arxiv_2311_11320.contractibleSpace_unitInterval`,
  `Papers.arxiv_2311_11320.hasFiniteRationalHomology_factorManifold`: contractibility of $B^1$
  and finite rational singular homology of both 1D factors.
- `Papers.arxiv_2311_11320.bettiNumber_circle`,
  `Papers.arxiv_2311_11320.bettiNumber_unitInterval`,
  `Papers.arxiv_2311_11320.bettiNumber_factorManifold`,
  `Papers.arxiv_2311_11320.bettiNumber_zero_add_one_factorManifold`: explicit singular Betti
  numbers of $T^1$ and $B^1$.
- `Papers.arxiv_2311_11320.productManifold`, `Papers.arxiv_2311_11320.cycleFactorCount`,
  `Papers.arxiv_2311_11320.hasFiniteRationalHomology_productManifold`: $D$-dimensional product
  manifold $M = \prod_{\mu=1}^D M_\mu$ and circle-factor count $d = |S_{\mathrm{circ}}|$.
- `Papers.arxiv_2311_11320.bettiNumber_productManifold_eq_kunneth_sum`,
  `Papers.arxiv_2311_11320.prod_bettiNumber_factorManifold_fin_two`,
  `Papers.arxiv_2311_11320.kunneth_sum_eq_choose`,
  `Papers.arxiv_2311_11320.bettiNumber_productManifold_eq_choose`: Künneth decomposition over
  degree tuples in $\{0, 1\}^D$ and explicit binomial formula $\beta_r(M) = \binom{d}{r}$.
- `Papers.arxiv_2311_11320.sum_bettiNumber_productManifold`,
  `Papers.arxiv_2311_11320.totalRationalBetti_productManifold`,
  `Papers.arxiv_2311_11320.prod_bettiNumber_zero_add_one_factorManifold`,
  `Papers.arxiv_2311_11320.prod_bettiNumber_zero_add_one_eq_sum_bettiNumber_productManifold`:
  total Betti sum $\sum_{r=0}^D \beta_r(M) = 2^d$ and its factorization into 1D Betti sums.
- `Papers.arxiv_2311_11320.sum_bettiNumber_sphere`,
  `Papers.arxiv_2311_11320.cylinderFactors`,
  `Papers.arxiv_2311_11320.sum_bettiNumber_cylinder`,
  `Papers.arxiv_2311_11320.sum_bettiNumber_cylinder_eq_sphere`: total Betti sum $= 2$ for the
  $D$-dimensional sphere $S^D$ and the $D$-dimensional cylinder $T^1 \times (B^1)^{D-1}$
  ($D \ge 1$).

## Source correspondence

- `draft_lesson.tex`:
  - Section 3.2.3, Eq. (37) & Eqs. (`\ref{eq:sum_betti}`)–(`\ref{eq:thm5-6}`) (Eqs. (47)–(48))
    (lines 977–990, 1161–1197):
    `bettiNumber_zero_add_one_factorManifold`, `prod_bettiNumber_zero_add_one_factorManifold`,
    `sum_bettiNumber_productManifold`,
    `prod_bettiNumber_zero_add_one_eq_sum_bettiNumber_productManifold`.
  - Section 5 (lines 1367–1376): `cylinderFactors`, `sum_bettiNumber_sphere`,
    `sum_bettiNumber_cylinder`, `sum_bettiNumber_cylinder_eq_sphere`.
  - Appendix A.3, Eq. (`\ref{app:Kunneth}`) & Eqs. (A15)–(A18) (lines 1618–1680):
    `factorManifold`, `productManifold`, `cycleFactorCount`, `card_lineFactors_eq_sub`,
    `bettiNumber_circle`, `bettiNumber_unitInterval`,
    `bettiNumber_productManifold_eq_kunneth_sum`, `prod_bettiNumber_factorManifold_fin_two`,
    `kunneth_sum_eq_choose`, `bettiNumber_productManifold_eq_choose`,
    `sum_bettiNumber_productManifold`.
-/

public section

namespace Papers.arxiv_2311_11320

open Finset Function PaperLib.AlgebraicTopology.RationalHomotopy

/-! ### 1. One-Dimensional Factor Manifolds $T^1$ and $B^1$ -/

section OneDimFactors

/-- The one-dimensional topological factor manifold $M_\mu \in \{T^1, B^1\}$ associated with a
boolean boundary-condition flag: `true` selects the circle $T^1$ (`Circle`, periodic boundary
conditions) and `false` selects the closed unit interval $B^1 = [0, 1] \subset \mathbb{R}$
(`unitInterval`, open boundary conditions). -/
@[expose]
def factorManifold : Bool → Type
  | true => Circle
  | false => unitInterval

theorem factorManifold_def :
    factorManifold = fun b ↦ match b with | true => Circle | false => unitInterval := by
  rfl

@[simp, grind =]
theorem factorManifold_true : factorManifold true = Circle := by
  rfl

@[simp, grind =]
theorem factorManifold_false : factorManifold false = unitInterval := by
  rfl

/-- Topological space structure on `factorManifold b`, coinciding with the standard topology on
`Circle` for `b = true` and the subspace topology on `unitInterval` for `b = false`. -/
instance instTopologicalSpaceFactorManifold : (b : Bool) → TopologicalSpace (factorManifold b)
  | true => inferInstanceAs (TopologicalSpace Circle)
  | false => inferInstanceAs (TopologicalSpace unitInterval)

/-- The closed unit interval $B^1 = [0, 1] \subset \mathbb{R}$ is contractible, being a nonempty
convex subset of $\mathbb{R}$. -/
theorem contractibleSpace_unitInterval : ContractibleSpace unitInterval :=
  Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- Path-connectedness of each one-dimensional factor manifold $T^1$ and $B^1$. -/
instance instPathConnectedSpaceFactorManifold :
    (b : Bool) → PathConnectedSpace (factorManifold b)
  | true => isRationallyElliptic_circle.pathConnectedSpace
  | false =>
    let _ : ContractibleSpace unitInterval := contractibleSpace_unitInterval
    inferInstanceAs (PathConnectedSpace unitInterval)

/-- Both one-dimensional factor manifolds $T^1$ and $B^1$ have finite rational singular
homology. -/
theorem hasFiniteRationalHomology_factorManifold (b : Bool) :
    HasFiniteRationalHomology (factorManifold b) := by
  cases b
  · have : ContractibleSpace unitInterval := contractibleSpace_unitInterval
    exact hasFiniteRationalHomology_of_contractibleSpace unitInterval
  · exact hasFiniteRationalHomology_circle

/-- The rational singular Betti numbers of the circle $T^1$ are $1$ in degrees $0$ and $1$, and
$0$ in all higher degrees. -/
theorem bettiNumber_circle (r : ℕ) :
    TauCeti.bettiNumber ℚ Circle r = if r = 0 ∨ r = 1 then 1 else 0 :=
  bettiNumber_rat_circle r

/-- The rational singular Betti numbers of the closed unit interval $B^1 = [0, 1]$ are $1$ in
degree $0$ and $0$ in all positive degrees. -/
theorem bettiNumber_unitInterval (r : ℕ) :
    TauCeti.bettiNumber ℚ unitInterval r = if r = 0 then 1 else 0 := by
  have : ContractibleSpace unitInterval := contractibleSpace_unitInterval
  exact bettiNumber_of_contractibleSpace unitInterval r

/-- Explicit rational singular Betti numbers of the one-dimensional factor manifold
`factorManifold b` in every degree $r \in \mathbb{N}$. -/
theorem bettiNumber_factorManifold (b : Bool) (r : ℕ) :
    TauCeti.bettiNumber ℚ (factorManifold b) r =
      if b then (if r = 0 ∨ r = 1 then 1 else 0) else (if r = 0 then 1 else 0) := by
  cases b
  · exact bettiNumber_unitInterval r
  · exact bettiNumber_circle r

/-- For any one-dimensional factor manifold $M_\mu \in \{T^1, B^1\}$, all singular Betti numbers
in degrees $r \ge 2$ vanish. -/
theorem bettiNumber_factorManifold_eq_zero_of_two_le (b : Bool) {r : ℕ} (hr : 2 ≤ r) :
    TauCeti.bettiNumber ℚ (factorManifold b) r = 0 := by
  rw [bettiNumber_factorManifold]
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  cases b <;> simp [hr0, hr1]

/-- The sum $\beta_0(M_\mu) + \beta_1(M_\mu)$ of the zeroth and first singular Betti numbers of a
one-dimensional factor manifold equals $2$ for $T^1$ and $1$ for $B^1$. -/
theorem bettiNumber_zero_add_one_factorManifold (b : Bool) :
    TauCeti.bettiNumber ℚ (factorManifold b) 0 +
      TauCeti.bettiNumber ℚ (factorManifold b) 1 = if b then 2 else 1 := by
  rw [bettiNumber_factorManifold, bettiNumber_factorManifold]
  cases b <;> simp

/-- The total rational Betti number of `factorManifold b` equals $2$ for $T^1$ and $1$ for
$B^1$. -/
@[simp]
theorem totalRationalBetti_factorManifold (b : Bool) :
    totalRationalBetti (factorManifold b) = if b then 2 else 1 := by
  cases b
  · have : ContractibleSpace unitInterval := contractibleSpace_unitInterval
    exact totalRationalBetti_of_contractibleSpace unitInterval
  · exact totalRationalBetti_circle

end OneDimFactors

/-! ### 2. $D$-Dimensional Product Manifolds and Künneth Betti Numbers -/

section ProductManifoldKunneth

/-- The $D$-dimensional topological product manifold $M = \prod_{\mu=1}^D M_\mu$, where each
factor $M_\mu$ is $T^1$ (`Circle`) if `isCycle μ = true` and $B^1$ (`unitInterval`) if
`isCycle μ = false`. -/
@[expose]
def productManifold {D : ℕ} (isCycle : Fin D → Bool) : Type :=
  ∀ μ : Fin D, factorManifold (isCycle μ)

theorem productManifold_def {D : ℕ} (isCycle : Fin D → Bool) :
    productManifold isCycle = ∀ μ : Fin D, factorManifold (isCycle μ) := by
  rfl

/-- Product topological space structure on `productManifold isCycle`. -/
instance instTopologicalSpaceProductManifold {D : ℕ} (isCycle : Fin D → Bool) :
    TopologicalSpace (productManifold isCycle) :=
  inferInstanceAs (TopologicalSpace (∀ μ : Fin D, factorManifold (isCycle μ)))

/-- Path-connectedness of the $D$-dimensional product manifold `productManifold isCycle`. -/
instance instPathConnectedSpaceProductManifold {D : ℕ} (isCycle : Fin D → Bool) :
    PathConnectedSpace (productManifold isCycle) :=
  inferInstanceAs (PathConnectedSpace (∀ μ : Fin D, factorManifold (isCycle μ)))

/-- The number $d = |S_{\mathrm{circ}}|$ of circle ($T^1$) factors in the $D$-dimensional product
manifold specified by `isCycle : Fin D → Bool`. -/
def cycleFactorCount {D : ℕ} (isCycle : Fin D → Bool) : ℕ :=
  (Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true)).card

theorem cycleFactorCount_def {D : ℕ} (isCycle : Fin D → Bool) :
    cycleFactorCount isCycle =
      (Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true)).card := by
  rfl

/-- The number $d$ of circle factors in a $D$-dimensional product manifold satisfies $d \le D$. -/
theorem cycleFactorCount_le {D : ℕ} (isCycle : Fin D → Bool) :
    cycleFactorCount isCycle ≤ D := by
  have h := Finset.card_le_univ (Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true))
  rwa [Fintype.card_fin, ← cycleFactorCount_def] at h

/-- The number $|S_{\mathrm{line}}|$ of interval ($B^1$) factors equals $D - d$, where
$d = |S_{\mathrm{circ}}|$ is `cycleFactorCount isCycle`. -/
theorem card_lineFactors_eq_sub {D : ℕ} (isCycle : Fin D → Bool) :
    (Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = false)).card =
      D - cycleFactorCount isCycle := by
  have hsum :
      cycleFactorCount isCycle +
        (Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = false)).card = D := by
    rw [cycleFactorCount_def, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : (∑ x : Fin D, ((if isCycle x = true then 1 else 0) +
        if isCycle x = false then 1 else 0)) = ∑ _x : Fin D, 1 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases isCycle x <;> simp
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

@[simp, grind =]
theorem cycleFactorCount_zero (isCycle : Fin 0 → Bool) :
    cycleFactorCount isCycle = 0 := by
  simp [cycleFactorCount_def]

theorem cycleFactorCount_succ {D : ℕ} (isCycle : Fin (D + 1) → Bool) :
    cycleFactorCount isCycle =
      (if isCycle 0 then 1 else 0) + cycleFactorCount (isCycle ∘ Fin.succ) := by
  simp only [cycleFactorCount_def, Finset.card_filter, Fin.sum_univ_succ, Function.comp_apply]

/-- Every $D$-dimensional product manifold $M = \prod_{\mu=1}^D M_\mu$ of circles and intervals
has finite rational singular homology. -/
theorem hasFiniteRationalHomology_productManifold {D : ℕ} (isCycle : Fin D → Bool) :
    HasFiniteRationalHomology (productManifold isCycle) :=
  HasFiniteRationalHomology.pi
    (fun μ ↦ hasFiniteRationalHomology_factorManifold (isCycle μ))

/-- Homeomorphism splitting the initial factor `X 0` from a product over `Fin (D + 1)`. -/
private def piFinSuccHomeomorph {D : ℕ} (X : Fin (D + 1) → Type*)
    [∀ μ, TopologicalSpace (X μ)] :
    (∀ μ, X μ) ≃ₜ X 0 × (∀ i : Fin D, X i.succ) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    ext μ
    cases μ using Fin.cases <;> rfl
  right_inv p := by
    ext <;> rfl
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun :=
    continuous_pi fun μ ↦ by
      cases μ using Fin.cases with
      | zero => exact continuous_fst
      | succ i => exact (continuous_apply i).comp continuous_snd

/-- Equivalence between `Fin (D + 1) → α` and `α × (Fin D → α)` via `Fin.cons`. -/
private def finSuccFunEquiv (D : ℕ) (α : Type*) :
    (Fin (D + 1) → α) ≃ α × (Fin D → α) where
  toFun f := (f 0, f ∘ Fin.succ)
  invFun p := @Fin.cons D (fun _ ↦ α) p.1 p.2
  left_inv f := by
    ext μ
    cases μ using Fin.cases <;> rfl
  right_inv p := by
    ext <;> rfl

/-- Helper factoring out the head factor `Fin.cons a tail` in the Künneth degree-tuple sum when
`a.val + k = r`. -/
private lemma sum_tail_fin_cons {D : ℕ} (isCycle : Fin (D + 1) → Bool)
    (a : Fin 2) (k r : ℕ) (hak : a.val + k = r) :
    (∑ tail : Fin D → Fin 2,
      if (∑ μ : Fin (D + 1), (@Fin.cons D (fun _ ↦ Fin 2) a tail μ).val) = r then
        ∏ μ : Fin (D + 1),
          TauCeti.bettiNumber ℚ (factorManifold (isCycle μ))
            (@Fin.cons D (fun _ ↦ Fin 2) a tail μ).val
      else 0) =
    TauCeti.bettiNumber ℚ (factorManifold (isCycle 0)) a.val *
      ∑ tail ∈ (Finset.univ : Finset (Fin D → Fin 2)).filter
          (fun tail ↦ (∑ i : Fin D, (tail i).val) = k),
        ∏ i : Fin D,
          TauCeti.bettiNumber ℚ (factorManifold ((isCycle ∘ Fin.succ) i)) (tail i).val := by
  rw [sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun tail _ ↦ ?_
  rw [Fin.sum_univ_succ, Fin.cons_zero]
  have hsum :
      (∑ i : Fin D, (@Fin.cons D (fun _ ↦ Fin 2) a tail i.succ).val) =
        ∑ i : Fin D, (tail i).val := rfl
  rw [hsum]
  have hcond : (a.val + ∑ i : Fin D, (tail i).val = r) ↔
      (∑ i : Fin D, (tail i).val = k) := by
    omega
  by_cases hc : ∑ i : Fin D, (tail i).val = k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond.mpr hc) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hc h, Fin.prod_univ_succ, Fin.cons_zero]
    rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hcond.mp h) hc,
      ite_eq_right_iff.mpr fun h ↦ absurd h hc, mul_zero]

/-- Künneth decomposition of the $r$-th rational singular Betti number of the $D$-dimensional
product manifold $M = \prod_{\mu=1}^D M_\mu$ as a sum over degree tuples
$(r_1, \dots, r_D) \in \{0, 1\}^D$ summing to $r$. -/
theorem bettiNumber_productManifold_eq_kunneth_sum {D : ℕ} (isCycle : Fin D → Bool) (r : ℕ) :
    TauCeti.bettiNumber ℚ (productManifold isCycle) r =
      ∑ r_vec ∈ (Finset.univ : Finset (Fin D → Fin 2)).filter
        (fun r_vec ↦ (∑ μ : Fin D, (r_vec μ).val) = r),
        ∏ μ : Fin D, TauCeti.bettiNumber ℚ (factorManifold (isCycle μ)) (r_vec μ).val := by
  induction D generalizing r with
  | zero =>
    let _ : Unique (productManifold isCycle) :=
      inferInstanceAs (Unique (∀ μ : Fin 0, factorManifold (isCycle μ)))
    rw [bettiNumber_of_contractibleSpace (productManifold isCycle) r]
    rcases eq_or_ne r 0 with rfl | hr
    · have hfilter : (Finset.univ : Finset (Fin 0 → Fin 2)).filter
          (fun r_vec ↦ (∑ μ : Fin 0, (r_vec μ).val) = 0) = Finset.univ := by
        ext r_vec
        simp
      rw [hfilter]
      simp
    · have hfilter : (Finset.univ : Finset (Fin 0 → Fin 2)).filter
          (fun r_vec ↦ (∑ μ : Fin 0, (r_vec μ).val) = r) = ∅ := by
        ext r_vec
        simp [hr.symm]
      rw [hfilter, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  | succ D ih =>
    let e := piFinSuccHomeomorph (fun μ : Fin (D + 1) ↦ factorManifold (isCycle μ))
    have hbetti : TauCeti.bettiNumber ℚ (productManifold isCycle) r =
        TauCeti.bettiNumber ℚ
          (factorManifold (isCycle 0) × productManifold (isCycle ∘ Fin.succ)) r :=
      e.toHomotopyEquiv.bettiNumber_eq ℚ r
    rw [hbetti, TauCeti.bettiNumber_prod ℚ (factorManifold (isCycle 0))
      (productManifold (isCycle ∘ Fin.succ))
      (hasFiniteRationalHomology_factorManifold (isCycle 0)).finite
      (hasFiniteRationalHomology_productManifold (isCycle ∘ Fin.succ)).finite r]
    rw [sum_filter, ← Equiv.sum_comp (finSuccFunEquiv D (Fin 2)).symm]
    simp only [finSuccFunEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases r with _ | m
    · rw [Finset.sum_range_one, Nat.sub_zero, sum_tail_fin_cons isCycle 0 0 0 rfl,
        ← ih (isCycle ∘ Fin.succ) 0, Fin.val_zero]
      have hzero : (∑ tail : Fin D → Fin 2,
          if (∑ μ : Fin (D + 1), (@Fin.cons D (fun _ ↦ Fin 2) 1 tail μ).val) = 0 then
            ∏ μ : Fin (D + 1),
              TauCeti.bettiNumber ℚ (factorManifold (isCycle μ))
                (@Fin.cons D (fun _ ↦ Fin 2) 1 tail μ).val
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun tail _ ↦ ?_
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        exact ite_eq_right_iff.mpr fun h ↦ by simp at h
      rw [hzero, add_zero]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hvanish : (∑ k ∈ Finset.range m,
          TauCeti.bettiNumber ℚ (factorManifold (isCycle 0)) (k + 1 + 1) *
            TauCeti.bettiNumber ℚ (productManifold (isCycle ∘ Fin.succ))
              (m + 1 - (k + 1 + 1))) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [bettiNumber_factorManifold_eq_zero_of_two_le (isCycle 0) (by omega), zero_mul]
      rw [hvanish, zero_add, Nat.sub_zero, Nat.add_sub_cancel_right]
      rw [sum_tail_fin_cons isCycle 0 (m + 1) (m + 1) (zero_add (m + 1)),
        ← ih (isCycle ∘ Fin.succ) (m + 1),
        sum_tail_fin_cons isCycle 1 m (m + 1) (Nat.one_add m),
        ← ih (isCycle ∘ Fin.succ) m, zero_add, Fin.val_zero, Fin.val_one]
      exact add_comm _ _

/-- For any degree tuple $r \in \{0, 1\}^D$, the product $\prod_{\mu=1}^D \beta_{r_\mu}(M_\mu)$
equals $1$ if $r_\mu = 0$ on every interval factor $M_\mu = B^1$, and $0$ otherwise. -/
theorem prod_bettiNumber_factorManifold_fin_two {D : ℕ} (isCycle : Fin D → Bool)
    (r_vec : Fin D → Fin 2) :
    (∏ μ : Fin D, TauCeti.bettiNumber ℚ (factorManifold (isCycle μ)) (r_vec μ).val) =
      if ∀ μ : Fin D, isCycle μ = false → r_vec μ = 0 then 1 else 0 := by
  have hfac : ∀ μ : Fin D,
      TauCeti.bettiNumber ℚ (factorManifold (isCycle μ)) (r_vec μ).val =
        if isCycle μ = false → r_vec μ = 0 then 1 else 0 := by
    intro μ
    rw [bettiNumber_factorManifold]
    have hlt : (r_vec μ).val < 2 := (r_vec μ).isLt
    cases isCycle μ
    · have hz : (r_vec μ).val = 0 ↔ r_vec μ = 0 := (Fin.ext_iff (a := r_vec μ) (b := 0)).symm
      simp [hz]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (r_vec μ).val = 0 ∨ (r_vec μ).val = 1) h]
      simp
  simp_rw [hfac]
  by_cases hall : ∀ μ : Fin D, isCycle μ = false → r_vec μ = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    exact Finset.prod_eq_one fun μ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall μ) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    push Not at hall
    obtain ⟨μ₀, hμ₀, hr₀⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ μ₀) ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h hμ₀) hr₀

/-- Combinatorial evaluation of the Künneth sum over $\{0, 1\}^D$: counting $r$-element subsets of
the circle-factor index set $S_{\mathrm{circ}}$ yields $\binom{d}{r}$. -/
theorem kunneth_sum_eq_choose {D : ℕ} (isCycle : Fin D → Bool) (r : ℕ) :
    (∑ r_vec ∈ (Finset.univ : Finset (Fin D → Fin 2)).filter
        (fun r_vec ↦ (∑ μ : Fin D, (r_vec μ).val) = r),
      ∏ μ : Fin D, TauCeti.bettiNumber ℚ (factorManifold (isCycle μ)) (r_vec μ).val) =
      Nat.choose (cycleFactorCount isCycle) r := by
  simp_rw [prod_bettiNumber_factorManifold_fin_two]
  rw [← Finset.card_filter]
  let S_circ : Finset (Fin D) := Finset.univ.filter (fun μ : Fin D ↦ isCycle μ = true)
  have hcard :
      (((Finset.univ : Finset (Fin D → Fin 2)).filter
          (fun r_vec ↦ (∑ μ : Fin D, (r_vec μ).val) = r)).filter
        (fun r_vec ↦ ∀ μ : Fin D, isCycle μ = false → r_vec μ = 0)).card =
      (S_circ.powersetCard r).card := by
    symm
    refine Finset.card_bij (fun T _ μ ↦ if μ ∈ T then (1 : Fin 2) else 0) ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, fun μ hfalse ↦ ?_⟩
      · have hval : (∑ μ : Fin D, (if μ ∈ T then (1 : Fin 2) else 0).val) =
            ∑ μ : Fin D, if μ ∈ T then 1 else 0 :=
          Finset.sum_congr rfl fun μ _ ↦ by split_ifs <;> rfl
        rw [hval, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hTcard]
      · have hnot : μ ∉ T := fun hmem ↦ by
          have hsc := Finset.mem_filter.mp (hTsub hmem)
          exact Bool.false_ne_true (hfalse ▸ hsc.2)
        simp [hnot]
    · intro T₁ _ T₂ _ heq
      ext μ
      have hμ := congrFun heq μ
      by_cases h1 : μ ∈ T₁ <;> by_cases h2 : μ ∈ T₂ <;> simp_all
    · intro r_vec hr
      rcases (Finset.mem_filter.mp hr) with ⟨hr1, hline⟩
      have hsum := (Finset.mem_filter.mp hr1).2
      refine ⟨Finset.univ.filter (fun μ : Fin D ↦ r_vec μ = 1), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨fun μ hμ ↦ ?_, ?_⟩
        · rw [Finset.mem_filter] at hμ ⊢
          refine ⟨Finset.mem_univ μ, ?_⟩
          cases hcy : isCycle μ
          · exact False.elim (Fin.zero_ne_one (hline μ hcy ▸ hμ.2))
          · rfl
        · rw [Finset.card_filter]
          have hval : (∑ x : Fin D, if r_vec x = 1 then 1 else 0) =
              ∑ x : Fin D, (r_vec x).val := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hx : (r_vec x).val < 2 := (r_vec x).isLt
            rcases eq_or_ne (r_vec x) 1 with h1 | h1
            · simp [h1]
            · have hx0 : (r_vec x).val = 0 := by
                have hne1 : (r_vec x).val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
                omega
              simp [h1, hx0]
          rw [hval, hsum]
      · ext μ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx : (r_vec μ).val < 2 := (r_vec μ).isLt
        rcases eq_or_ne (r_vec μ) 1 with h1 | h1
        · simp [h1]
        · have hx0 : r_vec μ = 0 := Fin.ext (by
            have hne1 : (r_vec μ).val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
            omega)
          simp [hx0]
  rw [hcard, Finset.card_powersetCard, cycleFactorCount_def]

/-- Explicit binomial formula for the $r$-th rational singular Betti number of the $D$-dimensional
product manifold $M = \prod_{\mu=1}^D M_\mu$ with $d = |S_{\mathrm{circ}}|$ circle factors:
$\beta_r(M) = \binom{d}{r}$. -/
theorem bettiNumber_productManifold_eq_choose {D : ℕ} (isCycle : Fin D → Bool) (r : ℕ) :
    TauCeti.bettiNumber ℚ (productManifold isCycle) r =
      Nat.choose (cycleFactorCount isCycle) r := by
  rw [bettiNumber_productManifold_eq_kunneth_sum, kunneth_sum_eq_choose]

/-- Vanishing of the $r$-th rational singular Betti number of `productManifold isCycle` above the
number of circle factors $d$. -/
theorem bettiNumber_productManifold_eq_zero_of_lt {D r : ℕ} (isCycle : Fin D → Bool)
    (hr : cycleFactorCount isCycle < r) :
    TauCeti.bettiNumber ℚ (productManifold isCycle) r = 0 := by
  rw [bettiNumber_productManifold_eq_choose]
  exact Nat.choose_eq_zero_of_lt hr

/-! ### 3. Total Betti Sums and One-Dimensional Betti Factorizations -/

/-- The sum of the rational singular Betti numbers $\sum_{r=0}^D \beta_r(M)$ of a $D$-dimensional
product manifold $M$ with $d$ circle factors and $D - d$ interval factors equals $2^d$. -/
theorem sum_bettiNumber_productManifold {D : ℕ} (isCycle : Fin D → Bool) :
    ∑ r ∈ Finset.range (D + 1), TauCeti.bettiNumber ℚ (productManifold isCycle) r =
      2 ^ cycleFactorCount isCycle := by
  simp_rw [bettiNumber_productManifold_eq_choose]
  have hsub : Finset.range (cycleFactorCount isCycle + 1) ⊆ Finset.range (D + 1) :=
    Finset.range_mono (Nat.succ_le_succ (cycleFactorCount_le isCycle))
  rw [← Finset.sum_subset hsub]
  · exact Nat.sum_range_choose (cycleFactorCount isCycle)
  · intro r _ hrnot
    rw [Finset.mem_range, not_lt] at hrnot
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- The global total rational Betti number `TauCeti.totalRationalBetti` of `productManifold isCycle`
coincides with the finite sum over degrees $0 \le r \le D$. -/
theorem totalRationalBetti_productManifold_eq_sum_range {D : ℕ} (isCycle : Fin D → Bool) :
    totalRationalBetti (productManifold isCycle) =
      ∑ r ∈ Finset.range (D + 1), TauCeti.bettiNumber ℚ (productManifold isCycle) r := by
  rw [totalRationalBetti_def]
  refine finsum_eq_sum_of_support_subset _ fun r hr ↦ ?_
  rw [Function.mem_support] at hr
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hge
  have := cycleFactorCount_le isCycle
  exact hr (bettiNumber_productManifold_eq_zero_of_lt isCycle (by omega))

/-- The total rational Betti number `totalRationalBetti` of a $D$-dimensional product
manifold with $d$ circle factors equals $2^d$. -/
@[simp]
theorem totalRationalBetti_productManifold {D : ℕ} (isCycle : Fin D → Bool) :
    totalRationalBetti (productManifold isCycle) = 2 ^ cycleFactorCount isCycle := by
  rw [totalRationalBetti_productManifold_eq_sum_range, sum_bettiNumber_productManifold]

/-- The product $\prod_{\mu=1}^D (\beta_0(M_\mu) + \beta_1(M_\mu))$ of the one-dimensional Betti
sums over all factor manifolds equals $2^d$. -/
theorem prod_bettiNumber_zero_add_one_factorManifold {D : ℕ} (isCycle : Fin D → Bool) :
    (∏ μ : Fin D,
      (TauCeti.bettiNumber ℚ (factorManifold (isCycle μ)) 0 +
        TauCeti.bettiNumber ℚ (factorManifold (isCycle μ)) 1)) =
      2 ^ cycleFactorCount isCycle := by
  simp_rw [bettiNumber_zero_add_one_factorManifold]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, cycleFactorCount_def]

/-- Equivalence between the product of one-dimensional Betti sums
$\prod_{\mu=1}^D (\beta_0(M_\mu) + \beta_1(M_\mu))$ and the total Betti sum
$\sum_{r=0}^D \beta_r(M)$ of the $D$-dimensional product manifold $M$. -/
theorem prod_bettiNumber_zero_add_one_eq_sum_bettiNumber_productManifold
    {D : ℕ} (isCycle : Fin D → Bool) :
    (∏ μ : Fin D,
      (TauCeti.bettiNumber ℚ (factorManifold (isCycle μ)) 0 +
        TauCeti.bettiNumber ℚ (factorManifold (isCycle μ)) 1)) =
      ∑ r ∈ Finset.range (D + 1), TauCeti.bettiNumber ℚ (productManifold isCycle) r := by
  rw [prod_bettiNumber_zero_add_one_factorManifold, sum_bettiNumber_productManifold]

end ProductManifoldKunneth

/-! ### 4. Spheres, Cylinders, Tori, and Hypercubes -/

section SpheresAndSpecialManifolds

/-- For every $D \ge 1$, the sum of the rational singular Betti numbers
$\sum_{r=0}^D \beta_r(S^D)$ of the $D$-dimensional Euclidean unit sphere
$S^D \subset \mathbb{R}^{D+1}$ equals $2$. -/
theorem sum_bettiNumber_sphere {D : ℕ} (hD : 1 ≤ D) :
    ∑ r ∈ Finset.range (D + 1),
      TauCeti.bettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) r = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  simp_rw [TauCeti.bettiNumber_sphere ℚ (Nat.succ_pos m)]
  rw [Finset.sum_range_succ]
  have htop : (if m + 1 = 0 ∨ m + 1 = m + 1 then 1 else 0) = 1 := by simp
  have hlow : (∑ r ∈ Finset.range (m + 1), if r = 0 ∨ r = m + 1 then 1 else 0) = 1 := by
    rw [Finset.sum_range_succ']
    have hrest : (∑ k ∈ Finset.range m, if k + 1 = 0 ∨ k + 1 = m + 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_ne : k ≠ m := Nat.ne_of_lt (Finset.mem_range.mp hk)
      simp [hk_ne]
    rw [hrest, zero_add]
    simp
  rw [hlow, htop]

/-- Boundary-condition profile `Fin D → Bool` for the $D$-dimensional topological cylinder
$T^1 \times B^1 \times \cdots \times B^1$, having $T^1$ in the first coordinate (`μ.val = 0`) and
$B^1$ in all remaining coordinates. -/
def cylinderFactors (D : ℕ) : Fin D → Bool := fun μ ↦ decide (μ.val = 0)

theorem cylinderFactors_def (D : ℕ) : cylinderFactors D = fun μ ↦ decide (μ.val = 0) := by rfl

@[simp, grind =]
theorem cylinderFactors_apply {D : ℕ} (μ : Fin D) :
    cylinderFactors D μ = decide (μ.val = 0) := by rfl

/-- For $D \ge 1$, the $D$-dimensional cylinder $T^1 \times (B^1)^{D-1}$ has exactly one circle
factor ($d = 1$). -/
theorem cycleFactorCount_cylinderFactors {D : ℕ} (hD : 1 ≤ D) :
    cycleFactorCount (cylinderFactors D) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  rw [cycleFactorCount_succ, cylinderFactors_apply]
  have htail : cycleFactorCount (cylinderFactors (m + 1) ∘ Fin.succ) = 0 := by
    rw [cycleFactorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp [cylinderFactors_apply]
  rw [htail]
  simp

/-- For every $D \ge 1$, the sum of the rational singular Betti numbers of the $D$-dimensional
cylinder $T^1 \times (B^1)^{D-1}$ equals $2$. -/
theorem sum_bettiNumber_cylinder {D : ℕ} (hD : 1 ≤ D) :
    ∑ r ∈ Finset.range (D + 1),
      TauCeti.bettiNumber ℚ (productManifold (cylinderFactors D)) r = 2 := by
  rw [sum_bettiNumber_productManifold, cycleFactorCount_cylinderFactors hD, pow_one]

/-- For every $D \ge 1$, the total Betti sum of the $D$-dimensional cylinder
$T^1 \times (B^1)^{D-1}$ equals the total Betti sum of the $D$-dimensional sphere $S^D$. -/
theorem sum_bettiNumber_cylinder_eq_sphere {D : ℕ} (hD : 1 ≤ D) :
    ∑ r ∈ Finset.range (D + 1),
      TauCeti.bettiNumber ℚ (productManifold (cylinderFactors D)) r =
    ∑ r ∈ Finset.range (D + 1),
      TauCeti.bettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) r := by
  rw [sum_bettiNumber_cylinder hD, sum_bettiNumber_sphere hD]

/-- Boundary-condition profile `Fin D → Bool` for the $D$-dimensional torus $(T^1)^D$. -/
def torusFactors (D : ℕ) : Fin D → Bool := fun _ ↦ true

theorem torusFactors_def (D : ℕ) : torusFactors D = fun _ ↦ true := by rfl

@[simp, grind =]
theorem torusFactors_apply {D : ℕ} (μ : Fin D) : torusFactors D μ = true := by rfl

@[simp, grind =]
theorem cycleFactorCount_torusFactors (D : ℕ) :
    cycleFactorCount (torusFactors D) = D := by
  simp [cycleFactorCount_def]

/-- The total Betti sum of the $D$-dimensional torus $(T^1)^D$ over $0 \le r \le D$ equals
$2^D$. -/
theorem sum_bettiNumber_torus (D : ℕ) :
    ∑ r ∈ Finset.range (D + 1),
      TauCeti.bettiNumber ℚ (productManifold (torusFactors D)) r = 2 ^ D := by
  rw [sum_bettiNumber_productManifold, cycleFactorCount_torusFactors]

/-- Boundary-condition profile `Fin D → Bool` for the $D$-dimensional hypercube $(B^1)^D$. -/
def cubeFactors (D : ℕ) : Fin D → Bool := fun _ ↦ false

theorem cubeFactors_def (D : ℕ) : cubeFactors D = fun _ ↦ false := by rfl

@[simp, grind =]
theorem cubeFactors_apply {D : ℕ} (μ : Fin D) : cubeFactors D μ = false := by rfl

@[simp, grind =]
theorem cycleFactorCount_cubeFactors (D : ℕ) :
    cycleFactorCount (cubeFactors D) = 0 := by
  simp [cycleFactorCount_def]

/-- The total Betti sum of the $D$-dimensional hypercube $(B^1)^D$ over $0 \le r \le D$ equals
$1$. -/
theorem sum_bettiNumber_cube (D : ℕ) :
    ∑ r ∈ Finset.range (D + 1),
      TauCeti.bettiNumber ℚ (productManifold (cubeFactors D)) r = 1 := by
  rw [sum_bettiNumber_productManifold, cycleFactorCount_cubeFactors, pow_zero]

end SpheresAndSpecialManifolds

end Papers.arxiv_2311_11320

end
