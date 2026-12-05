module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
public import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Univariate Hermite Interpolation, Divided Differences, and Error Sign Criteria

Formalizes univariate Newton--Hermite interpolation via smooth Hermite--Genocchi divided
differences, the generalized mean-value theorem, multiplicity derivative interpolation and
uniqueness (including explicit 2-node and 3-node cases), and the Hermite error formula and sign
criteria from Appendix A and Section 5 of Hardin and Tenpas, *Universally Optimal Periodic
Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.partialProd`: partial products $p_k(T; t) = \prod_{i < k} (t - t_i)$.
* `Papers.arxiv_2307_15822.hermiteDivDiff`, `Papers.arxiv_2307_15822.hermiteInterp`: smooth
  divided differences $f[t_0, \dots, t_m]$ via `Lagrange.hermiteGenocchi` and the Newton--Hermite
  interpolant $H_T(f)$.
* `Papers.arxiv_2307_15822.exists_iteratedDeriv_eq_factorial_mul_hermiteDivDiff`: generalized
  mean-value theorem $f^{(m)}(\xi) / m! = f[t_0, \dots, t_m]$.
* `Papers.arxiv_2307_15822.iteratedDeriv_eval_hermiteInterp_eq`,
  `Papers.arxiv_2307_15822.hermiteInterp_unique_of_deriv_eq`: multiplicity derivative matching
  and uniqueness of $H_T(f)$, with explicit 2-node and 3-node specializations
  (`Papers.arxiv_2307_15822.hermiteInterp_two_double`,
  `Papers.arxiv_2307_15822.hermiteInterp_three_double_right`,
  `Papers.arxiv_2307_15822.hermiteInterp_three_double_left`,
  `Papers.arxiv_2307_15822.hermiteInterp_three_distinct`).
* `Papers.arxiv_2307_15822.hermiteInterp_error_formula`,
  `Papers.arxiv_2307_15822.exists_hermiteInterp_error`,
  `Papers.arxiv_2307_15822.hermiteInterp_sub_nonneg_of_deriv_nonneg`,
  `Papers.arxiv_2307_15822.hermiteInterp_sub_nonneg_of_deriv_pos`,
  `Papers.arxiv_2307_15822.hermiteInterp_sub_pos_of_deriv_pos`: Hermite error formula, remainder
  expression, and sign corollaries.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Appendix A: `\eqref{parprod}`, `\eqref{HTf}`, `\eqref{genMVT}`,
  `\eqref{ErrForm}`, and the sign criteria for absolutely monotone functions.
* Section 5: 2-node and 3-node specializations for `leftboundary`,
  `rightboundary`, `t2<-1/2`, and `philemma`.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* Section 5, line 1469: writes $(t_2 + 1/2)^2$ instead of $(t_2 + 1/2)$ in
  $H_{\{-1/2, -1/2\}}(\tilde{f}_2)(t_2)$.
* Appendix A: line 1865 assumes $f \in C^m[a,b]$, whereas `\eqref{ErrForm}`
  requires $f \in C^{m+1}[a,b]$; line 1887 states strict sign characterization for weakly
  absolutely monotone $f$, whereas strictness requires $f^{(m+1)} > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

open Finset Polynomial
open scoped Polynomial

section PartialProducts

/-- The `k`-th Newton partial product `∏_{i < k} (X - C (nodes i))`. -/
noncomputable def partialProd {m : ℕ} (nodes : Fin (m + 1) → ℝ) (k : ℕ) (hk : k ≤ m + 1) :
    Polynomial ℝ :=
  ∏ i : Fin k, (Polynomial.X - Polynomial.C (nodes ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩))

/-- Unapplied definitional unfolding for `partialProd`. -/
theorem partialProd_def {m : ℕ} (nodes : Fin (m + 1) → ℝ) (k : ℕ) (hk : k ≤ m + 1) :
    partialProd nodes k hk =
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (nodes ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) := rfl

@[simp]
theorem eval_partialProd {m : ℕ} (nodes : Fin (m + 1) → ℝ) (k : ℕ) (hk : k ≤ m + 1) (t : ℝ) :
    (partialProd nodes k hk).eval t =
      ∏ i : Fin k, (t - nodes ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
  rw [partialProd_def, eval_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp

@[simp]
theorem partialProd_zero {m : ℕ} (nodes : Fin (m + 1) → ℝ) (hk : 0 ≤ m + 1) :
    partialProd nodes 0 hk = 1 := by
  rw [partialProd_def, Finset.prod_eq_one]; intro i; exact Fin.elim0 i

@[simp]
theorem partialProd_succ {m : ℕ} (nodes : Fin (m + 1) → ℝ) (k : ℕ) (hk : k + 1 ≤ m + 1) :
    partialProd nodes (k + 1) hk =
      partialProd nodes k (Nat.le_of_succ_le hk) *
        (Polynomial.X - Polynomial.C (nodes ⟨k, hk⟩)) := by
  rw [partialProd_def, partialProd_def, Fin.prod_univ_castSucc]; congr 1

/-- Every partial product `partialProd nodes k hk` is monic. -/
theorem monic_partialProd {m : ℕ} (nodes : Fin (m + 1) → ℝ) (k : ℕ) (hk : k ≤ m + 1) :
    (partialProd nodes k hk).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

@[simp]
theorem natDegree_partialProd {m : ℕ} (nodes : Fin (m + 1) → ℝ) (k : ℕ) (hk : k ≤ m + 1) :
    (partialProd nodes k hk).natDegree = k := by
  induction k with
  | zero => rw [partialProd_zero, natDegree_one]
  | succ k ih =>
    rw [partialProd_succ, Monic.natDegree_mul (monic_partialProd nodes k _) (monic_X_sub_C _),
      ih _, natDegree_X_sub_C]

private lemma partialProd_snoc {m : ℕ} (nodes : Fin (m + 1) → ℝ) (t : ℝ) {k : ℕ}
    (hk : k ≤ m + 1) :
    partialProd (Fin.snoc nodes t) k (Nat.le_succ_of_le hk) = partialProd nodes k hk := by
  rw [partialProd_def, partialProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ_of_le hk)⟩ : Fin (m + 2)) =
      Fin.castSucc ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := rfl
  rw [hi, Fin.snoc_castSucc]

private lemma continuous_coeff_partialProd {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m + 1) (d : ℕ),
      Continuous (fun y : Fin (m + 1) → ℝ ↦ (partialProd y k hk).coeff d)
  | 0, _, _ => by simp_rw [partialProd_zero]; exact continuous_const
  | k + 1, hk, d => by
    have hcoeff : ∀ y : Fin (m + 1) → ℝ, (partialProd y (k + 1) hk).coeff d =
        (if 0 < d then (partialProd y k (Nat.le_of_succ_le hk)).coeff (d - 1) else 0) -
          y ⟨k, hk⟩ * (partialProd y k (Nat.le_of_succ_le hk)).coeff d := fun y ↦ by
      rw [partialProd_succ, mul_sub, coeff_sub, coeff_mul_C]
      cases d <;> simp [mul_comm]
    simp_rw [hcoeff]
    refine Continuous.sub ?_ ((continuous_apply (⟨k, hk⟩ : Fin (m + 1))).mul
      (continuous_coeff_partialProd k (Nat.le_of_succ_le hk) d))
    split_ifs <;> [exact continuous_coeff_partialProd k _ _; exact continuous_const]

end PartialProducts

section HermiteInterpolation

/-- Smooth divided difference `f[t_0, ..., t_m]` via `Lagrange.hermiteGenocchi`. -/
noncomputable def hermiteDivDiff {m : ℕ} (f : ℝ → ℝ) (nodes : Fin (m + 1) → ℝ) : ℝ :=
  Lagrange.hermiteGenocchi m f nodes

/-- Unapplied definitional unfolding for `hermiteDivDiff`. -/
theorem hermiteDivDiff_def {m : ℕ} (f : ℝ → ℝ) :
    hermiteDivDiff (m := m) f = fun nodes ↦ Lagrange.hermiteGenocchi m f nodes := rfl

/-- Pointwise evaluation of `hermiteDivDiff` via `Lagrange.hermiteGenocchi`. -/
theorem hermiteDivDiff_apply {m : ℕ} (f : ℝ → ℝ) (nodes : Fin (m + 1) → ℝ) :
    hermiteDivDiff f nodes = Lagrange.hermiteGenocchi m f nodes := rfl

@[simp]
theorem hermiteDivDiff_zero (f : ℝ → ℝ) (nodes : Fin 1 → ℝ) :
    hermiteDivDiff f nodes = f (nodes 0) := by
  rw [hermiteDivDiff_apply, Lagrange.hermiteGenocchi_zero]

@[simp]
theorem hermiteDivDiff_const_nodes {m : ℕ} (f : ℝ → ℝ) (a : ℝ) :
    hermiteDivDiff f (fun _ : Fin (m + 1) ↦ a) = (m.factorial : ℝ)⁻¹ * iteratedDeriv m f a := by
  rw [hermiteDivDiff_apply, Lagrange.hermiteGenocchi_const_nodes, smul_eq_mul]

/-- Permutation symmetry of `hermiteDivDiff`. -/
theorem hermiteDivDiff_comp_perm {m : ℕ} (f : ℝ → ℝ) (nodes : Fin (m + 1) → ℝ)
    (σ : Equiv.Perm (Fin (m + 1))) :
    hermiteDivDiff f (nodes ∘ σ) = hermiteDivDiff f nodes := by
  rw [hermiteDivDiff_apply, hermiteDivDiff_apply, Lagrange.hermiteGenocchi_comp_perm]

/-- On pairwise distinct nodes in an open convex `U` where `f` is $C^m$, `hermiteDivDiff` agrees
with `Lagrange.dividedDiff`. -/
theorem hermiteDivDiff_eq_dividedDiff_of_contDiffOn {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U)
    {nodes : Fin (m + 1) → ℝ} (hnodes : ∀ i, nodes i ∈ U) (hinj : Function.Injective nodes) :
    hermiteDivDiff f nodes = Lagrange.dividedDiff nodes f := by
  rw [hermiteDivDiff_apply, Lagrange.dividedDiff_eq_hermiteGenocchi hU_open hU_conv hf hnodes hinj]

/-- The Newton--Hermite interpolating polynomial `H_T(f)` of `f` on `nodes : Fin (m + 1) → ℝ`. -/
noncomputable def hermiteInterp {m : ℕ} (f : ℝ → ℝ) (nodes : Fin (m + 1) → ℝ) : Polynomial ℝ :=
  ∑ k : Fin (m + 1),
    Polynomial.C (hermiteDivDiff f (fun i : Fin (k.1 + 1) ↦ nodes ⟨i.1, by omega⟩)) *
      partialProd nodes k.1 (by omega)

/-- Unapplied definitional unfolding for `hermiteInterp`. -/
theorem hermiteInterp_def {m : ℕ} (f : ℝ → ℝ) (nodes : Fin (m + 1) → ℝ) :
    hermiteInterp f nodes =
      ∑ k : Fin (m + 1),
        Polynomial.C (hermiteDivDiff f (fun i : Fin (k.1 + 1) ↦ nodes ⟨i.1, by omega⟩)) *
          partialProd nodes k.1 (by omega) := rfl

/-- Evaluates `hermiteInterp` as a Newton sum at `t : ℝ`. -/
theorem eval_hermiteInterp {m : ℕ} (f : ℝ → ℝ) (nodes : Fin (m + 1) → ℝ) (t : ℝ) :
    (hermiteInterp f nodes).eval t =
      ∑ k : Fin (m + 1),
        hermiteDivDiff f (fun i : Fin (k.1 + 1) ↦ nodes ⟨i.1, by omega⟩) *
          ∏ i : Fin k.1, (t - nodes ⟨i.1, by omega⟩) := by
  rw [hermiteInterp_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_partialProd]

@[simp]
theorem hermiteInterp_fin_zero (f : ℝ → ℝ) (nodes : Fin 1 → ℝ) :
    hermiteInterp f nodes = Polynomial.C (f (nodes 0)) := by
  rw [hermiteInterp_def, Fin.sum_univ_one]
  have h0 : (fun i : Fin 1 ↦ nodes ⟨i.1, by omega⟩) = nodes := funext fun i ↦ by
    fin_cases i; rfl
  change Polynomial.C (hermiteDivDiff f (fun i : Fin 1 ↦ nodes ⟨i.1, by omega⟩)) *
      partialProd nodes 0 (by omega) = Polynomial.C (f (nodes 0))
  rw [h0, hermiteDivDiff_zero, partialProd_zero, mul_one]

/-- Appending `t` adds the Newton correction `f[nodes, t] * partialProd nodes (m + 1)`. -/
theorem hermiteInterp_snoc {m : ℕ} (f : ℝ → ℝ) (nodes : Fin (m + 1) → ℝ) (t : ℝ) :
    hermiteInterp f (Fin.snoc nodes t) =
      hermiteInterp f nodes +
        Polynomial.C (hermiteDivDiff f (Fin.snoc nodes t)) * partialProd nodes (m + 1) le_rfl := by
  rw [hermiteInterp_def, Fin.sum_univ_castSucc, hermiteInterp_def]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Fin.val_castSucc]
    have hpre : (fun i : Fin (k.1 + 1) ↦
        Fin.snoc (α := fun _ ↦ ℝ) nodes t ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ_of_le k.2)⟩) =
        fun i : Fin (k.1 + 1) ↦ nodes ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ := by
      ext i
      change Fin.snoc (α := fun _ ↦ ℝ) nodes t (Fin.castSucc ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩) = _
      rw [Fin.snoc_castSucc]
    rw [hpre, partialProd_snoc]
  · change Polynomial.C (hermiteDivDiff f (Fin.snoc nodes t)) *
        partialProd (Fin.snoc nodes t) (m + 1) (by omega) = _
    rw [partialProd_snoc]

/-- Degree bound for the Newton--Hermite interpolant: `(hermiteInterp f nodes).natDegree ≤ m`. -/
theorem natDegree_hermiteInterp_le {m : ℕ} (f : ℝ → ℝ) (nodes : Fin (m + 1) → ℝ) :
    (hermiteInterp f nodes).natDegree ≤ m := by
  rw [hermiteInterp_def]
  refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  exact le_trans (natDegree_C_mul_le _ _)
    (by rw [natDegree_partialProd]; exact Nat.le_of_lt_succ k.2)

/-- **Generalized Mean-Value Theorem (open convex domain):** for `f ∈ C^m(U)` with `Icc a b ⊆ U`
and `nodes i ∈ Icc a b`, `iteratedDeriv m f ξ / m! = hermiteDivDiff f nodes` for some `ξ ∈ Icc a b`.
-/
theorem exists_iteratedDeriv_eq_factorial_mul_hermiteDivDiff_of_contDiffOn {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U)
    {a b : ℝ} (hab : Set.Icc a b ⊆ U) {nodes : Fin (m + 1) → ℝ}
    (hnodes : ∀ i, nodes i ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b, iteratedDeriv m f ξ / (m.factorial : ℝ) = hermiteDivDiff f nodes := by
  obtain ⟨ξ, hξ, h_eq⟩ := Lagrange.exists_iteratedDeriv_eq_factorial_mul_hermiteGenocchi
    hU_open hU_conv hf (fun i ↦ hab (hnodes i))
  exact ⟨ξ, (convex_Icc a b).convexHull_subset_iff.mpr (Set.range_subset_iff.mpr hnodes) hξ,
    by rw [hermiteDivDiff_apply, h_eq]⟩

/-- **Generalized Mean-Value Theorem (global $C^m$):** for `f` of class $C^m$ and
`nodes i ∈ Icc a b`, `iteratedDeriv m f ξ / m! = hermiteDivDiff f nodes` for some `ξ ∈ Icc a b`. -/
theorem exists_iteratedDeriv_eq_factorial_mul_hermiteDivDiff {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ m f) {a b : ℝ} {nodes : Fin (m + 1) → ℝ}
    (hnodes : ∀ i, nodes i ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b, iteratedDeriv m f ξ / (m.factorial : ℝ) = hermiteDivDiff f nodes :=
  exists_iteratedDeriv_eq_factorial_mul_hermiteDivDiff_of_contDiffOn isOpen_univ convex_univ
    hf.contDiffOn (Set.subset_univ _) hnodes

private lemma hermiteInterp_eq_interpolate_of_injective {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U) :
    ∀ {nodes : Fin (m + 1) → ℝ}, (∀ i, nodes i ∈ U) → Function.Injective nodes →
      hermiteInterp f nodes = Lagrange.interpolate Finset.univ nodes (f ∘ nodes) := by
  classical
  induction m with
  | zero =>
    intro nodes _ _; rw [hermiteInterp_fin_zero]
    let L := Lagrange.interpolate Finset.univ nodes (f ∘ nodes)
    have hinj1 : Function.Injective nodes :=
      fun a b _ ↦ Fin.ext (by rw [Fin.eq_zero a, Fin.eq_zero b])
    have hdeg_lt : L.degree < ↑(#(Finset.univ : Finset (Fin 1))) :=
      Lagrange.degree_interpolate_lt _ hinj1.injOn
    have hdeg_le : L.natDegree = 0 := by
      rcases eq_or_ne L 0 with h0 | h0
      · simp [h0]
      · rw [degree_eq_natDegree h0, Finset.card_univ, Fintype.card_fin, Nat.cast_lt] at hdeg_lt
        omega
    have hL_eq : L = Polynomial.C (L.coeff 0) := eq_C_of_natDegree_eq_zero hdeg_le
    have hev := Lagrange.eval_interpolate_at_node (f ∘ nodes) hinj1.injOn
      (Finset.mem_univ (0 : Fin 1))
    change L.eval (nodes 0) = f (nodes 0) at hev
    rw [hL_eq, eval_C] at hev; change Polynomial.C (f (nodes 0)) = L; rw [hL_eq, hev]
  | succ m ih =>
    intro nodes hnodes hinj
    let initN := Fin.init nodes
    have hinit_inj : Function.Injective initN := hinj.comp (Fin.castSucc_injective _)
    have h_ih : hermiteInterp f initN = Lagrange.interpolate Finset.univ initN (f ∘ initN) :=
      ih (hf.of_le (by exact_mod_cast Nat.le_succ m)) (fun i ↦ hnodes i.castSucc) hinit_inj
    let L := Lagrange.interpolate Finset.univ nodes (f ∘ nodes)
    have hL_deg_lt : L.degree < ↑(#(Finset.univ : Finset (Fin (m + 2)))) :=
      Lagrange.degree_interpolate_lt _ hinj.injOn
    have hL_natDeg : L.natDegree ≤ m + 1 := by
      rcases eq_or_ne L 0 with h0 | h0
      · simp [h0]
      · rw [degree_eq_natDegree h0, Finset.card_univ, Fintype.card_fin, Nat.cast_lt] at hL_deg_lt
        omega
    have hL_coeff : L.coeff (m + 1) = hermiteDivDiff f nodes := by
      rw [hermiteDivDiff_eq_dividedDiff_of_contDiffOn hU_open hU_conv hf hnodes hinj,
        Lagrange.dividedDiff_eq_coeff_interpolate hinj f]; rfl
    let D := L - Polynomial.C (L.coeff (m + 1)) * partialProd initN (m + 1) le_rfl
    have hD_natDeg : D.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_ne k (m + 1) with rfl | _
      · have hmon := (monic_partialProd initN (m + 1) le_rfl).coeff_natDegree
        rw [natDegree_partialProd] at hmon; rw [hmon, mul_one, sub_self]
      · have hk_gt : m + 1 < k := by omega
        have hLk : L.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_natDeg hk_gt)
        have hPk : (partialProd initN (m + 1) le_rfl).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_partialProd]; exact hk_gt)
        rw [hLk, hPk, mul_zero, sub_zero]
    have hD_eq : D = hermiteInterp f initN := sub_eq_zero.mp <|
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinit_inj (fun i ↦ by
        have hprod0 : ∏ j : Fin (m + 1), (initN i - initN ⟨j.1, by omega⟩) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
        have hL_eval : L.eval (initN i) = f (initN i) :=
          Lagrange.eval_interpolate_at_node (f ∘ nodes) hinj.injOn (Finset.mem_univ i.castSucc)
        have hH_eval : (hermiteInterp f initN).eval (initN i) = f (initN i) := by
          rw [h_ih]
          exact Lagrange.eval_interpolate_at_node (f ∘ initN) hinit_inj.injOn (Finset.mem_univ i)
        rw [eval_sub, show D = L - Polynomial.C (L.coeff (m + 1)) * partialProd initN (m + 1) le_rfl
          from rfl, eval_sub, eval_mul, eval_C, eval_partialProd, hprod0, mul_zero, sub_zero,
          hL_eval, hH_eval, sub_self])
        (by
          rw [Fintype.card_fin]
          exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _)
            (max_le hD_natDeg (natDegree_hermiteInterp_le f initN))))
    have hsnoc : Fin.snoc initN (nodes (Fin.last (m + 1))) = nodes := Fin.snoc_init_self nodes
    calc hermiteInterp f nodes
      _ = hermiteInterp f (Fin.snoc initN (nodes (Fin.last (m + 1)))) := by rw [hsnoc]
      _ = hermiteInterp f initN +
            Polynomial.C (hermiteDivDiff f nodes) * partialProd initN (m + 1) le_rfl := by
          rw [hermiteInterp_snoc, hsnoc]
      _ = L := by rw [← hD_eq, ← hL_coeff]; ring

private lemma hermiteGenocchi_poly_eval {l m : ℕ} (P : Polynomial ℝ) (hP : P.natDegree ≤ m)
    (z : Fin (l + 1) → ℝ) :
    Lagrange.hermiteGenocchi l (fun t ↦ P.eval t) z =
      ∑ d ∈ Finset.range (m + 1),
        P.coeff d * Lagrange.hermiteGenocchi l (fun t : ℝ ↦ t ^ d) z := by
  have hP_sum : (fun t : ℝ ↦ P.eval t) =
      ∑ d ∈ Finset.range (m + 1), (fun t : ℝ ↦ P.coeff d * t ^ d) := by
    ext t; rw [Finset.sum_apply, P.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  rw [hP_sum]
  induction (Finset.range (m + 1)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change Lagrange.hermiteGenocchi l (fun _ : ℝ ↦ (0 : ℝ)) z = 0
    simpa [smul_eq_mul] using
      Lagrange.hermiteGenocchi_const_smul l (0 : ℝ) (fun _ : ℝ ↦ (0 : ℝ)) z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hcd1 : ContDiffOn ℝ l (fun t : ℝ ↦ P.coeff a * t ^ a) Set.univ :=
      (contDiff_const.mul (contDiff_id.pow a)).contDiffOn
    have hcd2 : ContDiffOn ℝ l (∑ x ∈ s, fun t : ℝ ↦ P.coeff x * t ^ x) Set.univ := by
      have hs_eq : (∑ x ∈ s, fun t : ℝ ↦ P.coeff x * t ^ x) =
          fun t : ℝ ↦ ∑ x ∈ s, P.coeff x * t ^ x := by
        ext t; simp [Finset.sum_apply]
      rw [hs_eq]
      exact (ContDiff.sum fun x _ ↦ contDiff_const.mul (contDiff_id.pow x)).contDiffOn
    rw [Lagrange.hermiteGenocchi_add isOpen_univ convex_univ hcd1 hcd2 (fun _ ↦ Set.mem_univ _)]
    congr 1
    simpa [smul_eq_mul] using Lagrange.hermiteGenocchi_const_smul l (P.coeff a) (· ^ a) z

private lemma continuousOn_coeff_hermiteInterp {m : ℕ} {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U) (d : ℕ) :
    ContinuousOn (fun y : Fin (m + 1) → ℝ ↦ (hermiteInterp f y).coeff d)
      {y : Fin (m + 1) → ℝ | ∀ i, y i ∈ U} := by
  have hcoeff : ∀ y : Fin (m + 1) → ℝ, (hermiteInterp f y).coeff d =
      ∑ k : Fin (m + 1), hermiteDivDiff f (fun i : Fin (k.1 + 1) ↦ y ⟨i.1, by omega⟩) *
        (partialProd y k.1 (by omega)).coeff d := fun y ↦ by
    rw [hermiteInterp_def, finsetSum_coeff]; exact Finset.sum_congr rfl fun _ _ ↦ coeff_C_mul _
  simp_rw [hcoeff]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ ContinuousOn.mul ?_
    (continuous_coeff_partialProd k.1 (by omega) d).continuousOn
  have hfk : ContDiffOn ℝ ((k.1 + (0 : ℕ∞) : ℕ∞)) f U :=
    hf.of_le (by exact_mod_cast Nat.le_of_lt_succ k.2)
  exact (Lagrange.contDiffOn_hermiteGenocchi (m := k.1) (k := 0)
    hU_open hU_conv hfk).continuousOn.comp
    (continuous_pi fun i ↦ continuous_apply (⟨i.1, by omega⟩ : Fin (m + 1))).continuousOn
    fun y hy i ↦ hy ⟨i.1, by omega⟩

/-- **Multiplicity derivative interpolation (open convex domain):** if `f ∈ C^m(U)` and `nodes`
lie in `U`, `hermiteInterp f nodes` agrees with `f` and its derivatives up to order
`l < multiplicity x nodes` at every `x : ℝ`. -/
theorem iteratedDeriv_eval_hermiteInterp_of_contDiffOn {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U)
    {nodes : Fin (m + 1) → ℝ} (hnodes : ∀ i, nodes i ∈ U) (x : ℝ) (l : ℕ)
    (hl : l < #(Finset.univ.filter fun i : Fin (m + 1) ↦ nodes i = x)) :
    iteratedDeriv l (fun t ↦ (hermiteInterp f nodes).eval t) x = iteratedDeriv l f x := by
  let S := Finset.univ.filter fun i : Fin (m + 1) ↦ nodes i = x
  have hl_lt : l < #S := hl
  have hl_le : l ≤ m := Nat.le_of_lt_succ (hl_lt.trans_le (by simpa using Finset.card_le_univ S))
  let e : Fin (#S) ↪o Fin (m + 1) := S.orderEmbOfFin rfl
  let idx : Fin (l + 1) → Fin (m + 1) := fun r ↦ e ⟨r.1, Nat.lt_of_lt_of_le r.2 hl_lt⟩
  have hidx_inj : Function.Injective idx := fun _ _ hr ↦ Fin.ext (Fin.mk.inj (e.injective hr))
  have hidx_val : ∀ r : Fin (l + 1), nodes (idx r) = x := fun r ↦
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨r.1, Nat.lt_of_lt_of_le r.2 hl_lt⟩)).2
  let Φ : (Fin (m + 1) → ℝ) → ℝ := fun y ↦
    Lagrange.hermiteGenocchi l (fun t ↦ (hermiteInterp f y).eval t) (y ∘ idx) -
      Lagrange.hermiteGenocchi l f (y ∘ idx)
  have hΦ_cont : ContinuousOn Φ {y : Fin (m + 1) → ℝ | ∀ i, y i ∈ U} := by
    refine ContinuousOn.sub ?_ ?_
    · simp_rw [fun y ↦ hermiteGenocchi_poly_eval (hermiteInterp f y)
        (natDegree_hermiteInterp_le f y) (y ∘ idx)]
      refine continuousOn_finsetSum (Finset.range (m + 1)) fun d _ ↦ ContinuousOn.mul
        (continuousOn_coeff_hermiteInterp hU_open hU_conv hf d) ?_
      exact ((Lagrange.contDiff_hermiteGenocchi (m := l) (k := 0)
        (contDiff_id.pow d)).continuous.comp
        (continuous_pi fun r ↦ continuous_apply (idx r))).continuousOn
    · have hfl : ContDiffOn ℝ ((l + (0 : ℕ∞) : ℕ∞)) f U := hf.of_le (by exact_mod_cast hl_le)
      exact (Lagrange.contDiffOn_hermiteGenocchi (m := l) (k := 0)
        hU_open hU_conv hfl).continuousOn.comp
        (continuous_pi fun r ↦ continuous_apply (idx r)).continuousOn fun _ hy r ↦ hy (idx r)
  have hΦ_inj : ∀ y : Fin (m + 1) → ℝ, (∀ i, y i ∈ U) → Function.Injective y → Φ y = 0 := by
    intro y hyU hy_inj
    have hy_idx_inj := hy_inj.comp hidx_inj
    have hy_interp := hermiteInterp_eq_interpolate_of_injective hU_open hU_conv hf hyU hy_inj
    have hdd_eq : Lagrange.dividedDiff (y ∘ idx) (fun t ↦ (hermiteInterp f y).eval t) =
        Lagrange.dividedDiff (y ∘ idx) f := by
      simp only [Lagrange.dividedDiff_apply, Function.comp_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hy_interp, Lagrange.eval_interpolate_at_node _ hy_inj.injOn (Finset.mem_univ (idx r))]
      rfl
    have hf_l : ContDiffOn ℝ l f U := hf.of_le (by exact_mod_cast hl_le)
    have hhg_f := Lagrange.dividedDiff_eq_hermiteGenocchi hU_open hU_conv hf_l
      (x := y ∘ idx) (fun r ↦ hyU (idx r)) hy_idx_inj
    dsimp only [Φ]
    rw [← Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff
        (Lagrange.contDiff_polynomial_eval _ _) hy_idx_inj,
      ← hhg_f, hdd_eq, sub_self]
  have hΦ_nodes := Lagrange.eqOn_of_continuousOn_of_eq_on_injective hU_open hΦ_cont
    continuousOn_const hΦ_inj hnodes
  have hnodes_idx : nodes ∘ idx = fun _ : Fin (l + 1) ↦ x := funext hidx_val
  dsimp only [Φ] at hΦ_nodes
  rw [hnodes_idx, Lagrange.hermiteGenocchi_const_nodes, Lagrange.hermiteGenocchi_const_nodes,
    smul_eq_mul, smul_eq_mul, ← mul_sub, mul_eq_zero] at hΦ_nodes
  exact sub_eq_zero.mp (hΦ_nodes.resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))))

/-- **Multiplicity derivative interpolation (global $C^m$):** `hermiteInterp f nodes` agrees with
`f` and its derivatives up to order `l < multiplicity x nodes` at every `x : ℝ`. -/
theorem iteratedDeriv_eval_hermiteInterp_eq {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ m f)
    (nodes : Fin (m + 1) → ℝ) (x : ℝ) (l : ℕ)
    (hl : l < #(Finset.univ.filter fun i : Fin (m + 1) ↦ nodes i = x)) :
    iteratedDeriv l (fun t ↦ (hermiteInterp f nodes).eval t) x = iteratedDeriv l f x :=
  iteratedDeriv_eval_hermiteInterp_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn
    (fun _ ↦ Set.mem_univ _) x l hl

/-- Node evaluation of `hermiteInterp` on an open convex set `U`. -/
theorem eval_hermiteInterp_at_node_of_contDiffOn {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U)
    {nodes : Fin (m + 1) → ℝ} (hnodes : ∀ i, nodes i ∈ U) (i : Fin (m + 1)) :
    (hermiteInterp f nodes).eval (nodes i) = f (nodes i) := by
  have h0 : 0 < #(Finset.univ.filter fun j : Fin (m + 1) ↦ nodes j = nodes i) :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  simpa [iteratedDeriv_zero] using
    iteratedDeriv_eval_hermiteInterp_of_contDiffOn hU_open hU_conv hf hnodes (nodes i) 0 h0

@[simp]
theorem eval_hermiteInterp_at_node {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ m f)
    (nodes : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (hermiteInterp f nodes).eval (nodes i) = f (nodes i) :=
  eval_hermiteInterp_at_node_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn
    (fun _ ↦ Set.mem_univ _) i

private lemma eq_zero_of_natDegree_le_of_iteratedDeriv_eq_zero {m : ℕ} {q : Polynomial ℝ}
    (hq : q.natDegree ≤ m) (nodes : Fin (m + 1) → ℝ)
    (hderiv : ∀ x : ℝ, ∀ l : ℕ,
      l < #(Finset.univ.filter fun i : Fin (m + 1) ↦ nodes i = x) →
        iteratedDeriv l (fun t ↦ q.eval t) x = 0) : q = 0 := by
  classical
  by_contra hq0
  let S : Finset ℝ := Finset.univ.image nodes
  have hmult : ∀ x ∈ S,
      #(Finset.univ.filter fun i : Fin (m + 1) ↦ nodes i = x) ≤ q.rootMultiplicity x := by
    intro x hx; obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx
    let k := #(Finset.univ.filter fun i : Fin (m + 1) ↦ nodes i = nodes i₀)
    have hk_pos : 0 < k :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hroots : ∀ l ≤ k', (Polynomial.derivative^[l] q).IsRoot (nodes i₀) := fun l hl ↦ by
      rw [IsRoot.def, ← congrFun (Lagrange.iteratedDeriv_polynomial_eval q l) (nodes i₀)]
      have hlk : l < k := by omega
      exact hderiv (nodes i₀) l hlk
    have hlt := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hq0 hroots
    change k ≤ q.rootMultiplicity (nodes i₀); omega
  have hsum_card : ∑ x ∈ S, #(Finset.univ.filter fun i : Fin (m + 1) ↦ nodes i = x) = m + 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := nodes) (s := Finset.univ) (t := S)
      (fun i _ ↦ Finset.mem_image_of_mem nodes (Finset.mem_univ i)),
      Finset.card_univ, Fintype.card_fin]
  have hle_roots : ∑ x ∈ S, q.rootMultiplicity x ≤ q.roots.card := by
    simp_rw [← Polynomial.count_roots]
    calc ∑ x ∈ S, Multiset.count x q.roots
      _ = (S.val.bind fun x ↦ Multiset.replicate (Multiset.count x q.roots) x).card := by simp
      _ ≤ q.roots.card := Multiset.card_le_card (Multiset.le_iff_count.mpr fun a ↦ by
          rw [Multiset.count_bind]
          change ∑ b ∈ S, Multiset.count a (Multiset.replicate (Multiset.count b q.roots) b) ≤
            Multiset.count a q.roots
          by_cases ha : a ∈ S
          · rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [Multiset.count_replicate, hba]
            · intro h; exact (h ha).elim
          · rw [Finset.sum_eq_zero fun x hx ↦ by
              simp [Multiset.count_replicate, show x ≠ a from fun h ↦ ha (h ▸ hx)]]
            exact Nat.zero_le _)
  have hdeg := q.card_roots'; have hle_sum := Finset.sum_le_sum hmult; omega

/-- **Uniqueness of the Hermite interpolant (open convex domain):** any polynomial `p` of
`natDegree ≤ m` matching `f ∈ C^m(U)` up to order `multiplicity x nodes - 1` equals
`hermiteInterp f nodes`. -/
theorem hermiteInterp_unique_of_deriv_eq_of_contDiffOn {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f U)
    {nodes : Fin (m + 1) → ℝ} (hnodes : ∀ i, nodes i ∈ U) {p : Polynomial ℝ}
    (hp_deg : p.natDegree ≤ m)
    (hp_deriv : ∀ x : ℝ, ∀ l : ℕ,
      l < #(Finset.univ.filter fun i : Fin (m + 1) ↦ nodes i = x) →
        iteratedDeriv l (fun t ↦ p.eval t) x = iteratedDeriv l f x) :
    p = hermiteInterp f nodes := by
  refine sub_eq_zero.mp (eq_zero_of_natDegree_le_of_iteratedDeriv_eq_zero
    (le_trans (natDegree_sub_le _ _) (max_le hp_deg (natDegree_hermiteInterp_le f nodes)))
    nodes fun x l hl ↦ ?_)
  have hsub : (fun t : ℝ ↦ (p - hermiteInterp f nodes).eval t) =
      (fun t : ℝ ↦ p.eval t) - (fun t : ℝ ↦ (hermiteInterp f nodes).eval t) := by ext t; simp
  rw [hsub, iteratedDeriv_sub (Lagrange.contDiff_polynomial_eval p l).contDiffAt
      (Lagrange.contDiff_polynomial_eval _ l).contDiffAt, hp_deriv x l hl,
    iteratedDeriv_eval_hermiteInterp_of_contDiffOn hU_open hU_conv hf hnodes x l hl, sub_self]

/-- **Uniqueness of the Hermite interpolant (global $C^m$):** any polynomial `p` of
`natDegree ≤ m` matching `f` up to order `multiplicity x nodes - 1` equals
`hermiteInterp f nodes`. -/
theorem hermiteInterp_unique_of_deriv_eq {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ m f)
    (nodes : Fin (m + 1) → ℝ) {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ m)
    (hp_deriv : ∀ x : ℝ, ∀ l : ℕ,
      l < #(Finset.univ.filter fun i : Fin (m + 1) ↦ nodes i = x) →
        iteratedDeriv l (fun t ↦ p.eval t) x = iteratedDeriv l f x) :
    p = hermiteInterp f nodes :=
  hermiteInterp_unique_of_deriv_eq_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn
    (fun _ ↦ Set.mem_univ _) hp_deg hp_deriv

/-- **Hermite error formula (open convex domain):** for `f ∈ C^{m+1}(U)` and `nodes, t ∈ U`,
`f t - (hermiteInterp f nodes).eval t = hermiteDivDiff f (Fin.snoc nodes t) * ∏ i, (t - nodes i)`.
-/
theorem hermiteInterp_error_formula_of_contDiffOn {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) {nodes : Fin (m + 1) → ℝ} (hnodes : ∀ i, nodes i ∈ U)
    {t : ℝ} (ht : t ∈ U) :
    f t - (hermiteInterp f nodes).eval t =
      hermiteDivDiff f (Fin.snoc nodes t) * ∏ i : Fin (m + 1), (t - nodes i) := by
  have hsnoc : ∀ i : Fin (m + 2), Fin.snoc (α := fun _ ↦ ℝ) nodes t i ∈ U :=
    Fin.lastCases (by simp [ht]) (fun j ↦ by simp [hnodes j])
  have heval := eval_hermiteInterp_at_node_of_contDiffOn hU_open hU_conv hf hsnoc (Fin.last (m + 1))
  rw [Fin.snoc_last, hermiteInterp_snoc, eval_add, eval_mul, eval_C, eval_partialProd] at heval
  have hprod : ∏ i : Fin (m + 1), (t - nodes ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩) =
      ∏ i : Fin (m + 1), (t - nodes i) := rfl
  rw [hprod] at heval; linarith

/-- **Hermite error formula (global $C^{m+1}$):** for `f` of class $C^{m+1}$,
`f t - (hermiteInterp f nodes).eval t = hermiteDivDiff f (Fin.snoc nodes t) * ∏ i, (t - nodes i)`.
-/
theorem hermiteInterp_error_formula {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    (nodes : Fin (m + 1) → ℝ) (t : ℝ) :
    f t - (hermiteInterp f nodes).eval t =
      hermiteDivDiff f (Fin.snoc nodes t) * ∏ i : Fin (m + 1), (t - nodes i) :=
  hermiteInterp_error_formula_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn
    (fun _ ↦ Set.mem_univ _) (Set.mem_univ t)

/-- **Hermite error remainder (open convex domain):** for `f ∈ C^{m+1}(U)` with `Icc a b ⊆ U` and
`nodes, t ∈ Icc a b`, `∃ ξ ∈ Icc a b` with `f t - (hermiteInterp f nodes).eval t =`
`(iteratedDeriv (m + 1) f ξ / (m + 1)!) * ∏ i, (t - nodes i)`. -/
theorem exists_hermiteInterp_error_of_contDiffOn {m : ℕ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f U) {a b : ℝ} (hab : Set.Icc a b ⊆ U)
    {nodes : Fin (m + 1) → ℝ} (hnodes : ∀ i, nodes i ∈ Set.Icc a b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b,
      f t - (hermiteInterp f nodes).eval t =
        (iteratedDeriv (m + 1) f ξ / ((m + 1).factorial : ℝ)) *
          ∏ i : Fin (m + 1), (t - nodes i) := by
  have hsnoc : ∀ i : Fin (m + 2), Fin.snoc (α := fun _ ↦ ℝ) nodes t i ∈ Set.Icc a b :=
    Fin.lastCases (by simp [ht]) (fun j ↦ by simp [hnodes j])
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_iteratedDeriv_eq_factorial_mul_hermiteDivDiff_of_contDiffOn
    hU_open hU_conv hf hab hsnoc
  exact ⟨ξ, hξ, by rw [hermiteInterp_error_formula_of_contDiffOn hU_open hU_conv hf
    (fun i ↦ hab (hnodes i)) (hab ht), hξ_eq]⟩

/-- **Hermite error remainder (global $C^{m+1}$):** for `f` of class $C^{m+1}$ and
`nodes, t ∈ Icc a b`, `∃ ξ ∈ Icc a b` with `f t - (hermiteInterp f nodes).eval t =`
`(iteratedDeriv (m + 1) f ξ / (m + 1)!) * ∏ i, (t - nodes i)`. -/
theorem exists_hermiteInterp_error {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (m + 1 : ℕ) f)
    {a b : ℝ} {nodes : Fin (m + 1) → ℝ} (hnodes : ∀ i, nodes i ∈ Set.Icc a b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Icc a b,
      f t - (hermiteInterp f nodes).eval t =
        (iteratedDeriv (m + 1) f ξ / ((m + 1).factorial : ℝ)) *
          ∏ i : Fin (m + 1), (t - nodes i) :=
  exists_hermiteInterp_error_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn
    (Set.subset_univ _) hnodes ht

/-- Weak sign corollary: if `0 ≤ iteratedDeriv (m + 1) f ξ` on `Icc a b` and
`0 ≤ ∏ i, (t - nodes i)`, then `0 ≤ f t - (hermiteInterp f nodes).eval t`. -/
theorem hermiteInterp_sub_nonneg_of_deriv_nonneg {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) {a b : ℝ} {nodes : Fin (m + 1) → ℝ}
    (hnodes : ∀ i, nodes i ∈ Set.Icc a b)
    (hderiv : ∀ ξ ∈ Set.Icc a b, 0 ≤ iteratedDeriv (m + 1) f ξ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (hprod : 0 ≤ ∏ i : Fin (m + 1), (t - nodes i)) :
    0 ≤ f t - (hermiteInterp f nodes).eval t := by
  obtain ⟨ξ, hξ, h_eq⟩ := exists_hermiteInterp_error hf hnodes ht
  rw [h_eq]; exact mul_nonneg (div_nonneg (hderiv ξ hξ) (Nat.cast_nonneg _)) hprod

/-- Sign corollary (`0 ≤` iff): when `0 < iteratedDeriv (m + 1) f ξ` on `Icc a b`,
`0 ≤ f t - (hermiteInterp f nodes).eval t ↔ 0 ≤ ∏ i, (t - nodes i)`. -/
theorem hermiteInterp_sub_nonneg_iff_of_deriv_pos {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) {a b : ℝ} {nodes : Fin (m + 1) → ℝ}
    (hnodes : ∀ i, nodes i ∈ Set.Icc a b)
    (hderiv : ∀ ξ ∈ Set.Icc a b, 0 < iteratedDeriv (m + 1) f ξ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    0 ≤ f t - (hermiteInterp f nodes).eval t ↔ 0 ≤ ∏ i : Fin (m + 1), (t - nodes i) := by
  obtain ⟨ξ, hξ, h_eq⟩ := exists_hermiteInterp_error hf hnodes ht
  rw [h_eq]; exact mul_nonneg_iff_of_pos_left
    (div_pos (hderiv ξ hξ) (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))))

/-- Sign corollary (`0 ≤`): when `0 < iteratedDeriv (m + 1) f ξ` on `Icc a b` and
`0 ≤ ∏ i, (t - nodes i)`, we have `0 ≤ f t - (hermiteInterp f nodes).eval t`. -/
theorem hermiteInterp_sub_nonneg_of_deriv_pos {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) {a b : ℝ} {nodes : Fin (m + 1) → ℝ}
    (hnodes : ∀ i, nodes i ∈ Set.Icc a b)
    (hderiv : ∀ ξ ∈ Set.Icc a b, 0 < iteratedDeriv (m + 1) f ξ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (hprod : 0 ≤ ∏ i : Fin (m + 1), (t - nodes i)) :
    0 ≤ f t - (hermiteInterp f nodes).eval t :=
  (hermiteInterp_sub_nonneg_iff_of_deriv_pos hf hnodes hderiv ht).mpr hprod

/-- Sign corollary (`0 <` iff): when `0 < iteratedDeriv (m + 1) f ξ` on `Icc a b`,
`0 < f t - (hermiteInterp f nodes).eval t ↔ 0 < ∏ i, (t - nodes i)`. -/
theorem hermiteInterp_sub_pos_iff_of_deriv_pos {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) {a b : ℝ} {nodes : Fin (m + 1) → ℝ}
    (hnodes : ∀ i, nodes i ∈ Set.Icc a b)
    (hderiv : ∀ ξ ∈ Set.Icc a b, 0 < iteratedDeriv (m + 1) f ξ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    0 < f t - (hermiteInterp f nodes).eval t ↔ 0 < ∏ i : Fin (m + 1), (t - nodes i) := by
  obtain ⟨ξ, hξ, h_eq⟩ := exists_hermiteInterp_error hf hnodes ht
  rw [h_eq]; exact mul_pos_iff_of_pos_left
    (div_pos (hderiv ξ hξ) (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))))

/-- Sign corollary (`0 <`): when `0 < iteratedDeriv (m + 1) f ξ` on `Icc a b` and
`0 < ∏ i, (t - nodes i)`, we have `0 < f t - (hermiteInterp f nodes).eval t`. -/
theorem hermiteInterp_sub_pos_of_deriv_pos {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) {a b : ℝ} {nodes : Fin (m + 1) → ℝ}
    (hnodes : ∀ i, nodes i ∈ Set.Icc a b)
    (hderiv : ∀ ξ ∈ Set.Icc a b, 0 < iteratedDeriv (m + 1) f ξ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (hprod : 0 < ∏ i : Fin (m + 1), (t - nodes i)) :
    0 < f t - (hermiteInterp f nodes).eval t :=
  (hermiteInterp_sub_pos_iff_of_deriv_pos hf hnodes hderiv ht).mpr hprod

/-- Sign corollary (`< 0` iff): when `0 < iteratedDeriv (m + 1) f ξ` on `Icc a b`,
`f t - (hermiteInterp f nodes).eval t < 0 ↔ ∏ i, (t - nodes i) < 0`. -/
theorem hermiteInterp_sub_neg_iff_of_deriv_pos {m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (m + 1 : ℕ) f) {a b : ℝ} {nodes : Fin (m + 1) → ℝ}
    (hnodes : ∀ i, nodes i ∈ Set.Icc a b)
    (hderiv : ∀ ξ ∈ Set.Icc a b, 0 < iteratedDeriv (m + 1) f ξ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    f t - (hermiteInterp f nodes).eval t < 0 ↔ ∏ i : Fin (m + 1), (t - nodes i) < 0 := by
  obtain ⟨ξ, hξ, h_eq⟩ := exists_hermiteInterp_error hf hnodes ht
  have hpos : 0 < iteratedDeriv (m + 1) f ξ / ((m + 1).factorial : ℝ) :=
    div_pos (hderiv ξ hξ) (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1)))
  rw [h_eq]
  exact ⟨fun h ↦ (mul_neg_iff.mp h).elim (fun ⟨_, hb⟩ ↦ hb) (fun ⟨ha, _⟩ ↦ absurd hpos ha.not_gt),
    fun h ↦ mul_neg_of_pos_of_neg hpos h⟩

end HermiteInterpolation

section TwoAndThreeNodeSpecializations

private lemma hermiteInterp_two_formula (f : ℝ → ℝ) (x₀ x₁ : ℝ) :
    hermiteInterp f ![x₀, x₁] = Polynomial.C (f x₀) +
      Polynomial.C (hermiteDivDiff f ![x₀, x₁]) * (Polynomial.X - Polynomial.C x₀) := by
  have hsnoc : ![x₀, x₁] = Fin.snoc ![x₀] x₁ := funext fun i ↦ by fin_cases i <;> rfl
  rw [hsnoc, hermiteInterp_snoc, hermiteInterp_fin_zero]
  simp only [Matrix.cons_val_zero, partialProd_succ, partialProd_zero, one_mul, Fin.isValue]; rfl

private lemma hermiteInterp_three_formula (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) :
    hermiteInterp f ![x₀, x₁, x₂] = Polynomial.C (f x₀) +
      Polynomial.C (hermiteDivDiff f ![x₀, x₁]) * (Polynomial.X - Polynomial.C x₀) +
      Polynomial.C (hermiteDivDiff f ![x₀, x₁, x₂]) *
        (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁) := by
  have hsnoc : ![x₀, x₁, x₂] = Fin.snoc ![x₀, x₁] x₂ := funext fun i ↦ by fin_cases i <;> rfl
  rw [hsnoc, hermiteInterp_snoc, hermiteInterp_two_formula]
  have hpp : partialProd ![x₀, x₁] 2 le_rfl =
      (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁) := by
    rw [partialProd_succ, partialProd_succ, partialProd_zero, one_mul]; rfl
  rw [hpp, mul_assoc]

@[simp]
theorem hermiteDivDiff_two_const (f : ℝ → ℝ) (x₀ : ℝ) :
    hermiteDivDiff f ![x₀, x₀] = deriv f x₀ := by
  have hconst : ![x₀, x₀] = fun _ : Fin 2 ↦ x₀ := funext fun i ↦ by fin_cases i <;> rfl
  rw [hconst, hermiteDivDiff_const_nodes, iteratedDeriv_one]; norm_num

/-- Two-node distinct divided difference: `(f x₁ - f x₀) / (x₁ - x₀)`. -/
theorem hermiteDivDiff_pair {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) :
    hermiteDivDiff f ![x₀, x₁] = (f x₁ - f x₀) / (x₁ - x₀) := by
  have hinj : Function.Injective ![x₀, x₁] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [hermiteDivDiff_eq_dividedDiff_of_contDiffOn isOpen_univ convex_univ hf.contDiffOn
      (fun _ ↦ Set.mem_univ _) hinj, Lagrange.dividedDiff_apply, Fin.sum_univ_two,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
    Finset.prod_singleton, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [sub_ne_zero.mpr hx.symm, sub_ne_zero.mpr hx]; ring

/-- Three-node double-right divided difference formula for distinct `x₀ ≠ x₁`. -/
theorem hermiteDivDiff_three_double_right {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x₀ x₁ : ℝ}
    (hx : x₀ ≠ x₁) :
    hermiteDivDiff f ![x₀, x₁, x₁] = (deriv f x₁ - (f x₁ - f x₀) / (x₁ - x₀)) / (x₁ - x₀) := by
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ ![x₀, x₁, x₁] i = x₁) = {1, 2} := by
    ext i; fin_cases i <;> simp [hx]
  have hd := iteratedDeriv_eval_hermiteInterp_eq hf ![x₀, x₁, x₁] x₁ 1 (by rw [hfilt]; decide)
  rw [iteratedDeriv_one, iteratedDeriv_one, hermiteInterp_three_formula] at hd
  have hpd := Lagrange.iteratedDeriv_polynomial_eval (Polynomial.C (f x₀) +
    Polynomial.C (hermiteDivDiff f ![x₀, x₁]) * (Polynomial.X - Polynomial.C x₀) +
    Polynomial.C (hermiteDivDiff f ![x₀, x₁, x₁]) *
      (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁)) 1
  rw [iteratedDeriv_one] at hpd
  rw [congrFun hpd x₁, Function.iterate_one, derivative_add, derivative_add, derivative_C,
    zero_add, derivative_C_mul, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
    derivative_mul, derivative_C_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one] at hd
  simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X, sub_self, mul_zero, zero_add,
    hermiteDivDiff_pair (hf.of_le (by norm_num)) hx] at hd
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hx.symm) (by linarith)

/-- Explicit formula for the 2-node doubled Hermite interpolant at `![x₀, x₀]`. -/
theorem hermiteInterp_two_double (f : ℝ → ℝ) (x₀ : ℝ) :
    hermiteInterp f ![x₀, x₀] =
      Polynomial.C (f x₀) + Polynomial.C (deriv f x₀) * (Polynomial.X - Polynomial.C x₀) := by
  rw [hermiteInterp_two_formula, hermiteDivDiff_two_const]

/-- Uniqueness of the 2-node doubled Hermite interpolant at `![x₀, x₀]`. -/
theorem hermiteInterp_two_double_unique {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x₀ : ℝ)
    {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ 1) (h0 : p.eval x₀ = f x₀)
    (h0' : deriv (fun t ↦ p.eval t) x₀ = deriv f x₀) :
    p = hermiteInterp f ![x₀, x₀] := by
  refine hermiteInterp_unique_of_deriv_eq hf ![x₀, x₀] hp_deg fun x l hl ↦ ?_
  have hx : x = x₀ := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le l) hl)
    fin_cases i <;> exact (Finset.mem_filter.mp hi).2.symm
  subst hx
  have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ ![x, x] i = x) = Finset.univ := by
    ext i; fin_cases i <;> simp
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hl
  interval_cases l <;> simp [iteratedDeriv_zero, iteratedDeriv_one, h0, h0']

/-- Explicit formula for the 3-node Hermite interpolant at `![x₀, x₁, x₁]`. -/
theorem hermiteInterp_three_double_right (f : ℝ → ℝ) (x₀ x₁ : ℝ) :
    hermiteInterp f ![x₀, x₁, x₁] = Polynomial.C (f x₀) +
      Polynomial.C (hermiteDivDiff f ![x₀, x₁]) * (Polynomial.X - Polynomial.C x₀) +
      Polynomial.C (hermiteDivDiff f ![x₀, x₁, x₁]) *
        (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁) :=
  hermiteInterp_three_formula f x₀ x₁ x₁

private lemma three_node_deriv_eq_of_vals {f : ℝ → ℝ} {p : Polynomial ℝ} {nodes : Fin 3 → ℝ}
    (h0 : ∀ l < #(Finset.univ.filter fun j : Fin 3 ↦ nodes j = nodes 0),
      iteratedDeriv l (fun t ↦ p.eval t) (nodes 0) = iteratedDeriv l f (nodes 0))
    (h1 : ∀ l < #(Finset.univ.filter fun j : Fin 3 ↦ nodes j = nodes 1),
      iteratedDeriv l (fun t ↦ p.eval t) (nodes 1) = iteratedDeriv l f (nodes 1))
    (h2 : ∀ l < #(Finset.univ.filter fun j : Fin 3 ↦ nodes j = nodes 2),
      iteratedDeriv l (fun t ↦ p.eval t) (nodes 2) = iteratedDeriv l f (nodes 2)) :
    ∀ x : ℝ, ∀ l : ℕ, l < #(Finset.univ.filter fun j : Fin 3 ↦ nodes j = x) →
      iteratedDeriv l (fun t ↦ p.eval t) x = iteratedDeriv l f x := by
  intro x l hl; obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le l) hl)
  have hmem := (Finset.mem_filter.mp hi).2; rw [← hmem] at hl ⊢
  fin_cases i; exacts [h0 l hl, h1 l hl, h2 l hl]

/-- Uniqueness of the 3-node Hermite interpolant at `![x₀, x₁, x₁]` for `x₀ ≠ x₁`. -/
theorem hermiteInterp_three_double_right_unique {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x₀ x₁ : ℝ}
    (hx : x₀ ≠ x₁) {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ 2)
    (h0 : p.eval x₀ = f x₀) (h1 : p.eval x₁ = f x₁)
    (h1' : deriv (fun t ↦ p.eval t) x₁ = deriv f x₁) :
    p = hermiteInterp f ![x₀, x₁, x₁] := by
  have hf0 : (Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₁] j = x₀) = {0} := by
    ext j; fin_cases j <;> simp [hx.symm]
  have hf1 : (Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₁] j = x₁) = {1, 2} := by
    ext j; fin_cases j <;> simp [hx]
  have hc1 : ∀ l < #(Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₁] j = x₁),
      iteratedDeriv l (fun t ↦ p.eval t) x₁ = iteratedDeriv l f x₁ := fun l hl ↦ by
    rw [hf1, show #({1, 2} : Finset (Fin 3)) = 2 by decide] at hl
    interval_cases l <;> simp [iteratedDeriv_zero, iteratedDeriv_one, h1, h1']
  refine hermiteInterp_unique_of_deriv_eq hf ![x₀, x₁, x₁] hp_deg
    (three_node_deriv_eq_of_vals ?_ hc1 hc1)
  intro l hl; change l < #(Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₁] j = x₀) at hl
  rw [hf0, Finset.card_singleton] at hl
  interval_cases l; simpa [iteratedDeriv_zero] using h0

/-- Explicit formula for the 3-node Hermite interpolant at `![x₀, x₀, x₁]`. -/
theorem hermiteInterp_three_double_left (f : ℝ → ℝ) (x₀ x₁ : ℝ) :
    hermiteInterp f ![x₀, x₀, x₁] = Polynomial.C (f x₀) +
      Polynomial.C (deriv f x₀) * (Polynomial.X - Polynomial.C x₀) +
      Polynomial.C (hermiteDivDiff f ![x₀, x₀, x₁]) * (Polynomial.X - Polynomial.C x₀) ^ 2 := by
  rw [hermiteInterp_three_formula, hermiteDivDiff_two_const, mul_assoc, ← sq]

/-- Uniqueness of the 3-node Hermite interpolant at `![x₀, x₀, x₁]` for `x₀ ≠ x₁`. -/
theorem hermiteInterp_three_double_left_unique {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x₀ x₁ : ℝ}
    (hx : x₀ ≠ x₁) {p : Polynomial ℝ} (hp_deg : p.natDegree ≤ 2)
    (h0 : p.eval x₀ = f x₀) (h0' : deriv (fun t ↦ p.eval t) x₀ = deriv f x₀)
    (h1 : p.eval x₁ = f x₁) :
    p = hermiteInterp f ![x₀, x₀, x₁] := by
  have hf0 : (Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₀, x₁] j = x₀) = {0, 1} := by
    ext j; fin_cases j <;> simp [hx.symm]
  have hf1 : (Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₀, x₁] j = x₁) = {2} := by
    ext j; fin_cases j <;> simp [hx]
  have hc0 : ∀ l < #(Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₀, x₁] j = x₀),
      iteratedDeriv l (fun t ↦ p.eval t) x₀ = iteratedDeriv l f x₀ := fun l hl ↦ by
    rw [hf0, show #({0, 1} : Finset (Fin 3)) = 2 by decide] at hl
    interval_cases l <;> simp [iteratedDeriv_zero, iteratedDeriv_one, h0, h0']
  refine hermiteInterp_unique_of_deriv_eq hf ![x₀, x₀, x₁] hp_deg
    (three_node_deriv_eq_of_vals hc0 hc0 ?_)
  intro l hl; change l < #(Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₀, x₁] j = x₁) at hl
  rw [hf1, Finset.card_singleton] at hl
  interval_cases l; simpa [iteratedDeriv_zero] using h1

/-- Explicit formula for the 3-node Hermite interpolant at `![x₀, x₁, x₂]`. -/
theorem hermiteInterp_three_distinct (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) :
    hermiteInterp f ![x₀, x₁, x₂] = Polynomial.C (f x₀) +
      Polynomial.C (hermiteDivDiff f ![x₀, x₁]) * (Polynomial.X - Polynomial.C x₀) +
      Polynomial.C (hermiteDivDiff f ![x₀, x₁, x₂]) *
        (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁) :=
  hermiteInterp_three_formula f x₀ x₁ x₂

/-- Uniqueness of the 3-node interpolant at pairwise distinct nodes `x₀, x₁, x₂`. -/
theorem hermiteInterp_three_distinct_unique {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x₀ x₁ x₂ : ℝ}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) {p : Polynomial ℝ}
    (hp_deg : p.natDegree ≤ 2) (h0 : p.eval x₀ = f x₀) (h1 : p.eval x₁ = f x₁)
    (h2 : p.eval x₂ = f x₂) :
    p = hermiteInterp f ![x₀, x₁, x₂] := by
  refine hermiteInterp_unique_of_deriv_eq hf ![x₀, x₁, x₂] hp_deg
    (three_node_deriv_eq_of_vals ?_ ?_ ?_)
  · intro l hl; change l < #(Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₂] j = x₀) at hl
    rw [show (Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₂] j = x₀) = {0} by
      ext j; fin_cases j <;> simp [h01.symm, h02.symm], Finset.card_singleton] at hl
    interval_cases l; simpa [iteratedDeriv_zero] using h0
  · intro l hl; change l < #(Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₂] j = x₁) at hl
    rw [show (Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₂] j = x₁) = {1} by
      ext j; fin_cases j <;> simp [h01, h12.symm], Finset.card_singleton] at hl
    interval_cases l; simpa [iteratedDeriv_zero] using h1
  · intro l hl; change l < #(Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₂] j = x₂) at hl
    rw [show (Finset.univ.filter fun j : Fin 3 ↦ ![x₀, x₁, x₂] j = x₂) = {2} by
      ext j; fin_cases j <;> simp [h02, h12], Finset.card_singleton] at hl
    interval_cases l; simpa [iteratedDeriv_zero] using h2

end TwoAndThreeNodeSpecializations

end Papers.arxiv_2307_15822
