/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v1,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08306.DiskPolySpan
public import Papers.arxiv_2309_08306.BoundaryMultipliers

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Cyclic Semigroup Spans of Rational Outer Functions and Inner Factors on $H^2(\mathbb{D})$

Formalization of Proposition 4.7 (`\label{prop pn}`, `\label{pn}`), Theorem 4.8
(`\label{thm improvedgeneralg}`), and Remark 4.11(1)–(2) from Section 4 of Y. Liang and
J. R. Partington, *Cyclic nearly invariant subspaces for semigroups of isometries*
(`main.tex`, lines 458–474 and 493–495, arXiv:2309.08306v1), under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2309_08306.diskSpanA_diskCirclePoly_eq_toeplitz_modelSpace`,
  `Papers.arxiv_2309_08306.diskSpanA_diskCirclePoly_eq_modelSpace_of_eq_one`,
  `Papers.arxiv_2309_08306.hardyBasis_zero_not_mem_diskSpanA_diskCirclePoly_of_exists_ne_one`,
  `Papers.arxiv_2309_08306.diskSpanA_diskCirclePoly_ne_modelSpace_of_exists_ne_one`:
  sharp repair, all-ones special case, and disproof of literal Proposition 4.7.
- `Papers.arxiv_2309_08306.diskSpanA_toeplitz_mul_diskCirclePoly_eq_map`,
  `Papers.arxiv_2309_08306.diskSpanA_toeplitz_mul_diskCirclePoly_eq`,
  `Papers.arxiv_2309_08306.diskSpanA_toeplitz_mul_diskCirclePoly_eq_of_eq_one`,
  `Papers.arxiv_2309_08306.diskSpanA_toeplitz_mul_diskCirclePoly_ne_of_exists_ne_one`,
  `Papers.arxiv_2309_08306.diskSpanA_toeplitz_one_mul_neg_one_ne`:
  sharp repair, all-ones special case, and disproof of literal Theorem 4.8.
- `Papers.arxiv_2309_08306.not_isOuterHardy_toeplitz_of_nonconstant_inner`,
  `Papers.arxiv_2309_08306.not_eq_ker_toeplitz_diskSpanA_of_nonconstant_inner`,
  `Papers.arxiv_2309_08306.not_eq_ker_toeplitz_diskSpanA_hardyShift_hardyBasis_zero`,
  `Papers.arxiv_2309_08306.diskSpanA_inner_unit_eq_map`,
  `Papers.arxiv_2309_08306.diskSpanA_inner_unit_poly_eq`:
  Remark 4.11(1)–(2) on inner factors and general rational-outer factorizations.

## Source correspondence
- `main.tex` (arXiv:2309.08306v1), Section 4: Proposition 4.7
  (lines 458–470), Theorem 4.8 (lines 473–474), and Remark 4.11(1)–(2) (lines 493–495).

## Formalization notes
- **Proposition 4.7 & Theorem 4.8 (`main.tex:458–474`):** the inductive proof of
  Proposition 4.7 relies on the false $w \neq 1$ case of Proposition 4.6. Writing
  $r = \#\{j \mid w_j = 1\}$ and $P_{\neq 1}(z) = \prod_{w_j \neq 1} (z + w_j)$, the exact closed
  span is $A(\widetilde{p}_n) = P_{\neq 1} K_{z^{r+1}\phi^\delta}$ (and
  $A(q \widetilde{p}_n) = q P_{\neq 1} K_{z^{r+1}\phi^\delta}$). Whenever $\exists j,\, w_j \neq 1$,
  $1 \in K_{z^{n+1}\phi^\delta}$ while $1 \notin A(\widetilde{p}_n)$, so
  $A(\widetilde{p}_n) \neq K_{z^{n+1}\phi^\delta}$ and
  $A(q \widetilde{p}_n) \neq q K_{z^{n+1}\phi^\delta}$.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Polynomial Set Submodule Topology Hardy OperatorTheory TauCeti
open ContinuousLinearMap (adjoint adjoint_inner_right id_apply)
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2309_08306

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev fLinf (k : ℤ) : LinfT := fourierLp (T := 1) ∞ k

private lemma toeplitz_one_eq_id :
    toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ HardySpace :=
  (hardyMultiplierHom_apply 1).symm.trans hardyMultiplierHom.map_one

private lemma toeplitz_mul_apply {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra) (f : HardySpace) :
    toeplitz (a * b) f = toeplitz a (toeplitz b f) :=
  (DFunLike.congr_fun
    (toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff _).mp hb)) f).symm

private lemma toeplitz_comp_toLinearMap {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra) :
    (toeplitz a).toLinearMap.comp (toeplitz b).toLinearMap = (toeplitz (a * b)).toLinearMap :=
  LinearMap.ext fun f ↦ (toeplitz_mul_apply hb f).symm

private lemma coe_toeplitz_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) (f : HardySpace) :
    ((toeplitz a f : HardySpace) : L2T) =ᵐ[μT] fun t ↦ a t * (f : L2T) t :=
  coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha f ▸
    (Lp.multiplicationOperator_ae a (f : L2T)).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)

private lemma ae_hb0 : ((hardyBasis 0 : HardySpace) : L2T) =ᵐ[μT] fun _ ↦ (1 : ℂ) :=
  (coeFn_fourierLp (T := 1) 2 0).mono fun _ h ↦ by
    rw [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h, fourier_zero]

private lemma toeplitz_diskCircleZeroFactor_one_pow (r : ℕ) :
    toeplitz (diskCircleZeroFactor 1 ^ r) (hardyBasis 0) = diskOneAddPow r := by
  induction r with
  | zero =>
      rw [pow_zero, toeplitz_one_eq_id, id_apply, diskOneAddPow_zero]
  | succ r ih =>
      rw [pow_succ', toeplitz_mul_apply
        (pow_mem (diskCircleZeroFactor_mem_hardyMultiplierAlgebra 1) r), ih,
        toeplitz_diskCircleZeroFactor_apply, one_smul, diskOneAddPow_succ]

private lemma prod_filter_ne_one_mem_hardyMultiplierAlgebra {n : ℕ} (w : Fin n → Circle) :
    (∏ j ∈ @Finset.filter (Fin n) (fun j ↦ w j ≠ 1) (Classical.decPred _) Finset.univ,
      diskCircleZeroFactor (w j : ℂ)) ∈
      hardyMultiplierAlgebra :=
  Subalgebra.prod_mem _ fun j _ ↦ diskCircleZeroFactor_mem_hardyMultiplierAlgebra (w j : ℂ)

private lemma diskCircleZeroProd_eq_filter_mul_pow {n : ℕ} (w : Fin n → Circle) :
    diskCircleZeroProd w =
      (∏ j ∈ @Finset.filter (Fin n) (fun j ↦ w j ≠ 1) (Classical.decPred _) Finset.univ,
        diskCircleZeroFactor (w j : ℂ)) *
        diskCircleZeroFactor 1 ^
          (@Finset.filter (Fin n) (fun j ↦ w j = 1) (Classical.decPred _) Finset.univ).card := by
  classical
  have h1 : @Finset.filter (Fin n) (fun j ↦ w j ≠ 1) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun j ↦ w j ≠ 1) := by
    ext j; simp
  have h2 : @Finset.filter (Fin n) (fun j ↦ w j = 1) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun j ↦ w j = 1) := by
    ext j; simp
  rw [h1, h2, diskCircleZeroProd_def,
    ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j ↦ w j ≠ 1)]
  congr 1
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ ¬w j ≠ 1) =
      Finset.univ.filter fun j : Fin n ↦ w j = 1 := by
    ext j; simp
  rw [hfilt, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [(Finset.mem_filter.mp hj).2, Circle.coe_one]

private lemma hardyBasis_zero_mem_modelSpace_pow_mul_exp (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    hardyBasis 0 ∈ modelSpace (fLinf 1 ^ (n + 1) * diskExpInner δ) := by
  have hmem : fLinf 1 ^ n * diskExpInner δ ∈ hardyMultiplierAlgebra :=
    mul_mem (pow_mem (isInnerMultiplier_fourierLp_natCast 1).mem_hardyMultiplierAlgebra n)
      (diskExpInner_spec hδ).1.mem_hardyMultiplierAlgebra
  rw [mem_modelSpace_iff]
  intro u
  rw [pow_succ', mul_assoc, toeplitz_mul_apply hmem, ← hardyShift_def, ← adjoint_inner_right,
    adjoint_hardyShift_hardyBasis_zero, inner_zero_right]

private lemma hardyBasis_zero_ne_toeplitz_diskCircleZeroFactor (w₀ : Circle) (g : HardySpace) :
    toeplitz (diskCircleZeroFactor (w₀ : ℂ)) g ≠ hardyBasis 0 := by
  intro heq
  let P : Polynomial ℂ := X + C (w₀ : ℂ)
  let Q : Polynomial ℂ := 1
  let ζ₀ : ℂ := -(w₀ : ℂ)
  have hP : P ≠ 0 := X_add_C_ne_zero (w₀ : ℂ)
  have hζ₀ : ‖ζ₀‖ = 1 := by simp [ζ₀]
  have hP_root : P.IsRoot ζ₀ := by simp [P, ζ₀]
  have hQ_mult : Q.rootMultiplicity ζ₀ = 0 :=
    (Polynomial.rootMultiplicity_eq_zero_iff).mpr fun h ↦ by simp [Q, Polynomial.IsRoot] at h
  have hlt : Q.rootMultiplicity ζ₀ < P.rootMultiplicity ζ₀ := by
    rw [hQ_mult]
    exact (Polynomial.rootMultiplicity_pos hP).mpr hP_root
  have hae : ∀ᵐ t : UnitAddCircle ∂μT,
      P.eval (AddCircle.toCircle t : ℂ) * (g : L2T) t = Q.eval (AddCircle.toCircle t : ℂ) := by
    filter_upwards [coe_toeplitz_ae (diskCircleZeroFactor_mem_hardyMultiplierAlgebra (w₀ : ℂ)) g,
      ae_diskCircleZeroFactor (w₀ : ℂ), ae_hb0] with t htp hfac hb0
    have hpt := congrFun (congrArg (fun x : HardySpace ↦ ((x : L2T) : _ → ℂ)) heq) t
    rw [htp, hfac, hb0] at hpt
    simpa [P, Q] using hpt
  exact one_ne_zero (eq_zero_of_rootMultiplicity_lt_poly_mul_ae_eq_on_circle hP hζ₀ hlt hae).1

/-! ### Proposition 4.7 (`\label{prop pn}`, `\label{pn}`): Sharp Formula and Disproof -/

section PropCirclePoly

/-- **Sharp repair of Proposition 4.7** (`\label{prop pn}`, `\label{pn}`, `main.tex:458–470`):
for every $n \in \mathbb{N}$, $w : \mathrm{Fin}\,n \to \mathbb{T}$, and $\delta > 0$, letting
$r = \#\{j \mid w_j = 1\}$,
$$A(\widetilde{p}_n) = \Bigl(\prod_{w_j \neq 1} (z + w_j)\Bigr) K_{z^{r+1}\phi^\delta}.$$ -/
theorem diskSpanA_diskCirclePoly_eq_toeplitz_modelSpace
    {n : ℕ} (w : Fin n → Circle) {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (diskCirclePoly w) =
      (modelSpace (fourierLp (T := 1) ∞ 1 ^
        ((@Finset.filter (Fin n) (fun j ↦ w j = 1) (Classical.decPred _) Finset.univ).card + 1) *
        diskExpInner δ)).map
        (toeplitz (∏ j ∈ @Finset.filter (Fin n) (fun j ↦ w j ≠ 1) (Classical.decPred _)
          Finset.univ, diskCircleZeroFactor (w j : ℂ))).toLinearMap := by
  let s : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun j ↦ w j ≠ 1) (Classical.decPred _) Finset.univ
  let r : ℕ := (@Finset.filter (Fin n) (fun j ↦ w j = 1) (Classical.decPred _) Finset.univ).card
  let P : LinfT := ∏ j ∈ s, diskCircleZeroFactor (w j : ℂ)
  have hP_alg : P ∈ hardyMultiplierAlgebra := prod_filter_ne_one_mem_hardyMultiplierAlgebra w
  have hpoly : diskCirclePoly w = toeplitz P (diskOneAddPow r) := by
    rw [diskCirclePoly_def, diskCircleZeroProd_eq_filter_mul_pow w,
      toeplitz_mul_apply (pow_mem (diskCircleZeroFactor_mem_hardyMultiplierAlgebra 1) r),
      toeplitz_diskCircleZeroFactor_one_pow r]
  rw [hpoly, diskSpanA_toeplitz_eq_topologicalClosure_map hP_alg δ (diskOneAddPow r),
    diskSpanA_diskOneAddPow_eq_modelSpace r hδ]
  let e : Fin s.card ≃ s := s.equivFin.symm
  let w' : Fin s.card → Circle := fun k ↦ w (e k).1
  have hw' : ∀ k : Fin s.card, w' k ≠ 1 := fun k ↦ by
    have hk := (e k).2
    simp only [s, Finset.mem_filter] at hk
    exact hk.2
  have hP_eq : P = ∏ k : Fin s.card,
      (fourierLp (T := 1) ∞ 1 + (w' k : ℂ) • (1 : LinfT)) := by
    dsimp only [P]
    rw [← Finset.prod_coe_sort s fun j ↦ diskCircleZeroFactor (w j : ℂ)]
    refine (Fintype.prod_equiv e (fun k ↦ fLinf 1 + (w' k : ℂ) • (1 : LinfT))
      (fun j ↦ diskCircleZeroFactor (w j.1 : ℂ)) fun k ↦ ?_).symm
    exact (diskCircleZeroFactor_def (w' k : ℂ)).symm
  have hcl : IsClosed
      (((modelSpace (fLinf 1 ^ (r + 1) * diskExpInner δ)).map (toeplitz P).toLinearMap :
        Submodule ℂ HardySpace) : Set HardySpace) := by
    rw [hP_eq]
    exact isClosed_map_toeplitz_prod_circle_zero_modelSpace (r + 1) hδ w' hw'
  exact hcl.submodule_topologicalClosure_eq

/-- **All-ones special case of Proposition 4.7:** when $w_j = 1$ for every $j$,
$A(\widetilde{p}_n) = K_{z^{n+1}\phi^\delta}$. -/
theorem diskSpanA_diskCirclePoly_eq_modelSpace_of_eq_one
    {n : ℕ} (w : Fin n → Circle) (hw : ∀ j : Fin n, w j = 1) {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (diskCirclePoly w) =
      modelSpace (fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ) := by
  rw [diskSpanA_diskCirclePoly_eq_toeplitz_modelSpace w hδ]
  have h1 : @Finset.filter (Fin n) (fun j : Fin n ↦ w j = 1) (Classical.decPred _) Finset.univ =
      Finset.univ := by
    ext j
    simp [hw j]
  have h2 : @Finset.filter (Fin n) (fun j : Fin n ↦ w j ≠ 1) (Classical.decPred _) Finset.univ =
      ∅ := by
    ext j
    simp [hw j]
  rw [h1, Finset.card_univ, Fintype.card_fin, h2, Finset.prod_empty, toeplitz_one_eq_id]
  exact Submodule.map_id _

/-- Whenever $\delta > 0$ and $\exists j_0,\, w_{j_0} \neq 1$, the constant function $e_0 = 1$ does
not lie in $A(\widetilde{p}_n)$. -/
theorem hardyBasis_zero_not_mem_diskSpanA_diskCirclePoly_of_exists_ne_one
    {n : ℕ} (w : Fin n → Circle) {δ : ℝ} (hδ : 0 < δ) (hw : ∃ j₀ : Fin n, w j₀ ≠ 1) :
    hardyBasis 0 ∉ diskSpanA δ (diskCirclePoly w) := by
  rcases hw with ⟨j₀, hj₀⟩
  rw [diskSpanA_diskCirclePoly_eq_toeplitz_modelSpace w hδ]
  rintro ⟨k, -, hk⟩
  let s : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun j ↦ w j ≠ 1) (Classical.decPred _) Finset.univ
  have hj₀_mem : j₀ ∈ s := by
    simp [s, hj₀]
  have hprod : (∏ j ∈ s, diskCircleZeroFactor (w j : ℂ)) =
      diskCircleZeroFactor (w j₀ : ℂ) *
        ∏ j ∈ s.erase j₀, diskCircleZeroFactor (w j : ℂ) :=
    (Finset.mul_prod_erase s (fun j ↦ diskCircleZeroFactor (w j : ℂ)) hj₀_mem).symm
  have hrest_alg : (∏ j ∈ s.erase j₀, diskCircleZeroFactor (w j : ℂ)) ∈
      hardyMultiplierAlgebra :=
    Subalgebra.prod_mem _ fun j _ ↦ diskCircleZeroFactor_mem_hardyMultiplierAlgebra (w j : ℂ)
  change toeplitz (∏ j ∈ s, diskCircleZeroFactor (w j : ℂ)) k = hardyBasis 0 at hk
  rw [hprod, toeplitz_mul_apply hrest_alg] at hk
  exact hardyBasis_zero_ne_toeplitz_diskCircleZeroFactor (w j₀) _ hk

/-- **Disproof of literal Proposition 4.7** (`\label{prop pn}`, `main.tex:458–470`):
for every $\delta > 0$, $n \in \mathbb{N}$, and $w : \mathrm{Fin}\,n \to \mathbb{T}$ with
$\exists j_0,\, w_{j_0} \neq 1$,
$$A(\widetilde{p}_n) \neq K_{z^{n+1}\phi^\delta}.$$ -/
theorem diskSpanA_diskCirclePoly_ne_modelSpace_of_exists_ne_one
    {n : ℕ} (w : Fin n → Circle) {δ : ℝ} (hδ : 0 < δ) (hw : ∃ j₀ : Fin n, w j₀ ≠ 1) :
    diskSpanA δ (diskCirclePoly w) ≠
      modelSpace (fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ) := fun heq ↦
  hardyBasis_zero_not_mem_diskSpanA_diskCirclePoly_of_exists_ne_one w hδ hw
    (heq ▸ hardyBasis_zero_mem_modelSpace_pow_mul_exp n hδ.le)

end PropCirclePoly

/-! ### Theorem 4.8 (`\label{thm improvedgeneralg}`): Rational Outer Functions -/

section ThmRationalOuter

/-- Factoring form of Theorem 4.8: for
$q \in H^\infty(\mathbb{T}) \cap L^\infty(\mathbb{T})^\times$,
$A(q \widetilde{p}_n) = T_q(A(\widetilde{p}_n))$. -/
theorem diskSpanA_toeplitz_mul_diskCirclePoly_eq_map
    {n : ℕ} (w : Fin n → Circle) {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hq : q ∈ hardyMultiplierAlgebra) (hu : IsUnit q) (δ : ℝ) :
    diskSpanA δ (toeplitz q (diskCirclePoly w)) =
      (diskSpanA δ (diskCirclePoly w)).map (toeplitz q).toLinearMap :=
  diskSpanA_toeplitz_of_isUnit hq hu δ (diskCirclePoly w)

/-- **Sharp repair of Theorem 4.8** (`\label{thm improvedgeneralg}`, `main.tex:473–474`):
for every $w : \mathrm{Fin}\,n \to \mathbb{T}$, $q \in H^\infty(\mathbb{T}) \cap
L^\infty(\mathbb{T})^\times$, and $\delta > 0$,
$$A(q \widetilde{p}_n) = \Bigl(q \prod_{w_j \neq 1} (z + w_j)\Bigr) K_{z^{r+1}\phi^\delta},$$
where $r = \#\{j \mid w_j = 1\}$. -/
theorem diskSpanA_toeplitz_mul_diskCirclePoly_eq
    {n : ℕ} (w : Fin n → Circle) {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hq : q ∈ hardyMultiplierAlgebra) (hu : IsUnit q) {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (toeplitz q (diskCirclePoly w)) =
      (modelSpace (fourierLp (T := 1) ∞ 1 ^
        ((@Finset.filter (Fin n) (fun j ↦ w j = 1) (Classical.decPred _) Finset.univ).card + 1) *
        diskExpInner δ)).map
        (toeplitz (q * ∏ j ∈ @Finset.filter (Fin n) (fun j ↦ w j ≠ 1) (Classical.decPred _)
          Finset.univ, diskCircleZeroFactor (w j : ℂ))).toLinearMap := by
  rw [diskSpanA_toeplitz_of_isUnit hq hu δ (diskCirclePoly w),
    diskSpanA_diskCirclePoly_eq_toeplitz_modelSpace w hδ, ← Submodule.map_comp,
    toeplitz_comp_toLinearMap (prod_filter_ne_one_mem_hardyMultiplierAlgebra w)]

/-- **All-ones special case of Theorem 4.8:** when $w_j = 1$ for every $j$,
$A(q \widetilde{p}_n) = T_q(K_{z^{n+1}\phi^\delta})$. -/
theorem diskSpanA_toeplitz_mul_diskCirclePoly_eq_of_eq_one
    {n : ℕ} (w : Fin n → Circle) (hw : ∀ j : Fin n, w j = 1)
    {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hq : q ∈ hardyMultiplierAlgebra) (hu : IsUnit q) {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (toeplitz q (diskCirclePoly w)) =
      (modelSpace (fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ)).map
        (toeplitz q).toLinearMap := by
  rw [diskSpanA_toeplitz_of_isUnit hq hu δ (diskCirclePoly w),
    diskSpanA_diskCirclePoly_eq_modelSpace_of_eq_one w hw hδ]

/-- **Disproof of literal Theorem 4.8** (`\label{thm improvedgeneralg}`, `main.tex:473–474`):
for every $q \in H^\infty(\mathbb{T}) \cap L^\infty(\mathbb{T})^\times$, $\delta > 0$, and
$w : \mathrm{Fin}\,n \to \mathbb{T}$ with $\exists j_0,\, w_{j_0} \neq 1$,
$$A(q \widetilde{p}_n) \neq T_q(K_{z^{n+1}\phi^\delta}).$$ -/
theorem diskSpanA_toeplitz_mul_diskCirclePoly_ne_of_exists_ne_one
    {n : ℕ} (w : Fin n → Circle) {q : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hq : q ∈ hardyMultiplierAlgebra) (hu : IsUnit q) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∃ j₀ : Fin n, w j₀ ≠ 1) :
    diskSpanA δ (toeplitz q (diskCirclePoly w)) ≠
      (modelSpace (fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ)).map
        (toeplitz q).toLinearMap := by
  rw [diskSpanA_toeplitz_of_isUnit hq hu δ (diskCirclePoly w)]
  intro heq
  exact diskSpanA_diskCirclePoly_ne_modelSpace_of_exists_ne_one w hδ hw
    (Submodule.map_injective_of_injective
      (isClosedEmbedding_toeplitz_of_isUnit hq hu).injective heq)

/-- Concrete witness refuting literal Theorem 4.8 at $q = 1$, $n = 1$, $w = (-1)$, $\delta = 1$. -/
theorem diskSpanA_toeplitz_one_mul_neg_one_ne :
    diskSpanA 1 (toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (diskCirclePoly ![(-1 : Circle)])) ≠
      (modelSpace (fourierLp (T := 1) ∞ 1 ^ 2 * diskExpInner 1)).map
        (toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))).toLinearMap :=
  diskSpanA_toeplitz_mul_diskCirclePoly_ne_of_exists_ne_one ![(-1 : Circle)]
    (one_mem hardyMultiplierAlgebra) isUnit_one zero_lt_one
    ⟨0, fun h ↦ absurd (congrArg (fun c : Circle ↦ (c : ℂ)) h) (by norm_num)⟩

end ThmRationalOuter

/-! ### Remark 4.11(1)–(2) (`main.tex:493–495`): Inner Factors and General Factorization -/

section RemarkInnerFactor

private lemma norm_diskFunction_zero_lt_one_of_nonconstant_inner
    {θ : LinfT} (hθ : IsInnerMultiplier θ) (hθ_nc : ∀ c : ℂ, θ ≠ c • (1 : LinfT)) :
    ‖(toeplitz θ (hardyBasis 0)).diskFunction 0‖ < 1 := by
  let θ₀ : HardySpace := toeplitz θ (hardyBasis 0)
  let c : ℂ := θ₀.diskFunction 0
  have hθ₀_norm : ‖θ₀‖ = 1 := by
    rw [norm_toeplitz_apply_eq_of_isInnerMultiplier hθ, hardyBasis.orthonormal.1 0]
  have he₀_norm : ‖hardyBasis 0‖ = 1 := hardyBasis.orthonormal.1 0
  have hinner : ⟪hardyBasis 0, θ₀⟫_ℂ = c := by
    rw [← hardyBasis.repr_apply_apply θ₀ 0, hardyBasis_repr, Nat.cast_zero,
      ← HardySpace.diskFunction_apply_zero]
  have hsq : ‖θ₀ - c • hardyBasis 0‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hθ₀_norm, he₀_norm, mul_one, inner_smul_right,
      ← inner_conj_symm θ₀ (hardyBasis 0), hinner]
    have hmul : RCLike.re (c * (starRingEnd ℂ) c) = ‖c‖ ^ 2 := by
      rw [RCLike.re_eq_complex_re, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hmul]; ring
  have hle : ‖c‖ ≤ 1 := by
    have : 0 ≤ 1 - ‖c‖ ^ 2 := hsq ▸ sq_nonneg _
    nlinarith [norm_nonneg c]
  refine lt_of_le_of_ne hle fun h1 ↦ ?_
  have hdiff : θ₀ - c • hardyBasis 0 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, hsq, h1]; ring
  have hθ₀_eq : θ₀ = c • hardyBasis 0 := sub_eq_zero.mp hdiff
  refine hθ_nc c (Lp.ext ?_)
  filter_upwards [coe_toeplitz_ae hθ.mem_hardyMultiplierAlgebra (hardyBasis 0),
    Lp.coeFn_smul c (hardyBasis 0 : L2T), ae_hb0, Lp.coeFn_smul c (1 : LinfT),
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t htp hsm hb0 hsm1 h1'
  have hpt := congrFun (congrArg (fun x : HardySpace ↦ ((x : L2T) : _ → ℂ)) hθ₀_eq) t
  rw [htp, hb0, mul_one] at hpt
  rw [hpt, hsm1, Pi.smul_apply, h1', Pi.one_apply, smul_eq_mul, mul_one]
  change ((c • hardyBasis 0 : HardySpace) : L2T) t = c
  rw [show ((c • hardyBasis 0 : HardySpace) : L2T) = c • (hardyBasis 0 : L2T) from rfl,
    hsm, Pi.smul_apply, hb0, smul_eq_mul, mul_one]

private lemma eq_zero_of_forall_mem_range_toeplitz_pow
    {θ : LinfT} (hθ : IsInnerMultiplier θ) (hθ_nc : ∀ c : ℂ, θ ≠ c • (1 : LinfT))
    {h : HardySpace}
    (hdiv : ∃ u : ℕ → HardySpace, u 0 = h ∧ ∀ k : ℕ, toeplitz θ (u (k + 1)) = u k) :
    h = 0 := by
  rcases hdiv with ⟨u, hu0, hustep⟩
  have hunorm (k : ℕ) : ‖u k‖ = ‖h‖ := by
    induction k with
    | zero => rw [hu0]
    | succ k ih =>
        rw [← ih, ← hustep k, norm_toeplitz_apply_eq_of_isInnerMultiplier hθ]
  have hudisk (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
      h.diskFunction z =
        ((toeplitz θ (hardyBasis 0)).diskFunction z) ^ k * (u k).diskFunction z := by
    induction k with
    | zero => rw [pow_zero, one_mul, hu0]
    | succ k ih =>
        rw [ih, ← hustep k,
          diskFunction_toeplitz_apply hθ.mem_hardyMultiplierAlgebra (u (k + 1)) hz,
          pow_succ]; ring
  have h0_lt : ‖(toeplitz θ (hardyBasis 0)).diskFunction 0‖ < 1 :=
    norm_diskFunction_zero_lt_one_of_nonconstant_inner hθ hθ_nc
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖(toeplitz θ (hardyBasis 0)).diskFunction z‖) 0 :=
    ((toeplitz θ (hardyBasis 0)).differentiableOn_diskFunction.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).norm
  have hnhds : ∀ᶠ z in 𝓝 (0 : ℂ), ‖(toeplitz θ (hardyBasis 0)).diskFunction z‖ < 1 :=
    hcont.eventually (gt_mem_nhds h0_lt)
  have hball_nhds : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
  have hev_zero : h.diskFunction =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [hnhds, hball_nhds] with z hz_lt hz_ball
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
    have hbd (k : ℕ) : ‖h.diskFunction z‖ ≤
        ‖(toeplitz θ (hardyBasis 0)).diskFunction z‖ ^ k * (‖h‖ / √(1 - ‖z‖ ^ 2)) := by
      rw [hudisk k hz1, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        ((hunorm k ▸ (u k).norm_diskFunction_le hz1)) (pow_nonneg (norm_nonneg _) k)
    have htend : Tendsto
        (fun k : ℕ ↦ ‖(toeplitz θ (hardyBasis 0)).diskFunction z‖ ^ k *
          (‖h‖ / √(1 - ‖z‖ ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz_lt).mul_const
        (‖h‖ / √(1 - ‖z‖ ^ 2))
    have hle0 : ‖h.diskFunction z‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbd)
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  have hanal : AnalyticOnNhd ℂ h.diskFunction (Metric.ball (0 : ℂ) 1) :=
    h.differentiableOn_diskFunction.analyticOnNhd Metric.isOpen_ball
  exact (HardySpace.eqOn_diskFunction_zero_iff (x := h)).mp
    (hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hev_zero)

/-- **Remark 4.11(1), outer failure** (`main.tex:493`): if $\theta$ is a nonconstant inner
multiplier, then $T_\theta h$ is never outer in $H^2(\mathbb{D})$. -/
theorem not_isOuterHardy_toeplitz_of_nonconstant_inner
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (hθ_nc : ∀ c : ℂ, θ ≠ c • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) (h : HardySpace) :
    ¬ IsOuterHardy (toeplitz θ h) := fun hout ↦ by
  obtain ⟨⟨γ, hγ⟩, -⟩ := isOuterHardy_of_toeplitz_isOuterHardy hθ hout
  exact hθ_nc (γ : ℂ) hγ

/-- **Remark 4.11(1)** (`main.tex:493`): if $\theta$ is a nonconstant inner multiplier, $h \neq 0$,
and $\delta \ge 0$, then $A(\theta h) = T_\theta(A(h))$ is not a Toeplitz kernel $\ker T_F$ for any
symbol $F \in L^\infty(\mathbb{T})$. -/
theorem not_eq_ker_toeplitz_diskSpanA_of_nonconstant_inner
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (hθ_nc : ∀ c : ℂ, θ ≠ c • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    {h : HardySpace} (hh : h ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    diskSpanA δ (toeplitz θ h) ≠ LinearMap.ker (toeplitz F : HardySpace →ₗ[ℂ] HardySpace) := by
  intro heq
  let M : Submodule ℂ HardySpace := diskSpanA δ (toeplitz θ h)
  have hM_eq : M = (diskSpanA δ h).map (toeplitz θ).toLinearMap :=
    diskSpanA_toeplitz_of_isInnerMultiplier hθ δ h
  have hM_inv : IsNearlyInvariant (toeplitz θ) M := by
    change IsNearlyInvariant (toeplitz θ) (diskSpanA δ (toeplitz θ h))
    rw [heq]
    exact isNearlyInvariant_toeplitz_ker_toeplitz hθ F
  have hh_mem : h ∈ M :=
    (isNearlyInvariant_iff.mp hM_inv) h (self_mem_diskSpanA hδ (toeplitz θ h))
  have hstep : ∀ x : HardySpace, x ∈ M → ∃ y : HardySpace, y ∈ M ∧ toeplitz θ y = x := by
    intro x hx
    rcases (hM_eq ▸ hx) with ⟨y, -, hyx⟩
    exact ⟨y, (isNearlyInvariant_iff.mp hM_inv) y (hyx.symm ▸ hx), hyx⟩
  let seq : ℕ → {x : HardySpace // x ∈ M} :=
    Nat.rec ⟨h, hh_mem⟩ fun _ p ↦
      ⟨(hstep p.1 p.2).choose, (hstep p.1 p.2).choose_spec.1⟩
  have hdiv : ∃ u : ℕ → HardySpace, u 0 = h ∧ ∀ k : ℕ, toeplitz θ (u (k + 1)) = u k :=
    ⟨fun k ↦ (seq k).1, rfl, fun k ↦ (hstep (seq k).1 (seq k).2).choose_spec.2⟩
  exact hh (eq_zero_of_forall_mem_range_toeplitz_pow hθ hθ_nc hdiv)

/-- Non-vacuity witness for Remark 4.11(1): for $\theta(z) = z$ (`fourierLp ∞ 1`), $h = e_0$, and
$\delta = 1$, $A(z)$ is not a Toeplitz kernel. -/
theorem not_eq_ker_toeplitz_diskSpanA_hardyShift_hardyBasis_zero
    (F : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    diskSpanA 1 (toeplitz (fourierLp (T := 1) ∞ 1) (hardyBasis 0)) ≠
      LinearMap.ker (toeplitz F : HardySpace →ₗ[ℂ] HardySpace) := by
  have h1_in : IsInnerMultiplier (fLinf 1) := by
    simpa [fLinf] using isInnerMultiplier_fourierLp_natCast 1
  refine not_eq_ker_toeplitz_diskSpanA_of_nonconstant_inner
    h1_in (fun c hc ↦ ?_) isOuterHardy_hardyBasis_zero.ne_zero zero_le_one F
  have h1 := congrArg (fun a : LinfT ↦ (toeplitz a (hardyBasis 0)).diskFunction 0) hc
  have h2 : (toeplitz (fLinf 1) (hardyBasis 0)).diskFunction 0 = 0 := by
    rw [← hardyShift_def, diskFunction_hardyShift _ (by norm_num), zero_mul]
  have h3 : (toeplitz (c • (1 : LinfT)) (hardyBasis 0)).diskFunction 0 = c := by
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, toeplitz_one_eq_id, id_apply,
      HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
  rw [h2, h3] at h1
  have hnorm := congrArg norm hc
  rw [h1.symm, zero_smul, norm_zero, h1_in.norm_eq_one] at hnorm
  exact one_ne_zero hnorm

/-- **Remark 4.11(2), general factorization** (`main.tex:495`): for an inner multiplier $\theta$,
an invertible analytic multiplier $u \in H^\infty(\mathbb{T}) \cap L^\infty(\mathbb{T})^\times$,
and any $p \in H^2(\mathbb{D})$,
$$A(\theta u p) = T_{\theta u}(A(p)).$$ -/
theorem diskSpanA_inner_unit_eq_map
    {θ u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (hu_alg : u ∈ hardyMultiplierAlgebra) (hu_unit : IsUnit u)
    (δ : ℝ) (p : HardySpace) :
    diskSpanA δ (toeplitz θ (toeplitz u p)) =
      (diskSpanA δ p).map (toeplitz (θ * u)).toLinearMap := by
  rw [diskSpanA_toeplitz_of_isInnerMultiplier hθ δ (toeplitz u p),
    diskSpanA_toeplitz_of_isUnit hu_alg hu_unit δ p, ← Submodule.map_comp,
    toeplitz_comp_toLinearMap hu_alg]

/-- **Remark 4.11(2), rational outer factor** (`main.tex:495`): combining the $\theta u p$
factorization with the sharp Proposition 4.7 formula yields
$$A(\theta u \widetilde{p}_n) =
  \Bigl(\theta u \prod_{w_j \neq 1} (z + w_j)\Bigr) K_{z^{r+1}\phi^\delta},$$
where $r = \#\{j \mid w_j = 1\}$. -/
theorem diskSpanA_inner_unit_poly_eq
    {θ u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (hu_alg : u ∈ hardyMultiplierAlgebra) (hu_unit : IsUnit u)
    {n : ℕ} (w : Fin n → Circle) {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (toeplitz θ (toeplitz u (diskCirclePoly w))) =
      (modelSpace (fourierLp (T := 1) ∞ 1 ^
        ((@Finset.filter (Fin n) (fun j ↦ w j = 1) (Classical.decPred _) Finset.univ).card + 1) *
        diskExpInner δ)).map
        (toeplitz (θ * u * ∏ j ∈ @Finset.filter (Fin n) (fun j ↦ w j ≠ 1) (Classical.decPred _)
          Finset.univ, diskCircleZeroFactor (w j : ℂ))).toLinearMap := by
  rw [diskSpanA_inner_unit_eq_map hθ hu_alg hu_unit δ (diskCirclePoly w),
    diskSpanA_diskCirclePoly_eq_toeplitz_modelSpace w hδ, ← Submodule.map_comp,
    toeplitz_comp_toLinearMap (prod_filter_ne_one_mem_hardyMultiplierAlgebra w)]

end RemarkInnerFactor

end Papers.arxiv_2309_08306
