module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12846.BilinearForms

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Dual Representations of Generalized Geometric Representations

Formalization of Subsection 4.4 of Hongsheng Hu, *"Reflection Representations of Coxeter Groups
and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), assuming finite Coxeter matrix entries
`M r t ≠ 0` and finite rank `B`:

* **Dual basis and Equations `(4.8)`–`(4.10)`** (`ggrDualBasis`, `dualReflVec`,
  `ggrRep_dual_simple_dualBasis_self`, `ggrRep_dual_simple_dualBasis_of_ne`,
  `ggrRep_dual_simple_dualBasis_eq_sub`, `isReflectionAt_ggrRep_dual_simple`,
  `FiniteGGRCoeff.dual`, `FiniteGGRCoeff.dual_assocChar`).
* **Lemma 4.18** (`ggrRep_dual_simple_dualReflVec_of_ne`,
  `ggrRep_dual_simple_dualReflVec_self`, `linearIndependent_dualReflVec_pair`): action of
  `cs.simple r` on the reflection vectors `dualReflVec c t` (`β_t`) and linear independence of
  every distinct pair `{β_r, β_t}`.
* **Theorem 4.19** (`dualSubrep`, `linearIndependent_dualReflVec_iff_isUnit_ggrMatrix`,
  `ggrRep_dual_equiv_dual_of_isUnit_ggrMatrix`, `isRRep_dualSubrep`,
  `dualSubrepEquivQuotientInvariantsDual`, `ggrRep_dual_quotient_dualSubrep_trivial`):
  duality between `ggrRep cs c` and `ggrRep cs c.dual` via the matrix `ggrMatrix c`, structure of
  the R-subrepresentation `V' = span {β_s | s ∈ S}` and its trivial quotient `V* / V'`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

open scoped Matrix

section DualBasisAndEquations

variable {B W : Type*} [Group W] [Fintype B] {M : CoxeterMatrix B}

/-- Dual basis `ggrDualBasis : Module.Basis B ℂ (Module.Dual ℂ (B →₀ ℂ))` of the simple-root
basis `Finsupp.basisSingleOne`. -/
noncomputable def ggrDualBasis : Module.Basis B ℂ (Module.Dual ℂ (B →₀ ℂ)) := by
  classical
  exact (Finsupp.basisSingleOne : Module.Basis B ℂ (B →₀ ℂ)).dualBasis

@[simp]
theorem ggrDualBasis_apply_single_self (r : B) :
    (ggrDualBasis (B := B) r) (Finsupp.single r 1) = 1 := by
  classical
  simp [ggrDualBasis]

@[simp]
theorem ggrDualBasis_apply_single_of_ne {r t : B} (hrt : r ≠ t) :
    (ggrDualBasis (B := B) r) (Finsupp.single t 1) = 0 := by
  classical
  simp [ggrDualBasis, hrt.symm]

private lemma ggrDualBasis_eval_single [DecidableEq B] (r t : B) :
    (ggrDualBasis (B := B) r) (Finsupp.single t 1) = if r = t then 1 else 0 := by
  by_cases hrt : r = t
  · subst hrt; simp
  · simp [hrt, ggrDualBasis_apply_single_of_ne hrt]

/-- The reflection vector `β_s` (`§4.4`, Equation `(4.9)`) in `(B →₀ ℂ)*` associated to a simple
reflection `s : B` in `(ggrRep cs c).dual`. -/
noncomputable def dualReflVec (c : FiniteGGRCoeff M) (s : B) : Module.Dual ℂ (B →₀ ℂ) := by
  classical
  exact ggrDualBasis s - ∑ t ∈ Finset.univ.erase s,
    (((c.a s t : ℂ) / (c.a t s : ℂ)) *
      (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ)) • ggrDualBasis t

theorem dualReflVec_eq_sum_ggrMatrix (c : FiniteGGRCoeff M) (s : B) :
    dualReflVec c s = ∑ t : B, (ggrMatrix c s t) • ggrDualBasis t := by
  classical
  rw [dualReflVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), ggrMatrix_apply_self, one_smul,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hst : s ≠ t := (Finset.ne_of_mem_erase ht).symm
  rw [ggrMatrix_apply_of_ne c hst, neg_smul]

@[simp]
theorem dualReflVec_apply_single (c : FiniteGGRCoeff M) (s t : B) :
    dualReflVec c s (Finsupp.single t 1) = ggrMatrix c s t := by
  classical
  rw [dualReflVec_eq_sum_ggrMatrix]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ggrDualBasis_eval_single, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- **Equation `(4.8)` (diagonal)**: `s • α_s* = α_s* - 2 β_s` in `(ggrRep cs c).dual`. -/
theorem ggrRep_dual_simple_dualBasis_eq_sub (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (s : B) :
    (ggrRep cs c).dual (cs.simple s) (ggrDualBasis s) = ggrDualBasis s - 2 • dualReflVec c s := by
  classical
  refine (Finsupp.basisSingleOne : Module.Basis B ℂ (B →₀ ℂ)).ext fun t ↦ ?_
  simp only [Finsupp.coe_basisSingleOne, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, CoxeterSystem.inv_simple, LinearMap.sub_apply, LinearMap.smul_apply,
    dualReflVec_apply_single]
  by_cases hst : s = t
  · subst hst
    rw [ggrRep_simple_single_self, map_neg, ggrDualBasis_apply_single_self, ggrMatrix_apply_self]
    ring
  · rw [ggrRep_simple_single_of_ne cs c hst, map_add, map_smul, ggrDualBasis_apply_single_of_ne hst,
      ggrDualBasis_apply_single_self, ggrMatrix_apply_of_ne c hst, smul_eq_mul, mul_one, zero_add]
    ring

/-- **Equation `(4.8)` (expanded)**: `s • α_s*` in terms of `ggrDualBasis`. -/
theorem ggrRep_dual_simple_dualBasis_self [DecidableEq B] (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) (s : B) :
    (ggrRep cs c).dual (cs.simple s) (ggrDualBasis s) =
      -ggrDualBasis s + ∑ t ∈ Finset.univ.erase s,
        (2 * ((c.a s t : ℂ) / (c.a t s : ℂ)) *
          (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ)) • ggrDualBasis t := by
  rw [ggrRep_dual_simple_dualBasis_eq_sub, dualReflVec, smul_sub, Finset.smul_sum]
  have hterm : ∀ t : B, (2 : ℕ) •
      ((((c.a s t : ℂ) / (c.a t s : ℂ)) *
        (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ)) • ggrDualBasis t) =
      (2 * ((c.a s t : ℂ) / (c.a t s : ℂ)) *
        (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ)) • ggrDualBasis t := fun t ↦ by
    rw [two_smul, ← add_smul]; congr 1; ring
  simp_rw [hterm]
  have hsum : (∑ t ∈ @Finset.erase B (Classical.decEq B) Finset.univ s,
      (2 * ((c.a s t : ℂ) / (c.a t s : ℂ)) *
        (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ)) • ggrDualBasis t) =
      ∑ t ∈ Finset.univ.erase s,
        (2 * ((c.a s t : ℂ) / (c.a t s : ℂ)) *
          (Real.cos ((c.k s t : ℝ) * Real.pi / M s t) : ℂ)) • ggrDualBasis t :=
    Finset.sum_congr (by ext t; simp) (fun _ _ ↦ rfl)
  rw [hsum, two_smul]; abel

/-- **Equation `(4.8)` (off-diagonal)**: `s • α_t* = α_t*` for `t ≠ s`. -/
theorem ggrRep_dual_simple_dualBasis_of_ne (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {s t : B} (hst : s ≠ t) :
    (ggrRep cs c).dual (cs.simple s) (ggrDualBasis t) = ggrDualBasis t := by
  refine (Finsupp.basisSingleOne : Module.Basis B ℂ (B →₀ ℂ)).ext fun u ↦ ?_
  simp only [Finsupp.coe_basisSingleOne, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, CoxeterSystem.inv_simple]
  by_cases hsu : s = u
  · subst hsu
    rw [ggrRep_simple_single_self, map_neg, ggrDualBasis_apply_single_of_ne hst.symm, neg_zero]
  · rw [ggrRep_simple_single_of_ne cs c hsu, map_add, map_smul,
      ggrDualBasis_apply_single_of_ne hst.symm, smul_zero, add_zero]

/-- **Equation `(4.10)`**: `(ggrRep cs c).dual (cs.simple s)` is a reflection with reflection
vector `dualReflVec c s` and reflection hyperplane `span {α_t* | t ≠ s}`. -/
theorem isReflectionAt_ggrRep_dual_simple (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (s : B) :
    IsReflectionAt ((ggrRep cs c).dual (cs.simple s)) (dualReflVec c s) := by
  classical
  let ev : Module.Dual ℂ (Module.Dual ℂ (B →₀ ℂ)) :=
    { toFun := fun φ ↦ 2 * φ (Finsupp.single s 1)
      map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
  have hev : ev (dualReflVec c s) = 2 := by
    change 2 * dualReflVec c s (Finsupp.single s 1) = 2
    rw [dualReflVec_apply_single, ggrMatrix_apply_self, mul_one]
  have heq : (ggrRep cs c).dual (cs.simple s) = (Module.reflection hev).toLinearMap := by
    refine (ggrDualBasis (B := B)).ext fun t ↦ ?_
    rw [LinearEquiv.coe_toLinearMap, Module.reflection_apply]
    change _ = ggrDualBasis t - (2 * (ggrDualBasis (B := B) t) (Finsupp.single s 1)) •
      dualReflVec c s
    by_cases hst : s = t
    · subst hst
      rw [ggrRep_dual_simple_dualBasis_eq_sub, ggrDualBasis_apply_single_self, mul_one,
        two_smul, ← one_add_one_eq_two, add_smul, one_smul]
    · rw [ggrRep_dual_simple_dualBasis_of_ne cs c hst,
        ggrDualBasis_apply_single_of_ne (Ne.symm hst), mul_zero, zero_smul, sub_zero]
  rw [heq]; exact isReflectionAt_reflection hev

/-- Dual GGR parameter datum `c.dual` obtained by inverting `c.a` (equivalently transposing
`(r, t) ↦ (t, r)`): `c.dual.a r t = c.a t r`. -/
@[expose]
def FiniteGGRCoeff.dual {B' : Type*} {M' : CoxeterMatrix B'} (c : FiniteGGRCoeff M') :
    FiniteGGRCoeff M' where
  toFiniteGGRAngle := c.toFiniteGGRAngle
  a r t := c.a t r
  a_diag r := c.a_diag r

@[simp] theorem FiniteGGRCoeff.dual_k {B' : Type*} {M' : CoxeterMatrix B'}
    (c : FiniteGGRCoeff M') (r t : B') : c.dual.k r t = c.k r t := rfl

@[simp] theorem FiniteGGRCoeff.dual_a {B' : Type*} {M' : CoxeterMatrix B'}
    (c : FiniteGGRCoeff M') (r t : B') : c.dual.a r t = c.a t r := rfl

@[simp] theorem FiniteGGRCoeff.dual_assocGraph {B' : Type*} {M' : CoxeterMatrix B'}
    (c : FiniteGGRCoeff M') : c.dual.assocGraph = c.assocGraph := rfl

/-- The associated homology character of `c.dual` is the inverse `c.assocChar⁻¹`. -/
@[simp] theorem FiniteGGRCoeff.dual_assocChar {B' : Type*} {M' : CoxeterMatrix B'}
    (c : FiniteGGRCoeff M') : c.dual.assocChar = c.assocChar⁻¹ := by
  have hc : c.dual.assocOneCocycle = c.assocOneCocycle⁻¹ := by
    ext d : 2
    change c.a d.toProd.1 d.toProd.2 * (c.a d.toProd.2 d.toProd.1)⁻¹ =
      (c.a d.toProd.2 d.toProd.1 * (c.a d.toProd.1 d.toProd.2)⁻¹)⁻¹
    rw [mul_inv, inv_inv, mul_comm]
  change c.dual.assocOneCocycle.toHomologyChar = c.assocOneCocycle.toHomologyChar⁻¹
  rw [hc]
  exact SimpleGraph.OneCocycle.toHomologyChar_inv c.assocOneCocycle

theorem ggrMatrix_dual {B' : Type*} {M' : CoxeterMatrix B'} (c : FiniteGGRCoeff M') :
    ggrMatrix c.dual = (ggrMatrix c)ᵀ := by
  ext r t; by_cases hrt : r = t
  · subst hrt; simp
  · rw [Matrix.transpose_apply, ggrMatrix_apply_of_ne _ hrt, ggrMatrix_apply_of_ne _ (Ne.symm hrt),
      c.dual_a, c.dual_a, c.dual_k, c.k_symm t r, M'.symmetric t r]

end DualBasisAndEquations

/-! ### Lemma 4.18: Action on `dualReflVec` and Pairwise Linear Independence -/

section Lemma417

variable {B W : Type*} [Group W] [Fintype B] {M : CoxeterMatrix B}

/-- **Lemma 4.18(1) (diagonal)**: `s • β_s = -β_s`. -/
theorem ggrRep_dual_simple_dualReflVec_self (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (s : B) :
    (ggrRep cs c).dual (cs.simple s) (dualReflVec c s) = -dualReflVec c s :=
  (isReflectionAt_ggrRep_dual_simple cs c s).apply_self

/-- **Lemma 4.18(1)**: Action of `cs.simple r` on `dualReflVec c t` (`β_t`). -/
theorem ggrRep_dual_simple_dualReflVec_of_ne (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {r t : B} (hrt : r ≠ t) :
    (ggrRep cs c).dual (cs.simple r) (dualReflVec c t) =
      dualReflVec c t +
        (2 * ((c.a t r : ℂ) / (c.a r t : ℂ)) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) • dualReflVec c r := by
  classical
  have hsplit : dualReflVec c t =
      ggrDualBasis t - (∑ u ∈ (Finset.univ.erase t).erase r,
        (((c.a t u : ℂ) / (c.a u t : ℂ)) *
          (Real.cos ((c.k t u : ℝ) * Real.pi / M t u) : ℂ)) • ggrDualBasis u) -
        (((c.a t r : ℂ) / (c.a r t : ℂ)) *
          (Real.cos ((c.k t r : ℝ) * Real.pi / M t r) : ℂ)) • ggrDualBasis r := by
    rw [dualReflVec, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrt, Finset.mem_univ r⟩)]
    abel
  rw [hsplit, map_sub, map_sub, map_smul, map_sum]
  have h1 : (ggrRep cs c).dual (cs.simple r) (ggrDualBasis t) = ggrDualBasis t :=
    ggrRep_dual_simple_dualBasis_of_ne cs c hrt
  have h2 : ∑ u ∈ (Finset.univ.erase t).erase r,
      (ggrRep cs c).dual (cs.simple r) ((((c.a t u : ℂ) / (c.a u t : ℂ)) *
        (Real.cos ((c.k t u : ℝ) * Real.pi / M t u) : ℂ)) • ggrDualBasis u) =
      ∑ u ∈ (Finset.univ.erase t).erase r,
        (((c.a t u : ℂ) / (c.a u t : ℂ)) *
          (Real.cos ((c.k t u : ℝ) * Real.pi / M t u) : ℂ)) • ggrDualBasis u := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hru : r ≠ u := (Finset.mem_erase.mp hu).1.symm
    rw [map_smul, ggrRep_dual_simple_dualBasis_of_ne cs c hru]
  rw [h1, h2, ggrRep_dual_simple_dualBasis_eq_sub, c.k_symm t r, M.symmetric t r]
  have hsc : ∀ (a : ℂ) (x y : Module.Dual ℂ (B →₀ ℂ)),
      a • (x - 2 • y) = a • x - (2 * a) • y := fun a x y ↦ by
    rw [smul_sub, two_smul, smul_add, ← add_smul, two_mul]
  rw [hsc, show (2 : ℂ) * (((c.a t r : ℂ) / (c.a r t : ℂ)) *
      (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) =
      2 * ((c.a t r : ℂ) / (c.a r t : ℂ)) *
      (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ) by ring]
  abel

/-- **Lemma 4.18(2)**: For any distinct `r ≠ t`, the dual reflection vectors `dualReflVec c r`
and `dualReflVec c t` are linearly independent. -/
theorem linearIndependent_dualReflVec_pair (c : FiniteGGRCoeff M) {r t : B} (hrt : r ≠ t) :
    LinearIndependent ℂ ![dualReflVec c r, dualReflVec c t] := by
  rw [Fintype.linearIndependent_iff]; intro f hf
  have hr := congrArg (fun φ : Module.Dual ℂ (B →₀ ℂ) ↦ φ (Finsupp.single r 1)) hf
  have ht := congrArg (fun φ : Module.Dual ℂ (B →₀ ℂ) ↦ φ (Finsupp.single t 1)) hf
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, dualReflVec_apply_single, LinearMap.zero_apply,
    ggrMatrix_apply_self, ggrMatrix_apply_of_ne c hrt, ggrMatrix_apply_of_ne c hrt.symm,
    mul_one] at hr ht
  have hcos_lt : |Real.cos ((c.k r t : ℝ) * Real.pi / M r t)| < 1 := by
    have hm0 : (0 : ℝ) < M r t := by exact_mod_cast Nat.pos_of_ne_zero (c.matrix_ne_zero r t)
    have hk0 : (0 : ℝ) < c.k r t := by exact_mod_cast c.one_le hrt
    have h2le : 2 * (c.k r t : ℝ) ≤ M r t := by exact_mod_cast c.two_mul_le hrt
    have hθ0 : 0 < (c.k r t : ℝ) * Real.pi / M r t := by positivity
    have hθpi2 : (c.k r t : ℝ) * Real.pi / M r t ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hm0 zero_lt_two]; nlinarith [Real.pi_pos]
    have h0 : 0 ≤ Real.cos ((c.k r t : ℝ) * Real.pi / M r t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi2⟩
    have hlt1 : Real.cos ((c.k r t : ℝ) * Real.pi / M r t) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ0.le, hθpi2.trans (by linarith [Real.pi_pos])⟩ hθ0
    rw [abs_of_nonneg h0]; exact hlt1
  have hcos_sq_ne : (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ) ^ 2 ≠ 1 := by
    intro hsq
    have hr_sq : Real.cos ((c.k r t : ℝ) * Real.pi / M r t) ^ 2 = 1 :=
      Complex.ofReal_injective (by simpa using hsq)
    have h1 := sq_abs (Real.cos ((c.k r t : ℝ) * Real.pi / M r t))
    nlinarith [abs_nonneg (Real.cos ((c.k r t : ℝ) * Real.pi / M r t))]
  have har : (c.a r t : ℂ) ≠ 0 := Units.ne_zero _
  have hat : (c.a t r : ℂ) ≠ 0 := Units.ne_zero _
  have hdet : 1 - (-(((c.a r t : ℂ) / (c.a t r : ℂ)) *
      (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))) *
      (-(((c.a t r : ℂ) / (c.a r t : ℂ)) *
      (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))) ≠ 0 := by
    have heq : 1 - (-(((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))) *
        (-(((c.a t r : ℂ) / (c.a r t : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))) =
        1 - (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ) ^ 2 := by
      field_simp
    rw [heq]; exact sub_ne_zero.mpr hcos_sq_ne.symm
  rw [c.k_symm t r, M.symmetric t r] at hr
  have hf0 : (1 - (-(((c.a r t : ℂ) / (c.a t r : ℂ)) *
      (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))) *
      (-(((c.a t r : ℂ) / (c.a r t : ℂ)) *
      (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)))) * f 0 = 0 := by
    linear_combination hr - (-(((c.a t r : ℂ) / (c.a r t : ℂ)) *
      (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))) * ht
  have h0z : f 0 = 0 := (mul_eq_zero.mp hf0).resolve_left hdet
  have h1z : f 1 = 0 := by
    have h1' : (1 - (-(((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))) *
        (-(((c.a t r : ℂ) / (c.a r t : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)))) * f 1 = 0 := by
      linear_combination ht - (-(((c.a r t : ℂ) / (c.a t r : ℂ)) *
        (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))) * hr
    exact (mul_eq_zero.mp h1').resolve_left hdet
  intro i; fin_cases i <;> assumption

end Lemma417

/-! ### Theorem 4.19: Structure of `(ggrRep cs c).dual` -/

section Theorem418

variable {B W : Type*} [Group W] [Fintype B] {M : CoxeterMatrix B}

/-- The subrepresentation `V' = span {dualReflVec c s | s ∈ B}` of `(ggrRep cs c).dual`
(`§4.4`, Theorem 4.19). -/
noncomputable def dualSubrep (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    Subrepresentation ((ggrRep cs c).dual) where
  toSubmodule := Submodule.span ℂ (Set.range (dualReflVec c))
  apply_mem_toSubmodule w v hv := by
    refine cs.simple_induction
      (p := fun y ↦ ∀ z ∈ Submodule.span ℂ (Set.range (dualReflVec c)),
        (ggrRep cs c).dual y z ∈ Submodule.span ℂ (Set.range (dualReflVec c))) w
      (fun r z hz ↦ ?_) (fun z hz ↦ by rw [map_one]; exact hz)
      (fun w₁ w₂ h₁ h₂ z hz ↦ by rw [map_mul, mul_apply_eq_comp]; exact h₁ _ (h₂ z hz)) v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun a _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ a ha) hz
    rintro _ ⟨t, rfl⟩
    by_cases hrt : r = t
    · subst hrt; rw [ggrRep_dual_simple_dualReflVec_self]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    · rw [ggrRep_dual_simple_dualReflVec_of_ne cs c hrt]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨t, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))

@[simp]
theorem dualSubrep_toSubmodule (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    (dualSubrep cs c).toSubmodule = Submodule.span ℂ (Set.range (dualReflVec c)) := by rfl

/-- Canonical intertwining map `dualCoordMap : ggrRep cs c.dual → (ggrRep cs c).dual` sending
`Finsupp.single s 1 ↦ dualReflVec c s`. -/
noncomputable def dualCoordMap (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    (ggrRep cs c.dual).IntertwiningMap ((ggrRep cs c).dual) where
  toLinearMap := Finsupp.linearCombination ℂ (dualReflVec c)
  isIntertwining' w :=
    cs.simple_induction
      (p := fun y ↦ Finsupp.linearCombination ℂ (dualReflVec c) ∘ₗ ggrRep cs c.dual y =
        (ggrRep cs c).dual y ∘ₗ Finsupp.linearCombination ℂ (dualReflVec c)) w
      (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ by
        simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne,
          Finsupp.linearCombination_single, one_smul]
        by_cases hrt : r = t
        · subst hrt
          rw [ggrRep_simple_single_self, map_neg, Finsupp.linearCombination_single, one_smul,
            ggrRep_dual_simple_dualReflVec_self]
        · rw [ggrRep_simple_single_of_ne cs c.dual hrt, map_add, map_smul,
            Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
            one_smul, c.dual_a, c.dual_a, c.dual_k, ggrRep_dual_simple_dualReflVec_of_ne cs c hrt])
      (by rw [map_one, map_one, Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.comp_id,
        LinearMap.id_comp])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])

@[simp]
theorem dualCoordMap_single (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (s : B) :
    dualCoordMap cs c (Finsupp.single s 1) = dualReflVec c s := by
  simp [dualCoordMap]

theorem dualCoordMap_range (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    (dualCoordMap cs c).range = dualSubrep cs c := by
  apply Subrepresentation.toSubmodule_injective
  rw [Representation.IntertwiningMap.range_toSubmodule, dualSubrep_toSubmodule]
  change LinearMap.range (Finsupp.linearCombination ℂ (dualReflVec c)) = _
  exact Finsupp.range_linearCombination ℂ

private lemma dualCoordMap_ker_eq_invariants (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    (dualCoordMap cs c).ker = invariantsSubrepresentation (ggrRep cs c.dual) := by
  classical
  let eFun := Finsupp.linearEquivFunOnFinite ℂ ℂ B
  apply Subrepresentation.toSubmodule_injective; ext v
  rw [Representation.IntertwiningMap.ker_toSubmodule, LinearMap.mem_ker,
    Representation.IntertwiningMap.coe_toLinearMap, invariantsSubrepresentation_toSubmodule,
    mem_invariants_ggrRep_iff_mulVec, ggrMatrix_dual]
  have heval : ∀ t : B, dualCoordMap cs c v (Finsupp.single t 1) =
      Matrix.mulVec (ggrMatrix c)ᵀ (eFun v) t := fun t ↦ by
    have hv : v = ∑ s : B, v s • Finsupp.single s (1 : ℂ) := by ext u; simp
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, dualCoordMap_single, dualReflVec_apply_single, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, eFun, Finsupp.linearEquivFunOnFinite_apply]
    refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  refine ⟨fun h0 ↦ funext fun t ↦ ?_, fun hmul ↦ ?_⟩
  · rw [← heval t, h0]; rfl
  · refine (Finsupp.basisSingleOne : Module.Basis B ℂ (B →₀ ℂ)).ext fun t ↦ ?_
    rw [Finsupp.coe_basisSingleOne, heval t, congrFun hmul t, Pi.zero_apply, LinearMap.zero_apply]

/-- **Theorem 4.19(1)**: The dual reflection vectors `{dualReflVec c s | s ∈ B}` form a basis
of `(B →₀ ℂ)*` (i.e. are linearly independent) iff `ggrMatrix c` is invertible
(`IsUnit (ggrMatrix c)`), equivalently iff `ggrRep cs c` is semisimple. -/
theorem linearIndependent_dualReflVec_iff_isUnit_ggrMatrix [DecidableEq B] (c : FiniteGGRCoeff M) :
    LinearIndependent ℂ (dualReflVec c) ↔ IsUnit (ggrMatrix c) := by
  have hli_iff : LinearIndependent ℂ (dualReflVec c) ↔
      LinearMap.ker (Finsupp.linearCombination ℂ (dualReflVec c)) = ⊥ := by
    rw [linearIndependent_iff, Submodule.eq_bot_iff]; rfl
  rw [hli_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq,
    ← Matrix.det_transpose, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro hker ⟨x, hx0, hmul⟩
    let v := (Finsupp.linearEquivFunOnFinite ℂ ℂ B).symm x
    have hv0 : v ≠ 0 := fun h ↦ hx0
      ((Finsupp.linearEquivFunOnFinite ℂ ℂ B).symm.injective (h.trans (map_zero _).symm))
    have hv_ker : v ∈ LinearMap.ker (Finsupp.linearCombination ℂ (dualReflVec c)) := by
      rw [LinearMap.mem_ker]
      refine (Finsupp.basisSingleOne : Module.Basis B ℂ (B →₀ ℂ)).ext fun t ↦ ?_
      have hv_eq : v = ∑ s : B, v s • Finsupp.single s (1 : ℂ) := by ext u; simp
      conv_lhs => rw [hv_eq]
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finsupp.linearCombination_single, one_smul, LinearMap.zero_apply]
      have hmt := congrFun hmul t
      simpa [Matrix.mulVec, dotProduct, v, mul_comm] using hmt
    rw [hker, Submodule.mem_bot] at hv_ker; exact hv0 hv_ker
  · intro hnoZero; rw [eq_bot_iff]; intro v hv
    rw [LinearMap.mem_ker] at hv
    by_contra hv0
    refine hnoZero ⟨Finsupp.linearEquivFunOnFinite ℂ ℂ B v,
      fun h ↦ hv0 ((Finsupp.linearEquivFunOnFinite ℂ ℂ B).injective (h.trans (map_zero _).symm)),
      funext fun t ↦ ?_⟩
    have hv_eq : v = ∑ s : B, v s • Finsupp.single s (1 : ℂ) := by ext u; simp
    have ht := congrArg (fun φ : Module.Dual ℂ (B →₀ ℂ) ↦ φ (Finsupp.single t 1)) hv
    rw [hv_eq] at ht
    simp only [map_sum, map_smul, Finsupp.linearCombination_single, one_smul, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, dualReflVec_apply_single,
      LinearMap.zero_apply] at ht
    simpa [Matrix.mulVec, dotProduct, mul_comm] using ht

/-- **Theorem 4.19(1) (equivalence)**: When `ggrMatrix c` is invertible, `(ggrRep cs c).dual` is
isomorphic to `ggrRep cs c.dual`, with associated character `c.assocChar⁻¹`. -/
noncomputable def ggrRep_dual_equiv_dual_of_isUnit_ggrMatrix [DecidableEq B]
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (hunit : IsUnit (ggrMatrix c)) :
    (ggrRep cs c.dual).Equiv ((ggrRep cs c).dual) := by
  have hli := (linearIndependent_dualReflVec_iff_isUnit_ggrMatrix c).mpr hunit
  have hfin_V : Module.finrank ℂ (B →₀ ℂ) = Fintype.card B := by simp
  have hfin_D : Module.finrank ℂ (Module.Dual ℂ (B →₀ ℂ)) = Fintype.card B := by
    rw [Subspace.dual_finrank_eq, hfin_V]
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp [hfin_D])
  let b : Module.Basis B ℂ (Module.Dual ℂ (B →₀ ℂ)) := Module.Basis.mk hli htop.ge
  let e : (B →₀ ℂ) ≃ₗ[ℂ] Module.Dual ℂ (B →₀ ℂ) :=
    (Finsupp.linearEquivFunOnFinite ℂ ℂ B).trans b.equivFun.symm
  have hb_equiv : (Finsupp.linearCombination ℂ (dualReflVec c)) = e.toLinearMap := by
    refine Finsupp.basisSingleOne.ext fun s ↦ ?_
    simp [e, b, Module.Basis.equivFun_symm_apply]
  refine Representation.Equiv.mk e fun w ↦ ?_
  rw [← hb_equiv]
  exact (dualCoordMap cs c).isIntertwining' w

/-- **Theorem 4.19(2)**: The subrepresentation `dualSubrep cs c` of `(ggrRep cs c).dual` is an
R-representation of `(W, S)`. -/
theorem isRRep_dualSubrep (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    IsRRep cs (dualSubrep cs c).toRepresentation := by
  classical
  rw [isRRep_iff]
  refine ⟨fun s ↦ ⟨dualReflVec c s, Submodule.subset_span ⟨s, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro s
    let ev : Module.Dual ℂ (dualSubrep cs c).toSubmodule :=
      { toFun := fun φ ↦ 2 * φ.1 (Finsupp.single s 1)
        map_add' := fun _ _ ↦ by simp [mul_add]
        map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
    have hev : ev ⟨dualReflVec c s, Submodule.subset_span ⟨s, rfl⟩⟩ = 2 := by
      change 2 * dualReflVec c s (Finsupp.single s 1) = 2
      rw [dualReflVec_apply_single, ggrMatrix_apply_self, mul_one]
    have hact_dual : ∀ ψ : Module.Dual ℂ (B →₀ ℂ),
        (ggrRep cs c).dual (cs.simple s) ψ =
          ψ - (2 * ψ (Finsupp.single s 1)) • dualReflVec c s := by
      intro ψ
      have hψ := (ggrDualBasis (B := B)).sum_repr ψ
      have hrepr : ∀ t : B, (ggrDualBasis (B := B)).repr ψ t = ψ (Finsupp.single t 1) := by
        intro t; simp [ggrDualBasis, Module.Basis.dualBasis_repr]
      have hterm : ∀ t : B,
          (ggrRep cs c).dual (cs.simple s) (ψ (Finsupp.single t 1) • ggrDualBasis t) -
            ψ (Finsupp.single t 1) • ggrDualBasis t =
          if s = t then -(2 * ψ (Finsupp.single s 1)) • dualReflVec c s else 0 := by
        intro t; by_cases hst : s = t
        · subst hst
          rw [map_smul, ggrRep_dual_simple_dualBasis_eq_sub, smul_sub, sub_sub_cancel_left]
          simp only [↓reduceIte, two_smul, smul_add, neg_smul, ← add_smul, two_mul]
        · rw [map_smul, ggrRep_dual_simple_dualBasis_of_ne cs c hst, sub_self]
          simp [hst]
      have hdiff : (ggrRep cs c).dual (cs.simple s) ψ - ψ =
          -(2 * ψ (Finsupp.single s 1)) • dualReflVec c s := by
        conv_lhs => rw [← hψ]
        rw [map_sum, ← Finset.sum_sub_distrib]
        simp only [hrepr, hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [sub_eq_add_neg, ← neg_smul]
      exact sub_eq_iff_eq_add.mp hdiff |>.trans (add_comm _ _)
    have heq : (dualSubrep cs c).toRepresentation (cs.simple s) =
        (Module.reflection hev).toLinearMap :=
      LinearMap.ext fun φ ↦ Subtype.ext <| by
        change (ggrRep cs c).dual (cs.simple s) φ.1 =
          φ.1 - (2 * φ.1 (Finsupp.single s 1)) • dualReflVec c s
        exact hact_dual φ.1
    rw [heq]; exact isReflectionAt_reflection hev
  · let S : Submodule ℂ (dualSubrep cs c).toSubmodule :=
      Submodule.span ℂ (Set.range fun s ↦ (⟨dualReflVec c s,
        Submodule.subset_span ⟨s, rfl⟩⟩ : (dualSubrep cs c).toSubmodule))
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℂ (Set.range (dualReflVec c)) := hx
    exact Submodule.span_induction
      (p := fun y hy ↦ (⟨y, hy⟩ : (dualSubrep cs c).toSubmodule) ∈ S)
      (by rintro _ ⟨s, rfl⟩; exact Submodule.subset_span ⟨s, rfl⟩)
      (Submodule.zero_mem S)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem S ha hb)
      (fun a _ _ ha ↦ Submodule.smul_mem S a ha) hx'
  · intro r t hrt _
    refine LinearIndependent.of_comp (dualSubrep cs c).toSubmodule.subtype ?_
    convert linearIndependent_dualReflVec_pair c hrt using 1
    ext i; fin_cases i <;> rfl

/-- **Theorem 4.19(2) (equivalence)**: `dualSubrep cs c` is isomorphic to
`(invariantsSubrepresentation (ggrRep cs c.dual)).quotient`. -/
noncomputable def dualSubrepEquivQuotientInvariantsDual (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) :
    (dualSubrep cs c).toRepresentation.Equiv
      (invariantsSubrepresentation (ggrRep cs c.dual)).quotient := by
  let π := dualCoordMap cs c
  have hker := dualCoordMap_ker_eq_invariants cs c
  have hrange := dualCoordMap_range cs c
  let p : (B →₀ ℂ) →ₗ[ℂ] (dualSubrep cs c).toSubmodule :=
    π.toLinearMap.codRestrict (dualSubrep cs c).toSubmodule fun v ↦ by
      rw [← hrange, Representation.IntertwiningMap.range_toSubmodule]; exact ⟨v, rfl⟩
  have hp_surj : Function.Surjective p := fun ⟨y, hy⟩ ↦ by
    rw [← hrange, Representation.IntertwiningMap.range_toSubmodule] at hy
    obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩
  have hp_ker : LinearMap.ker p = (invariantsSubrepresentation (ggrRep cs c.dual)).toSubmodule := by
    rw [← hker, Representation.IntertwiningMap.ker_toSubmodule]
    ext v; simp [p, π, LinearMap.mem_ker]
  let e : ((B →₀ ℂ) ⧸ (invariantsSubrepresentation (ggrRep cs c.dual)).toSubmodule) ≃ₗ[ℂ]
      (dualSubrep cs c).toSubmodule :=
    (Submodule.quotEquivOfEq _ _ hp_ker.symm).trans (p.quotKerEquivOfSurjective hp_surj)
  refine (Representation.Equiv.mk e fun w ↦ LinearMap.ext fun q ↦ ?_).symm
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  apply Subtype.ext
  exact LinearMap.congr_fun (π.isIntertwining' w) v

/-- **Theorem 4.19(3)**: `W` acts trivially on the quotient `(dualSubrep cs c).quotient` of
`(ggrRep cs c).dual`, and its dimension equals `(Fintype.card B) - (ggrMatrix c).rank`. -/
theorem ggrRep_dual_quotient_dualSubrep_trivial (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    (∀ w : W, (dualSubrep cs c).quotient w = 1) ∧
      Module.finrank ℂ (Module.Dual ℂ (B →₀ ℂ) ⧸ (dualSubrep cs c).toSubmodule) =
        Fintype.card B - (ggrMatrix c).rank := by
  classical
  have htriv : ∀ w : W, (dualSubrep cs c).quotient w = 1 := fun w ↦ by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [one_apply_eq_self]
    change Submodule.Quotient.mk ((ggrRep cs c).dual w φ) = Submodule.Quotient.mk φ
    refine cs.simple_induction
      (p := fun y ↦ ∀ ψ : Module.Dual ℂ (B →₀ ℂ),
        (Submodule.Quotient.mk ((ggrRep cs c).dual y ψ) :
          Module.Dual ℂ (B →₀ ℂ) ⧸ (dualSubrep cs c).toSubmodule) = Submodule.Quotient.mk ψ) w
      (fun r ψ ↦ ?_) (fun _ ↦ by rw [map_one]; rfl) (fun w₁ w₂ h₁ h₂ ψ ↦ by
        rw [map_mul, mul_apply_eq_comp, h₁, h₂]) φ
    have hsub : (ggrRep cs c).dual (cs.simple r) ψ - ψ ∈ (dualSubrep cs c).toSubmodule := by
      have hψ : ψ = ∑ t : B, (ggrDualBasis (B := B)).repr ψ t • ggrDualBasis t :=
        ((ggrDualBasis (B := B)).sum_repr ψ).symm
      have hmem : ∀ t : B,
          (ggrRep cs c).dual (cs.simple r) (ggrDualBasis t) - ggrDualBasis t ∈
            (dualSubrep cs c).toSubmodule := fun t ↦ by
        by_cases hrt : r = t
        · subst hrt
          rw [ggrRep_dual_simple_dualBasis_eq_sub, sub_sub_cancel_left, dualSubrep_toSubmodule,
            two_smul]
          exact Submodule.neg_mem _ (Submodule.add_mem _
            (Submodule.subset_span (Set.mem_range_self r))
            (Submodule.subset_span (Set.mem_range_self r)))
        · rw [ggrRep_dual_simple_dualBasis_of_ne cs c hrt, sub_self]; exact Submodule.zero_mem _
      have hsub_eq : (ggrRep cs c).dual (cs.simple r) ψ - ψ =
          ∑ t : B, (ggrDualBasis (B := B)).repr ψ t •
            ((ggrRep cs c).dual (cs.simple r) (ggrDualBasis t) - ggrDualBasis t) := by
        conv_lhs => rw [hψ]
        simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, smul_sub]
      rw [hsub_eq]; exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (hmem t)
    exact (Submodule.Quotient.eq _).mpr hsub
  have hdim_sub : Module.finrank ℂ (dualSubrep cs c).toSubmodule = (ggrMatrix c).rank := by
    have hrank_eq : (ggrMatrix c.dual).rank = (ggrMatrix c).rank := by
      rw [ggrMatrix_dual, Matrix.rank_transpose]
    have hiso := (dualSubrepEquivQuotientInvariantsDual cs c).toLinearEquiv.finrank_eq
    rw [hiso, finrank_quotient_invariants_ggrRep cs c.dual, hrank_eq]
  have hquot_sum := Submodule.finrank_quotient_add_finrank (dualSubrep cs c).toSubmodule
  have hdual_dim : Module.finrank ℂ (Module.Dual ℂ (B →₀ ℂ)) = Fintype.card B := by
    rw [Subspace.dual_finrank_eq, Module.finrank_finsupp_self]
  exact ⟨htriv, by omega⟩

end Theorem418

end Papers.arxiv_2306_12846
