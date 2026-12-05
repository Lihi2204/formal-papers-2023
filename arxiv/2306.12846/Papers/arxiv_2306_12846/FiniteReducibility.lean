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

public import Papers.arxiv_2306_12846.FiniteDecomposition
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RepresentationTheory.Semisimple

import PaperLib.RepresentationTheory.Rep.DirectSum
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Matrix Criterion and Semisimplicity of Generalized Geometric Representations

Formalization of the second half of Subsection 4.1 of Hongsheng Hu, *"Reflection Representations
of Coxeter Groups and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), assuming finite Coxeter
matrix entries `M r t ≠ 0`:

* **Matrix `A` and Equation `(4.1)`** (`ggrMatrix`, `mem_invariants_ggrRep_iff_mulVec`,
  `finrank_quotient_invariants_ggrRep`): characterization of `V₀` as `ker A` and dimension formula
  `dim (V / V₀) = rank A`.
* **Theorem 4.5** (`isIrreducible_ggrRep_iff_isUnit_ggrMatrix`,
  `isIrreducible_ggrRep_iff_det_ggrMatrix_ne_zero`, `reducible_quotient_ggrRep_of_connected`):
  irreducibility criterion `det A ≠ 0` when `c.assocGraph` is connected.
* **Example 4.6** (`det_ggrMatrix_affineACoeff`, `isIrreducible_ggrRep_affineACoeff_iff`):
  explicit determinant `(2 - x - x⁻¹) / 2 ^ (n + 1)` and irreducibility iff `x ≠ 1` in affine
  type `Ã_n` (`n ≥ 2`).
* **Corollary 4.7** (`isSemisimpleRepresentation_quotient_invariants_ggrRep`,
  `isSemisimpleRepresentation_ggrRep_iff_isUnit_ggrMatrix`,
  `isSemisimpleRepresentation_ggrRep_iff_det_ggrMatrix_ne_zero`): general semisimplicity of
  `V / V₀` and `V` without connectedness assumptions.
* **Bourbaki Proposition** (`toMatrix_stdGeomForm_eq_ggrMatrix_oneCoeff`,
  `isIrreducible_stdGeomRep_iff_nondegenerate`, `reducible_stdGeomRep_invariants_maximal`):
  specialization to the standard geometric representation and bilinear form.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

open scoped MonoidAlgebra

/-! ### Matrix `A`, Theorem 4.5, Example 4.6, Corollary 4.7, and Bourbaki Proposition -/

section MatrixCriterion

/-- The `B × B` complex matrix `A` associated to `c : FiniteGGRCoeff M` (`§4.1`, Eq. `(4.2)`). -/
noncomputable def ggrMatrix {B : Type*} {M : CoxeterMatrix B} (c : FiniteGGRCoeff M) :
    Matrix B B ℂ := by
  classical
  exact Matrix.of fun r t ↦ if r = t then (1 : ℂ)
    else -(((c.a r t : ℂ) / (c.a t r : ℂ)) * (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ))

@[simp] theorem ggrMatrix_apply_self {B : Type*} {M : CoxeterMatrix B} (c : FiniteGGRCoeff M)
    (r : B) : ggrMatrix c r r = 1 := by
  classical
  rw [ggrMatrix]; simp

@[simp] theorem ggrMatrix_apply_of_ne {B : Type*} {M : CoxeterMatrix B} (c : FiniteGGRCoeff M)
    {r t : B} (hrt : r ≠ t) : ggrMatrix c r t =
      -(((c.a r t : ℂ) / (c.a t r : ℂ)) * (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) := by
  classical
  rw [ggrMatrix]; simp [hrt]

private lemma finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

private lemma ggrRep_simple_apply_coord {B W : Type*} [Group W] [Fintype B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (r u : B) (v : B →₀ ℂ) :
    ggrRep cs c (cs.simple r) v u =
      ∑ t : B, v t * ggrRep cs c (cs.simple r) (Finsupp.single t 1) u := by
  have hv : v = ∑ t : B, v t • Finsupp.single t (1 : ℂ) := by ext s; simp
  conv_lhs => rw [hv, map_sum, finsupp_sum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]

private lemma ggrRep_simple_apply_coord_same {B W : Type*} [Group W] [Fintype B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (r : B) (v : B →₀ ℂ) :
    ggrRep cs c (cs.simple r) v r =
      v r - 2 * Matrix.mulVec (ggrMatrix c) (Finsupp.linearEquivFunOnFinite ℂ ℂ B v) r := by
  classical
  rw [ggrRep_simple_apply_coord, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ggrRep_simple_single_self, Finsupp.neg_apply, Finsupp.single_eq_same, mul_neg, mul_one]
  have herase : (∑ t ∈ Finset.univ.erase r,
      v t * ggrRep cs c (cs.simple r) (Finsupp.single t 1) r) =
      ∑ t ∈ Finset.univ.erase r, (-2) * (ggrMatrix c r t * v t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hrt : r ≠ t := (Finset.ne_of_mem_erase ht).symm
    rw [ggrRep_simple_single_of_ne cs c hrt, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hrt),
      Finsupp.single_eq_same, zero_add, smul_eq_mul, mul_one, ggrMatrix_apply_of_ne c hrt]; ring
  rw [herase, ← Finset.mul_sum, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r), ggrMatrix_apply_self]
  change -v r + -2 * ∑ x ∈ Finset.univ.erase r, ggrMatrix c r x * v x =
    v r - 2 * (1 * v r + ∑ x ∈ Finset.univ.erase r, ggrMatrix c r x * v x)
  ring

private lemma ggrRep_simple_apply_coord_of_ne {B W : Type*} [Group W] [Finite B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    {r s : B} (hrs : r ≠ s) (v : B →₀ ℂ) :
    ggrRep cs c (cs.simple r) v s = v s := by
  classical
  have : Fintype B := Fintype.ofFinite B
  rw [ggrRep_simple_apply_coord, Finset.sum_eq_single s]
  · rw [ggrRep_simple_single_of_ne cs c hrs, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hrs), smul_eq_mul, mul_zero, add_zero, mul_one]
  · intro t _ hts
    by_cases hrt : r = t
    · subst hrt; rw [ggrRep_simple_single_self, Finsupp.neg_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hrs), neg_zero, mul_zero]
    · rw [ggrRep_simple_single_of_ne cs c hrt, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hts),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hrs), smul_eq_mul, mul_zero, add_zero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

/-- **Equation `(4.1)`**: `v : B →₀ ℂ` is `W`-invariant iff `v ∈ ker (ggrMatrix c)`. -/
theorem mem_invariants_ggrRep_iff_mulVec {B W : Type*} [Group W] [Fintype B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) (v : B →₀ ℂ) :
    v ∈ (ggrRep cs c).invariants ↔
      Matrix.mulVec (ggrMatrix c) (Finsupp.linearEquivFunOnFinite ℂ ℂ B v) = 0 := by
  rw [Representation.mem_invariants_iff_of_closure_eq_top _ cs.subgroupClosure_range_simple]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, Finsupp.ext_iff]
  refine ⟨fun h ↦ funext fun r ↦ ?_, fun h r s ↦ ?_⟩
  · have hr := h r r; rw [ggrRep_simple_apply_coord_same] at hr
    have h2 : (2 : ℂ) *
        Matrix.mulVec (ggrMatrix c) (Finsupp.linearEquivFunOnFinite ℂ ℂ B v) r = 0 := by
      linear_combination -hr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · by_cases hrs : r = s
    · subst hrs
      rw [ggrRep_simple_apply_coord_same, congrFun h r, Pi.zero_apply, mul_zero, sub_zero]
    · exact ggrRep_simple_apply_coord_of_ne cs c hrs v

/-- **Dimension formula (`Theorem 4.5(2)` / `Corollary 4.7`)**:
`Module.finrank ℂ ((B →₀ ℂ) ⧸ V₀) = (ggrMatrix c).rank`. -/
theorem finrank_quotient_invariants_ggrRep {B W : Type*} [Group W] [Fintype B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    Module.finrank ℂ ((B →₀ ℂ) ⧸ (invariantsSubrepresentation (ggrRep cs c)).toSubmodule) =
      (ggrMatrix c).rank := by
  classical
  let e := Finsupp.linearEquivFunOnFinite ℂ ℂ B
  have hmap : (ggrRep cs c).invariants.map e.toLinearMap =
      LinearMap.ker (Matrix.toLin' (ggrMatrix c)) := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact (mem_invariants_ggrRep_iff_mulVec cs c v).mp hv,
      fun hx ↦ ⟨e.symm x, (mem_invariants_ggrRep_iff_mulVec cs c (e.symm x)).mpr
        (by simpa [e] using hx), e.apply_symm_apply x⟩⟩
  have hker_dim : Module.finrank ℂ (invariantsSubrepresentation (ggrRep cs c)).toSubmodule =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (ggrMatrix c))) := by
    rw [invariantsSubrepresentation_toSubmodule, ← hmap]
    exact (e.submoduleMap (ggrRep cs c).invariants).finrank_eq
  have hquot_sum := Submodule.finrank_quotient_add_finrank
    (invariantsSubrepresentation (ggrRep cs c)).toSubmodule
  have hrk_null := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (ggrMatrix c))
  have hrk : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (ggrMatrix c))) =
      (ggrMatrix c).rank := by
    rw [Matrix.rank_eq_finrank_range_toLin (ggrMatrix c) (Pi.basisFun ℂ B) (Pi.basisFun ℂ B),
      Matrix.toLin_eq_toLin']
  rw [Module.finrank_finsupp_self] at hquot_sum; rw [Module.finrank_pi] at hrk_null; omega

/-- **Theorem 4.5(1)**: When `c.assocGraph` is connected and `B` is finite, `ggrRep cs c` is
irreducible if and only if `ggrMatrix c` is invertible. -/
theorem isIrreducible_ggrRep_iff_isUnit_ggrMatrix {B W : Type*} [Group W] [Fintype B]
    [DecidableEq B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (hconn : c.assocGraph.Connected) :
    (ggrRep cs c).IsIrreducible ↔ IsUnit (ggrMatrix c) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  let e := Finsupp.linearEquivFunOnFinite ℂ ℂ B
  have hcoatom := isCoatom_invariants_ggrRep_of_connected cs c hconn
  refine ⟨fun hirr ⟨x, hx0, hmul⟩ ↦ ?_, fun hnoZero ↦ ?_⟩
  · have hv0 : e.symm x ≠ 0 := fun h ↦ hx0 (e.symm.injective (h.trans (map_zero _).symm))
    have hvinv : e.symm x ∈ (invariantsSubrepresentation (ggrRep cs c)).toSubmodule := by
      rw [invariantsSubrepresentation_toSubmodule]
      exact (mem_invariants_ggrRep_iff_mulVec cs c (e.symm x)).mpr (by simpa [e] using hmul)
    rcases hirr.eq_bot_or_eq_top (invariantsSubrepresentation (ggrRep cs c)) with hbot | htop
    · rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hvinv; exact hv0 hvinv
    · exact hcoatom.1 htop
  · have : Nonempty B := hconn.nonempty
    refine ⟨fun U ↦ ?_⟩; by_cases hU : U = ⊤
    · exact Or.inr hU
    · refine Or.inl (eq_bot_iff.mpr fun v hv ↦ ?_)
      have hmul := (mem_invariants_ggrRep_iff_mulVec cs c v).mp
        ((mem_invariantsSubrepresentation_iff _ _).mp
          (subrep_le_invariants_of_lt_top cs c hconn (lt_top_iff_ne_top.mpr hU) hv))
      exact (Submodule.mem_bot ℂ).mpr (e.injective
        ((by_contra fun hne ↦ hnoZero ⟨e v, hne, hmul⟩ : e v = 0).trans (map_zero e).symm))

theorem isIrreducible_ggrRep_iff_det_ggrMatrix_ne_zero {B W : Type*} [Group W] [Fintype B]
    [DecidableEq B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (hconn : c.assocGraph.Connected) : (ggrRep cs c).IsIrreducible ↔ (ggrMatrix c).det ≠ 0 :=
  (isIrreducible_ggrRep_iff_isUnit_ggrMatrix cs c hconn).trans
    ((Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero)

/-- **Theorem 4.5(2)**: When `c.assocGraph` is connected, `B` is finite, and `ggrRep cs c` is
reducible, `V / V₀` is irreducible of dimension `(ggrMatrix c).rank`. -/
theorem reducible_quotient_ggrRep_of_connected {B W : Type*} [Group W] [Fintype B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (hconn : c.assocGraph.Connected) (hred : ¬ (ggrRep cs c).IsIrreducible) :
    ⊥ < invariantsSubrepresentation (ggrRep cs c) ∧
      invariantsSubrepresentation (ggrRep cs c) < ⊤ ∧
      (∀ U : Subrepresentation (ggrRep cs c),
        U < ⊤ → U ≤ invariantsSubrepresentation (ggrRep cs c)) ∧
      (invariantsSubrepresentation (ggrRep cs c)).quotient.IsIrreducible ∧
      Module.finrank ℂ ((B →₀ ℂ) ⧸ (invariantsSubrepresentation (ggrRep cs c)).toSubmodule) =
        (ggrMatrix c).rank := by
  obtain ⟨h1, h2, h3, h4⟩ := invariants_maximal_of_not_isIrreducible cs c hconn hred
  exact ⟨h1, h2, h3, h4, finrank_quotient_invariants_ggrRep cs c⟩

/-! #### Example 4.6: Determinant and Irreducibility in Affine Type `Ã_n` -/

private noncomputable def tridiagSymmMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℂ)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(1 / 2 : ℂ) else 0

private lemma tridiagSymmMatrix_apply_self {m : ℕ} (i : Fin m) : tridiagSymmMatrix m i i = 1 := by
  simp [tridiagSymmMatrix]

private lemma tridiagSymmMatrix_apply_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    tridiagSymmMatrix m i j =
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(1 / 2 : ℂ) else 0 := by
  simp [tridiagSymmMatrix, hij]

private lemma det_tridiagSymmMatrix (m : ℕ) :
    (tridiagSymmMatrix m).det = (m + 1 : ℂ) / (2 : ℂ) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => rw [Matrix.det_fin_one, tridiagSymmMatrix_apply_self]; norm_num
    | k + 2 =>
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
        tridiagSymmMatrix_apply_self, one_mul, Fin.sum_univ_succ,
        Finset.sum_eq_zero (s := Finset.univ) fun x _ ↦ ?_, add_zero]
      · have hsub0 : (tridiagSymmMatrix (k + 2)).submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
            tridiagSymmMatrix (k + 1) := by
          ext a b; simp only [Matrix.submatrix_apply, Fin.succAbove_zero, tridiagSymmMatrix,
            Matrix.of_apply, Fin.succ_inj, Fin.val_succ, add_left_inj]
        have h01 : tridiagSymmMatrix (k + 2) 0 (0 : Fin (k + 1)).succ = -(1 / 2 : ℂ) := by
          rw [tridiagSymmMatrix_apply_of_ne (Fin.ne_of_val_ne (by simp))]; simp
        set B := (tridiagSymmMatrix (k + 2)).submatrix Fin.succ (0 : Fin (k + 1)).succ.succAbove
        have hB_det : B.det = -(1 / 2 : ℂ) * (tridiagSymmMatrix k).det := by
          rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ,
            Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ ?_, add_zero]
          · have hB00 : B 0 0 = -(1 / 2 : ℂ) := by
              change tridiagSymmMatrix (k + 2) 1 0 = -(1 / 2 : ℂ)
              rw [tridiagSymmMatrix_apply_of_ne (Fin.ne_of_val_ne (by simp))]; simp
            have hBsub : B.submatrix (0 : Fin (k + 1)).succAbove Fin.succ =
                tridiagSymmMatrix k := by
              ext a b
              have hb : ((0 : Fin (k + 1)).succ.succAbove b.succ : Fin (k + 2)) = b.succ.succ :=
                Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))
              change tridiagSymmMatrix (k + 2)
                ((0 : Fin (k + 1)).succAbove a).succ ((0 : Fin (k + 1)).succ.succAbove b.succ) = _
              rw [Fin.succAbove_zero, hb, tridiagSymmMatrix, tridiagSymmMatrix,
                Matrix.of_apply, Matrix.of_apply]
              simp only [Fin.ext_iff, Fin.val_succ, add_left_inj]
            simp only [Fin.val_zero, pow_zero, one_mul, hB00, hBsub]
          · have hB0 : B i.succ 0 = 0 := by
              change tridiagSymmMatrix (k + 2) i.succ.succ 0 = 0
              rw [tridiagSymmMatrix_apply_of_ne (Fin.ne_of_val_ne (by simp)),
                ite_eq_right_iff.mpr (fun h ↦ by simp at h)]
            rw [hB0, mul_zero, zero_mul]
        rw [hsub0, Fin.val_succ, Fin.val_zero, pow_one, h01, hB_det,
          ih (k + 1) (by omega), ih k (by omega)]
        push_cast; field_simp; ring
      · rw [tridiagSymmMatrix_apply_of_ne (Fin.ne_of_val_ne (by simp)),
          ite_eq_right_iff.mpr (fun h ↦ by simp at h), mul_zero, zero_mul]

private lemma fin_add_one_val {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (i + 1).val = (i.val + 1) % (n + 1) := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1)]

private lemma ggrMatrix_affineACoeff_entry {n : ℕ} (hn : 2 ≤ n) (x : ℂˣ) (i j : Fin (n + 1)) :
    ggrMatrix (affineACoeff n hn x) i j =
      if i = j then 1
      else if i = 0 ∧ j = Fin.last n then -((x : ℂ) / 2)
      else if i = Fin.last n ∧ j = 0 then -((x⁻¹ : ℂ) / 2)
      else if i + 1 = j ∨ j + 1 = i then -(1 / 2 : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [ggrMatrix_apply_of_ne _ hij]
    have hcos3 : (Real.cos ((1 : ℝ) * Real.pi / (3 : ℕ)) : ℂ) = 1 / 2 := by
      norm_num [Real.cos_pi_div_three]
    have hlast0 : Fin.last n ≠ (0 : Fin (n + 1)) := Fin.ne_of_val_ne (by simp; omega)
    have hlast_add : Fin.last n + (1 : Fin (n + 1)) = 0 := Fin.ext (by
      rw [fin_add_one_val (by omega), Fin.val_last, Fin.val_zero, Nat.mod_self])
    have hk : (affineACoeff n hn x).k i j = 1 :=
      oneAngle_k_of_ne (fun r t ↦ by rw [affineACoxeterMatrix_apply]; split_ifs <;> omega) hij
    have hM : affineACoxeterMatrix n hn i j = if i + 1 = j ∨ j + 1 = i then 3 else 2 := by
      rw [affineACoxeterMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    have ha0n : (affineACoeff n hn x).a 0 (Fin.last n) = x :=
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)
    have han0 : (affineACoeff n hn x).a (Fin.last n) 0 = 1 :=
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hlast0)
    change -((((affineACoeff n hn x).a i j : ℂ) / ((affineACoeff n hn x).a j i : ℂ)) *
      (Real.cos (((affineACoeff n hn x).k i j : ℝ) * Real.pi /
        affineACoxeterMatrix n hn i j) : ℂ)) = _
    rw [hk, hM]; simp only [hij, ↓reduceIte, Nat.cast_one]
    by_cases h0n : i = 0 ∧ j = Fin.last n
    · obtain ⟨rfl, rfl⟩ := h0n
      simp only [true_and, ↓reduceIte, hlast_add, or_true, hcos3, ha0n, han0, Units.val_one,
        div_one]; ring
    · by_cases hn0 : i = Fin.last n ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hn0
        simp only [hlast0, false_and, true_and, ↓reduceIte, hlast_add, true_or, hcos3, ha0n, han0,
          Units.val_one, one_div]; ring
      · have ha1 : (affineACoeff n hn x).a i j = 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h h0n)
        have ha2 : (affineACoeff n hn x).a j i = 1 :=
          ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.2, h.1⟩ hn0)
        simp only [h0n, hn0, ↓reduceIte, ha1, ha2, Units.val_one, div_one, one_mul]
        by_cases hadj : i + 1 = j ∨ j + 1 = i <;> simp [hadj]

private lemma affineACoeff_entry_of_val {n : ℕ} (hn : 2 ≤ n) (x : ℂˣ)
    {u v : Fin (n + 1)} (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ggrMatrix (affineACoeff n hn x) u v =
      if u.val = v.val then 1
      else if u.val + 1 = v.val ∨ v.val + 1 = u.val then -(1 / 2 : ℂ) else 0 := by
  rw [ggrMatrix_affineACoeff_entry hn x]
  have hstep : ∀ a b : Fin (n + 1), b ≠ 0 → (a + 1 = b ↔ a.val + 1 = b.val) := fun a b hb ↦ by
    rw [Fin.ext_iff, fin_add_one_val (by omega)]
    have hbpos : 0 < b.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb)
    by_cases hlt : a.val + 1 < n + 1
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : a.val + 1 = n + 1 := by omega
      rw [heq, Nat.mod_self]; omega
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Fin.val_ne_of_ne huv, hu0, hv0, or_congr (hstep u v hv0) (hstep v u hu0)]

private lemma affineACoeff_apply_succ_zero {m : ℕ} (hm : 2 ≤ m + 1) (x : ℂˣ) (r : Fin m) :
    ggrMatrix (affineACoeff (m + 1) hm x) r.succ.succ 0 =
      if r = ⟨m - 1, by omega⟩ then -((x⁻¹ : ℂ) / 2) else 0 := by
  let lastM : Fin m := ⟨m - 1, by omega⟩
  change ggrMatrix (affineACoeff (m + 1) hm x) r.succ.succ 0 =
    if r = lastM then -((x⁻¹ : ℂ) / 2) else 0
  rw [ggrMatrix_affineACoeff_entry hm x]
  have hne0 : (r.succ.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
  have hlast_iff : (r.succ.succ : Fin (m + 2)) = Fin.last (m + 1) ↔ r = lastM := by
    simp only [lastM, Fin.ext_iff, Fin.val_succ, Fin.val_last]; omega
  by_cases hrl : r = lastM
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne0),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlast_iff.mpr hrl, rfl⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hrl h)]
  · have hr_ne : r.val ≠ m - 1 := fun h ↦ hrl (Fin.ext h)
    have hnot_adj : ¬ ((r.succ.succ : Fin (m + 2)) + 1 = 0 ∨
        (0 : Fin (m + 2)) + 1 = r.succ.succ) := by
      rintro (h | h) <;> have hv := congrArg Fin.val h
      · rw [fin_add_one_val (by omega), Fin.val_succ, Fin.val_succ, Fin.val_zero,
          Nat.mod_eq_of_lt (by omega : r.val + 1 + 1 + 1 < m + 2)] at hv; omega
      · simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Fin.val_succ,
          Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at hv; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (mt hlast_iff.mp hrl)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_adj),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hrl)]

private lemma affineACoeff_col0_minor_det {m : ℕ} (hm : 2 ≤ m + 1) (x : ℂˣ)
    (col : Fin (m + 1) → Fin (m + 2)) (hcol0 : col 0 = 0) :
    ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix Fin.succ col).det =
      -(1 / 2 : ℂ) * ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix
        (fun a : Fin m ↦ ((0 : Fin (m + 1)).succAbove a).succ) (col ∘ Fin.succ)).det +
      (-1 : ℂ) ^ m * -((x⁻¹ : ℂ) / 2) *
        ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix
          (fun a : Fin m ↦ ((⟨m - 1, by omega⟩ : Fin m).succ.succAbove a).succ)
          (col ∘ Fin.succ)).det := by
  let lastM : Fin m := ⟨m - 1, by omega⟩
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    Finset.sum_eq_single lastM]
  · have h10 : ((0 : Fin (m + 1)).succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1l : ((0 : Fin (m + 1)).succ : Fin (m + 2)) ≠ Fin.last (m + 1) :=
      Fin.ne_of_val_ne (by simp; omega)
    have h01 : (0 : Fin (m + 2)) + 1 = (0 : Fin (m + 1)).succ := Fin.ext (by
      rw [fin_add_one_val (by omega), Fin.val_zero, Fin.val_succ,
        Nat.mod_eq_of_lt (by omega : 1 < m + 2)]; simp)
    have h00 : ggrMatrix (affineACoeff (m + 1) hm x) (0 : Fin (m + 1)).succ (col 0) =
        -(1 / 2 : ℂ) := by
      rw [hcol0, ggrMatrix_affineACoeff_entry hm x,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h10),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h10),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1l),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr h01) h)]
    have hlast : ggrMatrix (affineACoeff (m + 1) hm x) lastM.succ.succ (col 0) =
        -((x⁻¹ : ℂ) / 2) := by
      rw [hcol0]; exact (affineACoeff_apply_succ_zero hm x lastM).trans
        (ite_eq_left_iff.mpr (fun h ↦ absurd rfl h))
    have hval : (lastM.succ : Fin (m + 1)).val = m := by simp only [lastM, Fin.val_succ]; omega
    simp only [Matrix.submatrix_apply, h00, hlast, hval]; rfl
  · intro r _ hr
    have hr0 : ggrMatrix (affineACoeff (m + 1) hm x) r.succ.succ (col 0) = 0 := by
      rw [hcol0]; exact (affineACoeff_apply_succ_zero hm x r).trans
        (ite_eq_right_iff.mpr (fun h ↦ absurd h hr))
    simp only [Matrix.submatrix_apply, hr0, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma affineACoeff_submatrix_diag_eq {m : ℕ} (hm : 2 ≤ m + 1) (x : ℂˣ)
    (d : ℕ) (hd : 1 ≤ d) (row col : Fin m → Fin (m + 2))
    (hrow : ∀ a : Fin m, (row a).val = a.val + d)
    (hcol : ∀ b : Fin m, (col b).val = b.val + d) :
    (ggrMatrix (affineACoeff (m + 1) hm x)).submatrix row col = tridiagSymmMatrix m := by
  ext a b
  have hra : row a ≠ 0 := Fin.ne_of_val_ne (by rw [hrow, Fin.val_zero]; omega)
  have hcb : col b ≠ 0 := Fin.ne_of_val_ne (by rw [hcol, Fin.val_zero]; omega)
  rw [Matrix.submatrix_apply, affineACoeff_entry_of_val hm x hra hcb,
    tridiagSymmMatrix, Matrix.of_apply]
  have heq : (row a).val = (col b).val ↔ a = b := by rw [Fin.ext_iff, hrow, hcol]; omega
  have hadj1 : (row a).val + 1 = (col b).val ↔ a.val + 1 = b.val := by rw [hrow, hcol]; omega
  have hadj2 : (col b).val + 1 = (row a).val ↔ b.val + 1 = a.val := by rw [hrow, hcol]; omega
  simp only [heq, hadj1, hadj2]

private lemma affineACoeff_submatrix_shift_det {m : ℕ} (hm : 2 ≤ m + 1) (x : ℂˣ)
    (row col : Fin m → Fin (m + 2))
    (hrow : ∀ a : Fin m, (row a).val = a.val + 1)
    (hcol : ∀ b : Fin m, (col b).val = b.val + 2) :
    ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix row col).det =
      (-(1 / 2 : ℂ)) ^ m := by
  have hL_le : ∀ a b : Fin m, a ≤ b →
      ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix row col) a b =
        if a = b then -(1 / 2 : ℂ) else 0 := by
    intro a b hab; have hab' : a.val ≤ b.val := hab
    have hra : row a ≠ 0 := Fin.ne_of_val_ne (by rw [hrow, Fin.val_zero]; omega)
    have hcb : col b ≠ 0 := Fin.ne_of_val_ne (by rw [hcol, Fin.val_zero]; omega)
    rw [Matrix.submatrix_apply, affineACoeff_entry_of_val hm x hra hcb,
      hrow, hcol, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    by_cases heq : a = b
    · subst heq; simp
    · have hne : a.val ≠ b.val := Fin.val_ne_of_ne heq
      simp [heq, hne, show b.val + 2 ≠ a.val by omega]
  rw [Matrix.det_of_isLowerTriangular _ (fun a b hab ↦
    (hL_le a b hab.le).trans (ite_eq_right_iff.mpr (fun h ↦ absurd h hab.ne')))]
  have hdiag : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix row col) i i = -(1 / 2 : ℂ) :=
    fun i _ ↦ (hL_le i i le_rfl).trans (ite_eq_left_iff.mpr (fun h ↦ absurd rfl h))
  rw [Finset.prod_eq_pow_card hdiag, Finset.card_univ, Fintype.card_fin]

private lemma affineACoeff_minor_one_det {m : ℕ} (hm : 2 ≤ m + 1) (x : ℂˣ) :
    ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix Fin.succ
      (0 : Fin (m + 1)).succ.succAbove).det =
      -(1 / 2 : ℂ) * (tridiagSymmMatrix m).det - (x⁻¹ : ℂ) / (2 : ℂ) ^ (m + 1) := by
  let lastM : Fin m := ⟨m - 1, by omega⟩
  have hcol0 : (0 : Fin (m + 1)).succ.succAbove 0 = 0 :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))
  have hcol_succ : ∀ b : Fin m,
      ((((0 : Fin (m + 1)).succ.succAbove ∘ Fin.succ) b) : Fin (m + 2)).val = b.val + 2 :=
    fun b ↦ by
      have hle : (0 : Fin (m + 1)).succ ≤ b.succ.castSucc := Fin.le_def.mpr (by simp)
      rw [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ, Fin.val_succ]
  have hrow0 : ∀ a : Fin m,
      (((0 : Fin (m + 1)).succAbove a).succ : Fin (m + 2)).val = a.val + 2 := fun a ↦ by
    rw [Fin.succAbove_zero, Fin.val_succ, Fin.val_succ]
  have hlast_val : ∀ a : Fin m, ((lastM.succ.succAbove a).succ : Fin (m + 2)).val = a.val + 1 :=
    fun a ↦ by
      have hlt : a.castSucc < lastM.succ := by
        simp only [lastM, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      rw [Fin.val_succ, Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
  rw [affineACoeff_col0_minor_det hm x _ hcol0,
    affineACoeff_submatrix_diag_eq hm x 2 (by omega) _ _ hrow0 hcol_succ,
    affineACoeff_submatrix_shift_det hm x _ _ hlast_val hcol_succ]
  have hpow : (-1 : ℂ) ^ m * (-(1 / 2 : ℂ)) ^ m = (1 / 2 : ℂ) ^ m := by rw [← mul_pow]; ring_nf
  calc -(1 / 2 : ℂ) * (tridiagSymmMatrix m).det +
        (-1 : ℂ) ^ m * -((x⁻¹ : ℂ) / 2) * (-(1 / 2 : ℂ)) ^ m
      = -(1 / 2 : ℂ) * (tridiagSymmMatrix m).det -
          ((x⁻¹ : ℂ) / 2) * ((-1 : ℂ) ^ m * (-(1 / 2 : ℂ)) ^ m) := by ring
    _ = -(1 / 2 : ℂ) * (tridiagSymmMatrix m).det - (x⁻¹ : ℂ) / (2 : ℂ) ^ (m + 1) := by
        rw [hpow, pow_succ', one_div, inv_pow]; ring

private lemma affineACoeff_minor_last_det {m : ℕ} (hm : 2 ≤ m + 1) (x : ℂˣ) :
    ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix Fin.succ
      (Fin.last (m + 1)).succAbove).det =
      (-(1 / 2 : ℂ)) ^ (m + 1) +
        (-1 : ℂ) ^ (m + 1) * ((x⁻¹ : ℂ) / 2) * (tridiagSymmMatrix m).det := by
  let lastM : Fin m := ⟨m - 1, by omega⟩
  have hcol : ∀ r : Fin m, (Fin.last (m + 1)).succAbove r.succ = r.succ.castSucc := fun r ↦
    Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))
  have hcol0 : (Fin.last (m + 1)).succAbove 0 = 0 :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))
  have hlast_val : ∀ a : Fin m, ((lastM.succ.succAbove a).succ : Fin (m + 2)).val = a.val + 1 :=
    fun a ↦ by
      have hlt : a.castSucc < lastM.succ := by
        simp only [lastM, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      rw [Fin.val_succ, Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
  rw [affineACoeff_col0_minor_det hm x _ hcol0,
    affineACoeff_submatrix_diag_eq hm x 1 (by omega) _ _ hlast_val (fun b ↦ by simp)]
  have hU_eq : ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix
      (fun a : Fin m ↦ ((0 : Fin (m + 1)).succAbove a).succ)
      ((Fin.last (m + 1)).succAbove ∘ Fin.succ)) =
      ((ggrMatrix (affineACoeff (m + 1) hm x)).submatrix
        (fun a : Fin m ↦ (Fin.last (m + 1)).succAbove a.succ)
        (fun b : Fin m ↦ ((0 : Fin (m + 1)).succAbove b).succ)).transpose := by
    ext a b
    have ha : (((0 : Fin (m + 1)).succAbove a).succ : Fin (m + 2)) ≠ 0 := by
      rw [Fin.succAbove_zero]; exact Fin.succ_ne_zero _
    have hb : ((Fin.last (m + 1)).succAbove b.succ : Fin (m + 2)) ≠ 0 := by
      rw [hcol]; exact Fin.ne_of_val_ne (by simp)
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Function.comp_apply, affineACoeff_entry_of_val hm x ha hb,
      affineACoeff_entry_of_val hm x hb ha]
    simp only [eq_comm, or_comm]
  rw [hU_eq, Matrix.det_transpose, affineACoeff_submatrix_shift_det hm x _ _
      (fun a ↦ by simp) (fun b ↦ by rw [Fin.succAbove_zero]; simp),
    pow_succ', pow_succ']; ring

/-- **Example 4.6 (determinant formula)**: For affine type `Ã_n` (`n ≥ 2`) and `x : ℂˣ`,
`det (ggrMatrix (affineACoeff n hn x)) = (2 - x - x⁻¹) / 2 ^ (n + 1)`. -/
theorem det_ggrMatrix_affineACoeff (n : ℕ) (hn : 2 ≤ n) (x : ℂˣ) :
    (ggrMatrix (affineACoeff n hn x)).det = (2 - (x : ℂ) - (x⁻¹ : ℂ)) / (2 : ℂ) ^ (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h00_sub : (ggrMatrix (affineACoeff (m + 1) hn x)).submatrix Fin.succ (Fin.succAbove 0) =
      tridiagSymmMatrix (m + 1) := by
    ext a b
    have ha : (a.succ : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
    have hb : ((0 : Fin (m + 2)).succAbove b : Fin (m + 2)) ≠ 0 := by
      rw [Fin.succAbove_zero]; exact Fin.succ_ne_zero _
    rw [Matrix.submatrix_apply, affineACoeff_entry_of_val hn x ha hb, Fin.succAbove_zero,
      tridiagSymmMatrix, Matrix.of_apply]
    simp only [Fin.ext_iff, Fin.val_succ, add_left_inj]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    ggrMatrix_apply_self, one_mul, h00_sub]
  let idx0 : Fin (m + 1) := 0
  let idxLast : Fin (m + 1) := ⟨m, by omega⟩
  have hne : idx0 ≠ idxLast := Fin.ne_of_val_ne (by simp [idx0, idxLast]; omega)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ idxLast⟩)]
  have hzero : (∑ j ∈ (Finset.univ.erase idx0).erase idxLast,
      (-1 : ℂ) ^ (j.succ : ℕ) * ggrMatrix (affineACoeff (m + 1) hn x) 0 j.succ *
      ((ggrMatrix (affineACoeff (m + 1) hn x)).submatrix Fin.succ j.succ.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_last : j ≠ idxLast := (Finset.mem_erase.mp hj).1
    have hj_zero : j ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj_last_val : j.val ≠ m := Fin.val_ne_of_ne hj_last
    have hj_zero_val : j.val ≠ 0 := Fin.val_ne_of_ne hj_zero
    have h0j : (0 : Fin (m + 2)) ≠ j.succ := Fin.ne_of_val_ne (by simp)
    have hlast : j.succ ≠ Fin.last (m + 1) :=
      Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_last]; omega)
    have hnot_adj : ¬ ((0 : Fin (m + 2)) + 1 = j.succ ∨ j.succ + 1 = 0) := by
      rintro (h | h) <;> have hv := congrArg Fin.val h
      · simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Fin.val_succ,
          Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at hv
        omega
      · rw [fin_add_one_val (by omega), Fin.val_succ, Fin.val_zero,
          Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < m + 2)] at hv
        omega
    have h0js : ggrMatrix (affineACoeff (m + 1) hn x) 0 j.succ = 0 := by
      rw [ggrMatrix_affineACoeff_entry hn x, ite_eq_right_iff.mpr (fun h ↦ absurd h h0j),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hlast),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm (Fin.ne_of_val_ne (by simp))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_adj)]
    rw [h0js, mul_zero, zero_mul]
  rw [hzero, add_zero]
  have h01 : ggrMatrix (affineACoeff (m + 1) hn x) 0 idx0.succ = -(1 / 2 : ℂ) := by
    have h01' : (0 : Fin (m + 2)) ≠ idx0.succ := Fin.ne_of_val_ne (by simp)
    have hlast : idx0.succ ≠ Fin.last (m + 1) := Fin.ne_of_val_ne (by simp [idx0]; omega)
    have hadj : (0 : Fin (m + 2)) + 1 = idx0.succ := Fin.ext (by
      simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Fin.val_succ,
        Nat.mod_eq_of_lt (by omega : 1 < m + 2), idx0])
    rw [ggrMatrix_affineACoeff_entry hn x]; simp [h01', hlast, hadj]
  have hlast_eq : idxLast.succ = Fin.last (m + 1) := Fin.ext (by simp [idxLast])
  have h0n : ggrMatrix (affineACoeff (m + 1) hn x) 0 idxLast.succ = -((x : ℂ) / 2) := by
    rw [hlast_eq, ggrMatrix_affineACoeff_entry hn x]
    simp [(Fin.ne_of_val_ne (by simp) : (0 : Fin (m + 2)) ≠ Fin.last (m + 1))]
  have hidx0_succ : idx0.succ = (0 : Fin (m + 1)).succ := rfl
  rw [h01, h0n, hidx0_succ, affineACoeff_minor_one_det hn x, hlast_eq,
    affineACoeff_minor_last_det hn x, Fin.val_succ, Fin.val_zero, Fin.val_last,
    det_tridiagSymmMatrix (m + 1), det_tridiagSymmMatrix m]
  have hneg_half : (-(1 / 2 : ℂ)) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) / (2 : ℂ) ^ (m + 1) := by
    rw [show -(1 / 2 : ℂ) = (-1 : ℂ) / 2 by norm_num, div_pow]
  rw [hneg_half]
  set s : ℂ := (-1 : ℂ) ^ (m + 1)
  have hs_mul : s * s = 1 := by simp [s, ← pow_add, ← two_mul]
  have hx_inv : (x : ℂ) * (x⁻¹ : ℂ) = 1 := by simp
  have hterm : s * -((x : ℂ) / 2) *
      (s / (2 : ℂ) ^ (m + 1) + s * ((x⁻¹ : ℂ) / 2) * ((m + 1 : ℂ) / (2 : ℂ) ^ m)) =
      -((x : ℂ) / 2) / (2 : ℂ) ^ (m + 1) - ((m + 1 : ℂ) / 4) / (2 : ℂ) ^ m := by
    have h1 : s * -((x : ℂ) / 2) *
        (s / (2 : ℂ) ^ (m + 1) + s * ((x⁻¹ : ℂ) / 2) * ((m + 1 : ℂ) / (2 : ℂ) ^ m)) =
        (s * s) * (-((x : ℂ) / 2) / (2 : ℂ) ^ (m + 1)) -
          (s * s) * ((x : ℂ) * (x⁻¹ : ℂ)) * (((m + 1 : ℂ) / 4) / (2 : ℂ) ^ m) := by ring
    rw [h1, hs_mul, hx_inv]; ring
  have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hterm, pow_succ (2 : ℂ) (m + 1), pow_succ (2 : ℂ) m]
  field_simp [h2m]
  push_cast
  ring

/-- **Example 4.6 (irreducibility criterion)**: In affine type `Ã_n` (`n ≥ 2`),
`ggrRep cs (affineACoeff n hn x)` is irreducible if and only if `x ≠ 1`. -/
theorem isIrreducible_ggrRep_affineACoeff_iff {W : Type*} [Group W] (n : ℕ) (hn : 2 ≤ n)
    (cs : CoxeterSystem (affineACoxeterMatrix n hn) W) (x : ℂˣ) :
    (ggrRep cs (affineACoeff n hn x)).IsIrreducible ↔ x ≠ 1 := by
  have hconn : (affineACoeff n hn x).assocGraph.Connected :=
    (affineAAngle_assocGraph_eq n hn (affineACoeff n hn x).toFiniteGGRAngle).symm ▸
      affineAGraph_connected n hn
  rw [isIrreducible_ggrRep_iff_det_ggrMatrix_ne_zero cs (affineACoeff n hn x) hconn,
    det_ggrMatrix_affineACoeff n hn x, ne_eq, div_eq_zero_iff]
  simp only [pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0), or_false]
  refine ⟨fun h h1 ↦ h (by subst h1; simp; norm_num), fun h hzero ↦ h (Units.ext ?_)⟩
  have hsq : ((x : ℂ) - 1) ^ 2 = 0 := by
    linear_combination -(x : ℂ) * hzero - mul_inv_cancel₀ (Units.ne_zero x)
  exact sub_eq_zero.mp (by_contra fun hne ↦ pow_ne_zero 2 hne hsq)

/-! #### Corollary 4.7: General Semisimplicity Criterion -/

private lemma isSemisimpleRepresentation_iff_of_equiv {k G V₁ V₂ : Type*} [Field k] [Monoid G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : ρ₁.Equiv ρ₂) :
    ρ₁.IsSemisimpleRepresentation ↔ ρ₂.IsSemisimpleRepresentation := by
  let iso := subrepOrderIsoOfEquiv e
  refine ⟨fun h ↦ ⟨fun T ↦ ?_⟩, fun h ↦ ⟨fun S ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := h.exists_isCompl (iso.symm T)
    exact ⟨iso C, by simpa [iso] using (iso.isCompl_iff).mp hC⟩
  · obtain ⟨C, hC⟩ := h.exists_isCompl (iso S)
    exact ⟨iso.symm C, by simpa [iso] using (iso.symm.isCompl_iff).mp hC⟩

private lemma isSemisimpleRepresentation_directSum {k G ι : Type*} [Field k] [Monoid G]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (h : ∀ i, (ρ i).IsSemisimpleRepresentation) :
    (Representation.directSum ρ).IsSemisimpleRepresentation := by
  classical
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  let S : ι → Subrepresentation (Representation.directSum ρ) :=
    fun i ↦ (Representation.lofIntertwiningMap ρ i).range
  have hS : ∀ i, IsSemisimpleModule k[G] (S i).asSubmodule := fun i ↦ by
    let ei : (ρ i).Equiv (S i).toRepresentation :=
      (Representation.lofIntertwiningMap ρ i).equivOfRange
        (Representation.lofIntertwiningMap_injective ρ i) rfl
    have hMod : IsSemisimpleModule k[G] (S i).toRepresentation.asModule :=
      (S i).toRepresentation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp
        ((isSemisimpleRepresentation_iff_of_equiv ei).mp (h i))
    exact (S i).asModuleEquivAsSubmodule.isSemisimpleModule_iff.mp hMod
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' hS (eq_top_iff.mpr fun x _ ↦ ?_)
  let equiv := Representation.asModuleEquiv (Representation.directSum ρ)
  let y : DirectSum ι V := equiv x
  rw [← equiv.symm_apply_apply x]; change equiv.symm y ∈ _
  rw [← DirectSum.sum_support_of y, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
  change DirectSum.of V i (y i) ∈ (Representation.lofIntertwiningMap ρ i).range.toSubmodule
  exact ⟨y i, by simp [DirectSum.lof_eq_of]⟩

private lemma isSemisimpleRepresentation_of_isIrreducible {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    ρ.IsSemisimpleRepresentation :=
  ⟨fun U ↦ (h.eq_bot_or_eq_top U).elim (fun h' ↦ ⟨⊤, h' ▸ isCompl_bot_top⟩)
    (fun h' ↦ ⟨⊥, h' ▸ isCompl_top_bot⟩)⟩

/-- **Corollary 4.7(1)**: Without connectedness,
`(invariantsSubrepresentation (ggrRep cs c)).quotient` is semisimple. -/
theorem isSemisimpleRepresentation_quotient_invariants_ggrRep {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    (invariantsSubrepresentation (ggrRep cs c)).quotient.IsSemisimpleRepresentation := by
  classical
  let V₀c := fun i : c.assocGraph.ConnectedComponent ↦
    invariantsSubrepresentation (compSubrepresentation cs c i).toRepresentation
  have hss_ds : (Representation.directSum fun i ↦ (V₀c i).quotient).IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_directSum _ fun i ↦
      isSemisimpleRepresentation_of_isIrreducible
        (isIrreducible_quotient_invariants_compSubrep cs c i)
  let e := compDirectSumEquiv cs c
  let mkQ := DirectSum.lmap fun i ↦ (V₀c i).toSubmodule.mkQ
  let p := mkQ.comp e.toLinearEquiv.toLinearMap
  have hp_surj : Function.Surjective p := fun y ↦ by
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero p⟩
    | of i q =>
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      exact ⟨e.symm (DirectSum.lof ℂ _ (fun j ↦ (compSubrepresentation cs c j).toSubmodule) i v),
        by change mkQ (e (e.symm _)) = _; rw [e.apply_symm_apply, DirectSum.lmap_lof]; rfl⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨v₁, hv₁⟩ := h₁; obtain ⟨v₂, hv₂⟩ := h₂; exact ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂]⟩
  have hp_ker : LinearMap.ker p = (invariantsSubrepresentation (ggrRep cs c)).toSubmodule := by
    ext v; rw [LinearMap.mem_ker, invariantsSubrepresentation_toSubmodule,
      ← e.apply_mem_invariants_iff, Representation.mem_directSum_invariants_iff]
    change mkQ (e v) = 0 ↔ _; rw [DirectSum.ext_iff]; refine forall_congr' fun i ↦ ?_
    rw [DirectSum.lmap_apply, DirectSum.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, invariantsSubrepresentation_toSubmodule]
  let f := (Submodule.quotEquivOfEq _ _ hp_ker.symm).trans (p.quotKerEquivOfSurjective hp_surj)
  have heq : (invariantsSubrepresentation (ggrRep cs c)).quotient.Equiv
      (Representation.directSum fun i ↦ (V₀c i).quotient) := by
    refine Representation.Equiv.mk f fun w ↦ LinearMap.ext fun q ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hew : e (ggrRep cs c w v) =
        (Representation.directSum fun i ↦ (compSubrepresentation cs c i).toRepresentation) w
          (e v) := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' w) v
    change mkQ (e (ggrRep cs c w v)) = _; rw [hew, Representation.directSum_apply]; ext i; rfl
  exact (isSemisimpleRepresentation_iff_of_equiv heq).mpr hss_ds

/-- **Corollary 4.7(2)**: Without connectedness, for finite `B`, `ggrRep cs c` is semisimple
if and only if `ggrMatrix c` is invertible. -/
theorem isSemisimpleRepresentation_ggrRep_iff_isUnit_ggrMatrix {B W : Type*} [Group W] [Fintype B]
    [DecidableEq B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    (ggrRep cs c).IsSemisimpleRepresentation ↔ IsUnit (ggrMatrix c) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  let V₀ := invariantsSubrepresentation (ggrRep cs c)
  let eFun := Finsupp.linearEquivFunOnFinite ℂ ℂ B
  refine ⟨fun hss hdet ↦ ?_, fun hdet ↦ ?_⟩
  · obtain ⟨x, hx0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let v : B →₀ ℂ := eFun.symm x
    have hv0 : v ≠ 0 := fun h ↦ hx0 (eFun.symm.injective (h.trans (map_zero _).symm))
    have hvinv : v ∈ (ggrRep cs c).invariants :=
      (mem_invariants_ggrRep_iff_mulVec cs c v).mpr (by simpa [v, eFun] using hmul)
    obtain ⟨s, hs0⟩ := Finsupp.support_nonempty_iff.mpr hv0
    let i := c.assocGraph.connectedComponentMk s
    let e := compDirectSumEquiv cs c
    let vi : (compSubrepresentation cs c i).toSubmodule := e v i
    have hvi_ne : vi ≠ 0 := fun hvi0 ↦ by
      have hcoe : (e.symm (e v) : B →₀ ℂ) =
          DirectSum.coeLinearMap (fun j ↦ (compSubrepresentation cs c j).toSubmodule) (e v) :=
        compDirectSumEquiv_symm_apply cs c (e v)
      rw [← e.symm_apply_apply v, hcoe, DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum,
        Finsupp.mem_support_iff, finsupp_sum_apply] at hs0
      refine hs0 (Finset.sum_eq_zero fun j _ ↦ ?_)
      by_cases hji : j = i
      · subst hji; change (vi : B →₀ ℂ) s = 0; rw [hvi0]; simp
      · have hsupp : ((e v j : (compSubrepresentation cs c j).toSubmodule) : B →₀ ℂ) ∈
            Finsupp.supported ℂ ℂ j.supp := by
          rw [← compSubrepresentation_toSubmodule cs c j]; exact (e v j).2
        exact (Finsupp.mem_supported' _ _).mp hsupp s fun hsi ↦
          hji ((j.mem_supp_iff s).mp hsi).symm
    let V₀i := invariantsSubrepresentation (compSubrepresentation cs c i).toRepresentation
    have hvi_inv : vi ∈ V₀i.toSubmodule := by
      rw [invariantsSubrepresentation_toSubmodule]
      exact (Representation.mem_directSum_invariants_iff _ (e v)).mp
        (e.apply_mem_invariants_iff.mpr hvinv) i
    have hV₀i_bot : V₀i ≠ ⊥ := fun hbot ↦ hvi_ne (by simpa [hbot] using hvi_inv)
    have hV₀i_top : V₀i ≠ ⊤ := fun htop ↦ by
      have hs_mem : Finsupp.single s (1 : ℂ) ∈ (compSubrepresentation cs c i).toSubmodule := by
        rw [compSubrepresentation_toSubmodule]
        exact Finsupp.single_mem_supported ℂ (1 : ℂ) (by rfl : s ∈ i.supp)
      have hmem : (⟨Finsupp.single s 1, hs_mem⟩ :
          (compSubrepresentation cs c i).toSubmodule) ∈ V₀i.toSubmodule := by
        rw [htop, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
      exact not_fixed_ggrRep_simple_single cs c s
        (congrArg Subtype.val ((mem_invariantsSubrepresentation _ _).mp hmem (cs.simple s)))
    have hSubSS : (compSubrepresentation cs c i).toRepresentation.IsSemisimpleRepresentation :=
      (compSubrepresentation cs c i).toRepresentation
        |>.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mpr
        (((compSubrepresentation cs c i).asModuleEquivAsSubmodule.isSemisimpleModule_iff).mpr
          (@IsSemisimpleModule.submodule _ _ _ _ _
            ((ggrRep cs c).isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp hss)
            (compSubrepresentation cs c i).asSubmodule))
    obtain ⟨U, hcompl⟩ := hSubSS.exists_isCompl V₀i
    exact ((isIndecomposableRep_iff _).mp (isIndecomposableRep_compSubrep cs c i)).2 V₀i U hcompl
      |>.elim hV₀i_bot fun h2 ↦ hV₀i_top (eq_top_of_isCompl_bot (h2 ▸ hcompl))
  · have hV₀_bot : V₀ = ⊥ := Subrepresentation.toSubmodule_injective <| by
      rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]; intro v hv
      have hmul := (mem_invariants_ggrRep_iff_mulVec cs c v).mp
        ((mem_invariantsSubrepresentation_iff _ _).mp hv)
      by_contra hv0; exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨eFun v, fun h ↦ hv0 (eFun.injective (h.trans (map_zero _).symm)), hmul⟩)
    let f : (B →₀ ℂ) ≃ₗ[ℂ] ((B →₀ ℂ) ⧸ V₀.toSubmodule) :=
      (Submodule.quotEquivOfEqBot V₀.toSubmodule (by rw [hV₀_bot]; rfl)).symm
    exact (isSemisimpleRepresentation_iff_of_equiv
      (Representation.Equiv.mk f fun _ ↦ LinearMap.ext fun _ ↦ rfl)).mpr
      (isSemisimpleRepresentation_quotient_invariants_ggrRep cs c)

theorem isSemisimpleRepresentation_ggrRep_iff_det_ggrMatrix_ne_zero {B W : Type*} [Group W]
    [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (c : FiniteGGRCoeff M) : (ggrRep cs c).IsSemisimpleRepresentation ↔ (ggrMatrix c).det ≠ 0 :=
  (isSemisimpleRepresentation_ggrRep_iff_isUnit_ggrMatrix cs c).trans
    ((Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero)

/-! #### Bourbaki Proposition: Standard Geometric Representation -/

/-- The Gram matrix of `stdGeomForm M` coincides with `ggrMatrix (oneCoeff M hm)`. -/
theorem toMatrix_stdGeomForm_eq_ggrMatrix_oneCoeff {B : Type*} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (hm : ∀ r t, M r t ≠ 0) :
    LinearMap.BilinForm.toMatrix (stdGeomBasis B) (stdGeomForm M) =
      ggrMatrix (oneCoeff M hm) := by
  ext r t; rw [LinearMap.BilinForm.toMatrix_apply, stdGeomForm_apply_basis]
  by_cases hrt : r = t
  · subst hrt; simp
  · rw [ggrMatrix_apply_of_ne _ hrt]
    change -(Real.cos (Real.pi / M r t) : ℂ) =
      -(((1 : ℂ) / 1) * (Real.cos (((oneAngle M hm).k r t : ℝ) * Real.pi / M r t) : ℂ))
    rw [oneAngle_k_of_ne hm hrt]; simp

/-- **Bourbaki Proposition (1)**: For irreducible `(W, S)` with finite entries and finite `S`,
`stdGeomRep cs` is irreducible if and only if `stdGeomForm M` is nondegenerate. -/
theorem isIrreducible_stdGeomRep_iff_nondegenerate {B W : Type*} [Group W] [Finite B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hm : ∀ r t, M r t ≠ 0)
    (hconn : M.graph.Connected) :
    (stdGeomRep cs).IsIrreducible ↔ (stdGeomForm M).Nondegenerate := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have hconn' : (oneCoeff M hm).assocGraph.Connected :=
    (oneAngle_assocGraph M hm).symm ▸ hconn
  rw [isIrreducible_iff_of_equiv (stdGeomRepEquivGgrRep cs hm),
    isIrreducible_ggrRep_iff_det_ggrMatrix_ne_zero cs (oneCoeff M hm) hconn',
    ← toMatrix_stdGeomForm_eq_ggrMatrix_oneCoeff M hm,
    ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (stdGeomBasis B)]

/-- **Bourbaki Proposition (2)**: When `stdGeomRep cs` is reducible (`M.graph.Connected`, finite
entries, finite `S`), `invariantsSubrepresentation (stdGeomRep cs)` is its maximal proper
subrepresentation with irreducible quotient. -/
theorem reducible_stdGeomRep_invariants_maximal {B W : Type*} [Group W] [Finite B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hm : ∀ r t, M r t ≠ 0)
    (hconn : M.graph.Connected) (hred : ¬ (stdGeomRep cs).IsIrreducible) :
    ⊥ < invariantsSubrepresentation (stdGeomRep cs) ∧
      invariantsSubrepresentation (stdGeomRep cs) < ⊤ ∧
      (∀ U : Subrepresentation (stdGeomRep cs),
        U < ⊤ → U ≤ invariantsSubrepresentation (stdGeomRep cs)) ∧
      (invariantsSubrepresentation (stdGeomRep cs)).quotient.IsIrreducible := by
  have : Fintype B := Fintype.ofFinite B
  let e := stdGeomRepEquivGgrRep cs hm
  let iso := subrepOrderIsoOfEquiv e
  have hconn' : (oneCoeff M hm).assocGraph.Connected :=
    (oneAngle_assocGraph M hm).symm ▸ hconn
  obtain ⟨hbot, htop, hmax, hirr⟩ := invariants_maximal_of_not_isIrreducible cs _ hconn'
    (by rwa [← isIrreducible_iff_of_equiv e])
  have hinv_eq := map_invariantsSubrepresentation_of_equiv e
  refine ⟨?_, ?_, fun U hU ↦ ?_, ?_⟩
  · rw [← iso.lt_iff_lt, hinv_eq]; simpa [iso] using hbot
  · rw [← iso.lt_iff_lt, hinv_eq]; simpa [iso] using htop
  · rw [← iso.le_iff_le, hinv_eq]; exact hmax (iso U) (iso.map_top ▸ (iso.lt_iff_lt).mpr hU)
  · exact (isIrreducible_iff_of_equiv
      (hinv_eq ▸ quotientEquivOfEquiv e (invariantsSubrepresentation (stdGeomRep cs)))).mpr hirr

end MatrixCriterion

end Papers.arxiv_2306_12846
