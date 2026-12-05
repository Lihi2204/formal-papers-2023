module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v1), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.NormalFormOrder

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Canonical Facet Normals and Canonical Normal Form

Formalizes canonical primitive inward facet normals, the contragredient `GL(n, ℤ)` action,
Grinis–Kasprzyk tie-breaking over Step 1–5 candidates, `GL(n, ℤ)` and column-permutation
invariance, and completeness of `canonicalNormalForm` for `MatrixEquiv` from Appendix B of
Berglund–He–Heyes–Hirst–Jejjala–Lukas (`arXiv:2306.06159v1`) under standard Lean axioms.

## Main declarations

* `primalHyperplaneFace`, `IsCanonicalFacetNormal`, `vectorSpan_le_ker_of_const`,
  `isExposed_primalHyperplaneFace`, `basis_eval_stdDot_real`, `stdDot_ne_zero_of_ne`.
* `finite_isCanonicalFacetNormal`, `canonicalFacetNormals`, `mem_canonicalFacetNormals`,
  `canonicalFacetNormals_submatrix_perm`, `dualFacetAction`, `canonicalFacetNormals_unit_mul`.
* `canonicalFacetList`, `canonicalPairingMatrix`, `normalFormCandidatesOf`,
  `normalFormCandidates`, `normalFormCandidates_def`, `canonicalNormalForm`,
  `canonicalNormalForm_def`, `normalFormCandidates_nonempty`.
* `canonicalNormalForm_isRowHermiteNormalForm`, `canonicalNormalForm_invariant_unit_mul`,
  `canonicalNormalForm_invariant_perm`, `canonicalNormalForm_eq_iff_matrixEquiv`.

## Source correspondence

Formalizes `appendices.tex`, Section `\label{sec:NF}` (Appendix B,
Steps 1–5) of `arXiv:2306.06159v1`.

## Formalization notes

None in the canonical normal form algorithm and invariance theorems formalized here (see
`## Formalization Notes` in `Papers/arxiv-2306.06159/README.md` for Appendix B Step 4
non-uniqueness and Example 1 discrepancies).
-/

public section

namespace Papers.arxiv_2306_06159

open Set Toric.Examples
open TauCeti.Toric hiding stdIncl stdIncl_apply

/-! ### 1. Canonical Facet Normals and Canonical Normal Form -/

section CanonicalNormalForm

/-- Exposed face of `primalPolytopeOfMatrix V` cut out by `w · x + c = 0`. -/
noncomputable def primalHyperplaneFace {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (w : Fin n → ℤ) (c : ℤ) : Set (Fin n → ℝ) :=
  {x ∈ primalPolytopeOfMatrix V | (∑ k : Fin n, (w k : ℝ) * x k) + (c : ℝ) = 0}

/-- Definitional unfolding of `primalHyperplaneFace`. -/
theorem primalHyperplaneFace_def {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (w : Fin n → ℤ) (c : ℤ) :
    primalHyperplaneFace V w c =
      {x ∈ primalPolytopeOfMatrix V | (∑ k : Fin n, (w k : ℝ) * x k) + (c : ℝ) = 0} := by rfl

/-- Canonical inward primitive facet normal predicate for `primalPolytopeOfMatrix V`. -/
def IsCanonicalFacetNormal {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (wc : (Fin n → ℤ) × ℤ) : Prop :=
  TauCeti.IsPrimitive wc.1 ∧
    (∀ x ∈ primalPolytopeOfMatrix V, 0 ≤ (∑ k : Fin n, (wc.1 k : ℝ) * x k) + (wc.2 : ℝ)) ∧
    (primalHyperplaneFace V wc.1 wc.2).Nonempty ∧
    affineDim (primalHyperplaneFace V wc.1 wc.2) + 1 = n ∧
    ∃ x₀ ∈ primalPolytopeOfMatrix V, 0 < (∑ k : Fin n, (wc.1 k : ℝ) * x₀ k) + (wc.2 : ℝ)

/-- Definitional characterization of `IsCanonicalFacetNormal`. -/
theorem isCanonicalFacetNormal_def {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (wc : (Fin n → ℤ) × ℤ) :
    IsCanonicalFacetNormal V wc ↔
      TauCeti.IsPrimitive wc.1 ∧
        (∀ x ∈ primalPolytopeOfMatrix V, 0 ≤ (∑ k : Fin n, (wc.1 k : ℝ) * x k) + (wc.2 : ℝ)) ∧
        (primalHyperplaneFace V wc.1 wc.2).Nonempty ∧
        affineDim (primalHyperplaneFace V wc.1 wc.2) + 1 = n ∧
        ∃ x₀ ∈ primalPolytopeOfMatrix V,
          0 < (∑ k : Fin n, (wc.1 k : ℝ) * x₀ k) + (wc.2 : ℝ) := by rfl

/-- If `φ` is constant on `F`, then `vectorSpan ℝ F` is contained in `LinearMap.ker φ`. -/
theorem vectorSpan_le_ker_of_const {n : ℕ} {F : Set (Fin n → ℝ)}
    {φ : (Fin n → ℝ) →ₗ[ℝ] ℝ} {c : ℝ} (h : ∀ x ∈ F, φ x = c) :
    vectorSpan ℝ F ≤ LinearMap.ker φ := by
  rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, h a ha, h b hb, sub_self]

/-- `primalHyperplaneFace V w c` is an exposed face of `primalPolytopeOfMatrix V` when
`w · x + c ≥ 0` on the polytope and the face is nonempty. -/
theorem isExposed_primalHyperplaneFace {n Nv : ℕ} {V : Matrix (Fin n) (Fin Nv) ℤ}
    {w : Fin n → ℤ} {c : ℤ}
    (hge : ∀ x ∈ primalPolytopeOfMatrix V, 0 ≤ (∑ k : Fin n, (w k : ℝ) * x k) + (c : ℝ))
    (hne : (primalHyperplaneFace V w c).Nonempty) :
    IsExposed ℝ (primalPolytopeOfMatrix V) (primalHyperplaneFace V w c) := fun _ ↦ by
  refine ⟨-(stdDotEquiv n (stdIncl n w)), ?_⟩; ext x
  simp only [primalHyperplaneFace_def, mem_ofPred_eq, neg_apply, stdDotEquiv_apply, stdIncl_apply,
    neg_le_neg_iff]
  obtain ⟨y₀, hy₀P, _⟩ := hne
  exact ⟨fun ⟨hxP, _⟩ ↦ ⟨hxP, fun y hyP ↦ by linarith [hge y hyP]⟩,
    fun ⟨hxP, hmin⟩ ↦ ⟨hxP, by linarith [hmin y₀ hy₀P, hge x hxP]⟩⟩

/-- Evaluating `stdDotEquiv n u` on the `k`-th standard integer basis vector yields `u k`. -/
theorem basis_eval_stdDot_real {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    (stdDotEquiv n u) (stdIncl n (Pi.basisFun ℤ (Fin n) k)) = u k := by
  simp only [stdDotEquiv_apply, stdIncl_apply, Pi.basisFun_apply, Pi.single_apply,
    apply_ite Int.cast]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
    (fun h ↦ absurd (Finset.mem_univ k) h)]; simp

/-- A nonzero integer vector `w : Fin n → ℤ` induces a nonzero linear functional
`stdDotEquiv n (stdIncl n w)`. -/
theorem stdDot_ne_zero_of_ne {n : ℕ} {w : Fin n → ℤ} (hw : w ≠ 0) :
    (stdDotEquiv n (stdIncl n w)).toLinearMap ≠ 0 := fun h0 ↦ hw (by
  ext k; have hk := LinearMap.congr_fun h0 (stdIncl n (Pi.basisFun ℤ (Fin n) k))
  change (stdDotEquiv n (stdIncl n w)) (stdIncl n (Pi.basisFun ℤ (Fin n) k)) = 0 at hk
  rw [basis_eval_stdDot_real, stdIncl_apply] at hk; exact_mod_cast hk)

private lemma vectorSpan_primalHyperplaneFace_eq_ker {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    {w : Fin n → ℤ} {c : ℤ} (hw : w ≠ 0) (hdim : affineDim (primalHyperplaneFace V w c) + 1 = n) :
    vectorSpan ℝ (primalHyperplaneFace V w c) =
      LinearMap.ker (stdDotEquiv n (stdIncl n w)).toLinearMap := by
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := (stdDotEquiv n (stdIncl n w)).toLinearMap
  have hle : vectorSpan ℝ (primalHyperplaneFace V w c) ≤ LinearMap.ker φ :=
    vectorSpan_le_ker_of_const fun x hx ↦ by
      rw [primalHyperplaneFace_def] at hx
      simpa [φ, stdDotEquiv_apply, stdIncl_apply] using eq_neg_of_add_eq_zero_left hx.2
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr fun r ↦ by
    obtain ⟨z, hz⟩ : ∃ z, φ z ≠ 0 := by
      by_contra h; push Not at h; exact stdDot_ne_zero_of_ne hw (LinearMap.ext h)
    exact ⟨(r / φ z) • z, by simp [hz]⟩
  have hfin : Module.finrank ℝ (LinearMap.ker φ) = n - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h; omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [← affineDim_def, hfin]; omega)

private lemma isCanonicalFacetNormal_injective_face {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    ∀ wc₁ wc₂ : {wc : (Fin n → ℤ) × ℤ // IsCanonicalFacetNormal V wc},
      {v ∈ (columnFinset V : Set (Fin n → ℤ)) |
          stdIncl n v ∈ primalHyperplaneFace V wc₁.1.1 wc₁.1.2} =
        {v ∈ (columnFinset V : Set (Fin n → ℤ)) |
          stdIncl n v ∈ primalHyperplaneFace V wc₂.1.1 wc₂.1.2} → wc₁ = wc₂ := by
  classical
  rintro ⟨⟨w₁, c₁⟩, hcanon₁⟩ ⟨⟨w₂, c₂⟩, hcanon₂⟩ hfilt
  obtain ⟨hw₁, hge₁, hne₁, hdim₁, hx₁⟩ := (isCanonicalFacetNormal_def V (w₁, c₁)).mp hcanon₁
  obtain ⟨hw₂, hge₂, hne₂, hdim₂, _⟩ := (isCanonicalFacetNormal_def V (w₂, c₂)).mp hcanon₂
  have hFeq : primalHyperplaneFace V w₁ c₁ = primalHyperplaneFace V w₂ c₂ := by
    have hf : (columnFinset V).filter (fun v ↦ stdIncl n v ∈ primalHyperplaneFace V w₁ c₁) =
        (columnFinset V).filter (fun v ↦ stdIncl n v ∈ primalHyperplaneFace V w₂ c₂) := by
      ext v; simpa [Finset.mem_filter] using congrFun (congrArg (fun S v ↦ v ∈ S) hfilt) v
    have hF1 : primalHyperplaneFace V w₁ c₁ = latticePolytope (stdIncl n) _ :=
      IsExposed.eq_latticePolytope_filter (stdIncl n) (columnFinset V)
        (primalPolytopeOfMatrix_def V ▸ isExposed_primalHyperplaneFace hge₁ hne₁)
    have hF2 : primalHyperplaneFace V w₂ c₂ = latticePolytope (stdIncl n) _ :=
      IsExposed.eq_latticePolytope_filter (stdIncl n) (columnFinset V)
        (primalPolytopeOfMatrix_def V ▸ isExposed_primalHyperplaneFace hge₂ hne₂)
    rw [hF1, hF2, hf]
  let φ₁ := (stdDotEquiv n (stdIncl n w₁)).toLinearMap
  let φ₂ := (stdDotEquiv n (stdIncl n w₂)).toLinearMap
  have hker_eq : LinearMap.ker φ₁ = LinearMap.ker φ₂ := by
    rw [← vectorSpan_primalHyperplaneFace_eq_ker V hw₁.ne_zero hdim₁, hFeq,
      vectorSpan_primalHyperplaneFace_eq_ker V hw₂.ne_zero hdim₂]
  obtain ⟨z, hz⟩ : ∃ z, φ₁ z ≠ 0 := by
    by_contra h; push Not at h; exact stdDot_ne_zero_of_ne hw₁.ne_zero (LinearMap.ext h)
  have hcoord : ∀ k : Fin n, (w₂ k : ℝ) = (φ₂ z / φ₁ z) * (w₁ k : ℝ) := fun k ↦ by
    have hmem : stdIncl n (Pi.basisFun ℤ (Fin n) k) -
        (φ₁ (stdIncl n (Pi.basisFun ℤ (Fin n) k)) / φ₁ z) • z ∈ LinearMap.ker φ₁ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz, sub_self]
    rw [hker_eq, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at hmem
    have hsub := sub_eq_zero.mp hmem
    change (stdDotEquiv n (stdIncl n w₂)) (stdIncl n (Pi.basisFun ℤ (Fin n) k)) =
      ((stdDotEquiv n (stdIncl n w₁)) (stdIncl n (Pi.basisFun ℤ (Fin n) k)) / φ₁ z) * φ₂ z
      at hsub
    rw [basis_eval_stdDot_real, basis_eval_stdDot_real, stdIncl_apply, stdIncl_apply] at hsub
    rw [hsub]; ring
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, w₁ k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hw₁.ne_zero (funext h)
  have hr_ne : φ₂ z / φ₁ z ≠ 0 := fun hr0 ↦ hw₂.ne_zero (funext fun k ↦ by
    have := hcoord k; rw [hr0, zero_mul] at this; exact_mod_cast this)
  have hk₀₂ : w₂ k₀ ≠ 0 := fun h0 ↦ by
    have := hcoord k₀; rw [h0, Int.cast_zero] at this
    exact (mul_eq_zero.mp this.symm).elim hr_ne (fun h ↦ hk₀ (by exact_mod_cast h))
  have hmul : w₁ k₀ • w₂ = w₂ k₀ • w₁ := funext fun k ↦ by
    exact_mod_cast (by rw [hcoord k, hcoord k₀]; ring :
      (w₁ k₀ : ℝ) * (w₂ k : ℝ) = (w₂ k₀ : ℝ) * (w₁ k : ℝ))
  have step : ∀ {a b : ℤ} {u v : Fin n → ℤ}, TauCeti.IsPrimitive u → TauCeti.IsPrimitive v →
      0 < a → b ≠ 0 → a • u = b • v → u = v ∨ u = -v := fun {a b u v} hu hv ha hb hab ↦ by
    rcases lt_or_gt_of_ne hb with hb' | hb'
    · right; refine neg_eq_iff_eq_neg.mp (hu.neg.eq_of_pos_zsmul_eq hv ha (neg_pos.mpr hb') ?_)
      ext k; have hk := congrFun hab k
      simp only [Pi.smul_apply, Pi.neg_apply, zsmul_eq_mul, Int.cast_id] at hk ⊢; linarith
    · exact Or.inl (hu.eq_of_pos_zsmul_eq hv ha hb' hab)
  have hw_eq_or_neg : w₂ = w₁ ∨ w₂ = -w₁ := by
    rcases lt_or_gt_of_ne hk₀ with h1 | h1
    · refine step hw₂ hw₁ (neg_pos.mpr h1) (neg_ne_zero.mpr hk₀₂) (funext fun k ↦ ?_)
      have hk := congrFun hmul k; simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id] at hk ⊢
      linarith
    · exact step hw₂ hw₁ h1 hk₀₂ hmul
  obtain ⟨y₀, hy₀₁⟩ := hne₁; have hy₀₂ : y₀ ∈ primalHyperplaneFace V w₂ c₂ := hFeq ▸ hy₀₁
  rw [primalHyperplaneFace_def] at hy₀₁ hy₀₂
  rcases hw_eq_or_neg with rfl | rfl
  · have hc : c₁ = c₂ := by exact_mod_cast (by linarith [hy₀₁.2, hy₀₂.2] : (c₁ : ℝ) = (c₂ : ℝ))
    subst hc; rfl
  · exfalso; have e2 := hy₀₂.2; obtain ⟨x₀, hx₀P, hx₀pos⟩ := hx₁; have hbad := hge₂ x₀ hx₀P
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at e2 hbad
    linarith [hy₀₁.2]

/-- Finiteness of canonical primitive inward facet normals for any integer matrix `V`. -/
theorem finite_isCanonicalFacetNormal {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    {wc : (Fin n → ℤ) × ℤ | IsCanonicalFacetNormal V wc}.Finite := by
  classical
  let f : {wc : (Fin n → ℤ) × ℤ // IsCanonicalFacetNormal V wc} → (columnFinset V).powerset :=
    fun wc ↦
      ⟨(columnFinset V).filter (fun v ↦ stdIncl n v ∈ primalHyperplaneFace V wc.1.1 wc.1.2),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hfin : Finite {wc : (Fin n → ℤ) × ℤ // IsCanonicalFacetNormal V wc} :=
    Finite.of_injective f fun a b h ↦ isCanonicalFacetNormal_injective_face V a b (by
      ext v; simpa [f, Finset.mem_filter] using congrArg (fun S ↦ v ∈ S.1) h)
  exact Set.toFinite _

/-- The canonical finite set of primitive inward facet normal pairs `(w, c)` of `V`. -/
noncomputable def canonicalFacetNormals {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    Finset ((Fin n → ℤ) × ℤ) :=
  (finite_isCanonicalFacetNormal V).toFinset

/-- Membership characterization for `canonicalFacetNormals V`. -/
@[simp]
theorem mem_canonicalFacetNormals {n Nv : ℕ} {V : Matrix (Fin n) (Fin Nv) ℤ}
    {wc : (Fin n → ℤ) × ℤ} :
    wc ∈ canonicalFacetNormals V ↔ IsCanonicalFacetNormal V wc :=
  Set.Finite.mem_toFinset (finite_isCanonicalFacetNormal V)

/-- `canonicalFacetNormals` is invariant under column permutations of `V`. -/
theorem canonicalFacetNormals_submatrix_perm {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (π : Equiv.Perm (Fin Nv)) :
    canonicalFacetNormals (V.submatrix id π) = canonicalFacetNormals V := by
  have hcol : columnFinset (V.submatrix id π) = columnFinset V := by
    ext v; simp only [mem_columnFinset]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨π a, by ext i; simpa [columnVec_apply] using congrFun ha i⟩,
      fun ⟨a, ha⟩ ↦ ⟨π.symm a, by ext i; simpa [columnVec_apply] using congrFun ha i⟩⟩
  have hpoly : primalPolytopeOfMatrix (V.submatrix id π) = primalPolytopeOfMatrix V := by
    rw [primalPolytopeOfMatrix_def, primalPolytopeOfMatrix_def, hcol]
  ext wc
  simp only [mem_canonicalFacetNormals, isCanonicalFacetNormal_def, primalHyperplaneFace_def,
    hpoly]

/-- Contragredient `GL(n, ℤ)` action on `(w, c) : (Fin n → ℤ) × ℤ`: `w ↦ (G⁻¹)ᵀ w`, `c ↦ c`. -/
def dualFacetAction {n : ℕ} (G : GL (Fin n) ℤ) : ((Fin n → ℤ) × ℤ) ≃ ((Fin n → ℤ) × ℤ) where
  toFun wc := (G.inv.transpose.mulVec wc.1, wc.2)
  invFun wc := (G.val.transpose.mulVec wc.1, wc.2)
  left_inv wc := by ext1 <;> [simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]; rfl]
  right_inv wc := by ext1 <;> [simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]; rfl]

/-- Evaluation of `dualFacetAction G` on `(w, c)`. -/
@[simp]
theorem dualFacetAction_apply {n : ℕ} (G : GL (Fin n) ℤ) (wc : (Fin n → ℤ) × ℤ) :
    dualFacetAction G wc = (G.inv.transpose.mulVec wc.1, wc.2) := by rfl

private lemma dot_mulVec_invTranspose {n : ℕ} (G : GL (Fin n) ℤ) (w : Fin n → ℤ) (x : Fin n → ℝ) :
    (∑ k : Fin n, ((G.inv.transpose.mulVec w) k : ℝ) *
      ((G.val.map (Int.cast : ℤ → ℝ)).mulVec x) k) = ∑ k : Fin n, (w k : ℝ) * x k := by
  have h1 : ∀ l i : Fin n, (∑ k : Fin n, (G.inv l k : ℝ) * (G.val k i : ℝ)) =
      if l = i then 1 else 0 := fun l i ↦ by
    have h := congrFun (congrFun G.inv_val l) i
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [apply_ite Int.cast] using (by exact_mod_cast h :
      ((∑ k, G.inv l k * G.val k i : ℤ) : ℝ) = ((if l = i then (1 : ℤ) else 0 : ℤ) : ℝ))
  calc (∑ k, ((G.inv.transpose.mulVec w) k : ℝ) * ((G.val.map Int.cast).mulVec x) k)
      = ∑ k, ∑ l, ∑ i, (G.inv l k : ℝ) * (G.val k i : ℝ) * ((w l : ℝ) * x i) :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
            Int.cast_sum, Int.cast_mul]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ l, ∑ i, (∑ k, (G.inv l k : ℝ) * (G.val k i : ℝ)) * ((w l : ℝ) * x i) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ l, (w l : ℝ) * x l := Finset.sum_congr rfl fun l _ ↦ by
        simp_rw [h1 l]; rw [Finset.sum_eq_single l (fun i _ hli ↦ by simp [Ne.symm hli])
          (fun hl ↦ absurd (Finset.mem_univ l) hl)]; simp

private noncomputable def unitLinearEquivReal {n : ℕ} (G : GL (Fin n) ℤ) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  have hcast : ∀ A B : Matrix (Fin n) (Fin n) ℤ, A * B = 1 →
      A.map (Int.cast : ℤ → ℝ) * B.map Int.cast = 1 := fun A B hAB ↦ by
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
    have h := congrFun (congrFun hAB i) j; simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [apply_ite Int.cast] using (by exact_mod_cast h :
      ((∑ k, A i k * B k j : ℤ) : ℝ) = ((if i = j then (1 : ℤ) else 0 : ℤ) : ℝ))
  { toFun := (G.val.map Int.cast).mulVec, invFun := (G.inv.map Int.cast).mulVec,
    map_add' := Matrix.mulVec_add _, map_smul' := Matrix.mulVec_smul _,
    left_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, hcast _ _ G.inv_val, Matrix.one_mulVec],
    right_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, hcast _ _ G.val_inv, Matrix.one_mulVec] }

private lemma affineDim_linearEquiv_image {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (F : Set (Fin n → ℝ)) : affineDim (e '' F) = affineDim F := by
  rw [affineDim_def, affineDim_def]
  have hspan : vectorSpan ℝ (e '' F) = (vectorSpan ℝ F).map e.toLinearMap := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact Submodule.mem_map.mpr ⟨x - y, vsub_mem_vectorSpan ℝ hx hy, by simp⟩
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩; dsimp only
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, vsub_eq_sub, map_sub]
      exact vsub_mem_vectorSpan ℝ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rw [hspan]; exact (e.submoduleMap (vectorSpan ℝ F)).finrank_eq.symm

/-- Equivariance of `canonicalFacetNormals` under left `GL(n, ℤ)` multiplication. -/
theorem canonicalFacetNormals_unit_mul {n Nv : ℕ} (G : GL (Fin n) ℤ)
    (V : Matrix (Fin n) (Fin Nv) ℤ) :
    canonicalFacetNormals (G.val * V) =
      (canonicalFacetNormals V).map (dualFacetAction G).toEmbedding := by
  let e := unitLinearEquivReal G
  have hcol : columnFinset (G.val * V) = (columnFinset V).image (G.val.mulVec ·) := by
    ext u; simp only [mem_columnFinset, Finset.mem_image]; constructor
    · rintro ⟨a, ha⟩; refine ⟨columnVec V a, ⟨a, rfl⟩, ?_⟩
      ext i; rw [← ha]; simp [columnVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · rintro ⟨v, ⟨a, ha⟩, hv⟩; refine ⟨a, ?_⟩
      ext i; rw [← hv, ← ha]; simp [columnVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hpoly : primalPolytopeOfMatrix (G.val * V) = e '' primalPolytopeOfMatrix V := by
    rw [primalPolytopeOfMatrix_def, primalPolytopeOfMatrix_def, latticePolytope_def,
      latticePolytope_def]
    change _ = e.toLinearMap '' convexHull ℝ (stdIncl n '' ↑(columnFinset V))
    rw [e.toLinearMap.image_convexHull, hcol, Finset.coe_image, Set.image_image, Set.image_image]
    congr 1; exact Set.image_congr fun v _ ↦ by
      ext i; simp [e, unitLinearEquivReal, stdIncl_apply, Matrix.mulVec, dotProduct]
  have hdot : ∀ (w : Fin n → ℤ) (x : Fin n → ℝ),
      (∑ k, ((G.inv.transpose.mulVec w) k : ℝ) * (e x) k) = ∑ k, (w k : ℝ) * x k :=
    fun w x ↦ dot_mulVec_invTranspose G w x
  have hface : ∀ wc : (Fin n → ℤ) × ℤ,
      primalHyperplaneFace (G.val * V) (G.inv.transpose.mulVec wc.1) wc.2 =
        e '' primalHyperplaneFace V wc.1 wc.2 := fun wc ↦ by
    ext y; simp only [primalHyperplaneFace_def, mem_ofPred_eq, mem_image, hpoly]
    constructor
    · rintro ⟨⟨x, hxP, rfl⟩, h0⟩; exact ⟨x, ⟨hxP, by rw [← hdot wc.1 x]; exact h0⟩, rfl⟩
    · rintro ⟨x, ⟨hxP, h0⟩, rfl⟩; exact ⟨⟨x, hxP, rfl⟩, by rw [hdot wc.1 x]; exact h0⟩
  let φG : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := G.inv.transpose.mulVec, invFun := G.val.transpose.mulVec,
      map_add' := Matrix.mulVec_add _, map_smul' := Matrix.mulVec_smul _,
      left_inv := fun w ↦ by simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul],
      right_inv := fun w ↦ by simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul] }
  have hisCanon : ∀ wc : (Fin n → ℤ) × ℤ,
      IsCanonicalFacetNormal (G.val * V) (dualFacetAction G wc) ↔
        IsCanonicalFacetNormal V wc := by
    intro wc; simp only [isCanonicalFacetNormal_def, dualFacetAction_apply, hpoly, mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [show TauCeti.IsPrimitive (G.inv.transpose.mulVec wc.1) ↔ TauCeti.IsPrimitive wc.1 from
        LinearEquiv.isPrimitive_iff φG,
      forall₂_congr (fun x _ ↦ by rw [hdot wc.1 x]),
      show (primalHyperplaneFace (G.val * V) (G.inv.transpose.mulVec wc.1) wc.2).Nonempty ↔
          (primalHyperplaneFace V wc.1 wc.2).Nonempty from by rw [hface wc, Set.image_nonempty],
      show affineDim (primalHyperplaneFace (G.val * V) (G.inv.transpose.mulVec wc.1) wc.2) + 1 =
          n ↔ affineDim (primalHyperplaneFace V wc.1 wc.2) + 1 = n from by
        rw [hface wc, affineDim_linearEquiv_image e]]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨fun ⟨_, ⟨x, hxP, rfl⟩, hlt⟩ ↦ ⟨x, hxP, by rwa [← hdot wc.1 x]⟩,
        fun ⟨x, hxP, hlt⟩ ↦ ⟨e x, ⟨x, hxP, rfl⟩, by rwa [hdot wc.1 x]⟩⟩
  ext wc'; simp only [mem_canonicalFacetNormals, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h ↦ ⟨(dualFacetAction G).symm wc', (hisCanon _).mp (by simpa using h), by simp⟩,
    fun ⟨wc, hwc, heq⟩ ↦ heq ▸ (hisCanon wc).mpr hwc⟩

/-- Canonical indexing of `canonicalFacetNormals V`. -/
noncomputable def canonicalFacetList {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    Fin (canonicalFacetNormals V).card → (Fin n → ℤ) × ℤ :=
  fun i ↦ ((canonicalFacetNormals V).equivFin.symm i).1

/-- Definitional unfolding of `canonicalFacetList`. -/
theorem canonicalFacetList_def {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    canonicalFacetList V = fun i ↦ ((canonicalFacetNormals V).equivFin.symm i).1 := by rfl

/-- Evaluation of `canonicalFacetList` at index `i`. -/
@[simp]
theorem canonicalFacetList_apply {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (i : Fin (canonicalFacetNormals V).card) :
    canonicalFacetList V i = ((canonicalFacetNormals V).equivFin.symm i).1 := by rfl

/-- Canonical pairing matrix associated with `canonicalFacetNormals V`. -/
noncomputable def canonicalPairingMatrix {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    Matrix (Fin (canonicalFacetNormals V).card) (Fin Nv) ℤ :=
  pairingMatrix (canonicalFacetList V) V

/-- Definitional unfolding of `canonicalPairingMatrix`. -/
theorem canonicalPairingMatrix_def {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    canonicalPairingMatrix V = pairingMatrix (canonicalFacetList V) V := by rfl

/-- Candidate normal-form matrices generated over all lexicographically maximal `(τ, σ_lex)`
pairs for an explicit facet family `W`. -/
noncomputable def normalFormCandidatesOf {Nf Nv n : ℕ}
    (W : Fin Nf → (Fin n → ℤ) × ℤ) (V : Matrix (Fin n) (Fin Nv) ℤ) :
    Finset (Matrix (Fin n) (Fin Nv) ℤ) := by
  classical
  let PM := pairingMatrix W V
  exact ((Finset.univ : Finset (Equiv.Perm (Fin Nf) × Equiv.Perm (Fin Nv))).filter
    (fun p ↦ IsLexMaxPairing PM p.1 p.2)).image
    (fun p ↦
      (V.submatrix id ⇑(p.2 * step3SortPerm (PM.submatrix p.1 p.2))).rowHermiteNormalForm)

/-- Definitional unfolding of `normalFormCandidatesOf`. -/
theorem normalFormCandidatesOf_def {Nf Nv n : ℕ}
    (W : Fin Nf → (Fin n → ℤ) × ℤ) (V : Matrix (Fin n) (Fin Nv) ℤ) :
    normalFormCandidatesOf W V = by
      classical
      let PM := pairingMatrix W V
      exact ((Finset.univ : Finset (Equiv.Perm (Fin Nf) × Equiv.Perm (Fin Nv))).filter
        (fun p ↦ IsLexMaxPairing PM p.1 p.2)).image
        (fun p ↦
          (V.submatrix id
            ⇑(p.2 * step3SortPerm (PM.submatrix p.1 p.2))).rowHermiteNormalForm) := by
  rfl

/-- Membership characterization for `normalFormCandidatesOf W V`. -/
theorem mem_normalFormCandidatesOf {Nf Nv n : ℕ} {W : Fin Nf → (Fin n → ℤ) × ℤ}
    {V : Matrix (Fin n) (Fin Nv) ℤ} {H : Matrix (Fin n) (Fin Nv) ℤ} :
    H ∈ normalFormCandidatesOf W V ↔
      ∃ (τ : Equiv.Perm (Fin Nf)) (σ : Equiv.Perm (Fin Nv)),
        IsLexMaxPairing (pairingMatrix W V) τ σ ∧
          (V.submatrix id
            ⇑(σ * step3SortPerm ((pairingMatrix W V).submatrix τ σ))).rowHermiteNormalForm =
              H := by
  classical
  rw [normalFormCandidatesOf_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

/-- Set of candidate row Hermite normal forms over all maximizing `(τ, σ_lex)` on `V`. -/
noncomputable def normalFormCandidates {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    Finset (Matrix (Fin n) (Fin Nv) ℤ) :=
  normalFormCandidatesOf (canonicalFacetList V) V

/-- Definitional unfolding of `normalFormCandidates`. -/
theorem normalFormCandidates_def {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    normalFormCandidates V = normalFormCandidatesOf (canonicalFacetList V) V := by rfl

/-- The canonical normal form of `V` (Grinis–Kasprzyk repair): lexicographic minimum of
`normalFormCandidates V`. -/
noncomputable def canonicalNormalForm {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    Matrix (Fin n) (Fin Nv) ℤ :=
  matLexMin (normalFormCandidates V)

/-- Definitional unfolding of `canonicalNormalForm`. -/
theorem canonicalNormalForm_def {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    canonicalNormalForm V = matLexMin (normalFormCandidates V) := by rfl

private lemma pairingMatrix_dualFacetAction_unit_mul {Nf Nv n : ℕ}
    (W : Fin Nf → (Fin n → ℤ) × ℤ) (G : GL (Fin n) ℤ) (V : Matrix (Fin n) (Fin Nv) ℤ) :
    pairingMatrix (fun i ↦ dualFacetAction G (W i)) (G.val * V) = pairingMatrix W V := by
  ext i j; simp only [pairingMatrix_apply, dualFacetAction_apply]; congr 1
  have hdot := dot_mulVec_invTranspose G (W i).1 (stdIncl n (columnVec V j))
  have hlhs : ∀ k, ((G.val.map (Int.cast : ℤ → ℝ)).mulVec (stdIncl n (columnVec V j))) k =
      (((G.val * V) k j : ℤ) : ℝ) := fun k ↦ by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, stdIncl_apply, columnVec_apply]
  simp_rw [hlhs, stdIncl_apply, columnVec_apply] at hdot; exact_mod_cast hdot

private lemma normalFormCandidatesOf_eq_of_equiv {Nf₁ Nf₂ Nv n : ℕ}
    {W₁ : Fin Nf₁ → (Fin n → ℤ) × ℤ} {W₂ : Fin Nf₂ → (Fin n → ℤ) × ℤ}
    {V₁ V₂ : Matrix (Fin n) (Fin Nv) ℤ}
    (e : Fin Nf₂ ≃ Fin Nf₁) (G : GL (Fin n) ℤ) (π : Equiv.Perm (Fin Nv))
    (hV : G.val * V₁ = V₂.submatrix id π)
    (hW : ∀ i : Fin Nf₂, W₂ i = dualFacetAction G (W₁ (e i))) :
    normalFormCandidatesOf W₂ V₂ = normalFormCandidatesOf W₁ V₁ := by
  classical
  have hcard : Nf₂ = Nf₁ := by simpa using Fintype.card_congr e
  subst hcard; let τG : Equiv.Perm (Fin Nf₂) := e
  let PM₁ := pairingMatrix W₁ V₁; let PM₂ := pairingMatrix W₂ V₂
  have hPM : PM₂ = (PM₁.submatrix τG id).submatrix id ⇑π⁻¹ := by
    have hV₂ : V₂ = (G.val * V₁).submatrix id ⇑π⁻¹ := by rw [hV]; ext i j; simp
    dsimp only [PM₂]; rw [hV₂, show W₂ = fun i ↦ dualFacetAction G (W₁ (τG i)) from funext hW]
    ext i j; simpa [PM₁, pairingMatrix_apply, Matrix.submatrix_apply] using congrFun (congrFun
      (pairingMatrix_dualFacetAction_unit_mul (fun k ↦ W₁ (τG k)) G V₁) i) (π⁻¹ j)
  have hsub_eq : ∀ (τ : Equiv.Perm (Fin Nf₂)) (σ : Equiv.Perm (Fin Nv)),
      PM₂.submatrix τ σ = PM₁.submatrix (τG * τ) (π⁻¹ * σ) := fun τ σ ↦ by rw [hPM]; ext i j; simp
  have hmax_iff : ∀ τ σ, IsLexMaxPairing PM₂ τ σ ↔ IsLexMaxPairing PM₁ (τG * τ) (π⁻¹ * σ) :=
    fun τ σ ↦ by
      rw [isLexMaxPairing_def, isLexMaxPairing_def]
      exact ⟨fun h τ' σ' ↦ by
          have h' := h (τG⁻¹ * τ') (π * σ')
          rw [hsub_eq, hsub_eq] at h'; simpa [mul_assoc] using h',
        fun h τ' σ' ↦ by rw [hsub_eq, hsub_eq]; exact h (τG * τ') (π⁻¹ * σ')⟩
  have hV₂_hnf : ∀ σ : Equiv.Perm (Fin Nv),
      (V₂.submatrix id ⇑σ).rowHermiteNormalForm =
        (V₁.submatrix id ⇑(π⁻¹ * σ)).rowHermiteNormalForm := fun σ ↦ by
    have hmul : G.val * (V₁.submatrix id ⇑(π⁻¹ * σ)) = V₂.submatrix id ⇑σ := by
      ext i j; simpa [Matrix.mul_apply, Equiv.Perm.mul_apply] using
        congrFun (congrFun hV i) (π⁻¹ (σ j))
    exact (Matrix.rowHermiteNormalForm_eq_of_unit_mul hmul).symm
  ext H
  simp only [mem_normalFormCandidatesOf]
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, σ, hmax, rfl⟩
    refine ⟨τG * τ, π⁻¹ * σ, (hmax_iff τ σ).mp hmax, ?_⟩
    rw [show (π⁻¹ * σ) * step3SortPerm (PM₁.submatrix (τG * τ) (π⁻¹ * σ)) =
        π⁻¹ * (σ * step3SortPerm (PM₂.submatrix τ σ)) from by rw [← hsub_eq τ σ, mul_assoc],
      ← hV₂_hnf]
  · rintro ⟨τ', σ', hmax, rfl⟩
    refine ⟨τG⁻¹ * τ', π * σ', (hmax_iff _ _).mpr (by simpa [mul_assoc] using hmax), ?_⟩
    rw [show (π * σ') * step3SortPerm (PM₂.submatrix (τG⁻¹ * τ') (π * σ')) =
        π * (σ' * step3SortPerm (PM₁.submatrix τ' σ')) from by rw [hsub_eq]; simp [mul_assoc],
      hV₂_hnf, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The candidate set `normalFormCandidates V` is always nonempty. -/
theorem normalFormCandidates_nonempty {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    (normalFormCandidates V).Nonempty := by
  classical
  obtain ⟨τ, σ, hmax⟩ := exists_isLexMaxPairing (canonicalPairingMatrix V)
  rw [normalFormCandidates_def]
  exact ⟨_, mem_normalFormCandidatesOf.mpr
    ⟨τ, σ, by simpa [canonicalPairingMatrix_def] using hmax, rfl⟩⟩

/-- **HNF Property**: `canonicalNormalForm V` is always in row-style Hermite normal form. -/
theorem canonicalNormalForm_isRowHermiteNormalForm {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    (canonicalNormalForm V).IsRowHNF := by
  classical
  have hmem := matLexMin_mem (normalFormCandidates_nonempty V)
  rw [normalFormCandidates_def, mem_normalFormCandidatesOf] at hmem
  obtain ⟨_, _, -, hp⟩ := hmem
  rw [canonicalNormalForm_def, normalFormCandidates_def, ← hp]
  exact Matrix.isRowHermiteNormalForm_rowHermiteNormalForm _

/-- **Left `GL(n, ℤ)` Invariance**: `canonicalNormalForm (G.val * V) = canonicalNormalForm V`. -/
theorem canonicalNormalForm_invariant_unit_mul {n Nv : ℕ} (G : GL (Fin n) ℤ)
    (V : Matrix (Fin n) (Fin Nv) ℤ) :
    canonicalNormalForm (G.val * V) = canonicalNormalForm V := by
  have hS := canonicalFacetNormals_unit_mul G V
  let eS : canonicalFacetNormals (G.val * V) ≃ canonicalFacetNormals V :=
    { toFun := fun x ↦ ⟨(dualFacetAction G).symm x.1, by
        let v := x.1; have hv : v ∈ canonicalFacetNormals (G.val * V) := x.2
        rw [hS, Finset.mem_map] at hv; obtain ⟨y, hy, hyx⟩ := hv
        dsimp only [Equiv.coe_toEmbedding] at hyx
        rwa [show x.1 = v from rfl, ← hyx, Equiv.symm_apply_apply]⟩,
      invFun := fun y ↦ ⟨dualFacetAction G y.1, hS ▸ Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩,
      left_inv := fun _ ↦ Subtype.ext ((dualFacetAction G).apply_symm_apply _),
      right_inv := fun _ ↦ Subtype.ext ((dualFacetAction G).symm_apply_apply _) }
  let e := (canonicalFacetNormals (G.val * V)).equivFin.symm.trans
    (eS.trans (canonicalFacetNormals V).equivFin)
  rw [canonicalNormalForm_def, canonicalNormalForm_def, normalFormCandidates_def,
    normalFormCandidates_def]
  exact congrArg matLexMin (normalFormCandidatesOf_eq_of_equiv e G 1 (by simp)
    (fun i ↦ by simp [e, eS]))

/-- **Column-Permutation Invariance**:
`canonicalNormalForm (V.submatrix id π) = canonicalNormalForm V`. -/
theorem canonicalNormalForm_invariant_perm {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (π : Equiv.Perm (Fin Nv)) :
    canonicalNormalForm (V.submatrix id π) = canonicalNormalForm V := by
  have hS := canonicalFacetNormals_submatrix_perm V π
  let eS : canonicalFacetNormals (V.submatrix id π) ≃ canonicalFacetNormals V :=
    ⟨fun x ↦ ⟨x.1, hS ▸ x.2⟩, fun y ↦ ⟨y.1, hS.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e := (canonicalFacetNormals (V.submatrix id π)).equivFin.symm.trans
    (eS.trans (canonicalFacetNormals V).equivFin)
  have hV : (1 : GL (Fin n) ℤ).val * V = (V.submatrix id π).submatrix id ⇑π⁻¹ := by ext i j; simp
  rw [canonicalNormalForm_def, canonicalNormalForm_def, normalFormCandidates_def,
    normalFormCandidates_def]
  exact congrArg matLexMin (normalFormCandidatesOf_eq_of_equiv e 1 π⁻¹ hV
    (fun i ↦ by simp [e, eS]))

/-- **Completeness and Soundness of Canonical Normal Form**:
`canonicalNormalForm V₁ = canonicalNormalForm V₂ ↔ MatrixEquiv V₁ V₂`. -/
theorem canonicalNormalForm_eq_iff_matrixEquiv {n Nv : ℕ} (V₁ V₂ : Matrix (Fin n) (Fin Nv) ℤ) :
    canonicalNormalForm V₁ = canonicalNormalForm V₂ ↔ MatrixEquiv V₁ V₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · classical
    have hmem₁ := matLexMin_mem (normalFormCandidates_nonempty V₁)
    have hmem₂ := matLexMin_mem (normalFormCandidates_nonempty V₂)
    rw [normalFormCandidates_def, mem_normalFormCandidatesOf] at hmem₁ hmem₂
    obtain ⟨τ₁, σ₁, -, h₁⟩ := hmem₁
    obtain ⟨τ₂, σ₂, -, h₂⟩ := hmem₂
    let π₁ := σ₁ * step3SortPerm ((canonicalPairingMatrix V₁).submatrix τ₁ σ₁)
    let π₂ := σ₂ * step3SortPerm ((canonicalPairingMatrix V₂).submatrix τ₂ σ₂)
    have hhnf : (V₁.submatrix id ⇑π₁).rowHermiteNormalForm =
        (V₂.submatrix id ⇑π₂).rowHermiteNormalForm := by
      have h' := h
      rw [canonicalNormalForm_def, canonicalNormalForm_def] at h'
      dsimp only [π₁, π₂]
      rw [canonicalPairingMatrix_def, canonicalPairingMatrix_def]
      exact h₁.trans (h'.trans h₂.symm)
    obtain ⟨U, hU⟩ := Matrix.rowHermiteNormalForm_eq_iff_exists_unit_mul.mp hhnf
    refine (matrixEquiv_def V₁ V₂).mpr ⟨U, π₂ * π₁⁻¹, ?_⟩
    ext i j; simpa [Matrix.mul_apply, Equiv.Perm.mul_apply, π₁, π₂] using
      congrFun (congrFun hU i) (π₁⁻¹ j)
  · obtain ⟨G, π, hG⟩ := (matrixEquiv_def V₁ V₂).mp h
    rw [← canonicalNormalForm_invariant_unit_mul G V₁, hG, canonicalNormalForm_invariant_perm]

end CanonicalNormalForm

end Papers.arxiv_2306_06159

end
