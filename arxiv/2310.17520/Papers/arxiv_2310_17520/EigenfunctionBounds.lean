

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbo Li, Shiping Liu, "On the nontrivial
   extremal eigenvalues of graphs", arXiv:2310.17520v2, https://arxiv.org/abs/2310.17520v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger

/-!
# Eigenfunction Bounds and Nontrivial Extremal Eigenvalues of Finite Graphs

This module formalizes Sections 1–3 of Wenbo Li and Shiping Liu, *On the nontrivial extremal
eigenvalues of graphs* (`arXiv:2310.17520`), establishing quantitative eigenfunction bounds for
the random-walk normalized adjacency matrix `SimpleGraph.normWalkMatrix` (`D⁻¹ A`), the lower
bound on `1 + μ_{n-1}` in terms of `1 - μ₂` and the normalized Cheeger constant
`SimpleGraph.cheegerConstant`, its single-quantity corollaries for all finite graphs on at least
two vertices, compiling disproofs for the three degeneracies in Sections 1–3, and concrete
non-vacuity witnesses on `K₂`, `K₃`, and `C₅`.

## Main declarations

- **Preliminaries (edge-energy identities, `ℓ¹` median-coarea bound, Cheeger inequality, and
  sharpness disproofs)**:
  - `SimpleGraph.degInner_one_sub_normWalkMatrix`, `SimpleGraph.degInner_one_add_normWalkMatrix`
  - `SimpleGraph.sum_edgeFinset_abs_sub_div_ge_half_cheegerConstant`,
    `SimpleGraph.half_cheegerConstant_mul_sum_abs_le_sum_edgeFinset_abs_sub`,
    `SimpleGraph.not_forall_sum_edgeFinset_abs_sub_div_ge_half_cheegerConstant`
  - `SimpleGraph.cheegerConstant_two_sided_normAdjEigenvalue_one`,
    `SimpleGraph.not_forall_half_cheegerConstant_sq_le_one_sub_normAdjEigenvalue_one`,
    `SimpleGraph.singleton_normSymmAdjMatrix_charpoly_natDegree`
- **Eigenfunction `ℓ¹`-energy and `ℓ²`-projection bounds**:
  - `SimpleGraph.normWalkMatrix_eigenvalue_mem_Icc`, `SimpleGraph.two_le_card_of_degNorm_eq_one`
  - `SimpleGraph.sum_edgeFinset_abs_mul_sub_le`
  - `SimpleGraph.Connected.degNorm_abs_proj_sq_le_and_degInner_sq_ge`,
    `SimpleGraph.Connected.degNorm_abs_sub_degConstVec_sq_le`
  - `SimpleGraph.Connected.radicands_nonneg_of_one_add_le`,
    `SimpleGraph.Connected.sqrt_sub_mul_sqrt_le_degInner_abs`
- **Penultimate normalized adjacency eigenvalue bounds and witnesses**:
  - `SimpleGraph.Connected.one_add_normAdjEigenvalue_penultimate_ge`,
    `SimpleGraph.singleton_connected_cheegerConstant_denom_eq_zero`
  - `SimpleGraph.two_mul_sqrt_gap_sq_le_one_add_normAdjEigenvalue_penultimate`,
    `SimpleGraph.sqrt_three_sub_one_sq_div_eight_mul_cheegerConstant_sq_le`
  - `SimpleGraph.penultimate_bound_top_fin_two_witness`,
    `SimpleGraph.penultimate_bound_top_fin_three_witness`,
    `SimpleGraph.penultimate_bound_cycleGraph_five_witness`

## Source correspondence

Corresponds to `main.tex` (Sections 1–3, lines 37–282):
- Lemma 1 (`\label{1}`, lines 110–120): `degInner_one_sub_normWalkMatrix`,
  `degInner_one_add_normWalkMatrix`.
- Proposition 1 (`\label{4}`, lines 144–151): `sum_edgeFinset_abs_sub_div_ge_half_cheegerConstant`,
  `half_cheegerConstant_mul_sum_abs_le_sum_edgeFinset_abs_sub`,
  `not_forall_sum_edgeFinset_abs_sub_div_ge_half_cheegerConstant`.
- Cheeger inequality (`\label{18}`, lines 153–158):
  `cheegerConstant_two_sided_normAdjEigenvalue_one`,
  `not_forall_half_cheegerConstant_sq_le_one_sub_normAdjEigenvalue_one`,
  `singleton_normSymmAdjMatrix_charpoly_natDegree`.
- Lemma 2 (`\label{17}`, lines 171–189): `normWalkMatrix_eigenvalue_mem_Icc`,
  `sum_edgeFinset_abs_mul_sub_le`.
- Lemma 3 (`\label{3}`, lines 195–221): `two_le_card_of_degNorm_eq_one`,
  `Connected.degNorm_abs_proj_sq_le_and_degInner_sq_ge`,
  `Connected.degNorm_abs_sub_degConstVec_sq_le`.
- Lemma 4 (`\label{5}`, lines 223–240): `Connected.radicands_nonneg_of_one_add_le`,
  `Connected.sqrt_sub_mul_sqrt_le_degInner_abs`.
- Theorem 1 (`\label{25}`, lines 40–46 & 242–265):
  `Connected.one_add_normAdjEigenvalue_penultimate_ge`,
  `singleton_connected_cheegerConstant_denom_eq_zero`.
- Corollary 2 (`\label{15}`, lines 269–278):
  `two_mul_sqrt_gap_sq_le_one_add_normAdjEigenvalue_penultimate`,
  `sqrt_three_sub_one_sq_div_eight_mul_cheegerConstant_sq_le`.

## Formalization notes

1. **Proposition 1 (`main.tex` lines 144–151)** omits positive vertex degrees: on `K₂ ⊔ K₁`
   (`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))`), the indicator `f` of the isolated
   vertex is nonzero and satisfies `∑ u, f u * d_u = 0`, yet both numerator and denominator vanish
   while `h(G) = 1` (`not_forall_sum_edgeFinset_abs_sub_div_ge_half_cheegerConstant`). Repaired in
   quotient form via `(hdeg : ∀ v, 0 < G.degree v)` and proved unconditionally in cleared
   multiplicative form (`half_cheegerConstant_mul_sum_abs_le_sum_edgeFinset_abs_sub`).
2. **Cheeger inequality (`main.tex` lines 153–158)** omits `2 ≤ |V|` (`μ₂` does not exist on a
   1-vertex graph; `singleton_normSymmAdjMatrix_charpoly_natDegree`) and omits positive degrees in
   the lower bound (`K₂ ⊔ K₁` has `|V| = 3`, `h = 1`, `μ₂ = 1`, so `1 - μ₂ = 0 < 1 / 2 = h² / 2`;
   `not_forall_half_cheegerConstant_sq_le_one_sub_normAdjEigenvalue_one`). Repaired via
   `(hcard : 2 ≤ Fintype.card V)` and `(hdeg : ∀ v, 0 < G.degree v)`.
3. **Theorem 1 (`main.tex` lines 40–46)** omits `2 ≤ |V|`: the 1-vertex graph
   `⊥ : SimpleGraph (Fin 1)` is connected, has only one eigenvalue, and has `2 * h² = 0` in the
   denominator (`singleton_connected_cheegerConstant_denom_eq_zero`). Repaired sharply via
   `(hcard : 2 ≤ Fintype.card V)` (verified on `K₂` in `penultimate_bound_top_fin_two_witness`).
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Polynomial

namespace Papers.arxiv_2310_17520

open SimpleGraph

/-! ### 1. Preliminaries: Edge-Energy Identities, `ℓ¹` Coarea, and Cheeger Bounds -/

section Preliminaries

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The squared edge-difference energy of `f : V → ℝ` equals `⟨f, (I - D⁻¹ A) f⟩_G`. -/
theorem degInner_one_sub_normWalkMatrix (f : V → ℝ) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun _ _ ↦ by ring⟩ e =
      G.degInner f ((1 - G.normWalkMatrix) *ᵥ f) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, G.degInner_sub_normWalkMatrix]

/-- The squared edge-sum energy of `f : V → ℝ` equals `⟨f, (I + D⁻¹ A) f⟩_G`. -/
theorem degInner_one_add_normWalkMatrix (f : V → ℝ) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u + f v) ^ 2, fun _ _ ↦ by ring⟩ e =
      G.degInner f ((1 + G.normWalkMatrix) *ᵥ f) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, G.degInner_add_normWalkMatrix]

omit [DecidableEq V] in
private lemma degInner_one_eq_sum_mul_degree (f : V → ℝ) :
    G.degInner f 1 = ∑ u : V, f u * (G.degree u : ℝ) := by
  rw [G.degInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.one_apply, mul_one]

/-- Unconditional cleared-denominator `ℓ¹` Cheeger inequality: for any finite graph `G` and any
`f : V → ℝ` satisfying `∑ u, f u * deg_G(u) = 0`,
`(1 / 2) * h(G) * ∑ u, |f u| * deg_G(u) ≤ ∑_{{u,v} ∈ E} |f u - f v|`. -/
theorem half_cheegerConstant_mul_sum_abs_le_sum_edgeFinset_abs_sub {f : V → ℝ}
    (hf_sum : ∑ u : V, f u * (G.degree u : ℝ) = 0) :
    (1 / 2 : ℝ) * G.cheegerConstant * (∑ u : V, |f u| * (G.degree u : ℝ)) ≤
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e := by
  have hf1 : G.degInner f 1 = 0 := (degInner_one_eq_sum_mul_degree G f).trans hf_sum
  rw [← degInner_one_eq_sum_mul_degree G, show (1 / 2 : ℝ) * G.cheegerConstant =
    G.cheegerConstant / 2 by ring]
  exact G.cheegerConstant_mul_degInner_le_two_mul_sum_edgeFinset_abs_sub hf1

/-- Quotient `ℓ¹` Cheeger inequality: on a finite graph without isolated vertices, every nonzero
`f : V → ℝ` with `∑ u, f u * deg_G(u) = 0` satisfies
`(1 / 2) * h(G) ≤ (∑_{{u,v} ∈ E} |f u - f v|) / (∑ u, |f u| * deg_G(u))`. -/
theorem sum_edgeFinset_abs_sub_div_ge_half_cheegerConstant (hdeg : ∀ v : V, 0 < G.degree v)
    {f : V → ℝ} (hf_ne : f ≠ 0) (hf_sum : ∑ u : V, f u * (G.degree u : ℝ) = 0) :
    (1 / 2 : ℝ) * G.cheegerConstant ≤
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e) /
        (∑ u : V, |f u| * (G.degree u : ℝ)) := by
  rw [← degInner_one_eq_sum_mul_degree G]
  exact G.cheegerConstant_div_two_le_sum_edgeFinset_abs_sub_div hdeg hf_ne
    ((degInner_one_eq_sum_mul_degree G f).trans hf_sum)

/-- Two-sided normalized Cheeger inequality on finite graphs with `2 ≤ Fintype.card V` and
positive vertex degrees: `(1 / 2) * h(G)^2 ≤ 1 - μ₂ ≤ 2 * h(G)`. -/
theorem cheegerConstant_two_sided_normAdjEigenvalue_one (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (1 / 2 : ℝ) * G.cheegerConstant ^ 2 ≤ 1 - G.normAdjEigenvalue ⟨1, hcard⟩ ∧
      1 - G.normAdjEigenvalue ⟨1, hcard⟩ ≤ 2 * G.cheegerConstant :=
  ⟨by linarith [G.cheegerConstant_sq_div_two_le hcard hdeg],
    G.one_sub_normAdjEigenvalue_one_le_two_mul_cheegerConstant hcard⟩

end Preliminaries

section PreliminariesDisproofs

/-- Counterexample on `K₂ ⊔ K₁` showing that the quotient `ℓ¹` Cheeger inequality fails without
positive vertex degrees: the indicator of the isolated vertex is nonzero and degree-mean-zero,
yet the quotient vanishes while `(1 / 2) * h(G) = 1 / 2`. -/
theorem not_forall_sum_edgeFinset_abs_sub_div_ge_half_cheegerConstant
    [DecidableRel (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).Adj)] :
    let G : SimpleGraph (Fin 2 ⊕ Fin 1) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))
    ∃ f : Fin 2 ⊕ Fin 1 → ℝ,
      f ≠ 0 ∧ (∑ u : Fin 2 ⊕ Fin 1, f u * (G.degree u : ℝ) = 0) ∧
        ¬ ((1 / 2 : ℝ) * G.cheegerConstant ≤
          (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e) /
            (∑ u : Fin 2 ⊕ Fin 1, |f u| * (G.degree u : ℝ))) := by
  let G : SimpleGraph (Fin 2 ⊕ Fin 1) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))
  let f : Fin 2 ⊕ Fin 1 → ℝ := fun x ↦ match x with | .inl _ => 0 | .inr _ => 1
  have hspec := @normAdjEigenvalue_k2_disjoint_k1 ‹_›
  have hcheeg := @cheegerConstant_k2_disjoint_k1 ‹_›
  have hdeg_eq : ∀ u : Fin 2 ⊕ Fin 1, @SimpleGraph.degree _ G u (Subtype.fintype _) = G.degree u :=
    fun u ↦ congrArg (@SimpleGraph.degree _ G u) (Subsingleton.elim _ _)
  have hf_sum : ∑ u : Fin 2 ⊕ Fin 1, f u * (G.degree u : ℝ) = 0 := by
    have hf1 : G.degInner f 1 = 0 := hspec.2.2.1
    rw [G.degInner_def] at hf1
    exact (Finset.sum_congr rfl fun u _ ↦ by simp [hdeg_eq u]).symm.trans hf1
  have habs : G.degInner (fun u ↦ |f u|) 1 = ∑ u : Fin 2 ⊕ Fin 1, |f u| * (G.degree u : ℝ) := by
    rw [G.degInner_def]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [hdeg_eq u]
  refine ⟨f, hspec.2.2.2.2, hf_sum, ?_⟩
  rw [← habs]
  have hlt :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e) /
        G.degInner (fun u ↦ |f u|) 1 < G.cheegerConstant / 2 := hcheeg.2.2.1
  linarith

/-- Counterexample on `K₂ ⊔ K₁` (`|V| = 3 ≥ 2`) showing that the lower Cheeger inequality
`(1 / 2) * h(G)^2 ≤ 1 - μ₂` fails when `G` has an isolated vertex (`h(G) = 1`, `μ₂ = 1`). -/
theorem not_forall_half_cheegerConstant_sq_le_one_sub_normAdjEigenvalue_one
    [DecidableRel (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).Adj)] :
    let G : SimpleGraph (Fin 2 ⊕ Fin 1) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))
    ¬ ((1 / 2 : ℝ) * G.cheegerConstant ^ 2 ≤ 1 - G.normAdjEigenvalue ⟨1, by simp⟩) := by
  linarith [(@cheegerConstant_k2_disjoint_k1 ‹_›).2.2.2]

/-- On the single-vertex graph `⊥ : SimpleGraph (Fin 1)`, `|V| = 1 < 2` and both
`normSymmAdjMatrix` and `normWalkMatrix` have characteristic polynomials of degree `1`, so no
second eigenvalue `μ₂` exists. -/
theorem singleton_normSymmAdjMatrix_charpoly_natDegree :
    Fintype.card (Fin 1) < 2 ∧
      (⊥ : SimpleGraph (Fin 1)).normSymmAdjMatrix.charpoly.natDegree = 1 ∧
      (⊥ : SimpleGraph (Fin 1)).normWalkMatrix.charpoly.natDegree = 1 :=
  ⟨by simp, by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin],
    by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]⟩

end PreliminariesDisproofs

/-! ### 2. Eigenfunction `ℓ¹`-Energy and `ℓ²`-Projection Bounds -/

section WalkEigenfunctionBasics

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every eigenvalue `μ` of `G.normWalkMatrix` with a nonzero eigenfunction `f` lies in `[-1, 1]`,
valid unconditionally even when `G` contains isolated vertices. -/
theorem normWalkMatrix_eigenvalue_mem_Icc {f : V → ℝ} (hf_ne : f ≠ 0) {μ : ℝ}
    (hf : G.normWalkMatrix *ᵥ f = μ • f) : -1 ≤ μ ∧ μ ≤ 1 := by
  rcases (G.degInner_self_nonneg f).eq_or_lt with h0 | hpos
  · obtain ⟨w, hw⟩ := Function.ne_iff.mp hf_ne
    have hdeg0 : G.degree w = 0 :=
      by_contra fun hdw ↦ hw ((G.degInner_self_eq_zero_iff f).mp h0.symm w hdw)
    have hrow : (G.normWalkMatrix *ᵥ f) w = 0 := by
      rw [G.normWalkMatrix_mulVec_apply, hdeg0, Nat.cast_zero, _root_.inv_zero, zero_mul]
    have hmuw : μ * f w = 0 := by
      have h := congrFun hf w; rwa [hrow, Pi.smul_apply, smul_eq_mul, eq_comm] at h
    rw [(mul_eq_zero.mp hmuw).resolve_right hw]
    exact ⟨by norm_num, by norm_num⟩
  · have hsub_nn : 0 ≤ G.degInner f (f - G.normWalkMatrix *ᵥ f) := by
      rw [G.degInner_sub_normWalkMatrix]
      exact Finset.sum_nonneg fun e _ ↦ by cases e using Sym2.ind with | _ u v => exact sq_nonneg _
    have hadd_nn : 0 ≤ G.degInner f (f + G.normWalkMatrix *ᵥ f) := by
      rw [G.degInner_add_normWalkMatrix]
      exact Finset.sum_nonneg fun e _ ↦ by cases e using Sym2.ind with | _ u v => exact sq_nonneg _
    rw [hf, G.degInner_sub_right, G.degInner_smul_right] at hsub_nn
    rw [hf, G.degInner_add_right, G.degInner_smul_right] at hadd_nn
    have hle1 : 0 ≤ 1 - μ := nonneg_of_mul_nonneg_left (by linarith) hpos
    have hge1 : 0 ≤ 1 + μ := nonneg_of_mul_nonneg_left (by linarith) hpos
    exact ⟨by linarith, by linarith⟩

/-- Any graph admitting a function `f : V → ℝ` with `G.degNorm f = 1` has at least two vertices. -/
theorem two_le_card_of_degNorm_eq_one {f : V → ℝ} (hf : G.degNorm f = 1) :
    2 ≤ Fintype.card V := by
  by_contra hlt
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hdeg0 : ∀ u : V, G.degree u = 0 := fun u ↦ by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun v hv ↦ ((G.mem_neighborFinset u v).mp hv).ne (Subsingleton.elim u v)
  have hinner0 : G.degInner f f = 0 :=
    (G.degInner_self_eq_zero_iff f).mpr fun u hdu ↦ absurd (hdeg0 u) hdu
  rw [G.degNorm_def, hinner0, Real.sqrt_zero] at hf
  norm_num at hf

private lemma sum_edgeFinset_sub_sq_of_eig {f : V → ℝ} {μ : ℝ}
    (hf : G.normWalkMatrix *ᵥ f = μ • f) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun _ _ ↦ by ring⟩ e =
      (1 - μ) * G.degNorm f ^ 2 := by
  rw [← G.degInner_sub_normWalkMatrix, hf, G.degInner_sub_right, G.degInner_smul_right,
    G.degNorm_sq]; ring

private lemma sum_edgeFinset_add_sq_of_eig {f : V → ℝ} {μ : ℝ}
    (hf : G.normWalkMatrix *ᵥ f = μ • f) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u + f v) ^ 2, fun _ _ ↦ by ring⟩ e =
      (1 + μ) * G.degNorm f ^ 2 := by
  rw [← G.degInner_add_normWalkMatrix, hf, G.degInner_add_right, G.degInner_smul_right,
    G.degNorm_sq]; ring

private lemma sum_edgeFinset_abs_sub_mul_abs_add_le {f g : V → ℝ} {μ ν : ℝ}
    (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hf : G.normWalkMatrix *ᵥ f = μ • f)
    (hg : G.normWalkMatrix *ᵥ g = ν • g) :
    ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩ e *
          Sym2.lift ⟨fun u v ↦ |g u + g v|, fun _ _ ↦ congrArg abs (add_comm _ _)⟩ e ≤
      Real.sqrt 2 * Real.sqrt (1 + ν) * G.degNorm f * G.degNorm g := by
  have hμ := normWalkMatrix_eigenvalue_mem_Icc G hf_ne hf
  have hν := normWalkMatrix_eigenvalue_mem_Icc G hg_ne hg
  let a : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩
  let b : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ |g u + g v|, fun _ _ ↦ congrArg abs (add_comm _ _)⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G.edgeFinset a b
  have ha_sq : ∑ e ∈ G.edgeFinset, a e ^ 2 = (1 - μ) * G.degNorm f ^ 2 := by
    rw [← sum_edgeFinset_sub_sq_of_eig G hf]
    exact Finset.sum_congr rfl fun e _ ↦ by cases e using Sym2.ind with | _ u v => exact sq_abs _
  have hb_sq : ∑ e ∈ G.edgeFinset, b e ^ 2 = (1 + ν) * G.degNorm g ^ 2 := by
    rw [← sum_edgeFinset_add_sq_of_eig G hg]
    exact Finset.sum_congr rfl fun e _ ↦ by cases e using Sym2.ind with | _ u v => exact sq_abs _
  rw [ha_sq, hb_sq] at hcs
  let R := Real.sqrt 2 * Real.sqrt (1 + ν) * G.degNorm f * G.degNorm g
  have hR_nn : 0 ≤ R := by have := G.degNorm_nonneg f; have := G.degNorm_nonneg g; positivity
  have hS_nn : 0 ≤ ∑ e ∈ G.edgeFinset, a e * b e := Finset.sum_nonneg fun e _ ↦ by
    cases e using Sym2.ind with | _ u v => exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR_sq : R ^ 2 = 2 * (1 + ν) * G.degNorm f ^ 2 * G.degNorm g ^ 2 := by
    calc R ^ 2 = (Real.sqrt 2) ^ 2 * (Real.sqrt (1 + ν)) ^ 2 * G.degNorm f ^ 2 *
        G.degNorm g ^ 2 := by ring
      _ = 2 * (1 + ν) * G.degNorm f ^ 2 * G.degNorm g ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
  have hprod_le : ((1 - μ) * G.degNorm f ^ 2) * ((1 + ν) * G.degNorm g ^ 2) ≤ R ^ 2 := by
    rw [hR_sq]
    have hnn : 0 ≤ (1 + ν) * G.degNorm f ^ 2 * G.degNorm g ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
    nlinarith
  have hsq_le : (∑ e ∈ G.edgeFinset, a e * b e) ^ 2 ≤ R ^ 2 := hcs.trans hprod_le
  nlinarith

/-- Product `ℓ¹` edge-energy estimate for two `G.normWalkMatrix` eigenfunctions `f` and `g` with
eigenvalues `μ` and `ν`:
`∑_{{u,v} ∈ E} |f u * g u - f v * g v| ≤ (√2 / 2) * (√(1 + μ) + √(1 + ν)) * ‖f‖_G * ‖g‖_G`. -/
theorem sum_edgeFinset_abs_mul_sub_le {f g : V → ℝ} {μ ν : ℝ}
    (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hf : G.normWalkMatrix *ᵥ f = μ • f) (hg : G.normWalkMatrix *ᵥ g = ν • g) :
    ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ |f u * g u - f v * g v|, fun _ _ ↦ abs_sub_comm _ _⟩ e ≤
      (Real.sqrt 2 / 2) * (Real.sqrt (1 + μ) + Real.sqrt (1 + ν)) *
        G.degNorm f * G.degNorm g := by
  let a₁ : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ |f u - f v|, fun _ _ ↦ abs_sub_comm _ _⟩
  let b₁ : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ |g u + g v|, fun _ _ ↦ congrArg abs (add_comm _ _)⟩
  let a₂ : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ |g u - g v|, fun _ _ ↦ abs_sub_comm _ _⟩
  let b₂ : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ |f u + f v|, fun _ _ ↦ congrArg abs (add_comm _ _)⟩
  have hpt : ∀ e ∈ G.edgeFinset,
      2 * Sym2.lift ⟨fun u v ↦ |f u * g u - f v * g v|, fun _ _ ↦ abs_sub_comm _ _⟩ e ≤
        a₁ e * b₁ e + a₂ e * b₂ e := fun e _ ↦ by
    cases e using Sym2.ind with | _ u v =>
      simp only [Sym2.lift_mk, a₁, b₁, a₂, b₂]
      calc 2 * |f u * g u - f v * g v|
          = |2 * (f u * g u - f v * g v)| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ = |(f u - f v) * (g u + g v) + (g u - g v) * (f u + f v)| :=
              congrArg abs (by ring)
        _ ≤ |(f u - f v) * (g u + g v)| + |(g u - g v) * (f u + f v)| := abs_add_le _ _
        _ = |f u - f v| * |g u + g v| + |g u - g v| * |f u + f v| := by rw [abs_mul, abs_mul]
  have hsum2 : 2 * ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ |f u * g u - f v * g v|, fun _ _ ↦ abs_sub_comm _ _⟩ e ≤
        (∑ e ∈ G.edgeFinset, a₁ e * b₁ e) + ∑ e ∈ G.edgeFinset, a₂ e * b₂ e := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpt
  linarith [sum_edgeFinset_abs_sub_mul_abs_add_le G hf_ne hg_ne hf hg,
    sum_edgeFinset_abs_sub_mul_abs_add_le G hg_ne hf_ne hg hf]

end WalkEigenfunctionBasics

section ConnectedEigenfunctionProjection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a connected finite graph, for any unit-norm `μ`-eigenfunction `f` of `G.normWalkMatrix` and
any unit-norm constant function `c`, the orthogonal component
`f₁ := |f| - ⟨|f|, c⟩_G • c` satisfies `‖f₁‖_G^2 ≤ (1 + μ) / (1 - μ₂)` and
`1 - (1 + μ) / (1 - μ₂) ≤ ⟨|f|, c⟩_G^2`. -/
theorem Connected.degNorm_abs_proj_sq_le_and_degInner_sq_ge {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {f c : V → ℝ} {μ : ℝ}
    (hf : G.normWalkMatrix *ᵥ f = μ • f) (hf_norm : G.degNorm f = 1)
    (hc_const : ∃ c₀ : ℝ, c = Function.const V c₀) (hc_norm : G.degNorm c = 1) :
    let absf : V → ℝ := fun u ↦ |f u|
    let f₁ : V → ℝ := absf - G.degInner absf c • c
    let μ₂ : ℝ := G.normAdjEigenvalue ⟨1, two_le_card_of_degNorm_eq_one G hf_norm⟩
    G.degNorm f₁ ^ 2 ≤ (1 + μ) / (1 - μ₂) ∧
      1 - (1 + μ) / (1 - μ₂) ≤ G.degInner absf c ^ 2 := by
  intro absf f₁ μ₂
  let hcard : 2 ≤ Fintype.card V := two_le_card_of_degNorm_eq_one G hf_norm
  have hgap_pos : 0 < 1 - μ₂ := sub_pos.mpr (hconn.normAdjEigenvalue_one_lt_one hcard)
  have hff : G.degInner f f = 1 := by rw [← G.degNorm_sq, hf_norm, one_pow]
  have hcc : G.degInner c c = 1 := by rw [← G.degNorm_sq, hc_norm, one_pow]
  obtain ⟨c₀, hc_eq⟩ := hc_const
  have hc_smul : c = c₀ • (1 : V → ℝ) := funext fun v ↦ by simp [hc_eq]
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    rw [hc_smul, h0, zero_smul, G.degInner_zero_left] at hcc; norm_num at hcc
  have hf₁_c : G.degInner f₁ c = 0 := by
    dsimp only [f₁]; rw [G.degInner_sub_left, G.degInner_smul_left, hcc, mul_one, sub_self]
  have hf₁_one : G.degInner f₁ 1 = 0 := by
    rw [hc_smul, G.degInner_smul_right] at hf₁_c
    exact (mul_eq_zero.mp hf₁_c).resolve_left hc₀_ne
  have hray : G.degInner f₁ (G.normWalkMatrix *ᵥ f₁) ≤ μ₂ * G.degInner f₁ f₁ :=
    hconn.degInner_normWalkMatrix_le_normAdjEigenvalue_one hcard hf₁_one
  have hgap_f₁ : (1 - μ₂) * G.degInner f₁ f₁ ≤ G.degInner f₁ (f₁ - G.normWalkMatrix *ᵥ f₁) := by
    rw [G.degInner_sub_right f₁ f₁ (G.normWalkMatrix *ᵥ f₁)]; linarith
  have hedge_eq :
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f₁ u - f₁ v) ^ 2, fun _ _ ↦ by ring⟩ e =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (|f u| - |f v|) ^ 2, fun _ _ ↦ by ring⟩ e :=
    Finset.sum_congr rfl fun e _ ↦ by
      cases e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk, f₁, absf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc_eq,
          Function.const_apply]; ring
  have hedge_le :
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (|f u| - |f v|) ^ 2, fun _ _ ↦ by ring⟩ e ≤
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u + f v) ^ 2, fun _ _ ↦ by ring⟩ e :=
    Finset.sum_le_sum fun e _ ↦ by
      cases e using Sym2.ind with | _ u v =>
        simp only [Sym2.lift_mk]
        have h3 : -(|f u| * |f v|) ≤ f u * f v := by rw [← abs_mul]; exact neg_abs_le (f u * f v)
        nlinarith [sq_abs (f u), sq_abs (f v), h3]
  have hupper : (1 - μ₂) * G.degNorm f₁ ^ 2 ≤ 1 + μ := by
    calc (1 - μ₂) * G.degNorm f₁ ^ 2 = (1 - μ₂) * G.degInner f₁ f₁ := by rw [G.degNorm_sq]
      _ ≤ G.degInner f₁ (f₁ - G.normWalkMatrix *ᵥ f₁) := hgap_f₁
      _ = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f₁ u - f₁ v) ^ 2, fun _ _ ↦ by ring⟩ e :=
          G.degInner_sub_normWalkMatrix f₁
      _ ≤ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u + f v) ^ 2, fun _ _ ↦ by ring⟩ e :=
          hedge_eq ▸ hedge_le
      _ = (1 + μ) * G.degNorm f ^ 2 := sum_edgeFinset_add_sq_of_eig G hf
      _ = 1 + μ := by rw [hf_norm, one_pow, mul_one]
  have hbound1 : G.degNorm f₁ ^ 2 ≤ (1 + μ) / (1 - μ₂) :=
    (le_div_iff₀ hgap_pos).mpr (by linarith)
  have hpyth : G.degNorm f₁ ^ 2 + G.degInner absf c ^ 2 = 1 := by
    rw [G.degNorm_sq]; dsimp only [f₁]
    rw [G.degInner_sub_left, G.degInner_sub_right, G.degInner_sub_right,
      G.degInner_smul_left, G.degInner_smul_right, G.degInner_smul_left,
      G.degInner_smul_right, G.degInner_comm c absf, hcc, G.degInner_abs_self f, hff]
    ring
  exact ⟨hbound1, by linarith⟩

/-- Specialization of the eigenfunction modulus projection estimate to the canonical positive unit
constant vector `G.degConstVec`. -/
theorem Connected.degNorm_abs_sub_degConstVec_sq_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {f : V → ℝ} {μ : ℝ}
    (hf : G.normWalkMatrix *ᵥ f = μ • f) (hf_norm : G.degNorm f = 1) :
    let absf : V → ℝ := fun u ↦ |f u|
    let f₁ : V → ℝ := absf - G.degInner absf G.degConstVec • G.degConstVec
    let μ₂ : ℝ := G.normAdjEigenvalue ⟨1, two_le_card_of_degNorm_eq_one G hf_norm⟩
    G.degNorm f₁ ^ 2 ≤ (1 + μ) / (1 - μ₂) ∧
      1 - (1 + μ) / (1 - μ₂) ≤ G.degInner absf G.degConstVec ^ 2 := by
  have hcard : 2 ≤ Fintype.card V := two_le_card_of_degNorm_eq_one G hf_norm
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀⟩ := hconn.nonempty
  have hu₀ : 0 < G.degree u₀ := hconn.preconnected.degree_pos_of_nontrivial u₀
  exact Connected.degNorm_abs_proj_sq_le_and_degInner_sq_ge hconn hf hf_norm
    ⟨(Real.sqrt (∑ u : V, (G.degree u : ℝ)))⁻¹, funext fun v ↦ G.degConstVec_apply v⟩
    (G.degNorm_degConstVec hu₀)

/-- Domain nonnegativity of the radicands in the eigenfunction modulus inner-product bound:
`0 < 1 - μ₂`, `0 ≤ (1 + μ) / (1 - μ₂)`, and `1 + μ ≤ 1 - μ₂ → 0 ≤ 1 - (1 + μ) / (1 - μ₂)`. -/
theorem Connected.radicands_nonneg_of_one_add_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {f : V → ℝ} {μ : ℝ}
    (hf : G.normWalkMatrix *ᵥ f = μ • f) (hf_norm : G.degNorm f = 1) :
    let μ₂ : ℝ := G.normAdjEigenvalue ⟨1, two_le_card_of_degNorm_eq_one G hf_norm⟩
    0 < 1 - μ₂ ∧ 0 ≤ (1 + μ) / (1 - μ₂) ∧ (1 + μ ≤ 1 - μ₂ → 0 ≤ 1 - (1 + μ) / (1 - μ₂)) := by
  intro μ₂
  have hgap : 0 < 1 - μ₂ :=
    sub_pos.mpr (hconn.normAdjEigenvalue_one_lt_one (two_le_card_of_degNorm_eq_one G hf_norm))
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, G.degNorm_zero] at hf_norm; norm_num at hf_norm
  have hμ := normWalkMatrix_eigenvalue_mem_Icc G hf_ne hf
  exact ⟨hgap, div_nonneg (by linarith) hgap.le, fun hle ↦ by linarith [(div_le_one hgap).mpr hle]⟩

/-- Lower bound on the degree-weighted inner product `⟨|f|, |g|⟩_G` of the moduli of two unit-norm
eigenfunctions `f` and `g` of `G.normWalkMatrix` on a connected finite graph. -/
theorem Connected.sqrt_sub_mul_sqrt_le_degInner_abs {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {f g : V → ℝ} {μ ν : ℝ}
    (hf : G.normWalkMatrix *ᵥ f = μ • f) (hg : G.normWalkMatrix *ᵥ g = ν • g)
    (hf_norm : G.degNorm f = 1) (hg_norm : G.degNorm g = 1) :
    let μ₂ : ℝ := G.normAdjEigenvalue ⟨1, two_le_card_of_degNorm_eq_one G hf_norm⟩
    Real.sqrt (1 - (1 + μ) / (1 - μ₂)) * Real.sqrt (1 - (1 + ν) / (1 - μ₂)) -
        Real.sqrt ((1 + μ) / (1 - μ₂)) * Real.sqrt ((1 + ν) / (1 - μ₂)) ≤
      G.degInner (fun u ↦ |f u|) (fun u ↦ |g u|) := by
  intro μ₂
  have hcard : 2 ≤ Fintype.card V := two_le_card_of_degNorm_eq_one G hf_norm
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀⟩ := hconn.nonempty
  have hu₀ : 0 < G.degree u₀ := hconn.preconnected.degree_pos_of_nontrivial u₀
  let c := G.degConstVec
  let absf : V → ℝ := fun u ↦ |f u|
  let absg : V → ℝ := fun u ↦ |g u|
  let f₁ : V → ℝ := absf - G.degInner absf c • c
  let g₁ : V → ℝ := absg - G.degInner absg c • c
  obtain ⟨hf₁_le, haf_ge⟩ := Connected.degNorm_abs_sub_degConstVec_sq_le hconn hf hf_norm
  obtain ⟨hg₁_le, hag_ge⟩ := Connected.degNorm_abs_sub_degConstVec_sq_le hconn hg hg_norm
  have hcc : G.degInner c c = 1 := by rw [← G.degNorm_sq, G.degNorm_degConstVec hu₀, one_pow]
  have hnn_c : ∀ h₀ : V → ℝ, (∀ v, 0 ≤ h₀ v) → 0 ≤ G.degInner h₀ c := fun h₀ hh₀ ↦ by
    rw [G.degInner_def]
    exact Finset.sum_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg (hh₀ v) (G.degConstVec_pos hu₀ v).le) (Nat.cast_nonneg _)
  have haf_nn : 0 ≤ G.degInner absf c := hnn_c absf fun _ ↦ abs_nonneg _
  have hag_nn : 0 ≤ G.degInner absg c := hnn_c absg fun _ ↦ abs_nonneg _
  have hdecomp : G.degInner absf absg =
      G.degInner absf c * G.degInner absg c + G.degInner f₁ g₁ := by
    dsimp only [f₁, g₁]
    rw [G.degInner_sub_left, G.degInner_sub_right, G.degInner_sub_right,
      G.degInner_smul_left, G.degInner_smul_right, G.degInner_smul_left,
      G.degInner_smul_right, G.degInner_comm c absg, hcc]; ring
  have hcs : -(G.degNorm f₁ * G.degNorm g₁) ≤ G.degInner f₁ g₁ :=
    neg_le_of_abs_le (G.abs_degInner_le f₁ g₁)
  have hmul1 : Real.sqrt (1 - (1 + μ) / (1 - μ₂)) * Real.sqrt (1 - (1 + ν) / (1 - μ₂)) ≤
      G.degInner absf c * G.degInner absg c :=
    mul_le_mul (Real.sqrt_le_iff.mpr ⟨haf_nn, haf_ge⟩) (Real.sqrt_le_iff.mpr ⟨hag_nn, hag_ge⟩)
      (Real.sqrt_nonneg _) haf_nn
  have h3 : G.degNorm f₁ ≤ Real.sqrt ((1 + μ) / (1 - μ₂)) :=
    Real.sqrt_sq (G.degNorm_nonneg f₁) ▸ Real.sqrt_le_sqrt hf₁_le
  have h4 : G.degNorm g₁ ≤ Real.sqrt ((1 + ν) / (1 - μ₂)) :=
    Real.sqrt_sq (G.degNorm_nonneg g₁) ▸ Real.sqrt_le_sqrt hg₁_le
  have hmul2 : G.degNorm f₁ * G.degNorm g₁ ≤
      Real.sqrt ((1 + μ) / (1 - μ₂)) * Real.sqrt ((1 + ν) / (1 - μ₂)) :=
    mul_le_mul h3 h4 (G.degNorm_nonneg _) (Real.sqrt_nonneg _)
  linarith

end ConnectedEigenfunctionProjection

/-! ### 3. Penultimate Eigenvalue Lower Bounds and Corollaries -/

section PenultimateEigenvalueBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quantitative lower bound for `1 + μ_{n-1}` (where `μ_{n-1}` is the second-smallest normalized
adjacency eigenvalue `G.normAdjEigenvalue ⟨|V| - 2, _⟩`) on any connected finite graph with at
least two vertices, in terms of `1 - μ₂` and `G.cheegerConstant`. -/
theorem Connected.one_add_normAdjEigenvalue_penultimate_ge {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ((1 - G.normAdjEigenvalue ⟨1, hcard⟩) ^ 2 / (2 * G.cheegerConstant ^ 2)) *
        (Real.sqrt (1 + G.cheegerConstant ^ 2 / (1 - G.normAdjEigenvalue ⟨1, hcard⟩)) - 1) ^ 2 ≤
      1 + G.normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩ := by
  let h := G.cheegerConstant
  let A := 1 - G.normAdjEigenvalue ⟨1, hcard⟩
  let i_last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  let i_pen : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let x := 1 + G.normAdjEigenvalue i_last
  let y := 1 + G.normAdjEigenvalue i_pen
  let r := Real.sqrt (1 + h ^ 2 / A) - 1
  let c := (A ^ 2 / (2 * h ^ 2)) * r ^ 2
  let s := (A / (Real.sqrt 2 * h)) * r
  change c ≤ y
  have hh_pos : 0 < h := G.cheegerConstant_pos_of_connected hconn hcard
  have hA_pos : 0 < A := sub_pos.mpr (hconn.normAdjEigenvalue_one_lt_one hcard)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_pos : 0 < r := by
    dsimp only [r]
    have hgt : 1 < Real.sqrt (1 + h ^ 2 / A) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + h ^ 2 / A) :=
            Real.sqrt_lt_sqrt (by norm_num) (by linarith [div_pos (sq_pos_of_pos hh_pos) hA_pos])
    linarith
  have hs_pos : 0 < s := mul_pos (div_pos hA_pos (mul_pos hsqrt2_pos hh_pos)) hr_pos
  have hs_sq : s ^ 2 = c := by
    dsimp only [s, c]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hr_quad : r ^ 2 + 2 * r = h ^ 2 / A := by
    have hsq : (r + 1) ^ 2 = 1 + h ^ 2 / A := by
      dsimp only [r]; rw [sub_add_cancel, Real.sq_sqrt (by positivity)]
    linarith
  have h2s_eq : (Real.sqrt 2 / 2) * h * (1 - 2 * (c / A)) = 2 * s := by
    have hc_div : 2 * (c / A) = (A / h ^ 2) * r ^ 2 := by
      dsimp only [c]; field_simp [hh_pos.ne', hA_pos.ne']
    have h1_sub : 1 - 2 * (c / A) = (2 * A * r) / h ^ 2 := by
      rw [hc_div]; field_simp [hh_pos.ne']
      linarith [(div_eq_iff hA_pos.ne').mp hr_quad.symm]
    rw [h1_sub]; dsimp only [s]
    field_simp [hh_pos.ne', hsqrt2_pos.ne']
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcA_lt_half : c / A < 1 / 2 := by
    have hpos_fac : 0 < (Real.sqrt 2 / 2) * h := by positivity
    nlinarith [h2s_eq, hs_pos, hpos_fac]
  by_contra! hy_lt
  have hx_nn : 0 ≤ x := by linarith [G.neg_one_le_normAdjEigenvalue i_last]
  have hx_le_y : x ≤ y := by
    linarith [G.normAdjEigenvalue_antitone (Fin.mk_le_mk.mpr (by omega) : i_pen ≤ i_last)]
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨f, g, hf_norm, hg_norm, horth, hf_eig, hg_eig⟩ :=
    G.exists_normWalkMatrix_eigenvector_pair hcard
      fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, G.degNorm_zero] at hf_norm; norm_num at hf_norm
  have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, G.degNorm_zero] at hg_norm; norm_num at hg_norm
  have hprod_sum : ∑ u : V, (f u * g u) * (G.degree u : ℝ) = 0 := by rwa [G.degInner_def] at horth
  have hprop1 := half_cheegerConstant_mul_sum_abs_le_sum_edgeFinset_abs_sub G hprod_sum
  have habs_fg : (∑ u : V, |f u * g u| * (G.degree u : ℝ)) =
      G.degInner (fun u ↦ |f u|) (fun u ↦ |g u|) := by
    rw [G.degInner_def]; exact Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul]
  rw [habs_fg] at hprop1
  have hlem2 := sum_edgeFinset_abs_mul_sub_le G hf_ne hg_ne hf_eig hg_eig
  rw [hf_norm, hg_norm, mul_one, mul_one] at hlem2
  have hcomb :
      (Real.sqrt 2 / 2) * h * G.degInner (fun u ↦ |f u|) (fun u ↦ |g u|) ≤
        Real.sqrt x + Real.sqrt y := by
    have hmul := mul_le_mul_of_nonneg_left (hprop1.trans hlem2) hsqrt2_pos.le
    have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc (Real.sqrt 2 / 2) * h * G.degInner (fun u ↦ |f u|) (fun u ↦ |g u|)
        = Real.sqrt 2 * ((1 / 2 : ℝ) * h * G.degInner (fun u ↦ |f u|) (fun u ↦ |g u|)) := by ring
      _ ≤ Real.sqrt 2 * ((Real.sqrt 2 / 2) * (Real.sqrt x + Real.sqrt y)) := hmul
      _ = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (Real.sqrt x + Real.sqrt y) := by ring
      _ = Real.sqrt x + Real.sqrt y := by rw [hsq2, one_mul]
  have hlem4 :
      Real.sqrt (1 - x / A) * Real.sqrt (1 - y / A) - Real.sqrt (x / A) * Real.sqrt (y / A) ≤
        G.degInner (fun u ↦ |f u|) (fun u ↦ |g u|) :=
    Connected.sqrt_sub_mul_sqrt_le_degInner_abs hconn hf_eig hg_eig hf_norm hg_norm
  have hc_pos : 0 < c := hs_sq ▸ sq_pos_of_pos hs_pos
  have hxA_le : x / A ≤ c / A := (div_le_div_iff_of_pos_right hA_pos).mpr (hx_le_y.trans hy_lt.le)
  have hyA_le : y / A ≤ c / A := (div_le_div_iff_of_pos_right hA_pos).mpr hy_lt.le
  have hprod_pos : 1 - c / A ≤ Real.sqrt (1 - x / A) * Real.sqrt (1 - y / A) := by
    calc 1 - c / A = Real.sqrt (1 - c / A) * Real.sqrt (1 - c / A) :=
          (Real.mul_self_sqrt (by linarith)).symm
      _ ≤ Real.sqrt (1 - x / A) * Real.sqrt (1 - y / A) :=
          mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hprod_neg : Real.sqrt (x / A) * Real.sqrt (y / A) ≤ c / A := by
    calc Real.sqrt (x / A) * Real.sqrt (y / A) ≤ Real.sqrt (c / A) * Real.sqrt (c / A) :=
          mul_le_mul (Real.sqrt_le_sqrt hxA_le) (Real.sqrt_le_sqrt hyA_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = c / A := Real.mul_self_sqrt (div_nonneg hc_pos.le hA_pos.le)
  have hinner_ge : 1 - 2 * (c / A) ≤ G.degInner (fun u ↦ |f u|) (fun u ↦ |g u|) := by
    linarith [hlem4, hprod_pos, hprod_neg]
  have h2s_le : 2 * s ≤ Real.sqrt x + Real.sqrt y :=
    calc 2 * s = (Real.sqrt 2 / 2) * h * (1 - 2 * (c / A)) := h2s_eq.symm
      _ ≤ (Real.sqrt 2 / 2) * h * G.degInner (fun u ↦ |f u|) (fun u ↦ |g u|) :=
          mul_le_mul_of_nonneg_left hinner_ge (by positivity)
      _ ≤ Real.sqrt x + Real.sqrt y := hcomb
  have hsqrt_y_lt : Real.sqrt y < s := by
    calc Real.sqrt y < Real.sqrt c := Real.sqrt_lt_sqrt (hx_nn.trans hx_le_y) hy_lt
      _ = s := by rw [← hs_sq, Real.sqrt_sq hs_pos.le]
  linarith [Real.sqrt_le_sqrt hx_le_y]

/-- On `⊥ : SimpleGraph (Fin 1)`, the graph is connected yet `|V| = 1 < 2`, `2 * h(G)^2 = 0`
vanishes in the denominator, and `normSymmAdjMatrix` has only one eigenvalue. -/
theorem singleton_connected_cheegerConstant_denom_eq_zero :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      Fintype.card (Fin 1) < 2 ∧
      2 * (⊥ : SimpleGraph (Fin 1)).cheegerConstant ^ 2 = 0 ∧
      (⊥ : SimpleGraph (Fin 1)).normSymmAdjMatrix.charpoly.natDegree = 1 :=
  ⟨⟨fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u⟩, by simp,
    by rw [cheegerConstant_bot_fin_one]; norm_num,
    by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]⟩

private lemma rationalized_penultimate_lhs {A h : ℝ} (hA : 0 < A) (hh : 0 < h) :
    (A ^ 2 / (2 * h ^ 2)) * (Real.sqrt (1 + h ^ 2 / A) - 1) ^ 2 =
      h ^ 2 / (2 * (Real.sqrt (1 + h ^ 2 / A) + 1) ^ 2) := by
  let p := Real.sqrt (1 + h ^ 2 / A) + 1
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hdiff : (Real.sqrt (1 + h ^ 2 / A) - 1) * p = h ^ 2 / A := by
    dsimp [p]
    calc (Real.sqrt (1 + h ^ 2 / A) - 1) * (Real.sqrt (1 + h ^ 2 / A) + 1)
        = (Real.sqrt (1 + h ^ 2 / A)) ^ 2 - 1 := by ring
      _ = h ^ 2 / A := by rw [Real.sq_sqrt (by positivity)]; ring
  apply (eq_div_iff (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hp_pos)).ne').mpr
  calc (A ^ 2 / (2 * h ^ 2)) * (Real.sqrt (1 + h ^ 2 / A) - 1) ^ 2 * (2 * p ^ 2)
      = (A ^ 2 / h ^ 2) * ((Real.sqrt (1 + h ^ 2 / A) - 1) * p) ^ 2 := by ring
    _ = (A ^ 2 / h ^ 2) * (h ^ 2 / A) ^ 2 := by rw [hdiff]
    _ = h ^ 2 := by field_simp [hA.ne', hh.ne']

private lemma connected_sqrt_three_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ((Real.sqrt 3 - 1) ^ 2 / 8) * G.cheegerConstant ^ 2 ≤
      1 + G.normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩ := by
  let h := G.cheegerConstant
  let A := 1 - G.normAdjEigenvalue ⟨1, hcard⟩
  have hh_pos : 0 < h := G.cheegerConstant_pos_of_connected hconn hcard
  have hA_pos : 0 < A := sub_pos.mpr (hconn.normAdjEigenvalue_one_lt_one hcard)
  have hquot_le : h ^ 2 / A ≤ 2 :=
    (div_le_iff₀ hA_pos).mpr (by linarith [hconn.cheegerConstant_sq_div_two_le hcard])
  let p := Real.sqrt (1 + h ^ 2 / A) + 1
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le : p ≤ Real.sqrt 3 + 1 := by
    dsimp [p]; linarith [Real.sqrt_le_sqrt (by linarith : 1 + h ^ 2 / A ≤ 3)]
  have hp_sq_le : 2 * p ^ 2 ≤ 2 * (Real.sqrt 3 + 1) ^ 2 := by nlinarith
  have hconst_id : (Real.sqrt 3 - 1) ^ 2 / 8 = 1 / (2 * (Real.sqrt 3 + 1) ^ 2) := by
    have hprod : (Real.sqrt 3 - 1) * (Real.sqrt 3 + 1) = 2 := by
      calc (Real.sqrt 3 - 1) * (Real.sqrt 3 + 1) = (Real.sqrt 3) ^ 2 - 1 := by ring
        _ = 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    apply (eq_div_iff (by positivity : (0 : ℝ) < 2 * (Real.sqrt 3 + 1) ^ 2).ne').mpr
    calc ((Real.sqrt 3 - 1) ^ 2 / 8) * (2 * (Real.sqrt 3 + 1) ^ 2)
        = ((Real.sqrt 3 - 1) * (Real.sqrt 3 + 1)) ^ 2 / 4 := by ring
      _ = 1 := by rw [hprod]; norm_num
  calc ((Real.sqrt 3 - 1) ^ 2 / 8) * h ^ 2
      = h ^ 2 / (2 * (Real.sqrt 3 + 1) ^ 2) := by rw [hconst_id]; ring
    _ ≤ h ^ 2 / (2 * p ^ 2) := div_le_div_of_nonneg_left (sq_nonneg h)
        (mul_pos (by norm_num) (sq_pos_of_pos hp_pos)) hp_sq_le
    _ = (A ^ 2 / (2 * h ^ 2)) * (Real.sqrt (1 + h ^ 2 / A) - 1) ^ 2 :=
        (rationalized_penultimate_lhs hA_pos hh_pos).symm
    _ ≤ 1 + G.normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩ :=
        Connected.one_add_normAdjEigenvalue_penultimate_ge hconn hcard

/-- Universal spectral-gap bound for the penultimate normalized adjacency eigenvalue: for every
finite graph `G` with `2 ≤ Fintype.card V`,
`2 * (√(1 + (1 - μ₂) / 4) - 1)^2 ≤ 1 + μ_{n-1}`. -/
theorem two_mul_sqrt_gap_sq_le_one_add_normAdjEigenvalue_penultimate
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    2 * (Real.sqrt (1 + (1 - G.normAdjEigenvalue ⟨1, hcard⟩) / 4) - 1) ^ 2 ≤
      1 + G.normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩ := by
  by_cases hconn : G.Connected
  · let h := G.cheegerConstant
    let A := 1 - G.normAdjEigenvalue ⟨1, hcard⟩
    have hh_pos : 0 < h := G.cheegerConstant_pos_of_connected hconn hcard
    have hA_pos : 0 < A := sub_pos.mpr (hconn.normAdjEigenvalue_one_lt_one hcard)
    have hup : A ≤ 2 * h := G.one_sub_normAdjEigenvalue_one_le_two_mul_cheegerConstant hcard
    let u₀ := A / 4
    let u := h ^ 2 / A
    have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu₀_le_u : u₀ ≤ u := by
      dsimp [u₀, u]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hA_pos]; nlinarith
    have hfrac_id : ∀ w : ℝ, 0 < w →
        (Real.sqrt (1 + w) - 1) / Real.sqrt w = Real.sqrt w / (Real.sqrt (1 + w) + 1) := by
      intro w hw
      rw [div_eq_div_iff (Real.sqrt_pos.mpr hw).ne' (by positivity : 0 < Real.sqrt (1 + w) + 1).ne']
      calc (Real.sqrt (1 + w) - 1) * (Real.sqrt (1 + w) + 1)
          = (Real.sqrt (1 + w)) ^ 2 - 1 := by ring
        _ = w := by rw [Real.sq_sqrt (by positivity)]; ring
        _ = Real.sqrt w * Real.sqrt w := (Real.mul_self_sqrt hw.le).symm
    have hmono :
        Real.sqrt u₀ / (Real.sqrt (1 + u₀) + 1) ≤ Real.sqrt u / (Real.sqrt (1 + u) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : Real.sqrt u₀ * Real.sqrt (1 + u) ≤ Real.sqrt u * Real.sqrt (1 + u₀) := by
        rw [← Real.sqrt_mul hu₀_pos.le, ← Real.sqrt_mul hu_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith [Real.sqrt_le_sqrt hu₀_le_u]
    have hsq_mono :
        ((Real.sqrt (1 + u₀) - 1) / Real.sqrt u₀) ^ 2 ≤
          ((Real.sqrt (1 + u) - 1) / Real.sqrt u) ^ 2 := by
      rw [hfrac_id u₀ hu₀_pos, hfrac_id u hu_pos]
      exact pow_le_pow_left₀ (by positivity) hmono 2
    have hlhs_eq : 2 * (Real.sqrt (1 + u₀) - 1) ^ 2 =
        (A / 2) * ((Real.sqrt (1 + u₀) - 1) / Real.sqrt u₀) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hu₀_pos.le]; dsimp [u₀]; field_simp [hA_pos.ne']; ring
    have hrhs_eq : (A ^ 2 / (2 * h ^ 2)) * (Real.sqrt (1 + u) - 1) ^ 2 =
        (A / 2) * ((Real.sqrt (1 + u) - 1) / Real.sqrt u) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hu_pos.le]; dsimp [u]; field_simp [hA_pos.ne', hh_pos.ne']
    calc 2 * (Real.sqrt (1 + u₀) - 1) ^ 2
        = (A / 2) * ((Real.sqrt (1 + u₀) - 1) / Real.sqrt u₀) ^ 2 := hlhs_eq
      _ ≤ (A / 2) * ((Real.sqrt (1 + u) - 1) / Real.sqrt u) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_mono (by positivity)
      _ = (A ^ 2 / (2 * h ^ 2)) * (Real.sqrt (1 + u) - 1) ^ 2 := hrhs_eq.symm
      _ ≤ 1 + G.normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩ :=
          Connected.one_add_normAdjEigenvalue_penultimate_ge hconn hcard
  · rw [(G.normAdjEigenvalue_one_eq_one_iff hcard).mpr hconn]
    simp only [sub_self, zero_div, add_zero, Real.sqrt_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    linarith [G.neg_one_le_normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩]

/-- Universal Cheeger bound for the penultimate normalized adjacency eigenvalue: for every finite
graph `G` with `2 ≤ Fintype.card V`,
`((√3 - 1)^2 / 8) * h(G)^2 ≤ 1 + μ_{n-1}`. -/
theorem sqrt_three_sub_one_sq_div_eight_mul_cheegerConstant_sq_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    ((Real.sqrt 3 - 1) ^ 2 / 8) * G.cheegerConstant ^ 2 ≤
      1 + G.normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩ := by
  have hrhs_nn : 0 ≤ 1 + G.normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩ := by
    linarith [G.neg_one_le_normAdjEigenvalue ⟨Fintype.card V - 2, by omega⟩]
  by_cases hU : 2 ≤ Fintype.card {v : V // 0 < G.degree v}
  · let U : Set V := {v : V | 0 < G.degree v}
    let H := G.induce U
    have hcardU_eq : Fintype.card U = Fintype.card {v : V // 0 < G.degree v} := by
      simp only [U, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.of_eq Set.mem_ofPred_eq)
    have hcardU : 2 ≤ Fintype.card U := hcardU_eq ▸ hU
    have hdegH : ∀ u : U, 0 < H.degree u := fun u ↦ (G.degree_induce_posDegree u) ▸ u.2
    have hcc_eq : H.cheegerConstant = G.cheegerConstant := G.cheegerConstant_induce_posDegree
    by_cases hconnH : H.Connected
    · have hH := connected_sqrt_three_bound hconnH hcardU
      rwa [hcc_eq, ← (G.normAdjEigenvalue_induce_posDegree hU).1] at hH
    · rw [← hcc_eq, (H.cheegerConstant_eq_zero_iff hcardU hdegH).mpr hconnH,
        zero_pow two_ne_zero, mul_zero]
      exact hrhs_nn
  · have hdeg0 : ∀ v : V, G.degree v = 0 := fun v ↦ by
      by_contra hv
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (G.card_neighborFinset_eq_degree v ▸ Nat.pos_of_ne_zero hv)
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hw_pos : 0 < G.degree w := G.card_neighborFinset_eq_degree w ▸
        Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset w v).mpr hadj.symm⟩
      let p₁ : {x : V // 0 < G.degree x} := ⟨v, Nat.pos_of_ne_zero hv⟩
      let p₂ : {x : V // 0 < G.degree x} := ⟨w, hw_pos⟩
      have hp_ne : p₁ ≠ p₂ := fun h ↦ hadj.ne (congrArg Subtype.val h)
      exact hU (by simpa [Finset.card_pair hp_ne] using Finset.card_le_univ ({p₁, p₂} : Finset _))
    have hcuts_empty : ¬ G.cheegerCuts.Nonempty := fun ⟨S, hS⟩ ↦ by
      obtain ⟨hv, _⟩ := (G.mem_cheegerCuts_iff S).mp hS
      rw [G.vol_def, Finset.sum_eq_zero fun u _ ↦ hdeg0 u] at hv; exact Nat.lt_irrefl 0 hv
    have hcc0 : G.cheegerConstant = 0 := by
      simp only [G.cheegerConstant_def, hcuts_empty, ↓reduceDIte]
    rw [hcc0, zero_pow two_ne_zero, mul_zero]; exact hrhs_nn

end PenultimateEigenvalueBounds

/-! ### 4. Concrete Joint Non-Vacuity Witnesses (`K₂`, `K₃`, and `C₅`) -/

section Witnesses

private lemma penultimate_lhs_pos {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < ((1 - G.normAdjEigenvalue ⟨1, hcard⟩) ^ 2 / (2 * G.cheegerConstant ^ 2)) *
      (Real.sqrt (1 + G.cheegerConstant ^ 2 / (1 - G.normAdjEigenvalue ⟨1, hcard⟩)) - 1) ^ 2 := by
  have hh : 0 < G.cheegerConstant := G.cheegerConstant_pos_of_connected hconn hcard
  have hA : 0 < 1 - G.normAdjEigenvalue ⟨1, hcard⟩ :=
    sub_pos.mpr (hconn.normAdjEigenvalue_one_lt_one hcard)
  have hgt : 1 < Real.sqrt (1 + G.cheegerConstant ^ 2 / (1 - G.normAdjEigenvalue ⟨1, hcard⟩)) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + G.cheegerConstant ^ 2 / (1 - G.normAdjEigenvalue ⟨1, hcard⟩)) :=
          Real.sqrt_lt_sqrt (by norm_num) (by linarith [div_pos (sq_pos_of_pos hh) hA])
  exact mul_pos (by positivity) (sq_pos_of_pos (by linarith))

/-- Concrete witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`), showing sharpness of the minimum vertex
bound `2 ≤ Fintype.card V`: `K₂` is connected with `h(K₂) = 1`, `1 - μ₂ = 2`, `1 + μ_{n-1} = 2`,
and positive penultimate lower bound `2 * (√(3 / 2) - 1)^2 < 2`. -/
theorem penultimate_bound_top_fin_two_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    G.Connected ∧
      G.cheegerConstant = 1 ∧
      1 + G.normAdjEigenvalue ⟨Fintype.card (Fin 2) - 2, by simp⟩ = 2 ∧
      0 < ((1 - G.normAdjEigenvalue ⟨1, by simp⟩) ^ 2 / (2 * G.cheegerConstant ^ 2)) *
        (Real.sqrt (1 + G.cheegerConstant ^ 2 / (1 - G.normAdjEigenvalue ⟨1, by simp⟩)) - 1) ^ 2 ∧
      ((1 - G.normAdjEigenvalue ⟨1, by simp⟩) ^ 2 / (2 * G.cheegerConstant ^ 2)) *
        (Real.sqrt (1 + G.cheegerConstant ^ 2 / (1 - G.normAdjEigenvalue ⟨1, by simp⟩)) - 1) ^ 2 =
        2 * (Real.sqrt (3 / 2) - 1) ^ 2 := by
  intro G
  have hconn : G.Connected := connected_top
  obtain ⟨hcc, hgap⟩ := cheegerConstant_top_fin_two
  have hmu0 : G.normAdjEigenvalue ⟨Fintype.card (Fin 2) - 2, by simp⟩ = 1 :=
    G.normAdjEigenvalue_zero_eq_one
  have hgap2 : 1 - G.normAdjEigenvalue ⟨1, by simp⟩ = 2 := by
    change 1 - (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue ⟨1, by simp⟩ = 2
    rw [hgap, hcc]; norm_num
  refine ⟨hconn, hcc, by rw [hmu0]; norm_num, penultimate_lhs_pos hconn (by simp), ?_⟩
  change ((1 - (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue ⟨1, by simp⟩) ^ 2 /
      (2 * (⊤ : SimpleGraph (Fin 2)).cheegerConstant ^ 2)) *
      (Real.sqrt (1 + (⊤ : SimpleGraph (Fin 2)).cheegerConstant ^ 2 /
        (1 - (⊤ : SimpleGraph (Fin 2)).normAdjEigenvalue ⟨1, by simp⟩)) - 1) ^ 2 = _
  rw [hcc, hgap2]; norm_num

/-- Concrete non-bipartite witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`), where the smallest
eigenvalue `-1 / 2` has multiplicity `2` (`μ_n = μ_{n-1} = -1 / 2`), `h(K₃) = 1`, and the
penultimate lower bound strictly separates `1 + μ_n = 1 / 2` from `0`. -/
theorem penultimate_bound_top_fin_three_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧
      ¬ G.IsBipartite ∧
      G.cheegerConstant = 1 ∧
      1 + G.normAdjEigenvalue ⟨Fintype.card (Fin 3) - 2, by simp⟩ = 1 / 2 ∧
      1 + G.normAdjEigenvalue ⟨Fintype.card (Fin 3) - 1, by simp⟩ = 1 / 2 ∧
      0 < ((1 - G.normAdjEigenvalue ⟨1, by simp⟩) ^ 2 / (2 * G.cheegerConstant ^ 2)) *
        (Real.sqrt (1 + G.cheegerConstant ^ 2 /
          (1 - G.normAdjEigenvalue ⟨1, by simp⟩)) - 1) ^ 2 := by
  intro G
  have hconn : G.Connected := connected_top
  have hmu1 : G.normAdjEigenvalue ⟨1, by simp⟩ = -1 / 2 := by
    change (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue (1 : Fin 3) = -1 / 2
    rw [normAdjEigenvalue_top_fin_three]; norm_num
  have hmu2 : G.normAdjEigenvalue ⟨2, by simp⟩ = -1 / 2 := by
    change (⊤ : SimpleGraph (Fin 3)).normAdjEigenvalue (2 : Fin 3) = -1 / 2
    rw [normAdjEigenvalue_top_fin_three]; norm_num
  have hnbip : ¬ G.IsBipartite := by
    rw [← hconn.normAdjEigenvalue_last_eq_neg_one_iff (by simp)]
    change G.normAdjEigenvalue ⟨2, by simp⟩ ≠ -1; rw [hmu2]; norm_num
  refine ⟨hconn, hnbip, cheegerConstant_top_fin_three.1, ?_, ?_,
    penultimate_lhs_pos hconn (by simp)⟩
  · change 1 + G.normAdjEigenvalue ⟨1, by simp⟩ = 1 / 2; linarith
  · change 1 + G.normAdjEigenvalue ⟨2, by simp⟩ = 1 / 2; linarith

private lemma cycleGraph_five_cheegerConstant :
    (cycleGraph 5).cheegerConstant = 1 / 2 := by
  let G := cycleGraph 5
  have hdeg : ∀ v : Fin 5, G.degree v = 2 := fun _ ↦ cycleGraph_degree_three_le (n := 2)
  have hub : G.cheegerConstant ≤ 1 / 2 := by
    let S : Finset (Fin 5) := {0, 1}
    have hS : S ∈ G.cheegerCuts := (G.mem_cheegerCuts_iff_of_degree_pos
      (fun v ↦ by simp [hdeg v]) S).mpr
      ⟨⟨0, by simp [S]⟩, fun h ↦ by have hc := congrArg Finset.card h; norm_num [S] at hc⟩
    have hvolS : G.vol S = 4 := by rw [G.vol_def, Finset.sum_pair (by decide), hdeg 0, hdeg 1]
    have hvolSc : G.vol Sᶜ = 6 := by
      have hp := G.vol_add_vol_compl S
      rw [G.vol_def Finset.univ, show ∑ u : Fin 5, G.degree u = 5 * 2 from by simp [hdeg]] at hp
      omega
    have hcut : G.edgeCutCount S = 2 := by rw [G.edgeCutCount_eq_card_filter]; decide
    have hle := G.cheegerConstant_le_edgeExpansion hS
    rw [G.edgeExpansion_def, hcut, hvolS, hvolSc] at hle; norm_num at hle; exact hle
  have hlb : 1 / 2 ≤ G.cheegerConstant := by
    have hconn : G.Connected := connected_cycleGraph_add_one (n := 4)
    obtain ⟨S, hS, hvol_le, heq⟩ := G.exists_edgeExpansion_eq_cheegerConstant
      (G.cheegerCuts_nonempty_of_connected hconn (by simp))
    obtain ⟨hSne, _⟩ := (G.mem_cheegerCuts_iff_of_degree_pos (fun v ↦ by simp [hdeg v]) S).mp hS
    have hvolS : G.vol S = 2 * S.card := by simp [G.vol_def, hdeg, Nat.mul_comm]
    have hvolSc : G.vol Sᶜ = 2 * (5 - S.card) := by
      simp [G.vol_def, hdeg, Finset.card_compl, Nat.mul_comm]
    have hcard_pos : 1 ≤ S.card := hSne.card_pos
    have hcut_ge2 : 2 ≤ G.edgeCutCount S := by
      rcases (show S.card = 1 ∨ S.card = 2 by omega) with hc1 | hc2
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
        rw [G.edgeCutCount_eq_card_filter]; fin_cases a <;> decide
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
        obtain ⟨x, hx_nb, hxb⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {b}) (t := G.neighborFinset a)
          (by rw [Finset.card_singleton, G.card_neighborFinset_eq_degree, hdeg a]; omega)
        obtain ⟨y, hy_nb, hya⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {a}) (t := G.neighborFinset b)
          (by rw [Finset.card_singleton, G.card_neighborFinset_eq_degree, hdeg b]; omega)
        have hadjx : G.Adj a x := (G.mem_neighborFinset a x).mp hx_nb
        have hadjy : G.Adj b y := (G.mem_neighborFinset b y).mp hy_nb
        rw [G.edgeCutCount_eq_card_filter]
        have hsub : ({(a, x), (b, y)} : Finset (Fin 5 × Fin 5)) ⊆
            Finset.univ.filter fun p ↦ p.1 ∈ ({a, b} : Finset (Fin 5)) ∧
              p.2 ∉ ({a, b} : Finset (Fin 5)) ∧ G.Adj p.1 p.2 := fun p hp ↦ by
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
              by simp [hadjx.ne', Finset.notMem_singleton.mp hxb], hadjx⟩
          · rw [Finset.mem_singleton.mp hp']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,
              by simp [Finset.notMem_singleton.mp hya, hadjy.ne'], hadjy⟩
        have hpair : ({(a, x), (b, y)} : Finset (Fin 5 × Fin 5)).card = 2 :=
          Finset.card_pair fun h ↦ hab (Prod.mk.inj h).1
        exact hpair ▸ Finset.card_le_card hsub
    rw [← heq, G.edgeExpansion_def, min_eq_left (Nat.cast_le.mpr hvol_le),
      le_div_iff₀ (by rw [hvolS]; positivity)]
    have hv_le4 : (G.vol S : ℝ) ≤ 4 := by exact_mod_cast (show G.vol S ≤ 4 by omega)
    have hc_ge2 : (2 : ℝ) ≤ G.edgeCutCount S := by exact_mod_cast hcut_ge2
    linarith
  exact le_antisymm hub hlb

/-- Non-degenerate intended-domain witness on the 5-cycle `cycleGraph 5`: `C₅` is connected,
non-bipartite, non-complete (`C₅ ≠ ⊤`), has non-extremal conductance `h(C₅) = 1 / 2 ∈ (0, 1)`,
and satisfies strict positivity of the penultimate eigenvalue lower bound and `1 + μ_n > 0`. -/
theorem penultimate_bound_cycleGraph_five_witness :
    let G := cycleGraph 5
    G.Connected ∧
      ¬ G.IsBipartite ∧
      G ≠ ⊤ ∧
      G.cheegerConstant = 1 / 2 ∧
      0 < ((1 - G.normAdjEigenvalue ⟨1, by simp⟩) ^ 2 / (2 * G.cheegerConstant ^ 2)) *
        (Real.sqrt (1 + G.cheegerConstant ^ 2 / (1 - G.normAdjEigenvalue ⟨1, by simp⟩)) - 1) ^ 2 ∧
      0 < 1 + G.normAdjEigenvalue ⟨3, by simp⟩ ∧
      0 < 1 + G.normAdjEigenvalue ⟨4, by simp⟩ := by
  intro G
  have hconn : G.Connected := connected_cycleGraph_add_one (n := 4)
  have hne_top : G ≠ ⊤ := by simp [G, cycleGraph_eq_top_iff]
  have hnbip : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by decide : G.Adj 0 1)
    have h12 : c 1 ≠ c 2 := c.valid (by decide : G.Adj 1 2)
    have h23 : c 2 ≠ c 3 := c.valid (by decide : G.Adj 2 3)
    have h34 : c 3 ≠ c 4 := c.valid (by decide : G.Adj 3 4)
    have h40 : c 4 ≠ c 0 := c.valid (by decide : G.Adj 4 0)
    have hb : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hb (c 0) with hc0 | hc0 <;> rcases hb (c 1) with hc1 | hc1 <;>
      rcases hb (c 2) with hc2 | hc2 <;> rcases hb (c 3) with hc3 | hc3 <;>
      rcases hb (c 4) with hc4 | hc4 <;> simp_all
  have hlhs_pos := penultimate_lhs_pos hconn (by simp : 2 ≤ Fintype.card (Fin 5))
  have hpen :=
    Connected.one_add_normAdjEigenvalue_penultimate_ge hconn (by simp : 2 ≤ Fintype.card (Fin 5))
  have hlast_ne : G.normAdjEigenvalue ⟨4, by simp⟩ ≠ -1 :=
    fun h4 ↦ hnbip ((hconn.normAdjEigenvalue_last_eq_neg_one_iff (by simp)).mp h4)
  have hlast_pos : 0 < 1 + G.normAdjEigenvalue ⟨4, by simp⟩ := by
    linarith [(G.neg_one_le_normAdjEigenvalue ⟨4, by simp⟩).lt_of_ne' hlast_ne]
  exact ⟨hconn, hnbip, hne_top, cycleGraph_five_cheegerConstant, hlhs_pos,
    hlhs_pos.trans_le hpen, hlast_pos⟩

end Witnesses

end Papers.arxiv_2310_17520
