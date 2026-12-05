module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Beretta, A. Torcinovich, M. Pelillo, "On
   generalized KKT points for the Motzkin-Straus program", arXiv:2305.08519 (v2),
   https://arxiv.org/abs/2305.08519, DOI: https://doi.org/10.1007/s10898-024-01457-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2305_08519.SimplexKKT

/-!
# Parametric Motzkin–Straus Programs: KKT Points, Complement Duality, and Rigidity

Formalizes Sections 3 and 4 of `arXiv:2305.08519v2` (*On Generalized KKT Points for the
Motzkin-Straus Program* by Beretta, Torcinovich, and Pelillo) under standard Lean axioms:

1. **Parametric Motzkin–Straus program (`Papers.arxiv_2305_08519`)**:
   regularized matrix `Papers.arxiv_2305_08519.msMatrix`, quadratic objective
   `Papers.arxiv_2305_08519.msObj`, Lagrangian `Papers.arxiv_2305_08519.msLagrangian`, KKT set
   `Papers.arxiv_2305_08519.kktSet`, generalized KKT set `Papers.arxiv_2305_08519.gkktSet`,
   and nonnegative complementary-slackness equivalence
   `dotProduct_eq_zero_iff_forall_mul_eq_zero_of_nonneg`.
2. **Support characterizations, open-face union, locality, and complement duality**:
   open-face KKT union (`gkktSet_eq_iUnion_relIntKKTSet`,
   `gkktSet_inter_simplexRelInt_eq_relIntKKTSet`,
   `kktSet_inter_simplexRelInt_univ_eq_gkktSet_inter_simplexRelInt_univ`),
   payoff-equality/inequality characterizations (`mem_kktSet_iff`, `mem_gkktSet_iff`),
   induced-subgraph comparison (`mem_gkktSet_of_induce_eq`, `toolEdgeGraph`,
   `toolEdgeGraph_kktSet_sdiff_complete`, `not_forall_kktSet_of_induce_eq`,
   `mem_kktSet_of_induce_eq_of_nonneg_of_not_adj`) and locality (`mem_gkktSet_induce_iff`), and
   complement-graph duality (`kktSet_compl_eq_minSimplexKKTSet`, `gkktSet_compl`,
   `gkktSet_compl_one_half`).
3. **Characteristic vectors, induced regularity, and parameter rigidity**:
   equivalence between `x ∈ gkktSet G c` for a characteristic vector `x` and regularity
   (`∃ d : ℕ, (G.induce (suppFinset x : Set V)).IsRegularOfDegree d`)
   (`IsCharVec.mem_gkktSet_iff`, `charVec_mem_gkktSet_iff`), rigidity of KKT and generalized KKT
   vectors shared across distinct regularization parameters
   (`isCharVec_and_isRegular_of_mem_kktSet_ne`, `isCharVec_and_isRegular_of_mem_gkktSet_ne`), and
   at-most-one-parameter uniqueness for non-characteristic vectors
   (`eq_of_mem_gkktSet_of_not_isCharVec`, `subsingleton_setOf_mem_gkktSet_of_not_isCharVec`).

## Main declarations

* `Papers.arxiv_2305_08519.msMatrix`, `Papers.arxiv_2305_08519.msObj`,
  `Papers.arxiv_2305_08519.msLagrangian`, `Papers.arxiv_2305_08519.kktSet`,
  `Papers.arxiv_2305_08519.gkktSet`,
  `Papers.arxiv_2305_08519.dotProduct_eq_zero_iff_forall_mul_eq_zero_of_nonneg`.
* `Papers.arxiv_2305_08519.gkktSet_eq_iUnion_relIntKKTSet`,
  `Papers.arxiv_2305_08519.kktSet_inter_simplexRelInt_univ_eq_gkktSet_inter_simplexRelInt_univ`,
  `Papers.arxiv_2305_08519.mem_kktSet_iff`, `Papers.arxiv_2305_08519.mem_gkktSet_iff`,
  `Papers.arxiv_2305_08519.gkktSet_inter_simplexRelInt_eq_relIntKKTSet`,
  `Papers.arxiv_2305_08519.mem_gkktSet_of_induce_eq`,
  `Papers.arxiv_2305_08519.toolEdgeGraph`,
  `Papers.arxiv_2305_08519.toolEdgeGraph_kktSet_sdiff_complete`,
  `Papers.arxiv_2305_08519.not_forall_kktSet_of_induce_eq`,
  `Papers.arxiv_2305_08519.mem_kktSet_of_induce_eq_of_nonneg_of_not_adj`,
  `Papers.arxiv_2305_08519.mem_gkktSet_induce_iff`.
* `Papers.arxiv_2305_08519.kktSet_compl_eq_minSimplexKKTSet`,
  `Papers.arxiv_2305_08519.gkktSet_compl`,
  `Papers.arxiv_2305_08519.replicatorField_msMatrix_eq_zero_iff`.
* `Papers.arxiv_2305_08519.iso_isRegularOfDegree_iff`,
  `Papers.arxiv_2305_08519.isRegular_induce_suppFinset_iff`,
  `Papers.arxiv_2305_08519.charVec_mem_gkktSet_iff`,
  `Papers.arxiv_2305_08519.IsCharVec.mem_gkktSet_iff`,
  `Papers.arxiv_2305_08519.isCharVec_and_isRegular_of_mem_kktSet_ne`,
  `Papers.arxiv_2305_08519.isCharVec_and_isRegular_of_mem_gkktSet_ne`,
  `Papers.arxiv_2305_08519.IsCharVec.mem_gkktSet_forall_or_none`,
  `Papers.arxiv_2305_08519.eq_of_mem_gkktSet_of_not_isCharVec`,
  `Papers.arxiv_2305_08519.subsingleton_setOf_mem_gkktSet_of_not_isCharVec`,
  `Papers.arxiv_2305_08519.charVec_univ_mem_kktSet_of_isRegular`.

## Source correspondence

Corresponds to `0_main.tex`:
* `\label{sec:param_ms}`, `\label{prog:ms-c}`: `msMatrix`, `msObj`, `msLagrangian`.
* `\label{def:kkt}`, `\label{eq:gkkt-sys}`: `kktSet`, `gkktSet`,
  `dotProduct_eq_zero_iff_forall_mul_eq_zero_of_nonneg`, `mem_kktSet_iff_exists_multipliers`,
  `mem_gkktSet_iff_exists_multipliers`, `kktSet_subset_gkktSet`.
* `\label{prop:gkkt-prog}`, `\label{eq:bigcup-equiv}`:
  `gkktSet_eq_iUnion_relIntKKTSet`, `mem_gkktSet_iff_mem_relIntKKTSet`,
  `gkktSet_inter_simplexRelInt_eq_relIntKKTSet`,
  `kktSet_inter_simplexRelInt_univ_eq_gkktSet_inter_simplexRelInt_univ`.
* `\label{prop:kkt}`, `\label{prog:ms-c-compl}`:
  `msMatrix_const_on_supp_iff_eq_msObj`, `mem_kktSet_iff_of_mem_stdSimplexVec`, `mem_kktSet_iff`,
  `mem_gkktSet_iff_of_mem_stdSimplexVec`, `mem_gkktSet_iff`, `mem_gkktSet_iff_exists_const`.
* `\label{thm:tool}`, `\label{i:tool:upgrade}`:
  `mem_gkktSet_of_induce_eq`, `toolEdgeGraph`, `toolEdgeGraph_kktSet_sdiff_complete`,
  `not_forall_kktSet_of_induce_eq`, `mem_kktSet_of_induce_eq_of_nonneg_of_not_adj`,
  `mem_gkktSet_induce_iff`.
* `\label{prop:complement}`, `\label{prog:ms-c-min}`: `kktSet_compl_eq_minSimplexKKTSet`,
  `gkktSet_compl`, `gkktSet_compl_one_half`.
* `\label{sec:char_vec}`,
  `\label{prop:one-at-most}`: `charVec_mem_gkktSet_iff`, `IsCharVec.mem_gkktSet_iff`,
  `isCharVec_and_isRegular_of_mem_kktSet_ne`, `isCharVec_and_isRegular_of_mem_gkktSet_ne`,
  `IsCharVec.mem_gkktSet_forall_or_none`, `eq_of_mem_gkktSet_of_not_isCharVec`,
  `subsingleton_setOf_mem_gkktSet_of_not_isCharVec`, `charVec_univ_mem_kktSet_of_isRegular`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08519

open SimpleGraph Function
open scoped Finset Matrix

section InduceRegularity

/-- Graph isomorphisms preserve `SimpleGraph.IsRegularOfDegree`. -/
theorem iso_isRegularOfDegree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) {d : ℕ} :
    G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d := by
  refine ⟨fun hd w ↦ ?_, fun hd v ↦ ?_⟩
  · simpa [e.apply_symm_apply] using (e.degree_eq (e.symm w)).trans (hd (e.symm w))
  · exact (e.degree_eq v).symm.trans (hd (e v))

theorem isRegular_induce_suppFinset_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) [(G.induce (Function.support x)).LocallyFinite] :
    (∃ d : ℕ, (G.induce (suppFinset x : Set V)).IsRegularOfDegree d) ↔
      ∃ d : ℕ, (G.induce (Function.support x)).IsRegularOfDegree d := by
  have hbij : Set.BijOn (SimpleGraph.Iso.refl : G ≃g G) (suppFinset x : Set V)
      (Function.support x) := by rw [coe_suppFinset]; exact Set.bijOn_id _
  exact exists_congr fun _ ↦
    iso_isRegularOfDegree_iff ((SimpleGraph.Iso.refl : G ≃g G).induce hbij)

end InduceRegularity

/-! ### 1. Regularized Motzkin–Straus Matrix and Objective -/

section MSMatrix

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The regularized Motzkin–Straus matrix `A + c • I` of `G` at parameter `c : ℝ`. -/
@[expose] def msMatrix (c : ℝ) : Matrix V V ℝ := G.adjMatrix ℝ + c • (1 : Matrix V V ℝ)

theorem msMatrix_def (c : ℝ) : msMatrix G c = G.adjMatrix ℝ + c • (1 : Matrix V V ℝ) := rfl

@[simp, grind =]
theorem msMatrix_apply (c : ℝ) (i j : V) :
    msMatrix G c i j = (if G.Adj i j then 1 else 0) + if i = j then c else 0 := by
  simp [msMatrix_def, Matrix.one_apply]

theorem msMatrix_apply_self (c : ℝ) (i : V) : msMatrix G c i i = c := by simp

theorem msMatrix_apply_of_ne (c : ℝ) {i j : V} (hij : i ≠ j) :
    msMatrix G c i j = if G.Adj i j then 1 else 0 := by simp [hij]

@[simp]
theorem msMatrix_zero : msMatrix G 0 = G.adjMatrix ℝ := by simp [msMatrix_def]

theorem isSymm_msMatrix (c : ℝ) : (msMatrix G c).IsSymm := by
  ext i j; simp [G.adj_comm, eq_comm]

theorem msMatrix_compl_apply (c : ℝ) (i j : V) :
    msMatrix Gᶜ c i j = 1 - msMatrix G (1 - c) i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · by_cases hadj : G.Adj i j <;> simp [hij, hadj]

end MSMatrix

/-! ### 2. KKT and Generalized KKT Sets of the Parametric Motzkin–Straus Program -/

/-- Under nonnegativity `0 ≤ x` and `0 ≤ μ`, scalar complementary slackness `μ ⬝ᵥ x = 0` is
equivalent to componentwise complementary slackness `∀ i, μ i * x i = 0`. -/
theorem dotProduct_eq_zero_iff_forall_mul_eq_zero_of_nonneg {V : Type*} [Fintype V]
    {x μ : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hμ : ∀ i, 0 ≤ μ i) :
    μ ⬝ᵥ x = 0 ↔ ∀ i, μ i * x i = 0 := by
  simp only [dotProduct]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hμ i) (hx i)).trans (by simp)

section MSProgram

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem msMatrix_mulVec_apply (c : ℝ) (x : V → ℝ) (i : V) :
    (msMatrix G c *ᵥ x) i = (∑ j ∈ G.neighborFinset i, x j) + c * x i := by
  simp [msMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- The parametric Motzkin–Straus quadratic objective `f_c(x) = x ⬝ᵥ (msMatrix G c *ᵥ x)`. -/
@[expose] def msObj (c : ℝ) (x : V → ℝ) : ℝ := quadFormObj (msMatrix G c) x

theorem msObj_def (c : ℝ) (x : V → ℝ) : msObj G c x = quadFormObj (msMatrix G c) x := rfl

theorem msObj_eq_dotProduct (c : ℝ) (x : V → ℝ) : msObj G c x = x ⬝ᵥ (msMatrix G c *ᵥ x) := rfl

theorem msObj_eq_adjMatrix_add_dotProduct (c : ℝ) (x : V → ℝ) :
    msObj G c x = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) + c * (x ⬝ᵥ x) := by
  simp [msObj_eq_dotProduct, msMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul]

theorem continuous_msObj (c : ℝ) : Continuous (msObj G c) :=
  continuous_quadFormObj (msMatrix G c)

/-- The Lagrangian `f_c(x) + μ₀ * ((∑ i, x i) - 1) + μ ⬝ᵥ x` of the parametric Motzkin–Straus
program. -/
@[expose] def msLagrangian (c : ℝ) (x : V → ℝ) (μ₀ : ℝ) (μ : V → ℝ) : ℝ :=
  quadLagrangian (msMatrix G c) x μ₀ μ

theorem msLagrangian_def (c : ℝ) (x : V → ℝ) (μ₀ : ℝ) (μ : V → ℝ) :
    msLagrangian G c x μ₀ μ = quadLagrangian (msMatrix G c) x μ₀ μ := rfl

@[simp, grind =]
theorem msLagrangian_apply (c : ℝ) (x : V → ℝ) (μ₀ : ℝ) (μ : V → ℝ) :
    msLagrangian G c x μ₀ μ = msObj G c x + μ₀ * ((∑ i, x i) - 1) + μ ⬝ᵥ x := rfl

theorem fderiv_msLagrangian_eq_zero_iff {c : ℝ} {x : V → ℝ} {μ₀ : ℝ} {μ : V → ℝ} :
    fderiv ℝ (fun z ↦ msLagrangian G c z μ₀ μ) x = 0 ↔
      2 • (msMatrix G c *ᵥ x) + μ₀ • (fun _ : V ↦ (1 : ℝ)) + μ = 0 :=
  fderiv_quadLagrangian_eq_zero_iff (isSymm_msMatrix G c)

/-- The set `KKT_G(c)` of Karush–Kuhn–Tucker points of the parametric Motzkin–Straus maximization
program `max_{x ∈ Δ(V)} f_c(x)`. -/
@[expose] def kktSet (c : ℝ) : Set (V → ℝ) :=
  {x : V → ℝ | ∃ (μ₀ : ℝ) (μ : V → ℝ),
    fderiv ℝ (fun z ↦ msLagrangian G c z μ₀ μ) x = 0 ∧
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, μ i * x i = 0) ∧ (∀ i, 0 ≤ μ i)}

theorem kktSet_def (c : ℝ) :
    kktSet G c = {x : V → ℝ | ∃ (μ₀ : ℝ) (μ : V → ℝ),
      fderiv ℝ (fun z ↦ msLagrangian G c z μ₀ μ) x = 0 ∧
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, μ i * x i = 0) ∧
      (∀ i, 0 ≤ μ i)} := rfl

/-- Multiplier characterization of membership in `kktSet G c`. -/
theorem mem_kktSet_iff_exists_multipliers {c : ℝ} {x : V → ℝ} :
    x ∈ kktSet G c ↔ ∃ (μ₀ : ℝ) (μ : V → ℝ),
      fderiv ℝ (fun z ↦ msLagrangian G c z μ₀ μ) x = 0 ∧
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, μ i * x i = 0) ∧
      (∀ i, 0 ≤ μ i) := Iff.rfl

theorem mem_stdSimplexVec_of_mem_kktSet {c : ℝ} {x : V → ℝ} (hx : x ∈ kktSet G c) :
    x ∈ stdSimplexVec V := by
  obtain ⟨_, _, _, hsum, hnn, _, _⟩ := hx
  exact mem_stdSimplexVec_iff.mpr ⟨hnn, by simpa [dotProduct] using hsum⟩

/-- The set `gKKT_G(c)` of generalized Karush–Kuhn–Tucker points of the parametric Motzkin–Straus
program (omitting the multiplier nonnegativity condition `0 ≤ μ`). -/
@[expose] def gkktSet (c : ℝ) : Set (V → ℝ) :=
  {x : V → ℝ | ∃ (μ₀ : ℝ) (μ : V → ℝ),
    fderiv ℝ (fun z ↦ msLagrangian G c z μ₀ μ) x = 0 ∧
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, μ i * x i = 0)}

theorem gkktSet_def (c : ℝ) :
    gkktSet G c = {x : V → ℝ | ∃ (μ₀ : ℝ) (μ : V → ℝ),
      fderiv ℝ (fun z ↦ msLagrangian G c z μ₀ μ) x = 0 ∧
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, μ i * x i = 0)} := rfl

theorem mem_gkktSet_iff_exists_multipliers {c : ℝ} {x : V → ℝ} :
    x ∈ gkktSet G c ↔ ∃ (μ₀ : ℝ) (μ : V → ℝ),
      fderiv ℝ (fun z ↦ msLagrangian G c z μ₀ μ) x = 0 ∧
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ x = 1 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, μ i * x i = 0) := Iff.rfl

theorem mem_stdSimplexVec_of_mem_gkktSet {c : ℝ} {x : V → ℝ} (hx : x ∈ gkktSet G c) :
    x ∈ stdSimplexVec V := by
  obtain ⟨_, _, _, hsum, hnn, _⟩ := hx
  exact mem_stdSimplexVec_iff.mpr ⟨hnn, by simpa [dotProduct] using hsum⟩

/-- Every KKT point of `G` at `c` is a generalized KKT point of `G` at `c`. -/
theorem kktSet_subset_gkktSet (c : ℝ) : kktSet G c ⊆ gkktSet G c :=
  fun _ ⟨μ₀, μ, hf, h1, hnn, hcomp, _⟩ ↦ ⟨μ₀, μ, hf, h1, hnn, hcomp⟩

/-- Generalized KKT points in the open full simplex `int(Δ(V))` are genuine KKT points. -/
theorem gkktSet_inter_simplexRelInt_univ_subset_kktSet (c : ℝ) :
    gkktSet G c ∩ simplexRelInt (Finset.univ : Finset V) ⊆ kktSet G c := by
  rintro x ⟨⟨μ₀, μ, hf, h1, hnn, hcomp⟩, hrel⟩
  obtain ⟨_, hsupp⟩ := mem_simplexRelInt_iff.mp hrel
  refine ⟨μ₀, μ, hf, h1, hnn, hcomp, fun i ↦ ?_⟩
  have hxi : x i ≠ 0 := mem_suppFinset_iff.mp (hsupp.symm ▸ Finset.mem_univ i)
  rw [(mul_eq_zero.mp (hcomp i)).resolve_right hxi]

/-- Generalized KKT points coincide with open-face KKT points on `int(Δ(supp(x)))`. -/
theorem mem_gkktSet_iff_mem_relIntKKTSet {c : ℝ} {x : V → ℝ} :
    x ∈ gkktSet G c ↔
      x ∈ stdSimplexVec V ∧ x ∈ relIntKKTSet (msMatrix G c) (suppFinset x) := by
  rw [mem_relIntKKTSet_iff_exists_multipliers, mem_simplexRelInt_iff]
  constructor
  · intro hx
    have hxs : x ∈ stdSimplexVec V := mem_stdSimplexVec_of_mem_gkktSet G hx
    obtain ⟨μ₀, μ, hf, _, _, hcomp⟩ := hx
    exact ⟨hxs, ⟨hxs, rfl⟩, μ₀, μ,
      fun i hi ↦ (mul_eq_zero.mp (hcomp i)).resolve_right (mem_suppFinset_iff.mp hi), hf⟩
  · rintro ⟨hxs, _, μ₀, μ, hμS, hf⟩
    refine ⟨μ₀, μ, hf, one_dotProduct_eq_one_of_mem_stdSimplexVec hxs,
      nonneg_of_mem_stdSimplexVec hxs, fun i ↦ ?_⟩
    by_cases hi : i ∈ suppFinset x
    · simp [hμS i hi]
    · simp [notMem_suppFinset_iff.mp hi]

/-- On `simplexRelInt S`, `gkktSet G c` coincides with `relIntKKTSet (msMatrix G c) S`. -/
theorem gkktSet_inter_simplexRelInt_eq_relIntKKTSet (c : ℝ) (S : Finset V) :
    gkktSet G c ∩ simplexRelInt S = relIntKKTSet (msMatrix G c) S := by
  ext x
  refine ⟨fun ⟨hgkkt, hrel⟩ ↦ ?_, fun hrel ↦ ?_⟩
  · have h := ((mem_gkktSet_iff_mem_relIntKKTSet G).mp hgkkt).2
    rwa [(mem_simplexRelInt_iff.mp hrel).2] at h
  · have hxrel : x ∈ simplexRelInt S := (mem_relIntKKTSet_iff_exists_multipliers.mp hrel).1
    obtain ⟨hxs, hsupp⟩ := mem_simplexRelInt_iff.mp hxrel
    exact ⟨(mem_gkktSet_iff_mem_relIntKKTSet G).mpr ⟨hxs, by rwa [hsupp]⟩, hxrel⟩

/-- **Open-face union decomposition of generalized KKT points**: `gkktSet G c` equals the union of
open-face KKT sets `relIntKKTSet (msMatrix G c) S` over all nonempty `S : Finset V`. -/
theorem gkktSet_eq_iUnion_relIntKKTSet (c : ℝ) :
    gkktSet G c = ⋃ (S : Finset V) (_ : S.Nonempty), relIntKKTSet (msMatrix G c) S := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxs, hrel⟩ := (mem_gkktSet_iff_mem_relIntKKTSet G).mp hx
    exact Set.mem_iUnion₂.mpr ⟨suppFinset x, suppFinset_nonempty_of_mem_stdSimplexVec hxs, hrel⟩
  · intro hx
    obtain ⟨S, _, hrel⟩ := Set.mem_iUnion₂.mp hx
    exact (gkktSet_inter_simplexRelInt_eq_relIntKKTSet G c S ▸ hrel).1

/-- On the open full simplex `simplexRelInt Finset.univ`, `kktSet G c` and `gkktSet G c`
coincide. -/
theorem kktSet_inter_simplexRelInt_univ_eq_gkktSet_inter_simplexRelInt_univ (c : ℝ) :
    kktSet G c ∩ simplexRelInt (Finset.univ : Finset V) =
      gkktSet G c ∩ simplexRelInt (Finset.univ : Finset V) :=
  Set.Subset.antisymm (Set.inter_subset_inter_left _ (kktSet_subset_gkktSet G c))
    (Set.subset_inter (gkktSet_inter_simplexRelInt_univ_subset_kktSet G c) Set.inter_subset_right)

theorem mem_gkktSet_of_isMaxOn_simplexFace {c : ℝ} {S : Finset V} {z : V → ℝ}
    (hz : z ∈ simplexRelInt S) (hmax : IsMaxOn (msObj G c) (simplexFace S) z) :
    z ∈ gkktSet G c := by
  have hrel : z ∈ relIntKKTSet (msMatrix G c) S :=
    mem_relIntKKTSet_of_isMaxOn_simplexFace (isSymm_msMatrix G c) hz hmax
  exact (gkktSet_inter_simplexRelInt_eq_relIntKKTSet G c S ▸ hrel).1

/-- Constancy of `(msMatrix G c *ᵥ x)` on `suppFinset x` is equivalent to equality with
`msObj G c x` on `suppFinset x` for every `x ∈ stdSimplexVec V`. -/
theorem msMatrix_const_on_supp_iff_eq_msObj {c : ℝ} {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    (∀ i ∈ suppFinset x, ∀ j ∈ suppFinset x,
      (msMatrix G c *ᵥ x) i = (msMatrix G c *ᵥ x) j) ↔
      ∀ i ∈ suppFinset x, (msMatrix G c *ᵥ x) i = msObj G c x := by
  refine ⟨fun hconst ↦ ?_, fun heq i hi j hj ↦ (heq i hi).trans (heq j hj).symm⟩
  obtain ⟨j₀, hj₀⟩ := suppFinset_nonempty_of_mem_stdSimplexVec hx
  have hobj : msObj G c x = (msMatrix G c *ᵥ x) j₀ :=
    quadFormObj_eq_of_const_on_suppFinset hx fun i hi ↦ hconst i hi j₀ hj₀
  exact fun i hi ↦ (hconst i hi j₀ hj₀).trans hobj.symm

/-- **KKT support characterization** on `stdSimplexVec V`: `x ∈ kktSet G c` iff
`(msMatrix G c *ᵥ x)` equals `msObj G c x` on `suppFinset x` and is bounded above by
`msObj G c x` outside `suppFinset x`. -/
theorem mem_kktSet_iff_of_mem_stdSimplexVec {c : ℝ} {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    x ∈ kktSet G c ↔
      (∀ i ∈ suppFinset x, (msMatrix G c *ᵥ x) i = msObj G c x) ∧
      (∀ i ∉ suppFinset x, (msMatrix G c *ᵥ x) i ≤ msObj G c x) := by
  constructor
  · rintro ⟨μ₀, μ, hfderiv, _, _, hcomp, hμnn⟩
    rw [fderiv_msLagrangian_eq_zero_iff G] at hfderiv
    have hsupp : ∀ i ∈ suppFinset x, (msMatrix G c *ᵥ x) i = -μ₀ / 2 := by
      intro i hi
      have hμi : μ i = 0 := (mul_eq_zero.mp (hcomp i)).resolve_right (mem_suppFinset_iff.mp hi)
      have hfi := congrFun hfderiv i
      simp only [Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul, mul_one, Pi.zero_apply, hμi,
        add_zero] at hfi
      linarith
    have hlam : msObj G c x = -μ₀ / 2 := quadFormObj_eq_of_const_on_suppFinset hx hsupp
    refine ⟨fun i hi ↦ (hsupp i hi).trans hlam.symm, fun i _ ↦ ?_⟩
    have hfi := congrFun hfderiv i
    simp only [Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul, mul_one, Pi.zero_apply] at hfi
    rw [hlam]; linarith [hμnn i]
  · rintro ⟨hsupp, hnot⟩
    set lam : ℝ := msObj G c x
    refine ⟨-2 * lam, fun i ↦ 2 * (lam - (msMatrix G c *ᵥ x) i), ?_,
      one_dotProduct_eq_one_of_mem_stdSimplexVec hx, nonneg_of_mem_stdSimplexVec hx,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [fderiv_msLagrangian_eq_zero_iff G]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, two_nsmul, smul_eq_mul, mul_one,
        Pi.zero_apply]; ring
    · by_cases hi : i ∈ suppFinset x
      · simp [hsupp i hi, lam]
      · simp [notMem_suppFinset_iff.mp hi]
    · by_cases hi : i ∈ suppFinset x
      · simp [hsupp i hi, lam]
      · linarith [hnot i hi]

/-- **KKT support characterization**: `x ∈ kktSet G c` iff `x ∈ stdSimplexVec V`,
`(msMatrix G c *ᵥ x) i = msObj G c x` on `suppFinset x`, and `(msMatrix G c *ᵥ x) i ≤ msObj G c x`
outside `suppFinset x`. -/
theorem mem_kktSet_iff {c : ℝ} {x : V → ℝ} :
    x ∈ kktSet G c ↔
      x ∈ stdSimplexVec V ∧
      (∀ i ∈ suppFinset x, (msMatrix G c *ᵥ x) i = msObj G c x) ∧
      (∀ i ∉ suppFinset x, (msMatrix G c *ᵥ x) i ≤ msObj G c x) :=
  ⟨fun hx ↦ ⟨mem_stdSimplexVec_of_mem_kktSet G hx,
      ((mem_kktSet_iff_of_mem_stdSimplexVec G (mem_stdSimplexVec_of_mem_kktSet G hx)).mp hx)⟩,
    fun ⟨hx, h⟩ ↦ (mem_kktSet_iff_of_mem_stdSimplexVec G hx).mpr h⟩

/-- **Generalized KKT support characterization** on `stdSimplexVec V`: `x ∈ gkktSet G c` iff
`(msMatrix G c *ᵥ x) i = msObj G c x` for all `i ∈ suppFinset x`. -/
theorem mem_gkktSet_iff_of_mem_stdSimplexVec {c : ℝ} {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    x ∈ gkktSet G c ↔ ∀ i ∈ suppFinset x, (msMatrix G c *ᵥ x) i = msObj G c x := by
  rw [mem_gkktSet_iff_mem_relIntKKTSet G,
    mem_relIntKKTSet_iff_eq_quadFormObj (isSymm_msMatrix G c)]
  simp [hx, msObj_def]

/-- **Generalized KKT support characterization**: `x ∈ gkktSet G c` iff `x ∈ stdSimplexVec V` and
`(msMatrix G c *ᵥ x) i = msObj G c x` on `suppFinset x`. -/
theorem mem_gkktSet_iff {c : ℝ} {x : V → ℝ} :
    x ∈ gkktSet G c ↔
      x ∈ stdSimplexVec V ∧ ∀ i ∈ suppFinset x, (msMatrix G c *ᵥ x) i = msObj G c x :=
  ⟨fun hx ↦ ⟨mem_stdSimplexVec_of_mem_gkktSet G hx,
      ((mem_gkktSet_iff_of_mem_stdSimplexVec G (mem_stdSimplexVec_of_mem_gkktSet G hx)).mp hx)⟩,
    fun ⟨hx, h⟩ ↦ (mem_gkktSet_iff_of_mem_stdSimplexVec G hx).mpr h⟩

/-- Existential-constant characterization of `gkktSet G c`. -/
theorem mem_gkktSet_iff_exists_const {c : ℝ} {x : V → ℝ} :
    x ∈ gkktSet G c ↔
      x ∈ stdSimplexVec V ∧ ∃ lam : ℝ, ∀ i ∈ suppFinset x, (msMatrix G c *ᵥ x) i = lam := by
  rw [mem_gkktSet_iff_mem_relIntKKTSet G, mem_relIntKKTSet_iff (isSymm_msMatrix G c)]
  simp

theorem msMatrix_mulVec_eq_of_supp_subset {c : ℝ} {S : Finset V} {x : V → ℝ}
    (hsupp : suppFinset x ⊆ S) (u : ↥(S : Set V)) :
    (msMatrix (G.induce (S : Set V)) c *ᵥ fun w : ↥(S : Set V) ↦ x w) u =
      (msMatrix G c *ᵥ x) u := by
  calc
    (msMatrix (G.induce (S : Set V)) c *ᵥ fun w : ↥(S : Set V) ↦ x w) u
        = ∑ w : ↥(S : Set V), msMatrix G c u w * x w :=
          Finset.sum_congr rfl fun w _ ↦ by simp [msMatrix_apply]
    _ = ∑ j ∈ S, msMatrix G c u j * x j := Finset.sum_coe_sort S (fun j ↦ msMatrix G c u j * x j)
    _ = ∑ j : V, msMatrix G c u j * x j := by
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
          simp [notMem_suppFinset_iff.mp fun hj ↦ hjS (hsupp hj)]
    _ = (msMatrix G c *ᵥ x) u := rfl

/-- **Induced-subgraph locality of generalized KKT points**: if `suppFinset x ⊆ S`, then `x`
belongs to `gkktSet G c` if and only if its restriction to `S` belongs to
`gkktSet (G.induce (S : Set V)) c`. -/
theorem mem_gkktSet_induce_iff {c : ℝ} {S : Finset V} {x : V → ℝ} (hsupp : suppFinset x ⊆ S) :
    (fun u : ↥(S : Set V) ↦ x u) ∈ gkktSet (G.induce (S : Set V)) c ↔ x ∈ gkktSet G c := by
  rw [mem_gkktSet_iff_exists_const (G.induce (S : Set V)), mem_gkktSet_iff_exists_const G]
  have hsum_eq : ∑ u : ↥(S : Set V), x u = ∑ j : V, x j :=
    (Finset.sum_coe_sort S x).trans <| Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦
      notMem_suppFinset_iff.mp fun hj ↦ hjS (hsupp hj)
  have hsimp : ((fun u : ↥(S : Set V) ↦ x u) ∈ stdSimplexVec ↥(S : Set V)) ↔
      x ∈ stdSimplexVec V := by
    rw [mem_stdSimplexVec_iff, mem_stdSimplexVec_iff, hsum_eq]
    refine and_congr_left' ⟨fun h j ↦ ?_, fun h u ↦ h u⟩
    by_cases hjS : j ∈ S
    · exact h ⟨j, hjS⟩
    · simp [notMem_suppFinset_iff.mp fun hj ↦ hjS (hsupp hj)]
  rw [hsimp]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, fun i hi ↦ ?_⟩
    have hiS : i ∈ S := hsupp hi
    have hu : (⟨i, hiS⟩ : ↥(S : Set V)) ∈ suppFinset (fun u : ↥(S : Set V) ↦ x u) := by
      simpa using hi
    rw [← msMatrix_mulVec_eq_of_supp_subset G hsupp ⟨i, hiS⟩]; exact hlam ⟨i, hiS⟩ hu
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, fun u hu ↦ ?_⟩
    have hiu : (u : V) ∈ suppFinset x := by simpa using hu
    rw [msMatrix_mulVec_eq_of_supp_subset G hsupp u]; exact hlam u hiu

end MSProgram

section InduceComparison

theorem msMatrix_mulVec_eq_of_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G' G'' : SimpleGraph V} [DecidableRel G'.Adj] [DecidableRel G''.Adj]
    {c : ℝ} {S : Finset V} {x : V → ℝ}
    (hind : G'.induce (S : Set V) = G''.induce (S : Set V))
    (hsupp : suppFinset x ⊆ S) {i : V} (hi : i ∈ S) :
    (msMatrix G' c *ᵥ x) i = (msMatrix G'' c *ᵥ x) i := by
  have hadj : ∀ j ∈ S, G'.Adj i j ↔ G''.Adj i j := fun j hj ↦ by
    simpa [SimpleGraph.induce_adj] using
      congrArg (fun H : SimpleGraph ↥(S : Set V) ↦ H.Adj ⟨i, hi⟩ ⟨j, hj⟩) hind
  calc
    (msMatrix G' c *ᵥ x) i = ∑ j : V, msMatrix G' c i j * x j := rfl
    _ = ∑ j ∈ S, msMatrix G' c i j * x j :=
          (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by
            simp [notMem_suppFinset_iff.mp fun hj ↦ hjS (hsupp hj)]).symm
    _ = ∑ j ∈ S, msMatrix G'' c i j * x j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [msMatrix_apply, hadj j hj]
    _ = ∑ j : V, msMatrix G'' c i j * x j :=
          Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by
            simp [notMem_suppFinset_iff.mp fun hj ↦ hjS (hsupp hj)]
    _ = (msMatrix G'' c *ᵥ x) i := rfl

theorem mem_gkktSet_of_induce_eq_of_supp_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G' G'' : SimpleGraph V} [DecidableRel G'.Adj] [DecidableRel G''.Adj]
    {c : ℝ} {S : Finset V} {x : V → ℝ}
    (hind : G'.induce (S : Set V) = G''.induce (S : Set V))
    (hsupp : suppFinset x ⊆ S) (hx : x ∈ gkktSet G' c) : x ∈ gkktSet G'' c := by
  rw [mem_gkktSet_iff_exists_const G'] at hx
  rw [mem_gkktSet_iff_exists_const G'']
  rcases hx with ⟨hxstd, lam, hlam⟩
  refine ⟨hxstd, lam, fun i hi ↦ ?_⟩
  rw [← msMatrix_mulVec_eq_of_induce_eq hind hsupp (hsupp hi)]
  exact hlam i hi

/-- **Induced-subgraph invariance of generalized KKT points**: if `G'[S] = G''[S]` and
`suppFinset x = S`, then `x ∈ gkktSet G' c` implies `x ∈ gkktSet G'' c`. -/
theorem mem_gkktSet_of_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G' G'' : SimpleGraph V} [DecidableRel G'.Adj] [DecidableRel G''.Adj]
    {c : ℝ} {S : Finset V} {x : V → ℝ}
    (hind : G'.induce (S : Set V) = G''.induce (S : Set V))
    (hsupp : suppFinset x = S) (hx : x ∈ gkktSet G' c) : x ∈ gkktSet G'' c :=
  mem_gkktSet_of_induce_eq_of_supp_subset hind hsupp.subset hx

/-- Three-vertex graph with the single edge `{0, 1}` and isolated vertex `2`, used in the
witness for `\label{thm:tool}` `\label{i:tool:kkt}`. -/
@[expose] def toolEdgeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm := ⟨fun _ _ _ ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

theorem toolEdgeGraph_def :
    toolEdgeGraph =
      { Adj := fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
        symm := ⟨fun _ _ _ ↦ by tauto⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ } := rfl

@[simp, grind =]
theorem toolEdgeGraph_adj (i j : Fin 3) :
    toolEdgeGraph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := Iff.rfl

instance instDecidableRelToolEdgeGraphAdj : DecidableRel toolEdgeGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))

/-- **KKT non-invariance witness**: on `Fin 3` with
`S = {0, 1}`, `toolEdgeGraph[S] = K₃[S]` and `x = ![1 / 2, 1 / 2, 0]` belongs to
`kktSet toolEdgeGraph c \ kktSet ⊤ c` for every `c ∈ [-1, 1)`. -/
theorem toolEdgeGraph_kktSet_sdiff_complete {c : ℝ} (hc : c ∈ Set.Ico (-1 : ℝ) 1) :
    let x : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    toolEdgeGraph.induce (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) =
        (⊤ : SimpleGraph (Fin 3)).induce (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∧
      suppFinset x = {0, 1} ∧
      x ∈ kktSet toolEdgeGraph c ∧
      x ∉ kktSet (⊤ : SimpleGraph (Fin 3)) c := by
  intro x
  have hind : toolEdgeGraph.induce (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) =
      (⊤ : SimpleGraph (Fin 3)).induce (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [SimpleGraph.induce_adj, toolEdgeGraph_adj, SimpleGraph.top_adj, ne_eq,
      Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj ⊢
    fin_cases i <;> fin_cases j <;> simp_all
  have hsupp : suppFinset x = {0, 1} := by
    ext i; rw [mem_suppFinset_iff]; fin_cases i <;> norm_num [x]
  have hx_std : x ∈ stdSimplexVec (Fin 3) := by
    rw [mem_stdSimplexVec_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three, x]; norm_num⟩
    fin_cases i <;> norm_num [x]
  have hmul_edge : ∀ i : Fin 3, (msMatrix toolEdgeGraph c *ᵥ x) i =
      if i = 2 then 0 else (c + 1) / 2 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, msMatrix_apply, toolEdgeGraph_adj]
    fin_cases i <;> norm_num [x] <;> ring
  have hobj_edge : msObj toolEdgeGraph c x = (c + 1) / 2 := by
    simp only [msObj_eq_dotProduct, dotProduct, Fin.sum_univ_three, hmul_edge]
    norm_num [x]; ring
  have hx_edge : x ∈ kktSet toolEdgeGraph c := by
    rw [mem_kktSet_iff_of_mem_stdSimplexVec toolEdgeGraph hx_std]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hsupp] at hi
      have hi2 : i ≠ 2 := by rcases Finset.mem_insert.mp hi with rfl | h <;> simp_all
      simp [hmul_edge i, hi2, hobj_edge]
    · rw [hsupp] at hi
      have hi2 : i = 2 := by fin_cases i <;> simp_all
      rw [hmul_edge i, ite_eq_left_iff.mpr fun h ↦ absurd hi2 h, hobj_edge]
      linarith [hc.1]
  have hx_not_top : x ∉ kktSet (⊤ : SimpleGraph (Fin 3)) c := by
    intro hmem
    have htop := (mem_kktSet_iff_of_mem_stdSimplexVec (⊤ : SimpleGraph (Fin 3)) hx_std).mp hmem
    have h0 : 0 ∈ suppFinset x := by rw [hsupp]; simp
    have h2 : (2 : Fin 3) ∉ suppFinset x := by rw [hsupp]; simp
    have hmul0 : (msMatrix (⊤ : SimpleGraph (Fin 3)) c *ᵥ x) 0 = (c + 1) / 2 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, msMatrix_apply,
        SimpleGraph.top_adj]
      norm_num [x]; ring
    have hmul2 : (msMatrix (⊤ : SimpleGraph (Fin 3)) c *ᵥ x) 2 = 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, msMatrix_apply,
        SimpleGraph.top_adj]
      norm_num [x]
    have hle := htop.2 2 h2
    rw [← htop.1 0 h0, hmul0, hmul2] at hle
    linarith [hc.2]
  exact ⟨hind, hsupp, hx_edge, hx_not_top⟩

/-- **Universal KKT non-invariance under induced-subgraph equality**: for every parameter `c : ℝ`,
`G'[S] = G''[S]` and `suppFinset x = S` do not guarantee `x ∈ kktSet G' c → x ∈ kktSet G'' c`. -/
theorem not_forall_kktSet_of_induce_eq (c : ℝ) :
    ¬ ∀ {V : Type} [Fintype V] [DecidableEq V] (G' G'' : SimpleGraph V)
      [DecidableRel G'.Adj] [DecidableRel G''.Adj] (S : Finset V) (x : V → ℝ),
      S.Nonempty → G'.induce (S : Set V) = G''.induce (S : Set V) →
      suppFinset x = S → x ∈ kktSet G' c → x ∈ kktSet G'' c := by
  intro hforall
  by_cases hc : 0 ≤ c
  · set k : ℕ := Nat.floor c + 2
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    let S : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
    have hlast_ne0 : Fin.last k ≠ (0 : Fin (k + 1)) := by
      intro h; have := congrArg Fin.val h; simp [k] at this
    have h0mem : (0 : Fin (k + 1)) ∈ S :=
      Finset.mem_erase.mpr ⟨hlast_ne0.symm, Finset.mem_univ 0⟩
    have hS_ne : S.Nonempty := ⟨0, h0mem⟩
    have hS_card : S.card = k := by simp [S]
    let x : Fin (k + 1) → ℝ := charVec S
    have hx_std : x ∈ stdSimplexVec (Fin (k + 1)) := charVec_mem_stdSimplexVec hS_ne
    have hx_supp : suppFinset x = S := suppFinset_charVec hS_ne
    let G'' : SimpleGraph (Fin (k + 1)) :=
      { Adj := fun i j ↦ (i = Fin.last k ∧ j ≠ Fin.last k) ∨
          (j = Fin.last k ∧ i ≠ Fin.last k)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ }
    let : DecidableRel G''.Adj :=
      fun i j ↦ inferInstanceAs (Decidable ((i = Fin.last k ∧ j ≠ Fin.last k) ∨
        (j = Fin.last k ∧ i ≠ Fin.last k)))
    have hind : (⊥ : SimpleGraph (Fin (k + 1))).induce (S : Set (Fin (k + 1))) =
        G''.induce (S : Set (Fin (k + 1))) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hi' : i ≠ Fin.last k := (Finset.mem_erase.mp hi).1
      have hj' : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
      simp [G'', hi', hj']
    have hx_bot_mul : ∀ i : Fin (k + 1),
        (msMatrix (⊥ : SimpleGraph (Fin (k + 1))) c *ᵥ x) i = c * x i := by
      intro i; simp [msMatrix_mulVec_apply]
    have hobj_bot : msObj (⊥ : SimpleGraph (Fin (k + 1))) c x = c * ((k : ℝ))⁻¹ := by
      refine quadFormObj_eq_of_const_on_suppFinset hx_std fun i hi ↦ ?_
      rw [hx_supp] at hi
      rw [hx_bot_mul i]
      dsimp only [x]
      rw [charVec_of_mem hi, hS_card]
    have hx_bot : x ∈ kktSet (⊥ : SimpleGraph (Fin (k + 1))) c := by
      rw [mem_kktSet_iff_of_mem_stdSimplexVec (⊥ : SimpleGraph (Fin (k + 1))) hx_std]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hx_supp] at hi
        rw [hx_bot_mul i, hobj_bot]
        dsimp only [x]
        rw [charVec_of_mem hi, hS_card]
      · rw [hx_bot_mul i, notMem_suppFinset_iff.mp hi, mul_zero, hobj_bot]
        positivity
    have hx_top : x ∈ kktSet G'' c :=
      hforall (⊥ : SimpleGraph (Fin (k + 1))) G'' S x hS_ne hind hx_supp hx_bot
    have hG'' := (mem_kktSet_iff_of_mem_stdSimplexVec G'' hx_std).mp hx_top
    have h0supp : (0 : Fin (k + 1)) ∈ suppFinset x := by rw [hx_supp]; exact h0mem
    have hlast_notsupp : Fin.last k ∉ suppFinset x := by rw [hx_supp]; simp [S]
    have hmul0 : (msMatrix G'' c *ᵥ x) 0 = c * ((k : ℝ))⁻¹ := by
      rw [← msMatrix_mulVec_eq_of_induce_eq hind hx_supp.subset h0mem, hx_bot_mul 0]
      dsimp only [x]
      rw [charVec_of_mem h0mem, hS_card]
    have hnbr_last : G''.neighborFinset (Fin.last k) = S := by
      ext j; simp [G'', S]
    have hmul_last : (msMatrix G'' c *ᵥ x) (Fin.last k) = 1 := by
      rw [msMatrix_mulVec_apply, hnbr_last]
      dsimp only [x]
      rw [charVec_of_notMem (by simp [S] : Fin.last k ∉ S), mul_zero, add_zero]
      exact sum_simplexFace_eq_one (charVec_mem_simplexFace hS_ne)
    have hle := hG''.2 (Fin.last k) hlast_notsupp
    rw [← hG''.1 0 h0supp, hmul0, hmul_last] at hle
    have hkc : (k : ℝ) ≤ c := by
      calc
        (k : ℝ) = 1 * (k : ℝ) := (one_mul _).symm
        _ ≤ (c * ((k : ℝ))⁻¹) * (k : ℝ) := mul_le_mul_of_nonneg_right hle hkpos.le
        _ = c := by field_simp [hkpos.ne']
    have hck : c < (k : ℝ) := by
      have hfl : c < (Nat.floor c : ℝ) + 1 := Nat.lt_floor_add_one c
      have hcast : (k : ℝ) = (Nat.floor c : ℝ) + 2 := by simp [k]
      linarith
    linarith
  · push Not at hc
    set k : ℕ := Nat.ceil (-c) + 2
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    let S : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
    have hlast_ne0 : Fin.last k ≠ (0 : Fin (k + 1)) := by
      intro h; have := congrArg Fin.val h; simp [k] at this
    have h0mem : (0 : Fin (k + 1)) ∈ S :=
      Finset.mem_erase.mpr ⟨hlast_ne0.symm, Finset.mem_univ 0⟩
    have hS_ne : S.Nonempty := ⟨0, h0mem⟩
    have hS_card : S.card = k := by simp [S]
    let x : Fin (k + 1) → ℝ := charVec S
    have hx_std : x ∈ stdSimplexVec (Fin (k + 1)) := charVec_mem_stdSimplexVec hS_ne
    have hx_supp : suppFinset x = S := suppFinset_charVec hS_ne
    let G' : SimpleGraph (Fin (k + 1)) :=
      { Adj := fun i j ↦ i ≠ j ∧ i ≠ Fin.last k ∧ j ≠ Fin.last k
        symm := ⟨fun _ _ ⟨hne, hi, hj⟩ ↦ ⟨hne.symm, hj, hi⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    let : DecidableRel G'.Adj :=
      fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ i ≠ Fin.last k ∧ j ≠ Fin.last k))
    have hind : G'.induce (S : Set (Fin (k + 1))) =
        (⊤ : SimpleGraph (Fin (k + 1))).induce (S : Set (Fin (k + 1))) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hi' : i ≠ Fin.last k := (Finset.mem_erase.mp hi).1
      have hj' : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
      simp [G', hi', hj']
    have hG'_mul : ∀ i ∈ S, (msMatrix G' c *ᵥ x) i = ((k : ℝ) - 1 + c) * ((k : ℝ))⁻¹ := by
      intro i hi
      have hi_ne : i ≠ Fin.last k := (Finset.mem_erase.mp hi).1
      have hnbr : G'.neighborFinset i = S.erase i := by
        ext j
        simp only [SimpleGraph.mem_neighborFinset, G', Finset.mem_erase, Finset.mem_univ,
          and_true, S]
        tauto
      have hcard_er : ((S.erase i).card : ℝ) = (k : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hi, hS_card, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [msMatrix_mulVec_apply, hnbr]
      have hsum : ∑ j ∈ S.erase i, x j = ((k : ℝ) - 1) * ((k : ℝ))⁻¹ := by
        calc
          ∑ j ∈ S.erase i, x j = ∑ _j ∈ S.erase i, ((k : ℝ))⁻¹ :=
            Finset.sum_congr rfl fun j hj ↦ by
              dsimp only [x]
              rw [charVec_of_mem (Finset.mem_of_mem_erase hj), hS_card]
          _ = ((S.erase i).card : ℝ) * ((k : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((k : ℝ) - 1) * ((k : ℝ))⁻¹ := by rw [hcard_er]
      rw [hsum]
      dsimp only [x]
      rw [charVec_of_mem hi, hS_card]
      ring
    have hobj_G' : msObj G' c x = ((k : ℝ) - 1 + c) * ((k : ℝ))⁻¹ := by
      refine quadFormObj_eq_of_const_on_suppFinset hx_std fun i hi ↦ ?_
      rw [hx_supp] at hi
      exact hG'_mul i hi
    have hx_G' : x ∈ kktSet G' c := by
      rw [mem_kktSet_iff_of_mem_stdSimplexVec G' hx_std]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hx_supp] at hi; rw [hG'_mul i hi, hobj_G']
      · rw [hx_supp] at hi
        have hi_eq : i = Fin.last k := by
          by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
        have hnbr : G'.neighborFinset i = ∅ := by
          ext j; simp [G', hi_eq]
        have hmul0 : (msMatrix G' c *ᵥ x) i = 0 := by
          rw [msMatrix_mulVec_apply, hnbr, Finset.sum_empty, zero_add]
          dsimp only [x]
          rw [charVec_of_notMem hi, mul_zero]
        rw [hmul0, hobj_G']
        have hceil : -c ≤ (Nat.ceil (-c) : ℝ) := Nat.le_ceil (-c)
        have hcast : (k : ℝ) = (Nat.ceil (-c) : ℝ) + 2 := by simp [k]
        have hnum : 0 ≤ (k : ℝ) - 1 + c := by linarith
        positivity
    have hx_top : x ∈ kktSet (⊤ : SimpleGraph (Fin (k + 1))) c :=
      hforall G' (⊤ : SimpleGraph (Fin (k + 1))) S x hS_ne hind hx_supp hx_G'
    have htop := (mem_kktSet_iff_of_mem_stdSimplexVec (⊤ : SimpleGraph (Fin (k + 1))) hx_std).mp
      hx_top
    have h0supp : (0 : Fin (k + 1)) ∈ suppFinset x := by rw [hx_supp]; exact h0mem
    have hlast_notsupp : Fin.last k ∉ suppFinset x := by rw [hx_supp]; simp [S]
    have hmul0 : (msMatrix (⊤ : SimpleGraph (Fin (k + 1))) c *ᵥ x) 0 =
        ((k : ℝ) - 1 + c) * ((k : ℝ))⁻¹ := by
      rw [← msMatrix_mulVec_eq_of_induce_eq hind hx_supp.subset h0mem]
      exact hG'_mul 0 h0mem
    have hnbr_last : (⊤ : SimpleGraph (Fin (k + 1))).neighborFinset (Fin.last k) = S := by
      ext j; simp [S]
    have hmul_last : (msMatrix (⊤ : SimpleGraph (Fin (k + 1))) c *ᵥ x) (Fin.last k) = 1 := by
      rw [msMatrix_mulVec_apply, hnbr_last]
      dsimp only [x]
      rw [charVec_of_notMem (by simp [S] : Fin.last k ∉ S), mul_zero, add_zero]
      exact sum_simplexFace_eq_one (charVec_mem_simplexFace hS_ne)
    have hle := htop.2 (Fin.last k) hlast_notsupp
    rw [← htop.1 0 h0supp, hmul0, hmul_last] at hle
    have hkc : (k : ℝ) ≤ (k : ℝ) - 1 + c := by
      calc
        (k : ℝ) = 1 * (k : ℝ) := (one_mul _).symm
        _ ≤ (((k : ℝ) - 1 + c) * ((k : ℝ))⁻¹) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hle hkpos.le
        _ = (k : ℝ) - 1 + c := by field_simp [hkpos.ne']
    linarith

/-- **KKT upgrade under nonnegativity and isolated exterior vertices**: if `0 ≤ c`,
`G'[S] = G''[S]`, `suppFinset x = S`, every vertex outside `S` is isolated in `G''`, and
`x ∈ gkktSet G' c`, then `x ∈ kktSet G'' c`. -/
theorem mem_kktSet_of_induce_eq_of_nonneg_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G' G'' : SimpleGraph V} [DecidableRel G'.Adj] [DecidableRel G''.Adj]
    {c : ℝ} (hc : 0 ≤ c) {S : Finset V} {x : V → ℝ}
    (hind : G'.induce (S : Set V) = G''.induce (S : Set V))
    (hsupp : suppFinset x = S) (hiso : ∀ i ∉ S, ∀ j, ¬ G''.Adj i j)
    (hx : x ∈ gkktSet G' c) : x ∈ kktSet G'' c := by
  have hx'' : x ∈ gkktSet G'' c := mem_gkktSet_of_induce_eq hind hsupp hx
  obtain ⟨hxstd, hsuppeq⟩ := (mem_gkktSet_iff G'').mp hx''
  rw [mem_kktSet_iff_of_mem_stdSimplexVec G'' hxstd]
  refine ⟨hsuppeq, fun i hi ↦ ?_⟩
  have hiS : i ∉ S := hsupp ▸ hi
  have hnbr : G''.neighborFinset i = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦
      hiso i hiS j ((G''.mem_neighborFinset i j).mp hj)
  have hmul_zero : (msMatrix G'' c *ᵥ x) i = 0 := by
    simp [msMatrix_mulVec_apply, hnbr, notMem_suppFinset_iff.mp hi]
  obtain ⟨i₀, hi₀⟩ := suppFinset_nonempty_of_mem_stdSimplexVec hxstd
  have hobj_nonneg : 0 ≤ msObj G'' c x := by
    rw [← hsuppeq i₀ hi₀, msMatrix_mulVec_apply]
    exact add_nonneg
      (Finset.sum_nonneg fun j _ ↦ nonneg_of_mem_stdSimplexVec hxstd j)
      (mul_nonneg hc (nonneg_of_mem_stdSimplexVec hxstd i₀))
  linarith

end InduceComparison

section MSProgramComplement

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### 3. Complement-Graph Duality and Replicator Stationarity -/

theorem msMatrix_compl_mulVec_of_sum_eq_one (c : ℝ) {x : V → ℝ} (hx : ∑ j, x j = 1) (i : V) :
    (msMatrix Gᶜ c *ᵥ x) i = 1 - (msMatrix G (1 - c) *ᵥ x) i := by
  calc
    (msMatrix Gᶜ c *ᵥ x) i
        = ∑ j : V, (1 - msMatrix G (1 - c) i j) * x j :=
          Finset.sum_congr rfl fun j _ ↦ by
            change msMatrix Gᶜ c i j * x j = (1 - msMatrix G (1 - c) i j) * x j
            rw [msMatrix_compl_apply G]
    _ = (∑ j : V, x j) - ∑ j : V, msMatrix G (1 - c) i j * x j := by
          simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    _ = 1 - (msMatrix G (1 - c) *ᵥ x) i := by rw [hx]; rfl

theorem msObj_compl_of_mem_stdSimplexVec (c : ℝ) {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    msObj Gᶜ c x = 1 - msObj G (1 - c) x := by
  have hsum : ∑ j, x j = 1 := sum_eq_one_of_mem_stdSimplexVec hx
  calc
    msObj Gᶜ c x = ∑ i : V, x i * (1 - (msMatrix G (1 - c) *ᵥ x) i) := by
      simp_rw [msObj_eq_dotProduct, dotProduct, msMatrix_compl_mulVec_of_sum_eq_one G c hsum]
    _ = (∑ i : V, x i) - ∑ i : V, x i * (msMatrix G (1 - c) *ᵥ x) i := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    _ = 1 - msObj G (1 - c) x := by rw [hsum]; rfl

/-- **Complement KKT minimization duality**: `kktSet Gᶜ c` coincides with the set of KKT points
of the minimization program `min_{x ∈ Δ(V)} x ⬝ᵥ (msMatrix G (1 - c) *ᵥ x)`. -/
theorem kktSet_compl_eq_minSimplexKKTSet (c : ℝ) :
    kktSet Gᶜ c = minSimplexKKTSet (msMatrix G (1 - c)) := by
  ext x
  rw [mem_kktSet_iff Gᶜ, mem_minSimplexKKTSet_iff (isSymm_msMatrix G (1 - c))]
  refine and_congr_right fun hx ↦ ?_
  have hsum : ∑ j, x j = 1 := sum_eq_one_of_mem_stdSimplexVec hx
  have hobj : msObj Gᶜ c x = 1 - msObj G (1 - c) x := msObj_compl_of_mem_stdSimplexVec G c hx
  refine and_congr ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi' := h i hi; rw [msMatrix_compl_mulVec_of_sum_eq_one G c hsum i, hobj] at hi'
    rw [← msObj_def G]; linarith
  · rw [msMatrix_compl_mulVec_of_sum_eq_one G c hsum i, hobj]
    have hi' := h i hi; rw [← msObj_def G] at hi'; linarith
  · have hi' := h i hi; rw [msMatrix_compl_mulVec_of_sum_eq_one G c hsum i, hobj] at hi'
    rw [← msObj_def G]; linarith
  · rw [msMatrix_compl_mulVec_of_sum_eq_one G c hsum i, hobj]
    have hi' := h i hi; rw [← msObj_def G] at hi'; linarith

/-- **Complement generalized-KKT symmetry**: `gkktSet Gᶜ c = gkktSet G (1 - c)`. -/
theorem gkktSet_compl (c : ℝ) : gkktSet Gᶜ c = gkktSet G (1 - c) := by
  ext x
  rw [mem_gkktSet_iff Gᶜ, mem_gkktSet_iff G]
  refine and_congr_right fun hx ↦ ?_
  have hsum : ∑ j, x j = 1 := sum_eq_one_of_mem_stdSimplexVec hx
  have hobj : msObj Gᶜ c x = 1 - msObj G (1 - c) x := msObj_compl_of_mem_stdSimplexVec G c hx
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi' := h i hi; rw [msMatrix_compl_mulVec_of_sum_eq_one G c hsum i, hobj] at hi'; linarith
  · rw [msMatrix_compl_mulVec_of_sum_eq_one G c hsum i, hobj, h i hi]

/-- At `c = 1 / 2`, a graph and its complement have identical generalized KKT sets. -/
theorem gkktSet_compl_one_half : gkktSet Gᶜ (1 / 2) = gkktSet G (1 / 2) := by
  rw [gkktSet_compl G (1 / 2)]; norm_num

/-- **Replicator stationarity characterization**: a simplex point `x ∈ stdSimplexVec V` is a
stationary point of `replicatorField (msMatrix G c)` if and only if `x ∈ gkktSet G c`. -/
theorem replicatorField_msMatrix_eq_zero_iff {c : ℝ} {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    replicatorField (msMatrix G c) x = 0 ↔ x ∈ gkktSet G c := by
  rw [replicatorField_eq_zero_iff (msMatrix G c) hx, mem_gkktSet_iff_exists_const G]; simp [hx]

/-- Payoff-variance formula for the directional derivative of `msObj G c` along
`replicatorField (msMatrix G c)`. -/
theorem fderiv_msObj_replicatorField {c : ℝ} {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    fderiv ℝ (msObj G c) x (replicatorField (msMatrix G c) x) =
      2 * ∑ i, x i * ((msMatrix G c *ᵥ x) i - msObj G c x) ^ 2 :=
  fderiv_quadFormObj_replicatorField (isSymm_msMatrix G c) hx

/-- Nonnegativity of the directional derivative of `msObj G c` along
`replicatorField (msMatrix G c)` on `stdSimplexVec V`. -/
theorem fderiv_msObj_replicatorField_nonneg {c : ℝ} {x : V → ℝ} (hx : x ∈ stdSimplexVec V) :
    0 ≤ fderiv ℝ (msObj G c) x (replicatorField (msMatrix G c) x) :=
  fderiv_quadFormObj_replicatorField_nonneg (isSymm_msMatrix G c) hx

/-! ### 4. Characteristic Vectors, Induced Regularity, and Parameter Rigidity -/

theorem adjMatrix_mulVec_charVec_of_mem {S : Finset V} (u : ↥(S : Set V)) :
    (G.adjMatrix ℝ *ᵥ charVec S) u =
      ((G.induce (S : Set V)).degree u : ℝ) * ((S.card : ℝ))⁻¹ := by
  have hdeg : (G.induce (S : Set V)).degree u = (G.neighborFinset u.1 ∩ S).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ?_)
    · simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.1 w.1).mpr hw, w.2⟩
    · obtain ⟨hvu, hvS⟩ := Finset.mem_inter.mp hv
      exact ⟨⟨v, hvS⟩, ((G.induce (S : Set V)).mem_neighborFinset u ⟨v, hvS⟩).mpr
        ((G.mem_neighborFinset u.1 v).mp hvu), rfl⟩
  rw [G.adjMatrix_mulVec_apply, hdeg]
  calc
    ∑ j ∈ G.neighborFinset u.1, charVec S j
        = ∑ j ∈ G.neighborFinset u.1 ∩ S, charVec S j := by
          refine (Finset.sum_subset Finset.inter_subset_left fun j hj hjint ↦ ?_).symm
          exact charVec_of_notMem fun hjS ↦ hjint (Finset.mem_inter.mpr ⟨hj, hjS⟩)
    _ = ∑ _j ∈ G.neighborFinset u.1 ∩ S, ((S.card : ℝ))⁻¹ :=
          Finset.sum_congr rfl fun j hj ↦ charVec_of_mem (Finset.mem_inter.mp hj).2
    _ = ((G.neighborFinset u.1 ∩ S).card : ℝ) * ((S.card : ℝ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]

theorem msMatrix_mulVec_charVec_of_mem (c : ℝ) {S : Finset V} (u : ↥(S : Set V)) :
    (msMatrix G c *ᵥ charVec S) u =
      (((G.induce (S : Set V)).degree u : ℝ) + c) * ((S.card : ℝ))⁻¹ := by
  simp only [msMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, adjMatrix_mulVec_charVec_of_mem G u,
    charVec_of_mem u.2]
  ring

/-- **Characteristic-vector regularity criterion (`Finset` form)**:
for nonempty `S : Finset V`, `charVec S ∈ gkktSet G c` holds if and only if the induced subgraph
`G.induce (S : Set V)` is regular (`∃ d : ℕ, (G.induce (S : Set V)).IsRegularOfDegree d`). -/
theorem charVec_mem_gkktSet_iff {c : ℝ} {S : Finset V} (hS : S.Nonempty) :
    charVec S ∈ gkktSet G c ↔ ∃ d : ℕ, (G.induce (S : Set V)).IsRegularOfDegree d := by
  have hinv : ((S.card : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  rw [mem_gkktSet_iff_exists_const G]
  simp only [charVec_mem_stdSimplexVec hS, suppFinset_charVec hS, true_and,
    SimpleGraph.IsRegularOfDegree]
  constructor
  · rintro ⟨lam, hlam⟩
    obtain ⟨i₀, hi₀⟩ := hS
    refine ⟨(G.induce (S : Set V)).degree ⟨i₀, hi₀⟩, fun u ↦ ?_⟩
    have hu := hlam u.1 u.2
    have hi₀' := hlam i₀ hi₀
    rw [msMatrix_mulVec_charVec_of_mem G c u] at hu
    rw [msMatrix_mulVec_charVec_of_mem G c ⟨i₀, hi₀⟩] at hi₀'
    have hadd : ((G.induce (S : Set V)).degree u : ℝ) + c =
        ((G.induce (S : Set V)).degree ⟨i₀, hi₀⟩ : ℝ) + c :=
      mul_right_cancel₀ hinv (hu.trans hi₀'.symm)
    exact Nat.cast_inj.mp (add_right_cancel hadd)
  · rintro ⟨d, hd⟩
    refine ⟨((d : ℝ) + c) * ((S.card : ℝ))⁻¹, fun i hi ↦ ?_⟩
    have hu := msMatrix_mulVec_charVec_of_mem G c ⟨i, hi⟩
    rw [hd ⟨i, hi⟩] at hu; exact hu

/-- **Characteristic-vector regularity criterion**: for any
characteristic vector `x`, `x ∈ gkktSet G c` holds if and only if the induced subgraph
`G.induce (suppFinset x : Set V)` is regular. -/
theorem IsCharVec.mem_gkktSet_iff {c : ℝ} {x : V → ℝ} (hx : IsCharVec x) :
    x ∈ gkktSet G c ↔ ∃ d : ℕ, (G.induce (suppFinset x : Set V)).IsRegularOfDegree d := by
  obtain ⟨S, hS, rfl⟩ := hx
  rw [charVec_mem_gkktSet_iff G hS, suppFinset_charVec hS]

private lemma const_on_suppFinset_of_msMatrix_eq {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) {x : V → ℝ}
    (hx₁ : ∀ i ∈ suppFinset x, (msMatrix G c₁ *ᵥ x) i = msObj G c₁ x)
    (hx₂ : ∀ i ∈ suppFinset x, (msMatrix G c₂ *ᵥ x) i = msObj G c₂ x) :
    ∀ i ∈ suppFinset x, x i = (msObj G c₁ x - msObj G c₂ x) / (c₁ - c₂) := by
  intro i hi
  have hdiff : (msMatrix G c₁ *ᵥ x) i - (msMatrix G c₂ *ᵥ x) i = (c₁ - c₂) * x i := by
    simp only [msMatrix_mulVec_apply]; ring
  have hobj : (c₁ - c₂) * x i = msObj G c₁ x - msObj G c₂ x := by
    rw [← hdiff, hx₁ i hi, hx₂ i hi]
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hc) (by rw [mul_comm]; exact hobj)

/-- **Parameter rigidity of KKT points**: if
`x ∈ stdSimplexVec V` belongs to both `kktSet G c₁` and `kktSet G c₂` for distinct parameters
`c₁ ≠ c₂`, then `x` is a characteristic vector and `G.induce (suppFinset x : Set V)` is
regular. -/
theorem isCharVec_and_isRegular_of_mem_kktSet_ne {x : V → ℝ} (hx : x ∈ stdSimplexVec V)
    {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (hx₁ : x ∈ kktSet G c₁) (hx₂ : x ∈ kktSet G c₂) :
    IsCharVec x ∧ ∃ d : ℕ, (G.induce (suppFinset x : Set V)).IsRegularOfDegree d := by
  have h1 := ((mem_kktSet_iff_of_mem_stdSimplexVec G hx).mp hx₁).1
  have h2 := ((mem_kktSet_iff_of_mem_stdSimplexVec G hx).mp hx₂).1
  have hchar : IsCharVec x := (isCharVec_iff_const_on_suppFinset hx).mpr
    ⟨(msObj G c₁ x - msObj G c₂ x) / (c₁ - c₂), const_on_suppFinset_of_msMatrix_eq G hc h1 h2⟩
  exact ⟨hchar, (IsCharVec.mem_gkktSet_iff G hchar).mp (kktSet_subset_gkktSet G c₁ hx₁)⟩

/-- **Parameter rigidity of generalized KKT points**: if `x`
belongs to both `gkktSet G c₁` and `gkktSet G c₂` for distinct parameters `c₁ ≠ c₂`, then `x` is
a characteristic vector and `G.induce (suppFinset x : Set V)` is regular. -/
theorem isCharVec_and_isRegular_of_mem_gkktSet_ne {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) {x : V → ℝ}
    (hx₁ : x ∈ gkktSet G c₁) (hx₂ : x ∈ gkktSet G c₂) :
    IsCharVec x ∧ ∃ d : ℕ, (G.induce (suppFinset x : Set V)).IsRegularOfDegree d := by
  obtain ⟨hx, h1⟩ := (mem_gkktSet_iff G).mp hx₁
  have h2 := (mem_gkktSet_iff_of_mem_stdSimplexVec G hx).mp hx₂
  have hchar : IsCharVec x := (isCharVec_iff_const_on_suppFinset hx).mpr
    ⟨(msObj G c₁ x - msObj G c₂ x) / (c₁ - c₂), const_on_suppFinset_of_msMatrix_eq G hc h1 h2⟩
  exact ⟨hchar, (IsCharVec.mem_gkktSet_iff G hchar).mp hx₁⟩

/-- A characteristic vector belongs to `gkktSet G γ` either for every `γ : ℝ` or for no
`γ : ℝ`. -/
theorem IsCharVec.mem_gkktSet_forall_or_none {x : V → ℝ} (hx : IsCharVec x) :
    (∀ γ : ℝ, x ∈ gkktSet G γ) ∨ (∀ γ : ℝ, x ∉ gkktSet G γ) := by
  by_cases hreg : ∃ d : ℕ, (G.induce (suppFinset x : Set V)).IsRegularOfDegree d
  · exact Or.inl fun γ ↦ (hx.mem_gkktSet_iff G).mpr hreg
  · exact Or.inr fun γ hγ ↦ hreg ((hx.mem_gkktSet_iff G).mp hγ)

/-- **At-most-one-parameter uniqueness**: if `x` is not a
characteristic vector and `x ∈ gkktSet G c₁` and `x ∈ gkktSet G c₂`, then `c₁ = c₂`. -/
theorem eq_of_mem_gkktSet_of_not_isCharVec {c₁ c₂ : ℝ} {x : V → ℝ}
    (hnchar : ¬ IsCharVec x) (hx₁ : x ∈ gkktSet G c₁) (hx₂ : x ∈ gkktSet G c₂) : c₁ = c₂ := by
  by_contra hc
  exact hnchar (isCharVec_and_isRegular_of_mem_gkktSet_ne G hc hx₁ hx₂).1

/-- **At-most-one-parameter uniqueness (`Set.Subsingleton` form)**:
if `x ∈ stdSimplexVec V` is not a characteristic vector, then `{γ : ℝ | x ∈ gkktSet G γ}` is a
subsingleton. -/
theorem subsingleton_setOf_mem_gkktSet_of_not_isCharVec {x : V → ℝ} (hx : x ∈ stdSimplexVec V)
    (hnchar : ¬ IsCharVec x) : {γ : ℝ | x ∈ gkktSet G γ}.Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  by_contra hne
  have h1 := (mem_gkktSet_iff_of_mem_stdSimplexVec G hx).mp hc₁
  have h2 := (mem_gkktSet_iff_of_mem_stdSimplexVec G hx).mp hc₂
  exact hnchar ((isCharVec_iff_const_on_suppFinset hx).mpr
    ⟨(msObj G c₁ x - msObj G c₂ x) / (c₁ - c₂),
      const_on_suppFinset_of_msMatrix_eq G hne h1 h2⟩)

/-- For any nonempty regular graph `G`, its uniform barycenter `charVec Finset.univ` is a KKT point
of `kktSet G c` at every parameter `c : ℝ`. -/
theorem charVec_univ_mem_kktSet_of_isRegular [Nonempty V]
    (hreg : ∃ d : ℕ, G.IsRegularOfDegree d) (c : ℝ) :
    charVec (Finset.univ : Finset V) ∈ kktSet G c := by
  have huniv_ne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have hgkkt : charVec (Finset.univ : Finset V) ∈ gkktSet G c := by
    rw [charVec_mem_gkktSet_iff G huniv_ne]
    have hbij : Set.BijOn (SimpleGraph.Iso.refl : G ≃g G) ((Finset.univ : Finset V) : Set V)
        Set.univ := by rw [Finset.coe_univ]; exact Set.bijOn_id _
    have hiso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      ((SimpleGraph.Iso.refl : G ≃g G).induce hbij).trans (SimpleGraph.induceUnivIso G)
    exact (exists_congr fun _ ↦ iso_isRegularOfDegree_iff hiso).mpr hreg
  exact gkktSet_inter_simplexRelInt_univ_subset_kktSet G c
    ⟨hgkkt, charVec_mem_simplexRelInt huniv_ne⟩

/-- Fixed-degree form of `charVec_univ_mem_kktSet_of_isRegular`. -/
theorem charVec_univ_mem_kktSet_of_isRegularOfDegree [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (c : ℝ) :
    charVec (Finset.univ : Finset V) ∈ kktSet G c :=
  charVec_univ_mem_kktSet_of_isRegular G ⟨d, hreg⟩ c

end MSProgramComplement

end Papers.arxiv_2305_08519
