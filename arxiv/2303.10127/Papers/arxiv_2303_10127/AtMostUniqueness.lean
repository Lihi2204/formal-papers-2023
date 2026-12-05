/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Authors: Robin Delabays and Francesco Bullo
   Title: Semicontraction and Synchronization of Kuramoto-Sakaguchi Oscillator Networks
   Source: arXiv:2303.10127 (v2) — https://arxiv.org/abs/2303.10127
   Copyright: © 2023 Robin Delabays and Francesco Bullo
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
     https://creativecommons.org/licenses/by/4.0/
     https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: CC BY 4.0 Section 5 (as-is, without warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor the licensor endorse this adaptation. -/

public import Papers.arxiv_2303_10127.Semicontraction
public import PaperLib.Analysis.ODE.Contraction

/-!
# Polytopic Representation and At-Most Uniqueness of Synchronous States (Section V & Appendices A–B)

Formalizes Section V and Appendices A–B of Robin Delabays and Francesco Bullo,
*Semicontraction and Synchronization of Kuramoto-Sakaguchi Oscillator Networks*
(`arXiv:2303.10127v2`, 2023):

1. **Oriented edges, cycle-edge incidence `C_Σ`, and polytopic coordinates
   (`\label{sec:polytope}`)**:
   - `OrientedEdgeSet` and `CycleSpaceData` capturing a cycle basis `Σ` with cycle-edge incidence
     matrix `C_Σ` and pseudoinverse `C_Σ†` (`C_Σ Bᵀ = 0`, `ker C_Σ = im Bᵀ`, `C_Σ C_Σ† = I`,
     `C_Σ d_cc(Bᵀ x) = 2π q_Σ(x)`, and cycle-integrality lifting).
   - `existsUnique_polytope_coord` (Eq. 39): unique `y ∈ 1_n⊥` with
     `d_cc(Bᵀ x) = Bᵀ y + 2π C_Σ† u` for `x ∈ Ω_Σ(u)`.
   - `windingPolytope` (`P_u`, `\label{eq:polytope}` Eq. 40), `openCohesivePolytope`
     (`P_{u,γ}`, Eq. 41), `closedCohesivePolytope` (`\overline{P}_{u,γ}`), convexity of all three,
     and the projection `windingProj` (`\label{eq:proj}`).
2. **Reduced Kuramoto–Sakaguchi dynamics and Lemma 5 (`\label{lem:amu}`)**:
   - `edgeKsField` and `reducedKsField` (`\label{eq:ydot}` Eq. 45).
   - `exists_preimage_and_hasFDerivAt_reducedKsField` (Eq. 46: `D\tilde{f}(z) = R Df(x) Rᵀ`) and
     `fderiv_reducedKsField_logNorm_le` (Eq. 47: `μ_2(D\tilde{f}(z)) ≤ -c < 0`).
   - `atMostUnique_fixedPoint_closedCohesivePolytope` and
     `atMostUnique_fixedPoint_openCohesivePolytope` (`\label{lem:amu}` Lemma 5).
3. **Theorem 4 (`\label{thm:amu}`), non-vacuity on `K_3`, and formalization-note counterexamples**:
   - `atMostUnique_synchronousState_in_cohesiveWindingCell`: up to uniform phase shift `ρ 1` and
     integer multiples `2π ℓ` (`ℓ : V → ℤ`), there is at most one synchronous state in `Γ(u, γ)`
     for `0 < γ < γ̄`.
   - Concrete `K_3` (`Fin 3`) non-vacuity witnesses and five counterexample witnesses are proved in
     `Witnesses.lean` (see `## Formalization Notes` in `README.md`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2303_10127

/-! ### 1. Oriented Edges, Cycle-Edge Incidence, and Polytopic Representation (Appendix A) -/

section PolytopicRepresentation

/-- An orientation of the undirected edges of `G`: every `e : E` connects adjacent vertices
`src e` and `dst e`, and every undirected edge `{i, j}` of `G` has a unique representative `e : E`.
-/
structure OrientedEdgeSet {V E : Type*} (G : SimpleGraph V) (src dst : E → V) : Prop where
  /-- Every oriented edge connects adjacent vertices of `G`. -/
  adj : ∀ e : E, G.Adj (src e) (dst e)
  /-- Every undirected edge `{i, j}` is represented by a unique `e : E`. -/
  exists_unique_edge : ∀ {i j : V}, G.Adj i j →
    ∃! e : E, (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i)

/-- Edgewise counterclockwise difference `d_cc(Bᵀ x)_e = d_cc(x_{src e}, x_{dst e})`. -/
@[expose] noncomputable def edgeDcc {V E : Type*} (src dst : E → V) (x : V → ℝ) (e : E) : ℝ :=
  dcc (x (src e)) (x (dst e))

@[simp]
theorem edgeDcc_apply {V E : Type*} (src dst : E → V) (x : V → ℝ) (e : E) :
    edgeDcc src dst x e = dcc (x (src e)) (x (dst e)) := rfl

/-- `(Bᵀ *ᵥ x) e = x (src e) - x (dst e)` for adjacent endpoints. -/
theorem orientedIncMatrix_transpose_mulVec {V E : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {src dst : E → V}
    (hor : OrientedEdgeSet G src dst) (x : V → ℝ) (e : E) :
    ((orientedIncMatrix src dst)ᵀ *ᵥ x) e = x (src e) - x (dst e) := by
  have hne : src e ≠ dst e := G.ne_of_adj (hor.adj e)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, orientedIncMatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (src e)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (dst e)⟩)]
  have hzero : ∑ i ∈ (Finset.univ.erase (src e)).erase (dst e),
      ((if i = src e then (1 : ℝ) else 0) - if i = dst e then 1 else 0) * x i = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv1 : v ≠ dst e := (Finset.mem_erase.mp hv).1
    have hv2 : v ≠ src e := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    simp [hv1, hv2]
  rw [hzero]
  simp [hne, Ne.symm hne, sub_eq_add_neg]

/-- `(Bᵀ *ᵥ 1) = 0`. -/
theorem orientedIncMatrix_transpose_mulVec_one {V E : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {src dst : E → V} (hor : OrientedEdgeSet G src dst) :
    (orientedIncMatrix src dst)ᵀ *ᵥ (1 : V → ℝ) = 0 := by
  ext e
  simp [orientedIncMatrix_transpose_mulVec hor]

/-- `Bᵀ *ᵥ (Π_n *ᵥ y) = Bᵀ *ᵥ y`. -/
theorem orientedIncMatrix_transpose_mulVec_consensusProj {V E : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {src dst : E → V} (hor : OrientedEdgeSet G src dst) (y : V → ℝ) :
    (orientedIncMatrix src dst)ᵀ *ᵥ (consensusProj V *ᵥ y) =
      (orientedIncMatrix src dst)ᵀ *ᵥ y := by
  ext e
  simp [orientedIncMatrix_transpose_mulVec hor, consensusProj_mulVec_apply]

/-- Cycle-edge incidence matrix `C_Σ` and its pseudoinverse `C_Σ†` for a cycle basis `cycFam` of
`G` (`\label{sec:polytope}`, Jafarpour et al. 2022 Eq. (2.1) & Theorem 3.6). -/
structure CycleSpaceData {V E ι_c : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype ι_c] [DecidableEq ι_c] (G : SimpleGraph V) (src dst : E → V)
    (cycFam : ι_c → GraphCycle G) where
  /-- Edge orientation witness for `(src, dst)`. -/
  oriented : OrientedEdgeSet G src dst
  /-- Cycle-edge incidence matrix `C_Σ : Matrix ι_c E ℝ`. -/
  C : Matrix ι_c E ℝ
  /-- Moore–Penrose pseudoinverse `C_Σ† : Matrix E ι_c ℝ`. -/
  C_dag : Matrix E ι_c ℝ
  /-- Cycle vectors are orthogonal to the cut space (`C_Σ Bᵀ = 0`). -/
  C_mul_inc_transpose : C * (orientedIncMatrix src dst)ᵀ = 0
  /-- Exactness of the cycle/cut sequence on connected graphs (`ker C_Σ ⊆ im Bᵀ`). -/
  ker_C_le_range_inc_transpose : ∀ ξ : E → ℝ, C *ᵥ ξ = 0 →
    ∃ y : V → ℝ, (orientedIncMatrix src dst)ᵀ *ᵥ y = ξ
  /-- Full row rank of the cycle basis (`C_Σ C_Σ† = I`). -/
  C_mul_C_dag : C * C_dag = 1
  /-- Winding vector identity `C_Σ d_cc(Bᵀ x) = 2π q_Σ(x)`. -/
  C_mul_edgeDcc : ∀ x : V → ℝ,
    C *ᵥ edgeDcc src dst x = (2 * Real.pi) • (fun r : ι_c ↦ (windingVector cycFam x r : ℝ))
  /-- Cycle-sum integrality implies existence of a phase lift `x : V → ℝ`. -/
  exists_lift_of_cycle_int : ∀ (ξ : E → ℝ) (u : ι_c → ℤ),
    C *ᵥ ξ = (2 * Real.pi) • (fun r : ι_c ↦ (u r : ℝ)) →
    ∃ x : V → ℝ, ∀ e : E, ∃ k : ℤ, ξ e = x (src e) - x (dst e) + 2 * Real.pi * (k : ℝ)

/-- Affine offset `2π C_Σ† u ∈ ℝ^E` associated with winding vector `u : ι_c → ℤ`. -/
noncomputable def CycleSpaceData.offset {V E ι_c : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [Fintype ι_c] [DecidableEq ι_c] {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (u : ι_c → ℤ) : E → ℝ :=
  (2 * Real.pi) • (csd.C_dag *ᵥ (fun r : ι_c ↦ (u r : ℝ)))

/-- **Polytopic coordinate representation (Eq. 39, `\label{sec:polytope}`)**:
for every `x ∈ Ω_Σ(u)` on a connected graph, there exists a unique `y ∈ 1_n⊥` (`∑ i, y i = 0`)
such that `d_cc(Bᵀ x) = Bᵀ y + 2π C_Σ† u`. -/
theorem existsUnique_polytope_coord {V E ι_c : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [Fintype ι_c] [DecidableEq ι_c] {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (hconn : G.Connected) {u : ι_c → ℤ} {x : V → ℝ} (hx : x ∈ windingCell cycFam u) :
    ∃! y : V → ℝ, (∑ i : V, y i = 0) ∧
      edgeDcc src dst x = (orientedIncMatrix src dst)ᵀ *ᵥ y + csd.offset u := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  have hker : csd.C *ᵥ (edgeDcc src dst x - csd.offset u) = 0 := by
    rw [Matrix.mulVec_sub, csd.C_mul_edgeDcc, hx]
    simp only [CycleSpaceData.offset, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      csd.C_mul_C_dag, Matrix.one_mulVec, sub_self]
  obtain ⟨y₀, hy₀⟩ := csd.ker_C_le_range_inc_transpose _ hker
  refine ⟨consensusProj V *ᵥ y₀, ⟨?_, ?_⟩, ?_⟩
  · have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    simp only [consensusProj_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_self]
  · rw [orientedIncMatrix_transpose_mulVec_consensusProj csd.oriented, hy₀, sub_add_cancel]
  · intro y' ⟨hy'_sum, hy'_eq⟩
    set y := consensusProj V *ᵥ y₀
    have hy_sum : ∑ i : V, y i = 0 := by
      have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
      simp only [y, consensusProj_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_self]
    have hy_eq : edgeDcc src dst x = (orientedIncMatrix src dst)ᵀ *ᵥ y + csd.offset u := by
      rw [orientedIncMatrix_transpose_mulVec_consensusProj csd.oriented, hy₀, sub_add_cancel]
    have hdiff_ker : (orientedIncMatrix src dst)ᵀ *ᵥ (y' - y) = 0 := by
      rw [Matrix.mulVec_sub]
      have h1 : (orientedIncMatrix src dst)ᵀ *ᵥ y' = edgeDcc src dst x - csd.offset u :=
        eq_sub_of_add_eq hy'_eq.symm
      have h2 : (orientedIncMatrix src dst)ᵀ *ᵥ y = edgeDcc src dst x - csd.offset u :=
        eq_sub_of_add_eq hy_eq.symm
      rw [h1, h2, sub_self]
    have hconst : ∀ i : V, (y' - y) i = (y' - y) v₀ := by
      intro i
      obtain ⟨p⟩ := hconn i v₀
      induction p with
      | nil => rfl
      | @cons a b c hadj _ ih =>
        obtain ⟨e, he, _⟩ := csd.oriented.exists_unique_edge hadj
        have h0 := congrFun hdiff_ker e
        rw [orientedIncMatrix_transpose_mulVec csd.oriented] at h0
        simp only [Pi.zero_apply] at h0
        rcases he with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · rw [ha, hb] at h0
          linarith [ih]
        · rw [hb, ha] at h0
          linarith [ih]
    have hsum_diff : ∑ i : V, (y' - y) i = 0 := by
      simp [Finset.sum_sub_distrib, hy'_sum, hy_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum_diff
    have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hv₀ : (y' - y) v₀ = 0 := (mul_eq_zero.mp hsum_diff).resolve_left hc
    ext i
    have hi : y' i - y i = 0 := by simpa [hv₀] using hconst i
    linarith

section PolytopeDefs

variable {V E ι_c m : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype ι_c] [DecidableEq ι_c] [Fintype m] [DecidableEq m]

/-- Polytope `P_u = {z ∈ ℝ^m | ‖Bᵀ Rᵀ z + 2π C_Σ† u‖_∞ ≤ π}` (`\label{eq:polytope}`, Eq. 40). -/
@[expose] def windingPolytope {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) : Set (EuclideanSpace ℝ m) :=
  {z : EuclideanSpace ℝ m |
    ∀ e : E, |(((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ z.ofLp + csd.offset u) e| ≤ Real.pi}

/-- Open/strict `γ`-cohesive `u`-polytope
`P_{u,γ} = {z ∈ ℝ^m | ‖Bᵀ Rᵀ z + 2π C_Σ† u‖_∞ < γ}` (Eq. 41, Appendix A). -/
@[expose] def openCohesivePolytope {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) (γ : ℝ) : Set (EuclideanSpace ℝ m) :=
  {z : EuclideanSpace ℝ m |
    ∀ e : E, |(((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ z.ofLp + csd.offset u) e| < γ}

/-- Membership characterization for `openCohesivePolytope`. -/
@[simp]
theorem mem_openCohesivePolytope_iff {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) (γ : ℝ) (z : EuclideanSpace ℝ m) :
    z ∈ openCohesivePolytope csd b u γ ↔
      ∀ e : E, |(((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ z.ofLp + csd.offset u) e| < γ :=
  Iff.rfl

/-- Closed `γ`-cohesive `u`-polytope
`\overline{P}_{u,γ} = {z ∈ ℝ^m | ‖Bᵀ Rᵀ z + 2π C_Σ† u‖_∞ ≤ γ}` (including boundary `|d_cc| = γ`). -/
@[expose] def closedCohesivePolytope {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) (γ : ℝ) : Set (EuclideanSpace ℝ m) :=
  {z : EuclideanSpace ℝ m |
    ∀ e : E, |(((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ z.ofLp + csd.offset u) e| ≤ γ}

theorem openCohesivePolytope_subset_closedCohesivePolytope {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) (γ : ℝ) :
    openCohesivePolytope csd b u γ ⊆ closedCohesivePolytope csd b u γ :=
  fun _ hz e ↦ (hz e).le

private lemma affine_polytope_coord {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ)
    (z₁ z₂ : EuclideanSpace ℝ m) {a₁ a₂ : ℝ} (hsum : a₁ + a₂ = 1) (e : E) :
    (((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ (a₁ • z₁ + a₂ • z₂).ofLp + csd.offset u) e =
      a₁ * (((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ z₁.ofLp + csd.offset u) e +
      a₂ * (((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ z₂.ofLp + csd.offset u) e := by
  set M := (orientedIncMatrix src dst)ᵀ * b.Rᵀ
  have hof : (a₁ • z₁ + a₂ • z₂).ofLp = a₁ • z₁.ofLp + a₂ • z₂.ofLp := rfl
  rw [hof, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a₁ * (M *ᵥ z₁.ofLp) e + a₂ * (M *ᵥ z₂.ofLp) e + csd.offset u e
    _ = a₁ * (M *ᵥ z₁.ofLp) e + a₂ * (M *ᵥ z₂.ofLp) e + (a₁ + a₂) * csd.offset u e := by
          rw [hsum, one_mul]
    _ = a₁ * ((M *ᵥ z₁.ofLp) e + csd.offset u e) +
          a₂ * ((M *ᵥ z₂.ofLp) e + csd.offset u e) := by ring

private lemma convex_polytope_le {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) (bound : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ m |
      ∀ e : E, |(((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ z.ofLp + csd.offset u) e| ≤ bound} := by
  intro z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hsum e
  rw [affine_polytope_coord csd b u z₁ z₂ hsum e]
  set M := (orientedIncMatrix src dst)ᵀ * b.Rᵀ
  calc |a₁ * (M *ᵥ z₁.ofLp + csd.offset u) e + a₂ * (M *ᵥ z₂.ofLp + csd.offset u) e|
    _ ≤ |a₁ * (M *ᵥ z₁.ofLp + csd.offset u) e| + |a₂ * (M *ᵥ z₂.ofLp + csd.offset u) e| :=
          abs_add_le _ _
    _ = a₁ * |(M *ᵥ z₁.ofLp + csd.offset u) e| + a₂ * |(M *ᵥ z₂.ofLp + csd.offset u) e| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]
    _ ≤ a₁ * bound + a₂ * bound :=
          add_le_add (mul_le_mul_of_nonneg_left (hz₁ e) ha₁)
            (mul_le_mul_of_nonneg_left (hz₂ e) ha₂)
    _ = bound := by rw [← add_mul, hsum, one_mul]

/-- `P_u` is convex (`\label{eq:polytope}`). -/
theorem convex_windingPolytope {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) :
    Convex ℝ (windingPolytope csd b u) :=
  convex_polytope_le csd b u Real.pi

/-- `\overline{P}_{u,γ}` is convex. -/
theorem convex_closedCohesivePolytope {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) (γ : ℝ) :
    Convex ℝ (closedCohesivePolytope csd b u γ) :=
  convex_polytope_le csd b u γ

/-- `P_{u,γ}` is convex (`main.tex:593–595`). -/
theorem convex_openCohesivePolytope {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) (γ : ℝ) :
    Convex ℝ (openCohesivePolytope csd b u γ) := by
  intro z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hsum e
  rw [affine_polytope_coord csd b u z₁ z₂ hsum e]
  set M := (orientedIncMatrix src dst)ᵀ * b.Rᵀ
  rcases eq_or_lt_of_le ha₁ with rfl | ha₁_pos
  · have ha₂ : a₂ = 1 := by linarith
    subst ha₂
    simpa using hz₂ e
  · calc |a₁ * (M *ᵥ z₁.ofLp + csd.offset u) e + a₂ * (M *ᵥ z₂.ofLp + csd.offset u) e|
      _ ≤ |a₁ * (M *ᵥ z₁.ofLp + csd.offset u) e| + |a₂ * (M *ᵥ z₂.ofLp + csd.offset u) e| :=
            abs_add_le _ _
      _ = a₁ * |(M *ᵥ z₁.ofLp + csd.offset u) e| + a₂ * |(M *ᵥ z₂.ofLp + csd.offset u) e| := by
            rw [abs_mul, abs_mul, abs_of_pos ha₁_pos, abs_of_nonneg ha₂]
      _ < a₁ * γ + a₂ * γ :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hz₁ e) ha₁_pos)
              (mul_le_mul_of_nonneg_left (hz₂ e).le ha₂)
      _ = γ := by rw [← add_mul, hsum, one_mul]

/-- Polytopic projection `proj_u : Ω_Σ(u) → ℝ^m` (`\label{eq:proj}`, Eq. 41), mapping `x ∈ Ω_Σ(u)`
to `z = R y` where `y ∈ 1_n⊥` is the unique coordinate satisfying
`d_cc(Bᵀ x) = Bᵀ y + 2π C_Σ† u`. -/
noncomputable def windingProj {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (u : ι_c → ℤ) (x : V → ℝ) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (b.R *ᵥ
    (Classical.epsilon fun y : V → ℝ ↦
      (∑ i : V, y i = 0) ∧
      edgeDcc src dst x = (orientedIncMatrix src dst)ᵀ *ᵥ y + csd.offset u))

/-- Key identity of `windingProj`: for `x ∈ Ω_Σ(u)`,
`Bᵀ Rᵀ (proj_u(x)) + 2π C_Σ† u = d_cc(Bᵀ x)`. -/
theorem windingProj_spec {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (hconn : G.Connected) {u : ι_c → ℤ} {x : V → ℝ}
    (hx : x ∈ windingCell cycFam u) :
    ((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ (windingProj csd b u x).ofLp + csd.offset u =
      edgeDcc src dst x := by
  have hex := existsUnique_polytope_coord csd hconn hx
  have hspec := Classical.epsilon_spec hex.exists
  set y := Classical.epsilon fun y : V → ℝ ↦
    (∑ i : V, y i = 0) ∧
    edgeDcc src dst x = (orientedIncMatrix src dst)ᵀ *ᵥ y + csd.offset u
  have hy_proj : b.Rᵀ *ᵥ (b.R *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, b.proj_eq]
    exact consensusProj_mulVec_eq_self_of_sum_eq_zero hspec.1
  rw [← Matrix.mulVec_mulVec]
  change (orientedIncMatrix src dst)ᵀ *ᵥ (b.Rᵀ *ᵥ (b.R *ᵥ y)) + csd.offset u = _
  rw [hy_proj, ← hspec.2]

/-- `proj_u` maps `Ω_Σ(u)` into `P_u` (`\label{eq:proj}`). -/
theorem windingProj_mem_windingPolytope {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (hconn : G.Connected) {u : ι_c → ℤ} {x : V → ℝ}
    (hx : x ∈ windingCell cycFam u) :
    windingProj csd b u x ∈ windingPolytope csd b u := by
  intro e
  rw [windingProj_spec csd b hconn hx]
  have hmem := dcc_mem_Ico (x (src e)) (x (dst e))
  exact abs_le.mpr ⟨hmem.1, hmem.2.le⟩

/-- `proj_u` maps `Γ(u, γ) = Ω_Σ(u) ∩ Δ_G(γ)` into `\overline{P}_{u,γ}`. -/
theorem windingProj_mem_closedCohesivePolytope {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (hconn : G.Connected) {u : ι_c → ℤ} {γ : ℝ} {x : V → ℝ}
    (hx : x ∈ cohesiveWindingCell cycFam u γ) :
    windingProj csd b u x ∈ closedCohesivePolytope csd b u γ := by
  intro e
  rw [windingProj_spec csd b hconn hx.1]
  exact hx.2 (src e) (dst e) (csd.oriented.adj e)

/-- `proj_u(x₁) = proj_u(x₂)` on `Ω_Σ(u)` iff `d_cc(Bᵀ x₁) = d_cc(Bᵀ x₂)`. -/
theorem windingProj_eq_iff {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (hconn : G.Connected) {u : ι_c → ℤ} {x₁ x₂ : V → ℝ}
    (hx₁ : x₁ ∈ windingCell cycFam u) (hx₂ : x₂ ∈ windingCell cycFam u) :
    windingProj csd b u x₁ = windingProj csd b u x₂ ↔
      edgeDcc src dst x₁ = edgeDcc src dst x₂ := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← windingProj_spec csd b hconn hx₁, ← windingProj_spec csd b hconn hx₂, h]
  · have h1 := windingProj_spec csd b hconn hx₁
    have h2 := windingProj_spec csd b hconn hx₂
    rw [h] at h1
    have hA : ((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ (windingProj csd b u x₁).ofLp =
        ((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ (windingProj csd b u x₂).ofLp := by
      have h1' : ((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ (windingProj csd b u x₁).ofLp =
          edgeDcc src dst x₂ - csd.offset u := eq_sub_of_add_eq h1
      have h2' : ((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ (windingProj csd b u x₂).ofLp =
          edgeDcc src dst x₂ - csd.offset u := eq_sub_of_add_eq h2
      rw [h1', h2']
    have : Nonempty V := hconn.nonempty
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    set w₁ := b.Rᵀ *ᵥ (windingProj csd b u x₁).ofLp
    set w₂ := b.Rᵀ *ᵥ (windingProj csd b u x₂).ofLp
    have hker : (orientedIncMatrix src dst)ᵀ *ᵥ (w₁ - w₂) = 0 := by
      rw [Matrix.mulVec_sub]
      have h1' : (orientedIncMatrix src dst)ᵀ *ᵥ w₁ =
          ((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ (windingProj csd b u x₁).ofLp := by
        rw [Matrix.mulVec_mulVec]
      have h2' : (orientedIncMatrix src dst)ᵀ *ᵥ w₂ =
          ((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ (windingProj csd b u x₂).ofLp := by
        rw [Matrix.mulVec_mulVec]
      rw [h1', h2', hA, sub_self]
    have hconst : ∀ i : V, (w₁ - w₂) i = (w₁ - w₂) v₀ := by
      intro i
      obtain ⟨p⟩ := hconn i v₀
      induction p with
      | nil => rfl
      | @cons a d c hadj _ ih =>
        obtain ⟨e, he, _⟩ := csd.oriented.exists_unique_edge hadj
        have h0 := congrFun hker e
        rw [orientedIncMatrix_transpose_mulVec csd.oriented] at h0
        simp only [Pi.zero_apply] at h0
        rcases he with ⟨ha, hd⟩ | ⟨hd, ha⟩
        · rw [ha, hd] at h0; linarith [ih]
        · rw [hd, ha] at h0; linarith [ih]
    have hsum1 : ∑ i : V, w₁ i = 0 := by
      have hw1_proj : consensusProj V *ᵥ w₁ = w₁ := by
        calc consensusProj V *ᵥ w₁
          _ = (b.Rᵀ * b.R) *ᵥ (b.Rᵀ *ᵥ (windingProj csd b u x₁).ofLp) := by rw [b.proj_eq]
          _ = (b.Rᵀ * (b.R * b.Rᵀ)) *ᵥ (windingProj csd b u x₁).ofLp := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = w₁ := by rw [b.orthonormal_rows, Matrix.mul_one]
      have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
      rw [← hw1_proj]
      simp only [consensusProj_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_self]
    have hsum2 : ∑ i : V, w₂ i = 0 := by
      have hw2_proj : consensusProj V *ᵥ w₂ = w₂ := by
        calc consensusProj V *ᵥ w₂
          _ = (b.Rᵀ * b.R) *ᵥ (b.Rᵀ *ᵥ (windingProj csd b u x₂).ofLp) := by rw [b.proj_eq]
          _ = (b.Rᵀ * (b.R * b.Rᵀ)) *ᵥ (windingProj csd b u x₂).ofLp := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = w₂ := by rw [b.orthonormal_rows, Matrix.mul_one]
      have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
      rw [← hw2_proj]
      simp only [consensusProj_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_self]
    have hsum_diff : ∑ i : V, (w₁ - w₂) i = 0 := by
      simp [Finset.sum_sub_distrib, hsum1, hsum2]
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum_diff
    have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hv₀ : (w₁ - w₂) v₀ = 0 := (mul_eq_zero.mp hsum_diff).resolve_left hc
    have hw_eq : w₁ = w₂ := by
      ext i
      have hi : w₁ i - w₂ i = 0 := by simpa [hv₀] using hconst i
      linarith
    have hz_eq : b.R *ᵥ w₁ = b.R *ᵥ w₂ := by rw [hw_eq]
    dsimp [w₁, w₂] at hz_eq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, b.orthonormal_rows,
      Matrix.one_mulVec, Matrix.one_mulVec] at hz_eq
    ext k
    exact congrFun hz_eq k

end PolytopeDefs

/-- When `G` is connected and `d_cc(Bᵀ x₁) = d_cc(Bᵀ x₂)`, `x₁ - x₂ = ρ 1 + 2π ℓ` for some
`ρ : ℝ` and `ℓ : V → ℤ` (`main.tex:664–671`). -/
theorem exists_shift_add_two_pi_mul_int_of_edgeDcc_eq {V E : Type*}
    {G : SimpleGraph V} {src dst : E → V}
    (hor : OrientedEdgeSet G src dst) (hconn : G.Connected) {x₁ x₂ : V → ℝ}
    (hdcc : edgeDcc src dst x₁ = edgeDcc src dst x₂) :
    ∃ (ρ : ℝ) (ℓ : V → ℤ), ∀ i : V, x₁ i - x₂ i = ρ + 2 * Real.pi * (ℓ i : ℝ) := by
  have hNonempty : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hNonempty
  have hedge_int : ∀ e : E, ∃ k : ℤ,
      (x₁ (src e) - x₂ (src e)) - (x₁ (dst e) - x₂ (dst e)) = 2 * Real.pi * (k : ℝ) := by
    intro e
    have he := congrFun hdcc e
    dsimp [edgeDcc] at he
    obtain ⟨k₁, hk₁⟩ := exists_int_dcc (x₁ (src e)) (x₁ (dst e))
    obtain ⟨k₂, hk₂⟩ := exists_int_dcc (x₂ (src e)) (x₂ (dst e))
    refine ⟨k₂ - k₁, ?_⟩
    push_cast
    linarith [he, hk₁, hk₂]
  have hnode : ∀ i : V, ∃ l : ℤ,
      x₁ i - x₂ i = (x₁ v₀ - x₂ v₀) + 2 * Real.pi * (l : ℝ) := by
    intro i
    obtain ⟨p⟩ := hconn v₀ i
    induction p with
    | nil => exact ⟨0, by simp⟩
    | @cons a d c hadj _ ih =>
      obtain ⟨l_d, hl_d⟩ := ih
      obtain ⟨e, he, _⟩ := hor.exists_unique_edge hadj
      obtain ⟨k_e, hk_e⟩ := hedge_int e
      rcases he with ⟨ha, hd⟩ | ⟨hd, ha⟩
      · rw [ha, hd] at hk_e
        refine ⟨l_d - k_e, ?_⟩
        push_cast
        linarith [hl_d, hk_e]
      · rw [hd, ha] at hk_e
        refine ⟨l_d + k_e, ?_⟩
        push_cast
        linarith [hl_d, hk_e]
  choose ℓ hℓ using hnode
  exact ⟨x₁ v₀ - x₂ v₀, ℓ, hℓ⟩

end PolytopicRepresentation

/-! ### 2. Reduced Dynamics `\tilde{f}`, Lemma 5 (`\label{lem:amu}`), and Theorem 4 -/

section ReducedDynamicsAndTheorem4

variable {V E ι_c m : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype ι_c] [DecidableEq ι_c] [Fintype m] [DecidableEq m]

/-- Kuramoto–Sakaguchi vector field written as a function `F : ℝ^E → ℝ^V` of edge phase
differences (`main.tex:616–623`). -/
noncomputable def edgeKsField (src dst : E → V) (w : V → V → ℝ) (ω : V → ℝ) (φ : ℝ)
    (ξ : E → ℝ) (i : V) : ℝ :=
  ω i - ∑ e : E,
    ((if src e = i then w i (dst e) * (Real.sin (ξ e - φ) + Real.sin φ) else 0) +
     (if dst e = i then w i (src e) * (Real.sin (-ξ e - φ) + Real.sin φ) else 0))

/-- `edgeKsField src dst w ω φ (Bᵀ *ᵥ x) = ksField w ω φ x` (`main.tex:616`). -/
theorem edgeKsField_mulVec_transpose {G : SimpleGraph V} {src dst : E → V}
    (hor : OrientedEdgeSet G src dst) {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w)
    (ω : V → ℝ) (φ : ℝ) (x : V → ℝ) :
    edgeKsField src dst w ω φ ((orientedIncMatrix src dst)ᵀ *ᵥ x) = ksField w ω φ x := by
  classical
  ext i
  simp only [edgeKsField, ksField_apply, sub_right_inj]
  have hsum_adj : ∑ j : V, w i j * (Real.sin (x i - x j - φ) + Real.sin φ) =
      ∑ j ∈ Finset.univ.filter (fun j : V ↦ G.Adj i j),
        w i j * (Real.sin (x i - x j - φ) + Real.sin φ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj i j
    · simp [hadj]
    · simp [hadj, hw.zero_of_not_adj hadj]
  have hsum_inc :
      (∑ e : E,
        ((if src e = i then w i (dst e) *
            (Real.sin (((orientedIncMatrix src dst)ᵀ *ᵥ x) e - φ) + Real.sin φ) else 0) +
         (if dst e = i then w i (src e) *
            (Real.sin (-((orientedIncMatrix src dst)ᵀ *ᵥ x) e - φ) + Real.sin φ) else 0))) =
      ∑ e ∈ Finset.univ.filter (fun e : E ↦ src e = i ∨ dst e = i),
        ((if src e = i then w i (dst e) *
            (Real.sin (((orientedIncMatrix src dst)ᵀ *ᵥ x) e - φ) + Real.sin φ) else 0) +
         (if dst e = i then w i (src e) *
            (Real.sin (-((orientedIncMatrix src dst)ᵀ *ᵥ x) e - φ) + Real.sin φ) else 0)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hinc : src e = i ∨ dst e = i
    · simp [hinc]
    · push Not at hinc
      simp [hinc.1, hinc.2]
  rw [hsum_inc, hsum_adj]
  by_cases hemp : (Finset.univ.filter (fun j : V ↦ G.Adj i j)).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hemp
    have hadj₀ : G.Adj i j₀ := (Finset.mem_filter.mp hj₀).2
    let e₀ : E := Classical.choose (hor.exists_unique_edge hadj₀).exists
    refine Finset.sum_nbij'
      (fun e ↦ if src e = i then dst e else src e)
      (fun j ↦ if hadj : G.Adj i j then
        Classical.choose (hor.exists_unique_edge hadj).exists else e₀)
      (fun e he ↦ ?_)
      (fun j hj ↦ ?_)
      (fun e he ↦ ?_)
      (fun j hj ↦ ?_)
      (fun e he ↦ ?_)
    · have hinc := (Finset.mem_filter.mp he).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hinc with hsrc | hdst
      · simp only [hsrc, ↓reduceIte]
        exact hsrc ▸ hor.adj e
      · have hne : src e ≠ i := fun h ↦ G.ne_of_adj (hor.adj e) (h.trans hdst.symm)
        simp only [hne, ↓reduceIte]
        exact (hdst ▸ hor.adj e).symm
    · have hadj : G.Adj i j := (Finset.mem_filter.mp hj).2
      have hspec := Classical.choose_spec (hor.exists_unique_edge hadj).exists
      simp only [hadj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hspec with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact Or.inl hs
      · exact Or.inr hd
    · have hinc := (Finset.mem_filter.mp he).2
      rcases hinc with hsrc | hdst
      · have hadj : G.Adj i (dst e) := hsrc ▸ hor.adj e
        simp only [hsrc, ↓reduceIte, hadj, ↓reduceDIte]
        exact (hor.exists_unique_edge hadj).unique
          (Classical.choose_spec (hor.exists_unique_edge hadj).exists)
          (Or.inl ⟨hsrc, rfl⟩)
      · have hne : src e ≠ i := fun h ↦ G.ne_of_adj (hor.adj e) (h.trans hdst.symm)
        have hadj : G.Adj i (src e) := (hdst ▸ hor.adj e).symm
        simp only [hne, ↓reduceIte, hadj, ↓reduceDIte]
        exact (hor.exists_unique_edge hadj).unique
          (Classical.choose_spec (hor.exists_unique_edge hadj).exists)
          (Or.inr ⟨rfl, hdst⟩)
    · have hadj : G.Adj i j := (Finset.mem_filter.mp hj).2
      simp only [hadj, ↓reduceDIte]
      rcases Classical.choose_spec (hor.exists_unique_edge hadj).exists with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · simp only [hs, ↓reduceIte, hd]
      · simp only [hd, (G.ne_of_adj hadj).symm, ↓reduceIte]
    · have hinc := (Finset.mem_filter.mp he).2
      rcases hinc with hsrc | hdst
      · have hne : dst e ≠ i := fun h ↦ G.ne_of_adj (hor.adj e) (hsrc.trans h.symm)
        simp only [hsrc, hne, ↓reduceIte, add_zero, orientedIncMatrix_transpose_mulVec hor]
      · have hne : src e ≠ i := fun h ↦ G.ne_of_adj (hor.adj e) (h.trans hdst.symm)
        simp only [hne, hdst, ↓reduceIte, zero_add, orientedIncMatrix_transpose_mulVec hor]
        ring_nf
  · have h_rhs : Finset.univ.filter (fun j : V ↦ G.Adj i j) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hemp
    have h_lhs : Finset.univ.filter (fun e : E ↦ src e = i ∨ dst e = i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ hinc
      apply hemp
      rcases hinc with hsrc | hdst
      · exact ⟨dst e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc ▸ hor.adj e⟩⟩
      · exact ⟨src e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdst ▸ hor.adj e).symm⟩⟩
    simp [h_lhs, h_rhs]

/-- When `ξ e = x (src e) - x (dst e) + 2π k_e`, `edgeKsField src dst w ω φ ξ = ksField w ω φ x`
(`main.tex:620–621`). -/
theorem edgeKsField_eq_ksField_of_int_shift {G : SimpleGraph V} {src dst : E → V}
    (hor : OrientedEdgeSet G src dst) {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w)
    (ω : V → ℝ) (φ : ℝ) {x : V → ℝ} {ξ : E → ℝ}
    (hξ : ∀ e : E, ∃ k : ℤ, ξ e = x (src e) - x (dst e) + 2 * Real.pi * (k : ℝ)) :
    edgeKsField src dst w ω φ ξ = ksField w ω φ x := by
  classical
  have heq : edgeKsField src dst w ω φ ξ =
      edgeKsField src dst w ω φ ((orientedIncMatrix src dst)ᵀ *ᵥ x) := by
    ext i
    simp only [edgeKsField, sub_right_inj]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨k, hk⟩ := hξ e
    rw [orientedIncMatrix_transpose_mulVec hor]
    have hsin1 : Real.sin (ξ e - φ) = Real.sin (x (src e) - x (dst e) - φ) := by
      have harg : ξ e - φ = (x (src e) - x (dst e) - φ) + (k : ℝ) * (2 * Real.pi) := by
        linarith [hk]
      rw [harg, Real.sin_add_int_mul_two_pi]
    have hsin2 : Real.sin (-ξ e - φ) = Real.sin (-(x (src e) - x (dst e)) - φ) := by
      have harg : -ξ e - φ = (-(x (src e) - x (dst e)) - φ) + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith [hk]
      rw [harg, Real.sin_add_int_mul_two_pi]
    rw [hsin1, hsin2]
  rw [heq, edgeKsField_mulVec_transpose hor hw]

/-- Reduced Kuramoto–Sakaguchi vector field `\tilde{f}(z)` on `EuclideanSpace ℝ m`
(`\label{eq:ydot}`, Eq. 45). -/
noncomputable def reducedKsField {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (w : V → V → ℝ) (ω : V → ℝ) (φ : ℝ)
    (u : ι_c → ℤ) (z : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (b.R *ᵥ edgeKsField src dst w ω φ
    (((orientedIncMatrix src dst)ᵀ * b.Rᵀ) *ᵥ z.ofLp + csd.offset u))

/-- On `Ω_Σ(u)`, `reducedKsField ... (proj_u(x)) = WithLp.toLp 2 (R *ᵥ f(x))` (`\label{eq:ydot}`).
-/
theorem reducedKsField_windingProj {G : SimpleGraph V} {src dst : E → V}
    {cycFam : ι_c → GraphCycle G} (csd : CycleSpaceData G src dst cycFam)
    (b : ConsensusBasisMatrix V m) (hconn : G.Connected)
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (ω : V → ℝ) (φ : ℝ)
    {u : ι_c → ℤ} {x : V → ℝ} (hx : x ∈ windingCell cycFam u) :
    reducedKsField csd b w ω φ u (windingProj csd b u x) =
      WithLp.toLp 2 (b.R *ᵥ ksField w ω φ x) := by
  dsimp [reducedKsField]
  rw [windingProj_spec csd b hconn hx]
  unfold edgeDcc
  rw [edgeKsField_eq_ksField_of_int_shift csd.oriented hw ω φ
    (fun e ↦ exists_int_dcc (x (src e)) (x (dst e)))]

/-- A synchronous state `xs ∈ Ω_Σ(u)` maps under `proj_u` to a fixed point `reducedKsField ... = 0`
(`main.tex:661`). -/
theorem reducedKsField_windingProj_eq_zero_of_isSynchronousState
    {G : SimpleGraph V} {src dst : E → V} {cycFam : ι_c → GraphCycle G}
    (csd : CycleSpaceData G src dst cycFam) (b : ConsensusBasisMatrix V m) (hconn : G.Connected)
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) {ω : V → ℝ} {φ ωs : ℝ}
    {u : ι_c → ℤ} {xs : V → ℝ} (hx : xs ∈ windingCell cycFam u)
    (hsync : IsSynchronousState w ω φ xs ωs) :
    reducedKsField csd b w ω φ u (windingProj csd b u xs) = 0 := by
  rw [reducedKsField_windingProj csd b hconn hw ω φ hx]
  have hks : ksField w ω φ xs = ωs • (1 : V → ℝ) := by
    ext i
    simpa using hsync i
  rw [hks, Matrix.mulVec_smul, b.mulVec_one, smul_zero]
  rfl

/-- Jacobian matrix `DF(ξ) : Matrix V E ℝ` of `edgeKsField` with respect to edge differences. -/
@[expose] noncomputable def edgeKsJacobian
    (src dst : E → V) (w : V → V → ℝ) (φ : ℝ) (ξ : E → ℝ) : Matrix V E ℝ :=
  Matrix.of fun i e ↦
    -(if src e = i then w i (dst e) * Real.cos (ξ e - φ) else 0) +
     (if dst e = i then w i (src e) * Real.cos (-ξ e - φ) else 0)

omit [Fintype V] [Fintype E] in
@[simp]
theorem edgeKsJacobian_apply
    (src dst : E → V) (w : V → V → ℝ) (φ : ℝ) (ξ : E → ℝ) (i : V) (e : E) :
    edgeKsJacobian src dst w φ ξ i e =
      -(if src e = i then w i (dst e) * Real.cos (ξ e - φ) else 0) +
       (if dst e = i then w i (src e) * Real.cos (-ξ e - φ) else 0) := rfl

/-- Matrix identity `DF(ξ) Bᵀ = Df(x)` when `ξ e = x (src e) - x (dst e) + 2π k_e`
(Eq. 46, `\label{eq:indep}`). -/
theorem edgeKsJacobian_mul_inc_transpose {G : SimpleGraph V} {src dst : E → V}
    (hor : OrientedEdgeSet G src dst) {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w)
    (φ : ℝ) {x : V → ℝ} {ξ : E → ℝ}
    (hξ : ∀ e : E, ∃ k : ℤ, ξ e = x (src e) - x (dst e) + 2 * Real.pi * (k : ℝ)) :
    edgeKsJacobian src dst w φ ξ * (orientedIncMatrix src dst)ᵀ = ksJacobian w φ x := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeKsJacobian_apply,
    orientedIncMatrix_apply, ksJacobian_apply, ksOddJacobian_apply, ksEvenJacobian_apply]
  have hcos_edge : ∀ e : E,
      Real.cos (ξ e - φ) = Real.cos (x (src e) - x (dst e) - φ) ∧
      Real.cos (-ξ e - φ) = Real.cos (x (dst e) - x (src e) - φ) := by
    intro e
    obtain ⟨k, hk⟩ := hξ e
    refine ⟨?_, ?_⟩
    · have harg : ξ e - φ = (x (src e) - x (dst e) - φ) + (k : ℝ) * (2 * Real.pi) := by
        linarith [hk]
      rw [harg, Real.cos_add_int_mul_two_pi]
    · have harg : -ξ e - φ = (x (dst e) - x (src e) - φ) + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linarith [hk]
      rw [harg, Real.cos_add_int_mul_two_pi]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum_adj :
        (-∑ k : V, w i k * Real.cos φ * Real.cos (x i - x k)) +
        (-∑ k : V, w i k * Real.sin φ * Real.sin (x i - x k)) =
        -∑ k ∈ Finset.univ.filter (fun k : V ↦ G.Adj i k),
          w i k * Real.cos (x i - x k - φ) := by
      rw [← neg_add, ← Finset.sum_add_distrib, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hadj : G.Adj i k
      · simp only [hadj, ↓reduceIte, Real.cos_sub]
        ring
      · simp [hadj, hw.zero_of_not_adj hadj]
    have hsum_e :
        (∑ e : E,
          (-(if src e = i then w i (dst e) * Real.cos (ξ e - φ) else 0) +
            if dst e = i then w i (src e) * Real.cos (-ξ e - φ) else 0) *
          ((if i = src e then 1 else 0) - if i = dst e then 1 else 0)) =
        -∑ e ∈ Finset.univ.filter (fun e : E ↦ src e = i ∨ dst e = i),
          ((if src e = i then w i (dst e) * Real.cos (x i - x (dst e) - φ) else 0) +
           (if dst e = i then w i (src e) * Real.cos (x i - x (src e) - φ) else 0)) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hne : src e ≠ dst e := G.ne_of_adj (hor.adj e)
      obtain ⟨hc1, hc2⟩ := hcos_edge e
      by_cases hsrc : src e = i
      · have hdst : dst e ≠ i := fun h ↦ hne (hsrc.trans h.symm)
        simp [hsrc, hdst, Ne.symm hdst, hc1]
      · by_cases hdst : dst e = i
        · simp [hsrc, hdst, Ne.symm hsrc, hc2]
        · simp [hsrc, hdst, Ne.symm hsrc, Ne.symm hdst]
    rw [hsum_adj, hsum_e, neg_inj]
    by_cases hemp : (Finset.univ.filter (fun k : V ↦ G.Adj i k)).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hemp
      have hadj₀ : G.Adj i j₀ := (Finset.mem_filter.mp hj₀).2
      let e₀ : E := Classical.choose (hor.exists_unique_edge hadj₀).exists
      refine Finset.sum_nbij'
        (fun e ↦ if src e = i then dst e else src e)
        (fun k ↦ if hadj : G.Adj i k then
          Classical.choose (hor.exists_unique_edge hadj).exists else e₀)
        (fun e he ↦ ?_)
        (fun k hj ↦ ?_)
        (fun e he ↦ ?_)
        (fun k hk ↦ ?_)
        (fun e he ↦ ?_)
      · have hinc := (Finset.mem_filter.mp he).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hinc with hsrc | hdst
        · simp only [hsrc, ↓reduceIte]; exact hsrc ▸ hor.adj e
        · have hne : src e ≠ i := fun h ↦ G.ne_of_adj (hor.adj e) (h.trans hdst.symm)
          simp only [hne, ↓reduceIte]; exact (hdst ▸ hor.adj e).symm
      · have hadj : G.Adj i k := (Finset.mem_filter.mp hj).2
        simp only [hadj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Classical.choose_spec (hor.exists_unique_edge hadj).exists with ⟨hs, _⟩ | ⟨_, hd⟩
        · exact Or.inl hs
        · exact Or.inr hd
      · have hinc := (Finset.mem_filter.mp he).2
        rcases hinc with hsrc | hdst
        · have hadj : G.Adj i (dst e) := hsrc ▸ hor.adj e
          simp only [hsrc, ↓reduceIte, hadj, ↓reduceDIte]
          exact (hor.exists_unique_edge hadj).unique
            (Classical.choose_spec (hor.exists_unique_edge hadj).exists)
            (Or.inl ⟨hsrc, rfl⟩)
        · have hne : src e ≠ i := fun h ↦ G.ne_of_adj (hor.adj e) (h.trans hdst.symm)
          have hadj : G.Adj i (src e) := (hdst ▸ hor.adj e).symm
          simp only [hne, ↓reduceIte, hadj, ↓reduceDIte]
          exact (hor.exists_unique_edge hadj).unique
            (Classical.choose_spec (hor.exists_unique_edge hadj).exists)
            (Or.inr ⟨rfl, hdst⟩)
      · have hadj : G.Adj i k := (Finset.mem_filter.mp hk).2
        simp only [hadj, ↓reduceDIte]
        rcases Classical.choose_spec (hor.exists_unique_edge hadj).exists with ⟨hs, hd⟩ | ⟨hd, hs⟩
        · simp only [hs, ↓reduceIte, hd]
        · simp only [hd, (G.ne_of_adj hadj).symm, ↓reduceIte]
      · have hinc := (Finset.mem_filter.mp he).2
        rcases hinc with hsrc | hdst
        · have hne : dst e ≠ i := fun h ↦ G.ne_of_adj (hor.adj e) (hsrc.trans h.symm)
          simp only [hsrc, hne, ↓reduceIte, add_zero]
        · have hne : src e ≠ i := fun h ↦ G.ne_of_adj (hor.adj e) (h.trans hdst.symm)
          simp only [hne, hdst, ↓reduceIte, zero_add]
    · have h_lhs : Finset.univ.filter (fun k : V ↦ G.Adj i k) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hemp
      have h_rhs : Finset.univ.filter (fun e : E ↦ src e = i ∨ dst e = i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e _ hinc
        apply hemp
        rcases hinc with hsrc | hdst
        · exact ⟨dst e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc ▸ hor.adj e⟩⟩
        · exact ⟨src e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdst ▸ hor.adj e).symm⟩⟩
      simp [h_lhs, h_rhs]
  · simp only [hij, ↓reduceIte]
    have hji : j ≠ i := Ne.symm hij
    by_cases hadj : G.Adj i j
    · obtain ⟨e₀, he₀, hunique⟩ := hor.exists_unique_edge hadj
      rw [Finset.sum_eq_single e₀]
      · obtain ⟨hc1, hc2⟩ := hcos_edge e₀
        rcases he₀ with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · simp [hs, hd, hji, hc1, Real.cos_sub]
          ring
        · simp [hs, hd, hji, hc2, Real.cos_sub]
          ring
      · intro e _ hne_e
        by_cases hsrc_i : src e = i
        · by_cases hdst_j : dst e = j
          · exact absurd (hunique e (Or.inl ⟨hsrc_i, hdst_j⟩)) hne_e
          · simp [hsrc_i, hji, Ne.symm hdst_j]
        · by_cases hdst_i : dst e = i
          · by_cases hsrc_j : src e = j
            · exact absurd (hunique e (Or.inr ⟨hsrc_j, hdst_i⟩)) hne_e
            · simp [hsrc_i, hdst_i, Ne.symm hsrc_j, hji]
          · simp [hsrc_i, hdst_i]
      · intro hnot; exact absurd (Finset.mem_univ e₀) hnot
    · have hw0 : w i j = 0 := hw.zero_of_not_adj hadj
      have hsum0 :
          (∑ e : E,
            (-(if src e = i then w i (dst e) * Real.cos (ξ e - φ) else 0) +
              if dst e = i then w i (src e) * Real.cos (-ξ e - φ) else 0) *
            ((if j = src e then 1 else 0) - if j = dst e then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases hsrc_i : src e = i
        · by_cases hdst_j : dst e = j
          · exact absurd (hsrc_i ▸ hdst_j ▸ hor.adj e) hadj
          · simp [hsrc_i, hji, Ne.symm hdst_j]
        · by_cases hdst_i : dst e = i
          · by_cases hsrc_j : src e = j
            · exact absurd (hdst_i ▸ hsrc_j ▸ (hor.adj e).symm) hadj
            · simp [hsrc_i, hdst_i, Ne.symm hsrc_j, hji]
          · simp [hsrc_i, hdst_i]
      rw [hsum0, hw0]
      ring

omit [Fintype V] in
/-- Fréchet differentiability of `edgeKsField` with Jacobian `edgeKsJacobian`. -/
theorem hasFDerivAt_edgeKsField [DecidableEq E]
    (src dst : E → V) (w : V → V → ℝ) (ω : V → ℝ) (φ : ℝ) (ξ : E → ℝ) :
    HasFDerivAt (edgeKsField src dst w ω φ)
      (Matrix.toLin' (edgeKsJacobian src dst w φ ξ)).toContinuousLinearMap ξ := by
  have hcoord : ∀ i : V, HasFDerivAt (fun η : E → ℝ ↦ edgeKsField src dst w ω φ η i)
      (-∑ e : E,
        ((if src e = i then w i (dst e) * Real.cos (ξ e - φ) else 0) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e +
         (if dst e = i then w i (src e) * Real.cos (-ξ e - φ) else 0) •
            (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e))) ξ := by
    intro i
    have hsum : HasFDerivAt
        (fun η : E → ℝ ↦ ∑ e : E,
          ((if src e = i then w i (dst e) * (Real.sin (η e - φ) + Real.sin φ) else 0) +
           (if dst e = i then w i (src e) * (Real.sin (-η e - φ) + Real.sin φ) else 0)))
        (∑ e : E,
          ((if src e = i then w i (dst e) * Real.cos (ξ e - φ) else 0) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e +
           (if dst e = i then w i (src e) * Real.cos (-ξ e - φ) else 0) •
              (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e))) ξ := by
      convert HasFDerivAt.sum (𝕜 := ℝ) (E := E → ℝ) (F := ℝ) (u := Finset.univ)
        (A := fun e (η : E → ℝ) ↦
          ((if src e = i then w i (dst e) * (Real.sin (η e - φ) + Real.sin φ) else 0) +
           (if dst e = i then w i (src e) * (Real.sin (-η e - φ) + Real.sin φ) else 0)))
        (fun e _ ↦ ?_) using 1
      · ext η; simp
      have hproj : HasFDerivAt (fun η : E → ℝ ↦ η e)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e) ξ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).hasFDerivAt
      have h1 : HasFDerivAt (fun η : E → ℝ ↦ η e - φ)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e) ξ :=
        hproj.sub_const φ
      have hsin1 : HasFDerivAt (fun η : E → ℝ ↦ Real.sin (η e - φ) + Real.sin φ)
          (Real.cos (ξ e - φ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e) ξ :=
        (HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) ξ
          (Real.hasDerivAt_sin (ξ e - φ)) h1).add_const (Real.sin φ)
      have h2 : HasFDerivAt (fun η : E → ℝ ↦ -η e - φ)
          (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e) ξ :=
        hproj.neg.sub_const φ
      have hsin2 : HasFDerivAt (fun η : E → ℝ ↦ Real.sin (-η e - φ) + Real.sin φ)
          (Real.cos (-ξ e - φ) •
            (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e)) ξ :=
        (HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) ξ
          (Real.hasDerivAt_sin (-ξ e - φ)) h2).add_const (Real.sin φ)
      refine HasFDerivAt.add ?_ ?_
      · by_cases hsrc : src e = i
        · simp only [hsrc, ↓reduceIte]
          convert hsin1.const_mul (w i (dst e)) using 1
          ext v; simp [smul_smul, mul_assoc]
        · simp only [hsrc, ↓reduceIte, zero_smul]
          exact hasFDerivAt_const (0 : ℝ) ξ
      · by_cases hdst : dst e = i
        · simp only [hdst, ↓reduceIte]
          convert hsin2.const_mul (w i (src e)) using 1
          ext v; simp [smul_smul, mul_assoc]
        · simp only [hdst, ↓reduceIte, zero_smul]
          exact hasFDerivAt_const (0 : ℝ) ξ
    convert hsum.neg.const_add (ω i) using 1
    ext η; simp [edgeKsField, sub_eq_add_neg]
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hfun : (fun η : E → ℝ ↦ fun i : V ↦ edgeKsField src dst w ω φ η i) =
      edgeKsField src dst w ω φ := rfl
  rw [hfun] at hpi
  refine hpi.congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.pi_apply, FunLike.coe_neg,
    FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
    Pi.neg_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, edgeKsJacobian, Matrix.of_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hsrc : src e = i <;> by_cases hdst : dst e = i <;> simp [hsrc, hdst]; ring

/-- **Reduced Jacobian identity (Eq. 46, `\label{eq:indep}`)**:
for every `z ∈ \overline{P}_{u,γ}` (with `γ < π / 2`), `reducedKsField` is Fréchet differentiable
at `z` with derivative `D\tilde{f}(z) = R Df(x) Rᵀ` for a preimage `x ∈ Δ_G(γ)`. -/
theorem exists_preimage_and_hasFDerivAt_reducedKsField
    {G : SimpleGraph V} {src dst : E → V} {cycFam : ι_c → GraphCycle G}
    (csd : CycleSpaceData G src dst cycFam) (b : ConsensusBasisMatrix V m)
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (ω : V → ℝ) (φ : ℝ)
    {u : ι_c → ℤ} {γ : ℝ} (hγpi : γ < Real.pi / 2)
    {z : EuclideanSpace ℝ m} (hz : z ∈ closedCohesivePolytope csd b u γ) :
    ∃ x : V → ℝ, x ∈ cohesiveSet G γ ∧
      HasFDerivAt (reducedKsField csd b w ω φ u)
        (Matrix.toLpCLM 2 (b.R * ksJacobian w φ x * b.Rᵀ)) z := by
  classical
  set M := (orientedIncMatrix src dst)ᵀ * b.Rᵀ
  set ξ₀ := M *ᵥ z.ofLp + csd.offset u
  have hCξ₀ : csd.C *ᵥ ξ₀ = (2 * Real.pi) • (fun r : ι_c ↦ (u r : ℝ)) := by
    dsimp [ξ₀, M]
    rw [Matrix.mulVec_add,
      Matrix.mulVec_mulVec z.ofLp csd.C ((orientedIncMatrix src dst)ᵀ * b.Rᵀ),
      ← Matrix.mul_assoc, csd.C_mul_inc_transpose, Matrix.zero_mul, Matrix.zero_mulVec, zero_add]
    dsimp [CycleSpaceData.offset]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, csd.C_mul_C_dag, Matrix.one_mulVec]
  obtain ⟨x, hx_lift⟩ := csd.exists_lift_of_cycle_int ξ₀ u hCξ₀
  have hxdcc : ∀ e : E, dcc (x (src e)) (x (dst e)) = ξ₀ e := by
    intro e
    obtain ⟨k, hk⟩ := hx_lift e
    have hbound : |ξ₀ e| ≤ γ := hz e
    have hpi : γ < Real.pi := hγpi.trans (half_lt_self Real.pi_pos)
    have hmem : ξ₀ e ∈ Set.Ico (-Real.pi) Real.pi := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
      exact ⟨by linarith, by linarith⟩
    exact (eq_dcc_of_mem_Ico hk hmem).symm
  have hx_coh : x ∈ cohesiveSet G γ := by
    intro i j hadj
    obtain ⟨e, he, _⟩ := csd.oriented.exists_unique_edge hadj
    have he_bound : |dcc (x (src e)) (x (dst e))| ≤ γ := by
      rw [hxdcc e]
      exact hz e
    rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rwa [hs, hd] at he_bound
    · have hpi : γ < Real.pi := hγpi.trans (half_lt_self Real.pi_pos)
      obtain ⟨k, hk⟩ := exists_int_dcc (x (src e)) (x (dst e))
      have hneg_mem : -dcc (x (src e)) (x (dst e)) ∈ Set.Ico (-Real.pi) Real.pi := by
        obtain ⟨hlo, hhi⟩ := abs_le.mp he_bound
        exact ⟨by linarith, by linarith⟩
      have hdcc_symm : dcc (x (dst e)) (x (src e)) = -dcc (x (src e)) (x (dst e)) := by
        refine (eq_dcc_of_mem_Ico (k := -k) ?_ hneg_mem).symm
        push_cast
        linarith [hk]
      rw [← hs, ← hd, hdcc_symm, abs_neg]
      exact he_bound
  refine ⟨x, hx_coh, ?_⟩
  let L₁ : EuclideanSpace ℝ m →L[ℝ] (E → ℝ) :=
    ((Matrix.toLin' M).comp (WithLp.linearEquiv 2 ℝ (m → ℝ)).toLinearMap).toContinuousLinearMap
  let g₁ : EuclideanSpace ℝ m → E → ℝ := fun w' ↦ L₁ w' + csd.offset u
  have hg₁ : HasFDerivAt g₁ L₁ z := L₁.hasFDerivAt.add_const (csd.offset u)
  let L₂ : (V → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
    ((WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap.comp
      (Matrix.toLin' b.R)).toContinuousLinearMap
  have hg₂ : HasFDerivAt (edgeKsField src dst w ω φ)
      (Matrix.toLin' (edgeKsJacobian src dst w φ ξ₀)).toContinuousLinearMap (g₁ z) :=
    hasFDerivAt_edgeKsField src dst w ω φ ξ₀
  have hcomp := L₂.hasFDerivAt.comp z (hg₂.comp z hg₁)
  have hfun : (L₂ ∘ edgeKsField src dst w ω φ ∘ g₁) = reducedKsField csd b w ω φ u := by
    ext w' k
    rfl
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext w' k
  have hjac := edgeKsJacobian_mul_inc_transpose csd.oriented hw φ hx_lift
  simp only [ContinuousLinearMap.comp_apply, L₂, L₁, Matrix.toLpCLM_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, Matrix.toLin'_apply]
  have hstep :
      b.R *ᵥ (edgeKsJacobian src dst w φ ξ₀ *ᵥ (M *ᵥ w'.ofLp)) =
      (b.R * ksJacobian w φ x * b.Rᵀ) *ᵥ w'.ofLp := by
    calc b.R *ᵥ (edgeKsJacobian src dst w φ ξ₀ *ᵥ (M *ᵥ w'.ofLp))
      _ = (b.R * (edgeKsJacobian src dst w φ ξ₀ * M)) *ᵥ w'.ofLp := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (b.R * (edgeKsJacobian src dst w φ ξ₀ * (orientedIncMatrix src dst)ᵀ) * b.Rᵀ) *ᵥ
            w'.ofLp := by
            dsimp [M]; simp only [Matrix.mul_assoc]
      _ = (b.R * ksJacobian w φ x * b.Rᵀ) *ᵥ w'.ofLp := by rw [hjac]
  exact congrFun hstep k

/-- **Eq. (47) (`\label{eq:id_logseminorm}`) & Theorem 3**:
for `φ ∈ (0, π / 2)` and `0 < γ < γ̄`, every `z ∈ \overline{P}_{u,γ}` satisfies
`μ_2(D\tilde{f}(z)) ≤ -semicontractionRate hw hcard φ γ < 0`. -/
theorem fderiv_reducedKsField_logNorm_le [Nonempty m]
    {G : SimpleGraph V} {src dst : E → V} {cycFam : ι_c → GraphCycle G}
    (csd : CycleSpaceData G src dst cycFam) (b : ConsensusBasisMatrix V m)
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (ω : V → ℝ) {φ γ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ)
    (u : ι_c → ℤ) {z : EuclideanSpace ℝ m} (hz : z ∈ closedCohesivePolytope csd b u γ) :
    (fderiv ℝ (reducedKsField csd b w ω φ u) z).logNorm ≤
      -semicontractionRate hw hcard φ γ := by
  classical
  have hγpi : γ < Real.pi / 2 :=
    hγlt.trans (maxCohesivenessAngle_mem_Ioo hw hconn hcard hφ0 hφpi).2
  obtain ⟨x, hx_coh, hfd⟩ :=
    exists_preimage_and_hasFDerivAt_reducedKsField csd b hw ω φ hγpi hz
  rw [hfd.fderiv, ← Matrix.lpLogNorm_def]
  exact lpLogNorm_reduced_ksJacobian_le b hw hconn hcard hφ0 hφpi hγ0 hγlt hx_coh

/-- **Strong infinitesimal contractivity of the reduced dynamics (`main.tex:540`)**:
for `φ ∈ (0, π / 2)` and `0 < γ < γ̄`, `reducedKsField` is strongly infinitesimally contracting on
the convex polytope `\overline{P}_{u,γ}` with contraction rate `semicontractionRate hw hcard φ γ`.
-/
theorem isStronglyContractingAutonomousOn_reducedKsField [Nonempty m]
    {G : SimpleGraph V} {src dst : E → V} {cycFam : ι_c → GraphCycle G}
    (csd : CycleSpaceData G src dst cycFam) (b : ConsensusBasisMatrix V m)
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (ω : V → ℝ) {φ γ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ)
    (u : ι_c → ℤ) :
    ODE.IsStronglyContractingAutonomousOn (closedCohesivePolytope csd b u γ)
      (semicontractionRate hw hcard φ γ) (reducedKsField csd b w ω φ u) := by
  rw [ODE.isStronglyContractingAutonomousOn_iff]
  exact ⟨semicontractionRate_pos hw hconn hcard hφ0 hφpi hγ0 hγlt,
    fun _ hz ↦ fderiv_reducedKsField_logNorm_le csd b hw hconn hcard ω hφ0 hφpi hγ0 hγlt u hz⟩

/-- **Exponential convergence of reduced trajectories (`main.tex:539`)**:
any two trajectories `z₁, z₂` of `\dot{z} = \tilde{f}(z)` remaining in `\overline{P}_{u,γ}` for
`t ≥ t₀` contract exponentially at rate `c = semicontractionRate hw hcard φ γ`. -/
theorem norm_sub_le_exp_mul_of_mem_closedCohesivePolytope [Nonempty m]
    {G : SimpleGraph V} {src dst : E → V} {cycFam : ι_c → GraphCycle G}
    (csd : CycleSpaceData G src dst cycFam) (b : ConsensusBasisMatrix V m)
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (ω : V → ℝ) {φ γ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ)
    (u : ι_c → ℤ) {z₁ z₂ : ℝ → EuclideanSpace ℝ m} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hz₁_cont : ContinuousOn z₁ (Set.Ici t₀))
    (hz₂_cont : ContinuousOn z₂ (Set.Ici t₀))
    (hz₁_mem : ∀ t ≥ t₀, z₁ t ∈ closedCohesivePolytope csd b u γ)
    (hz₂_mem : ∀ t ≥ t₀, z₂ t ∈ closedCohesivePolytope csd b u γ)
    (hz₁_sol : ∀ t ≥ t₀,
      HasDerivWithinAt z₁ (reducedKsField csd b w ω φ u (z₁ t)) (Set.Ici t) t)
    (hz₂_sol : ∀ t ≥ t₀,
      HasDerivWithinAt z₂ (reducedKsField csd b w ω φ u (z₂ t)) (Set.Ici t) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖z₁ t - z₂ t‖ ≤
      Real.exp (-semicontractionRate hw hcard φ γ * (t - t₀)) * ‖z₁ t₀ - z₂ t₀‖ := by
  classical
  have hγpi : γ < Real.pi / 2 :=
    hγlt.trans (maxCohesivenessAngle_mem_Ioo hw hconn hcard hφ0 hφpi).2
  have hdiff : ∀ z ∈ closedCohesivePolytope csd b u γ,
      DifferentiableAt ℝ (reducedKsField csd b w ω φ u) z := fun z hz ↦
    (exists_preimage_and_hasFDerivAt_reducedKsField
      csd b hw ω φ hγpi hz).choose_spec.2.differentiableAt
  have hsc := isStronglyContractingAutonomousOn_reducedKsField
    csd b hw hconn hcard ω hφ0 hφpi hγ0 hγlt u
  exact ODE.norm_sub_le_exp_mul_of_isStronglyContractingOn
    (convex_closedCohesivePolytope csd b u γ) hsc.isStronglyContractingOn
    ht₀ (fun _ _ z hz ↦ hdiff z hz) hz₁_cont hz₂_cont hz₁_mem hz₂_mem hz₁_sol hz₂_sol ht

/-- **Lemma 5 (`\label{lem:amu}`, closed polytope version)**:
for `φ ∈ (0, π / 2)` and `0 < γ < γ̄`, the reduced system `\dot{z} = \tilde{f}(z)` has at most
one fixed point in `\overline{P}_{u,γ}`. -/
theorem atMostUnique_fixedPoint_closedCohesivePolytope [Nonempty m]
    {G : SimpleGraph V} {src dst : E → V} {cycFam : ι_c → GraphCycle G}
    (csd : CycleSpaceData G src dst cycFam) (b : ConsensusBasisMatrix V m)
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (ω : V → ℝ) {φ γ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ)
    (u : ι_c → ℤ) {z₁ z₂ : EuclideanSpace ℝ m}
    (hz₁ : z₁ ∈ closedCohesivePolytope csd b u γ)
    (hz₂ : z₂ ∈ closedCohesivePolytope csd b u γ)
    (hf₁ : reducedKsField csd b w ω φ u z₁ = 0)
    (hf₂ : reducedKsField csd b w ω φ u z₂ = 0) :
    z₁ = z₂ := by
  classical
  have hγpi : γ < Real.pi / 2 :=
    hγlt.trans (maxCohesivenessAngle_mem_Ioo hw hconn hcard hφ0 hφpi).2
  have hdiff : ∀ z ∈ closedCohesivePolytope csd b u γ,
      DifferentiableAt ℝ (reducedKsField csd b w ω φ u) z := by
    intro z hz
    exact (exists_preimage_and_hasFDerivAt_reducedKsField
      csd b hw ω φ hγpi hz).choose_spec.2.differentiableAt
  have htan := ODE.normTangentPos_sub_le_of_fderiv_logNorm_le
    (convex_closedCohesivePolytope csd b u γ) hdiff
    (fun z hz ↦ fderiv_reducedKsField_logNorm_le csd b hw hconn hcard ω hφ0 hφpi hγ0 hγlt u hz)
    hz₁ hz₂
  rw [hf₁, hf₂, sub_self, NormedSpace.normTangentPos_zero_right] at htan
  have hc : 0 < semicontractionRate hw hcard φ γ :=
    semicontractionRate_pos hw hconn hcard hφ0 hφpi hγ0 hγlt
  have hnorm0 : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Lemma 5 (`\label{lem:amu}`, open polytope `P_{u,γ}` version)**:
for `φ ∈ (0, π / 2)` and `0 < γ < γ̄`, the reduced system `\dot{z} = \tilde{f}(z)` has at most
one fixed point in `P_{u,γ}`. -/
theorem atMostUnique_fixedPoint_openCohesivePolytope [Nonempty m]
    {G : SimpleGraph V} {src dst : E → V} {cycFam : ι_c → GraphCycle G}
    (csd : CycleSpaceData G src dst cycFam) (b : ConsensusBasisMatrix V m)
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (ω : V → ℝ) {φ γ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ)
    (u : ι_c → ℤ) {z₁ z₂ : EuclideanSpace ℝ m}
    (hz₁ : z₁ ∈ openCohesivePolytope csd b u γ)
    (hz₂ : z₂ ∈ openCohesivePolytope csd b u γ)
    (hf₁ : reducedKsField csd b w ω φ u z₁ = 0)
    (hf₂ : reducedKsField csd b w ω φ u z₂ = 0) :
    z₁ = z₂ :=
  atMostUnique_fixedPoint_closedCohesivePolytope csd b hw hconn hcard ω hφ0 hφpi hγ0 hγlt u
    (openCohesivePolytope_subset_closedCohesivePolytope csd b u γ hz₁)
    (openCohesivePolytope_subset_closedCohesivePolytope csd b u γ hz₂)
    hf₁ hf₂

/-- **Theorem 4 (`\label{thm:amu}`, At most uniqueness of synchronous states)**:
let `φ ∈ (0, π / 2)` and `0 < γ < γ̄`, and let `u : ι_c → ℤ`. Up to a uniform phase shift `ρ 1`
and integer multiples `2π ℓ` (`ℓ : V → ℤ`), there is at most one synchronous state of the
Kuramoto–Sakaguchi model in the `γ`-cohesive `u`-winding cell `Γ(u, γ)`. -/
theorem atMostUnique_synchronousState_in_cohesiveWindingCell
    {G : SimpleGraph V} {src dst : E → V} {cycFam : ι_c → GraphCycle G}
    (csd : CycleSpaceData G src dst cycFam)
    {w : V → V → ℝ} (hw : IsPositiveGraphWeight G w) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (ω : V → ℝ) {φ γ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 2)
    (hγ0 : 0 < γ) (hγlt : γ < maxCohesivenessAngle hw hcard φ)
    (u : ι_c → ℤ) {xs xt : V → ℝ} {ωs ωt : ℝ}
    (hxs : xs ∈ cohesiveWindingCell cycFam u γ)
    (hxt : xt ∈ cohesiveWindingCell cycFam u γ)
    (hsync_s : IsSynchronousState w ω φ xs ωs)
    (hsync_t : IsSynchronousState w ω φ xt ωt) :
    ∃ (ρ : ℝ) (ℓ : V → ℤ), ∀ i : V, xs i - xt i = ρ + 2 * Real.pi * (ℓ i : ℝ) := by
  let b := defaultConsensusBasisMatrix V hcard
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  have hzs_mem : windingProj csd b u xs ∈ closedCohesivePolytope csd b u γ :=
    windingProj_mem_closedCohesivePolytope csd b hconn hxs
  have hzt_mem : windingProj csd b u xt ∈ closedCohesivePolytope csd b u γ :=
    windingProj_mem_closedCohesivePolytope csd b hconn hxt
  have hzs_fp : reducedKsField csd b w ω φ u (windingProj csd b u xs) = 0 :=
    reducedKsField_windingProj_eq_zero_of_isSynchronousState csd b hconn hw hxs.1 hsync_s
  have hzt_fp : reducedKsField csd b w ω φ u (windingProj csd b u xt) = 0 :=
    reducedKsField_windingProj_eq_zero_of_isSynchronousState csd b hconn hw hxt.1 hsync_t
  have hz_eq : windingProj csd b u xs = windingProj csd b u xt :=
    atMostUnique_fixedPoint_closedCohesivePolytope csd b hw hconn hcard ω hφ0 hφpi hγ0 hγlt u
      hzs_mem hzt_mem hzs_fp hzt_fp
  have hdcc_eq : edgeDcc src dst xs = edgeDcc src dst xt :=
    (windingProj_eq_iff csd b hconn hxs.1 hxt.1).mp hz_eq
  exact exists_shift_add_two_pi_mul_int_of_edgeDcc_eq csd.oriented hconn hdcc_eq

end ReducedDynamicsAndTheorem4

end Papers.arxiv_2303_10127
