module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2312_11888.Measurements

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Displacement Constraints in 3-D and Coplanar Networks

This module formalizes 5-node 3-D displacement constraints and 4-node coplanar displacement
constraints, their existence via linear dimension counting, local-frame equivalence under
$\mathrm{SO}(3)$, and graph tuple index sets under standard Lean axioms.

## Main declarations

- **3-D displacement constraints**: `IsDispConstraint`, `fin4_ne_zero_iff_sum_sq_ne_zero`,
  `exists_isDispConstraint`, `canonicalDispWeights`, `isDispConstraint_canonicalDispWeights`,
  `isDispConstraint_iff_local`, `dispTuples`, `dispTupleFinset`,
  `exists_mem_dispTuples_of_four_le_degree`.
- **Coplanar displacement constraints**: `affinePlane`, `IsCoplanarDispConstraint`,
  `exists_isCoplanarDispConstraint_of_coplanar`, `coplanarDispTuples`,
  `coplanarDispTupleFinset`, `exists_mem_coplanarDispTuples_of_three_le_degree`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section II.D (Displacement Constraint): eqs. `\eqref{root}`–`\eqref{wmi}` and
  `\mathcal{X}_{\mathcal{G}}`.
- Section IV.B and Appendix B (Displacement Constraint in a Plane): eq. `\eqref{hy11}` and
  Definition 7 (`\label{df1}`, eqs. `\eqref{hy}`–`\eqref{pq2}`).

## Formalization notes

None. (Display eq. `(56)` in Appendix B omits `= 0` typographically, while the matching eq. `(38)`
in Section IV.B states `= 0` explicitly.)
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2312_11888

/-! ### Section II.D: Displacement Constraints -/

section DisplacementConstraints

variable {V : Type*}

/-- Five-node 3-D displacement constraint $\mu_0 (p_j - p_i) + \mu_1 (p_k - p_i) +
\mu_2 (p_h - p_i) + \mu_3 (p_l - p_i) = 0$ with nonzero weight vector $\mu \ne 0$. -/
def IsDispConstraint (p : V → EuclideanSpace ℝ (Fin 3)) (i j k h l : V)
    (μ : Fin 4 → ℝ) : Prop :=
  μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) + μ 3 • (p l - p i) = 0 ∧
    μ ≠ 0

/-- Definitional unfolding of `IsDispConstraint`. -/
theorem isDispConstraint_def (p : V → EuclideanSpace ℝ (Fin 3)) (i j k h l : V)
    (μ : Fin 4 → ℝ) :
    IsDispConstraint p i j k h l μ ↔
      μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) + μ 3 • (p l - p i) = 0 ∧
        μ ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsDispConstraint`. -/
@[simp, grind =]
theorem isDispConstraint_iff (p : V → EuclideanSpace ℝ (Fin 3)) (i j k h l : V)
    (μ : Fin 4 → ℝ) :
    IsDispConstraint p i j k h l μ ↔
      μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) + μ 3 • (p l - p i) = 0 ∧
        μ ≠ 0 :=
  Iff.rfl

/-- Equivalence between `μ ≠ 0` and $\mu_0^2 + \mu_1^2 + \mu_2^2 + \mu_3^2 \ne 0$
for $\mu \in \mathbb{R}^4$. -/
theorem fin4_ne_zero_iff_sum_sq_ne_zero (μ : Fin 4 → ℝ) :
    μ ≠ 0 ↔ μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 + μ 3 ^ 2 ≠ 0 := by
  constructor
  · intro hμ hsum
    apply hμ
    have h0 : μ 0 ^ 2 = 0 := by
      nlinarith [sq_nonneg (μ 0), sq_nonneg (μ 1), sq_nonneg (μ 2), sq_nonneg (μ 3)]
    have h1 : μ 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (μ 0), sq_nonneg (μ 1), sq_nonneg (μ 2), sq_nonneg (μ 3)]
    have h2 : μ 2 ^ 2 = 0 := by
      nlinarith [sq_nonneg (μ 0), sq_nonneg (μ 1), sq_nonneg (μ 2), sq_nonneg (μ 3)]
    have h3 : μ 3 ^ 2 = 0 := by
      nlinarith [sq_nonneg (μ 0), sq_nonneg (μ 1), sq_nonneg (μ 2), sq_nonneg (μ 3)]
    ext idx
    fin_cases idx
    · exact sq_eq_zero_iff.mp h0
    · exact sq_eq_zero_iff.mp h1
    · exact sq_eq_zero_iff.mp h2
    · exact sq_eq_zero_iff.mp h3
  · intro hsum hμ
    apply hsum
    simp [hμ]

/-- Existence of a nontrivial 3-D displacement constraint for any 5-tuple of vertices in
$\mathbb{R}^3$, proved via dimension counting ($4 > 3$). -/
theorem exists_isDispConstraint (p : V → EuclideanSpace ℝ (Fin 3)) (i j k h l : V) :
    ∃ μ : Fin 4 → ℝ, IsDispConstraint p i j k h l μ := by
  let T : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun μ =>
        μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) + μ 3 • (p l - p i)
      map_add' := fun μ ν => by
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun r μ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) < Module.finrank ℝ (Fin 4 → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]
    norm_num
  obtain ⟨μ, hμ_ker, hμ_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt (f := T))
  exact ⟨μ, LinearMap.mem_ker.mp hμ_ker, hμ_ne⟩

/-- Canonical displacement constraint weights on `(p, i, j, k, h, l)` independent of any
underlying graph. -/
noncomputable def canonicalDispWeights (p : V → EuclideanSpace ℝ (Fin 3)) (i j k h l : V) :
    Fin 4 → ℝ :=
  Classical.choose (exists_isDispConstraint p i j k h l)

/-- The canonical displacement weights satisfy `IsDispConstraint`. -/
theorem isDispConstraint_canonicalDispWeights (p : V → EuclideanSpace ℝ (Fin 3))
    (i j k h l : V) :
    IsDispConstraint p i j k h l (canonicalDispWeights p i j k h l) :=
  Classical.choose_spec (exists_isDispConstraint p i j k h l)

/-- Local-frame equivalence for 3-D displacement constraints: under $Q \in \mathrm{SO}(3)$,
the global displacement constraint holds if and only if the same weights satisfy the local
relative position equation. -/
theorem isDispConstraint_iff_local {p : V → EuclideanSpace ℝ (Fin 3)} {i j k h l : V}
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {e_ij e_ik e_ih e_il : EuclideanSpace ℝ (Fin 3)}
    (hij : p j - p i = Q.toEuclideanLin e_ij) (hik : p k - p i = Q.toEuclideanLin e_ik)
    (hih : p h - p i = Q.toEuclideanLin e_ih) (hil : p l - p i = Q.toEuclideanLin e_il)
    (μ : Fin 4 → ℝ) :
    IsDispConstraint p i j k h l μ ↔
      μ 0 • e_ij + μ 1 • e_ik + μ 2 • e_ih + μ 3 • e_il = 0 ∧ μ ≠ 0 := by
  rw [isDispConstraint_iff, hij, hik, hih, hil]
  have hmap : μ 0 • Q.toEuclideanLin e_ij + μ 1 • Q.toEuclideanLin e_ik +
      μ 2 • Q.toEuclideanLin e_ih + μ 3 • Q.toEuclideanLin e_il =
      Q.toEuclideanLin (μ 0 • e_ij + μ 1 • e_ik + μ 2 • e_ih + μ 3 • e_il) := by
    simp only [map_add, map_smul]
  rw [hmap]
  constructor
  · rintro ⟨hz, hμ⟩
    refine ⟨?_, hμ⟩
    rw [← norm_eq_zero, ← norm_toEuclideanLin_of_mem_specialOrthogonalGroup hQ, hz, norm_zero]
  · rintro ⟨hz, hμ⟩
    exact ⟨by rw [hz, map_zero], hμ⟩

/-- The set $\mathcal{X}_{\mathcal{G}}$ of ordered 5-tuples `(i, j, k, h, l)` where
`j, k, h, l` are neighbors of `i` in `G` with `j < k < h < l`. -/
def dispTuples [LinearOrder V] (G : SimpleGraph V) : Set (V × V × V × V × V) :=
  { t | G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2.1 ∧ G.Adj t.1 t.2.2.2.1 ∧ G.Adj t.1 t.2.2.2.2 ∧
    t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧ t.2.2.2.1 < t.2.2.2.2 }

/-- Membership characterization for `dispTuples`. -/
@[simp, grind =]
theorem mem_dispTuples [LinearOrder V] (G : SimpleGraph V) (i j k h l : V) :
    (i, j, k, h, l) ∈ dispTuples G ↔
      G.Adj i j ∧ G.Adj i k ∧ G.Adj i h ∧ G.Adj i l ∧ j < k ∧ k < h ∧ h < l :=
  Iff.rfl

/-- Finite set of displacement tuples $\mathcal{X}_{\mathcal{G}}$ for a finite graph. -/
noncomputable def dispTupleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (V × V × V × V × V) :=
  (Finset.univ : Finset (V × V × V × V × V)).filter fun t =>
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2.1 ∧ G.Adj t.1 t.2.2.2.1 ∧ G.Adj t.1 t.2.2.2.2 ∧
      t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧ t.2.2.2.1 < t.2.2.2.2

/-- Membership characterization for `dispTupleFinset`. -/
@[simp, grind =]
theorem mem_dispTupleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j k h l : V) :
    (i, j, k, h, l) ∈ dispTupleFinset G ↔
      G.Adj i j ∧ G.Adj i k ∧ G.Adj i h ∧ G.Adj i l ∧ j < k ∧ k < h ∧ h < l := by
  simp [dispTupleFinset]

/-- Coercion of `dispTupleFinset G` to `Set` equals `dispTuples G`. -/
@[simp, norm_cast]
theorem coe_dispTupleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (dispTupleFinset G : Set (V × V × V × V × V)) = dispTuples G := by
  ext ⟨i, j, k, h, l⟩
  simp

/-- Every vertex of degree at least 4 in a locally finite graph belongs to a tuple in
`dispTuples G`. -/
theorem exists_mem_dispTuples_of_four_le_degree [LinearOrder V] (G : SimpleGraph V)
    (i : V) [Fintype (G.neighborSet i)] (hdeg : 4 ≤ G.degree i) :
    ∃ j k h l : V, (i, j, k, h, l) ∈ dispTuples G := by
  let s := G.neighborFinset i
  have hs : 4 ≤ s.card := by simpa [s, SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  let f := s.orderEmbOfFin rfl
  refine ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩, ?_⟩
  rw [mem_dispTuples]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (G.mem_neighborFinset i _).mp (s.orderEmbOfFin_mem rfl ⟨0, by omega⟩)
  · exact (G.mem_neighborFinset i _).mp (s.orderEmbOfFin_mem rfl ⟨1, by omega⟩)
  · exact (G.mem_neighborFinset i _).mp (s.orderEmbOfFin_mem rfl ⟨2, by omega⟩)
  · exact (G.mem_neighborFinset i _).mp (s.orderEmbOfFin_mem rfl ⟨3, by omega⟩)
  · exact f.strictMono (Fin.mk_lt_mk.mpr (by decide))
  · exact f.strictMono (Fin.mk_lt_mk.mpr (by decide))
  · exact f.strictMono (Fin.mk_lt_mk.mpr (by decide))

end DisplacementConstraints

/-! ### Section IV.B & Appendix B: Coplanar Displacement Constraints -/

section CoplanarDisplacementConstraints

variable {V : Type*}

/-- Affine plane $\{\varphi \in \mathbb{R}^3 \mid \langle \varphi, b \rangle = c\}$ in
$\mathbb{R}^3$ (Definition 7 of `bare_jrnl.tex`, eq. `\eqref{hy}`, for $b \ne 0$). -/
def affinePlane (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { φ | ⟪φ, b⟫_ℝ = c }

/-- Membership characterization for `affinePlane`. -/
@[simp, grind =]
theorem mem_affinePlane (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (φ : EuclideanSpace ℝ (Fin 3)) :
    φ ∈ affinePlane b c ↔ ⟪φ, b⟫_ℝ = c :=
  Iff.rfl

/-- Four-node coplanar displacement constraint $\mu_0 (p_j - p_i) + \mu_1 (p_k - p_i) +
\mu_2 (p_h - p_i) = 0$ with nonzero weight vector $\mu \ne 0$. -/
def IsCoplanarDispConstraint (p : V → EuclideanSpace ℝ (Fin 3)) (i j k h : V)
    (μ : Fin 3 → ℝ) : Prop :=
  μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) = 0 ∧ μ ≠ 0

/-- Definitional unfolding of `IsCoplanarDispConstraint`. -/
theorem isCoplanarDispConstraint_def (p : V → EuclideanSpace ℝ (Fin 3)) (i j k h : V)
    (μ : Fin 3 → ℝ) :
    IsCoplanarDispConstraint p i j k h μ ↔
      μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) = 0 ∧ μ ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsCoplanarDispConstraint`. -/
@[simp, grind =]
theorem isCoplanarDispConstraint_iff (p : V → EuclideanSpace ℝ (Fin 3)) (i j k h : V)
    (μ : Fin 3 → ℝ) :
    IsCoplanarDispConstraint p i j k h μ ↔
      μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i) = 0 ∧ μ ≠ 0 :=
  Iff.rfl

/-- Existence of a nontrivial 4-node coplanar displacement constraint when $p_i, p_j, p_k, p_h$
lie on an affine plane `affinePlane b c` with $b \ne 0$. -/
theorem exists_isCoplanarDispConstraint_of_coplanar
    {p : V → EuclideanSpace ℝ (Fin 3)} {i j k h : V}
    {b : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hb : b ≠ 0)
    (hplane : ∀ v ∈ ({i, j, k, h} : Set V), p v ∈ affinePlane b c) :
    ∃ μ : Fin 3 → ℝ, IsCoplanarDispConstraint p i j k h μ := by
  have hi : ⟪p i, b⟫_ℝ = c := hplane i (by simp)
  have hj : ⟪p j, b⟫_ℝ = c := hplane j (by simp)
  have hk : ⟪p k, b⟫_ℝ = c := hplane k (by simp)
  have hh : ⟪p h, b⟫_ℝ = c := hplane h (by simp)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ b)ᗮ
  have memS : ∀ {v : V}, ⟪p v, b⟫_ℝ = c → p v - p i ∈ S := fun hv => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, hv, hi, sub_self]
  have hji : p j - p i ∈ S := memS hj
  have hki : p k - p i ∈ S := memS hk
  have hhi : p h - p i ∈ S := memS hh
  let T : (Fin 3 → ℝ) →ₗ[ℝ] S :=
    { toFun := fun μ =>
        ⟨μ 0 • (p j - p i) + μ 1 • (p k - p i) + μ 2 • (p h - p i),
          S.add_mem (S.add_mem (S.smul_mem _ hji) (S.smul_mem _ hki)) (S.smul_mem _ hhi)⟩
      map_add' := fun μ ν => Subtype.ext <| by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]
        abel
      map_smul' := fun r μ => Subtype.ext <| by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul] }
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hS : Module.finrank ℝ S = 2 := Submodule.finrank_orthogonal_span_singleton hb
  have hlt : Module.finrank ℝ S < Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [hS, Module.finrank_fin_fun]
    norm_num
  obtain ⟨μ, hμ_ker, hμ_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt (f := T))
  refine ⟨μ, ?_, hμ_ne⟩
  exact congrArg Subtype.val (LinearMap.mem_ker.mp hμ_ker)

/-- The set of ordered 4-tuples `(i, j, k, h)` where `j, k, h` are neighbors of `i` in `G`
with `j < k < h`. -/
def coplanarDispTuples [LinearOrder V] (G : SimpleGraph V) : Set (V × V × V × V) :=
  { t | G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2.1 ∧ G.Adj t.1 t.2.2.2 ∧
    t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 }

/-- Membership characterization for `coplanarDispTuples`. -/
@[simp, grind =]
theorem mem_coplanarDispTuples [LinearOrder V] (G : SimpleGraph V) (i j k h : V) :
    (i, j, k, h) ∈ coplanarDispTuples G ↔
      G.Adj i j ∧ G.Adj i k ∧ G.Adj i h ∧ j < k ∧ k < h :=
  Iff.rfl

/-- Finite set of coplanar displacement 4-tuples for a finite graph. -/
noncomputable def coplanarDispTupleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (V × V × V × V) :=
  (Finset.univ : Finset (V × V × V × V)).filter fun t =>
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2.1 ∧ G.Adj t.1 t.2.2.2 ∧
      t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2

/-- Membership characterization for `coplanarDispTupleFinset`. -/
@[simp, grind =]
theorem mem_coplanarDispTupleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j k h : V) :
    (i, j, k, h) ∈ coplanarDispTupleFinset G ↔
      G.Adj i j ∧ G.Adj i k ∧ G.Adj i h ∧ j < k ∧ k < h := by
  simp [coplanarDispTupleFinset]

/-- Coercion of `coplanarDispTupleFinset G` to `Set` equals `coplanarDispTuples G`. -/
@[simp, norm_cast]
theorem coe_coplanarDispTupleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (coplanarDispTupleFinset G : Set (V × V × V × V)) = coplanarDispTuples G := by
  ext ⟨i, j, k, h⟩
  simp

/-- Every vertex of degree at least 3 in a locally finite graph belongs to a tuple in
`coplanarDispTuples G`. -/
theorem exists_mem_coplanarDispTuples_of_three_le_degree [LinearOrder V] (G : SimpleGraph V)
    (i : V) [Fintype (G.neighborSet i)] (hdeg : 3 ≤ G.degree i) :
    ∃ j k h : V, (i, j, k, h) ∈ coplanarDispTuples G := by
  let s := G.neighborFinset i
  have hs : 3 ≤ s.card := by simpa [s, SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  let f := s.orderEmbOfFin rfl
  refine ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, ?_⟩
  rw [mem_coplanarDispTuples]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (G.mem_neighborFinset i _).mp (s.orderEmbOfFin_mem rfl ⟨0, by omega⟩)
  · exact (G.mem_neighborFinset i _).mp (s.orderEmbOfFin_mem rfl ⟨1, by omega⟩)
  · exact (G.mem_neighborFinset i _).mp (s.orderEmbOfFin_mem rfl ⟨2, by omega⟩)
  · exact f.strictMono (Fin.mk_lt_mk.mpr (by decide))
  · exact f.strictMono (Fin.mk_lt_mk.mpr (by decide))

end CoplanarDisplacementConstraints

end Papers.arxiv_2312_11888
