module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kapovich, Bernhard Leeb, "Domains
   of discontinuity of Lorentzian affine group actions", arXiv:2301.03707,
   https://arxiv.org/abs/2301.03707. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.UnitSphere
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.Topology.Algebra.Projectivization

/-!
# Lorentzian Affine Group Actions and Isotropic Flag Geometry: Core Definitions

This module formalizes the foundational geometric and algebraic structures from
Michael Kapovich and Bernhard Leeb, *Domains of discontinuity of Lorentzian affine group actions*
(`arXiv:2301.03707v1`):

* The ambient quadratic space $V = \mathbb{R}^{n+2,2}$ (matching $\mathbb{R}^{d,2}$ with
  $d = n + 2 \ge 2$) equipped with the signature-$(n+2, 2)$ quadratic form
  $q = x_1 y_1 + x_2 y_2 + z_1^2 + \dots + z_n^2$ and associated bilinear form
  $\langle \cdot, \cdot \rangle$.
* The orthogonal group $G = O(V, q) \cong O(n+2, 2)$, the Grassmannian $\mathrm{F}_1$ of
  isotropic lines, the partial flag manifold $\mathrm{F}_2$ of isotropic planes, and the Tits
  boundary incidence bipartite graph $\partial_{\mathrm{Tits}} X$ with edge length $\pi / 4$.
* The maximal parabolic subgroup $P_L = \mathrm{Stab}_G(L)$, the projective conic
  $Q_L \subset \mathrm{F}_1$, the open Schubert cell
  $L^{\mathrm{opp}} = \mathrm{F}_1 \setminus Q_L$, and the $P_L$-invariant Schubert cell
  decomposition $\mathrm{F}_1 = \{L\} \sqcup (Q_L \setminus \{L\}) \sqcup L^{\mathrm{opp}}$.
* The intersection ellipsoid $E_{L, \hat{L}} = Q_L \cap Q_{\hat{L}}$ for opposite isotropic lines
  $L, \hat{L} \in \mathrm{F}_1$ (Lemma 3 of `main.tex`, L393–399).

## Main declarations

* `Papers.arxiv_2301_03707.AmbientSpace`: the ambient vector space $V = \mathbb{R}^{n+2,2}$.
* `Papers.arxiv_2301_03707.bilinForm`: the symmetric bilinear form $\langle \cdot, \cdot \rangle$.
* `Papers.arxiv_2301_03707.quadForm`: the quadratic form
  $q = x_1 y_1 + x_2 y_2 + z_1^2 + \dots + z_n^2$.
* `Papers.arxiv_2301_03707.F1`: the Grassmannian $\mathrm{F}_1$ of isotropic lines in $V$.
* `Papers.arxiv_2301_03707.F2`: the partial flag manifold $\mathrm{F}_2$ of isotropic planes.
* `Papers.arxiv_2301_03707.titsBoundaryGraph`: the Tits boundary bipartite incidence graph.
* `Papers.arxiv_2301_03707.QuadricAtInfinity`: the projective conic $Q_L \subset \mathrm{F}_1$.
* `Papers.arxiv_2301_03707.OppositeCell`: the open Schubert cell $L^{\mathrm{opp}}$.
* `Papers.arxiv_2301_03707.schubert_cell_decomposition`: the $P_L$-invariant partition
  $\mathrm{F}_1 = \{L\} \cup (Q_L \setminus \{L\}) \cup L^{\mathrm{opp}}$.
* `Papers.arxiv_2301_03707.ellipsoid_inter_conics`: Lemma 3 (L393–399) identifying
  $E_{L, \hat{L}} = Q_L \cap Q_{\hat{L}}$ with the projectivized null cone in
  $V' = (L \oplus \hat{L})^\perp$.
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter
open scoped LinearAlgebra.Projectivization

/-! ### 1. The Ambient Quadratic Space $(V, q)$ -/

/-- Index type for the coordinates $(x_1, y_1, x_2, y_2, z_1, \dots, z_n)$ of
$V = \mathbb{R}^{n+2,2}$. -/
abbrev CoordIdx (n : ℕ) : Type := Fin 2 ⊕ Fin 2 ⊕ Fin n

/-- The ambient vector space $V = \mathbb{R}^{n+2,2}$ equipped with its standard Euclidean topology
and inner product. -/
abbrev AmbientSpace (n : ℕ) : Type := EuclideanSpace ℝ (CoordIdx n)

/-- Coordinate index for $x_1$. -/
abbrev idxX1 (n : ℕ) : CoordIdx n := Sum.inl 0

/-- Coordinate index for $y_1$. -/
abbrev idxY1 (n : ℕ) : CoordIdx n := Sum.inl 1

/-- Coordinate index for $x_2$. -/
abbrev idxX2 (n : ℕ) : CoordIdx n := Sum.inr (Sum.inl 0)

/-- Coordinate index for $y_2$. -/
abbrev idxY2 (n : ℕ) : CoordIdx n := Sum.inr (Sum.inl 1)

/-- Coordinate index for $z_i$ ($i \in \{1, \dots, n\}$). -/
abbrev idxZ (n : ℕ) (i : Fin n) : CoordIdx n := Sum.inr (Sum.inr i)

theorem idxX1_ne_idxY1 (n : ℕ) : idxX1 n ≠ idxY1 n := by
  intro h
  cases h

theorem idxX2_ne_idxY2 (n : ℕ) : idxX2 n ≠ idxY2 n := by
  intro h
  cases h

/-- The symmetric bilinear form $\langle u, v \rangle$ on $V = \mathbb{R}^{n+2,2}$ associated to
$q = x_1 y_1 + x_2 y_2 + z_1^2 + \dots + z_n^2$ (`main.tex`, L320–323). -/
noncomputable def bilinForm (n : ℕ) : LinearMap.BilinForm ℝ (AmbientSpace n) where
  toFun u :=
    { toFun := fun v ↦
        (1 / 2 : ℝ) * (u (idxX1 n) * v (idxY1 n) + u (idxY1 n) * v (idxX1 n)) +
        (1 / 2 : ℝ) * (u (idxX2 n) * v (idxY2 n) + u (idxY2 n) * v (idxX2 n)) +
        ∑ i : Fin n, u (idxZ n i) * v (idxZ n i)
      map_add' := fun v w ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ i : Fin n, u (idxZ n i) * (c * v (idxZ n i)) =
            c * ∑ i : Fin n, u (idxZ n i) * v (idxZ n i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]
        ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ i : Fin n, c * u (idxZ n i) * v (idxZ n i) =
        c * ∑ i : Fin n, u (idxZ n i) * v (idxZ n i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring

theorem bilinForm_apply (n : ℕ) (u v : AmbientSpace n) :
    bilinForm n u v =
      (1 / 2 : ℝ) * (u (idxX1 n) * v (idxY1 n) + u (idxY1 n) * v (idxX1 n)) +
      (1 / 2 : ℝ) * (u (idxX2 n) * v (idxY2 n) + u (idxY2 n) * v (idxX2 n)) +
      ∑ i : Fin n, u (idxZ n i) * v (idxZ n i) := by rfl

theorem bilinForm_comm (n : ℕ) (u v : AmbientSpace n) :
    bilinForm n u v = bilinForm n v u := by
  simp only [bilinForm_apply]
  have hsum : ∑ i : Fin n, u (idxZ n i) * v (idxZ n i) =
      ∑ i : Fin n, v (idxZ n i) * u (idxZ n i) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum]
  ring

theorem bilinForm_isSymm (n : ℕ) : (bilinForm n).IsSymm :=
  ⟨bilinForm_comm n⟩

/-- The quadratic form $q = x_1 y_1 + x_2 y_2 + z_1^2 + \dots + z_n^2$ on $V = \mathbb{R}^{n+2,2}$
(`main.tex`, L320–322). -/
noncomputable def quadForm (n : ℕ) : QuadraticForm ℝ (AmbientSpace n) :=
  (bilinForm n).toQuadraticMap

theorem quadForm_def (n : ℕ) : quadForm n = (bilinForm n).toQuadraticMap := by rfl

theorem quadForm_apply_eq_bilinForm_self (n : ℕ) (v : AmbientSpace n) :
    quadForm n v = bilinForm n v v := by rfl

theorem quadForm_apply (n : ℕ) (v : AmbientSpace n) :
    quadForm n v =
      v (idxX1 n) * v (idxY1 n) + v (idxX2 n) * v (idxY2 n) +
      ∑ i : Fin n, v (idxZ n i) ^ 2 := by
  simp only [quadForm_apply_eq_bilinForm_self, bilinForm_apply, sq]
  ring

theorem quadForm_add (n : ℕ) (u v : AmbientSpace n) :
    quadForm n (u + v) = quadForm n u + quadForm n v + 2 * bilinForm n u v := by
  simp only [quadForm_apply_eq_bilinForm_self, map_add, LinearMap.add_apply,
    bilinForm_comm n v u]
  ring

theorem quadForm_sub (n : ℕ) (u v : AmbientSpace n) :
    quadForm n (u - v) = quadForm n u + quadForm n v - 2 * bilinForm n u v := by
  simp only [quadForm_apply_eq_bilinForm_self, map_sub, LinearMap.sub_apply,
    bilinForm_comm n v u]
  ring

theorem quadForm_neg (n : ℕ) (v : AmbientSpace n) :
    quadForm n (-v) = quadForm n v := by
  simp [quadForm_apply_eq_bilinForm_self]

theorem quadForm_smul (n : ℕ) (c : ℝ) (v : AmbientSpace n) :
    quadForm n (c • v) = c ^ 2 * quadForm n v := by
  simp only [quadForm_apply_eq_bilinForm_self, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem continuous_bilinForm (n : ℕ) :
    Continuous fun p : AmbientSpace n × AmbientSpace n ↦ bilinForm n p.1 p.2 := by
  simp only [bilinForm_apply]
  fun_prop

theorem continuous_quadForm (n : ℕ) : Continuous (quadForm n) := by
  have h : (quadForm n : AmbientSpace n → ℝ) = fun v ↦ bilinForm n v v := by rfl
  rw [h]
  exact (continuous_bilinForm n).comp (continuous_id.prodMk continuous_id)

/-! ### 2. Orthogonal Group $G = O(n,2)$, Flag Manifolds $\mathrm{F}_1, \mathrm{F}_2$, and Tits
Boundary -/

/-- A linear equivalence $g \in GL(V)$ preserves the quadratic form $q$. -/
def IsOrthogonal {n : ℕ} (g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n) : Prop :=
  ∀ v : AmbientSpace n, quadForm n (g v) = quadForm n v

@[simp]
theorem isOrthogonal_iff {n : ℕ} (g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n) :
    IsOrthogonal g ↔ ∀ v : AmbientSpace n, quadForm n (g v) = quadForm n v := by rfl

theorem IsOrthogonal.bilinForm_map {n : ℕ} {g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n}
    (hg : IsOrthogonal g) (u v : AmbientSpace n) :
    bilinForm n (g u) (g v) = bilinForm n u v := by
  have h1 := hg (u + v)
  rw [map_add, quadForm_add, quadForm_add, hg u, hg v] at h1
  linarith

theorem isOrthogonal_refl (n : ℕ) : IsOrthogonal (LinearEquiv.refl ℝ (AmbientSpace n)) :=
  fun _ ↦ rfl

theorem IsOrthogonal.trans {n : ℕ} {g₁ g₂ : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n}
    (h₁ : IsOrthogonal g₁) (h₂ : IsOrthogonal g₂) : IsOrthogonal (g₁.trans g₂) :=
  fun v ↦ (h₂ (g₁ v)).trans (h₁ v)

theorem IsOrthogonal.symm {n : ℕ} {g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n}
    (hg : IsOrthogonal g) : IsOrthogonal g.symm :=
  fun v ↦ by simpa using (hg (g.symm v)).symm

/-- The orthogonal group $G = O(V, q) \cong O(n+2, 2)$ of linear automorphisms preserving $q$
(`main.tex`, L317), instantiated via `TauCeti.QuadraticMap.orthogonalGroup`. -/
noncomputable abbrev OrthogonalGroup (n : ℕ) : Subgroup (AmbientSpace n ≃ₗ[ℝ] AmbientSpace n) :=
  TauCeti.QuadraticMap.orthogonalGroup (quadForm n)

theorem mem_orthogonalGroup_iff {n : ℕ} (g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n) :
    g ∈ OrthogonalGroup n ↔ IsOrthogonal g :=
  TauCeti.QuadraticMap.mem_orthogonalGroup_iff

/-- A submodule $W \le V$ is totally isotropic if $q$ vanishes identically on $W$. -/
def IsIsotropicSubmodule {n : ℕ} (W : Submodule ℝ (AmbientSpace n)) : Prop :=
  ∀ v ∈ W, quadForm n v = 0

@[simp]
theorem isIsotropicSubmodule_iff {n : ℕ} (W : Submodule ℝ (AmbientSpace n)) :
    IsIsotropicSubmodule W ↔ ∀ v ∈ W, quadForm n v = 0 := by rfl

theorem IsIsotropicSubmodule.bilinForm_eq_zero {n : ℕ} {W : Submodule ℝ (AmbientSpace n)}
    (hW : IsIsotropicSubmodule W) {u v : AmbientSpace n} (hu : u ∈ W) (hv : v ∈ W) :
    bilinForm n u v = 0 := by
  have h1 := hW (u + v) (W.add_mem hu hv)
  rw [quadForm_add, hW u hu, hW v hv] at h1
  linarith

/-- A projective line $L \in \mathbb{P}(V)$ is isotropic if $q(v) = 0$ for its representative
vectors (`main.tex`, L318). -/
def IsIsotropicLine {n : ℕ} (L : ℙ ℝ (AmbientSpace n)) : Prop :=
  quadForm n L.rep = 0

@[simp]
theorem isIsotropicLine_iff {n : ℕ} (L : ℙ ℝ (AmbientSpace n)) :
    IsIsotropicLine L ↔ quadForm n L.rep = 0 := by rfl

theorem isIsotropicLine_mk_iff {n : ℕ} (v : AmbientSpace n) (hv : v ≠ 0) :
    IsIsotropicLine (Projectivization.mk ℝ v hv) ↔ quadForm n v = 0 := by
  rw [isIsotropicLine_iff]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [← ha, Units.smul_def, quadForm_smul]
  exact mul_eq_zero_iff_left (pow_ne_zero 2 a.ne_zero)

theorem isIsotropicLine_iff_isIsotropicSubmodule {n : ℕ} (L : ℙ ℝ (AmbientSpace n)) :
    IsIsotropicLine L ↔ IsIsotropicSubmodule L.submodule := by
  constructor
  · intro hL v hv
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    rw [quadForm_smul]
    rw [isIsotropicLine_iff, quadForm_apply_eq_bilinForm_self] at hL
    rw [quadForm_apply_eq_bilinForm_self, hL, mul_zero]
  · intro h
    exact h L.rep
      (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)

/-- The Grassmannian $\mathrm{F}_1 \subset \mathbb{P}(V)$ of isotropic lines in $(V, q)$
(`main.tex`, L318). -/
def IsotropicGrassmannianSet (n : ℕ) : Set (ℙ ℝ (AmbientSpace n)) :=
  { L | IsIsotropicLine L }

@[simp]
theorem mem_isotropicGrassmannianSet_iff {n : ℕ} (L : ℙ ℝ (AmbientSpace n)) :
    L ∈ IsotropicGrassmannianSet n ↔ IsIsotropicLine L := by rfl

theorem isClosed_isotropicGrassmannianSet (n : ℕ) :
    IsClosed (IsotropicGrassmannianSet n) := by
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage]
  have hpre : Projectivization.mk' ℝ ⁻¹' IsotropicGrassmannianSet n =
      { v : { v : AmbientSpace n // v ≠ 0 } | quadForm n v.1 = 0 } := by
    ext ⟨v, hv⟩
    rw [mem_preimage, mem_isotropicGrassmannianSet_iff, Projectivization.mk'_eq_mk,
      isIsotropicLine_mk_iff]
    rfl
  rw [hpre]
  exact isClosed_eq ((continuous_quadForm n).comp continuous_subtype_val) continuous_const

/-- The flag manifold $\mathrm{F}_1$ of isotropic lines in $(V, q)$ (`main.tex`, L318). -/
abbrev F1 (n : ℕ) : Type := ↥(IsotropicGrassmannianSet n)

instance instCompactSpaceF1 (n : ℕ) : CompactSpace (F1 n) :=
  isCompact_iff_compactSpace.mp (isClosed_isotropicGrassmannianSet n).isCompact

/-- Construct an element of $\mathrm{F}_1$ from a nonzero null vector $v \in V$. -/
noncomputable def F1.mk {n : ℕ} (v : AmbientSpace n) (hv : v ≠ 0) (hq : quadForm n v = 0) :
    F1 n :=
  ⟨Projectivization.mk ℝ v hv, (isIsotropicLine_mk_iff v hv).mpr hq⟩

@[simp]
theorem F1.coe_mk {n : ℕ} (v : AmbientSpace n) (hv : v ≠ 0) (hq : quadForm n v = 0) :
    ((F1.mk v hv hq : F1 n) : ℙ ℝ (AmbientSpace n)) = Projectivization.mk ℝ v hv := by rfl

@[simp]
theorem F1.quadForm_rep {n : ℕ} (L : F1 n) : quadForm n L.1.rep = 0 := L.2

@[simp]
theorem F1.bilinForm_rep_self {n : ℕ} (L : F1 n) : bilinForm n L.1.rep L.1.rep = 0 := L.2

theorem F1.quadForm_eq_zero_of_mem_submodule {n : ℕ} (L : F1 n) {v : AmbientSpace n}
    (hv : v ∈ L.1.submodule) : quadForm n v = 0 :=
  (isIsotropicLine_iff_isIsotropicSubmodule L.1).mp L.2 v hv

/-- The partial flag manifold $\mathrm{F}_2$ of 2-dimensional totally isotropic planes in $(V, q)$
(`main.tex`, L319). -/
abbrev F2 (n : ℕ) : Type :=
  { P : Submodule ℝ (AmbientSpace n) // Module.finrank ℝ P = 2 ∧ IsIsotropicSubmodule P }

/-- Incidence relation in the Tits boundary $\partial_{\mathrm{Tits}} X$: an isotropic line
$L \in \mathrm{F}_1$ and an isotropic plane $p \in \mathrm{F}_2$ are connected by an edge of length
$\pi / 4$ if and only if $L \le p$ (`main.tex`, L326). -/
def TitsIncident {n : ℕ} (L : F1 n) (p : F2 n) : Prop :=
  L.1.submodule ≤ p.1

@[simp]
theorem titsIncident_iff {n : ℕ} (L : F1 n) (p : F2 n) :
    TitsIncident L p ↔ L.1.submodule ≤ p.1 := by rfl

/-- The Tits boundary $\partial_{\mathrm{Tits}} X$ of the symmetric space $X = G / K$, modeled as
the bipartite incidence graph on vertices $\mathrm{F}_1 \sqcup \mathrm{F}_2$ connecting
$L \in \mathrm{F}_1$ to $p \in \mathrm{F}_2$ iff $L \le p$ (`main.tex`, L325–329). -/
def titsBoundaryGraph (n : ℕ) : SimpleGraph (F1 n ⊕ F2 n) where
  Adj u v := match u, v with
    | Sum.inl L, Sum.inr p => TitsIncident L p
    | Sum.inr p, Sum.inl L => TitsIncident L p
    | _, _ => False
  symm := ⟨by
    rintro (L | p) (L' | p') h <;> exact h⟩
  loopless := ⟨by rintro (L | p) h <;> exact h⟩

/-- The action of $g \in G = O(V, q)$ on $\mathrm{F}_1$ (`main.tex`, L328). -/
noncomputable def orthogonalActionF1 {n : ℕ} (g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n)
    (hg : IsOrthogonal g) (L : F1 n) : F1 n :=
  ⟨Projectivization.map g.toLinearMap g.injective L.1, by
    rcases L with ⟨L, hL⟩
    induction L using Projectivization.ind with | h v hv =>
    rw [mem_isotropicGrassmannianSet_iff, Projectivization.map_mk, isIsotropicLine_mk_iff]
    rw [mem_isotropicGrassmannianSet_iff, isIsotropicLine_mk_iff] at hL
    exact (hg v).trans hL⟩

@[simp]
theorem coe_orthogonalActionF1 {n : ℕ} (g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n)
    (hg : IsOrthogonal g) (L : F1 n) :
    ((orthogonalActionF1 g hg L : F1 n) : ℙ ℝ (AmbientSpace n)) =
      Projectivization.map g.toLinearMap g.injective L.1 := by rfl

theorem coe_orthogonalActionF1_mk {n : ℕ} (g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n)
    (hg : IsOrthogonal g) (v : AmbientSpace n) (hv : v ≠ 0) (hq : quadForm n v = 0) :
    ((orthogonalActionF1 g hg (F1.mk v hv hq) : F1 n) : ℙ ℝ (AmbientSpace n)) =
      Projectivization.mk ℝ (g v) (g.map_ne_zero_iff.mpr hv) := by
  rw [coe_orthogonalActionF1, F1.coe_mk, Projectivization.map_mk]
  rfl

theorem submodule_orthogonalActionF1 {n : ℕ} (g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n)
    (hg : IsOrthogonal g) (L : F1 n) :
    (orthogonalActionF1 g hg L).1.submodule = L.1.submodule.map g.toLinearMap := by
  rcases L with ⟨L, hL⟩
  induction L using Projectivization.ind with | h v hv =>
  rw [coe_orthogonalActionF1, Projectivization.map_mk, Projectivization.submodule_mk,
    Projectivization.submodule_mk, Submodule.map_span, Set.image_singleton]

noncomputable instance instSMulOrthogonalGroupF1 (n : ℕ) :
    SMul (OrthogonalGroup n) (F1 n) where
  smul g L := orthogonalActionF1 g.1 ((mem_orthogonalGroup_iff g.1).mp g.2) L

theorem orthogonalGroup_smul_def {n : ℕ} (g : OrthogonalGroup n) (L : F1 n) :
    g • L = orthogonalActionF1 g.1 ((mem_orthogonalGroup_iff g.1).mp g.2) L := by rfl

noncomputable instance instMulActionOrthogonalGroupF1 (n : ℕ) :
    MulAction (OrthogonalGroup n) (F1 n) where
  one_smul L := by
    rcases L with ⟨L, hL⟩
    ext1
    induction L using Projectivization.ind with | h v hv =>
    rw [orthogonalGroup_smul_def, coe_orthogonalActionF1, Projectivization.map_mk]
    rfl
  mul_smul g₁ g₂ L := by
    rcases L with ⟨L, hL⟩
    ext1
    induction L using Projectivization.ind with | h v hv =>
    rw [orthogonalGroup_smul_def, orthogonalGroup_smul_def, orthogonalGroup_smul_def,
      coe_orthogonalActionF1, coe_orthogonalActionF1, coe_orthogonalActionF1,
      Projectivization.map_mk, Projectivization.map_mk, Projectivization.map_mk]
    rfl

theorem continuous_orthogonalActionF1 {n : ℕ} (g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n)
    (hg : IsOrthogonal g) : Continuous (orthogonalActionF1 g hg) := by
  refine Continuous.subtype_mk ?_ _
  exact (Projectivization.continuous_map g.injective
    g.toLinearMap.continuous_of_finiteDimensional).comp continuous_subtype_val

/-- The homeomorphism of $\mathrm{F}_1$ induced by an element $g \in O(V, q)$. -/
noncomputable def orthogonalHomeomorphF1 {n : ℕ} (g : AmbientSpace n ≃ₗ[ℝ] AmbientSpace n)
    (hg : IsOrthogonal g) : F1 n ≃ₜ F1 n where
  toFun := orthogonalActionF1 g hg
  invFun := orthogonalActionF1 g.symm hg.symm
  left_inv L := by
    rcases L with ⟨L, hL⟩
    ext1
    induction L using Projectivization.ind with | h v hv =>
    rw [coe_orthogonalActionF1, coe_orthogonalActionF1,
      Projectivization.map_mk, Projectivization.map_mk]
    congr 1
    exact g.symm_apply_apply v
  right_inv L := by
    rcases L with ⟨L, hL⟩
    ext1
    induction L using Projectivization.ind with | h v hv =>
    rw [coe_orthogonalActionF1, coe_orthogonalActionF1,
      Projectivization.map_mk, Projectivization.map_mk]
    congr 1
    exact g.apply_symm_apply v
  continuous_toFun := continuous_orthogonalActionF1 g hg
  continuous_invFun := continuous_orthogonalActionF1 g.symm hg.symm

/-! ### 3. Incidence Geometry of $\mathrm{F}_1$, Parabolic Subgroup $P_L$, and Schubert Cells -/

/-- Two isotropic lines $L, L' \in \mathrm{F}_1$ span an isotropic subspace (either the line $L$
itself or an isotropic plane in $\mathrm{F}_2$, i.e. Tits distance $\le \pi / 2$;
`main.tex`, L337, L371–373). -/
def SpanIsotropic {n : ℕ} (L L' : F1 n) : Prop :=
  IsIsotropicSubmodule (L.1.submodule ⊔ L'.1.submodule)

theorem spanIsotropic_iff_bilinForm_rep_eq_zero {n : ℕ} (L L' : F1 n) :
    SpanIsotropic L L' ↔ bilinForm n L.1.rep L'.1.rep = 0 := by
  have hL : L.1.rep ∈ L.1.submodule := by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  have hL' : L'.1.rep ∈ L'.1.submodule := by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  constructor
  · intro h
    exact h.bilinForm_eq_zero (Submodule.mem_sup_left hL) (Submodule.mem_sup_right hL')
  · intro h v hv
    rw [Submodule.mem_sup] at hv
    rcases hv with ⟨u, hu, w, hw, rfl⟩
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hu hw
    rcases hu with ⟨a, rfl⟩
    rcases hw with ⟨b, rfl⟩
    rw [quadForm_add, quadForm_smul, quadForm_smul, L.quadForm_rep, L'.quadForm_rep,
      LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, h]
    ring

theorem spanIsotropic_mk_iff {n : ℕ} {u v : AmbientSpace n} (hu : u ≠ 0) (hv : v ≠ 0)
    (hqu : quadForm n u = 0) (hqv : quadForm n v = 0) :
    SpanIsotropic (F1.mk u hu hqu) (F1.mk v hv hqv) ↔ bilinForm n u v = 0 := by
  rw [spanIsotropic_iff_bilinForm_rep_eq_zero]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  rw [F1.coe_mk, F1.coe_mk, ← ha, ← hb, Units.smul_def, Units.smul_def, LinearMap.map_smul₂,
    LinearMap.map_smul, smul_eq_mul, smul_eq_mul, mul_eq_zero_iff_left a.ne_zero,
    mul_eq_zero_iff_left b.ne_zero]

@[simp]
theorem spanIsotropic_self {n : ℕ} (L : F1 n) : SpanIsotropic L L := by
  rw [spanIsotropic_iff_bilinForm_rep_eq_zero, L.bilinForm_rep_self]

theorem spanIsotropic_comm {n : ℕ} (L L' : F1 n) :
    SpanIsotropic L L' ↔ SpanIsotropic L' L := by
  rw [spanIsotropic_iff_bilinForm_rep_eq_zero, spanIsotropic_iff_bilinForm_rep_eq_zero,
    bilinForm_comm]

/-- Two isotropic lines $L, \hat{L} \in \mathrm{F}_1$ are opposite (Tits distance $\pi$) if the
restriction of $q$ to $\mathrm{span}(L, \hat{L})$ is nondegenerate of signature $(1,1)$,
equivalently $\mathrm{span}(L, \hat{L})$ is not isotropic (`main.tex`, L334–337, L375). -/
def AreOpposite {n : ℕ} (L Lhat : F1 n) : Prop :=
  ¬SpanIsotropic L Lhat

@[simp]
theorem areOpposite_iff_not_spanIsotropic {n : ℕ} (L Lhat : F1 n) :
    AreOpposite L Lhat ↔ ¬SpanIsotropic L Lhat := by rfl

theorem areOpposite_iff_bilinForm_rep_ne_zero {n : ℕ} (L Lhat : F1 n) :
    AreOpposite L Lhat ↔ bilinForm n L.1.rep Lhat.1.rep ≠ 0 := by
  rw [areOpposite_iff_not_spanIsotropic, spanIsotropic_iff_bilinForm_rep_eq_zero]

theorem areOpposite_mk_iff {n : ℕ} {u v : AmbientSpace n} (hu : u ≠ 0) (hv : v ≠ 0)
    (hqu : quadForm n u = 0) (hqv : quadForm n v = 0) :
    AreOpposite (F1.mk u hu hqu) (F1.mk v hv hqv) ↔ bilinForm n u v ≠ 0 := by
  rw [areOpposite_iff_not_spanIsotropic, spanIsotropic_mk_iff]

theorem areOpposite_comm {n : ℕ} (L Lhat : F1 n) :
    AreOpposite L Lhat ↔ AreOpposite Lhat L :=
  not_congr (spanIsotropic_comm L Lhat)

theorem AreOpposite.ne {n : ℕ} {L Lhat : F1 n} (h : AreOpposite L Lhat) : L ≠ Lhat := by
  rintro rfl
  exact h (spanIsotropic_self L)

/-- The orthogonal complement
$W^\perp = \{ v \in V \mid \forall w \in W, \langle w, v \rangle = 0 \}$
with respect to $\langle \cdot, \cdot \rangle$. -/
noncomputable def orthoCompl {n : ℕ} (W : Submodule ℝ (AmbientSpace n)) :
    Submodule ℝ (AmbientSpace n) where
  carrier := { v | ∀ w ∈ W, bilinForm n w v = 0 }
  add_mem' ha hb w hw := by rw [map_add, ha w hw, hb w hw, add_zero]
  zero_mem' w _ := map_zero _
  smul_mem' c v hv w hw := by rw [map_smul, smul_eq_mul, hv w hw, mul_zero]

@[simp]
theorem mem_orthoCompl_iff {n : ℕ} (W : Submodule ℝ (AmbientSpace n)) (v : AmbientSpace n) :
    v ∈ orthoCompl W ↔ ∀ w ∈ W, bilinForm n w v = 0 := by rfl

theorem orthoCompl_sup {n : ℕ} (W₁ W₂ : Submodule ℝ (AmbientSpace n)) :
    orthoCompl (W₁ ⊔ W₂) = orthoCompl W₁ ⊓ orthoCompl W₂ := by
  ext v
  simp only [mem_orthoCompl_iff, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun w hw ↦ h w (Submodule.mem_sup_left hw),
      fun w hw ↦ h w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨h₁, h₂⟩ w hw
    rw [Submodule.mem_sup] at hw
    rcases hw with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [map_add, LinearMap.add_apply, h₁ u₁ hu₁, h₂ u₂ hu₂, add_zero]

theorem mem_orthoCompl_singleton_line_iff {n : ℕ} (L : F1 n) (v : AmbientSpace n) :
    v ∈ orthoCompl L.1.submodule ↔ bilinForm n L.1.rep v = 0 := by
  rw [mem_orthoCompl_iff]
  constructor
  · intro h
    exact h L.1.rep
      (by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
  · intro h w hw
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rw [LinearMap.map_smul₂, smul_eq_mul, h, mul_zero]

/-- The projective conic $Q_L \subset \mathrm{F}_1$ consisting of all isotropic lines $L' \subset V$
such that $\mathrm{span}(L, L')$ is isotropic (`main.tex`, L371–373). -/
def QuadricAtInfinity {n : ℕ} (L : F1 n) : Set (F1 n) :=
  { L' : F1 n | SpanIsotropic L L' }

@[simp]
theorem mem_quadricAtInfinity_iff {n : ℕ} (L L' : F1 n) :
    L' ∈ QuadricAtInfinity L ↔ SpanIsotropic L L' := by rfl

theorem mem_quadricAtInfinity_iff_bilinForm_eq_zero {n : ℕ} (L L' : F1 n) :
    L' ∈ QuadricAtInfinity L ↔ bilinForm n L.1.rep L'.1.rep = 0 :=
  spanIsotropic_iff_bilinForm_rep_eq_zero L L'

/-- Natural identification $Q_L = \{ L' \in \mathrm{F}_1 \mid L' \le L^\perp \} \cong
\mathbb{P}(q^{-1}(0) \cap L^\perp)$ (`main.tex`, L381–388). -/
theorem mem_quadricAtInfinity_iff_submodule_le_orthoCompl {n : ℕ} (L L' : F1 n) :
    L' ∈ QuadricAtInfinity L ↔ L'.1.submodule ≤ orthoCompl L.1.submodule := by
  rw [mem_quadricAtInfinity_iff_bilinForm_eq_zero]
  constructor
  · intro h v hv
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    rw [mem_orthoCompl_singleton_line_iff, LinearMap.map_smul, smul_eq_mul, h, mul_zero]
  · intro h
    have hrep : L'.1.rep ∈ L'.1.submodule := by
      rw [Projectivization.submodule_eq]
      exact Submodule.mem_span_singleton_self _
    exact (mem_orthoCompl_singleton_line_iff L L'.1.rep).mp (h hrep)

theorem self_mem_quadricAtInfinity {n : ℕ} (L : F1 n) : L ∈ QuadricAtInfinity L :=
  spanIsotropic_self L

theorem mem_quadricAtInfinity_comm {n : ℕ} (L L' : F1 n) :
    L' ∈ QuadricAtInfinity L ↔ L ∈ QuadricAtInfinity L' :=
  spanIsotropic_comm L L'

theorem isClosed_quadricAtInfinity {n : ℕ} (L : F1 n) :
    IsClosed (QuadricAtInfinity L) := by
  have h : QuadricAtInfinity L =
      Subtype.val ⁻¹' { p : ℙ ℝ (AmbientSpace n) |
        p ∈ (orthoCompl L.1.submodule).projectivization } := by
    ext L'
    simp only [mem_preimage, mem_ofPred_eq, Submodule.mem_projectivization_iff_submodule_le,
      mem_quadricAtInfinity_iff_submodule_le_orthoCompl]
  rw [h]
  refine IsClosed.preimage continuous_subtype_val ?_
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage]
  have hpre : Projectivization.mk' ℝ ⁻¹'
      { p : ℙ ℝ (AmbientSpace n) | p ∈ (orthoCompl L.1.submodule).projectivization } =
      { v : { v : AmbientSpace n // v ≠ 0 } | bilinForm n L.1.rep v.1 = 0 } := by
    ext ⟨v, hv⟩
    simp only [mem_preimage, mem_ofPred_eq, Projectivization.mk'_eq_mk,
      Submodule.mk_mem_projectivization_iff, mem_orthoCompl_singleton_line_iff]
  rw [hpre]
  exact isClosed_eq
    ((bilinForm n L.1.rep).continuous_of_finiteDimensional.comp continuous_subtype_val)
    continuous_const

theorem isCompact_quadricAtInfinity {n : ℕ} (L : F1 n) :
    IsCompact (QuadricAtInfinity L) :=
  (isClosed_quadricAtInfinity L).isCompact

/-- The open Schubert cell $L^{\mathrm{opp}} = \mathrm{F}_1 \setminus Q_L$ consisting of isotropic
lines opposite to $L$ (`main.tex`, L374–375). -/
def OppositeCell {n : ℕ} (L : F1 n) : Set (F1 n) :=
  { L' : F1 n | AreOpposite L L' }

@[simp]
theorem mem_oppositeCell_iff {n : ℕ} (L L' : F1 n) :
    L' ∈ OppositeCell L ↔ AreOpposite L L' := by rfl

theorem oppositeCell_eq_compl_quadricAtInfinity {n : ℕ} (L : F1 n) :
    OppositeCell L = (QuadricAtInfinity L)ᶜ := by rfl

theorem isOpen_oppositeCell {n : ℕ} (L : F1 n) : IsOpen (OppositeCell L) := by
  rw [oppositeCell_eq_compl_quadricAtInfinity]
  exact (isClosed_quadricAtInfinity L).isOpen_compl

/-- The maximal parabolic subgroup $P_L = \mathrm{Stab}_G(L) < G$ stabilizing the isotropic line
$L \in \mathrm{F}_1$ (`main.tex`, L329, L339). -/
noncomputable def ParabolicSubgroup {n : ℕ} (L : F1 n) : Subgroup (OrthogonalGroup n) :=
  MulAction.stabilizer (OrthogonalGroup n) L

@[simp]
theorem mem_parabolicSubgroup_iff {n : ℕ} (L : F1 n) (g : OrthogonalGroup n) :
    g ∈ ParabolicSubgroup L ↔ g • L = L := by rfl

/-- The Levi subgroup $G_{L, \hat{L}} = P_L \cap P_{\hat{L}} < G$ stabilizing both $L$ and an
opposite isotropic line $\hat{L}$ (`main.tex`, L340–344). -/
noncomputable def LeviSubgroup {n : ℕ} (L Lhat : F1 n) : Subgroup (OrthogonalGroup n) :=
  ParabolicSubgroup L ⊓ ParabolicSubgroup Lhat

@[simp]
theorem mem_leviSubgroup_iff {n : ℕ} (L Lhat : F1 n) (g : OrthogonalGroup n) :
    g ∈ LeviSubgroup L Lhat ↔ g • L = L ∧ g • Lhat = Lhat := by rfl

theorem smul_mem_quadricAtInfinity_iff {n : ℕ} (g : OrthogonalGroup n) (L L' : F1 n) :
    g • L' ∈ QuadricAtInfinity (g • L) ↔ L' ∈ QuadricAtInfinity L := by
  simp only [mem_quadricAtInfinity_iff, SpanIsotropic, orthogonalGroup_smul_def,
    submodule_orthogonalActionF1, ← Submodule.map_sup]
  have hg : IsOrthogonal g.1 := (mem_orthogonalGroup_iff g.1).mp g.2
  constructor
  · intro h v hv
    rw [← hg v]
    exact h (g.1 v) (Submodule.mem_map_of_mem hv)
  · rintro h _ ⟨v, hv, rfl⟩
    exact (hg v).trans (h v hv)

theorem smul_mem_oppositeCell_iff {n : ℕ} (g : OrthogonalGroup n) (L L' : F1 n) :
    g • L' ∈ OppositeCell (g • L) ↔ L' ∈ OppositeCell L :=
  not_congr (smul_mem_quadricAtInfinity_iff g L L')

/-- The $P_L$-invariant Schubert cell decomposition
$\mathrm{F}_1 = \{L\} \sqcup (Q_L \setminus \{L\}) \sqcup L^{\mathrm{opp}}$
(`main.tex`, L376–379). -/
theorem schubert_cell_decomposition {n : ℕ} (L : F1 n) :
    ({L} : Set (F1 n)) ∪ (QuadricAtInfinity L \ {L}) ∪ OppositeCell L = Set.univ ∧
    Disjoint ({L} : Set (F1 n)) (QuadricAtInfinity L \ {L}) ∧
    Disjoint ({L} : Set (F1 n)) (OppositeCell L) ∧
    Disjoint (QuadricAtInfinity L \ {L}) (OppositeCell L) ∧
    ∀ g ∈ ParabolicSubgroup L,
      (g • ·) '' ({L} : Set (F1 n)) = {L} ∧
      (g • ·) '' (QuadricAtInfinity L \ {L}) = QuadricAtInfinity L \ {L} ∧
      (g • ·) '' OppositeCell L = OppositeCell L := by
  refine ⟨?_, disjoint_singleton_left.mpr fun h ↦ h.2 rfl,
    disjoint_singleton_left.mpr fun h ↦ h (self_mem_quadricAtInfinity L),
    disjoint_left.mpr fun L' h1 h2 ↦ h2 h1.1, fun g hg ↦ ?_⟩
  · ext L'
    simp only [mem_union, mem_singleton_iff, Set.mem_sdiff, mem_univ, iff_true]
    by_cases hQ : L' ∈ QuadricAtInfinity L
    · by_cases hL : L' = L
      · exact Or.inl (Or.inl hL)
      · exact Or.inl (Or.inr ⟨hQ, hL⟩)
    · exact Or.inr hQ
  · rw [mem_parabolicSubgroup_iff] at hg
    refine ⟨by rw [image_singleton, hg], ?_, ?_⟩
    · ext L'
      constructor
      · rintro ⟨M, ⟨hM1, hM2⟩, rfl⟩
        refine ⟨?_, fun h ↦ hM2 ?_⟩
        · rw [← hg, smul_mem_quadricAtInfinity_iff]
          exact hM1
        · rw [mem_singleton_iff] at h ⊢
          apply MulAction.injective g
          exact h.trans hg.symm
      · rintro ⟨h1, h2⟩
        refine ⟨g⁻¹ • L', ⟨?_, fun h ↦ h2 ?_⟩, smul_inv_smul g L'⟩
        · have hg' : g⁻¹ • L = L := by rw [inv_smul_eq_iff, hg]
          rw [← hg', smul_mem_quadricAtInfinity_iff]
          exact h1
        · rw [mem_singleton_iff] at h ⊢
          rw [← smul_inv_smul g L', h, hg]
    · ext L'
      constructor
      · rintro ⟨M, hM, rfl⟩
        rw [← hg, smul_mem_oppositeCell_iff]
        exact hM
      · intro h
        refine ⟨g⁻¹ • L', ?_, smul_inv_smul g L'⟩
        have hg' : g⁻¹ • L = L := by rw [inv_smul_eq_iff, hg]
        rw [← hg', smul_mem_oppositeCell_iff]
        exact h

/-! ### 4. Conic Intersection $E_{L, \hat{L}} = Q_L \cap Q_{\hat{L}}$ (Lemma 3) -/

/-- The codimension-two subspace $V_{L, \hat{L}} = (\mathrm{span}(L, \hat{L}))^\perp \subset V$
orthogonal to both $L$ and $\hat{L}$ (`main.tex`, L349, L400). -/
noncomputable def LorentzSubspace {n : ℕ} (L Lhat : F1 n) : Submodule ℝ (AmbientSpace n) :=
  orthoCompl (L.1.submodule ⊔ Lhat.1.submodule)

theorem mem_lorentzSubspace_iff {n : ℕ} (L Lhat : F1 n) (v : AmbientSpace n) :
    v ∈ LorentzSubspace L Lhat ↔
      bilinForm n L.1.rep v = 0 ∧ bilinForm n Lhat.1.rep v = 0 := by
  rw [LorentzSubspace, orthoCompl_sup, Submodule.mem_inf,
    mem_orthoCompl_singleton_line_iff, mem_orthoCompl_singleton_line_iff]

/-- The intersection of the conics $E_{L, \hat{L}} := Q_L \cap Q_{\hat{L}}$
(`main.tex`, L395–396). -/
def ConicIntersection {n : ℕ} (L Lhat : F1 n) : Set (F1 n) :=
  QuadricAtInfinity L ∩ QuadricAtInfinity Lhat

@[simp]
theorem mem_conicIntersection_iff {n : ℕ} (L Lhat L' : F1 n) :
    L' ∈ ConicIntersection L Lhat ↔
      L' ∈ QuadricAtInfinity L ∧ L' ∈ QuadricAtInfinity Lhat := by rfl

/-- **Lemma 3** (`main.tex`, L393–406): Given two opposite isotropic lines
$L, \hat{L} \in \mathrm{F}_1$, the intersection of the conics
$E = E_{L, \hat{L}} := Q_L \cap Q_{\hat{L}}$ is the projectivization of the null cone
$\{ v \in V_{L, \hat{L}} : q(v) = 0 \}$ in $V' = V_{L, \hat{L}}$, and is a compact subset of
$Q_L \setminus \{L\}$. -/
theorem ellipsoid_inter_conics {n : ℕ} (L Lhat : F1 n) (hopp : AreOpposite L Lhat) :
    ConicIntersection L Lhat =
      { L' : F1 n | L'.1.submodule ≤ LorentzSubspace L Lhat } ∧
    (∀ L' : F1 n, L' ∈ ConicIntersection L Lhat ↔
      L'.1.rep ∈ LorentzSubspace L Lhat ∧ quadForm n L'.1.rep = 0) ∧
    ConicIntersection L Lhat ⊆ QuadricAtInfinity L \ {L} ∧
    IsCompact (ConicIntersection L Lhat) := by
  have hsub : ∀ L' : F1 n,
      L' ∈ ConicIntersection L Lhat ↔ L'.1.submodule ≤ LorentzSubspace L Lhat := by
    intro L'
    rw [mem_conicIntersection_iff, mem_quadricAtInfinity_iff_submodule_le_orthoCompl,
      mem_quadricAtInfinity_iff_submodule_le_orthoCompl, LorentzSubspace, orthoCompl_sup,
      le_inf_iff]
  refine ⟨Set.ext hsub, fun L' ↦ ?_, fun L' hL' ↦ ⟨hL'.1, ?_⟩,
    ((isClosed_quadricAtInfinity L).inter (isClosed_quadricAtInfinity Lhat)).isCompact⟩
  · rw [mem_conicIntersection_iff, mem_quadricAtInfinity_iff_bilinForm_eq_zero,
      mem_quadricAtInfinity_iff_bilinForm_eq_zero, mem_lorentzSubspace_iff]
    exact ⟨fun h ↦ ⟨h, L'.quadForm_rep⟩, fun h ↦ h.1⟩
  · rintro ⟨rfl⟩
    exact hopp ((mem_quadricAtInfinity_comm Lhat L).mp hL'.2)

end Papers.arxiv_2301_03707
