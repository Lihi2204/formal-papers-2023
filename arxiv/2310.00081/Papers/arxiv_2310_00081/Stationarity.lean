module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington de Oliveira, Valentina Sessa,
   David Sossa, "Computing critical angles between two convex cones", arXiv:2310.00081,
   https://arxiv.org/abs/2310.00081v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Critical Angles Between Convex Cones and KKT Stationarity

This module formalizes Section 2 (`Main definitions and prerequisites`) of Welington de Oliveira,
Valentina Sessa, and David Sossa, *"Computing critical angles between two convex cones"*
(`arXiv:2310.00081v1`), in Lean with standard Lean axioms:

1. **Nontrivial closed convex cones, unit slices, and maximal angle**: `IsNontrivialCone`
   characterizing $\mathcal{C}(\mathbb{V}) = \{K \text{ closed convex cone} : K \neq \{0\},
   K \neq \mathbb{V}\}$, dual cone membership via `ProperCone.innerDual`, unit-sphere cone slices
   `unitSlice` and `unitSliceProd`, compactness in finite dimension, and the maximal angle
   `maxAngle` together with its cosine infimum reformulation
   $\cos \Theta(P, Q) = \inf \{\langle u, v \rangle : u \in P \cap S_{\mathbb{V}},
   v \in Q \cap S_{\mathbb{V}}\}$.
2. **Antipodal pairs, critical pairs, and critical angles**: `IsAntipodalPair`, `IsCriticalPair`,
   and `IsCriticalAngle`, finite-dimensional existence of antipodal pairs, complementarity
   orthogonality, and the unconditional variational proof that every antipodal pair is a critical
   pair (`IsAntipodalPair.isCriticalPair`), whence `maxAngle P Q` is a critical angle.
3. **General conic-equality optimization model and complementarity stationarity**:
   `IsModelFeasible`, `modelFeasibleSet`, `IsModelSolution`, `HasStationaryMultipliers`, and
   `IsStationaryPoint` for minimizing $\Psi(x, y)$ subject to $x \in K_{\mathbb{X}}$,
   $\phi_1(x) = 0$, $y \in K_{\mathbb{Y}}$, $\phi_2(y) = 0$.
4. **Equivalence with normal-cone and Clarke KKT stationarity**: Facchinei–Pang normal-cone
   complementarity `neg_mem_convexNormalCone_properCone_iff`, relative-interior nonemptiness of
   nontrivial cones and product cylinders, Clarke/convex normal-cone product factorization on
   `WithLp 2 (X × Y)`, and equivalence between complementarity stationarity (`IsStationaryPoint`),
   componentwise KKT normal-cone stationarity (`IsKKTStationaryPoint`), and product-space Clarke
   KKT stationarity (`isStationaryPoint_iff_clarkeNormalCone_prodLp`).
5. **Specialization to the maximal-angle problem and planar witnesses**: Fréchet gradients of
   inner-product slices and `x ↦ ‖x‖ - 1`, identification of Lagrange multipliers
   `γ₁ = γ₂ = -⟪x, y⟫_ℝ` (`stationaryMultipliers_maximal_eq`), exact equivalence between
   `IsStationaryPoint` and `IsCriticalPair` (`isStationaryPoint_maximal_iff_isCriticalPair`), and
   concrete non-degenerate witnesses on `ProperCone.nonnegOrthant (Fin 2)` in `ℝ²`.

## Main declarations

- `Papers.arxiv_2310_00081.IsNontrivialCone`, `Papers.arxiv_2310_00081.unitSlice`,
  `Papers.arxiv_2310_00081.unitSliceProd`, `Papers.arxiv_2310_00081.maxAngle`,
  `Papers.arxiv_2310_00081.maxAngle_eq_arccos_sInf`, `Papers.arxiv_2310_00081.cos_maxAngle`.
- `Papers.arxiv_2310_00081.IsAntipodalPair`, `Papers.arxiv_2310_00081.exists_isAntipodalPair`,
  `Papers.arxiv_2310_00081.IsCriticalPair`, `Papers.arxiv_2310_00081.IsCriticalAngle`,
  `Papers.arxiv_2310_00081.IsAntipodalPair.isCriticalPair`,
  `Papers.arxiv_2310_00081.isCriticalAngle_maxAngle`.
- `Papers.arxiv_2310_00081.IsModelFeasible`, `Papers.arxiv_2310_00081.modelFeasibleSet`,
  `Papers.arxiv_2310_00081.IsModelSolution`,
  `Papers.arxiv_2310_00081.HasStationaryMultipliers`,
  `Papers.arxiv_2310_00081.IsStationaryPoint`.
- `Papers.arxiv_2310_00081.neg_mem_convexNormalCone_properCone_iff`,
  `Papers.arxiv_2310_00081.neg_mem_clarkeNormalCone_properCone_iff`,
  `Papers.arxiv_2310_00081.HasKKTNormalMultipliers`,
  `Papers.arxiv_2310_00081.IsKKTStationaryPoint`,
  `Papers.arxiv_2310_00081.hasStationaryMultipliers_iff_hasKKTNormalMultipliers`,
  `Papers.arxiv_2310_00081.isStationaryPoint_iff_isKKTStationaryPoint`,
  `Papers.arxiv_2310_00081.isStationaryPoint_iff_clarkeNormalCone_prodLp`.
- `Papers.arxiv_2310_00081.hasGradientAt_norm_sub_one`,
  `Papers.arxiv_2310_00081.gradient_norm_sub_one`,
  `Papers.arxiv_2310_00081.stationaryMultipliers_maximal_eq`,
  `Papers.arxiv_2310_00081.isStationaryPoint_maximal_iff_isCriticalPair`,
  `Papers.arxiv_2310_00081.maxAngle_nonnegOrthant_fin2`.

## Source correspondence

`main.tex`, Section 2 (, lines 206–426):
- Equation `(1)` (`\eqref{eq:CX}`) and dual cone $K^\ast$: `IsNontrivialCone`,
  `isNontrivialCone_def`, `isNontrivialCone_iff`, `IsNontrivialCone.exists_mem_ne_zero`,
  `IsNontrivialCone.exists_notMem`, `mem_innerDual_properCone_iff`,
  `isNontrivialCone_innerDual_iff`.
- Equations `(2)`–`(3)` (`\eqref{prob:max}`, `\eqref{maximal}`): `unitSlice`, `unitSliceProd`,
  `unitSlice_nonempty_iff`, `isCompact_unitSlice`, `isCompact_unitSliceProd`, `maxAngle`,
  `maxAngle_comm`, `maxAngle_nonneg`, `maxAngle_le_pi`, `maxAngle_mono`,
  `maxAngle_eq_arccos_sInf`, `cos_maxAngle`.
- Definition 1 (, `\eqref{crit}`): `IsAntipodalPair`,
  `exists_isAntipodalPair`, `IsAntipodalPair.arccos_inner_eq_maxAngle`,
  `IsAntipodalPair.inner_eq_cos_maxAngle`, `IsCriticalPair`,
  `IsCriticalPair.inner_sub_smul_left`, `IsCriticalPair.inner_sub_smul_right`, `IsCriticalAngle`,
  `IsAntipodalPair.isCriticalPair`, `isCriticalAngle_maxAngle`.
- Equation `(6)` (`\eqref{model}`) and Definition 2 (, `\eqref{crit2}`,
  Eq. `(7)`): `IsModelFeasible`, `modelFeasibleSet`, `IsModelSolution`,
  `isModelSolution_maximal_iff_isAntipodalPair`, `HasStationaryMultipliers`, `IsStationaryPoint`.
- Theorem 1 (, Eq. `(8)` `\eqref{aux0}`):
  `neg_mem_convexNormalCone_properCone_iff`, `neg_mem_clarkeNormalCone_properCone_iff`,
  `IsNontrivialCone.exists_mem_intrinsicInterior_ne_zero`,
  `nonempty_inter_intrinsicInterior_cylLp`, `clarkeNormalCone_prodLp_eq_add_cylNormalCone`,
  `HasKKTNormalMultipliers`, `IsKKTStationaryPoint`,
  `hasStationaryMultipliers_iff_hasKKTNormalMultipliers`,
  `isStationaryPoint_iff_isKKTStationaryPoint`, `isStationaryPoint_iff_clarkeNormalCone_prodLp`,
  `hasStationaryMultipliers_of_isLocalMinOn_lagrangian`.
- Corollary 1 (lines 382–418) and equivalence `(7) ↔ (4)` (line 425):
  `hasGradientAt_norm_sub_one`, `gradient_norm_sub_one`,
  `gradient_norm_sub_one_of_norm_eq_one`, `stationaryMultipliers_maximal_eq`,
  `hasStationaryMultipliers_maximal_iff`, `isStationaryPoint_maximal_iff_isCriticalPair`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2310_00081

/-! ### Nontrivial closed convex cones, unit slices, and maximal angle (`\eqref{eq:CX}`,
`\eqref{prob:max}`, `\eqref{maximal}`) -/

section ConesAndSlices
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A closed convex cone `K : ProperCone ℝ V` is nontrivial if `K ≠ ⊥` and `K ≠ ⊤`. -/
def IsNontrivialCone (K : ProperCone ℝ V) : Prop := K ≠ ⊥ ∧ K ≠ ⊤
/-- Definitional expansion of `IsNontrivialCone`. -/
theorem isNontrivialCone_def (K : ProperCone ℝ V) : IsNontrivialCone K = (K ≠ ⊥ ∧ K ≠ ⊤) := rfl
/-- Characterization of `IsNontrivialCone` as `K ≠ ⊥ ∧ K ≠ ⊤`. -/
@[simp, grind =] theorem isNontrivialCone_iff {K : ProperCone ℝ V} :
    IsNontrivialCone K ↔ K ≠ ⊥ ∧ K ≠ ⊤ := Iff.rfl
/-- A nontrivial proper cone is distinct from the zero cone `⊥`. -/
theorem IsNontrivialCone.ne_bot {K : ProperCone ℝ V} (hK : IsNontrivialCone K) : K ≠ ⊥ := hK.1
/-- A nontrivial proper cone is distinct from the ambient cone `⊤`. -/
theorem IsNontrivialCone.ne_top {K : ProperCone ℝ V} (hK : IsNontrivialCone K) : K ≠ ⊤ := hK.2
/-- Every proper cone distinct from `⊥` contains at least one nonzero vector. -/
theorem exists_mem_ne_zero_of_ne_bot {K : ProperCone ℝ V} (hK : K ≠ ⊥) : ∃ u ∈ K, u ≠ 0 := by
  by_contra hall; push Not at hall; apply hK
  ext u; rw [ClosedSubmodule.mem_bot]; exact ⟨fun hu ↦ hall u hu, fun hu ↦ hu ▸ K.zero_mem⟩
/-- Every nontrivial proper cone contains at least one nonzero vector. -/
theorem IsNontrivialCone.exists_mem_ne_zero {K : ProperCone ℝ V} (hK : IsNontrivialCone K) :
    ∃ u ∈ K, u ≠ 0 := exists_mem_ne_zero_of_ne_bot hK.ne_bot
/-- Every proper cone distinct from `⊤` omits at least one ambient vector. -/
theorem exists_notMem_of_ne_top {K : ProperCone ℝ V} (hK : K ≠ ⊤) : ∃ v : V, v ∉ K := by
  by_contra hall; push Not at hall; apply hK; ext v; exact ⟨fun _ ↦ trivial, fun _ ↦ hall v⟩
/-- Every nontrivial proper cone omits at least one ambient vector. -/
theorem IsNontrivialCone.exists_notMem {K : ProperCone ℝ V} (hK : IsNontrivialCone K) :
    ∃ v : V, v ∉ K := exists_notMem_of_ne_top hK.ne_top

/-- The unit-sphere slice `(P : Set V) ∩ Metric.sphere 0 1` of a proper cone `P`. -/
def unitSlice (P : ProperCone ℝ V) : Set V := (P : Set V) ∩ Metric.sphere 0 1
theorem unitSlice_def (P : ProperCone ℝ V) : unitSlice P = (P : Set V) ∩ Metric.sphere 0 1 := rfl
@[simp, grind =] theorem mem_unitSlice_iff {P : ProperCone ℝ V} {u : V} :
    u ∈ unitSlice P ↔ u ∈ P ∧ ‖u‖ = 1 := by
  rw [unitSlice_def, Set.mem_inter_iff, SetLike.mem_coe, mem_sphere_zero_iff_norm]

/-- Cartesian product `unitSlice P ×ˢ unitSlice Q` of the unit-sphere slices of `P` and `Q`. -/
def unitSliceProd (P Q : ProperCone ℝ V) : Set (V × V) := unitSlice P ×ˢ unitSlice Q
theorem unitSliceProd_def (P Q : ProperCone ℝ V) :
    unitSliceProd P Q = unitSlice P ×ˢ unitSlice Q := rfl
@[simp, grind =] theorem mem_unitSliceProd_iff {P Q : ProperCone ℝ V} {p : V × V} :
    p ∈ unitSliceProd P Q ↔ p.1 ∈ unitSlice P ∧ p.2 ∈ unitSlice Q := Iff.rfl

/-- The unit-sphere slice `unitSlice P` is closed. -/
theorem isClosed_unitSlice (P : ProperCone ℝ V) : IsClosed (unitSlice P) :=
  P.isClosed.inter Metric.isClosed_sphere
/-- The product slice `unitSliceProd P Q` is closed. -/
theorem isClosed_unitSliceProd (P Q : ProperCone ℝ V) : IsClosed (unitSliceProd P Q) :=
  (isClosed_unitSlice P).prod (isClosed_unitSlice Q)
/-- In a finite-dimensional real normed space, `unitSlice P` is compact. -/
theorem isCompact_unitSlice [FiniteDimensional ℝ V] (P : ProperCone ℝ V) :
    IsCompact (unitSlice P) := (isCompact_sphere (0 : V) 1).inter_left P.isClosed
/-- In a finite-dimensional real normed space, `unitSliceProd P Q` is compact. -/
theorem isCompact_unitSliceProd [FiniteDimensional ℝ V] (P Q : ProperCone ℝ V) :
    IsCompact (unitSliceProd P Q) := (isCompact_unitSlice P).prod (isCompact_unitSlice Q)

/-- Positive-ray normalization: every nonzero `u ∈ P` normalizes to `‖u‖⁻¹ • u ∈ unitSlice P`
with `u = ‖u‖ • (‖u‖⁻¹ • u)`. -/
theorem norm_inv_smul_mem_unitSlice {P : ProperCone ℝ V} {u : V} (hu : u ∈ P) (hu0 : u ≠ 0) :
    ‖u‖⁻¹ • u ∈ unitSlice P ∧ u = ‖u‖ • (‖u‖⁻¹ • u) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  refine ⟨mem_unitSlice_iff.mpr ⟨P.smul_mem hu (inv_nonneg.mpr hn.le), ?_⟩,
    (smul_inv_smul₀ hn.ne' u).symm⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']

/-- The unit-sphere slice `unitSlice P` is nonempty if and only if `P ≠ ⊥`. -/
theorem unitSlice_nonempty_iff {P : ProperCone ℝ V} : (unitSlice P).Nonempty ↔ P ≠ ⊥ := by
  refine ⟨fun ⟨u, hu⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · rw [mem_unitSlice_iff, hbot, ClosedSubmodule.mem_bot] at hu
    have h0 : ‖(0 : V)‖ = 1 := hu.1 ▸ hu.2; simp at h0
  · obtain ⟨u, hu, hu0⟩ := exists_mem_ne_zero_of_ne_bot hne
    exact ⟨‖u‖⁻¹ • u, (norm_inv_smul_mem_unitSlice hu hu0).1⟩

/-- The product slice `unitSliceProd P Q` is nonempty if and only if `P ≠ ⊥` and `Q ≠ ⊥`. -/
theorem unitSliceProd_nonempty_iff {P Q : ProperCone ℝ V} :
    (unitSliceProd P Q).Nonempty ↔ P ≠ ⊥ ∧ Q ≠ ⊥ := by
  rw [unitSliceProd_def, Set.prod_nonempty_iff, unitSlice_nonempty_iff, unitSlice_nonempty_iff]

/-- Inclusion of proper cones induces inclusion of their unit-sphere slices. -/
theorem unitSlice_mono {P₁ P₂ : ProperCone ℝ V} (h : P₁ ≤ P₂) : unitSlice P₁ ⊆ unitSlice P₂ :=
  fun _ hu ↦ mem_unitSlice_iff.mpr ⟨h (mem_unitSlice_iff.mp hu).1, (mem_unitSlice_iff.mp hu).2⟩

/-- Componentwise inclusion of proper cones induces inclusion of their product unit slices. -/
theorem unitSliceProd_mono {P₁ P₂ Q₁ Q₂ : ProperCone ℝ V} (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂) :
    unitSliceProd P₁ Q₁ ⊆ unitSliceProd P₂ Q₂ :=
  Set.prod_mono (unitSlice_mono hP) (unitSlice_mono hQ)
end ConesAndSlices

section DualConeProperties
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Symmetric inner-product characterization of `ProperCone.innerDual (K : Set V)`:
`ζ` belongs to the dual cone of `K` if and only if `0 ≤ ⟪ζ, u⟫_ℝ` for all `u ∈ K`. -/
theorem mem_innerDual_properCone_iff {K : ProperCone ℝ V} {ζ : V} :
    ζ ∈ ProperCone.innerDual (K : Set V) ↔ ∀ u ∈ K, 0 ≤ ⟪ζ, u⟫_ℝ := by
  rw [ProperCone.mem_innerDual]
  exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ by rw [real_inner_comm]

/-- `ProperCone.innerDual (K : Set V)` is nontrivial if and only if `K` is nontrivial. -/
theorem isNontrivialCone_innerDual_iff {K : ProperCone ℝ V} :
    IsNontrivialCone (ProperCone.innerDual (K : Set V)) ↔ IsNontrivialCone K := by
  have haux : ∀ C : ProperCone ℝ V,
      IsNontrivialCone C → IsNontrivialCone (ProperCone.innerDual (C : Set V)) :=
    fun C ⟨hbot, htop⟩ ↦ ⟨fun hd_bot ↦ htop (by rw [← C.innerDual_innerDual, hd_bot]; ext; simp),
      fun hd_top ↦ hbot (by
        rw [← C.innerDual_innerDual, hd_top]; ext
        simp [ClosedSubmodule.coe_top, ProperCone.innerDual_univ])⟩
  exact ⟨fun h ↦ K.innerDual_innerDual ▸ haux _ h, haux K⟩
end DualConeProperties

section MaxAngle
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every pair `(u, v) ∈ unitSliceProd P Q` has inner product in `[-1, 1]`. -/
theorem inner_mem_Icc_of_mem_unitSliceProd {P Q : ProperCone ℝ V} {p : V × V}
    (hp : p ∈ unitSliceProd P Q) : ⟪p.1, p.2⟫_ℝ ∈ Icc (-1 : ℝ) 1 := by
  have hn₁ : ‖p.1‖ = 1 := (mem_unitSlice_iff.mp hp.1).2
  have hn₂ : ‖p.2‖ = 1 := (mem_unitSlice_iff.mp hp.2).2
  exact abs_le.mp <| (abs_real_inner_le_norm p.1 p.2).trans_eq (by rw [hn₁, hn₂, mul_one])

/-- The set of inner products on `unitSliceProd P Q` is bounded below by `-1`. -/
theorem bddBelow_inner_image_unitSliceProd (P Q : ProperCone ℝ V) :
    BddBelow ((fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q) :=
  ⟨-1, by rintro _ ⟨p, hp, rfl⟩; exact (inner_mem_Icc_of_mem_unitSliceProd hp).1⟩

/-- The set of angles `Real.arccos ⟪p.1, p.2⟫_ℝ` on `unitSliceProd P Q` is bounded above by `π`. -/
theorem bddAbove_arccos_image_unitSliceProd (P Q : ProperCone ℝ V) :
    BddAbove ((fun p : V × V ↦ Real.arccos ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q) :=
  ⟨Real.pi, by rintro _ ⟨p, _, rfl⟩; exact Real.arccos_le_pi _⟩

/-- The maximal angle between two proper cones `P` and `Q`, defined as the supremum of
`Real.arccos ⟪u, v⟫_ℝ` over `(u, v) ∈ unitSliceProd P Q`. -/
noncomputable def maxAngle (P Q : ProperCone ℝ V) : ℝ :=
  sSup ((fun p : V × V ↦ Real.arccos ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q)
theorem maxAngle_def (P Q : ProperCone ℝ V) :
    maxAngle P Q = sSup ((fun p : V × V ↦ Real.arccos ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q) := rfl

/-- Symmetry of the maximal angle: `maxAngle P Q = maxAngle Q P`. -/
theorem maxAngle_comm (P Q : ProperCone ℝ V) : maxAngle P Q = maxAngle Q P := by
  rw [maxAngle_def, maxAngle_def]; congr 1; ext θ
  simp only [Set.mem_image, Prod.exists, mem_unitSliceProd_iff]
  exact ⟨fun ⟨u, v, ⟨hu, hv⟩, hθ⟩ ↦ ⟨v, u, ⟨hv, hu⟩, by rwa [real_inner_comm]⟩,
    fun ⟨v, u, ⟨hv, hu⟩, hθ⟩ ↦ ⟨u, v, ⟨hu, hv⟩, by rwa [real_inner_comm]⟩⟩

/-- Every feasible unit pair `(u, v) ∈ unitSliceProd P Q` has angle at most `maxAngle P Q`. -/
theorem arccos_inner_le_maxAngle {P Q : ProperCone ℝ V} {u v : V}
    (hu : u ∈ unitSlice P) (hv : v ∈ unitSlice Q) : Real.arccos ⟪u, v⟫_ℝ ≤ maxAngle P Q :=
  le_csSup (bddAbove_arccos_image_unitSliceProd P Q) ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- The maximal angle `maxAngle P Q` is always nonnegative. -/
theorem maxAngle_nonneg (P Q : ProperCone ℝ V) : 0 ≤ maxAngle P Q :=
  Real.sSup_nonneg <| by rintro _ ⟨p, _, rfl⟩; exact Real.arccos_nonneg _

/-- The maximal angle `maxAngle P Q` never exceeds `Real.pi`. -/
theorem maxAngle_le_pi (P Q : ProperCone ℝ V) : maxAngle P Q ≤ Real.pi :=
  Real.sSup_le (by rintro _ ⟨p, _, rfl⟩; exact Real.arccos_le_pi _) Real.pi_pos.le

/-- Monotonicity of `maxAngle` under cone inclusion for nonzero proper cones. -/
theorem maxAngle_mono {P₁ P₂ Q₁ Q₂ : ProperCone ℝ V}
    (hP₁ : P₁ ≠ ⊥) (hQ₁ : Q₁ ≠ ⊥) (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂) :
    maxAngle P₁ Q₁ ≤ maxAngle P₂ Q₂ :=
  csSup_le_csSup (bddAbove_arccos_image_unitSliceProd P₂ Q₂)
    ((unitSliceProd_nonempty_iff.mpr ⟨hP₁, hQ₁⟩).image _)
    (Set.image_mono (unitSliceProd_mono hP hQ))

/-- For nonzero cones `P ≠ ⊥` and `Q ≠ ⊥`, `maxAngle P Q` equals `Real.arccos` of the infimum of
`⟪u, v⟫_ℝ` over `unitSliceProd P Q`. -/
theorem maxAngle_eq_arccos_sInf {P Q : ProperCone ℝ V} (hP : P ≠ ⊥) (hQ : Q ≠ ⊥) :
    maxAngle P Q = Real.arccos (sInf ((fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q)) := by
  let S : Set ℝ := (fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q
  have hS_ne : S.Nonempty := (unitSliceProd_nonempty_iff.mpr ⟨hP, hQ⟩).image _
  have hS_bdd : BddBelow S := bddBelow_inner_image_unitSliceProd P Q
  have himg : (fun p : V × V ↦ Real.arccos ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q =
      Real.arccos '' S := by rw [← Set.image_comp]; rfl
  rw [maxAngle_def, himg]
  refine le_antisymm (csSup_le (hS_ne.image _) ?_) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rintro _ ⟨t, ht, rfl⟩; exact Real.arccos_le_arccos (csInf_le hS_bdd ht)
  · obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp Real.continuous_arccos.continuousAt ε hε
    obtain ⟨t, htS, ht_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right (sInf S) hδ)
    have hclose : dist t (sInf S) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd htS))]; linarith
    have harc : |Real.arccos t - Real.arccos (sInf S)| < ε := by
      simpa [Real.dist_eq] using hdist hclose
    have hle_sup : Real.arccos t ≤ sSup (Real.arccos '' S) :=
      le_csSup (himg ▸ bddAbove_arccos_image_unitSliceProd P Q) (Set.mem_image_of_mem _ htS)
    linarith [(abs_lt.mp harc).1]

/-- Cosine reformulation of the maximal angle: for nonzero cones `P ≠ ⊥` and `Q ≠ ⊥`,
`Real.cos (maxAngle P Q)` equals the infimum of `⟪u, v⟫_ℝ` over `unitSliceProd P Q`. -/
theorem cos_maxAngle {P Q : ProperCone ℝ V} (hP : P ≠ ⊥) (hQ : Q ≠ ⊥) :
    Real.cos (maxAngle P Q) = sInf ((fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q) := by
  let S : Set ℝ := (fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q
  have hS_ne : S.Nonempty := (unitSliceProd_nonempty_iff.mpr ⟨hP, hQ⟩).image _
  have hlo : -1 ≤ sInf S := le_csInf hS_ne <| by
    rintro _ ⟨p, hp, rfl⟩; exact (inner_mem_Icc_of_mem_unitSliceProd hp).1
  have hhi : sInf S ≤ 1 := by
    obtain ⟨_, ⟨p, hp, rfl⟩⟩ := hS_ne
    exact (csInf_le (bddBelow_inner_image_unitSliceProd P Q) ⟨p, hp, rfl⟩).trans
      (inner_mem_Icc_of_mem_unitSliceProd hp).2
  rw [maxAngle_eq_arccos_sInf hP hQ]; exact Real.cos_arccos hlo hhi
end MaxAngle

/-! ### Antipodal pairs, critical pairs, and critical angles (,
`\eqref{crit}`) -/

section AntipodalPairs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A pair `(u, v)` is an antipodal pair of `(P, Q)` if `(u, v) ∈ unitSliceProd P Q` and `(u, v)`
minimizes `(u', v') ↦ ⟪u', v'⟫_ℝ` over `unitSliceProd P Q`. -/
def IsAntipodalPair (P Q : ProperCone ℝ V) (u v : V) : Prop :=
  (u, v) ∈ unitSliceProd P Q ∧ IsMinOn (fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) (unitSliceProd P Q) (u, v)
theorem isAntipodalPair_def (P Q : ProperCone ℝ V) (u v : V) :
    IsAntipodalPair P Q u v = ((u, v) ∈ unitSliceProd P Q ∧
      IsMinOn (fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) (unitSliceProd P Q) (u, v)) := rfl
@[simp, grind =] theorem isAntipodalPair_iff {P Q : ProperCone ℝ V} {u v : V} :
    IsAntipodalPair P Q u v ↔ (u, v) ∈ unitSliceProd P Q ∧
      IsMinOn (fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) (unitSliceProd P Q) (u, v) := Iff.rfl

/-- Symmetry of antipodal pairs upon swapping `(P, Q)` and `(u, v)`. -/
theorem IsAntipodalPair.symm {P Q : ProperCone ℝ V} {u v : V} (h : IsAntipodalPair P Q u v) :
    IsAntipodalPair Q P v u := by
  refine ⟨⟨h.1.2, h.1.1⟩, fun p hp ↦ ?_⟩
  change ⟪v, u⟫_ℝ ≤ ⟪p.1, p.2⟫_ℝ; rw [real_inner_comm u v, real_inner_comm p.2 p.1]
  exact @h.2 (p.2, p.1) ⟨hp.2, hp.1⟩

/-- If `(u, v)` is an antipodal pair of `(P, Q)`, then `⟪u, v⟫_ℝ ≤ ⟪u', v'⟫_ℝ` for all unit
vectors `u' ∈ P` and `v' ∈ Q`. -/
theorem IsAntipodalPair.le_inner {P Q : ProperCone ℝ V} {u v u' v' : V}
    (h : IsAntipodalPair P Q u v) (hu' : u' ∈ unitSlice P) (hv' : v' ∈ unitSlice Q) :
    ⟪u, v⟫_ℝ ≤ ⟪u', v'⟫_ℝ := by
  change (fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) (u, v) ≤ (fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) (u', v')
  exact h.2 ⟨hu', hv'⟩

/-- In a finite-dimensional Euclidean space, any two nonzero proper cones `P ≠ ⊥` and `Q ≠ ⊥`
admit at least one antipodal pair. -/
theorem exists_isAntipodalPair [FiniteDimensional ℝ V] {P Q : ProperCone ℝ V}
    (hP : P ≠ ⊥) (hQ : Q ≠ ⊥) : ∃ u v : V, IsAntipodalPair P Q u v := by
  obtain ⟨⟨u, v⟩, huv, hmin⟩ := (isCompact_unitSliceProd P Q).exists_isMinOn
    (unitSliceProd_nonempty_iff.mpr ⟨hP, hQ⟩)
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := V)).continuous.continuousOn
  exact ⟨u, v, huv, hmin⟩

/-- Every antipodal pair attains the maximal angle: `Real.arccos ⟪u, v⟫_ℝ = maxAngle P Q`. -/
theorem IsAntipodalPair.arccos_inner_eq_maxAngle {P Q : ProperCone ℝ V} {u v : V}
    (h : IsAntipodalPair P Q u v) : Real.arccos ⟪u, v⟫_ℝ = maxAngle P Q := by
  symm; refine IsGreatest.csSup_eq ⟨⟨(u, v), h.1, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩; exact Real.arccos_le_arccos (h.2 hp)

/-- Every antipodal pair attains the cosine of the maximal angle:
`⟪u, v⟫_ℝ = Real.cos (maxAngle P Q)`. -/
theorem IsAntipodalPair.inner_eq_cos_maxAngle {P Q : ProperCone ℝ V} {u v : V}
    (h : IsAntipodalPair P Q u v) : ⟪u, v⟫_ℝ = Real.cos (maxAngle P Q) := by
  have hbd := inner_mem_Icc_of_mem_unitSliceProd h.1
  rw [← h.arccos_inner_eq_maxAngle, Real.cos_arccos hbd.1 hbd.2]
end AntipodalPairs

section CriticalPairs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A pair `(u, v)` is a critical pair of `(P, Q)` if `u ∈ P` and `v ∈ Q` are unit vectors
satisfying `v - ⟪u, v⟫_ℝ • u ∈ P*` and `u - ⟪u, v⟫_ℝ • v ∈ Q*`. -/
def IsCriticalPair (P Q : ProperCone ℝ V) (u v : V) : Prop :=
  u ∈ P ∧ ‖u‖ = 1 ∧ v ∈ Q ∧ ‖v‖ = 1 ∧
    v - ⟪u, v⟫_ℝ • u ∈ ProperCone.innerDual (P : Set V) ∧
    u - ⟪u, v⟫_ℝ • v ∈ ProperCone.innerDual (Q : Set V)
theorem isCriticalPair_def (P Q : ProperCone ℝ V) (u v : V) :
    IsCriticalPair P Q u v = (u ∈ P ∧ ‖u‖ = 1 ∧ v ∈ Q ∧ ‖v‖ = 1 ∧
      v - ⟪u, v⟫_ℝ • u ∈ ProperCone.innerDual (P : Set V) ∧
      u - ⟪u, v⟫_ℝ • v ∈ ProperCone.innerDual (Q : Set V)) := rfl
@[simp, grind =] theorem isCriticalPair_iff {P Q : ProperCone ℝ V} {u v : V} :
    IsCriticalPair P Q u v ↔ u ∈ P ∧ ‖u‖ = 1 ∧ v ∈ Q ∧ ‖v‖ = 1 ∧
      v - ⟪u, v⟫_ℝ • u ∈ ProperCone.innerDual (P : Set V) ∧
      u - ⟪u, v⟫_ℝ • v ∈ ProperCone.innerDual (Q : Set V) := Iff.rfl

/-- Symmetry of critical pairs upon swapping `(P, Q)` and `(u, v)`. -/
theorem IsCriticalPair.symm {P Q : ProperCone ℝ V} {u v : V} (h : IsCriticalPair P Q u v) :
    IsCriticalPair Q P v u := by
  rcases h with ⟨hu, hun, hv, hvn, hP, hQ⟩
  rw [real_inner_comm v u] at hP hQ; exact ⟨hv, hvn, hu, hun, hQ, hP⟩

/-- Every critical pair belongs to `unitSliceProd P Q`. -/
theorem IsCriticalPair.mem_unitSliceProd {P Q : ProperCone ℝ V} {u v : V}
    (h : IsCriticalPair P Q u v) : (u, v) ∈ unitSliceProd P Q :=
  ⟨mem_unitSlice_iff.mpr ⟨h.1, h.2.1⟩, mem_unitSlice_iff.mpr ⟨h.2.2.1, h.2.2.2.1⟩⟩

/-- Complementarity orthogonality on `P`: for any critical pair `(u, v)`, `u` is orthogonal to
`v - ⟪u, v⟫_ℝ • u`. -/
theorem IsCriticalPair.inner_sub_smul_left {P Q : ProperCone ℝ V} {u v : V}
    (h : IsCriticalPair P Q u v) : ⟪u, v - ⟪u, v⟫_ℝ • u⟫_ℝ = 0 := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, h.2.1, one_pow, mul_one,
    sub_self]

/-- Complementarity orthogonality on `Q`: for any critical pair `(u, v)`, `v` is orthogonal to
`u - ⟪u, v⟫_ℝ • v`. -/
theorem IsCriticalPair.inner_sub_smul_right {P Q : ProperCone ℝ V} {u v : V}
    (h : IsCriticalPair P Q u v) : ⟪v, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := by
  simpa only [real_inner_comm v u] using h.symm.inner_sub_smul_left

/-- A real scalar `θ` is a critical angle between `P` and `Q` if `θ = Real.arccos ⟪u, v⟫_ℝ` for
some critical pair `(u, v)` of `(P, Q)`. -/
def IsCriticalAngle (P Q : ProperCone ℝ V) (θ : ℝ) : Prop :=
  ∃ u v : V, IsCriticalPair P Q u v ∧ θ = Real.arccos ⟪u, v⟫_ℝ
theorem isCriticalAngle_def (P Q : ProperCone ℝ V) (θ : ℝ) :
    IsCriticalAngle P Q θ = ∃ u v : V, IsCriticalPair P Q u v ∧ θ = Real.arccos ⟪u, v⟫_ℝ := rfl
@[simp, grind =] theorem isCriticalAngle_iff {P Q : ProperCone ℝ V} {θ : ℝ} :
    IsCriticalAngle P Q θ ↔ ∃ u v : V, IsCriticalPair P Q u v ∧ θ = Real.arccos ⟪u, v⟫_ℝ :=
  Iff.rfl

/-- Symmetry of critical angles: `IsCriticalAngle P Q θ → IsCriticalAngle Q P θ`. -/
theorem IsCriticalAngle.symm {P Q : ProperCone ℝ V} {θ : ℝ} (h : IsCriticalAngle P Q θ) :
    IsCriticalAngle Q P θ := by
  obtain ⟨u, v, huv, rfl⟩ := h; exact ⟨v, u, huv.symm, by rw [real_inner_comm]⟩

/-- Every critical angle lies in `[0, Real.pi]` and does not exceed `maxAngle P Q`. -/
theorem IsCriticalAngle.bounds {P Q : ProperCone ℝ V} {θ : ℝ} (h : IsCriticalAngle P Q θ) :
    0 ≤ θ ∧ θ ≤ Real.pi ∧ θ ≤ maxAngle P Q := by
  obtain ⟨u, v, huv, rfl⟩ := h
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _,
    arccos_inner_le_maxAngle huv.mem_unitSliceProd.1 huv.mem_unitSliceProd.2⟩

private lemma sub_smul_mem_innerDual_of_isAntipodalPair {P Q : ProperCone ℝ V} {u v : V}
    (h : IsAntipodalPair P Q u v) :
    v - ⟪u, v⟫_ℝ • u ∈ ProperCone.innerDual (P : Set V) := by
  rw [ProperCone.mem_innerDual]; intro p hp
  have hu : u ∈ P := (mem_unitSlice_iff.mp h.1.1).1
  have hun : ‖u‖ = 1 := (mem_unitSlice_iff.mp h.1.1).2
  set A : ℝ := ⟪p, u⟫_ℝ * ⟪u, v⟫_ℝ - ⟪p, v⟫_ℝ
  set B : ℝ := ‖p‖ * |⟪p, v⟫_ℝ| - ‖p‖ ^ 2 * ⟪u, v⟫_ℝ
  have hbound : ∀ t : ℝ, 0 < t → t * ‖p‖ < 1 → 2 * A ≤ t * B := by
    intro t ht htp
    set w : V := u + t • p
    have htri : 1 ≤ ‖w‖ + t * ‖p‖ := by
      calc (1 : ℝ) = ‖w - t • p‖ := by dsimp [w]; rw [add_sub_cancel_right, hun]
        _ ≤ ‖w‖ + ‖t • p‖ := norm_sub_le w (t • p)
        _ = ‖w‖ + t * ‖p‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hwn_pos : 0 < ‖w‖ := by linarith
    have hw_unit : ‖w‖⁻¹ • w ∈ unitSlice P :=
      (norm_inv_smul_mem_unitSlice (P.add_mem hu (P.smul_mem hp ht.le))
        (norm_pos_iff.mp hwn_pos)).1
    have hmin_w : ⟪u, v⟫_ℝ ≤ ⟪‖w‖⁻¹ • w, v⟫_ℝ := h.le_inner hw_unit h.1.2
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left] at hmin_w
    have hmul1 : ‖w‖ * ⟪u, v⟫_ℝ ≤ ⟪u, v⟫_ℝ + t * ⟪p, v⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_left hmin_w hwn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hwn_pos.ne', one_mul] at hm
    have hmul3 : (‖w‖ + 1) * ((‖w‖ - 1) * ⟪u, v⟫_ℝ) ≤ (‖w‖ + 1) * (t * ⟪p, v⟫_ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsq : ‖w‖ ^ 2 - 1 = t * (2 * ⟪p, u⟫_ℝ + t * ‖p‖ ^ 2) := by
      dsimp [w]; rw [norm_add_sq_real, hun, one_pow, inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht.le, real_inner_comm p u]; ring
    have hlhs : (‖w‖ + 1) * ((‖w‖ - 1) * ⟪u, v⟫_ℝ) =
        t * ((2 * ⟪p, u⟫_ℝ + t * ‖p‖ ^ 2) * ⟪u, v⟫_ℝ) := by
      calc (‖w‖ + 1) * ((‖w‖ - 1) * ⟪u, v⟫_ℝ) = (‖w‖ ^ 2 - 1) * ⟪u, v⟫_ℝ := by ring
        _ = t * ((2 * ⟪p, u⟫_ℝ + t * ‖p‖ ^ 2) * ⟪u, v⟫_ℝ) := by rw [hsq]; ring
    rw [hlhs] at hmul3
    have hdiv : (2 * ⟪p, u⟫_ℝ + t * ‖p‖ ^ 2) * ⟪u, v⟫_ℝ ≤ (‖w‖ + 1) * ⟪p, v⟫_ℝ :=
      le_of_mul_le_mul_left (by linarith :
        t * ((2 * ⟪p, u⟫_ℝ + t * ‖p‖ ^ 2) * ⟪u, v⟫_ℝ) ≤ t * ((‖w‖ + 1) * ⟪p, v⟫_ℝ)) ht
    have hr_diff : |‖w‖ - 1| ≤ t * ‖p‖ := by
      have h1 := abs_norm_sub_norm_le w u
      rwa [hun, show w - u = t • p by dsimp [w]; abel, norm_smul, Real.norm_of_nonneg ht.le] at h1
    have hr_pv : (‖w‖ - 1) * ⟪p, v⟫_ℝ ≤ t * ‖p‖ * |⟪p, v⟫_ℝ| :=
      (le_abs_self _).trans <| (abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right hr_diff (abs_nonneg _))
    dsimp [A, B]; linarith
  have hA_nonpos : A ≤ 0 := by
    by_contra hA_pos; push Not at hA_pos
    let t₀ : ℝ := min ((2 * (‖p‖ + 1))⁻¹) (A / (|B| + 1))
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) (div_pos hA_pos (by positivity))
    have ht₀_p : t₀ * ‖p‖ < 1 := by
      calc t₀ * ‖p‖ ≤ (2 * (‖p‖ + 1))⁻¹ * ‖p‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg p)
        _ < (2 * (‖p‖ + 1))⁻¹ * (2 * (‖p‖ + 1)) := by gcongr; linarith [norm_nonneg p]
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hle_B : t₀ * B ≤ A := by
      calc t₀ * B ≤ t₀ * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) ht₀_pos.le
        _ ≤ (A / (|B| + 1)) * |B| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg B)
        _ ≤ (A / (|B| + 1)) * (|B| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hA_pos.le (by positivity))
        _ = A := div_mul_cancel₀ A (by positivity)
    linarith [hbound t₀ ht₀_pos ht₀_p]
  rw [inner_sub_right, inner_smul_right]; dsimp [A] at hA_nonpos; linarith

/-- Every antipodal pair of `(P, Q)` is unconditionally a critical pair of `(P, Q)`. -/
theorem IsAntipodalPair.isCriticalPair {P Q : ProperCone ℝ V} {u v : V}
    (h : IsAntipodalPair P Q u v) : IsCriticalPair P Q u v := by
  have hu := mem_unitSlice_iff.mp h.1.1; have hv := mem_unitSlice_iff.mp h.1.2
  refine ⟨hu.1, hu.2, hv.1, hv.2, sub_smul_mem_innerDual_of_isAntipodalPair h, ?_⟩
  simpa only [real_inner_comm u v] using sub_smul_mem_innerDual_of_isAntipodalPair h.symm
end CriticalPairs

section CriticalMaxAngle
/-- In a finite-dimensional Euclidean space, the maximal angle `maxAngle P Q` between any two
nonzero proper cones `P ≠ ⊥` and `Q ≠ ⊥` is a critical angle. -/
theorem isCriticalAngle_maxAngle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P Q : ProperCone ℝ V} (hP : P ≠ ⊥) (hQ : Q ≠ ⊥) :
    IsCriticalAngle P Q (maxAngle P Q) := by
  obtain ⟨u, v, huv⟩ := exists_isAntipodalPair hP hQ
  exact ⟨u, v, huv.isCriticalPair, huv.arccos_inner_eq_maxAngle.symm⟩
end CriticalMaxAngle

/-! ### General conic-equality optimization model and complementarity stationarity
(`\eqref{model}`, , `\eqref{crit2}`) -/

section OptimizationModel
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Feasibility predicate for minimizing `Ψ(x, y)` subject to `x ∈ KX`, `φ₁ x = 0`, `y ∈ KY`,
and `φ₂ y = 0`. -/
def IsModelFeasible (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) : Prop := x ∈ KX ∧ φ₁ x = 0 ∧ y ∈ KY ∧ φ₂ y = 0
theorem isModelFeasible_def (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) :
    IsModelFeasible KX KY φ₁ φ₂ x y = (x ∈ KX ∧ φ₁ x = 0 ∧ y ∈ KY ∧ φ₂ y = 0) := rfl
@[simp, grind =] theorem isModelFeasible_iff {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y} :
    IsModelFeasible KX KY φ₁ φ₂ x y ↔ x ∈ KX ∧ φ₁ x = 0 ∧ y ∈ KY ∧ φ₂ y = 0 := Iff.rfl

/-- The feasible set `{(x, y) : X × Y | IsModelFeasible KX KY φ₁ φ₂ x y}` of the conic-equality
optimization model. -/
def modelFeasibleSet (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (φ₁ : X → ℝ) (φ₂ : Y → ℝ) : Set (X × Y) := {p | IsModelFeasible KX KY φ₁ φ₂ p.1 p.2}
theorem modelFeasibleSet_def (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (φ₁ : X → ℝ) (φ₂ : Y → ℝ) :
    modelFeasibleSet KX KY φ₁ φ₂ = {p | IsModelFeasible KX KY φ₁ φ₂ p.1 p.2} := rfl
@[simp, grind =] theorem mem_modelFeasibleSet_iff {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {p : X × Y} :
    p ∈ modelFeasibleSet KX KY φ₁ φ₂ ↔ IsModelFeasible KX KY φ₁ φ₂ p.1 p.2 := Iff.rfl

/-- Global optimality predicate for the conic-equality optimization model: `(x, y)` is feasible
and minimizes `(x', y') ↦ Ψ x' y'` over `modelFeasibleSet KX KY φ₁ φ₂`. -/
def IsModelSolution (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) : Prop :=
  IsModelFeasible KX KY φ₁ φ₂ x y ∧
    IsMinOn (fun p : X × Y ↦ Ψ p.1 p.2) (modelFeasibleSet KX KY φ₁ φ₂) (x, y)
theorem isModelSolution_def (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) :
    IsModelSolution KX KY Ψ φ₁ φ₂ x y = (IsModelFeasible KX KY φ₁ φ₂ x y ∧
      IsMinOn (fun p : X × Y ↦ Ψ p.1 p.2) (modelFeasibleSet KX KY φ₁ φ₂) (x, y)) := rfl
@[simp, grind =] theorem isModelSolution_iff {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y} :
    IsModelSolution KX KY Ψ φ₁ φ₂ x y ↔ IsModelFeasible KX KY φ₁ φ₂ x y ∧
      IsMinOn (fun p : X × Y ↦ Ψ p.1 p.2) (modelFeasibleSet KX KY φ₁ φ₂) (x, y) := Iff.rfl

/-- Every global solution `(x, y)` of the conic-equality optimization model is feasible. -/
theorem IsModelSolution.isModelFeasible {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y}
    (h : IsModelSolution KX KY Ψ φ₁ φ₂ x y) : IsModelFeasible KX KY φ₁ φ₂ x y := h.1
end OptimizationModel

section MaximalModelSpecialization
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For `φ₁(x) = ‖x‖ - 1` and `φ₂(y) = ‖y‖ - 1`, `modelFeasibleSet P Q φ₁ φ₂` coincides with
`unitSliceProd P Q`. -/
@[simp] theorem modelFeasibleSet_maximal_eq_unitSliceProd (P Q : ProperCone ℝ V) :
    modelFeasibleSet P Q (fun x : V ↦ ‖x‖ - 1) (fun y : V ↦ ‖y‖ - 1) = unitSliceProd P Q := by
  ext ⟨u, v⟩; simp [sub_eq_zero, and_assoc]

/-- Specializing `IsModelSolution` to `Ψ(x, y) = ⟪x, y⟫_ℝ` and `φ₁(x) = ‖x‖ - 1`,
`φ₂(y) = ‖y‖ - 1` recovers `IsAntipodalPair P Q u v`. -/
theorem isModelSolution_maximal_iff_isAntipodalPair {P Q : ProperCone ℝ V} {u v : V} :
    IsModelSolution P Q (fun x y : V ↦ ⟪x, y⟫_ℝ) (fun x : V ↦ ‖x‖ - 1)
        (fun y : V ↦ ‖y‖ - 1) u v ↔ IsAntipodalPair P Q u v := by
  rw [isModelSolution_iff, isAntipodalPair_iff]
  change (u, v) ∈ modelFeasibleSet P Q (fun x : V ↦ ‖x‖ - 1) (fun y : V ↦ ‖y‖ - 1) ∧ _ ↔ _
  rw [modelFeasibleSet_maximal_eq_unitSliceProd]
end MaximalModelSpecialization

section StationarityDefs
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Complementarity stationarity system with Lagrange multipliers `γ₁, γ₂ : ℝ` for the
conic-equality optimization model. -/
def HasStationaryMultipliers (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) (γ₁ γ₂ : ℝ) : Prop :=
  x ∈ KX ∧
    gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x ∈ ProperCone.innerDual (KX : Set X) ∧
    ⟪x, gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x⟫_ℝ = 0 ∧
    y ∈ KY ∧
    gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y ∈ ProperCone.innerDual (KY : Set Y) ∧
    ⟪y, gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y⟫_ℝ = 0 ∧
    φ₁ x = 0 ∧ φ₂ y = 0
theorem hasStationaryMultipliers_def (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) (γ₁ γ₂ : ℝ) :
    HasStationaryMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ =
      (x ∈ KX ∧
        gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x ∈ ProperCone.innerDual (KX : Set X) ∧
        ⟪x, gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x⟫_ℝ = 0 ∧
        y ∈ KY ∧
        gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y ∈ ProperCone.innerDual (KY : Set Y) ∧
        ⟪y, gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y⟫_ℝ = 0 ∧
        φ₁ x = 0 ∧ φ₂ y = 0) := rfl
@[simp, grind =] theorem hasStationaryMultipliers_iff {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y} {γ₁ γ₂ : ℝ} :
    HasStationaryMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ ↔
      x ∈ KX ∧
        gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x ∈ ProperCone.innerDual (KX : Set X) ∧
        ⟪x, gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x⟫_ℝ = 0 ∧
        y ∈ KY ∧
        gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y ∈ ProperCone.innerDual (KY : Set Y) ∧
        ⟪y, gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y⟫_ℝ = 0 ∧
        φ₁ x = 0 ∧ φ₂ y = 0 := Iff.rfl

/-- Any pair `(x, y)` admitting stationary multipliers `γ₁, γ₂` is feasible for the model. -/
theorem HasStationaryMultipliers.isModelFeasible {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y} {γ₁ γ₂ : ℝ}
    (h : HasStationaryMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂) :
    IsModelFeasible KX KY φ₁ φ₂ x y := ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- A pair `(x, y)` is a stationary point of the conic-equality optimization model if there exist
Lagrange multipliers `γ₁, γ₂ : ℝ` satisfying `HasStationaryMultipliers`. -/
def IsStationaryPoint (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) : Prop :=
  ∃ γ₁ γ₂ : ℝ, HasStationaryMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂
theorem isStationaryPoint_def (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) :
    IsStationaryPoint KX KY Ψ φ₁ φ₂ x y =
      ∃ γ₁ γ₂ : ℝ, HasStationaryMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ := rfl
@[simp, grind =] theorem isStationaryPoint_iff {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y} :
    IsStationaryPoint KX KY Ψ φ₁ φ₂ x y ↔
      ∃ γ₁ γ₂ : ℝ, HasStationaryMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ := Iff.rfl

/-- Every stationary point `(x, y)` of the conic-equality optimization model is feasible. -/
theorem IsStationaryPoint.isModelFeasible {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y}
    (h : IsStationaryPoint KX KY Ψ φ₁ φ₂ x y) :
    IsModelFeasible KX KY φ₁ φ₂ x y := let ⟨_, _, hγ⟩ := h; hγ.isModelFeasible
end StationarityDefs

/-! ### Normal-cone complementarity and KKT stationarity equivalence (,
`\eqref{aux0}`) -/

section NormalConeComplementarity
/-- Cone normal-cone complementarity characterization (Facchinei–Pang): for a proper cone `K` in
a complete real inner product space `E`, `-ζ ∈ convexNormalCone (K : Set E) x` if and only if
`x ∈ K`, `ζ ∈ ProperCone.innerDual (K : Set E)`, and `⟪x, ζ⟫_ℝ = 0`. -/
theorem neg_mem_convexNormalCone_properCone_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ProperCone ℝ E} {x ζ : E} :
    -ζ ∈ VariationalAnalysis.convexNormalCone (K : Set E) x ↔
      x ∈ K ∧ ζ ∈ ProperCone.innerDual (K : Set E) ∧ ⟪x, ζ⟫_ℝ = 0 := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, ?_, ?_⟩, fun ⟨hx, hζ, horth⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · rw [ProperCone.mem_innerDual]; intro u hu
    have h₁ : ⟪-ζ, (u + x) - x⟫_ℝ ≤ 0 := hle (u + x) (K.add_mem hu hx)
    rwa [add_sub_cancel_right, inner_neg_left, neg_nonpos, real_inner_comm] at h₁
  · have h₀ : ⟪-ζ, (0 : E) - x⟫_ℝ ≤ 0 := hle 0 K.zero_mem
    have h₂ : ⟪-ζ, (2 : ℝ) • x - x⟫_ℝ ≤ 0 := hle ((2 : ℝ) • x) (K.smul_mem hx zero_le_two)
    rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg] at h₀
    rw [show (2 : ℝ) • x - x = x by module, inner_neg_left, neg_nonpos] at h₂
    rw [real_inner_comm]; linarith
  · rw [inner_neg_left, inner_sub_right, real_inner_comm x ζ, horth, sub_zero,
      neg_nonpos, real_inner_comm y ζ]
    exact hζ hy

/-- Clarke normal-cone complementarity characterization for a proper cone `K`: `-ζ` belongs to
`clarkeNormalCone (K : Set E) x` if and only if `x ∈ K`, `ζ ∈ ProperCone.innerDual (K : Set E)`,
and `⟪x, ζ⟫_ℝ = 0`. -/
theorem neg_mem_clarkeNormalCone_properCone_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ProperCone ℝ E} {x ζ : E} :
    -ζ ∈ VariationalAnalysis.clarkeNormalCone (K : Set E) x ↔
      x ∈ K ∧ ζ ∈ ProperCone.innerDual (K : Set E) ∧ ⟪x, ζ⟫_ℝ = 0 := by
  by_cases hx : x ∈ K
  · rw [VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone K.convex hx,
      neg_mem_convexNormalCone_properCone_iff]
  · rw [VariationalAnalysis.clarkeNormalCone_of_notMem hx]; simp [hx]
end NormalConeComplementarity

section RelativeInteriorAndCylinders
private lemma mem_convexNormalCone_prodLp_iff {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y} {p v : WithLp 2 (X × Y)} :
    v ∈ VariationalAnalysis.convexNormalCone (KX.prodLp KY : Set (WithLp 2 (X × Y))) p ↔
      v.fst ∈ VariationalAnalysis.convexNormalCone (KX : Set X) p.fst ∧
        v.snd ∈ VariationalAnalysis.convexNormalCone (KY : Set Y) p.snd :=
  VariationalAnalysis.convexNormalCone_prodLp (KX : Set X) (KY : Set Y) p v

/-- Every nontrivial proper cone in a finite-dimensional real normed space contains a nonzero
vector in its relative interior (`intrinsicInterior ℝ`). -/
theorem IsNontrivialCone.exists_mem_intrinsicInterior_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} (hK : IsNontrivialCone K) :
    ∃ x ∈ intrinsicInterior ℝ (K : Set E), x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty.intrinsicInterior K.convex
  rcases ne_or_eq x₀ 0 with hx₀_ne | rfl
  · exact ⟨x₀, hx₀, hx₀_ne⟩
  · obtain ⟨u, hu, hu_ne⟩ := hK.exists_mem_ne_zero
    have hmid : (1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • u ∈ openSegment ℝ (0 : E) u :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmem : (1 / 2 : ℝ) • u ∈ intrinsicInterior ℝ (K : Set E) := by
      simpa using K.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hx₀ (subset_intrinsicClosure hu) hmid
    exact ⟨(1 / 2 : ℝ) • u, hmem, smul_ne_zero (by norm_num) hu_ne⟩

/-- In finite-dimensional spaces `X` and `Y`, if `KX` and `KY` are nontrivial proper cones, the
relative interiors of the cylinder sets `{z : WithLp 2 (X × Y) | z.fst ∈ KX}` and
`{z : WithLp 2 (X × Y) | z.snd ∈ KY}` intersect at a point with both components nonzero. -/
theorem nonempty_inter_intrinsicInterior_cylLp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    (hKX : IsNontrivialCone KX) (hKY : IsNontrivialCone KY) :
    ∃ z ∈ intrinsicInterior ℝ {z : WithLp 2 (X × Y) | z.fst ∈ KX} ∩
        intrinsicInterior ℝ {z : WithLp 2 (X × Y) | z.snd ∈ KY}, z.fst ≠ 0 ∧ z.snd ≠ 0 := by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hKX.exists_mem_intrinsicInterior_ne_zero
  obtain ⟨y₀, hy₀, hy₀_ne⟩ := hKY.exists_mem_intrinsicInterior_ne_zero
  let φ : X × Y ≃ᵃ[ℝ] WithLp 2 (X × Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toLinearEquiv.toAffineEquiv
  have hC₁ : {z : WithLp 2 (X × Y) | z.fst ∈ KX} = φ '' ((KX : Set X) ×ˢ (Set.univ : Set Y)) := by
    ext z; exact ⟨fun hz ↦ ⟨(z.fst, z.snd), ⟨hz, trivial⟩, rfl⟩,
      by rintro ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩; exact hx⟩
  have hC₂ : {z : WithLp 2 (X × Y) | z.snd ∈ KY} = φ '' ((Set.univ : Set X) ×ˢ (KY : Set Y)) := by
    ext z; exact ⟨fun hz ↦ ⟨(z.fst, z.snd), ⟨trivial, hz⟩, rfl⟩,
      by rintro ⟨⟨x, y⟩, ⟨_, hy⟩, rfl⟩; exact hy⟩
  refine ⟨φ (x₀, y₀), ⟨?_, ?_⟩, hx₀_ne, hy₀_ne⟩
  · rw [hC₁, AffineEquiv.intrinsicInterior_image]; refine Set.mem_image_of_mem φ ?_
    rw [intrinsicInterior_prod_eq]; exact ⟨hx₀, interior_subset_intrinsicInterior (by simp)⟩
  · rw [hC₂, AffineEquiv.intrinsicInterior_image]; refine Set.mem_image_of_mem φ ?_
    rw [intrinsicInterior_prod_eq]; exact ⟨interior_subset_intrinsicInterior (by simp), hy₀⟩

/-- At any `p ∈ KX.prodLp KY`, the Clarke normal cone to `KX.prodLp KY` in `WithLp 2 (X × Y)`
equals the Minkowski sum of the convex normal cones to `{z | z.fst ∈ KX}` and
`{z | z.snd ∈ KY}`. -/
theorem clarkeNormalCone_prodLp_eq_add_cylNormalCone {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y) {p : WithLp 2 (X × Y)} (hp : p ∈ KX.prodLp KY) :
    VariationalAnalysis.clarkeNormalCone (KX.prodLp KY : Set (WithLp 2 (X × Y))) p =
      VariationalAnalysis.convexNormalCone {z : WithLp 2 (X × Y) | z.fst ∈ KX} p +
        VariationalAnalysis.convexNormalCone {z : WithLp 2 (X × Y) | z.snd ∈ KY} p := by
  rw [VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone (KX.prodLp KY).convex hp]
  have hC₁ : {z : WithLp 2 (X × Y) | z.fst ∈ KX} =
      {z : WithLp 2 (X × Y) | z.fst ∈ (KX : Set X) ∧ z.snd ∈ (Set.univ : Set Y)} := by ext z; simp
  have hC₂ : {z : WithLp 2 (X × Y) | z.snd ∈ KY} =
      {z : WithLp 2 (X × Y) | z.fst ∈ (Set.univ : Set X) ∧ z.snd ∈ (KY : Set Y)} := by ext z; simp
  ext v; rw [mem_convexNormalCone_prodLp_iff, Set.mem_add]; constructor
  · rintro ⟨hv₁, hv₂⟩
    refine ⟨WithLp.toLp 2 (v.fst, (0 : Y)), ?_, WithLp.toLp 2 ((0 : X), v.snd), ?_, ?_⟩
    · rw [hC₁, VariationalAnalysis.convexNormalCone_prodLp,
        VariationalAnalysis.convexNormalCone_univ]; exact ⟨hv₁, rfl⟩
    · rw [hC₂, VariationalAnalysis.convexNormalCone_prodLp,
        VariationalAnalysis.convexNormalCone_univ]; exact ⟨rfl, hv₂⟩
    · apply (WithLp.equiv 2 (X × Y)).injective; ext <;> simp
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [hC₁, VariationalAnalysis.convexNormalCone_prodLp,
      VariationalAnalysis.convexNormalCone_univ, Set.mem_singleton_iff] at hu₁
    rw [hC₂, VariationalAnalysis.convexNormalCone_prodLp,
      VariationalAnalysis.convexNormalCone_univ, Set.mem_singleton_iff] at hu₂
    exact ⟨by simpa [hu₂.1] using hu₁.1, by simpa [hu₁.2] using hu₂.2⟩
end RelativeInteriorAndCylinders

section KKTEquivalence
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Normal-cone KKT multiplier condition matching the componentwise normal-cone KKT system
`0 ∈ (∇_x Ψ + γ₁ ∇ φ₁, ∇_y Ψ + γ₂ ∇ φ₂) + N_{KX}(x) × N_{KY}(y)` on feasible `(x, y)`. -/
def HasKKTNormalMultipliers (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) (γ₁ γ₂ : ℝ) : Prop :=
  IsModelFeasible KX KY φ₁ φ₂ x y ∧
    -(gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x) ∈
      VariationalAnalysis.convexNormalCone (KX : Set X) x ∧
    -(gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y) ∈
      VariationalAnalysis.convexNormalCone (KY : Set Y) y
theorem hasKKTNormalMultipliers_def (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) (γ₁ γ₂ : ℝ) :
    HasKKTNormalMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ =
      (IsModelFeasible KX KY φ₁ φ₂ x y ∧
        -(gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x) ∈
          VariationalAnalysis.convexNormalCone (KX : Set X) x ∧
        -(gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y) ∈
          VariationalAnalysis.convexNormalCone (KY : Set Y) y) := rfl
@[simp, grind =] theorem hasKKTNormalMultipliers_iff {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y} {γ₁ γ₂ : ℝ} :
    HasKKTNormalMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ ↔
      IsModelFeasible KX KY φ₁ φ₂ x y ∧
        -(gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x) ∈
          VariationalAnalysis.convexNormalCone (KX : Set X) x ∧
        -(gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y) ∈
          VariationalAnalysis.convexNormalCone (KY : Set Y) y := Iff.rfl

/-- Componentwise normal-cone KKT stationarity predicate for the conic-equality optimization
model. -/
def IsKKTStationaryPoint (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) : Prop :=
  ∃ γ₁ γ₂ : ℝ, HasKKTNormalMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂
theorem isKKTStationaryPoint_def (KX : ProperCone ℝ X) (KY : ProperCone ℝ Y)
    (Ψ : X → Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (x : X) (y : Y) :
    IsKKTStationaryPoint KX KY Ψ φ₁ φ₂ x y =
      ∃ γ₁ γ₂ : ℝ, HasKKTNormalMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ := rfl
@[simp, grind =] theorem isKKTStationaryPoint_iff {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y} :
    IsKKTStationaryPoint KX KY Ψ φ₁ φ₂ x y ↔
      ∃ γ₁ γ₂ : ℝ, HasKKTNormalMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ := Iff.rfl

/-- Multiplier-level equivalence between conic complementarity stationarity
(`HasStationaryMultipliers`) and normal-cone KKT stationarity (`HasKKTNormalMultipliers`). -/
theorem hasStationaryMultipliers_iff_hasKKTNormalMultipliers
    {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y} {γ₁ γ₂ : ℝ} :
    HasStationaryMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ ↔
      HasKKTNormalMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ := by
  rw [hasStationaryMultipliers_iff, hasKKTNormalMultipliers_iff, isModelFeasible_iff,
    neg_mem_convexNormalCone_properCone_iff, neg_mem_convexNormalCone_properCone_iff]; tauto

/-- Equivalence between conic complementarity stationarity (`IsStationaryPoint`) and normal-cone
KKT stationarity (`IsKKTStationaryPoint`). -/
theorem isStationaryPoint_iff_isKKTStationaryPoint
    {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y}
    {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {x : X} {y : Y} :
    IsStationaryPoint KX KY Ψ φ₁ φ₂ x y ↔ IsKKTStationaryPoint KX KY Ψ φ₁ φ₂ x y :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ hasStationaryMultipliers_iff_hasKKTNormalMultipliers

private lemma gradient_prodLp_lagrangian {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ}
    {x : X} {y : Y} (γ₁ γ₂ : ℝ)
    (hΨ : DifferentiableAt ℝ (fun q : X × Y ↦ Ψ q.1 q.2) (x, y))
    (hφ₁ : DifferentiableAt ℝ φ₁ x) (hφ₂ : DifferentiableAt ℝ φ₂ y) :
    gradient (fun z : WithLp 2 (X × Y) ↦ Ψ z.fst z.snd + γ₁ * φ₁ z.fst + γ₂ * φ₂ z.snd)
        (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x,
        gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y) := by
  let LΨ : X × Y →L[ℝ] ℝ := fderiv ℝ (fun q : X × Y ↦ Ψ q.1 q.2) (x, y)
  have hfΨ : HasFDerivAt (fun q : X × Y ↦ Ψ q.1 q.2) LΨ (x, y) := hΨ.hasFDerivAt
  have hinl : HasFDerivAt (fun x' : X ↦ (x', y)) (ContinuousLinearMap.inl ℝ X Y) x := by
    simpa using (ContinuousLinearMap.inl ℝ X Y).hasFDerivAt.add_const ((0 : X), y)
  have hinr : HasFDerivAt (fun y' : Y ↦ (x, y')) (ContinuousLinearMap.inr ℝ X Y) y := by
    simpa using (ContinuousLinearMap.inr ℝ X Y).hasFDerivAt.const_add (x, (0 : Y))
  have hΨx : HasFDerivAt (fun x' : X ↦ Ψ x' y) (LΨ.comp (.inl ℝ X Y)) x :=
    HasFDerivAt.comp (g := fun q : X × Y ↦ Ψ q.1 q.2) (f := fun x' : X ↦ (x', y)) x hfΨ hinl
  have hΨy : HasFDerivAt (fun y' : Y ↦ Ψ x y') (LΨ.comp (.inr ℝ X Y)) y :=
    HasFDerivAt.comp (g := fun q : X × Y ↦ Ψ q.1 q.2) (f := fun y' : Y ↦ (x, y')) y hfΨ hinr
  let e : WithLp 2 (X × Y) ≃L[ℝ] X × Y := WithLp.prodContinuousLinearEquiv 2 ℝ X Y
  let p : WithLp 2 (X × Y) := WithLp.toLp 2 (x, y)
  have hpΨ := HasFDerivAt.comp (g := fun q : X × Y ↦ Ψ q.1 q.2) (f := ⇑e) p hfΨ e.hasFDerivAt
  have hpφ₁ : HasFDerivAt (fun z : WithLp 2 (X × Y) ↦ γ₁ * φ₁ z.fst)
      (γ₁ • ((fderiv ℝ φ₁ x).comp (WithLp.fstL 2 ℝ X Y))) p := by
    simpa [mul_comm] using (hφ₁.hasFDerivAt.comp p (WithLp.fstL 2 ℝ X Y).hasFDerivAt).const_mul γ₁
  have hpφ₂ : HasFDerivAt (fun z : WithLp 2 (X × Y) ↦ γ₂ * φ₂ z.snd)
      (γ₂ • ((fderiv ℝ φ₂ y).comp (WithLp.sndL 2 ℝ X Y))) p := by
    simpa [mul_comm] using (hφ₂.hasFDerivAt.comp p (WithLp.sndL 2 ℝ X Y).hasFDerivAt).const_mul γ₂
  have hderiv_eq :
      InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))
        (WithLp.toLp 2 (gradient (fun x' ↦ Ψ x' y) x + γ₁ • gradient φ₁ x,
          gradient (fun y' ↦ Ψ x y') y + γ₂ • gradient φ₂ y)) =
      LΨ.comp e.toContinuousLinearMap + γ₁ • ((fderiv ℝ φ₁ x).comp (WithLp.fstL 2 ℝ X Y)) +
        γ₂ • ((fderiv ℝ φ₂ y).comp (WithLp.sndL 2 ℝ X Y)) := by
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, inner_add_left,
      real_inner_smul_left, inner_gradient_left, hΨx.fderiv, hΨy.fderiv, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    change LΨ (w.fst, 0) + γ₁ * fderiv ℝ φ₁ x w.fst +
        (LΨ (0, w.snd) + γ₂ * fderiv ℝ φ₂ y w.snd) =
      LΨ (w.fst, w.snd) + γ₁ * fderiv ℝ φ₁ x w.fst + γ₂ * fderiv ℝ φ₂ y w.snd
    have hw : (w.fst, (0 : Y)) + ((0 : X), w.snd) = (w.fst, w.snd) := by ext <;> simp
    have hlin : LΨ (w.fst, 0) + LΨ (0, w.snd) = LΨ (w.fst, w.snd) := by rw [← map_add, hw]
    linarith
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, hderiv_eq]; exact (hpΨ.add hpφ₁).add hpφ₂

/-- Equivalence between complementarity stationarity (`IsStationaryPoint`) and the product-space
Clarke normal-cone KKT system on `KX.prodLp KY ⊆ WithLp 2 (X × Y)` whenever `Ψ`, `φ₁`, and `φ₂`
are differentiable over `modelFeasibleSet KX KY φ₁ φ₂`. -/
theorem isStationaryPoint_iff_clarkeNormalCone_prodLp
    {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y} {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ}
    (hΨ : ∀ p ∈ modelFeasibleSet KX KY φ₁ φ₂, DifferentiableAt ℝ (fun q : X × Y ↦ Ψ q.1 q.2) p)
    (hφ₁ : ∀ p ∈ modelFeasibleSet KX KY φ₁ φ₂, DifferentiableAt ℝ φ₁ p.1)
    (hφ₂ : ∀ p ∈ modelFeasibleSet KX KY φ₁ φ₂, DifferentiableAt ℝ φ₂ p.2) {x : X} {y : Y} :
    IsStationaryPoint KX KY Ψ φ₁ φ₂ x y ↔
      IsModelFeasible KX KY φ₁ φ₂ x y ∧
        ∃ γ₁ γ₂ : ℝ,
          -gradient (fun z : WithLp 2 (X × Y) ↦ Ψ z.fst z.snd + γ₁ * φ₁ z.fst + γ₂ * φ₂ z.snd)
              (WithLp.toLp 2 (x, y)) ∈
            VariationalAnalysis.clarkeNormalCone
              (KX.prodLp KY : Set (WithLp 2 (X × Y))) (WithLp.toLp 2 (x, y)) := by
  rw [isStationaryPoint_iff_isKKTStationaryPoint, isKKTStationaryPoint_iff]; constructor
  · rintro ⟨γ₁, γ₂, hfeas, hnx, hny⟩
    have hp : WithLp.toLp 2 (x, y) ∈ KX.prodLp KY := ⟨hfeas.1, hfeas.2.2.1⟩
    refine ⟨hfeas, γ₁, γ₂, ?_⟩
    rw [VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone (KX.prodLp KY).convex hp,
      gradient_prodLp_lagrangian γ₁ γ₂ (hΨ (x, y) hfeas) (hφ₁ (x, y) hfeas) (hφ₂ (x, y) hfeas),
      mem_convexNormalCone_prodLp_iff]
    exact ⟨hnx, hny⟩
  · rintro ⟨hfeas, γ₁, γ₂, hcl⟩
    have hp : WithLp.toLp 2 (x, y) ∈ KX.prodLp KY := ⟨hfeas.1, hfeas.2.2.1⟩
    rw [VariationalAnalysis.clarkeNormalCone_eq_convexNormalCone (KX.prodLp KY).convex hp,
      gradient_prodLp_lagrangian γ₁ γ₂ (hΨ (x, y) hfeas) (hφ₁ (x, y) hfeas) (hφ₂ (x, y) hfeas),
      mem_convexNormalCone_prodLp_iff] at hcl
    exact ⟨γ₁, γ₂, hfeas, hcl.1, hcl.2⟩

/-- First-order Clarke Lagrangian optimality: if `(x, y)` is feasible, strictly differentiable in
`Ψ`, `φ₁`, `φ₂`, and locally minimizes the equality-multiplier Lagrangian
`z ↦ Ψ z.fst z.snd + γ₁ * φ₁ z.fst + γ₂ * φ₂ z.snd` over `KX.prodLp KY`, then `(x, y)` satisfies
`HasStationaryMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂`. -/
theorem hasStationaryMultipliers_of_isLocalMinOn_lagrangian
    {KX : ProperCone ℝ X} {KY : ProperCone ℝ Y} {Ψ : X → Y → ℝ} {φ₁ : X → ℝ} {φ₂ : Y → ℝ}
    {x : X} {y : Y} {γ₁ γ₂ : ℝ} (hfeas : IsModelFeasible KX KY φ₁ φ₂ x y)
    {LΨ : X × Y →L[ℝ] ℝ} {L₁ : X →L[ℝ] ℝ} {L₂ : Y →L[ℝ] ℝ}
    (hΨ : HasStrictFDerivAt (fun q : X × Y ↦ Ψ q.1 q.2) LΨ (x, y))
    (hφ₁ : HasStrictFDerivAt φ₁ L₁ x) (hφ₂ : HasStrictFDerivAt φ₂ L₂ y)
    (hmin : IsLocalMinOn
      (fun z : WithLp 2 (X × Y) ↦ Ψ z.fst z.snd + γ₁ * φ₁ z.fst + γ₂ * φ₂ z.snd)
      (KX.prodLp KY : Set (WithLp 2 (X × Y))) (WithLp.toLp 2 (x, y))) :
    HasStationaryMultipliers KX KY Ψ φ₁ φ₂ x y γ₁ γ₂ := by
  let p : WithLp 2 (X × Y) := WithLp.toLp 2 (x, y)
  let f : WithLp 2 (X × Y) → ℝ := fun z ↦ Ψ z.fst z.snd + γ₁ * φ₁ z.fst + γ₂ * φ₂ z.snd
  let e : WithLp 2 (X × Y) ≃L[ℝ] X × Y := WithLp.prodContinuousLinearEquiv 2 ℝ X Y
  have hf_strict : HasStrictFDerivAt f
      (LΨ.comp e.toContinuousLinearMap + γ₁ • (L₁.comp (WithLp.fstL 2 ℝ X Y)) +
        γ₂ • (L₂.comp (WithLp.sndL 2 ℝ X Y))) p := by
    have h₁ := HasStrictFDerivAt.comp (g := fun q : X × Y ↦ Ψ q.1 q.2) (f := ⇑e) p hΨ
      e.hasStrictFDerivAt
    have h₂ : HasStrictFDerivAt (fun z : WithLp 2 (X × Y) ↦ γ₁ * φ₁ z.fst)
        (γ₁ • (L₁.comp (WithLp.fstL 2 ℝ X Y))) p := by
      simpa [mul_comm] using (hφ₁.comp p (WithLp.fstL 2 ℝ X Y).hasStrictFDerivAt).const_mul γ₁
    have h₃ : HasStrictFDerivAt (fun z : WithLp 2 (X × Y) ↦ γ₂ * φ₂ z.snd)
        (γ₂ • (L₂.comp (WithLp.sndL 2 ℝ X Y))) p := by
      simpa [mul_comm] using (hφ₂.comp p (WithLp.sndL 2 ℝ X Y).hasStrictFDerivAt).const_mul γ₂
    exact (h₁.add h₂).add h₃
  let g : WithLp 2 (X × Y) := gradient f p
  have hg_fderiv : innerSL ℝ g = fderiv ℝ f p := by
    ext w; exact inner_gradient_left (𝕜 := ℝ) (f := f) (x := p) (y := w)
  have hf_strict_g : HasStrictFDerivAt f (innerSL ℝ g) p := by
    rwa [hg_fderiv, hf_strict.hasFDerivAt.fderiv]
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f p := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf_strict_g.isLittleO.bound zero_lt_one)
    refine ⟨‖innerSL ℝ g‖ + 1, by positivity, Metric.ball p r, Metric.ball_mem_nhds p hr,
      fun u hu v hv ↦ ?_⟩
    have hmem : (u, v) ∈ Metric.ball (p, p) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hu) (Metric.mem_ball.mp hv)
    have hbd : |f u - f v - (innerSL ℝ g) (u - v)| ≤ ‖u - v‖ := by
      simpa [one_mul, Real.norm_eq_abs] using hball hmem
    have h1 := abs_add_le (f u - f v - (innerSL ℝ g) (u - v)) ((innerSL ℝ g) (u - v))
    have h2 : |(innerSL ℝ g) (u - v)| ≤ ‖innerSL ℝ g‖ * ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using (innerSL ℝ g).le_opNorm (u - v)
    rw [sub_add_cancel] at h1; linarith
  have hp_mem : p ∈ (KX.prodLp KY : Set (WithLp 2 (X × Y))) := ⟨hfeas.1, hfeas.2.2.1⟩
  have h0 := VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn
    (KX.prodLp KY).convex hp_mem hlip hmin
  rw [hf_strict_g.clarkeGradSubdiff_eq_singleton] at h0
  obtain ⟨_, rfl, v, hv, hsum⟩ := Set.mem_add.mp h0
  have hng : -g ∈ VariationalAnalysis.convexNormalCone (KX.prodLp KY : Set (WithLp 2 (X × Y))) p :=
    (eq_neg_of_add_eq_zero_right hsum) ▸ hv
  change -gradient f p ∈ _ at hng
  rw [gradient_prodLp_lagrangian γ₁ γ₂ hΨ.differentiableAt hφ₁.differentiableAt
      hφ₂.differentiableAt, mem_convexNormalCone_prodLp_iff] at hng
  exact hasStationaryMultipliers_iff_hasKKTNormalMultipliers.mpr ⟨hfeas, hng.1, hng.2⟩
end KKTEquivalence

/-! ### Norm and inner-product gradients, Lagrange multipliers, and critical-pair equivalence
(`Corollary 1` and `(7) ↔ (4)`) -/

section MaximalStationarity
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- For fixed `y : V`, `x' ↦ ⟪x', y⟫_ℝ` has Fréchet gradient `y` at every `x : V`. -/
theorem hasGradientAt_inner_left (y x : V) : HasGradientAt (fun x' : V ↦ ⟪x', y⟫_ℝ) y x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun x' : V ↦ ⟪x', y⟫_ℝ) = ⇑(InnerProductSpace.toDual ℝ V y) := by
    ext x'; simp [real_inner_comm]
  rw [heq]; exact (InnerProductSpace.toDual ℝ V y).hasFDerivAt

/-- Gradient formula `gradient (fun x' ↦ ⟪x', y⟫_ℝ) x = y`. -/
theorem gradient_inner_left (y x : V) : gradient (fun x' : V ↦ ⟪x', y⟫_ℝ) x = y :=
  (hasGradientAt_inner_left y x).gradient

/-- For fixed `x : V`, `y' ↦ ⟪x, y'⟫_ℝ` has Fréchet gradient `x` at every `y : V`. -/
theorem hasGradientAt_inner_right (x y : V) : HasGradientAt (fun y' : V ↦ ⟪x, y'⟫_ℝ) x y :=
  (InnerProductSpace.toDual ℝ V x).hasFDerivAt

/-- Gradient formula `gradient (fun y' ↦ ⟪x, y'⟫_ℝ) y = x`. -/
theorem gradient_inner_right (x y : V) : gradient (fun y' : V ↦ ⟪x, y'⟫_ℝ) y = x :=
  (hasGradientAt_inner_right x y).gradient

/-- At every nonzero `x : V`, the Euclidean norm `z ↦ ‖z‖` has Fréchet gradient `‖x‖⁻¹ • x`. -/
theorem hasGradientAt_norm {x : V} (hx : x ≠ 0) :
    HasGradientAt (fun z : V ↦ ‖z‖) (‖x‖⁻¹ • x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hpos.ne')
  have hfn : (fun z : V ↦ Real.sqrt (‖z‖ ^ 2)) = fun z : V ↦ ‖z‖ := by
    ext z; exact Real.sqrt_sq (norm_nonneg z)
  rw [hfn, Real.sqrt_sq hpos.le] at hsqrt
  have hderiv_eq : InnerProductSpace.toDual ℝ V (‖x‖⁻¹ • x) =
      (1 / (2 * ‖x‖)) • (2 • innerSL ℝ x) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, two_smul, add_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hpos.ne']; ring
  rw [hasGradientAt_iff_hasFDerivAt, hderiv_eq]; exact hsqrt

/-- At every nonzero `x : V`, `z ↦ ‖z‖ - 1` has Fréchet gradient `‖x‖⁻¹ • x`. -/
theorem hasGradientAt_norm_sub_one {x : V} (hx : x ≠ 0) :
    HasGradientAt (fun z : V ↦ ‖z‖ - 1) (‖x‖⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]; simpa using (hasGradientAt_norm hx).hasFDerivAt.sub_const 1

/-- Gradient formula `gradient (fun z ↦ ‖z‖ - 1) x = ‖x‖⁻¹ • x` at every nonzero `x : V`. -/
theorem gradient_norm_sub_one {x : V} (hx : x ≠ 0) :
    gradient (fun z : V ↦ ‖z‖ - 1) x = ‖x‖⁻¹ • x := (hasGradientAt_norm_sub_one hx).gradient

/-- At every unit vector `‖x‖ = 1`, `gradient (fun z ↦ ‖z‖ - 1) x = x`. -/
theorem gradient_norm_sub_one_of_norm_eq_one {x : V} (hx : ‖x‖ = 1) :
    gradient (fun z : V ↦ ‖z‖ - 1) x = x := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  rw [gradient_norm_sub_one hx0, hx, inv_one, one_smul]

/-- For the maximal-angle cosine model (`Ψ(x, y) = ⟪x, y⟫_ℝ`, `φ₁(x) = ‖x‖ - 1`,
`φ₂(y) = ‖y‖ - 1`), any stationary multipliers `γ₁, γ₂` at `(x, y)` satisfy
`γ₁ = -⟪x, y⟫_ℝ` and `γ₂ = -⟪x, y⟫_ℝ`. -/
theorem stationaryMultipliers_maximal_eq {P Q : ProperCone ℝ V} {x y : V} {γ₁ γ₂ : ℝ}
    (h : HasStationaryMultipliers P Q (fun x' y' ↦ ⟪x', y'⟫_ℝ)
      (fun z ↦ ‖z‖ - 1) (fun z ↦ ‖z‖ - 1) x y γ₁ γ₂) :
    γ₁ = -⟪x, y⟫_ℝ ∧ γ₂ = -⟪x, y⟫_ℝ := by
  rcases h with ⟨_, _, horth_x, _, _, horth_y, hφ₁, hφ₂⟩
  have hnx : ‖x‖ = 1 := sub_eq_zero.mp hφ₁; have hny : ‖y‖ = 1 := sub_eq_zero.mp hφ₂
  rw [gradient_inner_left, gradient_norm_sub_one_of_norm_eq_one hnx, inner_add_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hnx, one_pow, mul_one] at horth_x
  rw [gradient_inner_right, gradient_norm_sub_one_of_norm_eq_one hny, inner_add_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hny, one_pow, mul_one,
    real_inner_comm x y] at horth_y
  exact ⟨by linarith, by linarith⟩

/-- Multiplier-level characterization of stationarity for the maximal-angle cosine model:
`HasStationaryMultipliers` holds at `(u, v)` with `(γ₁, γ₂)` if and only if `IsCriticalPair P Q u v`
and `γ₁ = γ₂ = -⟪u, v⟫_ℝ`. -/
theorem hasStationaryMultipliers_maximal_iff {P Q : ProperCone ℝ V} {u v : V} {γ₁ γ₂ : ℝ} :
    HasStationaryMultipliers P Q (fun x y ↦ ⟪x, y⟫_ℝ)
        (fun x ↦ ‖x‖ - 1) (fun y ↦ ‖y‖ - 1) u v γ₁ γ₂ ↔
      IsCriticalPair P Q u v ∧ γ₁ = -⟪u, v⟫_ℝ ∧ γ₂ = -⟪u, v⟫_ℝ := by
  constructor
  · intro h; obtain ⟨rfl, rfl⟩ := stationaryMultipliers_maximal_eq h
    rcases h with ⟨hu, hdP, _, hv, hdQ, _, hφ₁, hφ₂⟩
    have hnu : ‖u‖ = 1 := sub_eq_zero.mp hφ₁; have hnv : ‖v‖ = 1 := sub_eq_zero.mp hφ₂
    rw [gradient_inner_left, gradient_norm_sub_one_of_norm_eq_one hnu, neg_smul,
      ← sub_eq_add_neg] at hdP
    rw [gradient_inner_right, gradient_norm_sub_one_of_norm_eq_one hnv, neg_smul,
      ← sub_eq_add_neg] at hdQ
    exact ⟨⟨hu, hnu, hv, hnv, hdP, hdQ⟩, rfl, rfl⟩
  · rintro ⟨hcrit, rfl, rfl⟩
    rcases hcrit with ⟨hu, hnu, hv, hnv, hdP, hdQ⟩
    have hcrit' : IsCriticalPair P Q u v := ⟨hu, hnu, hv, hnv, hdP, hdQ⟩
    refine ⟨hu, ?_, ?_, hv, ?_, ?_, sub_eq_zero.mpr hnu, sub_eq_zero.mpr hnv⟩
    · rwa [gradient_inner_left, gradient_norm_sub_one_of_norm_eq_one hnu, neg_smul,
        ← sub_eq_add_neg]
    · rw [gradient_inner_left, gradient_norm_sub_one_of_norm_eq_one hnu, neg_smul,
        ← sub_eq_add_neg]; exact hcrit'.inner_sub_smul_left
    · rwa [gradient_inner_right, gradient_norm_sub_one_of_norm_eq_one hnv, neg_smul,
        ← sub_eq_add_neg]
    · rw [gradient_inner_right, gradient_norm_sub_one_of_norm_eq_one hnv, neg_smul,
        ← sub_eq_add_neg]; exact hcrit'.inner_sub_smul_right

/-- Equivalence between complementarity stationarity of the maximal-angle cosine model and critical
pairs of `(P, Q)`. -/
theorem isStationaryPoint_maximal_iff_isCriticalPair {P Q : ProperCone ℝ V} {u v : V} :
    IsStationaryPoint P Q (fun x y ↦ ⟪x, y⟫_ℝ) (fun x ↦ ‖x‖ - 1) (fun y ↦ ‖y‖ - 1) u v ↔
      IsCriticalPair P Q u v := by
  rw [isStationaryPoint_iff]; simp_rw [hasStationaryMultipliers_maximal_iff]
  exact ⟨fun ⟨_, _, h, _, _⟩ ↦ h, fun h ↦ ⟨-⟪u, v⟫_ℝ, -⟪u, v⟫_ℝ, h, rfl, rfl⟩⟩
end MaximalStationarity

/-! ### Non-degenerate planar orthant sanity witnesses in `ℝ²` -/

section PlanarSanityWitness
/-- The planar nonnegative orthant `ProperCone.nonnegOrthant (Fin 2)` in `ℝ²` is a nontrivial
proper cone (`IsNontrivialCone`). -/
theorem isNontrivialCone_nonnegOrthant_fin2 :
    IsNontrivialCone (ProperCone.nonnegOrthant (Fin 2)) := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
        ProperCone.nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> simp
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hmem; norm_num at h0
  · have hmem : (!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
        (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin 2))) := trivial
    rw [← htop, ProperCone.mem_nonnegOrthant_iff] at hmem
    have h0 := hmem 0; norm_num at h0

/-- The standard basis pair `(!₂[1, 0], !₂[0, 1])` is an antipodal pair of the planar nonnegative
orthant `ProperCone.nonnegOrthant (Fin 2)` with itself. -/
theorem isAntipodalPair_nonnegOrthant_fin2 :
    IsAntipodalPair (ProperCone.nonnegOrthant (Fin 2)) (ProperCone.nonnegOrthant (Fin 2))
      (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) (!₂[(0 : ℝ), 1]) := by
  have he₁_mem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      ProperCone.nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> simp
  have he₂_mem : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
      ProperCone.nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> simp
  have he₁_norm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have he₂_norm : ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  refine ⟨mem_unitSliceProd_iff.mpr ⟨mem_unitSlice_iff.mpr ⟨he₁_mem, he₁_norm⟩,
    mem_unitSlice_iff.mpr ⟨he₂_mem, he₂_norm⟩⟩, fun p hp ↦ ?_⟩
  change ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[(0 : ℝ), 1]⟫_ℝ ≤ ⟪p.1, p.2⟫_ℝ
  have horth : ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[(0 : ℝ), 1]⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  rw [horth]
  exact ((ProperCone.isSelfDual_nonnegOrthant (Fin 2)).mem_iff_forall_inner_nonneg.mp
    (mem_unitSlice_iff.mp hp.1).1) p.2 (mem_unitSlice_iff.mp hp.2).1

/-- The maximal angle of the planar nonnegative orthant `ProperCone.nonnegOrthant (Fin 2)` with
itself equals `Real.pi / 2`. -/
theorem maxAngle_nonnegOrthant_fin2 :
    maxAngle (ProperCone.nonnegOrthant (Fin 2)) (ProperCone.nonnegOrthant (Fin 2)) =
      Real.pi / 2 := by
  rw [← isAntipodalPair_nonnegOrthant_fin2.arccos_inner_eq_maxAngle]
  have horth : ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[(0 : ℝ), 1]⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  rw [horth, Real.arccos_zero]

/-- Both `0` (attained at `(!₂[1, 0], !₂[1, 0])`) and `Real.pi / 2` (attained at
`(!₂[1, 0], !₂[0, 1])`) are critical angles of `ProperCone.nonnegOrthant (Fin 2)` with itself,
and `(!₂[1, 0], !₂[0, 1])` is a stationary point of the maximal-angle model with multipliers
`γ₁ = γ₂ = 0`. -/
theorem criticalAngle_and_stationary_nonnegOrthant_fin2 :
    IsCriticalAngle (ProperCone.nonnegOrthant (Fin 2)) (ProperCone.nonnegOrthant (Fin 2)) 0 ∧
      IsCriticalAngle (ProperCone.nonnegOrthant (Fin 2)) (ProperCone.nonnegOrthant (Fin 2))
        (Real.pi / 2) ∧
      HasStationaryMultipliers (ProperCone.nonnegOrthant (Fin 2))
        (ProperCone.nonnegOrthant (Fin 2)) (fun x y ↦ ⟪x, y⟫_ℝ)
        (fun x ↦ ‖x‖ - 1) (fun y ↦ ‖y‖ - 1)
        (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) (!₂[(0 : ℝ), 1]) 0 0 := by
  have he₁_mem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      ProperCone.nonnegOrthant (Fin 2) := fun i ↦ by fin_cases i <;> simp
  have he₁_norm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  have he₁_self : ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[(1 : ℝ), 0]⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have horth : ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[(0 : ℝ), 1]⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hcrit0 : IsCriticalPair (ProperCone.nonnegOrthant (Fin 2))
      (ProperCone.nonnegOrthant (Fin 2)) (!₂[(1 : ℝ), 0]) (!₂[(1 : ℝ), 0]) := by
    refine ⟨he₁_mem, he₁_norm, he₁_mem, he₁_norm, ?_, ?_⟩ <;>
      rw [he₁_self, one_smul, sub_self] <;> exact (ProperCone.innerDual _).zero_mem
  refine ⟨⟨!₂[1, 0], !₂[1, 0], hcrit0, by rw [he₁_self, Real.arccos_one]⟩,
    maxAngle_nonnegOrthant_fin2 ▸ isCriticalAngle_maxAngle
      isNontrivialCone_nonnegOrthant_fin2.ne_bot isNontrivialCone_nonnegOrthant_fin2.ne_bot,
    hasStationaryMultipliers_maximal_iff.mpr
      ⟨isAntipodalPair_nonnegOrthant_fin2.isCriticalPair, by simp [horth], by simp [horth]⟩⟩
end PlanarSanityWitness

end Papers.arxiv_2310_00081
