module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Deconinck, Karel Dekimpe,
   "Nielsen numbers of affine n-valued maps on nilmanifolds", arXiv:2304.04438,
   https://arxiv.org/abs/2304.04438. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.MalcevRigidity
public import Mathlib.LinearAlgebra.Matrix.Defs

import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Geometry.Lie.Exponential.LocalInverse

/-!
# Nilpotent Groups, Mal'cev Completions, Nilmanifolds, and Theorem 3.1

Formalizes Section 3 (`main.tex`, lines 206–313) of Charlotte
Deconinck and Karel Dekimpe, *Nielsen numbers of affine $n$-valued maps on nilmanifolds*
(`arXiv:2304.04438v1`):

1. Lower central series $\gamma_i(N)$ and nilpotency class $c$.
2. Mal'cev completion existence (`nilmanifold_completion_existence`, `HallCompletion`) and
   uniqueness (`malcevCompletion_unique`), morphism extension, nilmanifolds $N \backslash G$,
   covering/ANR properties, and the $\exp/\log$ diagram.
3. Subgroup isolators $\sqrt[K]{H}$, lower central isolators $N_i$, isolator-compatible Mal'cev
   bases, **Theorem 3.1**, and the polynomial Lie group structure on $\mathbb{R}^{\sum k_i}$.
   (See `NilmanifoldFiltration.lean` for the Lie algebra filtration $\gamma_i(\mathfrak{g})$,
   block matrices $M_i$, and **Theorem 3.2**.)
-/

public section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace Papers.arxiv_2304_04438

/-! ### 1. Lower Central Series and Nilpotency Class -/

section LowerCentralSeries

/-- The $i$-th term $\gamma_i(G)$ of the lower central series ($\gamma_1(G) = G$,
$\gamma_{i+1}(G) = [G, \gamma_i(G)]$). -/
@[expose] def lcsGroup (G : Type*) [Group G] : ℕ → Subgroup G := Group.lowerCentralFiltration G

instance instNormalLcsGroup (G : Type*) [Group G] (i : ℕ) : (lcsGroup G i).Normal :=
  Group.instNormalLowerCentralFiltration i

@[simp] theorem lcsGroup_zero (G : Type*) [Group G] : lcsGroup G 0 = ⊤ :=
  Group.lowerCentralFiltration_zero

@[simp] theorem lcsGroup_one (G : Type*) [Group G] : lcsGroup G 1 = ⊤ :=
  Group.lowerCentralFiltration_one

theorem lcsGroup_succ_of_pos (G : Type*) [Group G] {i : ℕ} (hi : 1 ≤ i) :
    lcsGroup G (i + 1) = ⁅(⊤ : Subgroup G), lcsGroup G i⁆ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  change Group.lowerCentralFiltration G (k + 1 + 1) =
    ⁅(⊤ : Subgroup G), Group.lowerCentralFiltration G (k + 1)⁆
  rw [Group.lowerCentralFiltration_succ, Group.lowerCentralFiltration_succ,
    Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]

theorem lcsGroup_antitone (G : Type*) [Group G] : Antitone (lcsGroup G) :=
  Group.antitone_lowerCentralFiltration

theorem map_lcsGroup_le {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ →* G₂) (i : ℕ) :
    (lcsGroup G₁ i).map φ ≤ lcsGroup G₂ i := by
  rcases i with _ | i
  · simp
  · change (Group.lowerCentralFiltration G₁ (i + 1)).map φ ≤ Group.lowerCentralFiltration G₂ (i + 1)
    rw [Group.lowerCentralFiltration_succ, Group.lowerCentralFiltration_succ,
      Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono i le_top

/-- `HasNilpotencyClass N c` means `c ≥ 1` is minimal with $\gamma_{c+1}(N) = 1$. -/
@[expose] def HasNilpotencyClass (N : Type*) [Group N] (c : ℕ) : Prop :=
  1 ≤ c ∧ lcsGroup N (c + 1) = ⊥ ∧ ∀ k : ℕ, 1 ≤ k → lcsGroup N (k + 1) = ⊥ → c ≤ k

/-- Positive nilpotency class `max 1 (Group.nilpotencyClass N)` matching the paper's convention. -/
@[expose]
noncomputable def posNilpotencyClass (N : Type*) [Group N] : ℕ := max 1 (Group.nilpotencyClass N)

theorem hasNilpotencyClass_posNilpotencyClass (N : Type*) [Group N] [Group.IsNilpotent N] :
    HasNilpotencyClass N (posNilpotencyClass N) :=
  ⟨le_max_left 1 _,
    by
      rw [lcsGroup, Group.lowerCentralFiltration_succ]
      exact (Group.hasFiltrationDegree_lowerCentralFiltration_iff (posNilpotencyClass N)).mp
        ((Group.hasFiltrationDegree_lowerCentralFiltration_iff_isNilpotent _).mpr
          ⟨inferInstance, le_max_right 1 _⟩),
    fun k hk hbot ↦ max_le hk <|
      ((Group.hasFiltrationDegree_lowerCentralFiltration_iff_isNilpotent k).mp
        ((Group.hasFiltrationDegree_lowerCentralFiltration_iff k).mpr
          (by rwa [lcsGroup, Group.lowerCentralFiltration_succ] at hbot))).2⟩

theorem hasNilpotencyClass_unique {N : Type*} [Group N] {c₁ c₂ : ℕ}
    (h₁ : HasNilpotencyClass N c₁) (h₂ : HasNilpotencyClass N c₂) : c₁ = c₂ :=
  le_antisymm (h₁.2.2 c₂ h₂.1 h₂.2.1) (h₂.2.2 c₁ h₁.1 h₁.2.1)

theorem isNilpotent_of_hasNilpotencyClass {N : Type*} [Group N] {c : ℕ}
    (h : HasNilpotencyClass N c) : Group.IsNilpotent N :=
  ((Group.hasFiltrationDegree_lowerCentralFiltration_iff_isNilpotent c).mp
    ((Group.hasFiltrationDegree_lowerCentralFiltration_iff c).mpr
      (by have hb := h.2.1; rwa [lcsGroup, Group.lowerCentralFiltration_succ] at hb))).1

end LowerCentralSeries

/-! ### 2. Mal'cev Completions, Nilmanifolds, Rigidity, and Exponential/Logarithm -/

section MalcevCompletionsAndNilmanifolds

/-- Left-coset nilmanifold $N \backslash G$. -/
abbrev NilmanifoldSpace {G : Type*} [Group G] (N : Subgroup G) : Type _ := LieGroup.Nilmanifold N

/-- Canonical quotient covering projection $p : G \to N \backslash G$. -/
@[expose] def nilmanifoldProj {G : Type*} [Group G] (N : Subgroup G) : G → NilmanifoldSpace N :=
  LieGroup.Nilmanifold.mk N

theorem nilmanifoldProj_def {G : Type*} [Group G] (N : Subgroup G) :
    nilmanifoldProj N = LieGroup.Nilmanifold.mk N := rfl

theorem nilmanifoldCovering {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [DiscreteTopology N] : IsQuotientCoveringMap (nilmanifoldProj N) N :=
  LieGroup.Nilmanifold.isQuotientCoveringMap_mk N

theorem compact_nilmanifold {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (N : Subgroup G) [N.IsUniformLattice] : CompactSpace (NilmanifoldSpace N) :=
  inferInstance

theorem anr_nilmanifold (d : ℕ) {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] (N : Subgroup G) [DiscreteTopology N] :
    IsAbsoluteNeighborhoodRetractForMetrizable (NilmanifoldSpace N) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  exact LieGroup.Nilmanifold.isAbsoluteNeighborhoodRetractForMetrizable d N

/-- Existence of a Mal'cev completion for every finitely generated torsion-free nilpotent group. -/
theorem nilmanifold_completion_existence (Γ : Type*) [Group Γ] [Group.FG Γ]
    [Group.IsNilpotent Γ] [IsMulTorsionFree Γ] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : T2Space G)
      (_ : SecondCountableTopology G)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (Group.hirschLength Γ))) G)
      (_ : LieGroup (𝓡 (Group.hirschLength Γ)) ∞ G)
      (_ : ConnectedSpace G) (_ : SimplyConnectedSpace G) (_ : Group.IsNilpotent G)
      (N : Subgroup G) (_ : N.IsUniformLattice), Nonempty (Γ ≃* N) :=
  LieGroup.exists_malcevCompletion_of_fg_isNilpotent_isMulTorsionFree Γ

/-- Every uniform lattice in a connected, simply connected nilpotent Lie group is finitely
generated, nilpotent, and torsion-free. -/
theorem uniformLattice_fg_torsionFree (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [T2Space G] [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) [N.IsUniformLattice] :
    Group.FG N ∧ Group.IsNilpotent N ∧ IsMulTorsionFree N :=
  ⟨PaperLib.LieGroup.fg_of_isUniformLattice d G N, inferInstance,
    PaperLib.LieGroup.isMulTorsionFree_of_isUniformLattice d G N⟩

/-- Any finite-index subgroup of a uniform lattice is itself a uniform lattice in `G`. -/
theorem isUniformLattice_of_finiteIndex (d : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (N : Subgroup G) [N.IsUniformLattice] (H : Subgroup N) [H.FiniteIndex] :
    (H.map N.subtype).IsUniformLattice := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have hle : H.map N.subtype ≤ N := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
  have hsub : (H.map N.subtype).subgroupOf N = H := by
    ext ⟨x, hx⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subtype.exists]
    exact ⟨fun ⟨y, hyN, hyH, hyx⟩ ↦ by subst hyx; exact hyH, fun h ↦ ⟨x, hx, h, rfl⟩⟩
  have hrel : (H.map N.subtype).IsFiniteRelIndex N :=
    ⟨by rw [Subgroup.relIndex, hsub]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  exact (Subgroup.isUniformLattice_iff_of_isFiniteRelIndex hle).mpr inferInstance

section MalcevExtension
variable (d₁ d₂ : ℕ) {G₁ G₂ : Type*}
  [Group G₁] [TopologicalSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁] [LieGroup (𝓡 d₁) ∞ G₁]
  [SimplyConnectedSpace G₁] [Group.IsNilpotent G₁]
  [Group G₂] [TopologicalSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂] [LieGroup (𝓡 d₂) ∞ G₂]
  [SimplyConnectedSpace G₂] [Group.IsNilpotent G₂]

/-- Unique smooth Lie-group extension $\tilde{\varphi} : G_1 \to G_2$ of $\varphi : N_1 \to N_2$. -/
noncomputable def malcevExtend (N₁ : Subgroup G₁) [N₁.IsUniformLattice] (N₂ : Subgroup G₂)
    (φ : N₁ →* N₂) : G₁ →* G₂ :=
  Classical.choose
    (PaperLib.LieGroup.existsUnique_malcev_hom_extension d₁ d₂ G₁ G₂ N₁ (N₂.subtype.comp φ))

theorem malcevExtend_contMDiff (N₁ : Subgroup G₁) [N₁.IsUniformLattice] (N₂ : Subgroup G₂)
    (φ : N₁ →* N₂) : ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ (malcevExtend d₁ d₂ N₁ N₂ φ) :=
  (Classical.choose_spec
    (PaperLib.LieGroup.existsUnique_malcev_hom_extension d₁ d₂ G₁ G₂ N₁ (N₂.subtype.comp φ))).1.1

theorem malcevExtend_continuous (N₁ : Subgroup G₁) [N₁.IsUniformLattice] (N₂ : Subgroup G₂)
    (φ : N₁ →* N₂) : Continuous (malcevExtend d₁ d₂ N₁ N₂ φ) :=
  (malcevExtend_contMDiff d₁ d₂ N₁ N₂ φ).continuous

theorem malcevExtend_apply_mem (N₁ : Subgroup G₁) [N₁.IsUniformLattice] (N₂ : Subgroup G₂)
    (φ : N₁ →* N₂) (x : N₁) : malcevExtend d₁ d₂ N₁ N₂ φ x.1 = (φ x).1 :=
  (Classical.choose_spec
    (PaperLib.LieGroup.existsUnique_malcev_hom_extension d₁ d₂ G₁ G₂ N₁ (N₂.subtype.comp φ))).1.2 x

theorem malcevExtend_unique (N₁ : Subgroup G₁) [N₁.IsUniformLattice] (N₂ : Subgroup G₂)
    (φ : N₁ →* N₂) (Ψ : G₁ →* G₂) (hΨ : Continuous Ψ) (hΨ_ext : ∀ x : N₁, Ψ x.1 = (φ x).1) :
    Ψ = malcevExtend d₁ d₂ N₁ N₂ φ :=
  (Classical.choose_spec (PaperLib.LieGroup.existsUnique_malcev_hom_extension d₁ d₂ G₁ G₂ N₁
    (N₂.subtype.comp φ))).2 Ψ hΨ hΨ_ext

theorem malcevExtend_injective_of_injective (N₁ : Subgroup G₁) [N₁.IsUniformLattice]
    (N₂ : Subgroup G₂) [N₂.IsUniformLattice] (φ : N₁ →* N₂) (hinj : Function.Injective φ) :
    Function.Injective (malcevExtend d₁ d₂ N₁ N₂ φ) :=
  PaperLib.LieGroup.injective_malcev_extension_of_injective d₁ d₂ G₁ G₂ N₁ N₂ φ hinj _
    (malcevExtend_continuous d₁ d₂ N₁ N₂ φ) (malcevExtend_apply_mem d₁ d₂ N₁ N₂ φ)

theorem malcevExtend_surjective_of_surjective (N₁ : Subgroup G₁) [N₁.IsUniformLattice]
    (N₂ : Subgroup G₂) [N₂.IsUniformLattice] (φ : N₁ →* N₂) (hsurj : Function.Surjective φ) :
    Function.Surjective (malcevExtend d₁ d₂ N₁ N₂ φ) :=
  PaperLib.LieGroup.surjective_malcev_extension_of_surjective d₁ d₂ G₁ G₂ N₁ N₂ φ hsurj _
    (malcevExtend_continuous d₁ d₂ N₁ N₂ φ) (malcevExtend_apply_mem d₁ d₂ N₁ N₂ φ)

theorem malcevExtend_bijective_of_bijective (N₁ : Subgroup G₁) [N₁.IsUniformLattice]
    (N₂ : Subgroup G₂) [N₂.IsUniformLattice] (φ : N₁ →* N₂) (hbij : Function.Bijective φ) :
    Function.Bijective (malcevExtend d₁ d₂ N₁ N₂ φ) :=
  ⟨malcevExtend_injective_of_injective d₁ d₂ N₁ N₂ φ hbij.1,
    malcevExtend_surjective_of_surjective d₁ d₂ N₁ N₂ φ hbij.2⟩

/-- Uniqueness of Mal'cev completions: $N_1 \simeq_* N_2$ extends uniquely to $G_1 \simeq_* G_2$. -/
theorem malcevCompletion_unique (N₁ : Subgroup G₁) [N₁.IsUniformLattice] (N₂ : Subgroup G₂)
    [N₂.IsUniformLattice] (e : N₁ ≃* N₂) :
    ∃ E : G₁ ≃* G₂,
      (ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ E ∧ ContMDiff (𝓡 d₂) (𝓡 d₁) ∞ E.symm ∧
        ∀ x : N₁, E x.1 = (e x).1) ∧
      ∀ F : G₁ ≃* G₂, Continuous F → (∀ x : N₁, F x.1 = (e x).1) → F = E :=
  PaperLib.LieGroup.existsUnique_malcev_mulEquiv_extension d₁ d₂ G₁ G₂ N₁ N₂ e
end MalcevExtension

section LieLogSection
variable (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]

/-- Global logarithm $\log : G \to \mathfrak{g}$ inverting `lieExp`. -/
noncomputable def lieLog : G → LeftInvariantDerivation (𝓡 d) G :=
  Classical.choose (PaperLib.LieGroup.nilpotent_lieExp_diffeomorph d G).1

theorem contMDiff_lieLog : ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ (lieLog d G) :=
  (Classical.choose_spec (PaperLib.LieGroup.nilpotent_lieExp_diffeomorph d G).1).1

end LieLogSection

@[simp] theorem lieLog_lieExp {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (v : LeftInvariantDerivation (𝓡 d) G) : lieLog d G (lieExp (I := 𝓡 d) v) = v :=
  (Classical.choose_spec (PaperLib.LieGroup.nilpotent_lieExp_diffeomorph d G).1).2.1 v

@[simp] theorem lieExp_lieLog {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (g : G) : lieExp (I := 𝓡 d) (lieLog d G g) = g :=
  (Classical.choose_spec (PaperLib.LieGroup.nilpotent_lieExp_diffeomorph d G).1).2.2 g

theorem lieExp_bijective (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G] :
    Function.Bijective (lieExp (I := 𝓡 d) (G := G)) :=
  ⟨fun x y h ↦ by rw [← lieLog_lieExp x, ← lieLog_lieExp y, h],
    fun g ↦ ⟨lieLog d G g, lieExp_lieLog g⟩⟩

theorem lieLog_comp_hom {d₁ d₂ : ℕ} {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁] [LieGroup (𝓡 d₁) ∞ G₁]
    [SimplyConnectedSpace G₁] [Group.IsNilpotent G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂] [LieGroup (𝓡 d₂) ∞ G₂]
    [SimplyConnectedSpace G₂] [Group.IsNilpotent G₂]
    (φ : G₁ →* G₂) (hφ : Continuous φ) (g : G₁) :
    lieLog d₂ G₂ (φ g) = LieGroup.differentialHom φ hφ (lieLog d₁ G₁ g) :=
  (lieExp_bijective d₂ G₂).1 (by rw [lieExp_lieLog, LieGroup.lieExp_differentialHom, lieExp_lieLog])

theorem lieLog_comp_end {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (φ : G →* G) (hφ : Continuous φ) (g : G) :
    lieLog d G (φ g) = LieGroup.differentialEnd φ hφ (lieLog d G g) :=
  lieLog_comp_hom φ hφ g

end MalcevCompletionsAndNilmanifolds

/-! ### 3. Isolators, Adapted Mal'cev Bases, Theorem 3.1, and Polynomial Lie Groups -/

section IsolatorsAndTheorem31

/-- The isolator $\sqrt[K]{H} = \{x \in K \mid \exists m > 0,\, x^m \in H\}$ of `H ≤ K`. -/
@[expose] def groupIsolator {K : Type*} [Group K] (H : Subgroup K) : Subgroup K := H.isolator

theorem mem_groupIsolator_iff {K : Type*} [Group K] [Group.IsLocallyNilpotent K]
    (H : Subgroup K) (x : K) : x ∈ groupIsolator H ↔ ∃ m : ℕ, 0 < m ∧ x ^ m ∈ H :=
  Subgroup.mem_isolator_iff_exists_pow_mem

/-- The lower central isolator $N_i = \sqrt[N]{\gamma_i(N)}$. -/
@[expose] def lcsIso (N : Type*) [Group N] (i : ℕ) : Subgroup N := groupIsolator (lcsGroup N i)

theorem lcsIso_antitone (N : Type*) [Group N] : Antitone (lcsIso N) :=
  fun _ _ h ↦ Subgroup.isolator_mono (lcsGroup_antitone N h)

theorem lcsGroup_le_lcsIso (N : Type*) [Group N] (i : ℕ) : lcsGroup N i ≤ lcsIso N i :=
  Subgroup.le_isolator (lcsGroup N i)

instance instNormalLcsIso (N : Type*) [Group N] [Group.IsLocallyNilpotent N] (i : ℕ) :
    (lcsIso N i).Normal := by
  have : (lcsGroup N i).Normal := Group.instNormalLowerCentralFiltration i
  exact Subgroup.instNormalIsolatorOfIsLocallyNilpotent (lcsGroup N i)

theorem lcsIso_characteristic (N : Type*) [Group N] [Group.IsLocallyNilpotent N] (i : ℕ) :
    (lcsIso N i).Characteristic := by
  refine Subgroup.characteristic_iff_comap_le.mpr fun e x hx ↦ ?_
  obtain ⟨m, hm, hxm⟩ := (mem_groupIsolator_iff (lcsGroup N i) (e x)).mp hx
  refine (mem_groupIsolator_iff (lcsGroup N i) x).mpr ⟨m, hm, ?_⟩
  have h1 := map_lcsGroup_le e.symm.toMonoidHom i (Subgroup.mem_map_of_mem e.symm.toMonoidHom hxm)
  simpa [map_pow] using h1

theorem lcsIso_eq_comap_periodicTorsion (N : Type*) [Group N] [Group.IsLocallyNilpotent N]
    (i : ℕ) : lcsIso N i = (Group.periodicTorsion (N ⧸ lcsGroup N i)).comap
      (QuotientGroup.mk' (lcsGroup N i)) := by
  have : (lcsGroup N i).Normal := Group.instNormalLowerCentralFiltration i
  exact (Subgroup.comap_periodicTorsion_mk'_eq_isolator (lcsGroup N i)).symm

theorem isMulTorsionFree_quotient_lcsIso (N : Type*) [Group N] [Group.IsLocallyNilpotent N]
    (i : ℕ) : IsMulTorsionFree (N ⧸ lcsIso N i) :=
  QuotientGroup.isMulTorsionFree_iff_powSaturated.mpr (Subgroup.powSaturated_isolator _)

theorem lcsIso_smallest_torsionFree (N : Type*) [Group N] {i : ℕ} {K : Subgroup N}
    [K.Normal] (hH : lcsGroup N i ≤ K) (htf : IsMulTorsionFree (N ⧸ K)) : lcsIso N i ≤ K :=
  Subgroup.isolator_le hH (QuotientGroup.isMulTorsionFree_iff_powSaturated.mp htf)

theorem finite_quotient_lcsGroup_lcsIso (N : Type*) [Group N] [Group.FG N] [Group.IsNilpotent N]
    (i : ℕ) : Finite (↥(lcsIso N i) ⧸ (lcsGroup N i).subgroupOf (lcsIso N i)) := by
  have : Group.IsPolycyclic N := Group.IsPolycyclic.of_fg_isNilpotent
  have hfg : Group.FG ↥(lcsIso N i) := (Group.fg_iff_subgroup_fg (lcsIso N i)).mpr
    (Subgroup.wellFoundedGT_iff_forall_fg.mp inferInstance (lcsIso N i))
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp hfg
  refine Subgroup.finite_quotient_of_closure_eq_top_of_pow_mem hS_fin hS_gen fun s _ ↦ ?_
  obtain ⟨m, hm, hsm⟩ := (mem_groupIsolator_iff (lcsGroup N i) s.1).mp s.2
  exact ⟨m, hm, Subgroup.mem_subgroupOf.mpr (by simpa using hsm)⟩

/-- Bundled strong adapted Mal'cev basis for a uniform lattice $N \le G$. -/
structure AdaptedMalcevData (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) where
  /-- Ordered Lie-algebra basis $(A_1, \dots, A_d)$ of left-invariant derivations of $G$. -/
  basis : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)
  /-- Filtration cutoffs `cut i ≤ d` such that $\gamma_i(\mathfrak{g})$ is spanned by tail vectors
  from index `cut i` onward. -/
  cut : ℕ → ℕ
  cut_le : ∀ i : ℕ, cut i ≤ d
  adapt : ∀ i : ℕ,
    (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule =
      QuotientGroup.malcevTailSpan basis (cut i)
  strict : ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst basis a b r = 0
  rat : ∀ a b r : Fin d, ∃ q : ℚ, QuotientGroup.malcevStructConst basis a b r = (q : ℝ)
  /-- Smooth global Mal'cev coordinate map $\psi : G \to \mathbb{R}^d$ of the second kind. -/
  coordPsi : G → (Fin d → ℝ)
  contMDiff_coordPsi : ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → ℝ) ∞ coordPsi
  leftInv_coordPsi : Function.LeftInverse coordPsi (QuotientGroup.malcevCoordInv basis)
  rightInv_coordPsi : Function.RightInverse coordPsi (QuotientGroup.malcevCoordInv basis)
  lattice_eq : (N : Set G) =
    QuotientGroup.malcevCoordInv basis '' Set.range (fun k : Fin d → ℤ ↦ fun r ↦ (k r : ℝ))
  isolator_eq : ∀ i : ℕ, (lcsIso N i).map N.subtype = N ⊓ lcsGroup G i

/-- Existence of an adapted Mal'cev basis for any uniform lattice $N \le G$. -/
theorem exists_adaptedMalcevData (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) [N.IsUniformLattice] : Nonempty (AdaptedMalcevData d G N) := by
  obtain ⟨X, hadapt, ⟨hstrict, hrat⟩, ⟨ψ, hψ_s, hψ_l, hψ_r⟩, hN_eq, hisol⟩ :=
    PaperLib.LieGroup.exists_malcevBasis_of_isUniformLattice d G N
  choose cut hcut_le hcut_eq using hadapt
  exact ⟨⟨X, cut, hcut_le, hcut_eq, hstrict, hrat, ψ, hψ_s, hψ_l, hψ_r, hN_eq, hisol⟩⟩

private lemma lieExp_zsmul_eq {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (v : LeftInvariantDerivation (𝓡 d) G) (k : ℤ) :
    lieExp (I := 𝓡 d) ((k : ℝ) • v) = lieExp (I := 𝓡 d) v ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [Int.cast_add, Int.cast_one, lieExp_add_smul, one_smul, ih, zpow_add_one]
  | pred _ ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, lieExp_add_smul, ih, zpow_sub_one,
      neg_one_smul, lieExp_neg]

section AdaptedProperties

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
  {N : Subgroup G} (B : AdaptedMalcevData d G N)

theorem AdaptedMalcevData.malcevCoordInv_bijective :
    Function.Bijective (QuotientGroup.malcevCoordInv B.basis) :=
  ⟨B.leftInv_coordPsi.injective, B.rightInv_coordPsi.surjective⟩

theorem AdaptedMalcevData.coordPsi_bijective : Function.Bijective B.coordPsi :=
  ⟨B.rightInv_coordPsi.injective, B.leftInv_coordPsi.surjective⟩

@[simp] theorem AdaptedMalcevData.coordPsi_malcevCoordInv (t : Fin d → ℝ) :
    B.coordPsi (QuotientGroup.malcevCoordInv B.basis t) = t := B.leftInv_coordPsi t

@[simp] theorem AdaptedMalcevData.malcevCoordInv_coordPsi (g : G) :
    QuotientGroup.malcevCoordInv B.basis (B.coordPsi g) = g := B.rightInv_coordPsi g

theorem AdaptedMalcevData.basis_lieExp_mem (r : Fin d) :
    lieExp (I := 𝓡 d) (B.basis r) ∈ N := by
  rw [← SetLike.mem_coe, B.lattice_eq]
  refine ⟨Pi.single r (1 : ℝ), ⟨Pi.single r (1 : ℤ), funext fun i ↦ ?_⟩, ?_⟩
  · by_cases h : i = r <;> simp [h]
  · rw [QuotientGroup.malcevCoordInv_single, one_smul]

/-- The basis elements $a_r = \exp(A_r) \in N$ forming an isolator-compatible Mal'cev basis. -/
@[expose] noncomputable def AdaptedMalcevData.latticeGen (r : Fin d) : N :=
  ⟨lieExp (I := 𝓡 d) (B.basis r), B.basis_lieExp_mem r⟩

/-- The Lie-algebra basis elements $A_r = \log(a_r) \in \mathfrak{g}$. -/
@[expose]
noncomputable def AdaptedMalcevData.lieGen (r : Fin d) : LeftInvariantDerivation (𝓡 d) G :=
  B.basis r

theorem AdaptedMalcevData.lieGen_def (r : Fin d) : B.lieGen r = B.basis r := rfl

@[simp] theorem AdaptedMalcevData.lieLog_latticeGen (r : Fin d) :
    lieLog d G (B.latticeGen r).1 = B.lieGen r := lieLog_lieExp (B.basis r)

@[simp] theorem AdaptedMalcevData.lieExp_lieGen (r : Fin d) :
    lieExp (I := 𝓡 d) (B.lieGen r) = (B.latticeGen r).1 := rfl

/-- Index subtype for the $i$-th block $\{r \mid \mathrm{cut}\,i \le r < \mathrm{cut}\,(i+1)\}$. -/
abbrev AdaptedMalcevData.blockIdx (i : ℕ) : Type :=
  {r : Fin d // B.cut i ≤ r.1 ∧ r.1 < B.cut (i + 1)}

/-- Block rank $k_i = \mathrm{cut}(i + 1) - \mathrm{cut}(i)$ of $N_i / N_{i+1}$. -/
@[expose] def AdaptedMalcevData.blockRank (i : ℕ) : ℕ := B.cut (i + 1) - B.cut i

theorem AdaptedMalcevData.blockRank_def (i : ℕ) : B.blockRank i = B.cut (i + 1) - B.cut i := rfl

private lemma cut_eq_zero_of_le_one {i : ℕ} (hi : i ≤ 1) : B.cut i = 0 := by
  by_contra hne; have hpos : 0 < B.cut i := Nat.pos_of_ne_zero hne
  let r₀ : Fin d := ⟨0, lt_of_lt_of_le hpos (B.cut_le i)⟩
  have hmem : B.basis r₀ ∈ QuotientGroup.malcevTailSpan B.basis (B.cut i) := by
    rw [← B.adapt i]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> trivial
  simpa [r₀] using (LieGroup.mem_malcevTailSpan_iff_repr B.basis _ _).mp hmem r₀ hpos

theorem AdaptedMalcevData.cut_zero : B.cut 0 = 0 := cut_eq_zero_of_le_one B (Nat.zero_le 1)

theorem AdaptedMalcevData.cut_one : B.cut 1 = 0 := cut_eq_zero_of_le_one B le_rfl

theorem AdaptedMalcevData.cut_mono : Monotone B.cut := by
  refine monotone_nat_of_le_succ fun k ↦ ?_; by_contra hgt
  have hlt : B.cut (k + 1) < B.cut k := not_le.mp hgt
  let r₀ : Fin d := ⟨B.cut (k + 1), lt_of_lt_of_le hlt (B.cut_le k)⟩
  have hm : B.basis r₀ ∈ QuotientGroup.malcevTailSpan B.basis (B.cut k) := by
    rw [← B.adapt k, LieSubmodule.mem_toSubmodule]
    refine LieAlgebra.antitone_lowerCentralFiltration _ _ (Nat.le_succ k) ?_
    rw [← LieSubmodule.mem_toSubmodule, B.adapt (k + 1)]
    exact QuotientGroup.basis_mem_malcevTailSpan B.basis le_rfl
  simpa [r₀] using (LieGroup.mem_malcevTailSpan_iff_repr B.basis _ _).mp hm r₀ hlt

private lemma lieExp_cut_mem_lcsGroup (k : ℕ) (hlt : B.cut k < d) :
    lieExp (I := 𝓡 d) (B.basis ⟨B.cut k, hlt⟩) ∈ lcsGroup G k := by
  change _ ∈ (Group.lowerCentralFiltration G k : Set G)
  rw [(PaperLib.LieGroup.nilpotent_lieExp_diffeomorph d G).2 k]
  refine ⟨B.basis ⟨B.cut k, hlt⟩, ?_, rfl⟩
  change B.basis ⟨B.cut k, hlt⟩ ∈
    (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) k).toSubmodule
  rw [B.adapt k]
  exact QuotientGroup.basis_mem_malcevTailSpan B.basis le_rfl

theorem AdaptedMalcevData.cut_eq_dim_of_lcs_eq_bot {k : ℕ} (hk : lcsGroup G k = ⊥) :
    B.cut k = d := by
  by_contra hne; have hlt : B.cut k < d := lt_of_le_of_ne (B.cut_le k) hne
  have hm := lieExp_cut_mem_lcsGroup B k hlt; rw [hk, Subgroup.mem_bot] at hm
  exact B.basis.ne_zero ⟨B.cut k, hlt⟩ ((lieExp_bijective d G).1 (hm.trans lieExp_zero.symm))

theorem AdaptedMalcevData.posNilpotencyClass_eq (B : AdaptedMalcevData d G N) :
    posNilpotencyClass N = posNilpotencyClass G := by
  have hGN : ∀ k, lcsGroup G k = ⊥ → lcsGroup N k = ⊥ := fun k hk ↦ eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr <| Subtype.ext <| by
      simpa [hk] using map_lcsGroup_le N.subtype k (Subgroup.mem_map_of_mem N.subtype hx)
  have hNG : ∀ k, lcsGroup N k = ⊥ → lcsGroup G k = ⊥ := fun k hk ↦ by
    have htf := PaperLib.LieGroup.isMulTorsionFree_of_isUniformLattice d G N
    have hiso : lcsIso N k = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      obtain ⟨m, hm, hxm⟩ := (mem_groupIsolator_iff (lcsGroup N k) x).mp hx
      rw [hk, Subgroup.mem_bot] at hxm
      exact Subgroup.mem_bot.mpr ((Group.isMulTorsionFree_iff_pow_eq_one.mp htf) m hm x hxm)
    have hinf : N ⊓ lcsGroup G k = ⊥ := by rw [← B.isolator_eq k, hiso, Subgroup.map_bot]
    have hcut : B.cut k = d := by
      by_contra hne; have hlt : B.cut k < d := lt_of_le_of_ne (B.cut_le k) hne
      have h0 : lieExp (I := 𝓡 d) (B.basis ⟨B.cut k, hlt⟩) ∈ N ⊓ lcsGroup G k :=
        ⟨B.basis_lieExp_mem _, lieExp_cut_mem_lcsGroup B k hlt⟩
      rw [hinf, Subgroup.mem_bot] at h0
      exact B.basis.ne_zero ⟨B.cut k, hlt⟩ ((lieExp_bijective d G).1 (h0.trans lieExp_zero.symm))
    have hbot : (LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) k).toSubmodule = ⊥ := by
      rw [B.adapt k, hcut, QuotientGroup.malcevTailSpan_self]
    refine eq_bot_iff.mpr fun g hg ↦ ?_
    change g ∈ (Group.lowerCentralFiltration G k : Set G) at hg
    rw [(PaperLib.LieGroup.nilpotent_lieExp_diffeomorph d G).2 k] at hg
    obtain ⟨v, hv, rfl⟩ := hg
    have hv0 : v ∈ (⊥ : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G)) :=
      hbot ▸ (show v ∈ (LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) k).toSubmodule from hv)
    rw [(Submodule.mem_bot ℝ).mp hv0, lieExp_zero, Subgroup.mem_bot]
  have hG := hasNilpotencyClass_posNilpotencyClass G
  have hN := hasNilpotencyClass_posNilpotencyClass N
  exact le_antisymm (hN.2.2 _ hG.1 (hGN _ hG.2.1)) (hG.2.2 _ hN.1 (hNG _ hN.2.1))

theorem AdaptedMalcevData.malcevProd_coe (z : Fin d → ℤ) :
    ((Group.malcevProd B.latticeGen z : N) : G) =
      QuotientGroup.malcevCoordInv B.basis (fun r ↦ (z r : ℝ)) := by
  change N.subtype (Group.malcevProd B.latticeGen z) = _
  rw [Group.malcevProd_def, map_list_prod N.subtype, List.map_ofFn,
    QuotientGroup.malcevCoordInv_def]
  congr 1; rw [List.ofFn_inj]; ext r
  change N.subtype (B.latticeGen r ^ z r) = _
  rw [map_zpow]; exact (lieExp_zsmul_eq (B.basis r) (z r)).symm

theorem AdaptedMalcevData.malcevProd_bijective :
    Function.Bijective (Group.malcevProd B.latticeGen) := by
  refine ⟨fun x y h ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · have hc := congrArg Subtype.val h; rw [B.malcevProd_coe, B.malcevProd_coe] at hc
    ext r; exact Int.cast_injective (congrFun (B.malcevCoordInv_bijective.1 hc) r)
  · have hg' : g ∈ (N : Set G) := hg; rw [B.lattice_eq] at hg'
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hg'; exact ⟨z, Subtype.ext (by rw [B.malcevProd_coe, hz])⟩

theorem AdaptedMalcevData.isMalcevBasis : Group.IsMalcevBasis B.latticeGen := by
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  let eN := Equiv.ofBijective _ B.malcevProd_bijective
  let coordN : N → (Fin d → ℤ) := eN.symm
  have hcp : ∀ z, coordN (Group.malcevProd B.latticeGen z) = z := eN.symm_apply_apply
  have hpc : ∀ x, Group.malcevProd B.latticeGen (coordN x) = x := eN.apply_symm_apply
  let c := QuotientGroup.malcevStructConst B.basis
  have hmul : ∀ x y : N, (fun r ↦ (coordN (x * y) r : ℝ)) =
      QuotientGroup.malcevMul c (fun r ↦ (coordN x r : ℝ)) (fun r ↦ (coordN y r : ℝ)) := fun x y ↦
    B.malcevCoordInv_bijective.1 <| by
      rw [QuotientGroup.malcevCoordInv_malcevMul B.basis B.strict, ← B.malcevProd_coe,
        ← B.malcevProd_coe, ← B.malcevProd_coe, hpc, hpc, hpc]; rfl
  have hinv : ∀ x : N, (fun r ↦ (coordN x⁻¹ r : ℝ)) =
      QuotientGroup.malcevInv c (fun r ↦ (coordN x r : ℝ)) := fun x ↦
    B.malcevCoordInv_bijective.1 <| by
      rw [QuotientGroup.malcevCoordInv_malcevInv B.basis B.strict, ← B.malcevProd_coe,
        ← B.malcevProd_coe, hpc, hpc]; rfl
  have htr0 : ∀ (n : ℕ) (u : Fin d → ℝ), (∀ s : Fin d, s.1 < n → u s = 0) → ∀ r : Fin d,
      r.1 ≤ n → QuotientGroup.truncFin r u = 0 := fun n u hu r hr ↦ funext fun s ↦ by
    by_cases hs : s.1 < r.1
    · rw [QuotientGroup.truncFin_apply_of_lt hs, hu s (lt_of_lt_of_le hs hr), Pi.zero_apply]
    · rw [QuotientGroup.truncFin_apply_of_le (not_lt.mp hs), Pi.zero_apply]
  have hinv0 : QuotientGroup.malcevInv c (0 : Fin d → ℝ) = 0 := by
    rw [QuotientGroup.malcevInv_def, QuotientGroup.malcevToExp_zero B.strict, neg_zero,
      QuotientGroup.expToMalcev_zero B.strict]
  have hmul0 := QuotientGroup.malcevMul_zero_right B.strict (0 : Fin d → ℝ)
  let M : Fin (d + 1) → Subgroup N := fun i ↦
    { carrier := {x : N | ∀ r : Fin d, r.1 < i.1 → coordN x r = 0}
      one_mem' := fun r _ ↦ by
        have h0 : coordN 1 = 0 := by rw [← Group.malcevProd_zero_right B.latticeGen, hcp]
        simp [h0]
      mul_mem' := fun {x y} hx hy r hr ↦ Int.cast_injective (α := ℝ) <| by
        have h0r : QuotientGroup.malcevMul c (0 : Fin d → ℝ) 0 r = 0 := congrFun hmul0 r
        rw [congrFun (hmul x y) r, Int.cast_zero, ← h0r]
        exact QuotientGroup.malcevMul_congr_le B.strict
          (fun s hs ↦ by simp [hx s (lt_of_le_of_lt hs hr)])
          (fun s hs ↦ by simp [hy s (lt_of_le_of_lt hs hr)])
      inv_mem' := fun {x} hx r hr ↦ Int.cast_injective (α := ℝ) <| by
        rw [congrFun (hinv x) r, Int.cast_zero, QuotientGroup.malcevInv_eq_neg_rem B.strict _ r,
          htr0 i.1 _ (fun s hs ↦ by simp [hx s hs]) r hr.le, hinv0, hx r hr]; simp }
  have hM_eq : ∀ i : Fin (d + 1), Group.malcevSubgroup B.latticeGen i = M i := fun i ↦
    le_antisymm (by
      rw [Group.malcevSubgroup_def, Subgroup.closure_le]; rintro _ ⟨j, hj, rfl⟩ r hr
      rw [show B.latticeGen j = Group.malcevProd B.latticeGen (fun s ↦ if j = s then 1 else 0) by
        rw [Group.malcevProd_single, zpow_one], hcp]
      split_ifs with hjr
      · exfalso; subst hjr; exact not_lt_of_ge hj hr
      · rfl) fun x hx ↦ by
      rw [← hpc x, Group.malcevProd_def]
      refine Subgroup.list_prod_mem _ fun g hg ↦ ?_; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
      by_cases hj : j.1 < i.1
      · simp [hx j hj]
      · exact zpow_mem (Group.a_mem_malcevSubgroup B.latticeGen (not_lt.mp hj)) _
  have hconj : ∀ (i : Fin (d + 1)) (g x : N), x ∈ M i →
      (∀ r : Fin d, r.1 < i.1 → coordN (g * x * g⁻¹) r = 0) ∧
        (∀ h : i.1 < d, coordN (g * x * g⁻¹) ⟨i.1, h⟩ = coordN x ⟨i.1, h⟩) := fun i g x hx ↦ by
    let tg : Fin d → ℝ := fun r ↦ (coordN g r : ℝ)
    let tx : Fin d → ℝ := fun r ↦ (coordN x r : ℝ)
    have hgx_lt : ∀ s : Fin d, s.1 < i.1 → QuotientGroup.malcevMul c tg tx s = tg s := fun s hs ↦
      (QuotientGroup.malcevMul_congr_le B.strict (fun _ _ ↦ rfl)
        (fun k hk ↦ by simp [tx, hx k (lt_of_le_of_lt hk hs)])).trans
        (congrFun (QuotientGroup.malcevMul_zero_right B.strict tg) s)
    have hcan := QuotientGroup.malcevMul_inv_right B.strict
      (QuotientGroup.malcevStructConst_skew B.basis) tg
    refine ⟨fun r hr ↦ Int.cast_injective (α := ℝ) ?_, fun hi ↦ Int.cast_injective (α := ℝ) ?_⟩
    · have hcan_r : QuotientGroup.malcevMul c tg (QuotientGroup.malcevInv c tg) r = 0 :=
        congrFun hcan r
      rw [congrFun (hmul (g * x) g⁻¹) r, Int.cast_zero, ← hcan_r]
      exact QuotientGroup.malcevMul_congr_le B.strict
        (fun s hs ↦ by rw [congrFun (hmul g x) s]; exact hgx_lt s (lt_of_le_of_lt hs hr))
        (fun s _ ↦ by rw [congrFun (hinv g) s])
    · let r₀ : Fin d := ⟨i.1, hi⟩
      have heq1 := QuotientGroup.malcevMul_eq_add_rem B.strict
        (QuotientGroup.malcevMul c tg tx) (QuotientGroup.malcevInv c tg) r₀
      have heq2 := QuotientGroup.malcevMul_eq_add_rem B.strict tg (QuotientGroup.malcevInv c tg) r₀
      have htr_gx : QuotientGroup.truncFin r₀ (QuotientGroup.malcevMul c tg tx) =
          QuotientGroup.truncFin r₀ tg := funext fun s ↦ by
        by_cases hs : s.1 < r₀.1
        · rw [QuotientGroup.truncFin_apply_of_lt hs, QuotientGroup.truncFin_apply_of_lt hs]
          exact hgx_lt s hs
        · rw [QuotientGroup.truncFin_apply_of_le (not_lt.mp hs),
            QuotientGroup.truncFin_apply_of_le (not_lt.mp hs)]
      have hgx_r₀ := QuotientGroup.malcevMul_eq_add_rem B.strict tg tx r₀
      rw [htr0 i.1 tx (fun s hs ↦ by simp [tx, hx s hs]) r₀ le_rfl,
        QuotientGroup.malcevMul_zero_right B.strict,
        QuotientGroup.truncFin_apply_of_le le_rfl, add_zero] at hgx_r₀
      rw [hcan, Pi.zero_apply] at heq2; rw [congrFun (hmul (g * x) g⁻¹) ⟨i.1, hi⟩]
      change QuotientGroup.malcevMul c (fun s ↦ (coordN (g * x) s : ℝ))
        (fun s ↦ (coordN g⁻¹ s : ℝ)) r₀ = tx r₀
      simp_rw [hmul g x, hinv g]; rw [heq1, htr_gx, hgx_r₀]; linarith
  refine ⟨B.malcevProd_bijective, fun i ↦ hM_eq i ▸ ⟨fun x hx g ↦ (hconj i g x hx).1⟩,
    fun i ↦ ?_⟩
  rw [hM_eq i.castSucc, hM_eq i.succ, Subgroup.commutator_le]; intro g _ x hx r hr
  have hcomm : ⁅g, x⁆ = (g * x * g⁻¹) * x⁻¹ := commutatorElement_def g x
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
  · apply Int.cast_injective (α := ℝ)
    have h0r : QuotientGroup.malcevMul c (0 : Fin d → ℝ) 0 r = 0 := congrFun hmul0 r
    rw [hcomm, congrFun (hmul _ x⁻¹) r, Int.cast_zero, ← h0r]
    exact QuotientGroup.malcevMul_congr_le B.strict
      (fun s hs ↦ by simp [(hconj i.castSucc g x hx).1 s (lt_of_le_of_lt hs hlt)])
      (fun s hs ↦ by simp [(M i.castSucc).inv_mem hx s (lt_of_le_of_lt hs hlt)])
  · have hr_eq : r = ⟨i.1, i.2⟩ := Fin.ext heq
    have hc2 : coordN (g * x * g⁻¹) ⟨i.1, i.2⟩ = coordN x ⟨i.1, i.2⟩ :=
      (hconj i.castSucc g x hx).2 i.2
    apply Int.cast_injective (α := ℝ)
    rw [hcomm, congrFun (hmul _ x⁻¹) r, Int.cast_zero,
      QuotientGroup.malcevMul_eq_add_rem B.strict _ _ r,
      htr0 i.1 _ (fun s hs ↦ by simp [(hconj i.castSucc g x hx).1 s hs]) r (by rw [hr_eq]),
      htr0 i.1 _ (fun s hs ↦ by simp [(M i.castSucc).inv_mem hx s hs]) r (by rw [hr_eq]),
      hmul0, Pi.zero_apply, add_zero, hr_eq, hc2,
      congrFun (hinv x) ⟨i.1, i.2⟩,
      QuotientGroup.malcevInv_eq_neg_rem B.strict _ ⟨i.1, i.2⟩,
      htr0 i.1 _ (fun s hs ↦ by simp [hx s hs]) ⟨i.1, i.2⟩ le_rfl, hinv0, Pi.zero_apply, add_zero]
    change (coordN x ⟨i.1, i.2⟩ : ℝ) + -(coordN x ⟨i.1, i.2⟩ : ℝ) = 0; ring

theorem AdaptedMalcevData.coords_eq_coordPsi (x : N) (r : Fin d) :
    (B.isMalcevBasis.coords x r : ℝ) = B.coordPsi x.1 r := by
  have h1 : (x : G) = QuotientGroup.malcevCoordInv B.basis
      (fun s ↦ (B.isMalcevBasis.coords x s : ℝ)) := by
    rw [← B.malcevProd_coe, B.isMalcevBasis.malcevProd_coords x]
  conv_rhs => rw [h1, B.coordPsi_malcevCoordInv]

theorem AdaptedMalcevData.mem_lcsGroup_iff_coordPsi (i : ℕ) (g : G) :
    g ∈ lcsGroup G i ↔ ∀ r : Fin d, r.1 < B.cut i → B.coordPsi g r = 0 := by
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  let c := QuotientGroup.malcevStructConst B.basis
  have hg : g = lieExp (I := 𝓡 d)
      (∑ r : Fin d, QuotientGroup.malcevToExp c (B.coordPsi g) r • B.basis r) := by
    rw [← QuotientGroup.lieExp_malcevToExp B.basis B.strict, B.malcevCoordInv_coordPsi]
  have h1 : g ∈ lcsGroup G i ↔
      ∀ r : Fin d, r.1 < B.cut i → QuotientGroup.malcevToExp c (B.coordPsi g) r = 0 := by
    change g ∈ (Group.lowerCentralFiltration G i : Set G) ↔ _
    rw [(PaperLib.LieGroup.nilpotent_lieExp_diffeomorph d G).2 i]
    refine ⟨fun ⟨v, hv, hvg⟩ r hr ↦ ?_, fun h ↦ ⟨_, ?_, hg.symm⟩⟩
    · have hv_eq : v = ∑ s : Fin d, QuotientGroup.malcevToExp c (B.coordPsi g) s • B.basis s :=
        (lieExp_bijective d G).1 (hvg.trans hg)
      subst hv_eq
      change _ ∈ (LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule at hv
      rw [B.adapt i, LieGroup.mem_malcevTailSpan_iff_repr] at hv
      simpa [Finsupp.single_apply] using hv r hr
    · change _ ∈ (LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule
      rw [B.adapt i, LieGroup.mem_malcevTailSpan_iff_repr]
      intro r hr; simpa [Finsupp.single_apply] using h r hr
  rw [h1]; refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · have hc := QuotientGroup.expToMalcev_congr_le c
      (x₁ := QuotientGroup.malcevToExp c (B.coordPsi g)) (x₂ := 0) (r := r)
      fun s hs ↦ by simp [h s (lt_of_le_of_lt hs hr)]
    rwa [QuotientGroup.expToMalcev_malcevToExp B.strict,
      QuotientGroup.expToMalcev_zero B.strict] at hc
  · have hc := QuotientGroup.malcevToExp_congr_le B.strict (t₁ := B.coordPsi g) (t₂ := 0)
      (r := r) fun s hs ↦ by simp [h s (lt_of_le_of_lt hs hr)]
    rwa [QuotientGroup.malcevToExp_zero B.strict] at hc

theorem AdaptedMalcevData.mem_lcsIso_iff_coords (i : ℕ) (x : N) :
    x ∈ lcsIso N i ↔ ∀ r : Fin d, r.1 < B.cut i → B.isMalcevBasis.coords x r = 0 := by
  rw [← Subgroup.mem_map_iff_mem N.subtype_injective, B.isolator_eq i]
  change (x.1 ∈ N ∧ x.1 ∈ lcsGroup G i) ↔ _
  rw [and_iff_right x.2, B.mem_lcsGroup_iff_coordPsi]
  exact forall₂_congr fun r _ ↦ by rw [← B.coords_eq_coordPsi x r, Int.cast_eq_zero]

/-- **Theorem 3.1(1)**: $N_i = \mathrm{grp}\{a_{i,1}, \dots, a_{c,k_c}\}$. -/
theorem AdaptedMalcevData.lcsIso_eq_malcevSubgroup (i : ℕ) :
    lcsIso N i =
      Group.malcevSubgroup B.latticeGen ⟨B.cut i, Nat.lt_succ_of_le (B.cut_le i)⟩ := by
  ext x
  rw [B.mem_lcsIso_iff_coords, B.isMalcevBasis.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero]

private lemma structConst_eq_zero_of_block' {i : ℕ} (hi : 1 ≤ i) {a b r : Fin d}
    (hab : B.cut i ≤ max a.1 b.1) (hr : r.1 < B.cut (i + 1)) :
    QuotientGroup.malcevStructConst B.basis a b r = 0 := by
  have hmem : ⁅B.basis a, B.basis b⁆ ∈
      LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (i + 1) := by
    rw [LieAlgebra.lowerCentralFiltration_succ_of_pos hi]
    rcases max_choice a.1 b.1 with hm | hm
    · rw [← lie_skew]; refine neg_mem (LieSubmodule.lie_mem_lie trivial ?_)
      rw [← LieSubmodule.mem_toSubmodule, B.adapt i]
      exact QuotientGroup.basis_mem_malcevTailSpan B.basis (hm ▸ hab)
    · refine LieSubmodule.lie_mem_lie trivial ?_
      rw [← LieSubmodule.mem_toSubmodule, B.adapt i]
      exact QuotientGroup.basis_mem_malcevTailSpan B.basis (hm ▸ hab)
  rw [← LieSubmodule.mem_toSubmodule, B.adapt (i + 1), LieGroup.mem_malcevTailSpan_iff_repr] at hmem
  exact hmem r hr

private lemma truncBefore_malcevToExp {A : Type*} [CommRing A] [Algebra ℝ A] (p : ℕ)
    (t : Fin d → A) :
    LieGroup.truncBefore p (QuotientGroup.malcevToExp (QuotientGroup.malcevStructConst B.basis) t) =
      LieGroup.truncBefore p (QuotientGroup.malcevToExp
        (QuotientGroup.malcevStructConst B.basis) (LieGroup.truncBefore p t)) :=
  funext fun s ↦ by
    by_cases hs : s.1 < p
    · rw [LieGroup.truncBefore_apply_of_lt hs, LieGroup.truncBefore_apply_of_lt hs]
      exact QuotientGroup.malcevToExp_congr_le B.strict fun k hk ↦
        (LieGroup.truncBefore_apply_of_lt (lt_of_le_of_lt hk hs) t).symm
    · simp [LieGroup.truncBefore_apply_of_le (not_lt.mp hs)]

private lemma truncBefore_expToMalcev {A : Type*} [CommRing A] [Algebra ℝ A] (p : ℕ)
    (x : Fin d → A) :
    LieGroup.truncBefore p (QuotientGroup.expToMalcev (QuotientGroup.malcevStructConst B.basis) x) =
      LieGroup.truncBefore p (QuotientGroup.expToMalcev
        (QuotientGroup.malcevStructConst B.basis) (LieGroup.truncBefore p x)) :=
  funext fun s ↦ by
    by_cases hs : s.1 < p
    · rw [LieGroup.truncBefore_apply_of_lt hs, LieGroup.truncBefore_apply_of_lt hs]
      exact QuotientGroup.expToMalcev_congr_le _ fun k hk ↦
        (LieGroup.truncBefore_apply_of_lt (lt_of_le_of_lt hk hs) x).symm
    · simp [LieGroup.truncBefore_apply_of_le (not_lt.mp hs)]

private lemma bchCoord_block_rem {A : Type*} [CommRing A] [Algebra ℝ A] {i : ℕ} (hi : 1 ≤ i)
    (x y : Fin d → A) {r : Fin d} (hpr : B.cut i ≤ r.1) (hrq : r.1 < B.cut (i + 1)) :
    QuotientGroup.bchCoord (QuotientGroup.malcevStructConst B.basis) x y r =
      x r + y r + QuotientGroup.bchCoord (QuotientGroup.malcevStructConst B.basis)
        (LieGroup.truncBefore (B.cut i) x) (LieGroup.truncBefore (B.cut i) y) r := by
  let c := QuotientGroup.malcevStructConst B.basis; let p := B.cut i
  let Z := QuotientGroup.bchPoly c x y
  let Z₀ := QuotientGroup.bchPoly c (LieGroup.truncBefore p x) (LieGroup.truncBefore p y)
  have had : ∀ {U₁ U₂ V₁ V₂ : Fin d → Polynomial A} {s : Fin d}, s.1 < B.cut (i + 1) →
      (∀ a : Fin d, a.1 < p → U₁ a = U₂ a) → (∀ b : Fin d, b.1 < p → V₁ b = V₂ b) →
      QuotientGroup.adPoly c U₁ V₁ s = QuotientGroup.adPoly c U₂ V₂ s := by
    intro U₁ U₂ V₁ V₂ s hs hU hV; simp only [QuotientGroup.adPoly_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : p ≤ max a.1 b.1
    · have h0 : c a b s = 0 := structConst_eq_zero_of_block' B hi hab hs
      rw [h0]; simp
    · rw [hU a (lt_of_le_of_lt (le_max_left _ _) (not_le.mp hab)),
        hV b (lt_of_le_of_lt (le_max_right _ _) (not_le.mp hab))]
  have hiter : ∀ (k : ℕ), 1 ≤ k → ∀ {U₁ U₂ V₁ V₂ : Fin d → Polynomial A} {s : Fin d},
      s.1 < B.cut (i + 1) → (∀ a : Fin d, a.1 < p → U₁ a = U₂ a) →
      (∀ b : Fin d, b.1 < p → V₁ b = V₂ b) →
      QuotientGroup.iterAdPoly c U₁ k V₁ s = QuotientGroup.iterAdPoly c U₂ k V₂ s := fun k ↦ by
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ U₁ U₂ V₁ V₂ s hs hU hV
      rw [QuotientGroup.iterAdPoly_succ, QuotientGroup.iterAdPoly_succ]
      rcases k with _ | k
      · exact had hs hU hV
      · exact had hs hU fun b hb ↦
          ih (Nat.succ_pos k) (lt_of_lt_of_le hb (B.cut_mono (Nat.le_succ i))) hU hV
  have hagree : ∀ a : Fin d, a.1 < p → Z a = Z₀ a := fun a ha ↦ by
    dsimp only [Z, Z₀]
    rw [QuotientGroup.bchPoly_eq_bchPolyAux, QuotientGroup.bchPoly_eq_bchPolyAux]
    exact congrFun (QuotientGroup.bchPolyAux_congr_lt B.strict (m := a.1 + 1) fun b hb ↦
      ⟨(LieGroup.truncBefore_apply_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp hb) ha) x).symm,
       (LieGroup.truncBefore_apply_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp hb) ha) y).symm⟩) a
  have hder : (Z r - Z₀ r).derivative = Polynomial.C (y r) := by
    rw [Polynomial.derivative_sub, QuotientGroup.bchPoly_derivative B.strict,
      QuotientGroup.bchPoly_derivative B.strict, LieGroup.truncBefore_apply_of_le hpr, map_zero,
      zero_sub]
    have hsum : (∑ k ∈ Finset.Ico 1 d,
        Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
          QuotientGroup.iterAdPoly c Z k (fun j ↦ (Z j).derivative) r) =
        ∑ k ∈ Finset.Ico 1 d,
          Polynomial.C (algebraMap ℝ A ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
            QuotientGroup.iterAdPoly c Z₀ k (fun j ↦ (Z₀ j).derivative) r :=
      Finset.sum_congr rfl fun k hk ↦ congrArg (_ * ·) <|
        hiter k (Finset.mem_Ico.mp hk).1 hrq hagree fun b hb ↦
          congrArg Polynomial.derivative (hagree b hb)
    rw [hsum]; ring
  have h0 : (Z r - Z₀ r).eval 0 = x r := by
    rw [Polynomial.eval_sub, QuotientGroup.bchPoly_eval_zero, QuotientGroup.bchPoly_eval_zero,
      LieGroup.truncBefore_apply_of_le hpr, sub_zero]
  have hq0 : (Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X).eval 0 = x r := by simp
  have hqd : (Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X).derivative =
      Polynomial.C (y r) := by simp
  have hev := congrArg (fun q : Polynomial A ↦ q.eval 1) <|
    QuotientGroup.poly_eq_of_eval_zero_eq_of_derivative_eq (h0.trans hq0.symm) (hder.trans hqd.symm)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, mul_one] at hev
  change QuotientGroup.bchCoord c x y r -
    QuotientGroup.bchCoord c (LieGroup.truncBefore p x) (LieGroup.truncBefore p y) r = x r + y r
    at hev
  linear_combination hev

theorem AdaptedMalcevData.malcevToExp_block_rem {A : Type*} [CommRing A] [Algebra ℝ A] {i : ℕ}
    (hi : 1 ≤ i) (t : Fin d → A) {r : Fin d} (hpr : B.cut i ≤ r.1) (hrq : r.1 < B.cut (i + 1)) :
    QuotientGroup.malcevToExp (QuotientGroup.malcevStructConst B.basis) t r =
      t r + QuotientGroup.malcevToExp (QuotientGroup.malcevStructConst B.basis)
        (LieGroup.truncBefore (B.cut i) t) r := by
  have hstep : ∀ m : ℕ,
      QuotientGroup.malcevToExpAux (QuotientGroup.malcevStructConst B.basis) t m r =
        (if r.1 < m then t r else 0) +
          QuotientGroup.malcevToExpAux (QuotientGroup.malcevStructConst B.basis)
            (LieGroup.truncBefore (B.cut i) t) m r := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [QuotientGroup.malcevToExpAux_succ, QuotientGroup.malcevToExpAux_succ]
      by_cases hm : m < d
      · simp only [hm, ↓reduceDIte]
        rw [bchCoord_block_rem B hi
            (QuotientGroup.malcevToExpAux (QuotientGroup.malcevStructConst B.basis) t m) _ hpr hrq,
          bchCoord_block_rem B hi
            (QuotientGroup.malcevToExpAux (QuotientGroup.malcevStructConst B.basis)
              (LieGroup.truncBefore (B.cut i) t) m) _ hpr hrq]
        have htr_m : LieGroup.truncBefore (B.cut i)
              (QuotientGroup.malcevToExpAux (QuotientGroup.malcevStructConst B.basis) t m) =
            LieGroup.truncBefore (B.cut i)
              (QuotientGroup.malcevToExpAux (QuotientGroup.malcevStructConst B.basis)
                (LieGroup.truncBefore (B.cut i) t) m) :=
          funext fun s ↦ by
            by_cases hs : s.1 < B.cut i
            · rw [LieGroup.truncBefore_apply_of_lt hs, LieGroup.truncBefore_apply_of_lt hs]
              rcases le_or_gt m (B.cut i) with hmp | hpm
              · exact congrFun (QuotientGroup.malcevToExpAux_congr_lt _ (m := m) fun a ha ↦
                  (LieGroup.truncBefore_apply_of_lt (lt_of_lt_of_le ha hmp) t).symm) s
              · rw [QuotientGroup.malcevToExpAux_eq_of_lt B.strict t hs hpm.le,
                  QuotientGroup.malcevToExpAux_eq_of_lt B.strict _ hs hpm.le]
                exact congrFun (QuotientGroup.malcevToExpAux_congr_lt _ (m := B.cut i) fun a ha ↦
                  (LieGroup.truncBefore_apply_of_lt ha t).symm) s
            · simp [LieGroup.truncBefore_apply_of_le (not_lt.mp hs)]
        have htr_s : LieGroup.truncBefore (B.cut i) (Pi.single (M := fun _ : Fin d ↦ A) ⟨m, hm⟩
              (t ⟨m, hm⟩)) = LieGroup.truncBefore (B.cut i)
                (Pi.single (M := fun _ : Fin d ↦ A) ⟨m, hm⟩
                  ((LieGroup.truncBefore (B.cut i) t) ⟨m, hm⟩)) := funext fun s ↦ by
          by_cases hs : s.1 < B.cut i
          · rw [LieGroup.truncBefore_apply_of_lt hs, LieGroup.truncBefore_apply_of_lt hs]
            by_cases hsm : s = ⟨m, hm⟩
            · subst hsm; simp [LieGroup.truncBefore_apply_of_lt hs]
            · simp [Pi.single_eq_of_ne hsm]
          · simp [LieGroup.truncBefore_apply_of_le (not_lt.mp hs)]
        rw [htr_m, htr_s, ih]
        by_cases hrm : r = ⟨m, hm⟩
        · have hmr : (⟨m, hm⟩ : Fin d) = r := hrm.symm
          have h1 : ¬ r.1 < m := by rw [hrm]; exact lt_irrefl m
          have h2 : r.1 < m + 1 := by rw [hrm]; exact Nat.lt_succ_self m
          simp only [hmr, Pi.single_eq_same, LieGroup.truncBefore_apply_of_le hpr t,
            h1, h2, ↓reduceIte]
          ring
        · have hne_val : r.1 ≠ m := fun hv ↦ hrm (Fin.ext hv)
          simp only [Pi.single_eq_of_ne hrm]
          by_cases hrm_lt : r.1 < m
          · have h2 : r.1 < m + 1 := Nat.lt_succ_of_lt hrm_lt
            simp only [hrm_lt, h2, ↓reduceIte]; ring
          · have h2 : ¬ r.1 < m + 1 :=
              fun h ↦ hrm_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne_val)
            simp only [hrm_lt, h2, ↓reduceIte]; ring
      · simp only [hm, ↓reduceDIte]
        have hrm : r.1 < m := lt_of_lt_of_le r.2 (not_lt.mp hm)
        rw [ih]; simp only [hrm, Nat.lt_succ_of_lt hrm, ↓reduceIte]
  simpa [QuotientGroup.malcevToExp_def, r.2] using hstep d

theorem AdaptedMalcevData.expToMalcev_block_rem {A : Type*} [CommRing A] [Algebra ℝ A] {i : ℕ}
    (hi : 1 ≤ i) (x : Fin d → A) {r : Fin d} (hpr : B.cut i ≤ r.1) (hrq : r.1 < B.cut (i + 1)) :
    QuotientGroup.expToMalcev (QuotientGroup.malcevStructConst B.basis) x r =
      x r + QuotientGroup.expToMalcev (QuotientGroup.malcevStructConst B.basis)
        (LieGroup.truncBefore (B.cut i) x) r := by
  let c := QuotientGroup.malcevStructConst B.basis
  have h1 := B.malcevToExp_block_rem hi (QuotientGroup.expToMalcev c x) hpr hrq
  have h2 := B.malcevToExp_block_rem hi
    (QuotientGroup.expToMalcev c (LieGroup.truncBefore (B.cut i) x)) hpr hrq
  rw [QuotientGroup.malcevToExp_expToMalcev B.strict] at h1 h2
  rw [LieGroup.truncBefore_apply_of_le hpr] at h2
  rw [truncBefore_expToMalcev B (B.cut i) x] at h1; linear_combination -h1 + h2

theorem AdaptedMalcevData.malcevMul_block_rem {A : Type*} [CommRing A] [Algebra ℝ A] {i : ℕ}
    (hi : 1 ≤ i) (t u : Fin d → A) {r : Fin d} (hpr : B.cut i ≤ r.1) (hrq : r.1 < B.cut (i + 1)) :
    QuotientGroup.malcevMul (QuotientGroup.malcevStructConst B.basis) t u r =
      t r + u r + QuotientGroup.malcevMul (QuotientGroup.malcevStructConst B.basis)
        (LieGroup.truncBefore (B.cut i) t) (LieGroup.truncBefore (B.cut i) u) r := by
  let c := QuotientGroup.malcevStructConst B.basis; let p := B.cut i
  have htr_z : LieGroup.truncBefore p (QuotientGroup.bchCoord c (QuotientGroup.malcevToExp c t)
        (QuotientGroup.malcevToExp c u)) = LieGroup.truncBefore p (QuotientGroup.bchCoord c
        (QuotientGroup.malcevToExp c (LieGroup.truncBefore p t))
        (QuotientGroup.malcevToExp c (LieGroup.truncBefore p u))) := funext fun s ↦ by
    by_cases hs : s.1 < p
    · rw [LieGroup.truncBefore_apply_of_lt hs, LieGroup.truncBefore_apply_of_lt hs]
      refine QuotientGroup.bchCoord_congr_le B.strict fun j hj ↦ ?_
      have hjp := lt_of_le_of_lt hj hs
      exact ⟨by simpa [LieGroup.truncBefore_apply_of_lt hjp] using
          congrFun (truncBefore_malcevToExp B p t) j,
        by simpa [LieGroup.truncBefore_apply_of_lt hjp] using
          congrFun (truncBefore_malcevToExp B p u) j⟩
    · simp [LieGroup.truncBefore_apply_of_le (not_lt.mp hs)]
  have he1 := B.expToMalcev_block_rem hi
    (QuotientGroup.bchCoord c (QuotientGroup.malcevToExp c t) (QuotientGroup.malcevToExp c u))
    hpr hrq
  have he2 := B.expToMalcev_block_rem hi
    (QuotientGroup.bchCoord c (QuotientGroup.malcevToExp c (LieGroup.truncBefore p t))
      (QuotientGroup.malcevToExp c (LieGroup.truncBefore p u))) hpr hrq
  have hb1 := bchCoord_block_rem B hi
    (QuotientGroup.malcevToExp c t) (QuotientGroup.malcevToExp c u) hpr hrq
  have hb2 := bchCoord_block_rem B hi
    (QuotientGroup.malcevToExp c (LieGroup.truncBefore p t))
    (QuotientGroup.malcevToExp c (LieGroup.truncBefore p u)) hpr hrq
  rw [QuotientGroup.malcevMul_def, QuotientGroup.malcevMul_def, he1, he2, htr_z, hb1, hb2,
    truncBefore_malcevToExp B p t, truncBefore_malcevToExp B p u,
    B.malcevToExp_block_rem hi t hpr hrq, B.malcevToExp_block_rem hi u hpr hrq]; ring

theorem AdaptedMalcevData.coordPsi_mul_of_mem_lcs {i : ℕ} (hi : 1 ≤ i) {x y : G}
    (hx : x ∈ lcsGroup G i) (hy : y ∈ lcsGroup G i) (r : B.blockIdx i) :
    B.coordPsi (x * y) r.1 = B.coordPsi x r.1 + B.coordPsi y r.1 := by
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  have htr : ∀ z ∈ lcsGroup G i, LieGroup.truncBefore (B.cut i) (B.coordPsi z) = 0 := fun z hz ↦
    funext fun s ↦ by
      by_cases hs : s.1 < B.cut i
      · simp [hs, (B.mem_lcsGroup_iff_coordPsi i z).mp hz s hs]
      · simp [not_lt.mp hs]
  conv_lhs => rw [← B.malcevCoordInv_coordPsi x, ← B.malcevCoordInv_coordPsi y,
    ← QuotientGroup.malcevCoordInv_malcevMul B.basis B.strict, B.coordPsi_malcevCoordInv]
  rw [B.malcevMul_block_rem hi _ _ r.2.1 r.2.2, htr x hx, htr y hy,
    QuotientGroup.malcevMul_zero_right B.strict, Pi.zero_apply, add_zero]

/-- Free-abelian factor isomorphism $N_i / N_{i+1} \cong \mathbb{Z}^{k_i}$. -/
@[expose]
noncomputable def AdaptedMalcevData.lcsIsoFactorEquiv {i : ℕ} (hi : 1 ≤ i) :
    (↥(lcsIso N i) ⧸ (lcsIso N (i + 1)).subgroupOf (lcsIso N i)) ≃*
      Multiplicative (B.blockIdx i → ℤ) := by
  let _ : (lcsIso N (i + 1)).Normal := instNormalLcsIso N (i + 1)
  let f : ↥(lcsIso N i) →* Multiplicative (B.blockIdx i → ℤ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd fun r ↦ B.isMalcevBasis.coords x.1 r.1
      map_one' := Multiplicative.toAdd.injective (funext fun r ↦ by simp)
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (funext fun r ↦
        Int.cast_injective (α := ℝ) <| by
          have hxG : x.1.1 ∈ lcsGroup G i := by
            have hmem : x.1.1 ∈ N ⊓ lcsGroup G i := by
              rw [← B.isolator_eq i]; exact Subgroup.mem_map_of_mem N.subtype x.2
            exact hmem.2
          have hyG : y.1.1 ∈ lcsGroup G i := by
            have hmem : y.1.1 ∈ N ⊓ lcsGroup G i := by
              rw [← B.isolator_eq i]; exact Subgroup.mem_map_of_mem N.subtype y.2
            exact hmem.2
          simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply, Int.cast_add, B.coords_eq_coordPsi,
            Subgroup.coe_mul]
          exact B.coordPsi_mul_of_mem_lcs hi hxG hyG r) }
  have hker : f.ker = (lcsIso N (i + 1)).subgroupOf (lcsIso N i) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, B.mem_lcsIso_iff_coords]
    have hx := (B.mem_lcsIso_iff_coords i x.1).mp x.2
    refine ⟨fun h r hr ↦ ?_, fun h ↦ Multiplicative.toAdd.injective (funext fun r ↦ h r.1 r.2.2)⟩
    by_cases hri : r.1 < B.cut i
    · exact hx r hri
    · exact congrFun (Multiplicative.ofAdd.injective h) ⟨r, not_lt.mp hri, hr⟩
  have hsurj : Function.Surjective f := fun v ↦ by
    let z : Fin d → ℤ := fun r ↦
      if hr : B.cut i ≤ r.1 ∧ r.1 < B.cut (i + 1) then Multiplicative.toAdd v ⟨r, hr⟩ else 0
    refine ⟨⟨Group.malcevProd B.latticeGen z, (B.mem_lcsIso_iff_coords i _).mpr fun r hr ↦ by
      rw [B.isMalcevBasis.coords_malcevProd]; simp [z, not_le.mpr hr]⟩,
      Multiplicative.toAdd.injective (funext fun r ↦ by
        dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        rw [B.isMalcevBasis.coords_malcevProd]; simp [z, r.2])⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

private lemma rat_malcev_ops (B : AdaptedMalcevData d G N) {σ : Type*} :
    let c := QuotientGroup.malcevStructConst B.basis
    let R0 := (MvPolynomial.map (algebraMap ℚ ℝ) : MvPolynomial σ ℚ →+* MvPolynomial σ ℝ).range
    (∀ t : Fin d → MvPolynomial σ ℝ, (∀ i, t i ∈ R0) →
      ∀ r, QuotientGroup.malcevToExp c t r ∈ R0) ∧
    (∀ x : Fin d → MvPolynomial σ ℝ, (∀ i, x i ∈ R0) →
      ∀ r, QuotientGroup.expToMalcev c x r ∈ R0) ∧
    (∀ t u : Fin d → MvPolynomial σ ℝ, (∀ i, t i ∈ R0) → (∀ i, u i ∈ R0) →
      ∀ r, QuotientGroup.malcevMul c t u r ∈ R0) := by
  intro c R0
  let φ : MvPolynomial σ ℚ →+* MvPolynomial σ ℝ := MvPolynomial.map (algebraMap ℚ ℝ)
  let R1 := Polynomial.liftsRing φ
  let R2 := Polynomial.liftsRing (Polynomial.mapRingHom φ)
  have h0C : ∀ q : ℚ, algebraMap ℝ (MvPolynomial σ ℝ) (q : ℝ) ∈ R0 := fun q ↦
    ⟨MvPolynomial.C q, by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.map_C _ q⟩
  have h1C : ∀ {p : MvPolynomial σ ℝ}, p ∈ R0 → Polynomial.C p ∈ R1 := fun hp ↦
    (Polynomial.lifts_iff_liftsRing φ _).mp (Polynomial.C'_mem_lifts hp)
  have h1_eval1 : ∀ {P : Polynomial (MvPolynomial σ ℝ)}, P ∈ R1 → P.eval 1 ∈ R0 := by
    intro P hP
    rw [Polynomial.eval_eq_sum_range]
    refine Subring.sum_mem R0 fun k _ ↦ ?_
    rw [one_pow, mul_one]
    exact ((Polynomial.lifts_iff_coeff_lifts _).mp ((Polynomial.lifts_iff_liftsRing φ _).mpr hP)) k
  have h2C : ∀ {P : Polynomial (MvPolynomial σ ℝ)}, P ∈ R1 → Polynomial.C P ∈ R2 := fun hP ↦
    (Polynomial.lifts_iff_liftsRing (Polynomial.mapRingHom φ) _).mp (Polynomial.C'_mem_lifts hP)
  have h2_coeff : ∀ {F : Polynomial (Polynomial (MvPolynomial σ ℝ))} (k : ℕ),
      F ∈ R2 → F.coeff k ∈ R1 :=
    fun k hF ↦ ((Polynomial.lifts_iff_coeff_lifts _).mp
      ((Polynomial.lifts_iff_liftsRing (Polynomial.mapRingHom φ) _).mpr hF)) k
  have h2_deriv : ∀ {F : Polynomial (Polynomial (MvPolynomial σ ℝ))},
      F ∈ R2 → F.derivative ∈ R2 := by
    intro F hF; obtain ⟨G, hG⟩ := (Polynomial.mem_lifts F).mp
      ((Polynomial.lifts_iff_liftsRing (Polynomial.mapRingHom φ) F).mpr hF)
    rw [← hG]; change (G.map (Polynomial.mapRingHom φ)).derivative ∈ R2
    rw [Polynomial.derivative_map]
    exact (Polynomial.lifts_iff_liftsRing (Polynomial.mapRingHom φ) _).mp
      ((Polynomial.mem_lifts _).mpr ⟨G.derivative, rfl⟩)
  have h2_int : ∀ {F : Polynomial (Polynomial (MvPolynomial σ ℝ))}, F ∈ R2 →
      QuotientGroup.integratePoly F ∈ R2 := by
    intro F hF; rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]; intro k
    cases k with
    | zero => rw [QuotientGroup.coeff_integratePoly_zero]; exact Subring.zero_mem R1
    | succ k =>
      rw [QuotientGroup.coeff_integratePoly_succ,
        IsScalarTower.algebraMap_apply ℝ (MvPolynomial σ ℝ),
        ← Polynomial.C_eq_algebraMap, show ((k : ℝ) + 1)⁻¹ = ((((k : ℚ) + 1)⁻¹ : ℚ) : ℝ) by
          push_cast; rfl]
      exact Subring.mul_mem R1 (h1C (h0C _)) (h2_coeff k hF)
  have h2_eval1 : ∀ {F : Polynomial (Polynomial (MvPolynomial σ ℝ))}, F ∈ R2 → F.eval 1 ∈ R1 := by
    intro F hF
    rw [Polynomial.eval_eq_sum_range]
    refine Subring.sum_mem R1 fun k _ ↦ ?_
    rw [one_pow, mul_one]
    exact h2_coeff k hF
  have hbch : ∀ x y : Fin d → MvPolynomial σ ℝ, (∀ i, x i ∈ R0) → (∀ i, y i ∈ R0) →
      ∀ r, QuotientGroup.bchCoord c x y r ∈ R0 := fun x y hx hy r ↦ by
    have haux : ∀ m r, QuotientGroup.bchPolyAux c (fun i ↦ Polynomial.C (x i))
        (fun i ↦ Polynomial.C (y i)) m r ∈ R2 := fun m ↦ by
      induction m with
      | zero => intro _; exact Subring.zero_mem R2
      | succ m ih =>
        intro r; rw [QuotientGroup.bchPolyAux_succ]; split_ifs
        · exact ih r
        · have hI : ∀ k r', QuotientGroup.iterAdPoly c _ k (fun j ↦
              (QuotientGroup.bchPolyAux c (fun i ↦ Polynomial.C (x i))
                (fun i ↦ Polynomial.C (y i)) m j).derivative) r' ∈ R2 := fun k ↦ by
            induction k with
            | zero => intro r'; exact h2_deriv (ih r')
            | succ k ihk =>
              intro r'; rw [QuotientGroup.iterAdPoly_succ, QuotientGroup.adPoly_def]
              refine Subring.sum_mem R2 fun i _ ↦ Subring.sum_mem R2 fun j _ ↦ ?_
              obtain ⟨cq, hcq⟩ := B.rat i j r'
              have hcq' : c i j r' = (cq : ℝ) := hcq
              have hC : Polynomial.C (algebraMap (MvPolynomial σ ℝ)
                  (Polynomial (MvPolynomial σ ℝ))
                  (algebraMap ℝ (MvPolynomial σ ℝ) (c i j r'))) ∈ R2 :=
                h2C (by rw [← Polynomial.C_eq_algebraMap, hcq']; exact h1C (h0C cq))
              rw [← IsScalarTower.algebraMap_apply] at hC
              exact Subring.mul_mem R2 (Subring.mul_mem R2 hC (ih i)) (ihk j)
          refine Subring.add_mem R2 (h2C (h1C (hx r))) (h2_int (Subring.sub_mem R2
            (h2C (h1C (hy r))) (Subring.sum_mem R2 fun k _ ↦ Subring.mul_mem R2 (h2C ?_) (hI k r))))
          rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial σ ℝ), ← Polynomial.C_eq_algebraMap,
            show (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ) =
              ((((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ) : ℚ)) : ℝ) by push_cast; rfl]
          exact h1C (h0C _)
        · exact Subring.zero_mem R2
    let ev1 : Polynomial (MvPolynomial σ ℝ) →ₐ[ℝ] MvPolynomial σ ℝ :=
      { toRingHom := Polynomial.evalRingHom 1
        commutes' := fun a ↦ by simp [IsScalarTower.algebraMap_apply ℝ (MvPolynomial σ ℝ)] }
    have hmap := QuotientGroup.map_bchCoord ev1 B.strict
      (fun i ↦ Polynomial.C (x i)) (fun i ↦ Polynomial.C (y i)) r
    have hev : (ev1 ∘ fun i ↦ Polynomial.C (x i)) = x :=
      funext fun i ↦ by change (Polynomial.C (x i)).eval 1 = x i; exact Polynomial.eval_C
    have hev' : (ev1 ∘ fun i ↦ Polynomial.C (y i)) = y :=
      funext fun i ↦ by change (Polynomial.C (y i)).eval 1 = y i; exact Polynomial.eval_C
    rw [hev, hev'] at hmap; rw [← hmap]; exact h1_eval1 (h2_eval1 (haux d r))
  have hmte : ∀ t : Fin d → MvPolynomial σ ℝ, (∀ i, t i ∈ R0) →
      ∀ m r, QuotientGroup.malcevToExpAux c t m r ∈ R0 := fun t ht m ↦ by
    induction m with
    | zero => intro _; exact Subring.zero_mem R0
    | succ m ih =>
      intro r; rw [QuotientGroup.malcevToExpAux_succ]; split_ifs with hm
      · refine hbch _ _ ih (fun j ↦ ?_) r
        by_cases hj : j = ⟨m, hm⟩
        · subst hj; simpa using ht ⟨m, hm⟩
        · simp [Pi.single_eq_of_ne hj]
      · exact ih r
  have hetm : ∀ x : Fin d → MvPolynomial σ ℝ, (∀ i, x i ∈ R0) →
      ∀ m r, QuotientGroup.expToMalcevAux c x m r ∈ R0 := fun x hx m ↦ by
    induction m with
    | zero => intro _; exact Subring.zero_mem R0
    | succ m ih =>
      intro r; rw [QuotientGroup.expToMalcevAux_succ]; split_ifs
      · exact ih r
      · exact Subring.sub_mem R0 (hx r) (hmte _ ih m r)
      · exact Subring.zero_mem R0
  exact ⟨fun t ht r ↦ hmte t ht d r, fun x hx r ↦ hetm x hx d r, fun t u ht hu r ↦
    hetm _ (fun s ↦ hbch _ _ (fun j ↦ hmte t ht d j) (fun j ↦ hmte u hu d j) s) d r⟩

private lemma eval₂_ratCast {σ : Type*} (p : MvPolynomial σ ℚ) (f : σ → ℚ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun s ↦ (f s : ℝ)) p = (MvPolynomial.eval f p : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ha hb => simp [ha, hb]
  | mul_X _ _ ha => simp [ha]

/-- **Theorem 3.1(2) & (3)**: block rational polynomials $p_i$ (for multiplication on `N` and `G`)
and $q_i$ (for integer powering on `N` and `G`) depending only on coordinates $< \mathrm{cut}\,i$.
-/
theorem thm_adaptedMalcevBasis_poly :
    (∀ i : ℕ, lcsIso N i =
      Group.malcevSubgroup B.latticeGen ⟨B.cut i, Nat.lt_succ_of_le (B.cut_le i)⟩) ∧
    (∀ (i : ℕ), 1 ≤ i → ∃ p : B.blockIdx i → MvPolynomial (Fin (B.cut i) ⊕ Fin (B.cut i)) ℚ,
      (∀ (x y : Fin d → ℤ) (r : B.blockIdx i),
        (B.isMalcevBasis.coords (Group.malcevProd B.latticeGen x *
          Group.malcevProd B.latticeGen y) r.1 : ℚ) = (x r.1 : ℚ) + (y r.1 : ℚ) +
          MvPolynomial.eval (Sum.elim
            (fun a : Fin (B.cut i) ↦ (x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ : ℚ))
            (fun a : Fin (B.cut i) ↦ (y ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ : ℚ))) (p r)) ∧
      (∀ (x y : Fin d → ℝ) (r : B.blockIdx i),
        B.coordPsi (QuotientGroup.malcevCoordInv B.basis x *
          QuotientGroup.malcevCoordInv B.basis y) r.1 = x r.1 + y r.1 +
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) (Sum.elim
            (fun a : Fin (B.cut i) ↦ x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)
            (fun a : Fin (B.cut i) ↦ y ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)) (p r))) ∧
    (∀ (i : ℕ), 1 ≤ i → ∃ q : B.blockIdx i → MvPolynomial (Unit ⊕ Fin (B.cut i)) ℚ,
      (∀ (z : Fin d → ℤ) (m : ℤ) (r : B.blockIdx i),
        (B.isMalcevBasis.coords ((Group.malcevProd B.latticeGen z) ^ m) r.1 : ℚ) =
          (m : ℚ) * (z r.1 : ℚ) + MvPolynomial.eval (Sum.elim (fun _ ↦ (m : ℚ))
            (fun a : Fin (B.cut i) ↦ (z ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ : ℚ))) (q r)) ∧
      (∀ (z : Fin d → ℝ) (m : ℤ) (r : B.blockIdx i),
        B.coordPsi ((QuotientGroup.malcevCoordInv B.basis z) ^ m) r.1 = (m : ℝ) * z r.1 +
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) (Sum.elim (fun _ ↦ (m : ℝ))
            (fun a : Fin (B.cut i) ↦ z ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)) (q r))) := by
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  let c := QuotientGroup.malcevStructConst B.basis
  refine ⟨B.lcsIso_eq_malcevSubgroup, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · let ιL : Fin d → MvPolynomial (Fin (B.cut i) ⊕ Fin (B.cut i)) ℝ := fun a ↦
      if h : a.1 < B.cut i then MvPolynomial.X (Sum.inl ⟨a.1, h⟩) else 0
    let ιR : Fin d → MvPolynomial (Fin (B.cut i) ⊕ Fin (B.cut i)) ℝ := fun a ↦
      if h : a.1 < B.cut i then MvPolynomial.X (Sum.inr ⟨a.1, h⟩) else 0
    have hmem : ∀ r : B.blockIdx i, ∃ p_r : MvPolynomial (Fin (B.cut i) ⊕ Fin (B.cut i)) ℚ,
        MvPolynomial.map (algebraMap ℚ ℝ) p_r = QuotientGroup.malcevMul c ιL ιR r.1 := fun r ↦
      (rat_malcev_ops B).2.2 _ _
        (fun a ↦ by
          by_cases h : a.1 < B.cut i
          · simp only [ιL, h, ↓reduceDIte]; exact ⟨_, MvPolynomial.map_X _ _⟩
          · simp [ιL, h])
        (fun a ↦ by
          by_cases h : a.1 < B.cut i
          · simp only [ιR, h, ↓reduceDIte]; exact ⟨_, MvPolynomial.map_X _ _⟩
          · simp [ιR, h])
        r.1
    choose p hp using hmem
    have hp_real : ∀ (x y : Fin d → ℝ) (r : B.blockIdx i),
        B.coordPsi (QuotientGroup.malcevCoordInv B.basis x *
          QuotientGroup.malcevCoordInv B.basis y) r.1 = x r.1 + y r.1 +
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) (Sum.elim
            (fun a : Fin (B.cut i) ↦ x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)
            (fun a : Fin (B.cut i) ↦ y ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)) (p r) := by
      intro x y r
      rw [← QuotientGroup.malcevCoordInv_malcevMul B.basis B.strict, B.coordPsi_malcevCoordInv,
        B.malcevMul_block_rem hi x y r.2.1 r.2.2, MvPolynomial.eval₂_eq_eval_map, hp]
      let ev := MvPolynomial.aeval (R := ℝ) (Sum.elim
        (fun a : Fin (B.cut i) ↦ x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)
        (fun a : Fin (B.cut i) ↦ y ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩))
      have hm := QuotientGroup.map_malcevMul ev B.strict ιL ιR r.1
      rw [show (ev ∘ ιL) = LieGroup.truncBefore (B.cut i) x from funext fun a ↦ by
          by_cases ha : a.1 < B.cut i
          · rw [LieGroup.truncBefore_apply_of_lt ha]; simp [ev, ιL, ha]
          · rw [LieGroup.truncBefore_apply_of_le (not_lt.mp ha)]; simp [ev, ιL, ha],
        show (ev ∘ ιR) = LieGroup.truncBefore (B.cut i) y from funext fun a ↦ by
          by_cases ha : a.1 < B.cut i
          · rw [LieGroup.truncBefore_apply_of_lt ha]; simp [ev, ιR, ha]
          · rw [LieGroup.truncBefore_apply_of_le (not_lt.mp ha)]; simp [ev, ιR, ha]] at hm
      rw [← hm]; rfl
    refine ⟨p, fun x y r ↦ ?_, hp_real⟩
    have hR := hp_real (fun a ↦ (x a : ℝ)) (fun a ↦ (y a : ℝ)) r
    rw [← B.malcevProd_coe, ← B.malcevProd_coe, ← Subgroup.coe_mul, ← B.coords_eq_coordPsi] at hR
    have hsum_cast : (Sum.elim
        (fun a : Fin (B.cut i) ↦ (x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ : ℝ))
        (fun a : Fin (B.cut i) ↦ (y ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ : ℝ))) =
        fun u ↦ ((Sum.elim
          (fun a : Fin (B.cut i) ↦ (x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ : ℚ))
          (fun a : Fin (B.cut i) ↦ (y ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ : ℚ)) u : ℚ) : ℝ) :=
      funext fun u ↦ by cases u <;> simp
    rw [hsum_cast, eval₂_ratCast] at hR
    exact_mod_cast hR
  · let ιZ : Fin d → MvPolynomial (Unit ⊕ Fin (B.cut i)) ℝ := fun a ↦
      if h : a.1 < B.cut i then MvPolynomial.X (Sum.inr ⟨a.1, h⟩) else 0
    let mR : MvPolynomial (Unit ⊕ Fin (B.cut i)) ℝ := MvPolynomial.X (Sum.inl ())
    have hmem : ∀ r : B.blockIdx i, ∃ q_r : MvPolynomial (Unit ⊕ Fin (B.cut i)) ℚ,
        MvPolynomial.map (algebraMap ℚ ℝ) q_r =
          QuotientGroup.expToMalcev c (fun s ↦ mR * QuotientGroup.malcevToExp c ιZ s) r.1 :=
      fun r ↦ (rat_malcev_ops B).2.1 _ (fun s ↦ Subring.mul_mem _ ⟨_, MvPolynomial.map_X _ _⟩
        ((rat_malcev_ops B).1 _
          (fun a ↦ by
            by_cases h : a.1 < B.cut i
            · simp only [ιZ, h, ↓reduceDIte]; exact ⟨_, MvPolynomial.map_X _ _⟩
            · simp [ιZ, h])
          s)) r.1
    choose q hq using hmem
    have hq_real : ∀ (z : Fin d → ℝ) (m : ℤ) (r : B.blockIdx i),
        B.coordPsi ((QuotientGroup.malcevCoordInv B.basis z) ^ m) r.1 = (m : ℝ) * z r.1 +
          MvPolynomial.eval₂ (algebraMap ℚ ℝ) (Sum.elim (fun _ ↦ (m : ℝ))
            (fun a : Fin (B.cut i) ↦ z ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)) (q r) := by
      intro z m r
      have hpow_real : (QuotientGroup.malcevCoordInv B.basis z) ^ m =
          QuotientGroup.malcevCoordInv B.basis
            (QuotientGroup.expToMalcev c (fun s ↦ (m : ℝ) * QuotientGroup.malcevToExp c z s)) := by
        rw [QuotientGroup.lieExp_malcevToExp B.basis B.strict,
          QuotientGroup.lieExp_malcevToExp B.basis B.strict,
          QuotientGroup.malcevToExp_expToMalcev B.strict, ← lieExp_zsmul_eq, Finset.smul_sum]
        exact congrArg (lieExp (I := 𝓡 d)) (Finset.sum_congr rfl fun s _ ↦ smul_smul _ _ _)
      have htr : LieGroup.truncBefore (B.cut i)
            (fun s ↦ (m : ℝ) * QuotientGroup.malcevToExp c z s) =
          LieGroup.truncBefore (B.cut i) (fun s ↦ (m : ℝ) * QuotientGroup.malcevToExp c
            (LieGroup.truncBefore (B.cut i) z) s) := funext fun s ↦ by
        by_cases hs : s.1 < B.cut i
        · rw [LieGroup.truncBefore_apply_of_lt hs, LieGroup.truncBefore_apply_of_lt hs]
          exact congrArg ((m : ℝ) * ·) (QuotientGroup.malcevToExp_congr_le B.strict fun k hk ↦
            (LieGroup.truncBefore_apply_of_lt (lt_of_le_of_lt hk hs) z).symm)
        · simp [LieGroup.truncBefore_apply_of_le (not_lt.mp hs)]
      rw [hpow_real, B.coordPsi_malcevCoordInv, B.expToMalcev_block_rem hi _ r.2.1 r.2.2,
        htr, B.malcevToExp_block_rem hi z r.2.1 r.2.2, MvPolynomial.eval₂_eq_eval_map, hq]
      let ev := MvPolynomial.aeval (R := ℝ) (Sum.elim (fun _ : Unit ↦ (m : ℝ))
        (fun a : Fin (B.cut i) ↦ z ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩))
      have hm := QuotientGroup.map_expToMalcev ev B.strict
        (fun s ↦ mR * QuotientGroup.malcevToExp c ιZ s) r.1
      have harg : (ev ∘ fun s ↦ mR * QuotientGroup.malcevToExp c ιZ s) =
          fun s ↦ (m : ℝ) * QuotientGroup.malcevToExp c (LieGroup.truncBefore (B.cut i) z) s := by
        ext s
        have hmte_s := QuotientGroup.map_malcevToExp ev B.strict ιZ s
        change ev (QuotientGroup.malcevToExp c ιZ s) =
          QuotientGroup.malcevToExp c (ev ∘ ιZ) s at hmte_s
        simp only [Function.comp_apply, map_mul, hmte_s]
        congr 1
        · simp [ev, mR]
        · congr 1; ext a
          by_cases ha : a.1 < B.cut i
          · rw [LieGroup.truncBefore_apply_of_lt ha]; simp [ev, ιZ, ha]
          · rw [LieGroup.truncBefore_apply_of_le (not_lt.mp ha)]; simp [ev, ιZ, ha]
      rw [harg] at hm
      change MvPolynomial.eval (Sum.elim (fun _ : Unit ↦ (m : ℝ))
          (fun a : Fin (B.cut i) ↦ z ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩))
          (QuotientGroup.expToMalcev c (fun s ↦ mR * QuotientGroup.malcevToExp c ιZ s) r.1) =
        QuotientGroup.expToMalcev (QuotientGroup.malcevStructConst B.basis)
          (fun s ↦ (m : ℝ) * QuotientGroup.malcevToExp c (LieGroup.truncBefore (B.cut i) z) s) r.1
        at hm
      dsimp only [c] at hm ⊢
      conv_rhs => rw [hm, B.expToMalcev_block_rem hi _ r.2.1 r.2.2]
      ring
    refine ⟨q, fun z m r ↦ ?_, hq_real⟩
    have hR := hq_real (fun a ↦ (z a : ℝ)) m r
    rw [← B.malcevProd_coe, ← SubgroupClass.coe_zpow, ← B.coords_eq_coordPsi] at hR
    have hsum_cast : (Sum.elim (fun _ : Unit ↦ (m : ℝ))
        (fun a : Fin (B.cut i) ↦ (z ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ : ℝ))) =
        fun u ↦ ((Sum.elim (fun _ : Unit ↦ (m : ℚ))
          (fun a : Fin (B.cut i) ↦ (z ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ : ℚ)) u : ℚ) : ℝ) :=
      funext fun u ↦ by cases u <;> simp
    rw [hsum_cast, eval₂_ratCast] at hR
    exact_mod_cast hR

/-- Polynomial coordinate Lie group on $\mathbb{R}^d$ induced by an adapted Mal'cev basis `B`. -/
@[ext] structure CoordLieGroup (B : AdaptedMalcevData d G N) where
  /-- Second-kind Mal'cev coordinate tuple in $\mathbb{R}^d$. -/
  coord : Fin d → ℝ

noncomputable instance instGroupCoordLieGroup : Group (CoordLieGroup B) where
  mul x y := ⟨QuotientGroup.malcevMul (QuotientGroup.malcevStructConst B.basis) x.coord y.coord⟩
  one := ⟨0⟩
  inv x := ⟨QuotientGroup.malcevInv (QuotientGroup.malcevStructConst B.basis) x.coord⟩
  mul_assoc x y z := by
    have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
    have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
    let _ : MetricSpace G := metrizableSpaceMetric G
    ext r; refine congrFun (B.malcevCoordInv_bijective.1 ?_) r
    change QuotientGroup.malcevCoordInv B.basis
        (QuotientGroup.malcevMul _ (QuotientGroup.malcevMul _ x.coord y.coord) z.coord) =
      QuotientGroup.malcevCoordInv B.basis
        (QuotientGroup.malcevMul _ x.coord (QuotientGroup.malcevMul _ y.coord z.coord))
    simp only [QuotientGroup.malcevCoordInv_malcevMul B.basis B.strict, mul_assoc]
  one_mul x := by
    ext r; exact congrFun (QuotientGroup.malcevMul_zero_left B.strict
      (QuotientGroup.malcevStructConst_skew B.basis) x.coord) r
  mul_one x := by ext r; exact congrFun (QuotientGroup.malcevMul_zero_right B.strict x.coord) r
  inv_mul_cancel x := by
    ext r; exact congrFun (QuotientGroup.malcevMul_inv_left B.strict
      (QuotientGroup.malcevStructConst_skew B.basis) x.coord) r

instance instTopologicalSpaceCoordLieGroup : TopologicalSpace (CoordLieGroup B) :=
  TopologicalSpace.induced (fun x : CoordLieGroup B ↦ WithLp.toLp 2 x.coord) inferInstance

/-- Homeomorphism between the polynomial coordinate Lie group `CoordLieGroup B` and
$\mathbb{R}^d$. -/
def coordHomeoEuc (B : AdaptedMalcevData d G N) :
    CoordLieGroup B ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 x.coord
  invFun v := ⟨v.ofLp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by convert continuous_id; ext v; rfl)

instance instT2SpaceCoordLieGroup : T2Space (CoordLieGroup B) := (coordHomeoEuc B).symm.t2Space

instance instSecondCountableCoordLieGroup : SecondCountableTopology (CoordLieGroup B) :=
  (coordHomeoEuc B).isInducing.secondCountableTopology

instance instConnectedSpaceCoordLieGroup : ConnectedSpace (CoordLieGroup B) :=
  (coordHomeoEuc B).connectedSpace_iff.mpr inferInstance

instance instSimplyConnectedSpaceCoordLieGroup : SimplyConnectedSpace (CoordLieGroup B) := by
  have : ContractibleSpace (EuclideanSpace ℝ (Fin d)) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨0, ⟨{
      toFun := fun p ↦ (1 - (p.1 : ℝ)) • p.2, continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ by simp, map_one_left := fun _ ↦ by simp }⟩⟩
  exact (coordHomeoEuc B).toHomotopyEquiv.simplyConnectedSpace

noncomputable instance instChartedSpaceCoordLieGroup :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) (CoordLieGroup B) :=
  (coordHomeoEuc B).isOpenEmbedding.singletonChartedSpace

theorem AdaptedMalcevData.contMDiff_malcevCoordInv :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓡 d) ∞ (QuotientGroup.malcevCoordInv B.basis) := by
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hexp : ContMDiff 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) (𝓡 d) ∞
      (lieExp (I := 𝓡 d) (G := G)) := contMDiff_lieExp (I := 𝓡 d)
  have hprod : ∀ (n : ℕ) (fs : Fin n → (Fin d → ℝ) → G),
      (∀ i, ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓡 d) ∞ (fs i)) →
      ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓡 d) ∞ (fun t ↦ (List.ofFn fun i ↦ fs i t).prod) := fun n ↦ by
    induction n with
    | zero => intro _ _; simp only [List.ofFn_zero, List.prod_nil]; exact contMDiff_const
    | succ n ih =>
      intro fs hfs; simp_rw [List.ofFn_succ, List.prod_cons]
      exact (hfs 0).mul (ih (fun i ↦ fs i.succ) fun i ↦ hfs i.succ)
  refine hprod d (fun r t ↦ lieExp (I := 𝓡 d) (t r • B.basis r)) fun r ↦ ?_
  exact hexp.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r).smulRight
    (B.basis r)).contDiff.contMDiff

noncomputable instance instLieGroupCoordLieGroup : LieGroup (𝓡 d) ∞ (CoordLieGroup B) := by
  let _ : IsManifold (𝓡 d) ∞ (CoordLieGroup B) :=
    (coordHomeoEuc B).isOpenEmbedding.isManifold_singleton
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  have hL : ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → ℝ) ∞ (fun x : CoordLieGroup B ↦ x.coord) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff.contMDiff.comp
      (contMDiff_isOpenEmbedding (I := 𝓡 d) (coordHomeoEuc B).isOpenEmbedding)
  have hR : ContMDiff 𝓘(ℝ, Fin d → ℝ) (𝓡 d) ∞ (fun t : Fin d → ℝ ↦ (⟨t⟩ : CoordLieGroup B)) :=
    ((contMDiffOn_isOpenEmbedding_symm (I := 𝓡 d) (coordHomeoEuc B).isOpenEmbedding).comp_contMDiff
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.contMDiff
      (fun t ↦ ⟨⟨t⟩, rfl⟩)).congr fun t ↦ (coordHomeoEuc B).injective
        ((coordHomeoEuc B).isOpenEmbedding.toOpenPartialHomeomorph.right_inv
          ⟨⟨t⟩, Set.mem_univ _, rfl⟩).symm
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have hm : (fun xy : CoordLieGroup B × CoordLieGroup B ↦ xy.1 * xy.2) = fun xy ↦
        ⟨B.coordPsi (QuotientGroup.malcevCoordInv B.basis xy.1.coord *
          QuotientGroup.malcevCoordInv B.basis xy.2.coord)⟩ := funext fun ⟨x, y⟩ ↦ by
      ext r; change QuotientGroup.malcevMul _ x.coord y.coord r = _
      rw [← QuotientGroup.malcevCoordInv_malcevMul B.basis B.strict, B.coordPsi_malcevCoordInv]
    rw [hm]; exact hR.comp (B.contMDiff_coordPsi.comp
      ((B.contMDiff_malcevCoordInv.comp (hL.comp contMDiff_fst)).mul
        (B.contMDiff_malcevCoordInv.comp (hL.comp contMDiff_snd))))
  · have hi : (fun x : CoordLieGroup B ↦ x⁻¹) = fun x ↦
        ⟨B.coordPsi (QuotientGroup.malcevCoordInv B.basis x.coord)⁻¹⟩ := funext fun x ↦ by
      ext r; change QuotientGroup.malcevInv _ x.coord r = _
      rw [← QuotientGroup.malcevCoordInv_malcevInv B.basis B.strict, B.coordPsi_malcevCoordInv]
    rw [hi]; exact hR.comp (B.contMDiff_coordPsi.comp (B.contMDiff_malcevCoordInv.comp hL).inv)

/-- Smooth Lie-group isomorphism $G \simeq_* \mathrm{CoordLieGroup}(B)$ identifying `N` with
$\mathbb{Z}^d$. -/
noncomputable def AdaptedMalcevData.coordLieGroupEquiv : G ≃* CoordLieGroup B where
  toFun g := ⟨B.coordPsi g⟩
  invFun x := QuotientGroup.malcevCoordInv B.basis x.coord
  left_inv g := B.malcevCoordInv_coordPsi g
  right_inv x := by ext r; exact congrFun (B.coordPsi_malcevCoordInv x.coord) r
  map_mul' g h := by
    have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
    have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
    let _ : MetricSpace G := metrizableSpaceMetric G
    ext r; conv_lhs => rw [← B.malcevCoordInv_coordPsi g, ← B.malcevCoordInv_coordPsi h,
      ← QuotientGroup.malcevCoordInv_malcevMul B.basis B.strict, B.coordPsi_malcevCoordInv]
    rfl

theorem AdaptedMalcevData.isNilpotent_coordLieGroup : Group.IsNilpotent (CoordLieGroup B) :=
  Group.nilpotent_of_mulEquiv B.coordLieGroupEquiv

theorem AdaptedMalcevData.coordLattice_isUniformLattice [N.IsUniformLattice] :
    let L : Subgroup (CoordLieGroup B) := N.map B.coordLieGroupEquiv.toMonoidHom
    L.IsUniformLattice ∧
      ∀ x : CoordLieGroup B, x ∈ L ↔ ∀ r : Fin d, ∃ z : ℤ, x.coord r = (z : ℝ) := by
  have heq : ∀ x : CoordLieGroup B,
      x ∈ N.map B.coordLieGroupEquiv.toMonoidHom ↔ ∀ r : Fin d, ∃ z : ℤ, x.coord r = (z : ℝ) := by
    intro x; rw [Subgroup.mem_map]; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨g, hg, rfl⟩; rw [← SetLike.mem_coe, B.lattice_eq] at hg
      obtain ⟨_, ⟨z, rfl⟩, hgz⟩ := hg
      exact fun r ↦ ⟨z r, by change B.coordPsi g r = _; rw [← hgz, B.coordPsi_malcevCoordInv]⟩
    · choose z hz using hx
      refine ⟨QuotientGroup.malcevCoordInv B.basis (fun r ↦ (z r : ℝ)), ?_, ?_⟩
      · rw [← SetLike.mem_coe, B.lattice_eq]; exact ⟨_, ⟨z, rfl⟩, rfl⟩
      · ext r; change B.coordPsi _ r = x.coord r; rw [B.coordPsi_malcevCoordInv, hz r]
  let e : G ≃ₜ* CoordLieGroup B :=
    { toMulEquiv := B.coordLieGroupEquiv
      continuous_toFun := continuous_induced_rng.mpr (by
        change Continuous (fun g ↦ WithLp.toLp 2 (B.coordPsi g))
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
          B.contMDiff_coordPsi.continuous)
      continuous_invFun := B.contMDiff_malcevCoordInv.continuous.comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous.comp
          (coordHomeoEuc B).continuous) }
  exact ⟨Subgroup.instIsUniformLatticeMapContinuousMulEquiv e N, heq⟩

end AdaptedProperties

end IsolatorsAndTheorem31

end Papers.arxiv_2304_04438
