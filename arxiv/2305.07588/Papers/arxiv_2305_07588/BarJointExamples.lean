module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joannes Vermant, Klara Stokes, "Structural
   rigidity and flexibility using graphs of groups", arXiv:2305.07588 (v3),
   https://arxiv.org/abs/2305.07588v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07588.BarJointFrameworks
public import Papers.arxiv_2305_07588.ConnectivitySections

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Bar-Joint Framework Examples, Maxwell Bounds, and the 3D Double Banana

Formalizes the Section 3.2 planar triangle example and Section 4.1.2 (Maxwell bound, sparsity
specialization, and the 3D double banana example) of Vermant and Stokes (`arXiv:2305.07588v3`).

## Main declarations

* `triangleGraph`, `triangleConfig`, `isInfinitesimallyRigid_triangle`,
  `isInfinitesimallyRigid_barJointRealisation_triangle` (Section 3.2 Example, L490–555).
* `barJoint_maxwell_bound`, `barJoint_sparsity_bound` (Section 4.1.2, L1040–1055).
* `doubleBananaGraph`, `card_edgeSet_doubleBananaGraph`, `doubleBananaGraph_maxwell_sparse`,
  `doubleBananaConfig`, `isDisconnectingSet_doubleBananaGraph`,
  `not_isLocallyRigid_barJointRealisation_doubleBanana`,
  `not_isFlexLocallyRigid_doubleBanana` (Example `Example_banana`, L1056–1085).

## Source correspondence

Corresponds to Section 3.2 Example (L490–555) and Section 4.1.2 (L1040–1085) of
`arXiv:2305.07588v3` (`First_revision27August2024.tex`).

## Formalization Notes

None.
-/

public section

open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator Topology
open Matrix TauCeti.Lie

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace Papers.arxiv_2305_07588

/-! ### Section 3.2 Example: Triangle in $\mathbb{R}^2$ (L490–555) -/

section TriangleExample

/-- The triangle graph $K_3$ on `Fin 3` (Section 3.2, L490–491). -/
def triangleGraph : SimpleGraph (Fin 3) := ⊤

theorem triangleGraph_def : triangleGraph = (⊤ : SimpleGraph (Fin 3)) := by rfl

/-- The planar triangle configuration $p(v_1) = (0, 0), p(v_2) = (1, 0), p(v_3) = (0, 1)$
(Section 3.2, L491). -/
def triangleConfig : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

theorem triangleConfig_def :
    triangleConfig = ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  rfl

/-- Adjacent vertices of `triangleConfig` have distinct positions. -/
theorem triangleConfig_ne_of_adj {v w : Fin 3} (h : triangleGraph.Adj v w) :
    triangleConfig v ≠ triangleConfig w := fun heq ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
  fin_cases v <;> fin_cases w <;> simp [triangleConfig, triangleGraph] at h h0 h1

/-- The vertices of `triangleConfig` affinely span $\mathbb{R}^2$. -/
theorem affineSpan_range_triangleConfig :
    affineSpan ℝ (Set.range triangleConfig) = ⊤ := by
  have hdir : (affineSpan ℝ (Set.range triangleConfig)).direction = ⊤ := by
    rw [EuclideanGeometry.direction_affineSpan_range_eq_span_sub triangleConfig 0, eq_top_iff]
    intro x _
    rw [show x = x 0 • (triangleConfig 1 - triangleConfig 0) +
        x 1 • (triangleConfig 2 - triangleConfig 0) by ext i; fin_cases i <;> simp [triangleConfig]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  rw [eq_top_iff]; intro x _
  have hmem : x -ᵥ triangleConfig 0 ∈ (affineSpan ℝ (Set.range triangleConfig)).direction :=
    hdir ▸ Submodule.mem_top
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hmem
    (mem_affineSpan ℝ ⟨0, rfl⟩)

/-- Section 3.2 Example (L490–555): the planar triangle framework is infinitesimally rigid. -/
theorem isInfinitesimallyRigid_triangle :
    EuclideanGeometry.IsInfinitesimallyRigid triangleGraph triangleConfig :=
  EuclideanGeometry.isInfinitesimallyRigid_top_of_affineSpan_eq_top triangleConfig
    affineSpan_range_triangleConfig

/-- Section 3.2 Example (L490–555): the graph-of-groups realisation $\rho_p(K_3)$ associated to
the planar triangle is infinitesimally rigid. -/
theorem isInfinitesimallyRigid_barJointRealisation_triangle :
    IsInfinitesimallyRigid 𝓘(ℝ, EuclideanLieModel 2)
      (barJointRealisation triangleGraph triangleConfig) :=
  (isInfinitesimallyRigid_barJointRealisation_iff triangleGraph
    (fun _ _ h ↦ triangleConfig_ne_of_adj h)).mpr isInfinitesimallyRigid_triangle

end TriangleExample

/-! ### Section 4.1.2: Maxwell Bound and Sparsity Specialization (L1040–1055) -/

section MaxwellAndSparsity

private theorem choose_succ_sub_choose (n : ℕ) :
    ((n + 1).choose 2 : ℤ) - (n.choose 2 : ℤ) = (n : ℤ) := by
  have h : (n + 1).choose 2 = n + n.choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ n 1
  omega

private theorem choose_succ_sub_choose_pred {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1).choose 2 : ℤ) - ((n - 1).choose 2 : ℤ) = 2 * (n : ℤ) - 1 := by
  rcases n with _ | k
  · omega
  · have h1 := choose_succ_sub_choose (k + 1)
    have h2 := choose_succ_sub_choose k
    push_cast at h1 h2 ⊢; linarith

private theorem finiteDim_homogLie (n : ℕ) :
    FiniteDimensional ℝ
      (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel n) (HomogeneousEuclideanGroup n)) := by
  let _ : BoundarylessManifold 𝓘(ℝ, EuclideanLieModel n) (HomogeneousEuclideanGroup n) :=
    ContMDiffMul.boundarylessManifold
  exact finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

private theorem finrank_lieSubalgebra_barJoint_vertex {V : Type*} {d : ℕ} (Γ : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) (v : V) :
    Module.finrank ℝ
        (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
          (Sum.inl (Sum.inl v))) = d.choose 2 := by
  have hEq : (barJointRealisation Γ p).subgroupAt (Sum.inl (Sum.inl v)) =
      ⨅ _ : Unit, MulAction.stabilizer (HomogeneousEuclideanGroup d) (p v) := by simp
  rw [lieSubalgebraAt_apply, hEq]
  have hfin := finrank_lieSubalgebra_iInf_stabilizer (fun _ : Unit ↦ p v)
  have hdir : Module.finrank ℝ (affineSpan ℝ (Set.range fun _ : Unit ↦ p v)).direction = 0 := by
    rw [EuclideanGeometry.direction_affineSpan_range_eq_span_sub _ (),
      show Set.range (fun _ : Unit ↦ p v - p v) = {0} by ext z; simp [sub_self],
      Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
  rwa [hdir, Nat.sub_zero] at hfin

private theorem finrank_lieSubalgebra_barJoint_edge {V : Type*} {d : ℕ} (Γ : SimpleGraph V)
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : ∀ ⦃v w : V⦄, Γ.Adj v w → p v ≠ p w)
    (e : Γ.edgeSet) :
    Module.finrank ℝ
        (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)
          (Sum.inl (Sum.inr e))) = (d - 1).choose 2 := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ v w =>
    have hEq : (barJointRealisation Γ p).subgroupAt (Sum.inl (Sum.inr ⟨s(v, w), he⟩)) =
        ⨅ i : Fin 2, MulAction.stabilizer (HomogeneousEuclideanGroup d) (![p v, p w] i) := by
      rw [Realisation.subgroupAt_inl, barJointRealisation_subgroup_edge_eq_inf Γ p rfl]
      ext g; simp only [Subgroup.mem_inf, Subgroup.mem_iInf]
      exact ⟨fun ⟨hv, hw⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
    rw [lieSubalgebraAt_apply, hEq]
    have hfin := finrank_lieSubalgebra_iInf_stabilizer ![p v, p w]
    have hdir : Module.finrank ℝ (affineSpan ℝ (Set.range ![p v, p w])).direction = 1 := by
      rw [EuclideanGeometry.direction_affineSpan_range_eq_span_sub ![p v, p w] 0,
        show Set.range (fun i : Fin 2 ↦ (![p v, p w] i) - (![p v, p w] 0)) = {0, p w - p v} by
          ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [left; right] <;> simpa using hi.symm, fun h ↦ by
            rcases h with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]⟩,
        Submodule.span_insert_zero]
      exact finrank_span_singleton (sub_ne_zero.mpr (hp he).symm)
    rwa [hdir] at hfin

private theorem card_incidence_simpleGraph {V : Type*} (Γ : SimpleGraph V)
    [Finite V] [Fintype Γ.edgeSet] [Fintype (Incidence (simpleGraphToIncidenceHypergraph Γ))] :
    Fintype.card (Incidence (simpleGraphToIncidenceHypergraph Γ)) =
      2 * Fintype.card Γ.edgeSet := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have h1 : Fintype.card (Incidence (simpleGraphToIncidenceHypergraph Γ)) =
      ∑ e : Γ.edgeSet, Fintype.card { v : V // v ∈ (e : Sym2 V) } := by
    let eqv : Incidence (simpleGraphToIncidenceHypergraph Γ) ≃
        (e : Γ.edgeSet) × { v : V // v ∈ (e : Sym2 V) } :=
      { toFun := fun i ↦ ⟨i.edge, ⟨i.vertex,
          (simpleGraphToIncidenceHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem⟩⟩
        invFun := fun x ↦
          ⟨x.2.1, x.1, (simpleGraphToIncidenceHypergraph_inc Γ x.2.1 x.1).mpr x.2.2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_sigma]
  have h2 : ∀ e : Γ.edgeSet, Fintype.card { v : V // v ∈ (e : Sym2 V) } = 2 := by
    intro ⟨e, he⟩; induction e using Sym2.ind with
    | _ v w =>
      have hne : v ≠ w := Γ.ne_of_adj he
      let eqv : { u : V // u ∈ s(v, w) } ≃ Bool :=
        { toFun := fun u ↦ decide (u.1 = v)
          invFun := fun b ↦ if b then ⟨v, by simp⟩ else ⟨w, by simp⟩
          left_inv := fun ⟨u, hu⟩ ↦ by
            rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp [hne.symm]
          right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
      rw [Fintype.card_congr eqv, Fintype.card_bool]
  rw [h1, Finset.sum_congr rfl fun e _ ↦ h2 e, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

private theorem barJoint_maxwell_dims {V : Type*} {d : ℕ} (Γ : SimpleGraph V)
    {p : V → EuclideanSpace ℝ (Fin d)} (hd : 1 ≤ d) (hp : ∀ ⦃v w : V⦄, Γ.Adj v w → p v ≠ p w) :
    (∀ v : V, (Module.finrank ℝ (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d)
        (barJointRealisation Γ p) (Sum.inl (Sum.inl v))) : ℤ) =
      (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
        (HomogeneousEuclideanGroup d)) : ℤ) - (d : ℤ)) ∧
    (∀ e : Γ.edgeSet, (Module.finrank ℝ (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d)
        (barJointRealisation Γ p) (Sum.inl (Sum.inr e))) : ℤ) =
      (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
        (HomogeneousEuclideanGroup d)) : ℤ) - (2 * (d : ℤ) - 1)) ∧
    (∀ i : Incidence (simpleGraphToIncidenceHypergraph Γ),
      (Module.finrank ℝ (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d)
        (barJointRealisation Γ p) (Sum.inr i)) : ℤ) =
      (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
        (HomogeneousEuclideanGroup d)) : ℤ) - (d : ℤ) - (2 * (d : ℤ) - 1) + (d : ℤ)) :=
  ⟨fun v ↦ by
      rw [finrank_homogeneousEuclideanLieAlgebra, finrank_lieSubalgebra_barJoint_vertex Γ p v]
      linarith [choose_succ_sub_choose d],
   fun e ↦ by
      rw [finrank_homogeneousEuclideanLieAlgebra, finrank_lieSubalgebra_barJoint_edge Γ hp e]
      linarith [choose_succ_sub_choose_pred hd],
   fun i ↦ by
      rw [lieSubalgebraAt_inr_barJoint Γ p i, finrank_homogeneousEuclideanLieAlgebra,
        finrank_lieSubalgebra_barJoint_edge Γ hp i.edge]
      linarith [choose_succ_sub_choose_pred hd]⟩

/-- Section 4.1.2 (L1042–1045): Maxwell lower bound for bar-joint realisations $\rho_p(\Gamma)$:
$d|V| + (2d - 1)|E| - d|I| = d|V| - |E| \le \dim(\pi(A))$. -/
theorem barJoint_maxwell_bound {V : Type*} [Fintype V] {d : ℕ} (Γ : SimpleGraph V)
    [Fintype Γ.edgeSet] {p : V → EuclideanSpace ℝ (Fin d)} (hd : 1 ≤ d)
    (hp : ∀ ⦃v w : V⦄, Γ.Adj v w → p v ≠ p w) :
    (d : ℤ) * (Fintype.card V : ℤ) - (Fintype.card Γ.edgeSet : ℤ) ≤
      Module.finrank ℝ
        (lieInfMotionSpace 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p)) := by
  classical
  let _ : Fintype (Incidence (simpleGraphToIncidenceHypergraph Γ)) := Fintype.ofFinite _
  have := finiteDim_homogLie d
  obtain ⟨hdimV, hdimE, _⟩ := barJoint_maxwell_dims Γ hd hp
  have hquot : ∀ x, (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
        (HomogeneousEuclideanGroup d) ⧸
      lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) x) : ℤ) =
      (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
        (HomogeneousEuclideanGroup d)) : ℤ) -
      (Module.finrank ℝ (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d)
        (barJointRealisation Γ p) x) : ℤ) := fun x ↦ by
    have hq := Submodule.finrank_quotient_add_finrank
      (lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) x)
    linarith [show (Module.finrank ℝ _ : ℤ) + (Module.finrank ℝ _ : ℤ) =
      (Module.finrank ℝ _ : ℤ) from by exact_mod_cast hq]
  have hmax := maxwellincLie_const_codim (I := 𝓘(ℝ, EuclideanLieModel d))
    (k₁ := (d : ℤ)) (k₂ := 2 * (d : ℤ) - 1) (lam := (d : ℤ)) (barJointRealisation Γ p)
    (fun v ↦ by rw [hquot, hdimV v]; ring) (fun e ↦ by rw [hquot, hdimE e]; ring)
    (fun i ↦ by rw [lieSubalgebraAt_inr_barJoint Γ p i, hquot, hdimE i.edge]; ring)
  have hcardI : (Fintype.card (Incidence (simpleGraphToIncidenceHypergraph Γ)) : ℤ) =
      2 * (Fintype.card Γ.edgeSet : ℤ) := by exact_mod_cast card_incidence_simpleGraph Γ
  rw [hcardI] at hmax; linarith

/-- Section 4.1.2 (L1046–1054): specialization of Theorem `sparsity` to minimally infinitesimally
rigid bar-joint frameworks: for any vertex subset $V' \subseteq V$ whose induced edges $E(V')$
have trivial common stabilizer Lie algebra $\bigcap_{e \in E(V')} \mathfrak{h}_e = 0$,
$|E(V')| \le d|V'| - \binom{d + 1}{2}$. -/
theorem barJoint_sparsity_bound {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (Γ : SimpleGraph V) [Fintype Γ.edgeSet]
    [Fintype (Incidence (simpleGraphToIncidenceHypergraph Γ))]
    {p : V → EuclideanSpace ℝ (Fin d)} (hd : 1 ≤ d)
    (hp : ∀ ⦃v w : V⦄, Γ.Adj v w → p v ≠ p w)
    (hrigid : IsInfinitesimallyRigid 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p))
    (htight : (Fintype.card Γ.edgeSet : ℤ) =
      (d : ℤ) * (Fintype.card V : ℤ) - ((d + 1).choose 2 : ℤ))
    (V' : Finset V)
    (hbot : (⨅ i ∈ (Finset.univ.filter fun i : Incidence (simpleGraphToIncidenceHypergraph Γ) ↦
        ∀ u : V, u ∈ (i.edge : Sym2 V) → u ∈ V'),
      lieSubalgebraAt 𝓘(ℝ, EuclideanLieModel d) (barJointRealisation Γ p) (Sum.inr i)) = ⊥) :
    ((Finset.univ.filter fun e : Γ.edgeSet ↦ ∀ u : V, u ∈ (e : Sym2 V) → u ∈ V').card : ℤ) ≤
      (d : ℤ) * (V'.card : ℤ) - ((d + 1).choose 2 : ℤ) := by
  classical
  obtain ⟨hdimV, hdimE, hdimI⟩ := barJoint_maxwell_dims Γ hd hp
  have hcardI : (Fintype.card (Incidence (simpleGraphToIncidenceHypergraph Γ)) : ℤ) =
      2 * (Fintype.card Γ.edgeSet : ℤ) := by exact_mod_cast card_incidence_simpleGraph Γ
  have htight' : (d : ℤ) * (Fintype.card (Incidence (simpleGraphToIncidenceHypergraph Γ)) : ℤ) =
      (d : ℤ) * (Fintype.card V : ℤ) + (2 * (d : ℤ) - 1) * (Fintype.card Γ.edgeSet : ℤ) -
        (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, EuclideanLieModel d)
          (HomogeneousEuclideanGroup d)) : ℤ) := by
    rw [hcardI, finrank_homogeneousEuclideanLieAlgebra]; linarith
  set E' : Finset Γ.edgeSet :=
    Finset.univ.filter fun e : Γ.edgeSet ↦ ∀ u : V, u ∈ (e : Sym2 V) → u ∈ V'
  set I' : Finset (Incidence (simpleGraphToIncidenceHypergraph Γ)) :=
    Finset.univ.filter fun i ↦ ∀ u : V, u ∈ (i.edge : Sym2 V) → u ∈ V'
  have hsp := sparsity (I := 𝓘(ℝ, EuclideanLieModel d)) hdimV hdimE hdimI hrigid htight' I' hbot
  rw [finrank_homogeneousEuclideanLieAlgebra] at hsp
  have hV_sub : I'.image Incidence.vertex ⊆ V' := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2 i.vertex
      ((simpleGraphToIncidenceHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem)
  have hE_eq : I'.image Incidence.edge = E' := by
    ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, I', E']
    refine ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun he ↦ ?_⟩
    rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with
    | _ v w =>
      exact ⟨⟨v, ⟨s(v, w), he₀⟩, (simpleGraphToIncidenceHypergraph_inc Γ v _).mpr (by simp)⟩,
        he, rfl⟩
  have hI'_card : I'.card = 2 * E'.card := by
    have hfib : I'.card = ∑ e ∈ E', (I'.filter fun i ↦ i.edge = e).card :=
      Finset.card_eq_sum_card_fiberwise fun i hi ↦ hE_eq ▸ Finset.mem_image_of_mem Incidence.edge hi
    have htwo : ∀ e ∈ E', (I'.filter fun i ↦ i.edge = e).card = 2 := by
      intro ⟨e₀, he₀⟩ he; induction e₀ using Sym2.ind with
      | _ v w =>
        have hbij : (I'.filter fun i ↦ i.edge = ⟨s(v, w), he₀⟩).card = ({v, w} : Finset V).card :=
          Finset.card_bij (fun i _ ↦ i.vertex)
            (fun i hi ↦ by
              have hmem := (simpleGraphToIncidenceHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem
              rw [(Finset.mem_filter.mp hi).2] at hmem; simpa [Sym2.mem_iff] using hmem)
            (fun i₁ hi₁ i₂ hi₂ hv ↦ Incidence.ext hv
              ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm))
            (fun u hu ↦ ⟨⟨u, ⟨s(v, w), he₀⟩,
              (simpleGraphToIncidenceHypergraph_inc Γ u _).mpr (by simpa [Sym2.mem_iff] using hu)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp he).2⟩, rfl⟩, rfl⟩)
        rw [hbij, Finset.card_pair (Γ.ne_of_adj he₀)]
    rw [hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hV_le : ((I'.image Incidence.vertex).card : ℤ) ≤ (V'.card : ℤ) :=
    Int.ofNat_le.mpr (Finset.card_le_card hV_sub)
  have hI'_z : (I'.card : ℤ) = 2 * (E'.card : ℤ) := by exact_mod_cast hI'_card
  have hE'_z : ((I'.image Incidence.edge).card : ℤ) = (E'.card : ℤ) := by rw [hE_eq]
  rw [hI'_z, hE'_z] at hsp; nlinarith [show (0 : ℤ) ≤ (d : ℤ) by omega]

end MaxwellAndSparsity

/-! ### Example `Example_banana`: The 3D Double Banana Framework (L1056–1085) -/

section DoubleBananaExample

/-- Adjacency predicate for the double banana graph on `Fin 8` (Fig. `fig:banana`, L1058–1072):
hinge vertices `0 = v`, `1 = w`, first banana `{2, 3, 4}`, second banana `{5, 6, 7}`. -/
def doubleBananaAdj (i j : Fin 8) : Bool :=
  i ≠ j &&
  !((i == 0 && j == 1) || (i == 1 && j == 0)) &&
  (((i.val ≤ 4) && (j.val ≤ 4)) ||
    ((i == 0 || i == 1 || 5 ≤ i.val) && (j == 0 || j == 1 || 5 ≤ j.val)))

/-- The double banana graph on `Fin 8` (Fig. `fig:banana`, L1056–1085). -/
def doubleBananaGraph : SimpleGraph (Fin 8) where
  Adj i j := doubleBananaAdj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelDoubleBananaGraph : DecidableRel doubleBananaGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (doubleBananaAdj i j = true))

/-- The double banana graph has $|E| = 18 = 3|V| - 6$ edges (L1080). -/
theorem card_edgeSet_doubleBananaGraph :
    Fintype.card doubleBananaGraph.edgeSet = 18 := by
  decide

private theorem doubleBanana_nat_bound {t h a b ea eb e : ℕ}
    (ht : t + h = a + b) (hh : h ≤ 2) (ha : a ≤ 5) (hb : b ≤ 5) (hha : h ≤ a) (hhb : h ≤ b)
    (he3 : 3 ≤ e) (he : e ≤ ea + eb)
    (hea : ea ≤ a.choose 2 - if h = 2 then 1 else 0)
    (heb : eb ≤ b.choose 2 - if h = 2 then 1 else 0)
    (ha_lt5 : h < 2 → a ≤ 4) (hb_lt5 : h < 2 → b ≤ 4) : e ≤ 3 * t - 6 := by
  have h1 : ∀ n : ℕ, n ≤ 5 → n.choose 2 - 1 ≤ 3 * n - 6 := fun n hn ↦ by
    interval_cases n <;> decide
  by_cases h2 : h = 2
  · simp only [h2, ↓reduceIte] at hea heb; have := h1 a ha; have := h1 b hb; omega
  · simp only [h2, ↓reduceIte, Nat.sub_zero] at hea heb
    have ha4 : a ≤ 4 := ha_lt5 (by omega)
    have hb4 : b ≤ 4 := hb_lt5 (by omega)
    have hch : ∀ n : ℕ, n ≤ 4 → n.choose 2 ≤ 3 * n - 6 ∨ n ≤ 2 := fun n hn ↦ by
      interval_cases n <;> decide
    have h01 : ∀ n : ℕ, n ≤ 1 → n.choose 2 = 0 := fun n hn ↦ by interval_cases n <;> decide
    have hle1 : ∀ n : ℕ, n ≤ 2 → n.choose 2 ≤ 1 := fun n hn ↦ by interval_cases n <;> decide
    rcases hch a ha4 with _ | ha2 <;> rcases hch b hb4 with _ | hb2
    · omega
    · have := hle1 b hb2; by_cases hb0 : b ≤ 1 <;> [have := h01 b hb0; skip] <;> omega
    · have := hle1 a ha2; by_cases ha0 : a ≤ 1 <;> [have := h01 a ha0; skip] <;> omega
    · have := hle1 a ha2; have := hle1 b hb2; omega

private theorem doubleBanana_induced_card_le (T : Finset (Fin 8))
    (h3 : 3 ≤ (Finset.univ.filter fun e : doubleBananaGraph.edgeSet ↦
      ∀ v : Fin 8, v ∈ (e : Sym2 (Fin 8)) → v ∈ T).card) :
    (Finset.univ.filter fun e : doubleBananaGraph.edgeSet ↦
      ∀ v : Fin 8, v ∈ (e : Sym2 (Fin 8)) → v ∈ T).card ≤ 3 * T.card - 6 := by
  let E_T : Finset doubleBananaGraph.edgeSet := Finset.univ.filter fun e ↦
    ∀ v : Fin 8, v ∈ (e : Sym2 (Fin 8)) → v ∈ T
  let A : Finset (Fin 8) := T.filter fun v ↦ v.val ≤ 4
  let B : Finset (Fin 8) := T.filter fun v ↦ v = 0 ∨ v = 1 ∨ 5 ≤ v.val
  let H : Finset (Fin 8) := T.filter fun v ↦ v = 0 ∨ v = 1
  have hT_card : T.card + H.card = A.card + B.card := by
    have hunion : A ∪ B = T := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ by
        by_cases h4 : x.val ≤ 4 <;> [exact Or.inl ⟨hx, h4⟩; exact Or.inr ⟨hx, by omega⟩]⟩
    have hinter : A ∩ B = H := by
      ext x; simp only [A, B, H, Finset.mem_inter, Finset.mem_filter]
      refine ⟨fun ⟨⟨hx, h4⟩, ⟨_, h⟩⟩ ↦ ⟨hx, by rcases h with rfl | rfl | h5 <;> simp_all; omega⟩,
        fun ⟨hx, h⟩ ↦ by rcases h with rfl | rfl <;> simp [hx]⟩
    rw [← hunion, ← hinter, Finset.card_union_add_card_inter]
  have hH_le : H.card ≤ 2 :=
    (Finset.card_le_card (t := ({0, 1} : Finset (Fin 8))) fun x hx ↦ by
      rcases (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp).trans (by decide)
  have hA_le5 : A.card ≤ 5 :=
    (Finset.card_le_card (t := Finset.univ.filter fun v : Fin 8 ↦ v.val ≤ 4) fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩).trans (by decide)
  have hB_le5 : B.card ≤ 5 :=
    (Finset.card_le_card (t := Finset.univ.filter fun v : Fin 8 ↦ v = 0 ∨ v = 1 ∨ 5 ≤ v.val)
      fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩).trans
      (by decide)
  let EA : Finset doubleBananaGraph.edgeSet :=
    E_T.filter fun e ↦ ∀ v : Fin 8, v ∈ (e : Sym2 (Fin 8)) → v.val ≤ 4
  let EB : Finset doubleBananaGraph.edgeSet :=
    E_T.filter fun e ↦ ∀ v : Fin 8, v ∈ (e : Sym2 (Fin 8)) → v = 0 ∨ v = 1 ∨ 5 ≤ v.val
  have hE_le : E_T.card ≤ EA.card + EB.card := by
    refine (Finset.card_le_card (t := EA ∪ EB) fun e he ↦ ?_).trans (Finset.card_union_le EA EB)
    rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with
    | _ x y =>
      have hsplit : ∀ a b : Fin 8, doubleBananaAdj a b = true →
          (a.val ≤ 4 ∧ b.val ≤ 4) ∨
          ((a = 0 ∨ a = 1 ∨ 5 ≤ a.val) ∧ (b = 0 ∨ b = 1 ∨ 5 ≤ b.val)) := by decide
      rw [Finset.mem_union]
      rcases hsplit x y he₀ with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨he, fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨he, fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩)
  have hbound : ∀ (S : Finset (Fin 8)) (F : Finset doubleBananaGraph.edgeSet),
      (∀ e ∈ F, ∀ v : Fin 8, v ∈ (e : Sym2 (Fin 8)) → v ∈ S) →
      F.card ≤ S.card.choose 2 - if (0 : Fin 8) ∈ S ∧ (1 : Fin 8) ∈ S then 1 else 0 := by
    intro S F hFS
    let emb : doubleBananaGraph.edgeSet ↪ Finset (Fin 8) :=
      ⟨fun e ↦ Finset.univ.filter (fun v : Fin 8 ↦ v ∈ (e : Sym2 (Fin 8))), by
        intro ⟨e₁, _⟩ ⟨e₂, _⟩ h; apply Subtype.ext
        induction e₁ using Sym2.ind with
        | _ a b =>
          induction e₂ using Sym2.ind with | _ c d => ext u; simpa using congrArg (u ∈ ·) h⟩
    have hemb : ∀ (a b : Fin 8) (he₀ : s(a, b) ∈ doubleBananaGraph.edgeSet),
        emb ⟨s(a, b), he₀⟩ = {a, b} := fun a b he₀ ↦ by
      ext u; change u ∈ Finset.univ.filter (fun v : Fin 8 ↦ v ∈ s(a, b)) ↔ _; simp [Sym2.mem_iff]
    have himg : F.map emb ⊆ S.powersetCard 2 := fun s hs ↦ by
      rcases Finset.mem_map.mp hs with ⟨⟨e₀, he₀⟩, heF, rfl⟩
      rw [Finset.mem_powersetCard]; induction e₀ using Sym2.ind with
      | _ a b =>
        rw [hemb a b he₀]
        exact ⟨fun u hu ↦ hFS ⟨s(a, b), he₀⟩ heF u (by simpa [Sym2.mem_iff] using hu),
          Finset.card_pair (doubleBananaGraph.ne_of_adj he₀)⟩
    split_ifs with h01
    · have h01_mem : ({0, 1} : Finset (Fin 8)) ∈ S.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with rfl | h1
          · exact h01.1
          · exact (Finset.mem_singleton.mp h1) ▸ h01.2, by decide⟩
      have h01_not : ({0, 1} : Finset (Fin 8)) ∉ F.map emb := fun h ↦ by
        rcases Finset.mem_map.mp h with ⟨⟨e₀, he₀⟩, _, heq⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          rw [hemb a b he₀] at heq
          have he01 : s(a, b) = s((0 : Fin 8), 1) := by
            ext u; simpa [Sym2.mem_iff] using congrArg (u ∈ ·) heq
          exact absurd (he01 ▸ he₀) (by decide)
      have hc := Finset.card_le_card (Finset.subset_erase.mpr ⟨himg, h01_not⟩)
      rwa [Finset.card_map, Finset.card_erase_of_mem h01_mem, Finset.card_powersetCard] at hc
    · have hc := Finset.card_le_card himg
      rw [Finset.card_map, Finset.card_powersetCard] at hc; simpa using hc
  have hEA := hbound A EA fun e he v hv ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 v hv, (Finset.mem_filter.mp he).2 v hv⟩
  have hEB := hbound B EB fun e he v hv ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 v hv, (Finset.mem_filter.mp he).2 v hv⟩
  have hH_iff : H.card = 2 ↔ (0 : Fin 8) ∈ T ∧ (1 : Fin 8) ∈ T := by
    refine ⟨fun h2 ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · have heq : H = {0, 1} := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by rcases (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp)
        (by rw [h2]; decide)
      exact ⟨(Finset.mem_filter.mp (heq ▸ (by decide : (0 : Fin 8) ∈ ({0, 1} : Finset _)))).1,
        (Finset.mem_filter.mp (heq ▸ (by decide : (1 : Fin 8) ∈ ({0, 1} : Finset _)))).1⟩
    · have heq : H = {0, 1} := by
        ext x; simp only [H, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨And.right, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      rw [heq]; decide
  have h01A : ((0 : Fin 8) ∈ A ∧ (1 : Fin 8) ∈ A) ↔ H.card = 2 := by rw [hH_iff]; simp [A]
  have h01B : ((0 : Fin 8) ∈ B ∧ (1 : Fin 8) ∈ B) ↔ H.card = 2 := by rw [hH_iff]; simp [B]
  simp only [h01A] at hEA; simp only [h01B] at hEB
  have hlt4 : ∀ (X C : Finset (Fin 8)), X ⊆ H ∪ C → C.card = 3 → H.card < 2 → X.card ≤ 4 :=
    fun X C hsub hC hlt ↦ (Finset.card_le_card hsub).trans
      ((Finset.card_union_le H C).trans (by omega))
  exact doubleBanana_nat_bound hT_card hH_le hA_le5 hB_le5
    (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by
      rcases (Finset.mem_filter.mp hx).2 with rfl | rfl <;> decide⟩)
    (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by
      rcases (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp⟩)
    h3 hE_le hEA hEB
    (hlt4 A {2, 3, 4} (fun x hx ↦ by
      rw [Finset.mem_union]; rcases Finset.mem_filter.mp hx with ⟨_, _⟩
      fin_cases x <;> simp_all [H]) (by decide))
    (hlt4 B {5, 6, 7} (fun x hx ↦ by
      rw [Finset.mem_union]; rcases Finset.mem_filter.mp hx with ⟨_, _⟩
      fin_cases x <;> simp_all [H]) (by decide))

/-- The double banana graph satisfies the 3D Maxwell sparsity condition $|F| \le 3|V(F)| - 6$ for
every edge subset $F \subseteq E$ with $|F| \ge 3$ (L1081). -/
theorem doubleBananaGraph_maxwell_sparse (F : Finset doubleBananaGraph.edgeSet)
    (hF : 3 ≤ F.card) :
    F.card ≤
      3 * (Finset.univ.filter fun v : Fin 8 ↦ ∃ e ∈ F, v ∈ (e : Sym2 (Fin 8))).card - 6 := by
  let S : Finset (Fin 8) := Finset.univ.filter fun v : Fin 8 ↦ ∃ e ∈ F, v ∈ (e : Sym2 (Fin 8))
  let E_S : Finset doubleBananaGraph.edgeSet :=
    Finset.univ.filter fun e : doubleBananaGraph.edgeSet ↦ ∀ v : Fin 8, v ∈ (e : Sym2 (Fin 8)) →
      v ∈ S
  have hcard_le : F.card ≤ E_S.card := Finset.card_le_card fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he, hv⟩⟩⟩
  exact hcard_le.trans (doubleBanana_induced_card_le S (hF.trans hcard_le))

/-- Concrete 3D configuration for the double banana framework: hinge vertices `0` and `1` lie on
the $z$-axis at $(0, 0, 0)$ and $(0, 0, 1)$, while the two bananas $\{2, 3, 4\}$ and $\{5, 6, 7\}$
each span $\mathbb{R}^3$ together with $\{0, 1\}$. -/
def doubleBananaConfig : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 0, 1],
    WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![1, 1, 1],
    WithLp.toLp 2 ![-1, 0, 0], WithLp.toLp 2 ![0, -1, 0], WithLp.toLp 2 ![-1, -1, 1]]

private noncomputable def zAxisRotMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

private theorem zAxisRotMat_mem_orthogonalGroup (θ : ℝ) :
    zAxisRotMat θ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j; have hcs := Real.cos_sq_add_sin_sq θ
  fin_cases i <;> fin_cases j <;>
    simp [zAxisRotMat, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

private noncomputable def zAxisRot (θ : ℝ) : HomogeneousEuclideanGroup 3 :=
  HomogeneousEuclideanGroup.ofOrthogonalTrans ⟨zAxisRotMat θ, zAxisRotMat_mem_orthogonalGroup θ⟩ 0

private theorem continuous_zAxisRot : Continuous zAxisRot := by
  have hQ : Continuous (fun θ : ℝ ↦ (⟨zAxisRotMat θ, zAxisRotMat_mem_orthogonalGroup θ⟩ :
      Matrix.orthogonalGroup (Fin 3) ℝ)) := by
    refine Continuous.subtype_mk ?_ _
    rw [Matrix.linftyOpTopologicalSpace_eq]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      first | exact Real.continuous_cos | exact Real.continuous_sin
            | exact Real.continuous_sin.neg | exact continuous_const
  exact (HomogeneousEuclideanGroup.continuous_ofOrthogonalTrans 3).comp (hQ.prodMk continuous_const)

private theorem zAxisRot_zero : zAxisRot 0 = 1 :=
  HomogeneousEuclideanGroup.ext (Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [zAxisRot, zAxisRotMat])) (by simp [zAxisRot])

private theorem zAxisRot_half_pi_ne_one : zAxisRot (Real.pi / 2) ≠ 1 := fun h ↦ by
  have h10 := congrArg (fun g ↦
    (HomogeneousEuclideanGroup.rotPart 3 g : Matrix (Fin 3) (Fin 3) ℝ) 1 0) h
  simp only [zAxisRot, HomogeneousEuclideanGroup.rotPart_ofOrthogonalTrans, map_one,
    Submonoid.coe_one, zAxisRotMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
    Real.sin_pi_div_two] at h10
  norm_num at h10

private theorem zAxisRot_fixes_hinges (θ : ℝ) :
    zAxisRot θ • doubleBananaConfig 0 = doubleBananaConfig 0 ∧
    zAxisRot θ • doubleBananaConfig 1 = doubleBananaConfig 1 := by
  constructor <;> · ext i; fin_cases i <;> simp [zAxisRot, zAxisRotMat, doubleBananaConfig]

private theorem stabilizer_inf_eq_bot_of_frame {a b c d₀ : EuclideanSpace ℝ (Fin 3)}
    (ha : a = WithLp.toLp 2 ![0, 0, 0]) (hb : b = WithLp.toLp 2 ![0, 0, 1])
    {s : ℝ} (hs : s ≠ 0) (hc₁ : c = WithLp.toLp 2 ![s, 0, 0])
    (hd₀ : d₀ = WithLp.toLp 2 ![0, s, 0]) {g : HomogeneousEuclideanGroup 3}
    (hga : g • a = a) (hgb : g • b = b) (hgc : g • c = c) (hgd : g • d₀ = d₀) : g = 1 := by
  have htrans : HomogeneousEuclideanGroup.transPart g = 0 := by
    ext i; have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) hga
    rw [HomogeneousEuclideanGroup.smul_def, ha] at hi
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  let Q : Matrix (Fin 3) (Fin 3) ℝ := HomogeneousEuclideanGroup.rotPart 3 g
  have hact : ∀ x : EuclideanSpace ℝ (Fin 3), g • x = WithLp.toLp 2 (Q *ᵥ x.ofLp) := fun x ↦ by
    rw [HomogeneousEuclideanGroup.smul_def, htrans, add_zero]
  have hcol : ∀ (j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ), t ≠ 0 →
      (∀ k : Fin 3, v k = if k = j then t else 0) → g • v = v →
      ∀ i : Fin 3, Q i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun j v t ht hv hgv i ↦ by
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) hgv; rw [hact] at hi
    have hmul : Q i j * t = if i = j then t else 0 := by
      have hsum : (Q *ᵥ v.ofLp) i = Q i j * t := by
        simp only [Matrix.mulVec, dotProduct, hv]
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp
      simpa [hsum, hv i] using hi
    rw [Matrix.one_apply]; split_ifs with hij
    · subst hij; simp only [↓reduceIte] at hmul; exact mul_right_cancel₀ ht (by simpa using hmul)
    · simp only [hij, ↓reduceIte] at hmul; exact (mul_eq_zero.mp hmul).resolve_right ht
  refine HomogeneousEuclideanGroup.ext (Subtype.ext (by
    ext i j; rw [map_one, Submonoid.coe_one]; fin_cases j
    · exact hcol 0 c s hs (fun k ↦ by fin_cases k <;> simp [hc₁]) hgc i
    · exact hcol 1 d₀ s hs (fun k ↦ by fin_cases k <;> simp [hd₀]) hgd i
    · exact hcol 2 b 1 one_ne_zero (fun k ↦ by fin_cases k <;> simp [hb]) hgb i))
    (by rw [HomogeneousEuclideanGroup.transPart_one]; exact htrans)

private theorem doubleBananaAdj_le4_step (u₁ u₂ : Fin 8)
    (h : doubleBananaAdj u₁ u₂ = true) (hu₁ : u₁.val ≤ 4)
    (ha0 : u₁ ≠ 0) (ha1 : u₁ ≠ 1) (hb0 : u₂ ≠ 0) (hb1 : u₂ ≠ 1) : u₂.val ≤ 4 := by
  revert u₁ u₂; decide

private theorem doubleBanana_traceWalk_le4 {u w : { v : Fin 8 // v ∉ ({0, 1} : Set (Fin 8)) }}
    (q : (traceGraph (simpleGraphToIncidenceHypergraph doubleBananaGraph) {0, 1}).Walk u w)
    (hu : u.1.val ≤ 4) : w.1.val ≤ 4 := by
  induction q with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    apply ih; rw [traceGraph_adj] at hab; rcases hab with ⟨_, ⟨e, he⟩, hae, hbe⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : doubleBananaAdj x y = true := he
      have hxa : a.1 = x ∨ a.1 = y :=
        Sym2.mem_iff.mp ((simpleGraphToIncidenceHypergraph_inc _ _ _).mp hae)
      have hxb : b.1 = x ∨ b.1 = y :=
        Sym2.mem_iff.mp ((simpleGraphToIncidenceHypergraph_inc _ _ _).mp hbe)
      rcases hxa with hax | hay <;> rcases hxb with hbx | hby
      · rw [hbx, ← hax]; exact hu
      · rw [← hax, ← hby] at hadj
        exact doubleBananaAdj_le4_step a.1 b.1 hadj hu
          (fun h ↦ a.2 (Or.inl h)) (fun h ↦ a.2 (Or.inr h))
          (fun h ↦ b.2 (Or.inl h)) (fun h ↦ b.2 (Or.inr h))
      · rw [← hay, ← hbx] at hadj
        have hsym : doubleBananaAdj a.1 b.1 = true := doubleBananaGraph.symm.symm b.1 a.1 hadj
        exact doubleBananaAdj_le4_step a.1 b.1 hsym hu
          (fun h ↦ a.2 (Or.inl h)) (fun h ↦ a.2 (Or.inr h))
          (fun h ↦ b.2 (Or.inl h)) (fun h ↦ b.2 (Or.inr h))
      · rw [hby, ← hay]; exact hu

/-- In the double banana graph, the hinge set `{0, 1}` is a disconnecting set separating
`{2, 3, 4}` from `{5, 6, 7}` (Example `Example_banana`, L1084). -/
theorem isDisconnectingSet_doubleBananaGraph :
    IsDisconnectingSet (simpleGraphToIncidenceHypergraph doubleBananaGraph)
      ({0, 1} : Set (Fin 8)) := by
  rw [isDisconnectingSet_def]
  refine ⟨2, 5, by simp, by simp, fun ⟨p⟩ ↦ ?_⟩
  have h5le : (5 : Fin 8).val ≤ 4 :=
    doubleBanana_traceWalk_le4 p (show (2 : Fin 8).val ≤ 4 by decide)
  omega

/-- Example `Example_banana` (L1077–1085): applying `banana_continuous` to the 1-parameter
rotation around the hinge axis $\{p(0), p(1)\}$ proves that the double banana realisation
$\rho_p(\Gamma)$ in $E(3)$ is not locally rigid. -/
theorem not_isLocallyRigid_barJointRealisation_doubleBanana :
    ¬ IsLocallyRigid (barJointRealisation doubleBananaGraph doubleBananaConfig) := by
  let Γ := simpleGraphToIncidenceHypergraph doubleBananaGraph
  let ρ := barJointRealisation doubleBananaGraph doubleBananaConfig
  let V₀ : Set (Fin 8) := {0, 1}
  have h2 : (2 : Fin 8) ∉ V₀ := by simp [V₀]
  have h3 : (3 : Fin 8) ∉ V₀ := by simp [V₀]
  let C₁ : (traceGraph Γ V₀).ConnectedComponent := (traceGraph Γ V₀).connectedComponentMk ⟨2, h2⟩
  have h23 : (traceGraph Γ V₀).Adj ⟨2, h2⟩ ⟨3, h3⟩ := (traceGraph_adj _ _ _ _).mpr
    ⟨show (2 : Fin 8) ≠ 3 by decide, ⟨s(2, 3), by decide⟩,
      (simpleGraphToIncidenceHypergraph_inc _ _ _).mpr (by simp),
      (simpleGraphToIncidenceHypergraph_inc _ _ _).mpr (by simp)⟩
  have hK₁_sub : ({2, 3} : Set (Fin 8)) ⊆ traceComponentSet Γ V₀ C₁ := by
    rintro v (rfl | rfl)
    · exact (mem_traceComponentSet_iff Γ V₀ C₁ 2).mpr ⟨h2, rfl⟩
    · exact (mem_traceComponentSet_iff Γ V₀ C₁ 3).mpr
        ⟨h3, SimpleGraph.ConnectedComponent.eq.mpr h23.symm.reachable⟩
  have hK₂_sub : ({5, 6} : Set (Fin 8)) ⊆ V₀ᶜ \ traceComponentSet Γ V₀ C₁ := by
    rintro v (rfl | rfl)
    · refine ⟨by simp [V₀], fun hv ↦ ?_⟩
      rcases (mem_traceComponentSet_iff Γ V₀ C₁ 5).mp hv with ⟨_, hc⟩
      obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact hc.symm
      have hle : (5 : Fin 8).val ≤ 4 :=
        doubleBanana_traceWalk_le4 q (show (2 : Fin 8).val ≤ 4 by decide)
      omega
    · refine ⟨by simp [V₀], fun hv ↦ ?_⟩
      rcases (mem_traceComponentSet_iff Γ V₀ C₁ 6).mp hv with ⟨_, hc⟩
      obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact hc.symm
      have hle : (6 : Fin 8).val ≤ 4 :=
        doubleBanana_traceWalk_le4 q (show (2 : Fin 8).val ≤ 4 by decide)
      omega
  have hK₁ : (⨅ x : (V₀ ∪ ({2, 3} : Set (Fin 8)) : Set (Fin 8)), ρ.subgroup (Sum.inl x.1)) = ⊥ :=
    eq_bot_iff.mpr fun g hg ↦ by
      rw [Subgroup.mem_iInf] at hg
      simp only [ρ, barJointRealisation_subgroup_inl, MulAction.mem_stabilizer_iff] at hg
      exact stabilizer_inf_eq_bot_of_frame rfl rfl one_ne_zero rfl rfl
        (hg ⟨0, Or.inl (Or.inl rfl)⟩) (hg ⟨1, Or.inl (Or.inr rfl)⟩)
        (hg ⟨2, Or.inr (Or.inl rfl)⟩) (hg ⟨3, Or.inr (Or.inr rfl)⟩)
  have hK₂ : (⨅ y : (V₀ ∪ ({5, 6} : Set (Fin 8)) : Set (Fin 8)), ρ.subgroup (Sum.inl y.1)) = ⊥ :=
    eq_bot_iff.mpr fun g hg ↦ by
      rw [Subgroup.mem_iInf] at hg
      simp only [ρ, barJointRealisation_subgroup_inl, MulAction.mem_stabilizer_iff] at hg
      exact stabilizer_inf_eq_bot_of_frame rfl rfl (by norm_num : (-1 : ℝ) ≠ 0) rfl rfl
        (hg ⟨0, Or.inl (Or.inl rfl)⟩) (hg ⟨1, Or.inl (Or.inr rfl)⟩)
        (hg ⟨5, Or.inr (Or.inl rfl)⟩) (hg ⟨6, Or.inr (Or.inr rfl)⟩)
  let γ : unitInterval → HomogeneousEuclideanGroup 3 := fun t ↦ zAxisRot ((Real.pi / 2) * (t : ℝ))
  have ⟨hcont, h0_eq, hmot, hnot⟩ := banana_continuous ρ V₀ C₁ γ
    (continuous_zAxisRot.comp (continuous_const.mul continuous_subtype_val))
    (by simp [γ, zAxisRot_zero])
    (fun t ↦ Subgroup.mem_iInf.mpr fun ⟨v, hv⟩ ↦ by
      simp only [ρ, barJointRealisation_subgroup_inl, MulAction.mem_stabilizer_iff]
      rcases hv with rfl | rfl
      · exact (zAxisRot_fixes_hinges ((Real.pi / 2) * (t : ℝ))).1
      · exact (zAxisRot_fixes_hinges ((Real.pi / 2) * (t : ℝ))).2)
    (t₀ := 1) (by simpa [γ] using zAxisRot_half_pi_ne_one) hK₁_sub hK₂_sub hK₁ hK₂
  intro hrig
  exact hnot ((isLocallyRigid_iff.mp hrig) (fun t ↦ bananaMotion Γ V₀ C₁ (γ t))
    (isContinuousMotion_iff.mpr ⟨hcont, h0_eq, hmot⟩) 1)

/-- Example `Example_banana` (L1077–1085): by Theorem `smooth_eq`, the 3D double banana framework
is locally flexible despite satisfying the 3D Maxwell sparsity counts. -/
theorem not_isFlexLocallyRigid_doubleBanana :
    ¬ IsFlexLocallyRigid doubleBananaGraph doubleBananaConfig := by
  rw [← isLocallyRigid_barJointRealisation_iff]
  exact not_isLocallyRigid_barJointRealisation_doubleBanana

end DoubleBananaExample

end Papers.arxiv_2305_07588
