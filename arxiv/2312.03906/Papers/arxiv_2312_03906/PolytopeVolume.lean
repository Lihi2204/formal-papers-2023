module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03906.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Polytope Volume Discretization and Approximation

Formalization of the polytopes $\mathcal{Q}(G, \alpha, \beta)$, lattice point sets
$\mathcal{U}(G, \alpha, \beta)$ and $\mathcal{L}(G, \alpha, \beta)$, induced prefix graphs
$G_n$, the unit-cube volume sandwich lemma, and the relative volume approximation theorem under
standard Lean axioms.

## Main declarations

- `inducedPrefixGraph`: induced subgraph on the first `n` vertices of `Fin m`.
- `polytopeQ`, `upperLatticeU`, `lowerLatticeL`: continuous polytope $\mathcal{Q}$ and its
  upper and lower integer lattice approximations $\mathcal{U}$ and $\mathcal{L}$.
- `smul_restrictedIndepSetPolytope`, `polytopeVolume_polytopeQ_const`,
  `upperLatticeU_card_eq_partitionFn`: scaling bridge between
  $\mathcal{P}_{\mathrm{IS}}(G,\alpha)$, $\mathcal{Q}$, $\mathcal{U}$, and $Z(G)$.
- `volume_bound`, `volume_bound_prefix`: unit-cube sandwich bounds
  $|\mathcal{L}| \le \mathrm{vol}(\mathcal{Q}) \le |\mathcal{U}|$.
- `volume_approximation`, `volume_approximation_prefix`: relative error bound
  $(1 - |V| / (\alpha N)) |\mathcal{U}| \le \mathrm{vol}(\mathcal{Q}) \le |\mathcal{U}|$.

## Source correspondence

- `sections/volumes.tex` (lines 12–51):
  definitions of $G_n$, $\mathcal{Q}$, $\mathcal{U}$, $\mathcal{L}$, scaling identities,
  Lemma 18 (`sections/volumes.tex:20–24`), and Theorem 19 (`sections/volumes.tex:32–37`).
-/

public section

namespace Papers.arxiv_2312_03906

open MeasureTheory Set
open scoped Pointwise

/-! ### 1. Induced Prefix Graphs -/

section PrefixGraph

/-- Induced subgraph of `G : SimpleGraph (Fin m)` on the prefix `Fin n` for `n ≤ m`. -/
def inducedPrefixGraph {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) (hn : n ≤ m) :
    SimpleGraph (Fin n) where
  Adj i j := G.Adj (Fin.castLE hn i) (Fin.castLE hn j)
  symm := ⟨fun _ _ h ↦ G.adj_symm h⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

@[simp, grind =]
lemma inducedPrefixGraph_adj {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) (hn : n ≤ m)
    (i j : Fin n) :
    (inducedPrefixGraph G n hn).Adj i j ↔ G.Adj (Fin.castLE hn i) (Fin.castLE hn j) := by
  rfl

instance instDecidableRelInducedPrefixGraphAdj {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (n : ℕ) (hn : n ≤ m) :
    DecidableRel (inducedPrefixGraph G n hn).Adj :=
  fun i j ↦ decidable_of_iff (G.Adj (Fin.castLE hn i) (Fin.castLE hn j))
    (inducedPrefixGraph_adj G n hn i j).symm

lemma inducedPrefixGraph_self {m : ℕ} (G : SimpleGraph (Fin m)) :
    inducedPrefixGraph G m (le_refl m) = G := by
  ext i j
  simp

end PrefixGraph

/-! ### 2. Scaled Polytope $\mathcal{Q}$ and Lattice Sets $\mathcal{U}, \mathcal{L}$ -/

section PolytopeAndLattices

variable {V : Type*}

/-- The scaled polytope $\mathcal{Q}(G, \alpha, \beta) \subseteq \mathbb{R}^V$, consisting of
`x : V → ℝ` with `0 ≤ x v ≤ β v` for all `v` and `x u + x v ≤ N` for every edge `(u, v)`. -/
def polytopeQ (G : SimpleGraph V) (N : ℕ) (β : V → ℝ) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v ∧ x v ≤ β v) ∧ ∀ u v, G.Adj u v → x u + x v ≤ (N : ℝ)}

lemma polytopeQ_def (G : SimpleGraph V) (N : ℕ) (β : V → ℝ) :
    polytopeQ G N β =
      {x : V → ℝ | (∀ v, 0 ≤ x v ∧ x v ≤ β v) ∧ ∀ u v, G.Adj u v → x u + x v ≤ (N : ℝ)} := by
  rfl

@[simp, grind =]
lemma mem_polytopeQ_iff {G : SimpleGraph V} {N : ℕ} {β : V → ℝ} {x : V → ℝ} :
    x ∈ polytopeQ G N β ↔
      (∀ v, 0 ≤ x v ∧ x v ≤ β v) ∧ ∀ u v, G.Adj u v → x u + x v ≤ (N : ℝ) := by
  rfl

lemma polytopeQ_subset_box (G : SimpleGraph V) (N : ℕ) (β : V → ℝ) :
    polytopeQ G N β ⊆ Set.univ.pi fun v ↦ Set.Icc (0 : ℝ) (β v) :=
  fun _ hx v _ ↦ hx.1 v

/-- Measurability of the scaled polytope `polytopeQ G N β` in `V → ℝ`. -/
theorem measurableSet_polytopeQ [Finite V] (G : SimpleGraph V) (N : ℕ) (β : V → ℝ) :
    MeasurableSet (polytopeQ G N β) := by
  have h1 : MeasurableSet {x : V → ℝ | ∀ v, 0 ≤ x v ∧ x v ≤ β v} := by
    have heq : {x : V → ℝ | ∀ v, 0 ≤ x v ∧ x v ≤ β v} =
        Set.univ.pi fun v ↦ Set.Icc (0 : ℝ) (β v) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have h2 : MeasurableSet {x : V → ℝ | ∀ u v, G.Adj u v → x u + x v ≤ (N : ℝ)} := by
    have heq : {x : V → ℝ | ∀ u v, G.Adj u v → x u + x v ≤ (N : ℝ)} =
        ⋂ u : V, ⋂ v : V, ⋂ (_ : G.Adj u v), {x : V → ℝ | x u + x v ≤ (N : ℝ)} := by
      ext x; simp
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le ((measurable_pi_apply u).add (measurable_pi_apply v)) measurable_const
  exact h1.inter h2

/-- The Lebesgue measure of `polytopeQ G N β` is finite. -/
theorem volume_polytopeQ_ne_top [Fintype V] (G : SimpleGraph V) (N : ℕ) (β : V → ℝ) :
    volume (polytopeQ G N β) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (polytopeQ_subset_box G N β))
  rw [volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero]
  exact ENNReal.prod_ne_top (fun _ _ ↦ ENNReal.ofReal_ne_top)

section LatticeSets

variable [Fintype V] [DecidableEq V]

/-- The upper integer lattice set $\mathcal{U}(G, \alpha, \beta)$ of vectors `x : V → ℕ` with
`(x v : ℝ) ≤ β v` for all `v` and `x u + x v ≤ N` for every edge `(u, v)`. -/
noncomputable def upperLatticeU (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : ℕ) (β : V → ℝ) : Finset (V → ℕ) :=
  (@Finset.filter (V → ℕ) (fun x ↦ ∀ v, (x v : ℝ) ≤ β v) (Classical.decPred _)
    (Fintype.piFinset fun v ↦ Finset.Icc 0 (Nat.floor (β v)))).filter
    (fun x ↦ ∀ u v, G.Adj u v → x u + x v ≤ N)

lemma upperLatticeU_def (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (β : V → ℝ) :
    upperLatticeU G N β =
      (@Finset.filter (V → ℕ) (fun x ↦ ∀ v, (x v : ℝ) ≤ β v) (Classical.decPred _)
        (Fintype.piFinset fun v ↦ Finset.Icc 0 (Nat.floor (β v)))).filter
        (fun x ↦ ∀ u v, G.Adj u v → x u + x v ≤ N) := by
  rfl

@[simp, grind =]
lemma mem_upperLatticeU_iff {G : SimpleGraph V} [DecidableRel G.Adj] {N : ℕ}
    {β : V → ℝ} {x : V → ℕ} :
    x ∈ upperLatticeU G N β ↔
      (∀ v, (x v : ℝ) ≤ β v) ∧ ∀ u v, G.Adj u v → x u + x v ≤ N := by
  simp only [upperLatticeU_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    Nat.zero_le, true_and]
  constructor
  · intro ⟨⟨_, hxβ⟩, hE⟩
    exact ⟨hxβ, hE⟩
  · intro ⟨hxβ, hE⟩
    refine ⟨⟨fun v ↦ ?_, hxβ⟩, hE⟩
    have h0 : 0 ≤ β v := le_trans (Nat.cast_nonneg _) (hxβ v)
    exact (Nat.le_floor_iff h0).mpr (hxβ v)

/-- The lower integer lattice set $\mathcal{L}(G, \alpha, \beta)$ of vectors `x : V → ℕ` with
`(x v : ℝ) ≤ β v - 1` for all `v` and `(x u : ℝ) + x v ≤ N - 2` for every edge `(u, v)`. -/
noncomputable def lowerLatticeL (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : ℕ) (β : V → ℝ) : Finset (V → ℕ) :=
  @Finset.filter (V → ℕ)
    (fun x ↦ (∀ v, (x v : ℝ) ≤ β v - 1) ∧ ∀ u v, G.Adj u v → (x u : ℝ) + x v ≤ (N : ℝ) - 2)
    (Classical.decPred _) (upperLatticeU G N β)

lemma lowerLatticeL_def (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (β : V → ℝ) :
    lowerLatticeL G N β =
      @Finset.filter (V → ℕ)
        (fun x ↦ (∀ v, (x v : ℝ) ≤ β v - 1) ∧
          ∀ u v, G.Adj u v → (x u : ℝ) + x v ≤ (N : ℝ) - 2)
        (Classical.decPred _) (upperLatticeU G N β) := by
  rfl

@[simp, grind =]
lemma mem_lowerLatticeL_iff {G : SimpleGraph V} [DecidableRel G.Adj] {N : ℕ}
    {β : V → ℝ} {x : V → ℕ} :
    x ∈ lowerLatticeL G N β ↔
      (∀ v, (x v : ℝ) ≤ β v - 1) ∧ ∀ u v, G.Adj u v → (x u : ℝ) + x v ≤ (N : ℝ) - 2 := by
  simp only [lowerLatticeL_def, Finset.mem_filter, mem_upperLatticeU_iff]
  constructor
  · intro ⟨_, h⟩
    exact h
  · intro ⟨hβ, hE⟩
    refine ⟨⟨fun v ↦ by linarith [hβ v], fun u v hadj ↦ ?_⟩, ⟨hβ, hE⟩⟩
    have hreal : ((x u + x v : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      linarith [hE u v hadj]
    exact_mod_cast hreal

lemma lowerLatticeL_subset_upperLatticeU (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : ℕ) (β : V → ℝ) :
    lowerLatticeL G N β ⊆ upperLatticeU G N β := by
  intro x hx
  rw [mem_lowerLatticeL_iff] at hx
  rw [mem_upperLatticeU_iff]
  refine ⟨fun v ↦ by linarith [hx.1 v], fun u v hadj ↦ ?_⟩
  have hreal : ((x u + x v : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    linarith [hx.2 u v hadj]
  exact_mod_cast hreal

end LatticeSets

end PolytopeAndLattices

/-! ### 3. Scaling Bridge Between $\mathcal{P}_{\mathrm{IS}}$, $\mathcal{Q}$, and $Z(G)$ -/

section ScalingBridge

variable {V : Type*}

lemma inv_smul_polytopeQ_subset_restrictedIndepSetPolytope (G : SimpleGraph V) (α : ℝ)
    {N : ℕ} (hN : 0 < N) {β : V → ℝ} (hβ : ∀ v, β v ≤ (1 - α) * (N : ℝ)) :
    (N : ℝ)⁻¹ • polytopeQ G N β ⊆ restrictedIndepSetPolytope G α := by
  rintro y ⟨x, hx, rfl⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mem_polytopeQ_iff] at hx
  rw [mem_restrictedIndepSetPolytope_iff]
  refine ⟨fun v ↦ ⟨?_, ?_⟩, fun u v hadj ↦ ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr hNpos.le) (hx.1 v).1
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [inv_mul_le_iff₀ hNpos]
    exact (hx.1 v).2.trans (by linarith [hβ v])
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, inv_mul_le_iff₀ hNpos, mul_one]
    exact hx.2 u v hadj

/-- For `N > 0`, scaling $\mathcal{P}_{\mathrm{IS}}(G, \alpha)$ by `N` produces the polytope
`polytopeQ G N (fun _ ↦ (1 - α) * N)`. -/
theorem smul_restrictedIndepSetPolytope (G : SimpleGraph V) (α : ℝ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) • restrictedIndepSetPolytope G α = polytopeQ G N (fun _ ↦ (1 - α) * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hNne, mem_restrictedIndepSetPolytope_iff,
    mem_polytopeQ_iff]
  constructor
  · intro ⟨hv, hE⟩
    refine ⟨fun v ↦ ⟨?_, ?_⟩, fun u v hadj ↦ ?_⟩
    · have h0 := (hv v).1
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      exact nonneg_of_mul_nonneg_right h0 (inv_pos.mpr hNpos)
    · have h1 := (hv v).2
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rwa [inv_mul_le_iff₀ hNpos, mul_comm] at h1
    · have he := hE u v hadj
      simp only [Pi.smul_apply, smul_eq_mul] at he
      rw [← mul_add, inv_mul_le_iff₀ hNpos, mul_one] at he
      exact he
  · intro ⟨hv, hE⟩
    refine ⟨fun v ↦ ⟨?_, ?_⟩, fun u v hadj ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hNpos.le) (hv v).1
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ hNpos, mul_comm]
      exact (hv v).2
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_add, inv_mul_le_iff₀ hNpos, mul_one]
      exact hE u v hadj

lemma polytopeVolume_smul_of_nonneg [Fintype V] {c : ℝ} (hc : 0 ≤ c) (S : Set (V → ℝ)) :
    polytopeVolume (c • S) = c ^ Fintype.card V * polytopeVolume S := by
  rw [polytopeVolume_def, polytopeVolume_def, Measure.addHaar_smul_of_nonneg volume hc S,
    Module.finrank_pi, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc _)]

/-- For `N > 0`, the volume of `polytopeQ G N (fun _ ↦ (1 - α) * N)` equals `N ^ |V|` times
the volume of `restrictedIndepSetPolytope G α`. -/
theorem polytopeVolume_polytopeQ_const [Fintype V] (G : SimpleGraph V) (α : ℝ)
    {N : ℕ} (hN : 0 < N) :
    polytopeVolume (polytopeQ G N (fun _ ↦ (1 - α) * (N : ℝ))) =
      (N : ℝ) ^ Fintype.card V * polytopeVolume (restrictedIndepSetPolytope G α) := by
  rw [← smul_restrictedIndepSetPolytope G α hN]
  exact polytopeVolume_smul_of_nonneg (Nat.cast_nonneg N) (restrictedIndepSetPolytope G α)

/-- When `α ≤ 1` and `β v = (1 - α) * N` for all `v`, the upper lattice set
`upperLatticeU G N β` coincides with `relaxedIndepSetFinset G Finset.univ (allowedUpper α N) N`
with no fixed constraints. -/
theorem upperLatticeU_eq_relaxedIndepSetFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : α ≤ 1) {N : ℕ}
    {β : V → ℝ} (hβ : ∀ v, β v = (1 - α) * (N : ℝ)) :
    upperLatticeU G N β =
      relaxedIndepSetFinset G Finset.univ (allowedUpper α N) N (fun _ ↦ none) := by
  have hnonneg : 0 ≤ (1 - α) * (N : ℝ) := mul_nonneg (sub_nonneg.mpr hα) (Nat.cast_nonneg N)
  ext x
  rw [mem_upperLatticeU_iff, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def]
  constructor
  · intro ⟨hxβ, hE⟩
    refine ⟨fun v _ ↦ ?_, fun v hv ↦ False.elim (hv (Finset.mem_univ v)),
      fun u _ v _ hadj ↦ hE u v hadj, fun _ _ _ hc ↦ by cases hc⟩
    rw [allowedUpper_def, Nat.le_floor_iff hnonneg, ← hβ v]
    exact hxβ v
  · intro ⟨hxM, _, hE, _⟩
    refine ⟨fun v ↦ ?_, fun u v hadj ↦ hE u (Finset.mem_univ u) v (Finset.mem_univ v) hadj⟩
    rw [hβ v, ← Nat.le_floor_iff hnonneg, ← allowedUpper_def]
    exact hxM v (Finset.mem_univ v)

/-- Cardinality bridge: when `α ≤ 1` and `β v = (1 - α) * N` for all `v`,
`(upperLatticeU G N β).card` equals the partition function $Z(G)$. -/
theorem upperLatticeU_card_eq_partitionFn [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : α ≤ 1) {N : ℕ}
    {β : V → ℝ} (hβ : ∀ v, β v = (1 - α) * (N : ℝ)) :
    (upperLatticeU G N β).card =
      partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none) := by
  rw [partitionFn_def, upperLatticeU_eq_relaxedIndepSetFinset G hα hβ]

end ScalingBridge

/-! ### 4. Unit-Cube Sandwich Lemma and Volume Approximation Theorem -/

section VolumeBounds

variable {V : Type*}

/-- Half-open unit cube `[k v, k v + 1)^V` anchored at integer lattice point `k : V → ℕ`. -/
def unitCube (k : V → ℕ) : Set (V → ℝ) :=
  Set.univ.pi fun v ↦ Set.Ico (k v : ℝ) ((k v : ℝ) + 1)

lemma unitCube_def (k : V → ℕ) :
    unitCube k = Set.univ.pi fun v ↦ Set.Ico (k v : ℝ) ((k v : ℝ) + 1) := by
  rfl

@[simp, grind =]
lemma mem_unitCube_iff {k : V → ℕ} {y : V → ℝ} :
    y ∈ unitCube k ↔ ∀ v, (k v : ℝ) ≤ y v ∧ y v < (k v : ℝ) + 1 := by
  simp [unitCube_def]

lemma measurableSet_unitCube [Finite V] (k : V → ℕ) : MeasurableSet (unitCube k) := by
  rw [unitCube_def]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma volume_unitCube [Fintype V] (k : V → ℕ) : volume (unitCube k) = 1 := by
  rw [unitCube_def, Real.volume_pi_Ico]
  simp

lemma pairwiseDisjoint_unitCube :
    Set.PairwiseDisjoint (Set.univ : Set (V → ℕ)) unitCube := by
  intro k₁ _ k₂ _ hne
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
  rw [mem_unitCube_iff] at hy₁ hy₂
  ext v
  have h12 : (k₁ v : ℝ) < (k₂ v : ℝ) + 1 := lt_of_le_of_lt (hy₁ v).1 (hy₂ v).2
  have h21 : (k₂ v : ℝ) < (k₁ v : ℝ) + 1 := lt_of_le_of_lt (hy₂ v).1 (hy₁ v).2
  have hle12 : k₁ v ≤ k₂ v := by
    have : k₁ v < k₂ v + 1 := by exact_mod_cast h12
    omega
  have hle21 : k₂ v ≤ k₁ v := by
    have : k₂ v < k₁ v + 1 := by exact_mod_cast h21
    omega
  exact le_antisymm hle12 hle21

section Bounds

variable [Fintype V] [DecidableEq V]

lemma unitCube_subset_polytopeQ {G : SimpleGraph V} [DecidableRel G.Adj] {N : ℕ}
    {β : V → ℝ} {k : V → ℕ} (hk : k ∈ lowerLatticeL G N β) :
    unitCube k ⊆ polytopeQ G N β := by
  intro y hy
  rw [mem_lowerLatticeL_iff] at hk
  rw [mem_unitCube_iff] at hy
  rw [mem_polytopeQ_iff]
  refine ⟨fun v ↦ ⟨?_, ?_⟩, fun u v hadj ↦ ?_⟩
  · exact le_trans (Nat.cast_nonneg _) (hy v).1
  · linarith [(hy v).2, hk.1 v]
  · linarith [(hy u).2, (hy v).2, hk.2 u v hadj]

lemma polytopeQ_subset_iUnion_unitCube (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : ℕ) (β : V → ℝ) :
    polytopeQ G N β ⊆ ⋃ k ∈ upperLatticeU G N β, unitCube k := by
  intro y hy
  rw [mem_polytopeQ_iff] at hy
  let k : V → ℕ := fun v ↦ Nat.floor (y v)
  refine Set.mem_iUnion₂.mpr ⟨k, ?_, ?_⟩
  · rw [mem_upperLatticeU_iff]
    refine ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩
    · exact le_trans (Nat.floor_le (hy.1 v).1) (hy.1 v).2
    · have hreal : ((k u + k v : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        exact le_trans (add_le_add (Nat.floor_le (hy.1 u).1) (Nat.floor_le (hy.1 v).1))
          (hy.2 u v hadj)
      exact_mod_cast hreal
  · rw [mem_unitCube_iff]
    intro v
    exact ⟨Nat.floor_le (hy.1 v).1, Nat.lt_floor_add_one (y v)⟩

/-- Unit-cube sandwich lemma: `|L| ≤ vol(Q) ≤ |U|`. -/
theorem volume_bound (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (β : V → ℝ) :
    ((lowerLatticeL G N β).card : ℝ) ≤ polytopeVolume (polytopeQ G N β) ∧
      polytopeVolume (polytopeQ G N β) ≤ (upperLatticeU G N β).card := by
  constructor
  · have hsub : (⋃ k ∈ lowerLatticeL G N β, unitCube k) ⊆ polytopeQ G N β :=
      Set.iUnion₂_subset fun _ hk ↦ unitCube_subset_polytopeQ hk
    have hdisj : (lowerLatticeL G N β : Set (V → ℕ)).PairwiseDisjoint unitCube :=
      pairwiseDisjoint_unitCube.subset (Set.subset_univ _)
    have hmeas : ∀ k ∈ lowerLatticeL G N β, MeasurableSet (unitCube k) :=
      fun k _ ↦ measurableSet_unitCube k
    have hvol : ((lowerLatticeL G N β).card : ENNReal) ≤ volume (polytopeQ G N β) := by
      calc
        ((lowerLatticeL G N β).card : ENNReal)
            = ∑ _k ∈ lowerLatticeL G N β, (1 : ENNReal) := by simp
        _ = ∑ k ∈ lowerLatticeL G N β, volume (unitCube k) := by
            refine Finset.sum_congr rfl fun k _ ↦ (volume_unitCube k).symm
        _ = volume (⋃ k ∈ lowerLatticeL G N β, unitCube k) :=
            (measure_biUnion_finset hdisj hmeas).symm
        _ ≤ volume (polytopeQ G N β) := measure_mono hsub
    rw [polytopeVolume_def, ← ENNReal.toReal_natCast (lowerLatticeL G N β).card]
    exact ENNReal.toReal_mono (volume_polytopeQ_ne_top G N β) hvol
  · have hvol : volume (polytopeQ G N β) ≤ ((upperLatticeU G N β).card : ENNReal) := by
      calc
        volume (polytopeQ G N β)
            ≤ volume (⋃ k ∈ upperLatticeU G N β, unitCube k) :=
              measure_mono (polytopeQ_subset_iUnion_unitCube G N β)
        _ ≤ ∑ k ∈ upperLatticeU G N β, volume (unitCube k) :=
            measure_biUnion_finset_le (upperLatticeU G N β) unitCube
        _ = ∑ _k ∈ upperLatticeU G N β, (1 : ENNReal) := by
            refine Finset.sum_congr rfl fun k _ ↦ volume_unitCube k
        _ = ((upperLatticeU G N β).card : ENNReal) := by simp
    rw [polytopeVolume_def, ← ENNReal.toReal_natCast (upperLatticeU G N β).card]
    exact ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hvol

lemma smul_unitCube_subset_polytopeQ {G : SimpleGraph V} [DecidableRel G.Adj]
    {N : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {β : V → ℝ} (hβ : ∀ v, α * (N : ℝ) ≤ β v) (hαN : 1 < α * (N : ℝ))
    {k : V → ℕ} (hk : k ∈ upperLatticeU G N β) :
    (1 - 1 / (α * (N : ℝ))) • unitCube k ⊆ polytopeQ G N β := by
  let s : ℝ := 1 - 1 / (α * (N : ℝ))
  have hαN_pos : 0 < α * (N : ℝ) := lt_trans zero_lt_one hαN
  have hs_pos : 0 < s := by
    dsimp [s]
    rw [sub_pos, div_lt_one hαN_pos]
    exact hαN
  rintro z ⟨y, hy, rfl⟩
  rw [mem_upperLatticeU_iff] at hk
  rw [mem_unitCube_iff] at hy
  rw [mem_polytopeQ_iff]
  refine ⟨fun v ↦ ⟨?_, ?_⟩, fun u v hadj ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hs_pos.le (le_trans (Nat.cast_nonneg _) (hy v).1)
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hy_le : y v ≤ β v + 1 := by linarith [(hy v).2, hk.1 v]
    have hmul : s * y v ≤ s * (β v + 1) := mul_le_mul_of_nonneg_left hy_le hs_pos.le
    have hdiv : 1 ≤ (β v + 1) / (α * (N : ℝ)) := by
      rw [one_le_div hαN_pos]
      linarith [hβ v]
    have hs_eq : s * (β v + 1) = β v + 1 - (β v + 1) / (α * (N : ℝ)) := by
      dsimp [s]
      ring
    linarith
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hk_real : (k u : ℝ) + (k v : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hk.2 u v hadj
    have hy_sum : y u + y v ≤ (N : ℝ) + 2 := by linarith [(hy u).2, (hy v).2, hk_real]
    have hmul : s * y u + s * y v ≤ s * ((N : ℝ) + 2) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hy_sum hs_pos.le
    have h2 : 2 ≤ ((N : ℝ) + 2) / (α * (N : ℝ)) := by
      rw [le_div_iff₀ hαN_pos]
      have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have hs_eq : s * ((N : ℝ) + 2) = (N : ℝ) + 2 - ((N : ℝ) + 2) / (α * (N : ℝ)) := by
      dsimp [s]
      ring
    linarith

/-- Volume approximation theorem: for `N > 0`, `0 < α ≤ 1/2`, and `α * N ≤ β v` for all `v`,
`(1 - |V| / (α * N)) * |U| ≤ vol(Q) ≤ |U|`. -/
theorem volume_approximation (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {β : V → ℝ} (hβ : ∀ v, α * (N : ℝ) ≤ β v) :
    (1 - (Fintype.card V : ℝ) / (α * (N : ℝ))) * (upperLatticeU G N β).card ≤
        polytopeVolume (polytopeQ G N β) ∧
      polytopeVolume (polytopeQ G N β) ≤ (upperLatticeU G N β).card := by
  refine ⟨?_, (volume_bound G N β).2⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hαN_pos : 0 < α * (N : ℝ) := mul_pos hα0 hNpos
  by_cases hαN : α * (N : ℝ) ≤ 1
  · by_cases hcard : Fintype.card V = 0
    · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      have hL : lowerLatticeL G N β = {0} := by
        ext x
        simp only [Finset.mem_singleton, mem_lowerLatticeL_iff]
        exact ⟨fun _ ↦ funext fun v ↦ hEmpty.elim v,
          fun _ ↦ ⟨fun v ↦ hEmpty.elim v, fun u ↦ hEmpty.elim u⟩⟩
      have hU : upperLatticeU G N β = {0} := by
        ext x
        simp only [Finset.mem_singleton, mem_upperLatticeU_iff]
        exact ⟨fun _ ↦ funext fun v ↦ hEmpty.elim v,
          fun _ ↦ ⟨fun v ↦ hEmpty.elim v, fun u ↦ hEmpty.elim u⟩⟩
      have hcardL : (lowerLatticeL G N β).card = 1 := by rw [hL, Finset.card_singleton]
      have hcardU : (upperLatticeU G N β).card = 1 := by rw [hU, Finset.card_singleton]
      have hvol := (volume_bound G N β).1
      rw [hcardL] at hvol
      rw [hcard, hcardU]
      simpa using hvol
    · have hcard1 : (1 : ℝ) ≤ Fintype.card V := by
        exact_mod_cast Nat.pos_of_ne_zero hcard
      have hle_div : 1 ≤ (Fintype.card V : ℝ) / (α * (N : ℝ)) := by
        rw [one_le_div hαN_pos]
        exact le_trans hαN hcard1
      have hcoeff : 1 - (Fintype.card V : ℝ) / (α * (N : ℝ)) ≤ 0 := sub_nonpos.mpr hle_div
      have hmul :
          (1 - (Fintype.card V : ℝ) / (α * (N : ℝ))) * (upperLatticeU G N β).card ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoeff (Nat.cast_nonneg _)
      exact le_trans hmul (polytopeVolume_nonneg _)
  · push Not at hαN
    let s : ℝ := 1 - 1 / (α * (N : ℝ))
    have hs_pos : 0 < s := by
      dsimp [s]
      rw [sub_pos, div_lt_one hαN_pos]
      exact hαN
    have hsub : (⋃ k ∈ upperLatticeU G N β, s • unitCube k) ⊆ polytopeQ G N β :=
      Set.iUnion₂_subset fun _ hk ↦ smul_unitCube_subset_polytopeQ hα0 hα1 hβ hαN hk
    have hdisj :
        (upperLatticeU G N β : Set (V → ℕ)).PairwiseDisjoint (fun k ↦ s • unitCube k) := by
      intro k₁ _ k₂ _ hne
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      rcases hz₁ with ⟨y₁, hy₁, rfl⟩
      rcases hz₂ with ⟨y₂, hy₂, heq⟩
      have hy_eq : y₁ = y₂ := smul_right_injective (V → ℝ) hs_pos.ne' heq.symm
      subst hy_eq
      exact Set.disjoint_left.mp
        (pairwiseDisjoint_unitCube (Set.mem_univ k₁) (Set.mem_univ k₂) hne) hy₁ hy₂
    have hmeas : ∀ k ∈ upperLatticeU G N β, MeasurableSet (s • unitCube k) := fun k _ ↦
      (measurableSet_unitCube k).const_smul_of_ne_zero hs_pos.ne'
    have hvol_each : ∀ k : V → ℕ,
        volume (s • unitCube k) = ENNReal.ofReal (s ^ Fintype.card V) := by
      intro k
      rw [Measure.addHaar_smul_of_nonneg volume hs_pos.le (unitCube k), Module.finrank_pi,
        volume_unitCube k, mul_one]
    have hvol_le :
        ((upperLatticeU G N β).card : ENNReal) * ENNReal.ofReal (s ^ Fintype.card V) ≤
          volume (polytopeQ G N β) := by
      calc
        ((upperLatticeU G N β).card : ENNReal) * ENNReal.ofReal (s ^ Fintype.card V)
            = ∑ _k ∈ upperLatticeU G N β, ENNReal.ofReal (s ^ Fintype.card V) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ k ∈ upperLatticeU G N β, volume (s • unitCube k) := by
            refine Finset.sum_congr rfl fun k _ ↦ (hvol_each k).symm
        _ = volume (⋃ k ∈ upperLatticeU G N β, s • unitCube k) :=
            (measure_biUnion_finset hdisj hmeas).symm
        _ ≤ volume (polytopeQ G N β) := measure_mono hsub
    have hvol_real :
        ((upperLatticeU G N β).card : ℝ) * s ^ Fintype.card V ≤
          polytopeVolume (polytopeQ G N β) := by
      have hle := ENNReal.toReal_mono (volume_polytopeQ_ne_top G N β) hvol_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg hs_pos.le _), ← polytopeVolume_def] at hle
    have ha_ge : -2 ≤ -(1 / (α * (N : ℝ))) := by
      have hlt : 1 / (α * (N : ℝ)) < 1 := (div_lt_one hαN_pos).mpr hαN
      linarith
    have hbern :
        1 - (Fintype.card V : ℝ) / (α * (N : ℝ)) ≤ s ^ Fintype.card V := by
      have h1 := one_add_mul_le_pow ha_ge (Fintype.card V)
      have hs_add : s = 1 + -(1 / (α * (N : ℝ))) := by
        dsimp [s]
        ring
      have hlin :
          1 - (Fintype.card V : ℝ) / (α * (N : ℝ)) =
            1 + (Fintype.card V : ℝ) * -(1 / (α * (N : ℝ))) := by
        ring
      rw [← hlin, ← hs_add] at h1
      exact h1
    calc
      (1 - (Fintype.card V : ℝ) / (α * (N : ℝ))) * (upperLatticeU G N β).card
          ≤ s ^ Fintype.card V * (upperLatticeU G N β).card :=
            mul_le_mul_of_nonneg_right hbern (Nat.cast_nonneg _)
      _ = ((upperLatticeU G N β).card : ℝ) * s ^ Fintype.card V := mul_comm _ _
      _ ≤ polytopeVolume (polytopeQ G N β) := hvol_real

/-- Prefix-graph specialization of `volume_bound` for `G_n`. -/
theorem volume_bound_prefix {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (n : ℕ) (hn : n ≤ m) (N : ℕ) (β : Fin n → ℝ) :
    ((lowerLatticeL (inducedPrefixGraph G n hn) N β).card : ℝ) ≤
        polytopeVolume (polytopeQ (inducedPrefixGraph G n hn) N β) ∧
      polytopeVolume (polytopeQ (inducedPrefixGraph G n hn) N β) ≤
        (upperLatticeU (inducedPrefixGraph G n hn) N β).card :=
  volume_bound (inducedPrefixGraph G n hn) N β

/-- Prefix-graph specialization of `volume_approximation` for `G_n`. -/
theorem volume_approximation_prefix {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (n : ℕ) (hn : n ≤ m) {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    {β : Fin n → ℝ} (hβ : ∀ i, α * (N : ℝ) ≤ β i) :
    (1 - (n : ℝ) / (α * (N : ℝ))) * (upperLatticeU (inducedPrefixGraph G n hn) N β).card ≤
        polytopeVolume (polytopeQ (inducedPrefixGraph G n hn) N β) ∧
      polytopeVolume (polytopeQ (inducedPrefixGraph G n hn) N β) ≤
        (upperLatticeU (inducedPrefixGraph G n hn) N β).card := by
  simpa [Fintype.card_fin] using
    volume_approximation (inducedPrefixGraph G n hn) hN hα0 hα1 hβ

/-- Direct volume approximation for `restrictedIndepSetPolytope G α` via the partition function
$Z(G)$ at relaxation parameter `N`. -/
theorem polytopeVolume_restrictedIndepSetPolytope_approx
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ} (hN : 0 < N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    (1 - (Fintype.card V : ℝ) / (α * (N : ℝ))) *
          (partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none) : ℝ) ≤
        (N : ℝ) ^ Fintype.card V * polytopeVolume (restrictedIndepSetPolytope G α) ∧
      (N : ℝ) ^ Fintype.card V * polytopeVolume (restrictedIndepSetPolytope G α) ≤
        (partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none) : ℝ) := by
  have hβ : ∀ _v : V, α * (N : ℝ) ≤ (1 - α) * (N : ℝ) := fun _ ↦
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  have happrox := volume_approximation G hN hα0 hα1 hβ
  rw [polytopeVolume_polytopeQ_const G α hN,
    upperLatticeU_card_eq_partitionFn G (by linarith) (fun _ ↦ rfl)] at happrox
  exact happrox

end Bounds

end VolumeBounds

end Papers.arxiv_2312_03906
