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

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2305_07588.Defs
public import Papers.arxiv_2305_07588.Groupoid

import Mathlib.Tactic.Group

/-!
# Graph Colourings as Graph-of-Groups Realisations and Unique Colourability

This module formalizes Section 4.5 (`sec: graph_colourings`) of Vermant and Stokes
(`arXiv:2305.07588v3`): graph-of-groups realisations of simple graphs in the symmetric group
$S_n$ arising from proper $n$-colourings, the equivalence between global rigidity and unique
$n$-colourability for $n \ge 3$, Kempe-chain connectedness for uniquely colourable graphs,
unique $\Lambda$-colourability, and the tensor-product section correspondence.

## Main declarations

* `Papers.arxiv_2305_07588.perm_exists_pair_map`,
  `Papers.arxiv_2305_07588.fixedPoints_stabilizer_perm_eq_singleton`,
  `Papers.arxiv_2305_07588.stabilizer_perm_eq_iff`,
  `Papers.arxiv_2305_07588.normalizer_stabilizer_perm_eq_self`,
  `Papers.arxiv_2305_07588.stabilizer_perm_fin2_eq`: 2-transitivity and point-stabilizer
  rigidity of $S_n$ for $n \ge 3$, together with sharpness at $n = 2$.
* `Papers.arxiv_2305_07588.coloringRealisation`,
  `Papers.arxiv_2305_07588.coloringRealisation_subgroup_inr_mk`,
  `Papers.arxiv_2305_07588.coloringRealisation_injective`,
  `Papers.arxiv_2305_07588.isotropySubgroup_coloringRealisation_eq`: the graph-of-groups
  realisation $\rho_c$ of a proper $n$-colouring $c \colon \Gamma \to K_n$ in $S_n$.
* `Papers.arxiv_2305_07588.coloringOfMotion`,
  `Papers.arxiv_2305_07588.coloringRealisation_motion_existsUnique`,
  `Papers.arxiv_2305_07588.coloringRealisation_exists_motion`: Proposition (L1464–1467),
  identifying motions of $\rho_c$ with transitions to proper $n$-colourings for $n \ge 3$.
* `Papers.arxiv_2305_07588.IsUniquelyColorable`,
  `Papers.arxiv_2305_07588.areCongruent_coloringRealisation_iff`,
  `Papers.arxiv_2305_07588.isGloballyRigid_coloringRealisation_iff_isUniquelyColorable`,
  `Papers.arxiv_2305_07588.preconnected_induce_twoColors_of_isUniquelyColorable`: unique
  $n$-colourability, global rigidity equivalence (Corollary, L1469), and two-colour subgraph
  connectedness (L1473).
* `Papers.arxiv_2305_07588.tensorProduct`, `Papers.arxiv_2305_07588.tensorProductProj`,
  `Papers.arxiv_2305_07588.tensorProductSectionsEquivHom`,
  `Papers.arxiv_2305_07588.IsUniquelyHomColorable`,
  `Papers.arxiv_2305_07588.isUniquelyHomColorable_top_iff`: tensor-product sections and
  unique $\Lambda$-colourability (Example, L1479–1491).
* `Papers.arxiv_2305_07588.isUniquelyColorable_completeGraph_fin3`,
  `Papers.arxiv_2305_07588.isGloballyRigid_coloringRealisation_completeGraph_fin3`,
  `Papers.arxiv_2305_07588.path3Graph`,
  `Papers.arxiv_2305_07588.not_isUniquelyColorable_path3Graph`,
  `Papers.arxiv_2305_07588.not_isGloballyRigid_coloringRealisation_path3Graph`: concrete
  non-vacuity witnesses in $S_3$ ($K_3$ globally rigid; $P_3$ flexible).

## Source correspondence

Corresponds to Section 4.5 (`sec: graph_colourings`) of `arXiv:2305.07588v3`
(`First_revision27August2024.tex`, lines 1453–1491):

* Proper $n$-colourings and unique $n$-colourability (L1456): `IsUniquelyColorable`.
* Realisation $\rho_c$ of a proper $n$-colouring (L1458–1463): `coloringRealisation`,
  `coloringRealisation_subgroup_inr_mk`, `swap_not_mem_coloringRealisation_edge`.
* Proposition (L1464–1467): `coloringRealisation_motion_existsUnique`,
  `coloringRealisation_exists_motion`.
* Congruence and global rigidity corollary (L1469): `areCongruent_coloringRealisation_iff`,
  `isGloballyRigid_coloringRealisation_iff_isUniquelyColorable`.
* Two-colour induced subgraph connectedness (L1473):
  `preconnected_induce_twoColors_of_isUniquelyColorable`.
* Unique $\Lambda$-colourability and tensor-product sections (Example, L1479–1491):
  `IsUniquelyHomColorable`, `isUniquelyHomColorable_top_iff`, `tensorProduct`,
  `tensorProductProj`, `tensorProductSectionsEquivHom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_07588

/-! ### Symmetric group $S_n$ point-stabilizer lemmas -/

section SymmetricGroup

/-- The symmetric group `Equiv.Perm (Fin n)` acts 2-transitively on `Fin n`: any ordered pair of
distinct elements can be mapped to any other ordered pair of distinct elements. -/
theorem perm_exists_pair_map {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) :
    ∃ g : Equiv.Perm (Fin n), g a₁ = a₂ ∧ g b₁ = b₂ := by
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap a₁ a₂
  have hσ₁a : σ₁ a₁ = a₂ := Equiv.swap_apply_left a₁ a₂
  have hσ₁b_ne : σ₁ b₁ ≠ a₂ := by
    intro heq
    have : b₁ = a₁ := σ₁.injective (heq.trans hσ₁a.symm)
    exact h₁ this.symm
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ b₁) b₂
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hσ₁a]
    exact Equiv.swap_apply_of_ne_of_ne hσ₁b_ne.symm h₂
  · rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left (σ₁ b₁) b₂

/-- For $n \ge 3$, every point $a \in \mathrm{Fin}\,n$ is the unique fixed point of its
stabiliser in $S_n$. -/
theorem fixedPoints_stabilizer_perm_eq_singleton {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    MulAction.fixedPoints (MulAction.stabilizer (Equiv.Perm (Fin n)) a) (Fin n) = {a} := by
  ext b
  simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
  constructor
  · intro hb
    by_contra hba
    have hthird : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
      let x₀ : Fin n := ⟨0, by omega⟩
      let x₁ : Fin n := ⟨1, by omega⟩
      let x₂ : Fin n := ⟨2, by omega⟩
      by_cases h0a : x₀ = a
      · by_cases h1b : x₁ = b
        · exact ⟨x₂, by intro h; rw [← h0a] at h; simp [Fin.ext_iff, x₀, x₂] at h,
            by intro h; rw [← h1b] at h; simp [Fin.ext_iff, x₁, x₂] at h⟩
        · exact ⟨x₁, by intro h; rw [← h0a] at h; simp [Fin.ext_iff, x₀, x₁] at h, h1b⟩
      · by_cases h0b : x₀ = b
        · by_cases h1a : x₁ = a
          · exact ⟨x₂, by intro h; rw [← h1a] at h; simp [Fin.ext_iff, x₁, x₂] at h,
              by intro h; rw [← h0b] at h; simp [Fin.ext_iff, x₀, x₂] at h⟩
          · exact ⟨x₁, h1a, by intro h; rw [← h0b] at h; simp [Fin.ext_iff, x₀, x₁] at h⟩
        · exact ⟨x₀, h0a, h0b⟩
    rcases hthird with ⟨c, hca, hcb⟩
    have hswap_mem : Equiv.swap b c ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) a := by
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hba) (Ne.symm hca)
    have hfix : (Equiv.swap b c) b = b := hb ⟨Equiv.swap b c, hswap_mem⟩
    rw [Equiv.swap_apply_left] at hfix
    exact hcb hfix
  · rintro rfl ⟨g, hg⟩
    exact MulAction.mem_stabilizer_iff.mp hg

/-- For $n \ge 3$, two point stabilisers in $S_n$ coincide if and only if they stabilise the
same point. -/
theorem stabilizer_perm_eq_iff {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} :
    MulAction.stabilizer (Equiv.Perm (Fin n)) a = MulAction.stabilizer (Equiv.Perm (Fin n)) b ↔
      a = b := by
  constructor
  · intro h
    have hb : b ∈ MulAction.fixedPoints (MulAction.stabilizer (Equiv.Perm (Fin n)) a) (Fin n) := by
      rw [MulAction.mem_fixedPoints]
      rintro ⟨g, hg⟩
      rw [h, MulAction.mem_stabilizer_iff] at hg
      exact hg
    rw [fixedPoints_stabilizer_perm_eq_singleton hn a, Set.mem_singleton_iff] at hb
    exact hb.symm
  · rintro rfl
    rfl

/-- For $n \ge 3$, every point stabiliser in $S_n$ is self-normalising. -/
theorem normalizer_stabilizer_perm_eq_self {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    Subgroup.normalizer (MulAction.stabilizer (Equiv.Perm (Fin n)) a : Set (Equiv.Perm (Fin n))) =
      MulAction.stabilizer (Equiv.Perm (Fin n)) a :=
  normalizer_stabilizer_eq_of_fixedPoints_eq_singleton a
    (fixedPoints_stabilizer_perm_eq_singleton hn a)

/-- Sharpness of $n \ge 3$: in $S_2$, the stabilisers of $0$ and $1$ coincide (both are trivial). -/
theorem stabilizer_perm_fin2_eq :
    MulAction.stabilizer (Equiv.Perm (Fin 2)) (0 : Fin 2) =
      MulAction.stabilizer (Equiv.Perm (Fin 2)) (1 : Fin 2) := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  constructor
  · intro h0
    have hne : g 1 ≠ 0 := by
      intro h1
      have : (1 : Fin 2) = 0 := g.injective (h1.trans h0.symm)
      exact absurd this (by decide)
    omega
  · intro h1
    have hne : g 0 ≠ 1 := by
      intro h0
      have : (0 : Fin 2) = 1 := g.injective (h0.trans h1.symm)
      exact absurd this (by decide)
    omega

end SymmetricGroup

/-! ### Graph-of-groups realisation of a proper $n$-colouring (L1458–1463) -/

section ColoringRealisation

variable {V : Type*} {n : ℕ}

/-- The graph-of-groups realisation $\rho_c$ of a simple graph $\Gamma$ in $S_n$ associated to a
proper $n$-colouring $c \colon \Gamma \to K_n$ (Section 4.5, L1458–1463):
$\rho_c(v) = \mathrm{Stab}_{S_n}(c(v))$ and
$\rho_c(e) = \bigcap_{u \in e} \mathrm{Stab}_{S_n}(c(u))$. -/
def coloringRealisation (Γ : SimpleGraph V) (c : Γ.Coloring (Fin n)) :
    Realisation (simpleGraphToIncidenceHypergraph Γ) (Equiv.Perm (Fin n)) where
  subgroup
    | Sum.inl v => MulAction.stabilizer (Equiv.Perm (Fin n)) (c v)
    | Sum.inr e =>
        ⨅ u : { u : V // u ∈ (e : Sym2 V) },
          MulAction.stabilizer (Equiv.Perm (Fin n)) (c u.1)

/-- Definitional unfolding of `coloringRealisation`. -/
theorem coloringRealisation_def (Γ : SimpleGraph V) (c : Γ.Coloring (Fin n)) :
    coloringRealisation Γ c =
      ⟨fun
        | Sum.inl v => MulAction.stabilizer (Equiv.Perm (Fin n)) (c v)
        | Sum.inr e =>
            ⨅ u : { u : V // u ∈ (e : Sym2 V) },
              MulAction.stabilizer (Equiv.Perm (Fin n)) (c u.1)⟩ := by
  rfl

@[simp]
theorem coloringRealisation_subgroup_inl (Γ : SimpleGraph V) (c : Γ.Coloring (Fin n)) (v : V) :
    (coloringRealisation Γ c).subgroup (Sum.inl v) =
      MulAction.stabilizer (Equiv.Perm (Fin n)) (c v) := by
  rfl

@[simp]
theorem coloringRealisation_subgroup_inr (Γ : SimpleGraph V) (c : Γ.Coloring (Fin n))
    (e : Γ.edgeSet) :
    (coloringRealisation Γ c).subgroup (Sum.inr e) =
      ⨅ u : { u : V // u ∈ (e : Sym2 V) },
        MulAction.stabilizer (Equiv.Perm (Fin n)) (c u.1) := by
  rfl

/-- For an edge $e = \{v, w\}$, the edge subgroup $\rho_c(e)$ equals
$\mathrm{Stab}_{S_n}(c(v)) \cap \mathrm{Stab}_{S_n}(c(w))$ (L1461). -/
theorem coloringRealisation_subgroup_inr_mk (Γ : SimpleGraph V) (c : Γ.Coloring (Fin n))
    {e : Γ.edgeSet} {v w : V} (he : (e : Sym2 V) = s(v, w)) :
    (coloringRealisation Γ c).subgroup (Sum.inr e) =
      MulAction.stabilizer (Equiv.Perm (Fin n)) (c v) ⊓
        MulAction.stabilizer (Equiv.Perm (Fin n)) (c w) := by
  ext g
  simp only [coloringRealisation_subgroup_inr, Subgroup.mem_iInf, Subgroup.mem_inf]
  constructor
  · intro h
    exact ⟨h ⟨v, by rw [he]; exact Sym2.mem_mk_left v w⟩,
      h ⟨w, by rw [he]; exact Sym2.mem_mk_right v w⟩⟩
  · rintro ⟨hv, hw⟩ ⟨u, hu⟩
    rw [he, Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact hv
    · exact hw

/-- For every incidence $v * e$ of `Γ`, the incidence subgroup $\rho_c(v * e)$ coincides with the
edge subgroup $\rho_c(e)$. -/
theorem coloringRealisation_subgroupAt_inr (Γ : SimpleGraph V) (c : Γ.Coloring (Fin n))
    (i : Incidence (simpleGraphToIncidenceHypergraph Γ)) :
    (coloringRealisation Γ c).subgroupAt (Sum.inr i) =
      (coloringRealisation Γ c).subgroup (Sum.inr i.edge) := by
  rw [Realisation.subgroupAt_inr, inf_eq_right]
  rw [coloringRealisation_subgroup_inr, coloringRealisation_subgroup_inl]
  exact iInf_le (fun u : { u : V // u ∈ (i.edge : Sym2 V) } ↦
    MulAction.stabilizer (Equiv.Perm (Fin n)) (c u.1))
    ⟨i.vertex, (simpleGraphToIncidenceHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem⟩

/-- Swapping the two colours of an edge $e = \{v, w\}$ does not belong to $\rho_c(e)$ (L1463). -/
theorem swap_not_mem_coloringRealisation_edge (Γ : SimpleGraph V) (c : Γ.Coloring (Fin n))
    {e : Γ.edgeSet} {v w : V} (he : (e : Sym2 V) = s(v, w)) :
    Equiv.swap (c v) (c w) ∉ (coloringRealisation Γ c).subgroup (Sum.inr e) := by
  rw [coloringRealisation_subgroup_inr_mk Γ c he, Subgroup.mem_inf,
    MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.swap_apply_left]
  have hadj : Γ.Adj v w := Γ.mem_edgeSet.mp (he ▸ e.2)
  exact fun h ↦ c.valid hadj h.1.symm

/-- For $n \ge 3$, the assignment $c \mapsto \rho_c$ is injective on proper $n$-colourings. -/
theorem coloringRealisation_injective (Γ : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (coloringRealisation Γ (n := n)) := by
  intro c₁ c₂ h
  apply DFunLike.ext
  intro v
  have hv := congrArg (fun ρ ↦ ρ.subgroup (Sum.inl v)) h
  simp only [coloringRealisation_subgroup_inl] at hv
  exact (stabilizer_perm_eq_iff hn).mp hv

/-- For $n \ge 3$, the isotropy subgroup of `coloringRealisation Γ c` equals the product subgroup
$\prod_x \rho_c(x)$ (by Proposition `normalizer-lemmaMotions`). -/
theorem isotropySubgroup_coloringRealisation_eq (Γ : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n)
    (c : Γ.Coloring (Fin n)) :
    isotropySubgroup (coloringRealisation Γ c) =
      stabilizerPiSubgroup (coloringRealisation Γ c) := by
  apply isotropySubgroup_eq_of_vertex_selfNormalising
  · intro v
    rw [coloringRealisation_subgroup_inl]
    exact normalizer_stabilizer_perm_eq_self hn (c v)
  · intro e
    ext g
    simp only [coloringRealisation_subgroup_inr, coloringRealisation_subgroup_inl,
      Subgroup.mem_iInf]
    constructor
    · intro h ⟨u, hu⟩
      exact h ⟨u, (simpleGraphToIncidenceHypergraph_inc Γ u e).mp hu⟩
    · intro h ⟨u, hu⟩
      exact h ⟨u, (simpleGraphToIncidenceHypergraph_inc Γ u e).mpr hu⟩

end ColoringRealisation

/-! ### Proposition (L1464–1467): Motions and proper $n$-colourings -/

section MotionProposition

variable {V : Type*} {n : ℕ}

private theorem motion_edge_apply_eq_vertex_apply {Γ : SimpleGraph V} {c : Γ.Coloring (Fin n)}
    {M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → Equiv.Perm (Fin n)}
    (hM : IsMotion (coloringRealisation Γ c) M)
    {v : V} {e : Γ.edgeSet} (hve : v ∈ (e : Sym2 V)) :
    M (Sum.inl (Sum.inr e)) (c v) = M (Sum.inl (Sum.inl v)) (c v) := by
  let i : Incidence (simpleGraphToIncidenceHypergraph Γ) :=
    ⟨v, e, (simpleGraphToIncidenceHypergraph_inc Γ v e).mpr hve⟩
  have hi := isMotion_iff.mp hM i
  have hv : (M (Sum.inr i))⁻¹ * M (Sum.inl (Sum.inl v)) ∈
      MulAction.stabilizer (Equiv.Perm (Fin n)) (c v) := hi.1
  have he : (M (Sum.inr i))⁻¹ * M (Sum.inl (Sum.inr e)) ∈
      MulAction.stabilizer (Equiv.Perm (Fin n)) (c v) := by
    have he' := hi.2
    rw [coloringRealisation_subgroup_inr, Subgroup.mem_iInf] at he'
    exact he' ⟨v, hve⟩
  have hprod : ((M (Sum.inr i))⁻¹ * M (Sum.inl (Sum.inr e)))⁻¹ *
        ((M (Sum.inr i))⁻¹ * M (Sum.inl (Sum.inl v))) ∈
      MulAction.stabilizer (Equiv.Perm (Fin n)) (c v) :=
    (MulAction.stabilizer (Equiv.Perm (Fin n)) (c v)).mul_mem
      ((MulAction.stabilizer (Equiv.Perm (Fin n)) (c v)).inv_mem he) hv
  have hEq : ((M (Sum.inr i))⁻¹ * M (Sum.inl (Sum.inr e)))⁻¹ *
        ((M (Sum.inr i))⁻¹ * M (Sum.inl (Sum.inl v))) =
      (M (Sum.inl (Sum.inr e)))⁻¹ * M (Sum.inl (Sum.inl v)) := by
    group
  rw [hEq, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.Perm.mul_apply] at hprod
  have hact := congrArg (M (Sum.inl (Sum.inr e))) hprod
  simpa using hact.symm

/-- The proper $n$-colouring $c'(v) = M_v(c(v))$ induced by a motion `M` of
`coloringRealisation Γ c`. -/
def coloringOfMotion {Γ : SimpleGraph V} {c : Γ.Coloring (Fin n)}
    {M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → Equiv.Perm (Fin n)}
    (hM : IsMotion (coloringRealisation Γ c) M) : Γ.Coloring (Fin n) :=
  SimpleGraph.Coloring.mk (fun v ↦ M (Sum.inl (Sum.inl v)) (c v)) fun {v w} hadj ↦ by
    let e : Γ.edgeSet := ⟨s(v, w), Γ.mem_edgeSet.mpr hadj⟩
    have hv := motion_edge_apply_eq_vertex_apply hM (e := e) (Sym2.mem_mk_left v w)
    have hw := motion_edge_apply_eq_vertex_apply hM (e := e) (Sym2.mem_mk_right v w)
    rw [← hv, ← hw]
    exact (M (Sum.inl (Sum.inr e))).injective.ne (c.valid hadj)

/-- Definitional unfolding of `coloringOfMotion`. -/
theorem coloringOfMotion_def {Γ : SimpleGraph V} {c : Γ.Coloring (Fin n)}
    {M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → Equiv.Perm (Fin n)}
    (hM : IsMotion (coloringRealisation Γ c) M) :
    coloringOfMotion hM =
      SimpleGraph.Coloring.mk (fun v ↦ M (Sum.inl (Sum.inl v)) (c v)) (fun {v w} hadj ↦ by
        let e : Γ.edgeSet := ⟨s(v, w), Γ.mem_edgeSet.mpr hadj⟩
        have hv := motion_edge_apply_eq_vertex_apply hM (e := e) (Sym2.mem_mk_left v w)
        have hw := motion_edge_apply_eq_vertex_apply hM (e := e) (Sym2.mem_mk_right v w)
        rw [← hv, ← hw]
        exact (M (Sum.inl (Sum.inr e))).injective.ne (c.valid hadj)) := by
  rfl

@[simp]
theorem coloringOfMotion_apply {Γ : SimpleGraph V} {c : Γ.Coloring (Fin n)}
    {M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → Equiv.Perm (Fin n)}
    (hM : IsMotion (coloringRealisation Γ c) M) (v : V) :
    coloringOfMotion hM v = M (Sum.inl (Sum.inl v)) (c v) := by
  rfl

/-- Conjugating `coloringRealisation Γ c` by a motion `M` yields the realisation of
`coloringOfMotion hM`. -/
theorem conjRealisation_coloringRealisation_eq_coloringOfMotion {Γ : SimpleGraph V}
    {c : Γ.Coloring (Fin n)}
    {M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → Equiv.Perm (Fin n)}
    (hM : IsMotion (coloringRealisation Γ c) M) :
    conjRealisation (coloringRealisation Γ c) M = coloringRealisation Γ (coloringOfMotion hM) := by
  ext x g
  rcases x with v | e
  · simp only [conjRealisation_subgroup, coloringRealisation_subgroup_inl,
      conjSubgroup_stabilizer, Equiv.Perm.smul_def, coloringOfMotion_apply]
  · simp only [conjRealisation_subgroup, coloringRealisation_subgroup_inr,
      conjSubgroup_iInf, conjSubgroup_stabilizer, Equiv.Perm.smul_def, Subgroup.mem_iInf]
    constructor
    · intro h ⟨u, hu⟩
      have h1 := h ⟨u, hu⟩
      rw [motion_edge_apply_eq_vertex_apply hM hu] at h1
      exact h1
    · intro h ⟨u, hu⟩
      have h1 := h ⟨u, hu⟩
      rw [coloringOfMotion_apply, ← motion_edge_apply_eq_vertex_apply hM hu] at h1
      exact h1

/-- Proposition (Section 4.5, L1464–1467), part 1: for $n \ge 3$ and any motion $M$ of
$\rho_c(\Gamma)$, there exists a unique proper $n$-colouring $c'$ such that
$\rho_c(\Gamma)^M = \rho_{c'}(\Gamma)$. -/
theorem coloringRealisation_motion_existsUnique {Γ : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (c : Γ.Coloring (Fin n))
    {M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → Equiv.Perm (Fin n)}
    (hM : IsMotion (coloringRealisation Γ c) M) :
    ∃! c' : Γ.Coloring (Fin n),
      conjRealisation (coloringRealisation Γ c) M = coloringRealisation Γ c' := by
  refine ⟨coloringOfMotion hM, conjRealisation_coloringRealisation_eq_coloringOfMotion hM, ?_⟩
  intro c' hc'
  apply coloringRealisation_injective Γ hn
  exact hc'.symm.trans (conjRealisation_coloringRealisation_eq_coloringOfMotion hM)

/-- Proposition (Section 4.5, L1464–1467), part 2: for any two proper $n$-colourings $c, c'$ of
$\Gamma$, there exists a motion $M$ of $\rho_c$ such that $\rho_c^M = \rho_{c'}$. -/
theorem coloringRealisation_exists_motion (Γ : SimpleGraph V) (c c' : Γ.Coloring (Fin n)) :
    ∃ M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → Equiv.Perm (Fin n),
      IsMotion (coloringRealisation Γ c) M ∧
      conjRealisation (coloringRealisation Γ c) M = coloringRealisation Γ c' := by
  have hedge_perm : ∀ e : Γ.edgeSet,
      ∃ g : Equiv.Perm (Fin n), ∀ u : V, u ∈ (e : Sym2 V) → g (c u) = c' u := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ v w =>
      have hadj : Γ.Adj v w := Γ.mem_edgeSet.mp he
      obtain ⟨g, hgv, hgw⟩ := perm_exists_pair_map (c.valid hadj) (c'.valid hadj)
      refine ⟨g, fun u hu ↦ ?_⟩
      rw [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact hgv
      · exact hgw
  choose gEdge hgEdge using hedge_perm
  let M : ElemIdx (simpleGraphToIncidenceHypergraph Γ) → Equiv.Perm (Fin n)
    | Sum.inl (Sum.inl v) => Equiv.swap (c v) (c' v)
    | Sum.inl (Sum.inr e) => gEdge e
    | Sum.inr i => gEdge i.edge
  refine ⟨M, ?_, ?_⟩
  · rw [isMotion_iff]
    intro i
    constructor
    · rw [coloringRealisation_subgroup_inl, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def,
        Equiv.Perm.mul_apply]
      change (gEdge i.edge)⁻¹ (Equiv.swap (c i.vertex) (c' i.vertex) (c i.vertex)) = c i.vertex
      have hinc : i.vertex ∈ (i.edge : Sym2 V) :=
        (simpleGraphToIncidenceHypergraph_inc Γ i.vertex i.edge).mp i.inc_mem
      rw [Equiv.swap_apply_left, ← hgEdge i.edge i.vertex hinc]
      exact (gEdge i.edge).symm_apply_apply (c i.vertex)
    · change (gEdge i.edge)⁻¹ * gEdge i.edge ∈ (coloringRealisation Γ c).subgroup (Sum.inr i.edge)
      rw [inv_mul_cancel]
      exact ((coloringRealisation Γ c).subgroup (Sum.inr i.edge)).one_mem
  · ext x g
    rcases x with v | e
    · simp only [conjRealisation_subgroup, coloringRealisation_subgroup_inl,
        conjSubgroup_stabilizer, Equiv.Perm.smul_def]
      change g ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) (Equiv.swap (c v) (c' v) (c v)) ↔
        g ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) (c' v)
      rw [Equiv.swap_apply_left]
    · simp only [conjRealisation_subgroup, coloringRealisation_subgroup_inr,
        conjSubgroup_iInf, conjSubgroup_stabilizer, Equiv.Perm.smul_def, Subgroup.mem_iInf]
      constructor
      · intro h ⟨u, hu⟩
        have h1 := h ⟨u, hu⟩
        change g ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) (gEdge e (c u)) at h1
        rwa [hgEdge e u hu] at h1
      · intro h ⟨u, hu⟩
        have h1 := h ⟨u, hu⟩
        change g ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) (gEdge e (c u))
        rwa [hgEdge e u hu]

end MotionProposition

/-! ### Unique $n$-colourability and global rigidity (L1456, L1469–1473) -/

section UniqueColorability

variable {V : Type*}

/-- A simple graph $\Gamma$ is uniquely $n$-colourable if it admits at least one proper
$n$-colouring and any two proper $n$-colourings agree up to a permutation of the $n$ colours
(Section 4.5, L1456). -/
def IsUniquelyColorable (Γ : SimpleGraph V) (n : ℕ) : Prop :=
  Nonempty (Γ.Coloring (Fin n)) ∧
    ∀ c c' : Γ.Coloring (Fin n), ∃ σ : Equiv.Perm (Fin n), ∀ v : V, σ (c v) = c' v

/-- Definitional unfolding of `IsUniquelyColorable`. -/
theorem isUniquelyColorable_def (Γ : SimpleGraph V) (n : ℕ) :
    IsUniquelyColorable Γ n =
      (Nonempty (Γ.Coloring (Fin n)) ∧
        ∀ c c' : Γ.Coloring (Fin n), ∃ σ : Equiv.Perm (Fin n), ∀ v : V, σ (c v) = c' v) := by
  rfl

@[simp]
theorem isUniquelyColorable_iff (Γ : SimpleGraph V) (n : ℕ) :
    IsUniquelyColorable Γ n ↔
      Nonempty (Γ.Coloring (Fin n)) ∧
        ∀ c c' : Γ.Coloring (Fin n), ∃ σ : Equiv.Perm (Fin n), ∀ v : V, σ (c v) = c' v := by
  rfl

/-- For $n \ge 3$, two colouring realisations $\rho_c$ and $\rho_{c'}$ are congruent in $S_n$ if
and only if $c$ and $c'$ agree up to a permutation of colours (L1469). -/
theorem areCongruent_coloringRealisation_iff {n : ℕ} (hn : 3 ≤ n) {Γ : SimpleGraph V}
    (c c' : Γ.Coloring (Fin n)) :
    AreCongruent (coloringRealisation Γ c) (coloringRealisation Γ c') ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ v : V, σ (c v) = c' v := by
  rw [areCongruent_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun v ↦ ?_⟩
    have hv := hσ (Sum.inl v)
    simp only [coloringRealisation_subgroup_inl, conjSubgroup_stabilizer,
      Equiv.Perm.smul_def] at hv
    exact (stabilizer_perm_eq_iff hn).mp hv
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun x ↦ ?_⟩
    rcases x with v | e
    · simp only [coloringRealisation_subgroup_inl, conjSubgroup_stabilizer,
        Equiv.Perm.smul_def, hσ v]
    · simp only [coloringRealisation_subgroup_inr, conjSubgroup_iInf,
        conjSubgroup_stabilizer, Equiv.Perm.smul_def]
      congr 1
      funext u
      rw [hσ u.1]

/-- Corollary (Section 4.5, L1469): for $n \ge 3$ and any proper $n$-colouring $c$ of $\Gamma$,
the graph-of-groups realisation $\rho_c(\Gamma)$ in $S_n$ is globally rigid if and only if
$\Gamma$ is uniquely $n$-colourable. -/
theorem isGloballyRigid_coloringRealisation_iff_isUniquelyColorable {n : ℕ} (hn : 3 ≤ n)
    {Γ : SimpleGraph V} (c : Γ.Coloring (Fin n)) :
    IsGloballyRigid (coloringRealisation Γ c) ↔ IsUniquelyColorable Γ n := by
  constructor
  · intro hgr
    rw [isGloballyRigid_iff] at hgr
    refine ⟨⟨c⟩, fun c₁ c₂ ↦ ?_⟩
    obtain ⟨M₁, hM₁, hconj₁⟩ := coloringRealisation_exists_motion Γ c c₁
    obtain ⟨M₂, hM₂, hconj₂⟩ := coloringRealisation_exists_motion Γ c c₂
    have hcong₁ : AreCongruent (coloringRealisation Γ c) (coloringRealisation Γ c₁) := by
      rw [← hconj₁]
      exact hgr M₁ hM₁
    have hcong₂ : AreCongruent (coloringRealisation Γ c) (coloringRealisation Γ c₂) := by
      rw [← hconj₂]
      exact hgr M₂ hM₂
    obtain ⟨σ₁, hσ₁⟩ := (areCongruent_coloringRealisation_iff hn c c₁).mp hcong₁
    obtain ⟨σ₂, hσ₂⟩ := (areCongruent_coloringRealisation_iff hn c c₂).mp hcong₂
    refine ⟨σ₂ * σ₁⁻¹, fun v ↦ ?_⟩
    rw [Equiv.Perm.mul_apply, ← hσ₁ v]
    change σ₂ (σ₁.symm (σ₁ (c v))) = c₂ v
    rw [σ₁.symm_apply_apply, hσ₂ v]
  · intro huniq
    rw [isGloballyRigid_iff]
    intro M hM
    obtain ⟨c', hc', _⟩ := coloringRealisation_motion_existsUnique hn c hM
    rw [hc']
    exact (areCongruent_coloringRealisation_iff hn c c').mpr (huniq.2 c c')

/-- Sharpness of $n \ge 3$ in Corollary (L1469): for $n = 2$, every colouring realisation in $S_2$
is trivially globally rigid because both point stabilisers in $S_2$ are trivial. -/
theorem isGloballyRigid_coloringRealisation_fin2 {Γ : SimpleGraph V} (c : Γ.Coloring (Fin 2)) :
    IsGloballyRigid (coloringRealisation Γ c) := by
  have hstab_bot : ∀ a : Fin 2, MulAction.stabilizer (Equiv.Perm (Fin 2)) a = ⊥ := by
    intro a
    ext g
    simp only [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Subgroup.mem_bot]
    constructor
    · intro hga
      apply Equiv.ext
      intro x
      have ha0 : g 0 = 0 := by
        fin_cases a
        · exact hga
        · exact (Subgroup.ext_iff.mp stabilizer_perm_fin2_eq g).mpr hga
      have ha1 : g 1 = 1 := (Subgroup.ext_iff.mp stabilizer_perm_fin2_eq g).mp ha0
      fin_cases x
      · exact ha0
      · exact ha1
    · rintro rfl
      rfl
  have hconj_bot : ∀ σ : Equiv.Perm (Fin 2), conjSubgroup σ ⊥ = ⊥ := by
    intro σ
    ext g
    simp only [mem_conjSubgroup_iff, Subgroup.mem_bot]
    constructor
    · intro h
      have h1 := congrArg (fun x ↦ σ * x * σ⁻¹) h
      simpa [mul_assoc] using h1
    · rintro rfl
      simp
  rw [isGloballyRigid_iff]
  intro M _
  refine areCongruent_iff.mpr ⟨1, fun x ↦ ?_⟩
  rcases x with v | e
  · simp [hstab_bot, hconj_bot]
  · simp only [conjRealisation_subgroup, coloringRealisation_subgroup_inr, conjSubgroup_one,
      conjSubgroup_iInf]
    congr 1
    funext u
    simp [hstab_bot, hconj_bot]

/-- Kempe-chain connectedness (Section 4.5, L1473; Harary–Hedetniemi–Robinson 1969): if $\Gamma$
is uniquely $n$-colourable with proper $n$-colouring $c$, then for any two distinct colours
$i \ne j$, the induced subgraph on $V_{ij} = \{v \in V \mid c(v) = i \text{ or } c(v) = j\}$ is
preconnected. -/
theorem preconnected_induce_twoColors_of_isUniquelyColorable {n : ℕ} {Γ : SimpleGraph V}
    (huniq : IsUniquelyColorable Γ n) (c : Γ.Coloring (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (Γ.induce { v : V | c v = i ∨ c v = j }).Preconnected := by
  classical
  set S : Set V := { v : V | c v = i ∨ c v = j }
  intro u w
  by_contra hnr
  let inComp : V → Prop := fun v ↦ ∃ hv : v ∈ S, (Γ.induce S).Reachable u ⟨v, hv⟩
  let c' : Γ.Coloring (Fin n) :=
    SimpleGraph.Coloring.mk
      (fun v ↦ if inComp v then Equiv.swap i j (c v) else c v)
      (fun {x y} hadj ↦ by
        by_cases hx : inComp x <;> by_cases hy : inComp y
        · simp only [hx, hy, ↓reduceIte]
          exact (Equiv.swap i j).injective.ne (c.valid hadj)
        · simp only [hx, hy, ↓reduceIte]
          rcases hx with ⟨hxS, hreach⟩
          have hy_notS : y ∉ S := fun hyS ↦
            hy ⟨hyS, hreach.trans (SimpleGraph.Adj.reachable hadj)⟩
          have hcyi : c y ≠ i := fun h ↦ hy_notS (Or.inl h)
          have hcyj : c y ≠ j := fun h ↦ hy_notS (Or.inr h)
          rcases hxS with hxi | hxj
          · rw [hxi, Equiv.swap_apply_left]
            exact hcyj.symm
          · rw [hxj, Equiv.swap_apply_right]
            exact hcyi.symm
        · simp only [hx, hy, ↓reduceIte]
          rcases hy with ⟨hyS, hreach⟩
          have hx_notS : x ∉ S := fun hxS ↦
            hx ⟨hxS, hreach.trans (SimpleGraph.Adj.reachable hadj.symm)⟩
          have hcxi : c x ≠ i := fun h ↦ hx_notS (Or.inl h)
          have hcxj : c x ≠ j := fun h ↦ hx_notS (Or.inr h)
          rcases hyS with hyi | hyj
          · rw [hyi, Equiv.swap_apply_left]
            exact hcxj
          · rw [hyj, Equiv.swap_apply_right]
            exact hcxi
        · simp only [hx, hy, ↓reduceIte]
          exact c.valid hadj)
  obtain ⟨σ, hσ⟩ := huniq.2 c c'
  have hu_comp : inComp u.1 := ⟨u.2, SimpleGraph.Reachable.refl u⟩
  have hw_notComp : ¬ inComp w.1 := by
    rintro ⟨_, hreach⟩
    exact hnr hreach
  have hσu : σ (c u.1) = Equiv.swap i j (c u.1) := by
    have h1 := hσ u.1
    change σ (c u.1) = (if inComp u.1 then Equiv.swap i j (c u.1) else c u.1) at h1
    simpa [hu_comp] using h1
  have hσw : σ (c w.1) = c w.1 := by
    have h1 := hσ w.1
    change σ (c w.1) = (if inComp w.1 then Equiv.swap i j (c w.1) else c w.1) at h1
    simpa [hw_notComp] using h1
  rcases u.2 with hui | huj <;> rcases w.2 with hwi | hwj
  · rw [hui, Equiv.swap_apply_left] at hσu
    rw [hwi] at hσw
    exact hij (hσw.symm.trans hσu)
  · rw [hui, Equiv.swap_apply_left] at hσu
    rw [hwj] at hσw
    exact hij (σ.injective (hσu.trans hσw.symm))
  · rw [huj, Equiv.swap_apply_right] at hσu
    rw [hwi] at hσw
    exact hij (σ.injective (hσw.trans hσu.symm))
  · rw [huj, Equiv.swap_apply_right] at hσu
    rw [hwj] at hσw
    exact hij (hσu.symm.trans hσw)

end UniqueColorability

/-! ### Tensor product, sections, and unique $\Lambda$-colourability (Example, L1479–1491) -/

section TensorProductSections

variable {V W : Type*}

/-- The tensor product (categorical / Kronecker product) of two simple graphs `Γ` and `Λ`
(Example, L1481–1486): $(x_1, y_1) \sim (x_2, y_2)$ iff $x_1 \sim_\Gamma x_2$ and
$y_1 \sim_\Lambda y_2$. -/
def tensorProduct (Γ : SimpleGraph V) (Λ : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := Γ.Adj p.1 q.1 ∧ Λ.Adj p.2 q.2
  symm := ⟨fun _ _ ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, h₂.symm⟩⟩
  loopless := ⟨fun _ ⟨h₁, _⟩ ↦ Γ.loopless.irrefl _ h₁⟩

/-- Definitional unfolding of `tensorProduct`. -/
theorem tensorProduct_def (Γ : SimpleGraph V) (Λ : SimpleGraph W) :
    tensorProduct Γ Λ =
      { Adj := fun p q ↦ Γ.Adj p.1 q.1 ∧ Λ.Adj p.2 q.2
        symm := ⟨fun _ _ ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, h₂.symm⟩⟩
        loopless := ⟨fun _ ⟨h₁, _⟩ ↦ Γ.loopless.irrefl _ h₁⟩ } := by
  rfl

@[simp]
theorem tensorProduct_adj (Γ : SimpleGraph V) (Λ : SimpleGraph W) (p q : V × W) :
    (tensorProduct Γ Λ).Adj p q ↔ Γ.Adj p.1 q.1 ∧ Λ.Adj p.2 q.2 := by
  rfl

/-- First projection $q \colon \Gamma \times \Lambda \to \Gamma$, $(x, y) \mapsto x$
(Example, L1487–1488). -/
def tensorProductProj (Γ : SimpleGraph V) (Λ : SimpleGraph W) : tensorProduct Γ Λ →g Γ where
  toFun := Prod.fst
  map_rel' h := ((tensorProduct_adj Γ Λ _ _).mp h).1

/-- Definitional unfolding of `tensorProductProj`. -/
theorem tensorProductProj_def (Γ : SimpleGraph V) (Λ : SimpleGraph W) :
    tensorProductProj Γ Λ = ⟨Prod.fst, fun h ↦ ((tensorProduct_adj Γ Λ _ _).mp h).1⟩ := by
  rfl

@[simp]
theorem tensorProductProj_apply (Γ : SimpleGraph V) (Λ : SimpleGraph W) (p : V × W) :
    tensorProductProj Γ Λ p = p.1 := by
  rfl

/-- Example (Section 4.5, L1481–1490): canonical bijection between graph-homomorphism sections
$s \colon \Gamma \to \Gamma \times \Lambda$ of the projection $q$ and graph homomorphisms
$f \colon \Gamma \to \Lambda$. -/
def tensorProductSectionsEquivHom (Γ : SimpleGraph V) (Λ : SimpleGraph W) :
    { s : Γ →g tensorProduct Γ Λ // ∀ v : V, tensorProductProj Γ Λ (s v) = v } ≃ (Γ →g Λ) where
  toFun s :=
    { toFun := fun v ↦ (s.1 v).2
      map_rel' := fun h ↦ ((tensorProduct_adj Γ Λ _ _).mp (s.1.map_rel h)).2 }
  invFun f :=
    ⟨{ toFun := fun v ↦ (v, f v)
       map_rel' := fun h ↦ (tensorProduct_adj Γ Λ _ _).mpr ⟨h, f.map_rel h⟩ },
     fun _ ↦ rfl⟩
  left_inv s := by
    apply Subtype.ext
    apply DFunLike.ext
    intro v
    exact Prod.ext (s.2 v).symm rfl
  right_inv f := by
    apply DFunLike.ext
    intro v
    rfl

@[simp]
theorem tensorProductSectionsEquivHom_apply (Γ : SimpleGraph V) (Λ : SimpleGraph W)
    (s : { s : Γ →g tensorProduct Γ Λ // ∀ v : V, tensorProductProj Γ Λ (s v) = v }) (v : V) :
    tensorProductSectionsEquivHom Γ Λ s v = (s.1 v).2 := by
  rfl

@[simp]
theorem tensorProductSectionsEquivHom_symm_apply (Γ : SimpleGraph V) (Λ : SimpleGraph W)
    (f : Γ →g Λ) (v : V) :
    ((tensorProductSectionsEquivHom Γ Λ).symm f).1 v = (v, f v) := by
  rfl

/-- A simple graph $\Gamma$ is uniquely $\Lambda$-colourable if there exists a graph homomorphism
$\Gamma \to \Lambda$ and any two graph homomorphisms $f, g \colon \Gamma \to \Lambda$ satisfy
$f = \alpha \circ g$ for some $\alpha \in \mathrm{Aut}(\Lambda)$ (L1479). -/
def IsUniquelyHomColorable (Γ : SimpleGraph V) (Λ : SimpleGraph W) : Prop :=
  Nonempty (Γ →g Λ) ∧ ∀ f g : Γ →g Λ, ∃ α : Λ ≃g Λ, ∀ v : V, α (g v) = f v

/-- Definitional unfolding of `IsUniquelyHomColorable`. -/
theorem isUniquelyHomColorable_def (Γ : SimpleGraph V) (Λ : SimpleGraph W) :
    IsUniquelyHomColorable Γ Λ =
      (Nonempty (Γ →g Λ) ∧ ∀ f g : Γ →g Λ, ∃ α : Λ ≃g Λ, ∀ v : V, α (g v) = f v) := by
  rfl

@[simp]
theorem isUniquelyHomColorable_iff (Γ : SimpleGraph V) (Λ : SimpleGraph W) :
    IsUniquelyHomColorable Γ Λ ↔
      Nonempty (Γ →g Λ) ∧ ∀ f g : Γ →g Λ, ∃ α : Λ ≃g Λ, ∀ v : V, α (g v) = f v := by
  rfl

/-- Unique $K_n$-colourability coincides with unique $n$-colourability (L1456, L1479). -/
theorem isUniquelyHomColorable_top_iff (Γ : SimpleGraph V) (n : ℕ) :
    IsUniquelyHomColorable Γ (⊤ : SimpleGraph (Fin n)) ↔ IsUniquelyColorable Γ n := by
  constructor
  · rintro ⟨hnon, huniq⟩
    refine ⟨hnon, fun c c' ↦ ?_⟩
    obtain ⟨α, hα⟩ := huniq c' c
    exact ⟨α.toEquiv, hα⟩
  · rintro ⟨hnon, huniq⟩
    refine ⟨hnon, fun f g ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := huniq g f
    exact ⟨SimpleGraph.Iso.completeGraph σ, hσ⟩

end TensorProductSections

/-! ### Intended-domain non-vacuity witnesses ($K_3$ and $P_3$ in $S_3$) -/

section Witnesses

/-- Every complete graph $K_n$ on `Fin n` is uniquely $n$-colourable. -/
theorem isUniquelyColorable_top (n : ℕ) : IsUniquelyColorable (⊤ : SimpleGraph (Fin n)) n := by
  refine ⟨⟨SimpleGraph.selfColoring (⊤ : SimpleGraph (Fin n))⟩, fun c c' ↦ ?_⟩
  have hc_inj : Function.Injective c := fun u v huv ↦ by
    by_contra hne
    exact c.valid hne huv
  have hc'_inj : Function.Injective c' := fun u v huv ↦ by
    by_contra hne
    exact c'.valid hne huv
  let e₁ : Equiv.Perm (Fin n) := Equiv.ofBijective c (Finite.injective_iff_bijective.mp hc_inj)
  let e₂ : Equiv.Perm (Fin n) := Equiv.ofBijective c' (Finite.injective_iff_bijective.mp hc'_inj)
  refine ⟨e₂ * e₁⁻¹, fun v ↦ ?_⟩
  rw [Equiv.Perm.mul_apply]
  change e₂ (e₁.symm (e₁ v)) = e₂ v
  rw [Equiv.symm_apply_apply]

/-- For every $n \ge 3$, the colouring realisation of $K_n$ in $S_n$ is globally rigid. -/
theorem isGloballyRigid_coloringRealisation_top {n : ℕ} (hn : 3 ≤ n)
    (c : (⊤ : SimpleGraph (Fin n)).Coloring (Fin n)) :
    IsGloballyRigid (coloringRealisation (⊤ : SimpleGraph (Fin n)) c) :=
  (isGloballyRigid_coloringRealisation_iff_isUniquelyColorable hn c).mpr
    (isUniquelyColorable_top n)

/-- Positive intended-domain witness: $K_3$ is uniquely $3$-colourable. -/
theorem isUniquelyColorable_completeGraph_fin3 :
    IsUniquelyColorable (⊤ : SimpleGraph (Fin 3)) 3 :=
  isUniquelyColorable_top 3

/-- Positive intended-domain witness: the graph-of-groups realisation of $K_3$ in $S_3$ is
globally rigid. -/
theorem isGloballyRigid_coloringRealisation_completeGraph_fin3 :
    IsGloballyRigid
      (coloringRealisation (⊤ : SimpleGraph (Fin 3))
        (SimpleGraph.selfColoring (⊤ : SimpleGraph (Fin 3)))) :=
  isGloballyRigid_coloringRealisation_top (by decide : 3 ≤ 3)
    (SimpleGraph.selfColoring (⊤ : SimpleGraph (Fin 3)))

/-- The 3-vertex path graph $P_3$ on `Fin 3` with edges $0 - 1$ and $1 - 2$ (and no edge
between $0$ and $2$). -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> exact absurd h1 (by decide)⟩

/-- Definitional unfolding of `path3Graph`. -/
theorem path3Graph_def :
    path3Graph =
      { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
            exact absurd h1 (by decide)⟩ } := by
  rfl

@[simp]
theorem path3Graph_adj (u v : Fin 3) :
    path3Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  rfl

/-- Proper $3$-colouring of $P_3$ using two colours: $0 \mapsto 0$, $1 \mapsto 1$, $2 \mapsto 0$. -/
def path3ColoringTwo : path3Graph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun v ↦ if v = 1 then 1 else 0) fun {u v} h ↦ by
    rcases (path3Graph_adj u v).mp h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Definitional unfolding of `path3ColoringTwo`. -/
theorem path3ColoringTwo_def :
    path3ColoringTwo =
      SimpleGraph.Coloring.mk (fun v ↦ if v = 1 then 1 else 0) (fun {u v} h ↦ by
        rcases (path3Graph_adj u v).mp h with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) := by
  rfl

/-- Proper $3$-colouring of $P_3$ using all three colours: $v \mapsto v$. -/
def path3ColoringThree : path3Graph.Coloring (Fin 3) :=
  SimpleGraph.selfColoring path3Graph

/-- Definitional unfolding of `path3ColoringThree`. -/
theorem path3ColoringThree_def :
    path3ColoringThree = SimpleGraph.selfColoring path3Graph := by
  rfl

@[simp]
theorem path3ColoringTwo_apply (v : Fin 3) :
    path3ColoringTwo v = if v = 1 then 1 else 0 := by
  rfl

@[simp]
theorem path3ColoringThree_apply (v : Fin 3) :
    path3ColoringThree v = v := by
  rfl

/-- Negative intended-domain witness: $P_3$ is $3$-colourable yet not uniquely $3$-colourable. -/
theorem not_isUniquelyColorable_path3Graph :
    Nonempty (path3Graph.Coloring (Fin 3)) ∧ ¬ IsUniquelyColorable path3Graph 3 := by
  refine ⟨⟨path3ColoringThree⟩, fun huniq ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := huniq.2 path3ColoringTwo path3ColoringThree
  have h0 : σ 0 = 0 := by simpa using hσ 0
  have h2 : σ 0 = 2 := by simpa using hσ 2
  exact absurd (h0.symm.trans h2) (by decide)

/-- Negative intended-domain witness: for any proper $3$-colouring $c$ of $P_3$, the
graph-of-groups realisation $\rho_c(P_3)$ in $S_3$ is not globally rigid. -/
theorem not_isGloballyRigid_coloringRealisation_path3Graph (c : path3Graph.Coloring (Fin 3)) :
    ¬ IsGloballyRigid (coloringRealisation path3Graph c) := by
  rw [isGloballyRigid_coloringRealisation_iff_isUniquelyColorable (by decide : 3 ≤ 3) c]
  exact not_isUniquelyColorable_path3Graph.2

end Witnesses

end Papers.arxiv_2305_07588
