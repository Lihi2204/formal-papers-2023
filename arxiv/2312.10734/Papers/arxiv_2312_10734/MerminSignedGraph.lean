module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.IncidenceRank
public import Papers.arxiv_2312_10734.ChshHalfspaces

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic Edge Separation and Signed Incidence Graphs $G_u^\sigma$ in $\mathrm{MP}$

This module formalizes the deterministic-edge separation and signed half-edge incidence graph
construction for points $u \in \mathrm{MP}$ of the Mermin polytope, under standard Lean axioms:

1. **Interior convex combinations and deterministic edges**: identification of joint active
   halfspaces with active halfspaces at $p v + (1 - p) w$ ($p \in (0, 1)$), deterministic edge set
   $E_u$, closure of deterministic edges on isotropic triangles ($0, 1,$ or $3$ deterministic
   edges per triangle), and the non-local cnc property of $\Omega_u = \{0\} \cup E_u$.
2. **Reduced tight Mermin set $\hat{\mathcal{Z}}_u$ and signed graph $G_u^\sigma$**: canonical
   choice of one representative per single-deterministic-edge tight triangle, global span
   separation separating deterministic coordinate projections from $\hat{\mathcal{Z}}_u$,
   construction of the signed graph $G_u^\sigma$ with half-edges on $\hat{\mathcal{Z}}_u$, and
   Zaslavsky's signed half-edge incidence rank identity on `merminSignedHalfIncidenceMatrix u`.

## Main declarations

- `activeHalfspaces_convex_comb`, `jointRank_eq_finrank_convex_comb`:
  active halfspaces and joint rank via interior convex combinations.
- `detEdges`, `detCncSet`, `detGamma`, `detEdges_third_of_two_in_triangle`,
  `card_detEdges_triangle_mem`, `isNonLocalCncSet_detCncSet`:
  deterministic edges $E_u$ and induced non-local cnc pair $(\Omega_u, \gamma_u)$.
- `activeMerminOnTriangle`, `reducedActiveOnTriangle`, `reducedActiveMermin`,
  `halfspaceLinSpan_activeHalfspaces_mermin_eq_sup`:
  per-triangle tight Mermin halfspaces, reduced tight set $\hat{\mathcal{Z}}_u$, and deterministic
  coordinate span separation.
- `merminSimpleGraph`, `merminSignedGraph`, `MerminHalfEdge`, `merminHalfAttach`,
  `merminSignedHalfIncidenceMatrix`, `isSignedHalfIncidence_mermin`,
  `rank_merminSignedHalfIncidenceMatrix_eq`:
  signed incidence graph $G_u^\sigma$, its signed half-edge incidence matrix, and its Zaslavsky
  rank identity.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Appendix B.2 (lines 2584–2672), Lemmas B.4 and
    B.5: interior convex combination reduction, deterministic edge
    separation, signed graph $G_u^\sigma$, and Zaslavsky incidence matrix setup.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_10734

open scoped Graph Matrix

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### 1. Interior Convex Combinations and Deterministic Edges -/

/-- For any points $v, w$ of `Convex.polyhedron H` and $p \in (0, 1)$, the halfspaces of `H` tight
at $p v + (1 - p) w$ are precisely `jointActiveHalfspaces H v w`. -/
lemma activeHalfspaces_convex_comb {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : Finset (Convex.AffineHalfspace ℝ V)) {v w : V}
    (hv : v ∈ Convex.polyhedron H) (hw : w ∈ Convex.polyhedron H)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Convex.activeHalfspaces H (p • v + (1 - p) • w) = jointActiveHalfspaces H v w := by
  ext h
  simp only [Convex.mem_activeHalfspaces_iff, mem_jointActiveHalfspaces_iff, map_add, map_smul,
    smul_eq_mul]
  constructor
  · rintro ⟨hh, heq⟩
    have hlv : h.rhs ≤ h.lin v := hv h hh
    have hlw : h.rhs ≤ h.lin w := hw h hh
    have hp0 : 0 < p := hp.1
    have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
    have hv0 : 0 ≤ p * (h.lin v - h.rhs) := mul_nonneg hp0.le (sub_nonneg.mpr hlv)
    have hw0 : 0 ≤ (1 - p) * (h.lin w - h.rhs) := mul_nonneg hp1.le (sub_nonneg.mpr hlw)
    have hsum : p * (h.lin v - h.rhs) + (1 - p) * (h.lin w - h.rhs) = 0 := by linarith
    have he1 : p * (h.lin v - h.rhs) = 0 := by linarith
    have he2 : (1 - p) * (h.lin w - h.rhs) = 0 := by linarith
    exact ⟨hh, sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_left hp0.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_left hp1.ne')⟩
  · rintro ⟨hh, hv_eq, hw_eq⟩
    exact ⟨hh, by rw [hv_eq, hw_eq]; ring⟩

/-- For $v, w \in \mathrm{polyhedron}\,H$ and $p \in (0, 1)$, `jointRank H v w` equals the rank of
`Convex.activeHalfspaces H (p • v + (1 - p) • w)`. -/
lemma jointRank_eq_finrank_convex_comb {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : Finset (Convex.AffineHalfspace ℝ V)) {v w : V}
    (hv : v ∈ Convex.polyhedron H) (hw : w ∈ Convex.polyhedron H)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    jointRank H v w =
      Module.finrank ℝ (halfspaceLinSpan (Convex.activeHalfspaces H (p • v + (1 - p) • w))) := by
  rw [jointRank_def, activeHalfspaces_convex_comb H hv hw hp]

/-- Deterministic edge set $E_u = \{a \in E^{\mathrm{nl}} \mid |u_a| = 1\}$ of a vector
$u \in \mathbb{R}^9$. -/
noncomputable def detEdges (u : NonLocalVec) : Finset NonLocalPauli := by
  classical
  exact Finset.univ.filter (fun a => |u a| = 1)

/-- Membership in `detEdges u`. -/
@[simp, grind =]
lemma mem_detEdges_iff (u : NonLocalVec) (a : NonLocalPauli) :
    a ∈ detEdges u ↔ |u a| = 1 := by
  classical
  simp [detEdges]

/-- Pauli subset $\Omega_u = \{0\} \cup E_u \subseteq E$ associated with the deterministic edges
of $u \in \mathbb{R}^9$. -/
noncomputable def detCncSet (u : NonLocalVec) : Finset PauliIdx :=
  insert 0 ((detEdges u).image Subtype.val)

/-- Membership in `detCncSet u`. -/
@[simp]
lemma mem_detCncSet_iff (u : NonLocalVec) (a : PauliIdx) :
    a ∈ detCncSet u ↔ a = 0 ∨ ∃ b ∈ detEdges u, b.1 = a := by
  simp [detCncSet]

/-- Cardinality of `detCncSet u` equals `(detEdges u).card + 1`. -/
lemma card_detCncSet (u : NonLocalVec) : (detCncSet u).card = (detEdges u).card + 1 := by
  rw [detCncSet, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ Subtype.val_injective]
  simp only [Finset.mem_image, not_exists, not_and]
  intro a _ ha0
  exact a.2.ne_zero ha0

/-- Canonical sign assignment $\gamma_u : E \to \mathbb{Z}_2$ supported on `detEdges u` such that
$u_a = (-1)^{\gamma_u(a)}$ for all $a \in E_u$. -/
noncomputable def detGamma (u : NonLocalVec) (a : PauliIdx) : ZMod 2 :=
  if h : IsNonLocalPauli a then
    if ⟨a, h⟩ ∈ detEdges u then
      if u ⟨a, h⟩ = -1 then 1 else 0
    else 0
  else 0

/-- On `detEdges u`, `(-1 : ℝ) ^ (detGamma u a.1).val` recovers `u a`. -/
lemma neg_one_pow_detGamma {u : NonLocalVec} {a : NonLocalPauli} (ha : a ∈ detEdges u) :
    (-1 : ℝ) ^ (detGamma u a.1).val = u a := by
  have habs : u a = 1 ∨ u a = -1 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp
    ((mem_detEdges_iff u a).mp ha)
  have h1ne : ((1 : ℝ) = -1) ↔ False := by norm_num
  simp only [detGamma, a.2, ↓reduceDIte, ha, ↓reduceIte]
  rcases habs with h1 | hm1
  · simp [h1, h1ne]
  · simp [hm1]

/-- Zero-padding of `detGamma u` outside `detCncSet u`. -/
lemma detGamma_eq_zero_of_notMem (u : NonLocalVec) {a : PauliIdx} (ha : a ∉ detCncSet u) :
    detGamma u a = 0 := by
  unfold detGamma
  by_cases hnl : IsNonLocalPauli a
  · by_cases hdet : (⟨a, hnl⟩ : NonLocalPauli) ∈ detEdges u
    · exfalso; exact ha ((mem_detCncSet_iff u a).mpr (Or.inr ⟨⟨a, hnl⟩, hdet, rfl⟩))
    · simp only [hnl, ↓reduceDIte, hdet, ↓reduceIte]
  · exact dite_eq_right_of_eq_false (eq_false hnl)

/-- Explicit non-local stabilizer parameter indexed by triangle `k : Fin 6` and bits
`c1, c2 : ZMod 2`. -/
noncomputable def nonLocalStabParam (k : Fin 6) (c1 c2 : ZMod 2) :
    {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} :=
  let hmax := isMaxIsotropic_nonLocalIsoSubspace k
  let hsp := mkStabilizerGamma_spec hmax c1 c2
  ⟨⟨nonLocalIsoSubspace k, mkStabilizerGamma (nonLocalIsoSubspace k) c1 c2,
      hmax, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩,
    isNonLocalMaxIsotropic_nonLocalIsoSubspace k⟩

/-- Mermin affine halfspace indexed by triangle `k : Fin 6` and bits `c1, c2 : ZMod 2`. -/
noncomputable def merminHalfspaceOf (k : Fin 6) (c1 c2 : ZMod 2) :
    Convex.AffineHalfspace ℝ NonLocalVec :=
  merminHalfspace (nonLocalStabParam k c1 c2)

/-- Every `merminHalfspaceOf k c1 c2` belongs to `merminHalfspaces`. -/
lemma merminHalfspaceOf_mem (k : Fin 6) (c1 c2 : ZMod 2) :
    merminHalfspaceOf k c1 c2 ∈ merminHalfspaces :=
  (mem_merminHalfspaces_iff _).mpr ⟨nonLocalStabParam k c1 c2, rfl⟩

/-- Every Mermin halfspace arises from a unique `(k, c1, c2) : Fin 6 × ZMod 2 × ZMod 2`. -/
lemma nonLocalStabParam_bijective :
    Function.Bijective (fun p : Fin 6 × ZMod 2 × ZMod 2 => nonLocalStabParam p.1 p.2.1 p.2.2) := by
  constructor
  · rintro ⟨k1, a1, b1⟩ ⟨k2, a2, b2⟩ h
    have hI : nonLocalIsoSubspace k1 = nonLocalIsoSubspace k2 :=
      congrArg (fun s => s.1.I) h
    have hk : k1 = k2 := nonLocalIsoSubspace_injective hI
    subst hk
    have hγ := congrArg (fun s => s.1.γ) h
    have hsp1 := mkStabilizerGamma_spec (isMaxIsotropic_nonLocalIsoSubspace k1) a1 b1
    have hsp2 := mkStabilizerGamma_spec (isMaxIsotropic_nonLocalIsoSubspace k1) a2 b2
    have he1 : a1 = a2 := by
      have := congrFun hγ (isoSubspaceGens (nonLocalIsoSubspace k1)).1
      exact hsp1.2.1.symm.trans (this.trans hsp2.2.1)
    have he2 : b1 = b2 := by
      have := congrFun hγ (isoSubspaceGens (nonLocalIsoSubspace k1)).2
      exact hsp1.2.2.1.symm.trans (this.trans hsp2.2.2.1)
    exact Prod.ext rfl (Prod.ext he1 he2)
  · intro s
    obtain ⟨k, hk⟩ := (mem_nonLocalMaxIsotropicFinset_iff s.1.I).mp
      ((isNonLocalMaxIsotropic_iff_mem s.1.I).mp s.2)
    let g := isoSubspaceGens s.1.I
    refine ⟨(k, s.1.γ g.1, s.1.γ g.2), ?_⟩
    have heq := stabilizerParamEquiv.symm_apply_apply s.1
    apply Subtype.ext
    refine (StabilizerParam.ext hk ?_).trans heq
    funext x
    change mkStabilizerGamma (nonLocalIsoSubspace k) (s.1.γ g.1) (s.1.γ g.2) x =
      mkStabilizerGamma s.1.I (s.1.γ g.1) (s.1.γ g.2) x
    rw [hk]

/-- Injectivity of `(k, c1, c2) ↦ merminHalfspaceOf k c1 c2`. -/
lemma merminHalfspaceOf_injective :
    Function.Injective (fun p : Fin 6 × ZMod 2 × ZMod 2 => merminHalfspaceOf p.1 p.2.1 p.2.2) :=
  merminHalfspace_injective.comp nonLocalStabParam_bijective.1

/-- For any $u \in \mathrm{MP}$, any triangle $k \in \mathrm{Fin}\,6$, and any outcome assignment
$\gamma$ on `nonLocalIsoSubspace k`, there exists `(c1, c2)` whose `nonLocalStabParam k c1 c2`
agrees with $\gamma$ on `nonLocalIsoSubspace k`. -/
lemma exists_nonLocalStabParam_of_outcomeAssignment (k : Fin 6) {γ : PauliIdx → ZMod 2}
    (hγ : IsOutcomeAssignment (nonLocalIsoSubspace k : Set PauliIdx) γ) :
    ∃ c1 c2 : ZMod 2, ∀ a ∈ nonLocalIsoSubspace k,
      (nonLocalStabParam k c1 c2).1.γ a = γ a := by
  set g := isoSubspaceGens (nonLocalIsoSubspace k)
  refine ⟨γ g.1, γ g.2, fun a ha => ?_⟩
  have hmax := isMaxIsotropic_nonLocalIsoSubspace k
  obtain ⟨hIeq, _, _, _, _, _, _, hω⟩ := isoSubspaceGens_spec hmax
  have hsp := mkStabilizerGamma_spec hmax (γ g.1) (γ g.2)
  have ha4 : a ∈ ({0, g.1, g.2, g.1 + g.2} : Finset PauliIdx) := by
    rw [← hIeq]; exact ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha4
  rcases ha4 with rfl | rfl | rfl | rfl
  · exact hsp.1.trans (hγ.map_zero hmax.1).symm
  · exact hsp.2.1
  · exact hsp.2.2.1
  · have hg1 : g.1 ∈ nonLocalIsoSubspace k := by rw [hIeq]; simp [g]
    have hg2 : g.2 ∈ nonLocalIsoSubspace k := by rw [hIeq]; simp [g]
    have h20 : (2 : ZMod 2) = 0 := rfl
    have hsum := hγ g.1 hg1 g.2 hg2 hω
    calc (nonLocalStabParam k (γ g.1) (γ g.2)).1.γ (g.1 + g.2)
        = γ g.1 + γ g.2 + pauliBeta g.1 g.2 := hsp.2.2.2.1
      _ = γ (g.1 + g.2) := by rw [hsum]; ring_nf; simp [h20]

/-- Evaluation of `(merminHalfspaceOf k c1 c2).lin y` as a 3-element triangle sum. -/
lemma merminHalfspaceOf_lin_apply (k : Fin 6) (c1 c2 : ZMod 2) (y : NonLocalVec) :
    (merminHalfspaceOf k c1 c2).lin y =
      ∑ a ∈ Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ nonLocalIsoSubspace k),
        (-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a.1).val * y a := by
  rw [merminHalfspaceOf, merminHalfspace_lin_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a.1 ∈ nonLocalIsoSubspace k
  · have haI : a.1 ∈ (nonLocalStabParam k c1 c2).1.I := ha
    rw [stabilizerCoeff_of_mem haI]; simp [ha]
  · have haI : a.1 ∉ (nonLocalStabParam k c1 c2).1.I := ha
    rw [stabilizerCoeff_of_notMem haI]; simp [ha]

/-- Right-hand side of `merminHalfspaceOf k c1 c2` is `-1`. -/
@[simp]
lemma merminHalfspaceOf_rhs (k : Fin 6) (c1 c2 : ZMod 2) :
    (merminHalfspaceOf k c1 c2).rhs = -1 := by rfl

/-- For any $u \in \mathrm{MP}$, any triangle $k \in \mathrm{Fin}\,6$, and any outcome assignment
$\gamma$ on `nonLocalIsoSubspace k`, the triangle sum of $(-1)^{\gamma(a)} u_a$ is $\ge -1$. -/
lemma mermin_sum_ge_neg_one_of_outcomeAssignment {u : NonLocalVec} (hu : u ∈ merminPolytopeSet)
    (k : Fin 6) {γ : PauliIdx → ZMod 2}
    (hγ : IsOutcomeAssignment (nonLocalIsoSubspace k : Set PauliIdx) γ) :
    -1 ≤ ∑ a ∈ Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ nonLocalIsoSubspace k),
      (-1 : ℝ) ^ (γ a.1).val * u a := by
  obtain ⟨c1, c2, hγ_eq⟩ := exists_nonLocalStabParam_of_outcomeAssignment k hγ
  have hge := hu (merminHalfspaceOf k c1 c2) (merminHalfspaceOf_mem k c1 c2)
  rw [merminHalfspaceOf_rhs, merminHalfspaceOf_lin_apply] at hge
  have heq :
      (∑ a ∈ Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ nonLocalIsoSubspace k),
        (-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a.1).val * u a) =
      ∑ a ∈ Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ nonLocalIsoSubspace k),
        (-1 : ℝ) ^ (γ a.1).val * u a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hγ_eq a.1 (Finset.mem_filter.mp ha).2]
  linarith

/-- Two distinct non-local Paulis `a ≠ b` in `nonLocalIsoSubspace k` determine the third element
`c` (`c.1 = a.1 + b.1`) and decompose `nonLocalIsoSubspace k` as `{0, a.1, b.1, a.1 + b.1}`. -/
lemma nonLocalIsoSubspace_eq_of_two_mem {k : Fin 6} {a b : NonLocalPauli} (hab : a ≠ b)
    (haI : a.1 ∈ nonLocalIsoSubspace k) (hbI : b.1 ∈ nonLocalIsoSubspace k) :
    ∃ c : NonLocalPauli, c.1 = a.1 + b.1 ∧ c ≠ a ∧ c ≠ b ∧ symplecticOmega a.1 b.1 = 0 ∧
      nonLocalIsoSubspace k = {0, a.1, b.1, a.1 + b.1} ∧
      Finset.univ.filter (fun p : NonLocalPauli => p.1 ∈ nonLocalIsoSubspace k) = {a, b, c} := by
  have hnl := isNonLocalMaxIsotropic_nonLocalIsoSubspace k
  have hc_mem : a.1 + b.1 ∈ nonLocalIsoSubspace k := hnl.1.2.1 a.1 haI b.1 hbI
  have hc0 : a.1 + b.1 ≠ 0 := fun h0 => hab (Subtype.ext (by
    calc a.1 = a.1 + (b.1 + b.1) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a.1 + b.1) + b.1 := (add_assoc _ _ _).symm
      _ = b.1 := by rw [h0, zero_add]))
  let c : NonLocalPauli := ⟨a.1 + b.1, hnl.2 _ hc_mem hc0⟩
  have hab' : a.1 ≠ b.1 := Subtype.ext_iff.not.mp hab
  have hca : c ≠ a := fun h => b.2.ne_zero (add_left_cancel
    ((congrArg Subtype.val h).trans (add_zero a.1).symm))
  have hcb : c ≠ b := fun h => a.2.ne_zero (add_right_cancel
    ((congrArg Subtype.val h).trans (zero_add b.1).symm))
  have hI_eq : nonLocalIsoSubspace k = {0, a.1, b.1, a.1 + b.1} := by
    have hsub : ({0, a.1, b.1, a.1 + b.1} : Finset PauliIdx) ⊆ nonLocalIsoSubspace k := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exacts [hnl.1.1, haI, hbI, hc_mem]
    have hcard4 : ({0, a.1, b.1, a.1 + b.1} : Finset PauliIdx).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr (Ne.symm (Subtype.ext_iff.not.mp hcb))
      · simp [hab', show a.1 ≠ a.1 + b.1 from Ne.symm (Subtype.ext_iff.not.mp hca)]
      · simp [a.2.ne_zero.symm, b.2.ne_zero.symm, hc0.symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hnl.1.2.2.2, hcard4])).symm
  refine ⟨c, rfl, hca, hcb, hnl.1.2.2.1 a.1 haI b.1 hbI, hI_eq, ?_⟩
  ext p; rw [Finset.mem_filter, hI_eq]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun hp => hp.elim (fun h0 => absurd h0 p.2.ne_zero) fun h =>
      h.elim (fun h1 => Or.inl (Subtype.ext h1)) fun h' =>
        h'.elim (fun h2 => Or.inr (Or.inl (Subtype.ext h2)))
          (fun h3 => Or.inr (Or.inr (Subtype.ext h3))),
    fun hp => hp.elim (fun h => h ▸ Or.inr (Or.inl rfl)) fun h =>
      h.elim (fun h' => h' ▸ Or.inr (Or.inr (Or.inl rfl)))
        (fun h' => h' ▸ Or.inr (Or.inr (Or.inr rfl)))⟩

/-- If $u \in \mathrm{MP}$ has two distinct deterministic edges $a \ne b$ in
`nonLocalIsoSubspace k`, then the third nonzero element $c$ ($c = a + b$) is also deterministic
with $u_c = (-1)^{\gamma_u(a) + \gamma_u(b) + \beta(a, b)}$. -/
theorem detEdges_third_of_two_in_triangle {u : NonLocalVec} (hu : u ∈ merminPolytopeSet)
    {k : Fin 6} {a b : NonLocalPauli} (hab : a ≠ b)
    (haI : a.1 ∈ nonLocalIsoSubspace k) (hbI : b.1 ∈ nonLocalIsoSubspace k)
    (had : a ∈ detEdges u) (hbd : b ∈ detEdges u) :
    ∃ c : NonLocalPauli, c.1 = a.1 + b.1 ∧ c ∈ detEdges u ∧
      u c = (-1 : ℝ) ^ (detGamma u a.1 + detGamma u b.1 + pauliBeta a.1 b.1).val ∧
      detGamma u c.1 = detGamma u a.1 + detGamma u b.1 + pauliBeta a.1 b.1 := by
  obtain ⟨c, hc_eq, hca, hcb, hω, hI_eq, hfilt⟩ :=
    nonLocalIsoSubspace_eq_of_two_mem hab haI hbI
  have hab' : a.1 ≠ b.1 := Subtype.ext_iff.not.mp hab
  have hca' : c.1 ≠ a.1 := Subtype.ext_iff.not.mp hca
  have hcb' : c.1 ≠ b.1 := Subtype.ext_iff.not.mp hcb
  let ra := detGamma u a.1 + 1
  let rb := detGamma u b.1 + 1
  let rc := detGamma u a.1 + detGamma u b.1 + pauliBeta a.1 b.1
  let γ : PauliIdx → ZMod 2 := fun x =>
    if x = a.1 then ra else if x = b.1 then rb else if x = c.1 then rc else 0
  have hγ_out : IsOutcomeAssignment (nonLocalIsoSubspace k : Set PauliIdx) γ := by
    have hcoe : (nonLocalIsoSubspace k : Set PauliIdx) = {0, a.1, b.1, a.1 + b.1} := by
      rw [hI_eq]; simp
    rw [hcoe]
    refine outcomeAssignment_of_four_elements hω ?_ ?_
    · simp [γ, a.2.ne_zero.symm, b.2.ne_zero.symm, c.2.ne_zero.symm]
    · simp only [← hc_eq, γ, hab'.symm, hca', hcb', ↓reduceIte, ra, rb, rc]
      have h20 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h20]
  have hge := mermin_sum_ge_neg_one_of_outcomeAssignment hu k hγ_out
  rw [hfilt, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hge
  · have hγa : γ a.1 = ra := by simp [γ]
    have hγb : γ b.1 = rb := by simp [γ, hab'.symm]
    have hγc : γ c.1 = rc := by simp [γ, hca', hcb']
    rw [hγa, hγb, hγc] at hge
    have hua : (-1 : ℝ) ^ ra.val * u a = -1 := by
      rw [← neg_one_pow_detGamma had, ← neg_one_pow_real_zmod2_add]
      have : ra + detGamma u a.1 = 1 := by
        dsimp only [ra]; have h20 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h20]
      rw [this]; norm_num
    have hub : (-1 : ℝ) ^ rb.val * u b = -1 := by
      rw [← neg_one_pow_detGamma hbd, ← neg_one_pow_real_zmod2_add]
      have : rb + detGamma u b.1 = 1 := by
        dsimp only [rb]; have h20 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h20]
      rw [this]; norm_num
    rw [hua, hub] at hge
    have huc_le := abs_apply_le_one_of_mem_merminPolytopeSet hu c
    have hrc_upper : (-1 : ℝ) ^ rc.val * u c ≤ 1 := by
      rcases zmod2_cases rc with hrc | hrc <;> rw [hrc] <;>
        simp only [zmod2_val_zero, zmod2_val_one, pow_zero, pow_one, one_mul, neg_one_mul]
      · exact (abs_le.mp huc_le).2
      · linarith [(abs_le.mp huc_le).1]
    have hprod1 : (-1 : ℝ) ^ rc.val * u c = 1 := by linarith
    have huc_val : u c = (-1 : ℝ) ^ rc.val := by
      calc u c = (-1 : ℝ) ^ rc.val * ((-1 : ℝ) ^ rc.val * u c) := by
            rw [← mul_assoc, ← neg_one_pow_real_zmod2_add, CharTwo.add_self_eq_zero]; norm_num
        _ = (-1 : ℝ) ^ rc.val := by rw [hprod1, mul_one]
    have hcd : c ∈ detEdges u := by
      rw [mem_detEdges_iff, huc_val]; rcases zmod2_cases rc with hrc | hrc <;> simp [hrc]
    exact ⟨c, hc_eq, hcd, huc_val,
      (neg_one_pow_real_eq_iff _ _).mp ((neg_one_pow_detGamma hcd).trans huc_val)⟩
  · simp [hcb.symm]
  · simp [hab, hca.symm]

/-- Every non-local triangle `nonLocalIsoSubspace k` contains $0$, $1$, or $3$ deterministic edges
of any $u \in \mathrm{MP}$. -/
lemma card_detEdges_triangle_mem {u : NonLocalVec} (hu : u ∈ merminPolytopeSet) (k : Fin 6) :
    ((detEdges u).filter (fun a => a.1 ∈ nonLocalIsoSubspace k)).card ∈ ({0, 1, 3} : Set ℕ) := by
  set F := (detEdges u).filter (fun a => a.1 ∈ nonLocalIsoSubspace k)
  have hsub : F ⊆ Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ nonLocalIsoSubspace k) :=
    fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
  have hcard_univ :
      (Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ nonLocalIsoSubspace k)).card = 3 := by
    fin_cases k <;> decide
  have hle3 : F.card ≤ 3 := hcard_univ ▸ Finset.card_le_card hsub
  by_cases hle1 : F.card ≤ 1
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
    obtain ⟨had, haI⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbd, hbI⟩ := Finset.mem_filter.mp hb
    obtain ⟨c, hc_eq, hcd, _, _⟩ := detEdges_third_of_two_in_triangle hu hab haI hbI had hbd
    have hcI : c.1 ∈ nonLocalIsoSubspace k :=
      hc_eq ▸ (isMaxIsotropic_nonLocalIsoSubspace k).2.1 a.1 haI b.1 hbI
    have hcF : c ∈ F := Finset.mem_filter.mpr ⟨hcd, hcI⟩
    have hca : c ≠ a := fun h => b.2.ne_zero (add_left_cancel
      (hc_eq.symm.trans ((congrArg Subtype.val h).trans (add_zero a.1).symm)))
    have hcb : c ≠ b := fun h => a.2.ne_zero (add_right_cancel
      (hc_eq.symm.trans ((congrArg Subtype.val h).trans (zero_add b.1).symm)))
    have h3 : ({a, b, c} : Finset NonLocalPauli) ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({a, b, c} : Finset NonLocalPauli).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcb.symm]
      · simp [hab, hca.symm]
    have hge3 : 3 ≤ F.card := hc3 ▸ Finset.card_le_card h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- For any $u \in \mathrm{MP}$, `detCncSet u` is a non-local cnc set with outcome assignment
`detGamma u`. -/
theorem isNonLocalCncSet_detCncSet {u : NonLocalVec} (hu : u ∈ merminPolytopeSet) :
    IsNonLocalCncSet (detCncSet u) ∧
      IsOutcomeAssignment (detCncSet u : Set PauliIdx) (detGamma u) := by
  have h0 : (0 : PauliIdx) ∈ detCncSet u := by simp [detCncSet]
  have hγ0 : detGamma u 0 = 0 := by simp [detGamma]
  have hcomm_tri : ∀ a b : NonLocalPauli, a ≠ b → symplecticOmega a.1 b.1 = 0 →
      ∃ k : Fin 6, a.1 ∈ nonLocalIsoSubspace k ∧ b.1 ∈ nonLocalIsoSubspace k := by
    intro a b hab hω
    let pa := nonLocalPauliEquiv a
    let pb := nonLocalPauliEquiv b
    have ha_eq : jointNonLocal pa.1 pa.2 = a := nonLocalPauliEquiv.symm_apply_apply a
    have hb_eq : jointNonLocal pb.1 pb.2 = b := nonLocalPauliEquiv.symm_apply_apply b
    have hpab : pa ≠ pb := fun h => hab (ha_eq.symm.trans (h ▸ hb_eq))
    have hdec : ∀ i1 j1 i2 j2 : Fin 3, (i1, j1) ≠ (i2, j2) →
        symplecticOmega (jointNonLocal i1 j1).1 (jointNonLocal i2 j2).1 = 0 →
        ∃ k : Fin 6, (jointNonLocal i1 j1).1 ∈ nonLocalIsoSubspace k ∧
          (jointNonLocal i2 j2).1 ∈ nonLocalIsoSubspace k := by
      intro i1 j1 i2 j2
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;> decide
    obtain ⟨k, hk1, hk2⟩ := hdec pa.1 pa.2 pb.1 pb.2 hpab
      (by rw [congrArg Subtype.val ha_eq, congrArg Subtype.val hb_eq]; exact hω)
    exact ⟨k, congrArg Subtype.val ha_eq ▸ hk1, congrArg Subtype.val hb_eq ▸ hk2⟩
  have hcl : IsClosedPauliSet (detCncSet u) := by
    rw [isClosedPauliSet_iff]
    intro x hx y hy hω
    rcases (mem_detCncSet_iff u x).mp hx with rfl | ⟨a, had, rfl⟩
    · simpa using hy
    · rcases (mem_detCncSet_iff u y).mp hy with rfl | ⟨b, hbd, rfl⟩
      · simpa using hx
      · by_cases hab : a = b
        · subst hab; rw [CharTwo.add_self_eq_zero]; exact h0
        · obtain ⟨k, haI, hbI⟩ := hcomm_tri a b hab hω
          obtain ⟨c, hc_eq, hcd, _, _⟩ := detEdges_third_of_two_in_triangle hu hab haI hbI had hbd
          exact (mem_detCncSet_iff u _).mpr (Or.inr ⟨c, hcd, hc_eq⟩)
  have hout : IsOutcomeAssignment (detCncSet u : Set PauliIdx) (detGamma u) := by
    intro x hx y hy hω
    rcases (mem_detCncSet_iff u x).mp hx with rfl | ⟨a, had, rfl⟩
    · simp [hγ0]
    · rcases (mem_detCncSet_iff u y).mp hy with rfl | ⟨b, hbd, rfl⟩
      · simp [hγ0]
      · by_cases hab : a = b
        · subst hab
          have haa : a.1 + a.1 = 0 := CharTwo.add_self_eq_zero a.1
          rw [haa, hγ0, pauliBeta_self, CharTwo.add_self_eq_zero, add_zero]
        · obtain ⟨k, haI, hbI⟩ := hcomm_tri a b hab hω
          obtain ⟨c, hc_eq, _, _, hγc⟩ := detEdges_third_of_two_in_triangle hu hab haI hbI had hbd
          rw [← hc_eq, hγc]
          have h20 : (2 : ZMod 2) = 0 := rfl
          ring_nf; simp [h20]
  have hnl : ∀ a ∈ detCncSet u, a ≠ 0 → IsNonLocalPauli a := by
    intro a ha ha0
    rcases (mem_detCncSet_iff u a).mp ha with rfl | ⟨b, _, rfl⟩
    · exact absurd rfl ha0
    · exact b.2
  exact ⟨(isNonLocalCncSet_iff _).mpr
    ⟨(isCncSet_iff _).mpr ⟨h0, hcl, ⟨detGamma u, hout⟩⟩, hnl⟩, hout⟩

/-! ### 2. Reduced Tight Mermin Set $\hat{\mathcal{Z}}_u$ and Deterministic Span Separation -/

/-- The 3-element finset of non-local Paulis belonging to triangle `nonLocalIsoSubspace k`. -/
def triPaulis (k : Fin 6) : Finset NonLocalPauli :=
  Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ nonLocalIsoSubspace k)

/-- Membership in `triPaulis k`. -/
@[simp]
lemma mem_triPaulis_iff (k : Fin 6) (a : NonLocalPauli) :
    a ∈ triPaulis k ↔ a.1 ∈ nonLocalIsoSubspace k := by
  simp [triPaulis]

/-- Every `triPaulis k` has cardinality `3`. -/
lemma card_triPaulis (k : Fin 6) : (triPaulis k).card = 3 := by
  fin_cases k <;> decide

/-- Deterministic edges of `u` lying in triangle `nonLocalIsoSubspace k`. -/
noncomputable def detEdgesOnTriangle (u : NonLocalVec) (k : Fin 6) : Finset NonLocalPauli :=
  (detEdges u).filter (fun a => a.1 ∈ nonLocalIsoSubspace k)

/-- Membership in `detEdgesOnTriangle u k`. -/
@[simp]
lemma mem_detEdgesOnTriangle_iff (u : NonLocalVec) (k : Fin 6) (a : NonLocalPauli) :
    a ∈ detEdgesOnTriangle u k ↔ a ∈ detEdges u ∧ a.1 ∈ nonLocalIsoSubspace k := by
  simp [detEdgesOnTriangle]

/-- Tight Mermin halfspaces at `u` supported on triangle `nonLocalIsoSubspace k`. -/
noncomputable def activeMerminOnTriangle (u : NonLocalVec) (k : Fin 6) :
    Finset (Convex.AffineHalfspace ℝ NonLocalVec) := by
  classical
  exact (Finset.univ.image (fun p : ZMod 2 × ZMod 2 => merminHalfspaceOf k p.1 p.2)).filter
    (fun h => h.lin u = -1)

/-- Membership in `activeMerminOnTriangle u k`. -/
@[simp]
lemma mem_activeMerminOnTriangle_iff (u : NonLocalVec) (k : Fin 6)
    (h : Convex.AffineHalfspace ℝ NonLocalVec) :
    h ∈ activeMerminOnTriangle u k ↔
      (∃ c1 c2 : ZMod 2, merminHalfspaceOf k c1 c2 = h) ∧ h.lin u = -1 := by
  classical
  simp [activeMerminOnTriangle, Prod.exists]

/-- Membership in `Convex.activeHalfspaces merminHalfspaces u` across the 6 triangles. -/
lemma mem_activeHalfspaces_mermin_iff_exists (u : NonLocalVec)
    (h : Convex.AffineHalfspace ℝ NonLocalVec) :
    h ∈ Convex.activeHalfspaces merminHalfspaces u ↔
      ∃ k : Fin 6, h ∈ activeMerminOnTriangle u k := by
  rw [Convex.mem_activeHalfspaces_iff]
  simp only [mem_activeMerminOnTriangle_iff, mem_merminHalfspaces_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, heq⟩
    obtain ⟨⟨k, c1, c2⟩, hsp⟩ := nonLocalStabParam_bijective.2 s
    have hsp' : nonLocalStabParam k c1 c2 = s := hsp
    have hmh : merminHalfspaceOf k c1 c2 = merminHalfspace s := by
      dsimp only [merminHalfspaceOf]; rw [hsp']
    refine ⟨k, ⟨c1, c2, hmh⟩, ?_⟩
    rw [← hmh] at heq ⊢
    exact heq.trans (merminHalfspaceOf_rhs k c1 c2)
  · rintro ⟨k, ⟨c1, c2, rfl⟩, heq⟩
    exact ⟨⟨nonLocalStabParam k c1 c2, rfl⟩, heq.trans (merminHalfspaceOf_rhs k c1 c2).symm⟩

/-- Pairwise disjointness of `activeMerminOnTriangle u` across distinct triangles. -/
lemma pairwiseDisjoint_activeMerminOnTriangle (u : NonLocalVec) :
    ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (activeMerminOnTriangle u) := by
  classical
  intro k1 _ k2 _ hk12
  change Disjoint (activeMerminOnTriangle u k1) (activeMerminOnTriangle u k2)
  rw [Finset.disjoint_left]
  intro h hh1 hh2
  obtain ⟨⟨c1, c2, rfl⟩, _⟩ := (mem_activeMerminOnTriangle_iff u k1 h).mp hh1
  obtain ⟨⟨d1, d2, heq⟩, _⟩ := (mem_activeMerminOnTriangle_iff u k2 _).mp hh2
  have hinj := merminHalfspaceOf_injective (a₁ := (k2, d1, d2)) (a₂ := (k1, c1, c2)) heq
  exact hk12 (congrArg Prod.fst hinj).symm

/-- Reduced tight Mermin halfspaces on triangle `k`: empty when `detEdgesOnTriangle u k` has more
than one element, and otherwise the canonically first tight halfspace on `k` (if any). -/
noncomputable def reducedActiveOnTriangle (u : NonLocalVec) (k : Fin 6) :
    Finset (Convex.AffineHalfspace ℝ NonLocalVec) := by
  classical
  exact
    if (detEdgesOnTriangle u k).card ≤ 1 then
      if (merminHalfspaceOf k 0 0).lin u = -1 then {merminHalfspaceOf k 0 0}
      else if (merminHalfspaceOf k 0 1).lin u = -1 then {merminHalfspaceOf k 0 1}
      else if (merminHalfspaceOf k 1 0).lin u = -1 then {merminHalfspaceOf k 1 0}
      else if (merminHalfspaceOf k 1 1).lin u = -1 then {merminHalfspaceOf k 1 1}
      else ∅
    else ∅

/-- Every `reducedActiveOnTriangle u k` is a subset of `activeMerminOnTriangle u k`. -/
lemma reducedActiveOnTriangle_subset (u : NonLocalVec) (k : Fin 6) :
    reducedActiveOnTriangle u k ⊆ activeMerminOnTriangle u k := by
  classical
  intro h hh
  dsimp only [reducedActiveOnTriangle] at hh
  split_ifs at hh with hc h00 h01 h10 h11
  · rw [Finset.mem_singleton] at hh; subst hh
    exact (mem_activeMerminOnTriangle_iff u k _).mpr ⟨⟨0, 0, rfl⟩, h00⟩
  · rw [Finset.mem_singleton] at hh; subst hh
    exact (mem_activeMerminOnTriangle_iff u k _).mpr ⟨⟨0, 1, rfl⟩, h01⟩
  · rw [Finset.mem_singleton] at hh; subst hh
    exact (mem_activeMerminOnTriangle_iff u k _).mpr ⟨⟨1, 0, rfl⟩, h10⟩
  · rw [Finset.mem_singleton] at hh; subst hh
    exact (mem_activeMerminOnTriangle_iff u k _).mpr ⟨⟨1, 1, rfl⟩, h11⟩
  · simp at hh
  · simp at hh

/-- Every `reducedActiveOnTriangle u k` has cardinality at most `1`. -/
lemma card_reducedActiveOnTriangle_le_one (u : NonLocalVec) (k : Fin 6) :
    (reducedActiveOnTriangle u k).card ≤ 1 := by
  classical
  dsimp only [reducedActiveOnTriangle]
  split_ifs <;> simp

/-- When `(detEdgesOnTriangle u k).card ≤ 1` and `activeMerminOnTriangle u k` is nonempty,
`reducedActiveOnTriangle u k` is a singleton `{h₀}` inside `activeMerminOnTriangle u k`. -/
lemma reducedActiveOnTriangle_eq_singleton_of_nonempty {u : NonLocalVec} {k : Fin 6}
    (hcard : (detEdgesOnTriangle u k).card ≤ 1)
    (hne : (activeMerminOnTriangle u k).Nonempty) :
    ∃ h₀ ∈ activeMerminOnTriangle u k, reducedActiveOnTriangle u k = {h₀} := by
  classical
  obtain ⟨h, hh⟩ := hne
  obtain ⟨⟨c1, c2, rfl⟩, hact⟩ := (mem_activeMerminOnTriangle_iff u k h).mp hh
  dsimp only [reducedActiveOnTriangle]
  simp only [hcard, ↓reduceIte]
  split_ifs with h00 h01 h10 h11
  · exact ⟨_, (mem_activeMerminOnTriangle_iff u k _).mpr ⟨⟨0, 0, rfl⟩, h00⟩, rfl⟩
  · exact ⟨_, (mem_activeMerminOnTriangle_iff u k _).mpr ⟨⟨0, 1, rfl⟩, h01⟩, rfl⟩
  · exact ⟨_, (mem_activeMerminOnTriangle_iff u k _).mpr ⟨⟨1, 0, rfl⟩, h10⟩, rfl⟩
  · exact ⟨_, (mem_activeMerminOnTriangle_iff u k _).mpr ⟨⟨1, 1, rfl⟩, h11⟩, rfl⟩
  · exfalso
    rcases zmod2_cases c1 with rfl | rfl <;> rcases zmod2_cases c2 with rfl | rfl
    · exact h00 hact
    · exact h01 hact
    · exact h10 hact
    · exact h11 hact

/-- When `1 < (detEdgesOnTriangle u k).card`, `reducedActiveOnTriangle u k = ∅`. -/
lemma reducedActiveOnTriangle_eq_empty_of_gt_one {u : NonLocalVec} {k : Fin 6}
    (hgt : 1 < (detEdgesOnTriangle u k).card) :
    reducedActiveOnTriangle u k = ∅ := by
  classical
  have hnot : ¬ (detEdgesOnTriangle u k).card ≤ 1 := by omega
  dsimp only [reducedActiveOnTriangle]
  simp [hnot]

/-- Reduced tight Mermin halfspace set $\hat{\mathcal{Z}}_u$, keeping at most one tight halfspace
per triangle with $\le 1$ deterministic edges and none on triangles with $3$ deterministic edges. -/
noncomputable def reducedActiveMermin (u : NonLocalVec) :
    Finset (Convex.AffineHalfspace ℝ NonLocalVec) := by
  classical
  exact Finset.univ.biUnion (reducedActiveOnTriangle u)

/-- Membership in `reducedActiveMermin u`. -/
@[simp]
lemma mem_reducedActiveMermin_iff (u : NonLocalVec) (h : Convex.AffineHalfspace ℝ NonLocalVec) :
    h ∈ reducedActiveMermin u ↔ ∃ k : Fin 6, h ∈ reducedActiveOnTriangle u k := by
  classical
  simp [reducedActiveMermin]

/-- Every element of `reducedActiveMermin u` is an active Mermin halfspace at `u`. -/
lemma reducedActiveMermin_subset_activeHalfspaces (u : NonLocalVec) :
    reducedActiveMermin u ⊆ Convex.activeHalfspaces merminHalfspaces u := by
  intro h hh
  obtain ⟨k, hk⟩ := (mem_reducedActiveMermin_iff u h).mp hh
  exact (mem_activeHalfspaces_mermin_iff_exists u h).mpr ⟨k, reducedActiveOnTriangle_subset u k hk⟩

/-- Pairwise disjointness of `reducedActiveOnTriangle u` across distinct triangles. -/
lemma pairwiseDisjoint_reducedActiveOnTriangle (u : NonLocalVec) :
    ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (reducedActiveOnTriangle u) :=
  fun k1 hk1 k2 hk2 hk12 =>
    (pairwiseDisjoint_activeMerminOnTriangle u hk1 hk2 hk12).mono
      (reducedActiveOnTriangle_subset u k1) (reducedActiveOnTriangle_subset u k2)

/-- Cardinality of `reducedActiveMermin u` as the sum over all 6 triangles. -/
lemma card_reducedActiveMermin_eq_sum (u : NonLocalVec) :
    (reducedActiveMermin u).card = ∑ k : Fin 6, (reducedActiveOnTriangle u k).card := by
  classical
  dsimp only [reducedActiveMermin]
  exact Finset.card_biUnion (pairwiseDisjoint_reducedActiveOnTriangle u)

/-- Decomposition of `(merminHalfspaceOf k c1 c2).lin` as a linear combination of coordinate
projections over `triPaulis k`. -/
lemma merminHalfspaceOf_lin_eq_sum_proj (k : Fin 6) (c1 c2 : ZMod 2) :
    (merminHalfspaceOf k c1 c2).lin =
      ∑ a ∈ triPaulis k,
        ((-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a.1).val) •
          LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a := by
  apply LinearMap.ext
  intro y
  rw [merminHalfspaceOf_lin_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

private lemma zmod2_ne_iff_eq_add_one (x y : ZMod 2) : x ≠ y ↔ y = x + 1 := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide

private lemma neg_one_pow_zmod2_add_one (x : ZMod 2) :
    (-1 : ℝ) ^ (x + 1).val = -((-1 : ℝ) ^ x.val) := by
  rw [neg_one_pow_real_zmod2_add]; norm_num

/-- Two distinct tight Mermin halfspaces on triangle `k` agree on a deterministic edge `w` of `k`
and sum to `(±2) • LinearMap.proj w`. -/
private lemma exists_detEdge_of_two_active {u : NonLocalVec} {k : Fin 6}
    {h1 h2 : Convex.AffineHalfspace ℝ NonLocalVec}
    (hh1 : h1 ∈ activeMerminOnTriangle u k) (hh2 : h2 ∈ activeMerminOnTriangle u k)
    (hne : h1 ≠ h2) :
    ∃ w ∈ detEdgesOnTriangle u k, ∃ s : ZMod 2,
      h1.lin + h2.lin =
        (2 * (-1 : ℝ) ^ s.val) • LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) w := by
  obtain ⟨⟨c1, c2, rfl⟩, hu1⟩ := (mem_activeMerminOnTriangle_iff u k h1).mp hh1
  obtain ⟨⟨d1, d2, rfl⟩, hu2⟩ := (mem_activeMerminOnTriangle_iff u k h2).mp hh2
  have hp_ne : (c1, c2) ≠ (d1, d2) := fun hp =>
    hne (by rw [Prod.mk.injEq] at hp; rw [hp.1, hp.2])
  have hmax := isMaxIsotropic_nonLocalIsoSubspace k
  have hnl := isNonLocalMaxIsotropic_nonLocalIsoSubspace k
  set g := isoSubspaceGens (nonLocalIsoSubspace k)
  obtain ⟨hIeq, hg10, hg20, hg12, hg30, hg31, hg32, _⟩ := isoSubspaceGens_spec hmax
  have hg1I : g.1 ∈ nonLocalIsoSubspace k := by rw [hIeq]; simp [g]
  have hg2I : g.2 ∈ nonLocalIsoSubspace k := by rw [hIeq]; simp [g]
  have hg3I : g.1 + g.2 ∈ nonLocalIsoSubspace k := by rw [hIeq]; simp [g]
  let p1 : NonLocalPauli := ⟨g.1, hnl.2 g.1 hg1I hg10⟩
  let p2 : NonLocalPauli := ⟨g.2, hnl.2 g.2 hg2I hg20⟩
  let p3 : NonLocalPauli := ⟨g.1 + g.2, hnl.2 (g.1 + g.2) hg3I hg30⟩
  have htri : triPaulis k = {p1, p2, p3} := by
    ext q; rw [mem_triPaulis_iff, hIeq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun h0 => absurd h0 q.2.ne_zero) fun h1 =>
        h1.elim (fun e => Or.inl (Subtype.ext e)) fun h2 =>
          h2.elim (fun e => Or.inr (Or.inl (Subtype.ext e)))
            (fun e => Or.inr (Or.inr (Subtype.ext e))),
      fun h => h.elim (fun e => e ▸ Or.inr (Or.inl rfl)) fun h1 =>
        h1.elim (fun e => e ▸ Or.inr (Or.inr (Or.inl rfl)))
          (fun e => e ▸ Or.inr (Or.inr (Or.inr rfl)))⟩
  have hsp1 := mkStabilizerGamma_spec hmax c1 c2
  have hsp2 := mkStabilizerGamma_spec hmax d1 d2
  let γ1 := (nonLocalStabParam k c1 c2).1.γ
  let γ2 := (nonLocalStabParam k d1 d2).1.γ
  have hγ1 : γ1 p1.1 = c1 ∧ γ1 p2.1 = c2 ∧ γ1 p3.1 = c1 + c2 + pauliBeta g.1 g.2 :=
    ⟨hsp1.2.1, hsp1.2.2.1, hsp1.2.2.2.1⟩
  have hγ2 : γ2 p1.1 = d1 ∧ γ2 p2.1 = d2 ∧ γ2 p3.1 = d1 + d2 + pauliBeta g.1 g.2 :=
    ⟨hsp2.2.1, hsp2.2.2.1, hsp2.2.2.2.1⟩
  have hex : ∃ w ∈ triPaulis k, γ1 w.1 = γ2 w.1 ∧
      ∀ x ∈ triPaulis k, x ≠ w → γ2 x.1 = γ1 x.1 + 1 := by
    by_cases he1 : c1 = d1
    · have he2 : c2 ≠ d2 := fun h => hp_ne (Prod.ext he1 h)
      have hd2 := (zmod2_ne_iff_eq_add_one c2 d2).mp he2
      refine ⟨p1, by rw [htri]; simp, hγ1.1.trans (he1.trans hγ2.1.symm), fun x hx hxw => ?_⟩
      rw [htri] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd rfl hxw
      · rw [hγ2.2.1, hγ1.2.1, hd2]
      · rw [hγ2.2.2, hγ1.2.2, ← he1, hd2]; ring
    · have hd1 := (zmod2_ne_iff_eq_add_one c1 d1).mp he1
      by_cases he2 : c2 = d2
      · refine ⟨p2, by rw [htri]; simp, hγ1.2.1.trans (he2.trans hγ2.2.1.symm), fun x hx hxw => ?_⟩
        rw [htri] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [hγ2.1, hγ1.1, hd1]
        · exact absurd rfl hxw
        · rw [hγ2.2.2, hγ1.2.2, ← he2, hd1]; ring
      · have hd2 := (zmod2_ne_iff_eq_add_one c2 d2).mp he2
        refine ⟨p3, by rw [htri]; simp, ?_, fun x hx hxw => ?_⟩
        · rw [hγ1.2.2, hγ2.2.2, hd1, hd2]
          have h20 : (2 : ZMod 2) = 0 := rfl
          ring_nf; simp [h20]
        · rw [htri] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · rw [hγ2.1, hγ1.1, hd1]
          · rw [hγ2.2.1, hγ1.2.1, hd2]
          · exact absurd rfl hxw
  obtain ⟨w, hw_tri, hw_eq, hw_diff⟩ := hex
  have hlin_sum : (merminHalfspaceOf k c1 c2).lin + (merminHalfspaceOf k d1 d2).lin =
      (2 * (-1 : ℝ) ^ (γ1 w.1).val) •
        LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) w := by
    rw [merminHalfspaceOf_lin_eq_sum_proj, merminHalfspaceOf_lin_eq_sum_proj,
      ← Finset.sum_add_distrib]
    have hterm : ∀ x ∈ triPaulis k,
        ((-1 : ℝ) ^ (γ1 x.1).val) • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) x +
          ((-1 : ℝ) ^ (γ2 x.1).val) • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) x =
        if x = w then
          (2 * (-1 : ℝ) ^ (γ1 w.1).val) • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) w
        else 0 := by
      intro x hx
      by_cases hxw : x = w
      · subst hxw; simp [hw_eq, ← add_smul, two_mul]
      · simp only [hxw, ↓reduceIte]
        have hdx := hw_diff x hx hxw
        change ((-1 : ℝ) ^ (γ1 x.1).val) • LinearMap.proj x +
          ((-1 : ℝ) ^ (γ2 x.1).val) • LinearMap.proj x = 0
        rw [hdx, neg_one_pow_zmod2_add_one, ← add_smul]
        simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ _]
    simp [hw_tri]
  have heval := congrArg (fun f : NonLocalVec →ₗ[ℝ] ℝ => f u) hlin_sum
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at heval
  rw [hu1, hu2] at heval
  have huw : (-1 : ℝ) ^ (γ1 w.1).val * u w = -1 := by linarith
  have hw_det : w ∈ detEdges u := by
    rw [mem_detEdges_iff]
    have habs : |(-1 : ℝ) ^ (γ1 w.1).val * u w| = 1 := by rw [huw]; norm_num
    rw [abs_mul] at habs
    have h1 : |(-1 : ℝ) ^ (γ1 w.1).val| = 1 := by
      rcases zmod2_cases (γ1 w.1) with h | h <;> simp [h]
    rw [h1, one_mul] at habs
    exact habs
  exact ⟨w, Finset.mem_filter.mpr ⟨hw_det, (mem_triPaulis_iff k w).mp hw_tri⟩, γ1 w.1, hlin_sum⟩

/-- Helper: `h.lin ∈ halfspaceLinSpan S` whenever `h ∈ S`. -/
private lemma lin_mem_halfspaceLinSpan {h : Convex.AffineHalfspace ℝ NonLocalVec}
    {S : Finset (Convex.AffineHalfspace ℝ NonLocalVec)} (hh : h ∈ S) :
    h.lin ∈ halfspaceLinSpan S := by
  rw [halfspaceLinSpan_def, ← Submodule.span_singleton_le_iff_mem]
  exact le_biSup (fun x : Convex.AffineHalfspace ℝ NonLocalVec => Submodule.span ℝ {x.lin}) hh

/-- Every deterministic edge `w` of `u ∈ merminPolytopeSet` on triangle `k` witnesses a nonempty
`activeMerminOnTriangle u k` and has `LinearMap.proj w` in its linear span. -/
private lemma proj_mem_span_active_of_mem_detEdgesOnTriangle {u : NonLocalVec}
    (hu : u ∈ merminPolytopeSet) {k : Fin 6} {w : NonLocalPauli}
    (hw : w ∈ detEdgesOnTriangle u k) :
    (activeMerminOnTriangle u k).Nonempty ∧
      LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) w ∈
        halfspaceLinSpan (activeMerminOnTriangle u k) := by
  obtain ⟨hwd, hwI⟩ := (mem_detEdgesOnTriangle_iff u k w).mp hw
  have hcard3 : 1 < (triPaulis k).card := by rw [card_triPaulis]; omega
  obtain ⟨a0, ha0, b0, hb0, hab0⟩ := Finset.one_lt_card.mp hcard3
  obtain ⟨x, hx_tri, hxw⟩ : ∃ x ∈ triPaulis k, x ≠ w :=
    if haw : a0 = w then ⟨b0, hb0, haw ▸ hab0.symm⟩ else ⟨a0, ha0, haw⟩
  have hxI : x.1 ∈ nonLocalIsoSubspace k := (mem_triPaulis_iff k x).mp hx_tri
  obtain ⟨y, hy_eq, hyw, hyx, hω, hI_eq, htri⟩ :=
    nonLocalIsoSubspace_eq_of_two_mem hxw.symm hwI hxI
  have hyI : y.1 ∈ nonLocalIsoSubspace k :=
    hy_eq ▸ (isMaxIsotropic_nonLocalIsoSubspace k).2.1 w.1 hwI x.1 hxI
  have hwx' : w.1 ≠ x.1 := Subtype.ext_iff.not.mp hxw.symm
  have hyw' : y.1 ≠ w.1 := Subtype.ext_iff.not.mp hyw
  have hyx' : y.1 ≠ x.1 := Subtype.ext_iff.not.mp hyx
  let rw := detGamma u w.1 + 1
  let γ1 : PauliIdx → ZMod 2 := fun z =>
    if z = w.1 then rw else if z = x.1 then 0 else if z = y.1 then rw + pauliBeta w.1 x.1 else 0
  let γ2 : PauliIdx → ZMod 2 := fun z =>
    if z = w.1 then rw else if z = x.1 then 1 else if z = y.1 then rw + 1 + pauliBeta w.1 x.1 else 0
  have hcoe : (nonLocalIsoSubspace k : Set PauliIdx) = {0, w.1, x.1, w.1 + x.1} := by
    rw [hI_eq]; simp
  have hout1 : IsOutcomeAssignment (nonLocalIsoSubspace k : Set PauliIdx) γ1 := by
    rw [hcoe]
    refine outcomeAssignment_of_four_elements hω ?_ ?_
    · simp [γ1, w.2.ne_zero.symm, x.2.ne_zero.symm, y.2.ne_zero.symm]
    · simp only [← hy_eq, γ1, hwx'.symm, hyw', hyx', ↓reduceIte]; ring
  have hout2 : IsOutcomeAssignment (nonLocalIsoSubspace k : Set PauliIdx) γ2 := by
    rw [hcoe]
    refine outcomeAssignment_of_four_elements hω ?_ ?_
    · simp [γ2, w.2.ne_zero.symm, x.2.ne_zero.symm, y.2.ne_zero.symm]
    · simp only [← hy_eq, γ2, hwx'.symm, hyw', hyx', ↓reduceIte]
  obtain ⟨c1, c2, hc_eq⟩ := exists_nonLocalStabParam_of_outcomeAssignment k hout1
  obtain ⟨d1, d2, hd_eq⟩ := exists_nonLocalStabParam_of_outcomeAssignment k hout2
  let h1 := merminHalfspaceOf k c1 c2
  let h2 := merminHalfspaceOf k d1 d2
  have hlin_sum : h1.lin + h2.lin =
      (2 * (-1 : ℝ) ^ rw.val) •
        LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) w := by
    rw [merminHalfspaceOf_lin_eq_sum_proj, merminHalfspaceOf_lin_eq_sum_proj,
      ← Finset.sum_add_distrib]
    have htri' : triPaulis k = {w, x, y} := htri
    rw [htri', Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rw [hc_eq w.1 hwI, hd_eq w.1 hwI, hc_eq x.1 hxI, hd_eq x.1 hxI, hc_eq y.1 hyI, hd_eq y.1 hyI]
      have hγ1w : γ1 w.1 = rw := by simp [γ1]
      have hγ2w : γ2 w.1 = rw := by simp [γ2]
      have hγ1x : γ1 x.1 = 0 := by simp [γ1, hwx'.symm]
      have hγ2x : γ2 x.1 = 1 := by simp [γ2, hwx'.symm]
      have hγ1y : γ1 y.1 = rw + pauliBeta w.1 x.1 := by simp [γ1, hyw', hyx']
      have hγ2y : γ2 y.1 = (rw + pauliBeta w.1 x.1) + 1 := by
        simp only [γ2, hyw', hyx', ↓reduceIte]; ring
      rw [hγ1w, hγ2w, hγ1x, hγ2x, hγ1y, hγ2y, neg_one_pow_zmod2_add_one (rw + pauliBeta w.1 x.1)]
      simp only [zmod2_val_zero, pow_zero, zmod2_val_one, pow_one]
      module
    · exact Finset.notMem_singleton.mpr hyx.symm
    · simp [hxw.symm, hyw.symm]
  have hge1 := hu h1 (merminHalfspaceOf_mem k c1 c2)
  have hge2 := hu h2 (merminHalfspaceOf_mem k d1 d2)
  rw [merminHalfspaceOf_rhs] at hge1 hge2
  have heval := congrArg (fun f : NonLocalVec →ₗ[ℝ] ℝ => f u) hlin_sum
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at heval
  have huw : (-1 : ℝ) ^ rw.val * u w = -1 := by
    rw [← neg_one_pow_detGamma hwd, ← neg_one_pow_real_zmod2_add]
    have : rw + detGamma u w.1 = 1 := by
      dsimp only [rw]; have h20 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h20]
    rw [this]; norm_num
  have hsum2 : h1.lin u + h2.lin u = -2 := by linarith
  have hh1_act : h1 ∈ activeMerminOnTriangle u k :=
    (mem_activeMerminOnTriangle_iff u k h1).mpr ⟨⟨c1, c2, rfl⟩, by linarith⟩
  have hh2_act : h2 ∈ activeMerminOnTriangle u k :=
    (mem_activeMerminOnTriangle_iff u k h2).mpr ⟨⟨d1, d2, rfl⟩, by linarith⟩
  refine ⟨⟨h1, hh1_act⟩, ?_⟩
  have hmem_sum : (2 * (-1 : ℝ) ^ rw.val) •
      LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) w ∈
      halfspaceLinSpan (activeMerminOnTriangle u k) :=
    hlin_sum ▸ Submodule.add_mem _ (lin_mem_halfspaceLinSpan hh1_act)
      (lin_mem_halfspaceLinSpan hh2_act)
  have hne0 : (2 * (-1 : ℝ) ^ rw.val) ≠ 0 := by
    rcases zmod2_cases rw with hr | hr <;> simp [hr]
  have hproj := Submodule.smul_mem _ (2 * (-1 : ℝ) ^ rw.val)⁻¹ hmem_sum
  rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hproj

/-- Per-triangle span identity separating `detEdgesOnTriangle` from `reducedActiveOnTriangle`. -/
lemma halfspaceLinSpan_activeMerminOnTriangle_eq_sup {u : NonLocalVec}
    (hu : u ∈ merminPolytopeSet) (k : Fin 6) :
    halfspaceLinSpan (activeMerminOnTriangle u k) =
      (⨆ a ∈ detEdgesOnTriangle u k,
        Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a}) ⊔
        halfspaceLinSpan (reducedActiveOnTriangle u k) := by
  have hproj_mem : ∀ a ∈ detEdgesOnTriangle u k,
      LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a ∈
        ⨆ b ∈ detEdgesOnTriangle u k,
          Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) b} := by
    intro a ha
    rw [← Submodule.span_singleton_le_iff_mem]
    exact le_biSup (fun b : NonLocalPauli => Submodule.span ℝ {LinearMap.proj b}) ha
  apply le_antisymm
  · rw [halfspaceLinSpan_def]
    refine iSup₂_le fun h hh => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    by_cases hcard : (detEdgesOnTriangle u k).card ≤ 1
    · obtain ⟨h₀, hh₀, hred⟩ := reducedActiveOnTriangle_eq_singleton_of_nonempty hcard ⟨h, hh⟩
      rw [hred]
      have hh₀_mem : h₀.lin ∈
          (⨆ a ∈ detEdgesOnTriangle u k,
            Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a}) ⊔
            halfspaceLinSpan {h₀} :=
        Submodule.mem_sup_right (lin_mem_halfspaceLinSpan (Finset.mem_singleton_self h₀))
      by_cases hheq : h = h₀
      · subst hheq; exact hh₀_mem
      · obtain ⟨w, hw, s, hsum⟩ := exists_detEdge_of_two_active hh hh₀ hheq
        have hw_mem : (2 * (-1 : ℝ) ^ s.val) •
            LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) w ∈
            (⨆ a ∈ detEdgesOnTriangle u k,
              Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a}) ⊔
              halfspaceLinSpan {h₀} :=
          Submodule.mem_sup_left (Submodule.smul_mem _ _ (hproj_mem w hw))
        have heq : h.lin =
            (2 * (-1 : ℝ) ^ s.val) •
              LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) w - h₀.lin :=
          eq_sub_of_add_eq hsum
        rw [heq]
        exact Submodule.sub_mem _ hw_mem hh₀_mem
    · have hcard3 : (detEdgesOnTriangle u k).card = 3 := by
        have hm := card_detEdges_triangle_mem hu k
        dsimp only [detEdgesOnTriangle] at hcard ⊢
        rcases hm with h0 | h1 | h3
        · omega
        · omega
        · exact h3
      have hdet_eq : detEdgesOnTriangle u k = triPaulis k := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_triPaulis, hcard3])
        intro a ha
        exact (mem_triPaulis_iff k a).mpr ((mem_detEdgesOnTriangle_iff u k a).mp ha).2
      obtain ⟨⟨c1, c2, rfl⟩, _⟩ := (mem_activeMerminOnTriangle_iff u k h).mp hh
      rw [merminHalfspaceOf_lin_eq_sum_proj]
      refine Submodule.mem_sup_left (Submodule.sum_mem _ fun a ha => ?_)
      exact Submodule.smul_mem _ _ (hproj_mem a (hdet_eq.symm ▸ ha))
  · refine sup_le ?_ ?_
    · refine iSup₂_le fun a ha => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact (proj_mem_span_active_of_mem_detEdgesOnTriangle hu ha).2
    · rw [halfspaceLinSpan_def]
      refine iSup₂_le fun h hh => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact lin_mem_halfspaceLinSpan (reducedActiveOnTriangle_subset u k hh)

/-- Every `a : NonLocalPauli` belongs to at least one `nonLocalIsoSubspace k`. -/
private lemma exists_triangle_of_nonLocalPauli (a : NonLocalPauli) :
    ∃ k : Fin 6, a.1 ∈ nonLocalIsoSubspace k := by
  let pa := nonLocalPauliEquiv a
  have ha : jointNonLocal pa.1 pa.2 = a := nonLocalPauliEquiv.symm_apply_apply a
  have hdec : ∀ i j : Fin 3, ∃ k : Fin 6, (jointNonLocal i j).1 ∈ nonLocalIsoSubspace k := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  obtain ⟨k, hk⟩ := hdec pa.1 pa.2
  exact ⟨k, congrArg Subtype.val ha ▸ hk⟩

/-- Global span separation on $\mathrm{MP}$: the active Mermin normal span decomposes as the
supremum of the deterministic coordinate projections and `halfspaceLinSpan (reducedActiveMermin u)`.
-/
theorem halfspaceLinSpan_activeHalfspaces_mermin_eq_sup {u : NonLocalVec}
    (hu : u ∈ merminPolytopeSet) :
    halfspaceLinSpan (Convex.activeHalfspaces merminHalfspaces u) =
      (⨆ a ∈ detEdges u,
        Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a}) ⊔
        halfspaceLinSpan (reducedActiveMermin u) := by
  have hact : halfspaceLinSpan (Convex.activeHalfspaces merminHalfspaces u) =
      ⨆ k : Fin 6, halfspaceLinSpan (activeMerminOnTriangle u k) := by
    apply le_antisymm
    · rw [halfspaceLinSpan_def]
      refine iSup₂_le fun h hh => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      obtain ⟨k, hk⟩ := (mem_activeHalfspaces_mermin_iff_exists u h).mp hh
      exact Submodule.mem_iSup_of_mem k (lin_mem_halfspaceLinSpan hk)
    · refine iSup_le fun k => ?_
      rw [halfspaceLinSpan_def]
      refine iSup₂_le fun h hk => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact lin_mem_halfspaceLinSpan ((mem_activeHalfspaces_mermin_iff_exists u h).mpr ⟨k, hk⟩)
  have hred : halfspaceLinSpan (reducedActiveMermin u) =
      ⨆ k : Fin 6, halfspaceLinSpan (reducedActiveOnTriangle u k) := by
    apply le_antisymm
    · rw [halfspaceLinSpan_def]
      refine iSup₂_le fun h hh => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      obtain ⟨k, hk⟩ := (mem_reducedActiveMermin_iff u h).mp hh
      exact Submodule.mem_iSup_of_mem k (lin_mem_halfspaceLinSpan hk)
    · refine iSup_le fun k => ?_
      rw [halfspaceLinSpan_def]
      refine iSup₂_le fun h hk => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact lin_mem_halfspaceLinSpan ((mem_reducedActiveMermin_iff u h).mpr ⟨k, hk⟩)
  have hdet :
      (⨆ k : Fin 6, ⨆ a ∈ detEdgesOnTriangle u k,
        Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a}) =
      ⨆ a ∈ detEdges u,
        Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a} := by
    apply le_antisymm
    · refine iSup_le fun k => iSup₂_le fun a ha => ?_
      exact le_biSup (fun b : NonLocalPauli => Submodule.span ℝ {LinearMap.proj b})
        ((mem_detEdgesOnTriangle_iff u k a).mp ha).1
    · refine iSup₂_le fun a ha => ?_
      obtain ⟨k, hk⟩ := exists_triangle_of_nonLocalPauli a
      exact le_iSup_of_le k
        (le_biSup (fun b : NonLocalPauli => Submodule.span ℝ {LinearMap.proj b})
          ((mem_detEdgesOnTriangle_iff u k a).mpr ⟨ha, hk⟩))
  rw [hact, hred]
  simp_rw [halfspaceLinSpan_activeMerminOnTriangle_eq_sup hu]
  rw [iSup_sup_eq, hdet]

/-! ### 3. Signed Graph $G_u^\sigma$ and Zaslavsky Incidence Matrix Rank -/

/-- Incidence coefficient $\eta(a, h) = h.\mathrm{lin}(e_a)$ of a halfspace `h` at coordinate `a`.
-/
def merminIncidenceCoeff (h : Convex.AffineHalfspace ℝ NonLocalVec) (a : NonLocalPauli) : ℝ :=
  h.lin (Pi.single a 1)

/-- Evaluation of `merminIncidenceCoeff`. -/
lemma merminIncidenceCoeff_apply (h : Convex.AffineHalfspace ℝ NonLocalVec)
    (a : NonLocalPauli) : merminIncidenceCoeff h a = h.lin (Pi.single a 1) := by rfl

/-- Explicit formula for `merminIncidenceCoeff` on `merminHalfspaceOf k c1 c2`. -/
lemma merminIncidenceCoeff_merminHalfspaceOf (k : Fin 6) (c1 c2 : ZMod 2) (a : NonLocalPauli) :
    merminIncidenceCoeff (merminHalfspaceOf k c1 c2) a =
      if a.1 ∈ nonLocalIsoSubspace k then
        (-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a.1).val
      else 0 := by
  classical
  rw [merminIncidenceCoeff, merminHalfspaceOf_lin_apply]
  by_cases ha : a.1 ∈ nonLocalIsoSubspace k
  · have hmem : a ∈ Finset.univ.filter (fun b : NonLocalPauli => b.1 ∈ nonLocalIsoSubspace k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
    simp only [ha, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro hnot; exact absurd hmem hnot
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ (Finset.mem_filter.mp hb).2)
    simp [Pi.single_eq_of_ne hba]

/-- Vertex subtype $\hat{\mathcal{Z}}_u$ of the signed incidence graph $G_u^\sigma$. -/
abbrev MerminVert (u : NonLocalVec) : Type := ↥(reducedActiveMermin u)

/-- Unique triangle index $k \in \mathrm{Fin}\,6$ supporting a reduced tight vertex `v`. -/
noncomputable def merminVertTri (u : NonLocalVec) (v : MerminVert u) : Fin 6 :=
  ((mem_reducedActiveMermin_iff u v.1).mp v.2).choose

/-- Every `v : MerminVert u` belongs to `reducedActiveOnTriangle u (merminVertTri u v)`. -/
lemma merminVertTri_mem (u : NonLocalVec) (v : MerminVert u) :
    v.1 ∈ reducedActiveOnTriangle u (merminVertTri u v) :=
  ((mem_reducedActiveMermin_iff u v.1).mp v.2).choose_spec

/-- Injectivity of `merminVertTri u`: at most one reduced tight vertex lies on each triangle. -/
lemma merminVertTri_injective (u : NonLocalVec) : Function.Injective (merminVertTri u) := by
  intro v w hvw
  have hv := merminVertTri_mem u v
  have hw : w.1 ∈ reducedActiveOnTriangle u (merminVertTri u v) := hvw ▸ merminVertTri_mem u w
  have hle1 := card_reducedActiveOnTriangle_le_one u (merminVertTri u v)
  exact Subtype.ext (Finset.card_le_one.mp hle1 v.1 hv w.1 hw)

private noncomputable def merminVertBits (u : NonLocalVec) (v : MerminVert u) : ZMod 2 × ZMod 2 :=
  let hact := reducedActiveOnTriangle_subset u (merminVertTri u v) (merminVertTri_mem u v)
  let hex := ((mem_activeMerminOnTriangle_iff u (merminVertTri u v) v.1).mp hact).1
  (hex.choose, hex.choose_spec.choose)

private lemma merminVertBits_spec (u : NonLocalVec) (v : MerminVert u) :
    merminHalfspaceOf (merminVertTri u v) (merminVertBits u v).1 (merminVertBits u v).2 = v.1 ∧
      v.1.lin u = -1 := by
  have hact := reducedActiveOnTriangle_subset u (merminVertTri u v) (merminVertTri_mem u v)
  have hm := (mem_activeMerminOnTriangle_iff u (merminVertTri u v) v.1).mp hact
  exact ⟨hm.1.choose_spec.choose_spec, hm.2⟩

/-- Outcome assignment $\gamma_v : E \to \mathbb{Z}_2$ of a reduced tight vertex `v`. -/
noncomputable def merminVertGamma (u : NonLocalVec) (v : MerminVert u) : PauliIdx → ZMod 2 :=
  (nonLocalStabParam (merminVertTri u v) (merminVertBits u v).1 (merminVertBits u v).2).1.γ

/-- `merminVertGamma u v` is an outcome assignment on `nonLocalIsoSubspace (merminVertTri u v)`. -/
lemma merminVertGamma_outcomeAssignment (u : NonLocalVec) (v : MerminVert u) :
    IsOutcomeAssignment (nonLocalIsoSubspace (merminVertTri u v) : Set PauliIdx)
      (merminVertGamma u v) :=
  (nonLocalStabParam (merminVertTri u v) (merminVertBits u v).1 (merminVertBits u v).2).1.hγ

/-- Every reduced tight vertex `v : MerminVert u` satisfies `v.1.lin u = -1` and expands as a sum
over `triPaulis (merminVertTri u v)`. -/
lemma merminVert_lin_spec (u : NonLocalVec) (v : MerminVert u) :
    v.1.lin u = -1 ∧ ∀ y : NonLocalVec,
      v.1.lin y = ∑ a : NonLocalPauli, merminIncidenceCoeff v.1 a * y a := by
  refine ⟨(merminVertBits_spec u v).2, fun y => ?_⟩
  have hy : y = ∑ a : NonLocalPauli, y a • Pi.single a (1 : ℝ) := by
    ext a; simp [Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [map_smul, smul_eq_mul, mul_comm, merminIncidenceCoeff]

/-- Entry formula for `merminIncidenceCoeff v.1 a` in terms of `merminVertGamma u v`. -/
lemma merminIncidenceCoeff_vert (u : NonLocalVec) (v : MerminVert u) (a : NonLocalPauli) :
    merminIncidenceCoeff v.1 a =
      if a.1 ∈ nonLocalIsoSubspace (merminVertTri u v) then
        (-1 : ℝ) ^ (merminVertGamma u v a.1).val
      else 0 := by
  rw [← (merminVertBits_spec u v).1, merminIncidenceCoeff_merminHalfspaceOf]; rfl

/-- `merminIncidenceCoeff v.1 a` is nonzero iff `a` belongs to `merminVertTri u v`. -/
lemma merminIncidenceCoeff_ne_zero_iff (u : NonLocalVec) (v : MerminVert u) (a : NonLocalPauli) :
    merminIncidenceCoeff v.1 a ≠ 0 ↔ a.1 ∈ nonLocalIsoSubspace (merminVertTri u v) := by
  rw [merminIncidenceCoeff_vert]
  by_cases ha : a.1 ∈ nonLocalIsoSubspace (merminVertTri u v)
  · simp only [ha, ↓reduceIte, iff_true]
    rcases zmod2_cases (merminVertGamma u v a.1) with h | h <;> simp [h]
  · simp [ha]

/-- On `merminVertTri u v`, `merminIncidenceCoeff v.1 a` squares to `1`. -/
lemma merminIncidenceCoeff_sq_of_mem (u : NonLocalVec) (v : MerminVert u) {a : NonLocalPauli}
    (ha : a.1 ∈ nonLocalIsoSubspace (merminVertTri u v)) :
    merminIncidenceCoeff v.1 a ^ 2 = 1 := by
  rw [merminIncidenceCoeff_vert]; simp only [ha, ↓reduceIte]
  rcases zmod2_cases (merminVertGamma u v a.1) with h | h <;> simp [h]

/-- Every vertex `v : MerminVert u` lies on a triangle with at most `1` deterministic edge. -/
lemma card_detEdgesOnTriangle_merminVert_le_one (u : NonLocalVec) (v : MerminVert u) :
    (detEdgesOnTriangle u (merminVertTri u v)).card ≤ 1 := by
  by_contra hgt
  have hemp := reducedActiveOnTriangle_eq_empty_of_gt_one (u := u) (k := merminVertTri u v)
    (by omega)
  exact Finset.notMem_empty _ (hemp ▸ merminVertTri_mem u v)

/-- Two distinct triangles share at most one non-local Pauli element. -/
lemma eq_of_mem_two_triangles {k1 k2 : Fin 6} (hk : k1 ≠ k2) {a b : NonLocalPauli}
    (ha1 : a.1 ∈ nonLocalIsoSubspace k1) (ha2 : a.1 ∈ nonLocalIsoSubspace k2)
    (hb1 : b.1 ∈ nonLocalIsoSubspace k1) (hb2 : b.1 ∈ nonLocalIsoSubspace k2) : a = b := by
  have hle1 : ((nonLocalIsoSubspace k1 ∩ nonLocalIsoSubspace k2).erase 0).card ≤ 1 := by
    revert hk; fin_cases k1 <;> fin_cases k2 <;> decide
  have ha_mem : a.1 ∈ (nonLocalIsoSubspace k1 ∩ nonLocalIsoSubspace k2).erase 0 :=
    Finset.mem_erase.mpr ⟨a.2.ne_zero, Finset.mem_inter.mpr ⟨ha1, ha2⟩⟩
  have hb_mem : b.1 ∈ (nonLocalIsoSubspace k1 ∩ nonLocalIsoSubspace k2).erase 0 :=
    Finset.mem_erase.mpr ⟨b.2.ne_zero, Finset.mem_inter.mpr ⟨hb1, hb2⟩⟩
  exact Subtype.ext (Finset.card_le_one.mp hle1 a.1 ha_mem b.1 hb_mem)

/-- Every non-local Pauli belongs to `2` triangles: `1` row (`{0,1,2}`) and `1` column (`{3,4,5}`).
-/
lemma card_triangles_of_nonLocalPauli (a : NonLocalPauli) :
    (Finset.univ.filter (fun k : Fin 6 => a.1 ∈ nonLocalIsoSubspace k)).card = 2 ∧
      (({0, 1, 2} : Finset (Fin 6)).filter (fun k => a.1 ∈ nonLocalIsoSubspace k)).card = 1 ∧
      (({3, 4, 5} : Finset (Fin 6)).filter (fun k => a.1 ∈ nonLocalIsoSubspace k)).card = 1 := by
  let pa := nonLocalPauliEquiv a
  have ha : jointNonLocal pa.1 pa.2 = a := nonLocalPauliEquiv.symm_apply_apply a
  have hdec : ∀ i j : Fin 3,
      (Finset.univ.filter
          (fun k : Fin 6 => (jointNonLocal i j).1 ∈ nonLocalIsoSubspace k)).card = 2 ∧
        (({0, 1, 2} : Finset (Fin 6)).filter
          (fun k => (jointNonLocal i j).1 ∈ nonLocalIsoSubspace k)).card = 1 ∧
        (({3, 4, 5} : Finset (Fin 6)).filter
          (fun k => (jointNonLocal i j).1 ∈ nonLocalIsoSubspace k)).card = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hd := hdec pa.1 pa.2; rwa [congrArg Subtype.val ha] at hd

/-- Reduced tight vertices incident to a non-local Pauli coordinate `a`. -/
noncomputable def incVerts (u : NonLocalVec) (a : NonLocalPauli) : Finset (MerminVert u) := by
  classical exact Finset.univ.filter (fun v : MerminVert u => merminIncidenceCoeff v.1 a ≠ 0)

/-- Membership in `incVerts u a`. -/
@[simp]
lemma mem_incVerts_iff (u : NonLocalVec) (a : NonLocalPauli) (v : MerminVert u) :
    v ∈ incVerts u a ↔ merminIncidenceCoeff v.1 a ≠ 0 := by classical simp [incVerts]

/-- Every non-local Pauli coordinate is incident to at most `2` vertices of `MerminVert u`. -/
lemma card_incVerts_le_two (u : NonLocalVec) (a : NonLocalPauli) : (incVerts u a).card ≤ 2 := by
  classical
  have himg : (incVerts u a).image (merminVertTri u) ⊆
      Finset.univ.filter (fun k : Fin 6 => a.1 ∈ nonLocalIsoSubspace k) := fun k hk => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (merminIncidenceCoeff_ne_zero_iff u v a).mp ((mem_incVerts_iff u a v).mp hv)⟩
  calc (incVerts u a).card
      = ((incVerts u a).image (merminVertTri u)).card :=
        (Finset.card_image_of_injective _ (merminVertTri_injective u)).symm
    _ ≤ (Finset.univ.filter (fun k : Fin 6 => a.1 ∈ nonLocalIsoSubspace k)).card :=
        Finset.card_le_card himg
    _ = 2 := (card_triangles_of_nonLocalPauli a).1

/-- Underlying simple graph of $G_u^\sigma$ on $\hat{\mathcal{Z}}_u$, linking distinct vertices
that share a non-deterministic Pauli coordinate $a \notin E_u$. -/
def merminSimpleGraph (u : NonLocalVec) : SimpleGraph (MerminVert u) where
  Adj v w := v ≠ w ∧ ∃ a : NonLocalPauli, a ∉ detEdges u ∧ v ∈ incVerts u a ∧ w ∈ incVerts u a
  symm := ⟨fun _ _ ⟨hvw, a, ha, hv, hw⟩ => ⟨hvw.symm, a, ha, hw, hv⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def isEdgePauli (u : NonLocalVec) (e : Sym2 (MerminVert u)) (a : NonLocalPauli) : Prop :=
  a ∉ detEdges u ∧ ∃ v w : MerminVert u, v ≠ w ∧ e = s(v, w) ∧ v ∈ incVerts u a ∧ w ∈ incVerts u a

private lemma mem_edgeSet_merminSimpleGraph_iff (u : NonLocalVec) (e : Sym2 (MerminVert u)) :
    e ∈ E(Graph.ofSimpleGraph (merminSimpleGraph u)) ↔ ∃ a : NonLocalPauli, isEdgePauli u e a := by
  induction e using Sym2.ind with
  | _ v w =>
    simp only [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet, merminSimpleGraph]
    exact ⟨fun ⟨hvw, a, ha, hv, hw⟩ => ⟨a, ha, v, w, hvw, rfl, hv, hw⟩,
      fun ⟨a, ha, v', w', hvw', heq, hv', hw'⟩ =>
        (Sym2.eq_iff.mp heq).elim (fun ⟨e1, e2⟩ => e1 ▸ e2 ▸ ⟨hvw', a, ha, hv', hw'⟩)
          (fun ⟨e1, e2⟩ => e1 ▸ e2 ▸ ⟨hvw'.symm, a, ha, hw', hv'⟩)⟩

private noncomputable def edgePauli (u : NonLocalVec) (e : Sym2 (MerminVert u))
    (he : e ∈ E(Graph.ofSimpleGraph (merminSimpleGraph u))) : NonLocalPauli :=
  ((mem_edgeSet_merminSimpleGraph_iff u e).mp he).choose

private lemma edgePauli_spec (u : NonLocalVec) (e : Sym2 (MerminVert u))
    (he : e ∈ E(Graph.ofSimpleGraph (merminSimpleGraph u))) : isEdgePauli u e (edgePauli u e he) :=
  ((mem_edgeSet_merminSimpleGraph_iff u e).mp he).choose_spec

/-- Signed graph $G_u^\sigma$ on $\hat{\mathcal{Z}}_u$, assigning `.pos` when the two incident
coefficients sum to zero ($\sigma(a) = +1$) and `.neg` when they are equal ($\sigma(a) = -1$). -/
noncomputable def merminSignedGraph (u : NonLocalVec) :
    SignedGraph (MerminVert u) (Sym2 (MerminVert u)) where
  graph := Graph.ofSimpleGraph (merminSimpleGraph u)
  sign e := by
    classical
    exact if he : e ∈ E(Graph.ofSimpleGraph (merminSimpleGraph u)) then
      if (∑ x : MerminVert u, merminIncidenceCoeff x.1 (edgePauli u e he)) = 0 then .pos else .neg
    else .pos

/-- Two distinct vertices `v ≠ w` incident to a non-deterministic coordinate `a ∉ detEdges u` are
linked in `merminSignedGraph u`, with `sign = .pos` iff their `a`-coefficients sum to `0`. -/
lemma merminSignedGraph_isLink_and_sign {u : NonLocalVec} {a : NonLocalPauli}
    (ha : a ∉ detEdges u) {v w : MerminVert u} (hvw : v ≠ w)
    (hv : v ∈ incVerts u a) (hw : w ∈ incVerts u a) :
    (merminSignedGraph u).graph.IsLink s(v, w) v w ∧
      (∀ z : MerminVert u, z ∈ incVerts u a → z = v ∨ z = w) ∧
      ((merminSignedGraph u).sign s(v, w) = .pos ↔
        merminIncidenceCoeff v.1 a + merminIncidenceCoeff w.1 a = 0) := by
  classical
  have hlink : (merminSignedGraph u).graph.IsLink s(v, w) v w :=
    (Graph.ofSimpleGraph_isLink (merminSimpleGraph u) s(v, w) v w).mpr ⟨rfl, hvw, a, ha, hv, hw⟩
  have hsub : ({v, w} : Finset (MerminVert u)) ⊆ incVerts u a := fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hv
    · exact Finset.mem_singleton.mp hz' ▸ hw
  have hinc : incVerts u a = {v, w} := (Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_pair hvw]; exact card_incVerts_le_two u a)).symm
  have he : s(v, w) ∈ E(Graph.ofSimpleGraph (merminSimpleGraph u)) := hlink.edge_mem
  obtain ⟨_, v', w', _, heq, hv', hw'⟩ := edgePauli_spec u s(v, w) he
  have hmem' : v ∈ incVerts u (edgePauli u s(v, w) he) ∧
      w ∈ incVerts u (edgePauli u s(v, w) he) := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hv', hw'⟩
    · exact ⟨hw', hv'⟩
  have ha_eq : edgePauli u s(v, w) he = a := eq_of_mem_two_triangles
    (fun h => hvw (merminVertTri_injective u h))
    ((merminIncidenceCoeff_ne_zero_iff u v _).mp ((mem_incVerts_iff u _ v).mp hmem'.1))
    ((merminIncidenceCoeff_ne_zero_iff u w _).mp ((mem_incVerts_iff u _ w).mp hmem'.2))
    ((merminIncidenceCoeff_ne_zero_iff u v a).mp ((mem_incVerts_iff u a v).mp hv))
    ((merminIncidenceCoeff_ne_zero_iff u w a).mp ((mem_incVerts_iff u a w).mp hw))
  have hsum : (∑ x : MerminVert u, merminIncidenceCoeff x.1 a) =
      merminIncidenceCoeff v.1 a + merminIncidenceCoeff w.1 a := by
    rw [← Finset.sum_subset (Finset.subset_univ ({v, w} : Finset (MerminVert u)))]
    · exact Finset.sum_pair hvw
    · intro z _ hz; by_contra hnz
      have hzm : z ∈ ({v, w} : Finset (MerminVert u)) := hinc ▸ (mem_incVerts_iff u a z).mpr hnz
      exact hz hzm
  refine ⟨hlink, fun z hz => by
    rw [hinc, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz, ?_⟩
  dsimp only [merminSignedGraph]
  simp only [he, ↓reduceDIte, ha_eq, hsum]
  split_ifs with hs
  · simp [hs]
  · simp [hs]

/-- Half-edges of $G_u^\sigma$: non-deterministic Pauli coordinates incident to one vertex. -/
abbrev MerminHalfEdge (u : NonLocalVec) : Type :=
  {a : NonLocalPauli // a ∉ detEdges u ∧ (incVerts u a).card = 1}

/-- Attachment map sending each half-edge of $G_u^\sigma$ to its unique incident vertex. -/
noncomputable def merminHalfAttach (u : NonLocalVec) (h : MerminHalfEdge u) : MerminVert u :=
  (Finset.card_eq_one.mp h.2.2).choose

/-- `incVerts u h.1` is the singleton `{merminHalfAttach u h}`. -/
lemma incVerts_merminHalfEdge_eq (u : NonLocalVec) (h : MerminHalfEdge u) :
    incVerts u h.1 = {merminHalfAttach u h} := (Finset.card_eq_one.mp h.2.2).choose_spec

/-- Link-column block of the signed incidence matrix of $G_u^\sigma$. -/
noncomputable def merminLinkMatrix (u : NonLocalVec) :
    Matrix (MerminVert u) (Sym2 (MerminVert u)) ℝ := by
  classical exact Matrix.of fun x e =>
    if he : e ∈ E((merminSignedGraph u).graph) then merminIncidenceCoeff x.1 (edgePauli u e he)
    else 0

/-- Half-edge column block of the signed incidence matrix of $G_u^\sigma$. -/
noncomputable def merminHalfMatrix (u : NonLocalVec) :
    Matrix (MerminVert u) (MerminHalfEdge u) ℝ :=
  Matrix.of fun x h => merminIncidenceCoeff x.1 h.1

/-- Combined signed half-edge incidence matrix of $G_u^\sigma$ over $\mathbb{R}$. -/
noncomputable def merminSignedHalfIncidenceMatrix (u : NonLocalVec) :
    Matrix (MerminVert u) (Sym2 (MerminVert u) ⊕ MerminHalfEdge u) ℝ :=
  Matrix.fromCols (merminLinkMatrix u) (merminHalfMatrix u)

/-- `merminSignedHalfIncidenceMatrix u` is a valid signed half-edge incidence matrix of
`merminSignedGraph u` with attachment map `merminHalfAttach u`. -/
theorem isSignedHalfIncidence_mermin (u : NonLocalVec) :
    (merminSignedGraph u).IsSignedHalfIncidence (merminHalfAttach u)
      (merminSignedHalfIncidenceMatrix u) := by
  classical
  rw [merminSignedHalfIncidenceMatrix, SignedGraph.isSignedHalfIncidence_fromCols_iff]
  refine ⟨⟨fun e he x => ?_, fun e he => ?_⟩, fun h => ?_⟩
  · simp only [merminLinkMatrix, Matrix.of_apply]
    exact dite_eq_right_of_eq_false (eq_false he)
  · obtain ⟨ha_nd, v, w, hvw, rfl, hv_inc, hw_inc⟩ := edgePauli_spec u e he
    set a := edgePauli u s(v, w) he
    obtain ⟨hlink, hinc_eq, hsign⟩ := merminSignedGraph_isLink_and_sign ha_nd hvw hv_inc hw_inc
    have hval : ∀ z : MerminVert u, merminLinkMatrix u z s(v, w) = merminIncidenceCoeff z.1 a :=
      fun z => by simp only [merminLinkMatrix, Matrix.of_apply, he, ↓reduceDIte, a]
    refine ⟨v, w, hvw, hlink, fun z hzv hzw => ?_, ?_, ?_, ?_⟩
    · rw [hval z]; by_contra hnz
      exact (hinc_eq z ((mem_incVerts_iff u a z).mpr hnz)).elim hzv hzw
    · rw [hval v]; exact merminIncidenceCoeff_sq_of_mem u v
        ((merminIncidenceCoeff_ne_zero_iff u v a).mp ((mem_incVerts_iff u a v).mp hv_inc))
    · rw [hval w]; exact merminIncidenceCoeff_sq_of_mem u w
        ((merminIncidenceCoeff_ne_zero_iff u w a).mp ((mem_incVerts_iff u a w).mp hw_inc))
    · rw [hval v, hval w]; exact hsign
  · have hinc := incVerts_merminHalfEdge_eq u h
    refine ⟨(mem_incVerts_iff u h.1 _).mp (by rw [hinc]; simp), fun w hw => ?_⟩
    by_contra hnz
    exact hw (Finset.mem_singleton.mp (hinc ▸ (mem_incVerts_iff u h.1 w).mpr hnz))

/-- Zaslavsky's signed half-edge rank identity for `merminSignedHalfIncidenceMatrix u`. -/
theorem rank_merminSignedHalfIncidenceMatrix_eq (u : NonLocalVec) :
    (merminSignedHalfIncidenceMatrix u).rank =
      (reducedActiveMermin u).card -
        (merminSignedGraph u).balancedHalfFreeComponentCount (merminHalfAttach u) := by
  classical
  have hV : V((merminSignedGraph u).graph) = Set.univ := rfl
  have h := isSignedHalfIncidence_mermin u
  rw [merminSignedHalfIncidenceMatrix, SignedGraph.isSignedHalfIncidence_fromCols_iff] at h
  rw [merminSignedHalfIncidenceMatrix,
    SignedGraph.rank_fromCols_eq_card_sub_balancedHalfFreeComponentCount hV h.1 h.2,
    Fintype.card_coe]

/-- Matrix of non-deterministic incidence coefficients of $\hat{\mathcal{Z}}_u$. -/
noncomputable def merminNonDetMatrix (u : NonLocalVec) :
    Matrix (MerminVert u) {a : NonLocalPauli // a ∉ detEdges u} ℝ :=
  Matrix.of fun v a => merminIncidenceCoeff v.1 a.1

/-- Entrywise evaluation of `merminNonDetMatrix u`. -/
@[simp] lemma merminNonDetMatrix_apply (u : NonLocalVec) (v : MerminVert u)
    (a : {b : NonLocalPauli // b ∉ detEdges u}) :
    merminNonDetMatrix u v a = merminIncidenceCoeff v.1 a.1 := by rfl

/-- `(merminSignedHalfIncidenceMatrix u).rank ≤ (merminNonDetMatrix u).rank`. -/
lemma rank_merminSignedHalfIncidenceMatrix_le_nonDet (u : NonLocalVec) :
    (merminSignedHalfIncidenceMatrix u).rank ≤ (merminNonDetMatrix u).rank := by
  classical
  refine Submodule.finrank_mono fun y hy => ?_
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hy
  suffices ∀ i : Sym2 (MerminVert u) ⊕ MerminHalfEdge u,
      merminSignedHalfIncidenceMatrix u *ᵥ Pi.single i (1 : ℝ) ∈
        LinearMap.range (merminNonDetMatrix u).mulVecLin by
    have hc : c = ∑ i, c i • Pi.single i (1 : ℝ) := by ext i; simp [Pi.single_apply]
    rw [hc, map_sum]
    exact Submodule.sum_mem _ fun i _ =>
      by rw [map_smul]; exact Submodule.smul_mem _ (c i) (this i)
  rintro (e | h)
  · by_cases he : e ∈ E((merminSignedGraph u).graph)
    · refine ⟨Pi.single ⟨edgePauli u e he, (edgePauli_spec u e he).1⟩ 1, ?_⟩
      ext v; simp [merminSignedHalfIncidenceMatrix, merminLinkMatrix, he]
    · refine ⟨0, ?_⟩; ext v; simp [merminSignedHalfIncidenceMatrix, merminLinkMatrix, he]
  · refine ⟨Pi.single ⟨h.1, h.2.1⟩ 1, ?_⟩
    ext v; simp [merminSignedHalfIncidenceMatrix, merminHalfMatrix]

end Papers.arxiv_2312_10734
