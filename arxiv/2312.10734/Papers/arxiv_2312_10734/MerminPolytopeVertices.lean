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

public import Papers.arxiv_2312_10734.MerminCnc
public import Papers.arxiv_2312_10734.MerminSignedRank
public import Papers.arxiv_2312_10734.ClassicalMermin

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extreme Points, Convex-Hull Description, and $G$-Orbit Decomposition of $\mathrm{MP}$

This module establishes the full vertex characterization of the $2$-qubit Mermin polytope
$\mathrm{MP} \subseteq \mathbb{R}^9$: the extreme points of $\mathrm{MP}$ are precisely the $120$
Mermin vertices `merminVertexFinset`, $\mathrm{MP} = \mathrm{conv}(\mathrm{merminVertexFinset})$,
and `merminVertexFinset` decomposes into exactly two disjoint $G$-orbits under
`localCliffordGroup` ($48$ of type $\bar T_1$ and $72$ of type $\bar T_2$), under standard Lean
axioms.

## Main declarations

- `merminPolytopeSet_extremePoints`, `mem_extremePoints_merminPolytopeSet_iff`:
  `merminPolytopeSet.extremePoints ℝ = (merminVertexFinset : Set NonLocalVec)`.
- `merminPolytopeSet_eq_convexHull`:
  `merminPolytopeSet = convexHull ℝ (merminVertexFinset : Set NonLocalVec)`.
- `cliffordActNonLocal_one`, `cliffordActNonLocal_mul`,
  `cliffordActNonLocal_mem_merminT1VertexFinset_iff`,
  `cliffordActNonLocal_mem_merminT2VertexFinset_iff`:
  $G$-action compatibility and invariance of `merminT1VertexFinset` and `merminT2VertexFinset`.
- `merminT1VertexFinset_eq_orbit`, `merminT2VertexFinset_eq_orbit`,
  `disjoint_mermin_orbits`, `merminVertexFinset_eq_two_orbits`,
  `merminPolytopeSet_extremePoints_eq_two_orbits`,
  `card_merminT1VertexFinset_add_card_merminT2VertexFinset`:
  two-orbit decomposition of $\mathrm{ext}(\mathrm{MP})$ under $G$ ($48 + 72 = 120$).

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 3.1 (lines 620–718), Theorem 3.1 and Equations (16)–(17): complete vertex
    characterization of $\mathrm{MP}$ and two-$G$-orbit decomposition into $48$ $\bar T_1$ and
    $72$ $\bar T_2$ vertices.

## Formalization Notes

None (note: the prose on line 701 of `ClassInt-v32.tex` prints `$72 = 6 \times 8$` for the
$9 \times 8 = 72$ type-$\bar T_2$ vertices; the formalization verifies the exact counts
$48 + 72 = 120$).
-/

public section

namespace Papers.arxiv_2312_10734

/-! ### 1. Extreme Points and Convex-Hull Characterization of $\mathrm{MP}$ -/

private lemma exists_nonLocal_mem_inter_triangle {M : Finset PauliIdx}
    (hM : M ∈ maxNonLocalCncFinset) (k : Fin 6) :
    ∃ a : NonLocalPauli, a.1 ∈ M ∧ a.1 ∈ nonLocalIsoSubspace k := by
  rcases (mem_maxNonLocalCncFinset_iff M).mp hM with ht1 | ht2
  · obtain ⟨k1, rfl⟩ := (mem_t1BarCncFinset_iff_exists M).mp ((mem_t1BarCncFinset_iff M).mpr ht1)
    have hdec : ∀ k1 k2 : Fin 6,
        ∃ r c : Fin 3,
          (jointNonLocal r c).1 ∈ t1BarCncOf k1 ∧
          (jointNonLocal r c).1 ∈ nonLocalIsoSubspace k2 := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    obtain ⟨r, c, h1, h2⟩ := hdec k1 k
    exact ⟨jointNonLocal r c, h1, h2⟩
  · obtain ⟨i, j, rfl⟩ :=
      (mem_t2BarCncFinset_iff_exists M).mp ((mem_t2BarCncFinset_iff M).mpr ht2)
    have hdec : ∀ i j : Fin 3, ∀ k2 : Fin 6,
        ∃ r c : Fin 3,
          (jointNonLocal r c).1 ∈ t2BarCncOf i j ∧
          (jointNonLocal r c).1 ∈ nonLocalIsoSubspace k2 := by
      intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    obtain ⟨r, c, h1, h2⟩ := hdec i j k
    exact ⟨jointNonLocal r c, h1, h2⟩

private lemma merminHalfspaceOf_lin_merminVertex_eq_neg_one_of_active
    {u : NonLocalVec} (hu : u ∈ merminPolytopeSet) (hmax : detCncSet u ∈ maxNonLocalCncFinset)
    {k : Fin 6} {c1 c2 : ZMod 2} (hact : (merminHalfspaceOf k c1 c2).lin u = -1)
    (p : MerminVertexParam) (hpΩ : p.Ω = detCncSet u) (hpγ : p.γ = detGamma u) :
    (merminHalfspaceOf k c1 c2).lin (merminVertex p) = -1 := by
  have htri_filt :
      Finset.univ.filter (fun a : NonLocalPauli => a.1 ∈ nonLocalIsoSubspace k) = triPaulis k := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_triPaulis_iff]
  have hne : (detEdgesOnTriangle u k).Nonempty := by
    obtain ⟨a, haM, haI⟩ := exists_nonLocal_mem_inter_triangle hmax k
    rcases (mem_detCncSet_iff u a.1).mp haM with ha0 | ⟨b, hbd, hba⟩
    · exact absurd ha0 a.2.ne_zero
    · have hab : a = b := Subtype.ext hba.symm
      exact ⟨a, (mem_detEdgesOnTriangle_iff u k a).mpr ⟨hab ▸ hbd, haI⟩⟩
  have hcard_mem : (detEdgesOnTriangle u k).card ∈ ({0, 1, 3} : Set ℕ) := by
    have heq :
        detEdgesOnTriangle u k = (detEdges u).filter (fun a => a.1 ∈ nonLocalIsoSubspace k) := by
      ext a
      rw [mem_detEdgesOnTriangle_iff, Finset.mem_filter]
    rw [heq]
    exact card_detEdges_triangle_mem hu k
  have hpos : 0 < (detEdgesOnTriangle u k).card := Finset.card_pos.mpr hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard_mem
  have h13 : (detEdgesOnTriangle u k).card = 1 ∨ (detEdgesOnTriangle u k).card = 3 := by omega
  rcases h13 with hcard1 | hcard3
  · obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have ha₀_mem : a₀ ∈ detEdgesOnTriangle u k := ha₀_eq ▸ Finset.mem_singleton_self a₀
    obtain ⟨ha₀d, ha₀I⟩ := (mem_detEdgesOnTriangle_iff u k a₀).mp ha₀_mem
    have ha₀_tri : a₀ ∈ triPaulis k := (mem_triPaulis_iff k a₀).mpr ha₀I
    have ha₀_cnc : a₀.1 ∈ p.Ω := by
      rw [hpΩ]
      exact (mem_detCncSet_iff u a₀.1).mpr (Or.inr ⟨a₀, ha₀d, rfl⟩)
    have hp_a₀ : merminVertex p a₀ = u a₀ := by
      rw [merminVertex_apply, ite_eq_left ha₀_cnc, hpγ, neg_one_pow_detGamma ha₀d]
    have hp_other : ∀ b ∈ triPaulis k, b ≠ a₀ → merminVertex p b = 0 := by
      intro b hb hba
      have hbd : b ∉ detEdges u := fun hm =>
        hba (Finset.mem_singleton.mp (ha₀_eq ▸ (mem_detEdgesOnTriangle_iff u k b).mpr
          ⟨hm, (mem_triPaulis_iff k b).mp hb⟩))
      have hb_not : b.1 ∉ p.Ω := by
        rw [hpΩ, mem_detCncSet_iff]
        rintro (hb0 | ⟨c, hcd, hbc⟩)
        · exact b.2.ne_zero hb0
        · exact hbd (Subtype.ext hbc.symm ▸ hcd)
      rw [merminVertex_apply, ite_eq_right hb_not]
    have hlin_p : (merminHalfspaceOf k c1 c2).lin (merminVertex p) =
        (-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a₀.1).val * u a₀ := by
      rw [merminHalfspaceOf_lin_apply, htri_filt,
        Finset.sum_eq_single a₀
          (fun b hb hba => by rw [hp_other b hb hba, mul_zero])
          (fun h => absurd ha₀_tri h),
        hp_a₀]
    rw [hlin_p]
    rw [merminHalfspaceOf_lin_apply, htri_filt,
      ← Finset.add_sum_erase (triPaulis k)
        (fun b => (-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ b.1).val * u b) ha₀_tri] at hact
    have hcard_er : ((triPaulis k).erase a₀).card = 2 := by
      rw [Finset.card_erase_of_mem ha₀_tri, card_triPaulis]
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega :
      1 < ((triPaulis k).erase a₀).card)
    have her_eq : (triPaulis k).erase a₀ = {b1, b2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hb12, hcard_er])).symm
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hterm : ∀ b ∈ (triPaulis k).erase a₀,
        -1 < (-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ b.1).val * u b := by
      intro b hb
      have hb_tri := Finset.mem_of_mem_erase hb
      have hba := Finset.ne_of_mem_erase hb
      have hbd : b ∉ detEdges u := fun hm =>
        hba (Finset.mem_singleton.mp (ha₀_eq ▸ (mem_detEdgesOnTriangle_iff u k b).mpr
          ⟨hm, (mem_triPaulis_iff k b).mp hb_tri⟩))
      have hlt : |u b| < 1 := lt_of_le_of_ne (abs_apply_le_one_of_mem_merminPolytopeSet hu b)
        ((mem_detEdges_iff u b).not.mp hbd)
      have hub := abs_lt.mp hlt
      rcases zmod2_cases ((nonLocalStabParam k c1 c2).1.γ b.1) with hc | hc
      · rw [hc, ZMod.val_zero, pow_zero, one_mul]; exact hub.1
      · rw [hc, ZMod.val_one 2, pow_one, neg_one_mul]; linarith [hub.2]
    have hsum_gt : -2 < ∑ b ∈ (triPaulis k).erase a₀,
        (-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ b.1).val * u b := by
      rw [her_eq, Finset.sum_pair hb12]
      linarith [hterm b1 hb1, hterm b2 hb2]
    have hsq : ((-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a₀.1).val * u a₀) ^ 2 = 1 := by
      have hc2 : ((-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a₀.1).val) ^ 2 = 1 := by
        rcases zmod2_cases ((nonLocalStabParam k c1 c2).1.γ a₀.1) with hc | hc
        · rw [hc, ZMod.val_zero, pow_zero, one_pow]
        · rw [hc, ZMod.val_one 2, pow_one, neg_one_sq]
      rw [mul_pow, hc2, one_mul, ← sq_abs, (mem_detEdges_iff u a₀).mp ha₀d, one_pow]
    have hpm : (-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a₀.1).val * u a₀ = 1 ∨
        (-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a₀.1).val * u a₀ = -1 := by
      have hdiff : ((-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a₀.1).val * u a₀ - 1) *
          ((-1 : ℝ) ^ ((nonLocalStabParam k c1 c2).1.γ a₀.1).val * u a₀ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h1 <;> [left; right] <;> linarith
    rcases hpm with h1 | hm1
    · exfalso; linarith
    · exact hm1
  · have htri_sub : triPaulis k ⊆ detEdges u := by
      have heq_tri : detEdgesOnTriangle u k = triPaulis k := Finset.eq_of_subset_of_card_le
        (fun a ha => (mem_triPaulis_iff k a).mpr ((mem_detEdgesOnTriangle_iff u k a).mp ha).2)
        (by rw [card_triPaulis, hcard3])
      exact fun a ha => ((mem_detEdgesOnTriangle_iff u k a).mp (heq_tri.symm ▸ ha)).1
    have hlin_eq :
        (merminHalfspaceOf k c1 c2).lin (merminVertex p) = (merminHalfspaceOf k c1 c2).lin u := by
      rw [merminHalfspaceOf_lin_apply, merminHalfspaceOf_lin_apply, htri_filt]
      refine Finset.sum_congr rfl fun a ha => ?_
      have had : a ∈ detEdges u := htri_sub ha
      have ha_cnc : a.1 ∈ p.Ω := by
        rw [hpΩ]
        exact (mem_detCncSet_iff u a.1).mpr (Or.inr ⟨a, had, rfl⟩)
      rw [merminVertex_apply, ite_eq_left ha_cnc, hpγ, neg_one_pow_detGamma had]
    exact hlin_eq.trans hact

/-- The extreme points of the Mermin polytope $\mathrm{MP}$ are precisely the $120$ Mermin
vertices `merminVertexFinset`. -/
theorem merminPolytopeSet_extremePoints :
    merminPolytopeSet.extremePoints ℝ = (merminVertexFinset : Set NonLocalVec) := by
  classical
  ext u
  simp only [Finset.mem_coe, mem_merminVertexFinset_iff]
  constructor
  · intro hu_ext
    have hu_ext' := hu_ext
    rw [merminPolytopeSet_def, mem_extremePoints_polyhedron_iff_jointRank_self,
      ← merminPolytopeSet_def, finrank_nonLocalVec] at hu_ext
    obtain ⟨hu, hrank⟩ := hu_ext
    rw [jointRank_def, jointActiveHalfspaces_self, finrank_activeHalfspaces_mermin_eq_add hu]
      at hrank
    obtain ⟨hd_cnc, hd_out⟩ := isNonLocalCncSet_detCncSet hu
    have hmax : detCncSet u ∈ maxNonLocalCncFinset := by
      by_contra hnot
      rcases (nonLocalCncSet_structure hd_cnc).2 hnot with hcard_le3 | hiso
      · have hdet_le2 : (detEdges u).card ≤ 2 := by
          have hc := card_detCncSet u; omega
        have hred_le6 : (reducedActiveMermin u).card ≤ 6 := by
          rw [card_reducedActiveMermin_eq_sum]
          calc (∑ k : Fin 6, (reducedActiveOnTriangle u k).card)
              ≤ ∑ _ : Fin 6, 1 :=
                Finset.sum_le_sum fun k _ => card_reducedActiveOnTriangle_le_one u k
            _ = 6 := by simp
        omega
      · obtain ⟨k0, hk0⟩ := (mem_nonLocalMaxIsotropicFinset_iff _).mp hiso
        have hdet_card3 : (detEdges u).card = 3 := by
          have hc := card_detCncSet u
          have hk0c := (isMaxIsotropic_nonLocalIsoSubspace k0).2.2.2
          rw [← hk0] at hc
          omega
        have htri_sub : triPaulis k0 ⊆ detEdgesOnTriangle u k0 := by
          intro a ha
          have haI : a.1 ∈ nonLocalIsoSubspace k0 := (mem_triPaulis_iff k0 a).mp ha
          have ha_cnc : a.1 ∈ detCncSet u := hk0 ▸ haI
          rcases (mem_detCncSet_iff u a.1).mp ha_cnc with ha0 | ⟨b, hbd, hba⟩
          · exact absurd ha0 a.2.ne_zero
          · exact (mem_detEdgesOnTriangle_iff u k0 a).mpr ⟨Subtype.ext hba.symm ▸ hbd, haI⟩
        have hgt1 : 1 < (detEdgesOnTriangle u k0).card := by
          have hc3 := card_triPaulis k0
          have hle := Finset.card_le_card htri_sub
          omega
        have hk0_empty : (reducedActiveOnTriangle u k0).card = 0 := by
          rw [reducedActiveOnTriangle_eq_empty_of_gt_one hgt1, Finset.card_empty]
        have hred_le5 : (reducedActiveMermin u).card ≤ 5 := by
          rw [card_reducedActiveMermin_eq_sum,
            ← Finset.add_sum_erase Finset.univ (fun k => (reducedActiveOnTriangle u k).card)
              (Finset.mem_univ k0), hk0_empty, zero_add]
          calc (∑ k ∈ Finset.univ.erase k0, (reducedActiveOnTriangle u k).card)
              ≤ ∑ _ ∈ Finset.univ.erase k0, 1 :=
                Finset.sum_le_sum fun k _ => card_reducedActiveOnTriangle_le_one u k
            _ = (Finset.univ.erase k0).card := by simp
            _ = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_fin]
        omega
    let p : MerminVertexParam :=
      ⟨detCncSet u, detGamma u, hmax, hd_out, fun a ha => detGamma_eq_zero_of_notMem u ha⟩
    refine ⟨p, ?_⟩
    rw [merminPolytopeSet_def, Convex.mem_extremePoints_polyhedron_iff_iInter_ker_eq_singleton]
      at hu_ext'
    have hker : merminVertex p - u ∈
        ⋂ h ∈ Convex.activeHalfspaces merminHalfspaces u,
          (LinearMap.ker h.lin : Set NonLocalVec) := by
      simp only [Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      intro h hh
      obtain ⟨k, hk⟩ := (mem_activeHalfspaces_mermin_iff_exists u h).mp hh
      obtain ⟨⟨c1, c2, rfl⟩, hact⟩ := (mem_activeMerminOnTriangle_iff u k h).mp hk
      exact (merminHalfspaceOf_lin_merminVertex_eq_neg_one_of_active hu hmax hact p rfl rfl).trans
        hact.symm
    rw [hu_ext'.2, Set.mem_singleton_iff, sub_eq_zero] at hker
    exact hker
  · rintro ⟨p, rfl⟩
    exact merminVertex_mem_extremePoints_merminPolytopeSet p

/-- Membership characterization for `merminPolytopeSet.extremePoints ℝ`. -/
theorem mem_extremePoints_merminPolytopeSet_iff (v : NonLocalVec) :
    v ∈ merminPolytopeSet.extremePoints ℝ ↔ v ∈ merminVertexFinset := by
  rw [merminPolytopeSet_extremePoints, Finset.mem_coe]

private lemma isCompact_merminPolytopeSet : IsCompact merminPolytopeSet := by
  let box : Set NonLocalVec := Set.univ.pi fun _ : NonLocalPauli => Set.Icc (-1 : ℝ) 1
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : merminPolytopeSet ⊆ box := fun y hy a _ =>
    abs_le.mp (abs_apply_le_one_of_mem_merminPolytopeSet hy a)
  have hclosed : IsClosed merminPolytopeSet := by
    rw [merminPolytopeSet_def, Convex.polyhedron_def]
    have heq : {x : NonLocalVec | ∀ h ∈ merminHalfspaces, h.rhs ≤ h.lin x} =
        ⋂ h ∈ merminHalfspaces, {x : NonLocalVec | h.rhs ≤ h.lin x} := by
      ext x; simp
    rw [heq]
    exact isClosed_biInter fun h _ =>
      isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional h.lin)
  exact hbox_comp.of_isClosed_subset hclosed hsub

/-- The Mermin polytope $\mathrm{MP}$ equals the convex hull of its $120$ vertices
`merminVertexFinset`. -/
theorem merminPolytopeSet_eq_convexHull :
    merminPolytopeSet = convexHull ℝ (merminVertexFinset : Set NonLocalVec) := by
  have hconv : Convex ℝ merminPolytopeSet := by
    rw [merminPolytopeSet_def]
    exact Convex.convex_polyhedron merminHalfspaces
  have hkm := closure_convexHull_extremePoints isCompact_merminPolytopeSet hconv
  rw [merminPolytopeSet_extremePoints] at hkm
  have hclosed := (merminVertexFinset.finite_toSet.isClosed_convexHull ℝ).closure_eq
  exact (hclosed.symm.trans hkm).symm

/-! ### 2. $G$-Action Compatibility and Invariance of $\bar T_1$ and $\bar T_2$ Vertices -/

/-- The identity element $1 \in U(4)$ acts trivially on `NonLocalVec`. -/
lemma cliffordActNonLocal_one (y : NonLocalVec) : cliffordActNonLocal 1 y = y := by
  rw [cliffordActNonLocal_apply, cliffordActExpectation_one, piProj_embedNonLocal]

/-- Multiplicativity of `cliffordActNonLocal` for $g_1 \in G$:
`(g₁ * g₂) • y = g₁ • (g₂ • y)`. -/
lemma cliffordActNonLocal_mul {g₁ : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg₁ : g₁ ∈ localCliffordGroup) (g₂ : Matrix.unitaryGroup Qubit2Idx ℂ) (y : NonLocalVec) :
    cliffordActNonLocal (g₁ * g₂) y = cliffordActNonLocal g₁ (cliffordActNonLocal g₂ y) := by
  rw [cliffordActNonLocal_apply, cliffordActExpectation_mul, piProj_cliffordActExpectation hg₁,
    ← cliffordActNonLocal_apply]

private lemma map_mem_t1BarCncFinset {σ : PauliIdx ≃+ PauliIdx}
    (hnl : ∀ a : PauliIdx, IsNonLocalPauli (σ a) ↔ IsNonLocalPauli a)
    (hω : ∀ a b : PauliIdx, symplecticOmega (σ a) (σ b) = symplecticOmega a b)
    {Ω : Finset PauliIdx} (hΩ : Ω ∈ t1BarCncFinset) :
    Ω.map σ.toEquiv.toEmbedding ∈ t1BarCncFinset := by
  rw [mem_t1BarCncFinset_iff, isT1BarCncSet_iff] at hΩ ⊢
  obtain ⟨a, ha, b, hb, c, hc, ωab, ωac, ωbc, rfl⟩ := hΩ
  refine ⟨σ a, mem_nonLocalPauliFinset_iff.mpr ((hnl a).mpr (mem_nonLocalPauliFinset_iff.mp ha)),
    σ b, mem_nonLocalPauliFinset_iff.mpr ((hnl b).mpr (mem_nonLocalPauliFinset_iff.mp hb)),
    σ c, mem_nonLocalPauliFinset_iff.mpr ((hnl c).mpr (mem_nonLocalPauliFinset_iff.mp hc)),
    (hω a b).trans ωab, (hω a c).trans ωac, (hω b c).trans ωbc, ?_⟩
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (map_zero σ)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, map_zero σ⟩
    · exact ⟨a, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨b, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

private lemma map_mem_nonLocalMaxIsotropicFinset {σ : PauliIdx ≃+ PauliIdx}
    (hnl : ∀ a : PauliIdx, IsNonLocalPauli (σ a) ↔ IsNonLocalPauli a)
    (hω : ∀ a b : PauliIdx, symplecticOmega (σ a) (σ b) = symplecticOmega a b)
    {I : Finset PauliIdx} (hI : I ∈ nonLocalMaxIsotropicFinset) :
    I.map σ.toEquiv.toEmbedding ∈ nonLocalMaxIsotropicFinset := by
  rw [← isNonLocalMaxIsotropic_iff_mem, isNonLocalMaxIsotropic_iff, isMaxIsotropic_iff] at hI ⊢
  obtain ⟨⟨h0, hadd, hiso, hcard⟩, hInl⟩ := hI
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Finset.mem_map.mpr ⟨0, h0, map_zero σ⟩
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_map.mpr ⟨a + b, hadd a ha b hb, map_add σ a b⟩
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact (hω a b).trans (hiso a ha b hb)
  · rw [Finset.card_map, hcard]
  · intro x hx hx0
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    have ha0 : a ≠ 0 := fun h => hx0 (h ▸ map_zero σ)
    exact (hnl a).mpr (hInl a ha ha0)

private lemma map_mem_t2BarCncFinset {σ : PauliIdx ≃+ PauliIdx}
    (hnl : ∀ a : PauliIdx, IsNonLocalPauli (σ a) ↔ IsNonLocalPauli a)
    (hω : ∀ a b : PauliIdx, symplecticOmega (σ a) (σ b) = symplecticOmega a b)
    {Ω : Finset PauliIdx} (hΩ : Ω ∈ t2BarCncFinset) :
    Ω.map σ.toEquiv.toEmbedding ∈ t2BarCncFinset := by
  rw [mem_t2BarCncFinset_iff, isT2BarCncSet_iff] at hΩ ⊢
  obtain ⟨I, hI, I', hI', hcard, rfl⟩ := hΩ
  refine ⟨I.map σ.toEquiv.toEmbedding, map_mem_nonLocalMaxIsotropicFinset hnl hω hI,
    I'.map σ.toEquiv.toEmbedding, map_mem_nonLocalMaxIsotropicFinset hnl hω hI', ?_,
    Finset.map_union I I'⟩
  have hinter : (I.map σ.toEquiv.toEmbedding) ∩ (I'.map σ.toEquiv.toEmbedding) =
      (I ∩ I').map σ.toEquiv.toEmbedding := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have heq : a = b := σ.injective hab.symm
      exact ⟨a, ⟨ha, heq ▸ hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨a, ha', rfl⟩⟩
  rw [hinter, Finset.card_map, hcard]

private def merminParamMap (σ : PauliIdx ≃+ PauliIdx) (ε : PauliIdx → ZMod 2)
    (hnl : ∀ a : PauliIdx, IsNonLocalPauli (σ a) ↔ IsNonLocalPauli a)
    (hω : ∀ a b : PauliIdx, symplecticOmega (σ a) (σ b) = symplecticOmega a b)
    (hβ : ∀ a b : PauliIdx, symplecticOmega a b = 0 →
      pauliBeta (σ a) (σ b) = pauliBeta a b + ε a + ε b + ε (a + b))
    (p : MerminVertexParam) : MerminVertexParam where
  Ω := p.Ω.map σ.toEquiv.toEmbedding
  γ b := if b ∈ p.Ω.map σ.toEquiv.toEmbedding then p.γ (σ.symm b) + ε (σ.symm b) else 0
  hΩ := by
    rcases (mem_maxNonLocalCncFinset_iff p.Ω).mp p.hΩ with ht1 | ht2
    · exact (mem_maxNonLocalCncFinset_iff _).mpr (Or.inl ((mem_t1BarCncFinset_iff _).mp
        (map_mem_t1BarCncFinset hnl hω ((mem_t1BarCncFinset_iff _).mpr ht1))))
    · exact (mem_maxNonLocalCncFinset_iff _).mpr (Or.inr ((mem_t2BarCncFinset_iff _).mp
        (map_mem_t2BarCncFinset hnl hω ((mem_t2BarCncFinset_iff _).mpr ht2))))
  hγ := by
    have hp_cnc := isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ
    have hp_cl := (isClosedPauliSet_iff p.Ω).mp
      ((isCncSet_iff p.Ω).mp ((isNonLocalCncSet_iff p.Ω).mp hp_cnc).1).2.1
    have hp_out := (isOutcomeAssignment_iff (p.Ω : Set PauliIdx) p.γ).mp p.hγ
    rw [isOutcomeAssignment_iff]
    intro b1 hb1 b2 hb2 hωb
    have hb1' : b1 ∈ p.Ω.map σ.toEquiv.toEmbedding := hb1
    have hb2' : b2 ∈ p.Ω.map σ.toEquiv.toEmbedding := hb2
    have ha1 : σ.symm b1 ∈ p.Ω := by
      simp only [Finset.mem_map] at hb1'
      obtain ⟨a1, ha1, rfl⟩ := hb1'
      simpa using ha1
    have ha2 : σ.symm b2 ∈ p.Ω := by
      simp only [Finset.mem_map] at hb2'
      obtain ⟨a2, ha2, rfl⟩ := hb2'
      simpa using ha2
    have hωa : symplecticOmega (σ.symm b1) (σ.symm b2) = 0 := by
      have h := hω (σ.symm b1) (σ.symm b2)
      simp only [AddEquiv.apply_symm_apply] at h
      exact h.symm.trans hωb
    have hb12' : b1 + b2 ∈ p.Ω.map σ.toEquiv.toEmbedding :=
      Finset.mem_map.mpr ⟨σ.symm b1 + σ.symm b2, hp_cl _ ha1 _ ha2 hωa, by simp⟩
    simp only [hb1', hb2', hb12', ↓reduceIte, map_add]
    have hβ' := hβ (σ.symm b1) (σ.symm b2) hωa
    simp only [AddEquiv.apply_symm_apply] at hβ'
    have hγa := hp_out (σ.symm b1) ha1 (σ.symm b2) ha2 hωa
    have hself : ε (σ.symm b1 + σ.symm b2) + ε (σ.symm b1 + σ.symm b2) = 0 :=
      CharTwo.add_self_eq_zero _
    calc p.γ (σ.symm b1) + ε (σ.symm b1) + (p.γ (σ.symm b2) + ε (σ.symm b2))
        = (p.γ (σ.symm b1) + p.γ (σ.symm b2)) + ε (σ.symm b1) + ε (σ.symm b2) := by ring
      _ = (pauliBeta (σ.symm b1) (σ.symm b2) + ε (σ.symm b1) + ε (σ.symm b2)) +
            p.γ (σ.symm b1 + σ.symm b2) +
            (ε (σ.symm b1 + σ.symm b2) + ε (σ.symm b1 + σ.symm b2)) := by
          rw [hγa, hself, add_zero]; ring
      _ = (pauliBeta (σ.symm b1) (σ.symm b2) + ε (σ.symm b1) + ε (σ.symm b2) +
            ε (σ.symm b1 + σ.symm b2)) +
            (p.γ (σ.symm b1 + σ.symm b2) + ε (σ.symm b1 + σ.symm b2)) := by ring
      _ = pauliBeta b1 b2 + (p.γ (σ.symm b1 + σ.symm b2) + ε (σ.symm b1 + σ.symm b2)) := by
        rw [← hβ']
  hsupp b hb := ite_eq_right_iff.mpr fun h => absurd h hb

private lemma cliffordActNonLocal_merminVertex_eq (g : Matrix.unitaryGroup Qubit2Idx ℂ)
    {σ : PauliIdx ≃+ PauliIdx} {ε : PauliIdx → ZMod 2}
    (hnl : ∀ a : PauliIdx, IsNonLocalPauli (σ a) ↔ IsNonLocalPauli a)
    (hω : ∀ a b : PauliIdx, symplecticOmega (σ a) (σ b) = symplecticOmega a b)
    (hβ : ∀ a b : PauliIdx, symplecticOmega a b = 0 →
      pauliBeta (σ a) (σ b) = pauliBeta a b + ε a + ε b + ε (a + b))
    (hconj : ∀ a : PauliIdx, g.1 * pauli2Op a * star g.1 = (-1 : ℂ) ^ (ε a).val • pauli2Op (σ a))
    (p : MerminVertexParam) :
    cliffordActNonLocal g (merminVertex p) = merminVertex (merminParamMap σ ε hnl hω hβ p) := by
  ext a
  rw [cliffordActNonLocal_of_conj g hnl hconj, merminVertex_apply, merminVertex_apply]
  have hmem : a.1 ∈ (merminParamMap σ ε hnl hω hβ p).Ω ↔ σ.symm a.1 ∈ p.Ω := by
    change a.1 ∈ p.Ω.map σ.toEquiv.toEmbedding ↔ σ.symm a.1 ∈ p.Ω
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨x, hx, hxa⟩ => by simpa [← hxa] using hx,
      fun hx => ⟨σ.symm a.1, hx, AddEquiv.apply_symm_apply σ a.1⟩⟩
  by_cases ha : σ.symm a.1 ∈ p.Ω
  · have ha' : a.1 ∈ (merminParamMap σ ε hnl hω hβ p).Ω := hmem.mpr ha
    have hγ : (merminParamMap σ ε hnl hω hβ p).γ a.1 = p.γ (σ.symm a.1) + ε (σ.symm a.1) := by
      change (if a.1 ∈ p.Ω.map σ.toEquiv.toEmbedding
        then p.γ (σ.symm a.1) + ε (σ.symm a.1) else 0) = _
      exact ite_eq_left ha'
    rw [ite_eq_left ha, ite_eq_left ha', hγ, ← neg_one_pow_real_zmod2_add,
      add_comm (p.γ (σ.symm a.1)), neg_one_pow_real_zmod2_add]
  · have ha' : a.1 ∉ (merminParamMap σ ε hnl hω hβ p).Ω := mt hmem.mp ha
    rw [ite_eq_right ha, ite_eq_right ha', mul_zero]

/-- Membership in `merminT1VertexFinset` is invariant under $G$. -/
theorem cliffordActNonLocal_mem_merminT1VertexFinset_iff {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ localCliffordGroup) (v : NonLocalVec) :
    cliffordActNonLocal g v ∈ merminT1VertexFinset ↔ v ∈ merminT1VertexFinset := by
  have hfwd : ∀ {u : Matrix.unitaryGroup Qubit2Idx ℂ}, u ∈ localCliffordGroup →
      ∀ {w : NonLocalVec}, w ∈ merminT1VertexFinset →
        cliffordActNonLocal u w ∈ merminT1VertexFinset := by
    intro u hu w hw
    obtain ⟨p, hp1, rfl⟩ := (mem_merminT1VertexFinset_iff w).mp hw
    obtain ⟨σ, ε, _, hnl, hω, hβ, hconj⟩ := exists_pauli2Op_conj_of_mem_localCliffordGroup hu
    rw [cliffordActNonLocal_merminVertex_eq u hnl hω hβ hconj p, mem_merminT1VertexFinset_iff]
    exact ⟨merminParamMap σ ε hnl hω hβ p, map_mem_t1BarCncFinset hnl hω hp1, rfl⟩
  refine ⟨fun h => ?_, hfwd hg⟩
  have hinv := hfwd (inv_mem hg) h
  rwa [cliffordActNonLocal_inv_apply hg] at hinv

/-- Membership in `merminT2VertexFinset` is invariant under $G$. -/
theorem cliffordActNonLocal_mem_merminT2VertexFinset_iff {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ localCliffordGroup) (v : NonLocalVec) :
    cliffordActNonLocal g v ∈ merminT2VertexFinset ↔ v ∈ merminT2VertexFinset := by
  have hfwd : ∀ {u : Matrix.unitaryGroup Qubit2Idx ℂ}, u ∈ localCliffordGroup →
      ∀ {w : NonLocalVec}, w ∈ merminT2VertexFinset →
        cliffordActNonLocal u w ∈ merminT2VertexFinset := by
    intro u hu w hw
    obtain ⟨p, hp2, rfl⟩ := (mem_merminT2VertexFinset_iff w).mp hw
    obtain ⟨σ, ε, _, hnl, hω, hβ, hconj⟩ := exists_pauli2Op_conj_of_mem_localCliffordGroup hu
    rw [cliffordActNonLocal_merminVertex_eq u hnl hω hβ hconj p, mem_merminT2VertexFinset_iff]
    exact ⟨merminParamMap σ ε hnl hω hβ p, map_mem_t2BarCncFinset hnl hω hp2, rfl⟩
  refine ⟨fun h => ?_, hfwd hg⟩
  have hinv := hfwd (inv_mem hg) h
  rwa [cliffordActNonLocal_inv_apply hg] at hinv

/-! ### 3. Generator Actions, Bit Flips, and the Two $G$-Orbits ($48 + 72 = 120$) -/

private lemma uHI_mem_localCliffordGroup : uHI ∈ localCliffordGroup := by
  rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp)

private lemma uSI_mem_localCliffordGroup : uSI ∈ localCliffordGroup := by
  rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp)

private lemma uIH_mem_localCliffordGroup : uIH ∈ localCliffordGroup := by
  rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp)

private lemma uIS_mem_localCliffordGroup : uIS ∈ localCliffordGroup := by
  rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp)

private lemma uSWAP_mem_localCliffordGroup : uSWAP ∈ localCliffordGroup := by
  rw [localCliffordGroup_def]; exact Subgroup.subset_closure (by simp)

private lemma conj_uHI (a : PauliIdx) :
    uHI.1 * pauli2Op a * star uHI.1 =
      (-1 : ℂ) ^ (hadamardSign a.1).val • pauli2Op (hadamardPerm a.1, a.2) := by
  rw [uHI_def, pauli2Op_def, pauli2Op_def, Matrix.star_eq_conjTranspose, kronecker_conj,
    hadamardMat_conj_singlePauliMat]
  simp [Matrix.smul_kronecker]

private lemma conj_uSI (a : PauliIdx) :
    uSI.1 * pauli2Op a * star uSI.1 =
      (-1 : ℂ) ^ (phaseSSign a.1).val • pauli2Op (phaseSPerm a.1, a.2) := by
  rw [uSI_def, pauli2Op_def, pauli2Op_def, Matrix.star_eq_conjTranspose, kronecker_conj,
    phaseSMat_conj_singlePauliMat]
  simp [Matrix.smul_kronecker]

private lemma conj_uIH (a : PauliIdx) :
    uIH.1 * pauli2Op a * star uIH.1 =
      (-1 : ℂ) ^ (hadamardSign a.2).val • pauli2Op (a.1, hadamardPerm a.2) := by
  rw [uIH_def, pauli2Op_def, pauli2Op_def, Matrix.star_eq_conjTranspose, kronecker_conj,
    hadamardMat_conj_singlePauliMat]
  simp [Matrix.kronecker_smul]

private lemma conj_uIS (a : PauliIdx) :
    uIS.1 * pauli2Op a * star uIS.1 =
      (-1 : ℂ) ^ (phaseSSign a.2).val • pauli2Op (a.1, phaseSPerm a.2) := by
  rw [uIS_def, pauli2Op_def, pauli2Op_def, Matrix.star_eq_conjTranspose, kronecker_conj,
    phaseSMat_conj_singlePauliMat]
  simp [Matrix.kronecker_smul]

private lemma conj_uSWAP (a : PauliIdx) :
    uSWAP.1 * pauli2Op a * star uSWAP.1 = (-1 : ℂ) ^ (0 : ZMod 2).val • pauli2Op (a.2, a.1) := by
  rw [coe_uSWAP, pauli2Op_def, pauli2Op_def, Matrix.star_eq_conjTranspose, swapMat_conj_kronecker]
  simp

private def hPerm3 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

private def sPerm3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

private lemma nonLocalPauliEquiv_symm_eq (i j : Fin 3) :
    nonLocalPauliEquiv.symm (i, j) = jointNonLocal i j := rfl

private lemma cliffordActNonLocal_left (U : Matrix.unitaryGroup Qubit2Idx ℂ)
    (σ1 : SinglePauliIdx ≃+ SinglePauliIdx) (ε1 : SinglePauliIdx → ZMod 2)
    (p3 : Fin 3 → Fin 3) (s : Fin 3 → ℝ)
    (hconj : ∀ a : PauliIdx,
      U.1 * pauli2Op a * star U.1 = (-1 : ℂ) ^ (ε1 a.1).val • pauli2Op (σ1 a.1, a.2))
    (hσ : ∀ r c : Fin 3, σ1 (jointNonLocal (p3 r) c).1.1 = (jointNonLocal r c).1.1)
    (hε : ∀ r c : Fin 3, (-1 : ℝ) ^ (ε1 (jointNonLocal (p3 r) c).1.1).val = s r)
    (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal U y (jointNonLocal i j) = s i * y (jointNonLocal (p3 i) j) := by
  let σ : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr σ1 (AddEquiv.refl SinglePauliIdx)
  have hnl : ∀ a : PauliIdx, IsNonLocalPauli (σ a) ↔ IsNonLocalPauli a := fun a => by
    rw [isNonLocalPauli_iff, isNonLocalPauli_iff]
    change σ1 a.1 ≠ 0 ∧ a.2 ≠ 0 ↔ a.1 ≠ 0 ∧ a.2 ≠ 0
    rw [AddEquiv.map_ne_zero_iff]
  have hσ_eq : ∀ r c : Fin 3, σ.symm (jointNonLocal r c).1 = (jointNonLocal (p3 r) c).1 := by
    intro r c
    rw [AddEquiv.symm_apply_eq]
    change (jointNonLocal r c).1 =
      (σ1 (jointNonLocal (p3 r) c).1.1, (jointNonLocal (p3 r) c).1.2)
    rw [hσ r c]
    have h2 : ∀ r1 r2 c0 : Fin 3,
        ((jointNonLocal r1 c0).1.1, (jointNonLocal r2 c0).1.2) = (jointNonLocal r1 c0).1 := by
      decide
    exact (h2 r (p3 r) c).symm
  rw [cliffordActNonLocal_of_conj U hnl hconj]
  have hsub : (⟨σ.symm (jointNonLocal i j).1,
      (hnl (σ.symm (jointNonLocal i j).1)).mp (by simpa using (jointNonLocal i j).2)⟩ :
      NonLocalPauli) = jointNonLocal (p3 i) j := Subtype.ext (hσ_eq i j)
  rw [hsub]
  change (-1 : ℝ) ^ (ε1 (σ.symm (jointNonLocal i j).1).1).val * y (jointNonLocal (p3 i) j) = _
  rw [hσ_eq i j, hε i j]

private lemma cliffordActNonLocal_right (U : Matrix.unitaryGroup Qubit2Idx ℂ)
    (σ2 : SinglePauliIdx ≃+ SinglePauliIdx) (ε2 : SinglePauliIdx → ZMod 2)
    (p3 : Fin 3 → Fin 3) (s : Fin 3 → ℝ)
    (hconj : ∀ a : PauliIdx,
      U.1 * pauli2Op a * star U.1 = (-1 : ℂ) ^ (ε2 a.2).val • pauli2Op (a.1, σ2 a.2))
    (hσ : ∀ r c : Fin 3, σ2 (jointNonLocal r (p3 c)).1.2 = (jointNonLocal r c).1.2)
    (hε : ∀ r c : Fin 3, (-1 : ℝ) ^ (ε2 (jointNonLocal r (p3 c)).1.2).val = s c)
    (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal U y (jointNonLocal i j) = s j * y (jointNonLocal i (p3 j)) := by
  let σ : PauliIdx ≃+ PauliIdx := AddEquiv.prodCongr (AddEquiv.refl SinglePauliIdx) σ2
  have hnl : ∀ a : PauliIdx, IsNonLocalPauli (σ a) ↔ IsNonLocalPauli a := fun a => by
    rw [isNonLocalPauli_iff, isNonLocalPauli_iff]
    change a.1 ≠ 0 ∧ σ2 a.2 ≠ 0 ↔ a.1 ≠ 0 ∧ a.2 ≠ 0
    rw [AddEquiv.map_ne_zero_iff]
  have hσ_eq : ∀ r c : Fin 3, σ.symm (jointNonLocal r c).1 = (jointNonLocal r (p3 c)).1 := by
    intro r c
    rw [AddEquiv.symm_apply_eq]
    change (jointNonLocal r c).1 =
      ((jointNonLocal r (p3 c)).1.1, σ2 (jointNonLocal r (p3 c)).1.2)
    rw [hσ r c]
    have h2 : ∀ r0 c1 c2 : Fin 3,
        ((jointNonLocal r0 c1).1.1, (jointNonLocal r0 c2).1.2) = (jointNonLocal r0 c2).1 := by
      decide
    exact (h2 r (p3 c) c).symm
  rw [cliffordActNonLocal_of_conj U hnl hconj]
  have hsub : (⟨σ.symm (jointNonLocal i j).1,
      (hnl (σ.symm (jointNonLocal i j).1)).mp (by simpa using (jointNonLocal i j).2)⟩ :
      NonLocalPauli) = jointNonLocal i (p3 j) := Subtype.ext (hσ_eq i j)
  rw [hsub]
  change (-1 : ℝ) ^ (ε2 (σ.symm (jointNonLocal i j).1).2).val * y (jointNonLocal i (p3 j)) = _
  rw [hσ_eq i j, hε i j]

private lemma cliffordActNonLocal_uHI (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal uHI y (jointNonLocal i j) =
      (if i = 1 then -1 else 1) * y (jointNonLocal (hPerm3 i) j) :=
  cliffordActNonLocal_left uHI hadamardPerm hadamardSign hPerm3 (fun r => if r = 1 then -1 else 1)
    conj_uHI (fun r c => by rw [hadamardPerm_apply]; revert r c; decide)
    (fun r c => by
      have h : hadamardSign (jointNonLocal (hPerm3 r) c).1.1 = if r = 1 then 1 else 0 := by
        rw [hadamardSign_apply]; revert r c; decide
      rw [h]; split_ifs <;> simp [ZMod.val_zero, ZMod.val_one 2]) y i j

private lemma cliffordActNonLocal_uSI (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal uSI y (jointNonLocal i j) =
      (if i = 0 then -1 else 1) * y (jointNonLocal (sPerm3 i) j) :=
  cliffordActNonLocal_left uSI phaseSPerm phaseSSign sPerm3 (fun r => if r = 0 then -1 else 1)
    conj_uSI (fun r c => by rw [phaseSPerm_apply]; revert r c; decide)
    (fun r c => by
      have h : phaseSSign (jointNonLocal (sPerm3 r) c).1.1 = if r = 0 then 1 else 0 := by
        rw [phaseSSign_apply]; revert r c; decide
      rw [h]; split_ifs <;> simp [ZMod.val_zero, ZMod.val_one 2]) y i j

private lemma cliffordActNonLocal_uIH (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal uIH y (jointNonLocal i j) =
      (if j = 1 then -1 else 1) * y (jointNonLocal i (hPerm3 j)) :=
  cliffordActNonLocal_right uIH hadamardPerm hadamardSign hPerm3 (fun c => if c = 1 then -1 else 1)
    conj_uIH (fun r c => by rw [hadamardPerm_apply]; revert r c; decide)
    (fun r c => by
      have h : hadamardSign (jointNonLocal r (hPerm3 c)).1.2 = if c = 1 then 1 else 0 := by
        rw [hadamardSign_apply]; revert r c; decide
      rw [h]; split_ifs <;> simp [ZMod.val_zero, ZMod.val_one 2]) y i j

private lemma cliffordActNonLocal_uIS (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal uIS y (jointNonLocal i j) =
      (if j = 0 then -1 else 1) * y (jointNonLocal i (sPerm3 j)) :=
  cliffordActNonLocal_right uIS phaseSPerm phaseSSign sPerm3 (fun c => if c = 0 then -1 else 1)
    conj_uIS (fun r c => by rw [phaseSPerm_apply]; revert r c; decide)
    (fun r c => by
      have h : phaseSSign (jointNonLocal r (sPerm3 c)).1.2 = if c = 0 then 1 else 0 := by
        rw [phaseSSign_apply]; revert r c; decide
      rw [h]; split_ifs <;> simp [ZMod.val_zero, ZMod.val_one 2]) y i j

private lemma cliffordActNonLocal_uSWAP (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal uSWAP y (jointNonLocal i j) = y (jointNonLocal j i) := by
  let σ : PauliIdx ≃+ PauliIdx := @AddEquiv.prodComm SinglePauliIdx SinglePauliIdx _ _
  have hnl : ∀ a : PauliIdx, IsNonLocalPauli (σ a) ↔ IsNonLocalPauli a := fun a => by
    rw [isNonLocalPauli_iff, isNonLocalPauli_iff]
    change a.2 ≠ 0 ∧ a.1 ≠ 0 ↔ a.1 ≠ 0 ∧ a.2 ≠ 0
    exact and_comm
  have hσ_eq : ∀ r c : Fin 3, σ.symm (jointNonLocal r c).1 = (jointNonLocal c r).1 := by
    intro r c
    rw [AddEquiv.symm_apply_eq]
    change (jointNonLocal r c).1 = ((jointNonLocal c r).1.2, (jointNonLocal c r).1.1)
    revert r c
    decide
  rw [cliffordActNonLocal_of_conj uSWAP hnl conj_uSWAP]
  have hsub : (⟨σ.symm (jointNonLocal i j).1,
      (hnl (σ.symm (jointNonLocal i j).1)).mp (by simpa using (jointNonLocal i j).2)⟩ :
      NonLocalPauli) = jointNonLocal j i := Subtype.ext (hσ_eq i j)
  rw [hsub]
  change (-1 : ℝ) ^ (0 : ZMod 2).val * y (jointNonLocal j i) = y (jointNonLocal j i)
  rw [ZMod.val_zero, pow_zero, one_mul]

private noncomputable def uZI : Matrix.unitaryGroup Qubit2Idx ℂ := uSI * uSI
private noncomputable def uXI : Matrix.unitaryGroup Qubit2Idx ℂ := uHI * uZI * uHI
private noncomputable def uIZ : Matrix.unitaryGroup Qubit2Idx ℂ := uIS * uIS
private noncomputable def uIX : Matrix.unitaryGroup Qubit2Idx ℂ := uIH * uIZ * uIH

private lemma uZI_mem : uZI ∈ localCliffordGroup :=
  mul_mem uSI_mem_localCliffordGroup uSI_mem_localCliffordGroup

private lemma uXI_mem : uXI ∈ localCliffordGroup :=
  mul_mem (mul_mem uHI_mem_localCliffordGroup uZI_mem) uHI_mem_localCliffordGroup

private lemma uIZ_mem : uIZ ∈ localCliffordGroup :=
  mul_mem uIS_mem_localCliffordGroup uIS_mem_localCliffordGroup

private lemma uIX_mem : uIX ∈ localCliffordGroup :=
  mul_mem (mul_mem uIH_mem_localCliffordGroup uIZ_mem) uIH_mem_localCliffordGroup

private lemma cliffordActNonLocal_uZI (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal uZI y (jointNonLocal i j) =
      (if i = 2 then 1 else -1) * y (jointNonLocal i j) := by
  rw [uZI, cliffordActNonLocal_mul uSI_mem_localCliffordGroup, cliffordActNonLocal_uSI,
    cliffordActNonLocal_uSI]
  fin_cases i <;> simp [sPerm3]

private lemma cliffordActNonLocal_uXI (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal uXI y (jointNonLocal i j) =
      (if i = 0 then 1 else -1) * y (jointNonLocal i j) := by
  rw [uXI, cliffordActNonLocal_mul (mul_mem uHI_mem_localCliffordGroup uZI_mem),
    cliffordActNonLocal_mul uHI_mem_localCliffordGroup, cliffordActNonLocal_uHI,
    cliffordActNonLocal_uZI, cliffordActNonLocal_uHI]
  fin_cases i <;> simp [hPerm3]

private lemma cliffordActNonLocal_uIZ (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal uIZ y (jointNonLocal i j) =
      (if j = 2 then 1 else -1) * y (jointNonLocal i j) := by
  rw [uIZ, cliffordActNonLocal_mul uIS_mem_localCliffordGroup, cliffordActNonLocal_uIS,
    cliffordActNonLocal_uIS]
  fin_cases j <;> simp [sPerm3]

private lemma cliffordActNonLocal_uIX (y : NonLocalVec) (i j : Fin 3) :
    cliffordActNonLocal uIX y (jointNonLocal i j) =
      (if j = 0 then 1 else -1) * y (jointNonLocal i j) := by
  rw [uIX, cliffordActNonLocal_mul (mul_mem uIH_mem_localCliffordGroup uIZ_mem),
    cliffordActNonLocal_mul uIH_mem_localCliffordGroup, cliffordActNonLocal_uIH,
    cliffordActNonLocal_uIZ, cliffordActNonLocal_uIH]
  fin_cases j <;> simp [hPerm3]

private lemma cliffordActNonLocal_mem_orbit {y v : NonLocalVec}
    (hv : v ∈ {w | ∃ g ∈ localCliffordGroup, w = cliffordActNonLocal g y})
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) :
    cliffordActNonLocal g v ∈ {w | ∃ g ∈ localCliffordGroup, w = cliffordActNonLocal g y} := by
  obtain ⟨g0, hg0, rfl⟩ := hv
  exact ⟨g * g0, mul_mem hg hg0, (cliffordActNonLocal_mul hg g0 y).symm⟩

private lemma orbit_step_zmod2 {y : NonLocalVec} (f : ZMod 2 → NonLocalVec)
    (h0 : f 0 ∈ {w | ∃ g ∈ localCliffordGroup, w = cliffordActNonLocal g y})
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup)
    (hstep : cliffordActNonLocal g (f 0) = f 1) (c : ZMod 2) :
    f c ∈ {w | ∃ g ∈ localCliffordGroup, w = cliffordActNonLocal g y} := by
  rcases zmod2_cases c with rfl | rfl
  · exact h0
  · exact hstep ▸ cliffordActNonLocal_mem_orbit h0 hg

private noncomputable def vT1 (c : ZMod 2 × ZMod 2 × ZMod 2) : NonLocalVec :=
  merminVertex (merminVertexParamEquiv.symm (Sum.inl 0, c))

private lemma vT1_jointNonLocal (c1 c2 c3 : ZMod 2) (i j : Fin 3) :
    vT1 (c1, c2, c3) (jointNonLocal i j) =
      if i = 0 then (-1 : ℝ) ^ (if j = 0 then c1 else if j = 1 then c2 else c3).val else 0 := by
  rw [vT1, merminVertex_apply, merminVertexParamEquiv_symm_inl_Ω, merminVertexParamEquiv_symm_inl_γ]
  have hmem : ∀ r c : Fin 3, ((jointNonLocal r c).1 ∈ t1BarCncOf 0 ↔ r = 0) := by decide
  have hγ : ∀ c1 c2 c3 : ZMod 2, ∀ j : Fin 3,
      mkT1BarGamma 0 (c1, c2, c3) (jointNonLocal 0 j).1 =
        if j = 0 then c1 else if j = 1 then c2 else c3 := by decide
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left ((hmem 0 j).mpr rfl), ite_eq_left rfl, hγ c1 c2 c3 j]
  · rw [ite_eq_right ((hmem i j).not.mpr hi), ite_eq_right hi]

private lemma vT1_zero : vT1 (0, 0, 0) = repT1BarVertex := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  rw [nonLocalPauliEquiv_symm_eq, vT1_jointNonLocal, repT1BarVertex_def,
    mkNonLocalVec_jointNonLocal]
  fin_cases i <;> fin_cases j <;> simp [ZMod.val_zero]

private lemma vT1_mem_orbit (c : ZMod 2 × ZMod 2 × ZMod 2) :
    vT1 c ∈ {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g repT1BarVertex} := by
  rcases c with ⟨c1, c2, c3⟩
  have hflip1 : ∀ x1 x2 x3 : ZMod 2,
      cliffordActNonLocal (uZI * uIX) (vT1 (x1, x2, x3)) = vT1 (x1 + 1, x2, x3) := by
    intro x1 x2 x3; ext a; obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    rw [nonLocalPauliEquiv_symm_eq, cliffordActNonLocal_mul uZI_mem, cliffordActNonLocal_uZI,
      cliffordActNonLocal_uIX, vT1_jointNonLocal, vT1_jointNonLocal]
    fin_cases i <;> fin_cases j <;>
      simp [neg_one_pow_real_zmod2_add, ZMod.val_one 2]
  have hflip2 : ∀ x1 x2 x3 : ZMod 2,
      cliffordActNonLocal (uZI * (uIX * uIZ)) (vT1 (x1, x2, x3)) = vT1 (x1, x2 + 1, x3) := by
    intro x1 x2 x3; ext a; obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    rw [nonLocalPauliEquiv_symm_eq, cliffordActNonLocal_mul uZI_mem, cliffordActNonLocal_uZI,
      cliffordActNonLocal_mul uIX_mem, cliffordActNonLocal_uIX, cliffordActNonLocal_uIZ,
      vT1_jointNonLocal, vT1_jointNonLocal]
    fin_cases i <;> fin_cases j <;>
      simp [neg_one_pow_real_zmod2_add, ZMod.val_one 2]
  have hflip3 : ∀ x1 x2 x3 : ZMod 2,
      cliffordActNonLocal (uZI * uIZ) (vT1 (x1, x2, x3)) = vT1 (x1, x2, x3 + 1) := by
    intro x1 x2 x3; ext a; obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    rw [nonLocalPauliEquiv_symm_eq, cliffordActNonLocal_mul uZI_mem, cliffordActNonLocal_uZI,
      cliffordActNonLocal_uIZ, vT1_jointNonLocal, vT1_jointNonLocal]
    fin_cases i <;> fin_cases j <;>
      simp [neg_one_pow_real_zmod2_add, ZMod.val_one 2]
  have h0_orb : vT1 (0, 0, 0) ∈
      {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g repT1BarVertex} :=
    vT1_zero ▸ ⟨1, one_mem _, (cliffordActNonLocal_one _).symm⟩
  have h1 := orbit_step_zmod2 (fun x => vT1 (x, 0, 0)) h0_orb (mul_mem uZI_mem uIX_mem)
    (by simpa using hflip1 0 0 0) c1
  have h2 := orbit_step_zmod2 (fun x => vT1 (c1, x, 0)) h1
    (mul_mem uZI_mem (mul_mem uIX_mem uIZ_mem)) (by simpa using hflip2 c1 0 0) c2
  exact orbit_step_zmod2 (fun x => vT1 (c1, c2, x)) h2 (mul_mem uZI_mem uIZ_mem)
    (by simpa using hflip3 c1 c2 0) c3

private noncomputable def t1TransIdx : Fin 6 → Matrix.unitaryGroup Qubit2Idx ℂ
  | 0 => 1
  | 1 => uSI
  | 2 => uHI
  | 3 => uSWAP
  | 4 => uSWAP * uSI
  | 5 => uSWAP * uHI

private lemma t1TransIdx_mem (k : Fin 6) : t1TransIdx k ∈ localCliffordGroup := by
  fin_cases k
  · exact one_mem _
  · exact uSI_mem_localCliffordGroup
  · exact uHI_mem_localCliffordGroup
  · exact uSWAP_mem_localCliffordGroup
  · exact mul_mem uSWAP_mem_localCliffordGroup uSI_mem_localCliffordGroup
  · exact mul_mem uSWAP_mem_localCliffordGroup uHI_mem_localCliffordGroup

private lemma t1TransIdx_support {k : Fin 6} {v : NonLocalVec}
    (hv : ∀ a : NonLocalPauli, a.1 ∉ t1BarCncOf 0 → v a = 0)
    {a : NonLocalPauli} (ha : a.1 ∉ t1BarCncOf k) :
    cliffordActNonLocal (t1TransIdx k) v a = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  rw [nonLocalPauliEquiv_symm_eq] at ha ⊢
  have h0 : ∀ r c : Fin 3, r ≠ 0 → (jointNonLocal r c).1 ∉ t1BarCncOf 0 := by decide
  fin_cases k
  · change cliffordActNonLocal 1 v (jointNonLocal i j) = 0
    rw [cliffordActNonLocal_one]; exact hv _ ha
  · change cliffordActNonLocal uSI v (jointNonLocal i j) = 0
    rw [cliffordActNonLocal_uSI]
    have h1 : ∀ r c : Fin 3, (jointNonLocal r c).1 ∉ t1BarCncOf 1 → sPerm3 r ≠ 0 := by decide
    rw [hv _ (h0 _ _ (h1 i j ha)), mul_zero]
  · change cliffordActNonLocal uHI v (jointNonLocal i j) = 0
    rw [cliffordActNonLocal_uHI]
    have h2 : ∀ r c : Fin 3, (jointNonLocal r c).1 ∉ t1BarCncOf 2 → hPerm3 r ≠ 0 := by decide
    rw [hv _ (h0 _ _ (h2 i j ha)), mul_zero]
  · change cliffordActNonLocal uSWAP v (jointNonLocal i j) = 0
    rw [cliffordActNonLocal_uSWAP]
    have h3 : ∀ r c : Fin 3, (jointNonLocal r c).1 ∉ t1BarCncOf 3 → c ≠ 0 := by decide
    exact hv _ (h0 _ _ (h3 i j ha))
  · change cliffordActNonLocal (uSWAP * uSI) v (jointNonLocal i j) = 0
    rw [cliffordActNonLocal_mul uSWAP_mem_localCliffordGroup, cliffordActNonLocal_uSWAP,
      cliffordActNonLocal_uSI]
    have h4 : ∀ r c : Fin 3, (jointNonLocal r c).1 ∉ t1BarCncOf 4 → sPerm3 c ≠ 0 := by decide
    rw [hv _ (h0 _ _ (h4 i j ha)), mul_zero]
  · change cliffordActNonLocal (uSWAP * uHI) v (jointNonLocal i j) = 0
    rw [cliffordActNonLocal_mul uSWAP_mem_localCliffordGroup, cliffordActNonLocal_uSWAP,
      cliffordActNonLocal_uHI]
    have h5 : ∀ r c : Fin 3, (jointNonLocal r c).1 ∉ t1BarCncOf 5 → hPerm3 c ≠ 0 := by decide
    rw [hv _ (h0 _ _ (h5 i j ha)), mul_zero]

private noncomputable def t1FiberFinset (k : Fin 6) : Finset NonLocalVec := by
  classical
  exact Finset.univ.image
    (fun c : ZMod 2 × ZMod 2 × ZMod 2 => merminVertex (merminVertexParamEquiv.symm (Sum.inl k, c)))

private lemma eq_t1BarCncOf_of_support {p : MerminVertexParam} (hp : p.Ω ∈ t1BarCncFinset)
    (k : Fin 6) (hsupp : ∀ a : NonLocalPauli, a.1 ∉ t1BarCncOf k → merminVertex p a = 0) :
    p.Ω = t1BarCncOf k := by
  obtain ⟨k', hk'⟩ := (mem_t1BarCncFinset_iff_exists p.Ω).mp hp
  by_contra hne
  have hdiff : ∀ a b : Fin 6, a ≠ b →
      ∃ r c : Fin 3, (jointNonLocal r c).1 ∈ t1BarCncOf a ∧
        (jointNonLocal r c).1 ∉ t1BarCncOf b := by decide
  obtain ⟨r, c, hr1, hr2⟩ := hdiff k' k (fun heq => hne (hk'.symm.trans (heq ▸ rfl)))
  have hval : merminVertex p (jointNonLocal r c) = 0 := hsupp (jointNonLocal r c) hr2
  rw [merminVertex_apply, ite_eq_left (hk'.symm ▸ hr1)] at hval
  rcases zmod2_cases (p.γ (jointNonLocal r c).1) with hg | hg <;> simp [hg] at hval

private lemma mem_t1FiberFinset_iff (k : Fin 6) (v : NonLocalVec) :
    v ∈ t1FiberFinset k ↔
      v ∈ merminT1VertexFinset ∧ ∀ a : NonLocalPauli, a.1 ∉ t1BarCncOf k → v a = 0 := by
  classical
  rw [t1FiberFinset, Finset.mem_image, mem_merminT1VertexFinset_iff]
  constructor
  · rintro ⟨c, _, rfl⟩
    refine ⟨⟨merminVertexParamEquiv.symm (Sum.inl k, c),
      (mem_t1BarCncFinset_iff_exists _).mpr
        ⟨k, (merminVertexParamEquiv_symm_inl_Ω k c).symm⟩, rfl⟩, fun a ha => ?_⟩
    rw [merminVertex_apply, merminVertexParamEquiv_symm_inl_Ω, ite_eq_right ha]
  · rintro ⟨⟨p, hp1, rfl⟩, hsupp⟩
    have hpΩ : p.Ω = t1BarCncOf k := eq_t1BarCncOf_of_support hp1 k hsupp
    have heq := merminVertexParamEquiv.symm_apply_apply p
    rcases hm : merminVertexParamEquiv p with ⟨k' | q, c⟩
    · rw [hm] at heq
      have hk' : t1BarCncOf k' = p.Ω :=
        (merminVertexParamEquiv_symm_inl_Ω k' c).symm.trans (congrArg MerminVertexParam.Ω heq)
      have hk'_eq : k' = k := t1BarCncOf_injective (hk'.trans hpΩ)
      subst hk'_eq
      exact ⟨c, Finset.mem_univ _, congrArg merminVertex heq⟩
    · exfalso
      rw [hm] at heq
      have hq : t2BarCncOf q.1 q.2 = p.Ω :=
        (merminVertexParamEquiv_symm_inr_Ω q c).symm.trans (congrArg MerminVertexParam.Ω heq)
      exact Finset.disjoint_right.mp disjoint_t1BarCncFinset_t2BarCncFinset
        ((mem_t2BarCncFinset_iff_exists _).mpr ⟨q.1, q.2, hq⟩) hp1

private lemma card_t1FiberFinset (k : Fin 6) : (t1FiberFinset k).card = 8 := by
  classical
  let f : ZMod 2 × ZMod 2 × ZMod 2 → NonLocalVec :=
    fun c => merminVertex (merminVertexParamEquiv.symm (Sum.inl k, c))
  have hinj : Function.Injective f := fun c1 c2 h =>
    (Prod.mk.inj (merminVertexParamEquiv.symm.injective (merminVertex_injective h))).2
  rw [t1FiberFinset, Finset.card_image_of_injective _ hinj]
  decide

/-- The $G$-orbit of `repT1BarVertex` equals `merminT1VertexFinset` (all $48$ $\bar T_1$
vertices). -/
theorem merminT1VertexFinset_eq_orbit :
    {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g repT1BarVertex} =
      (merminT1VertexFinset : Set NonLocalVec) := by
  classical
  ext v
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (cliffordActNonLocal_mem_merminT1VertexFinset_iff hg repT1BarVertex).mpr
      repT1BarVertex_mem_merminT1VertexFinset
  · intro hv
    obtain ⟨p, hp1, rfl⟩ := (mem_merminT1VertexFinset_iff v).mp hv
    obtain ⟨k, hk⟩ := (mem_t1BarCncFinset_iff_exists p.Ω).mp hp1
    have hp_mem : merminVertex p ∈ t1FiberFinset k :=
      (mem_t1FiberFinset_iff k _).mpr ⟨(mem_merminT1VertexFinset_iff _).mpr ⟨p, hp1, rfl⟩,
        fun a ha => by rw [merminVertex_apply, ite_eq_right (hk ▸ ha)]⟩
    have himg_sub :
        (t1FiberFinset 0).image (cliffordActNonLocal (t1TransIdx k)) ⊆ t1FiberFinset k := by
      intro w hw
      obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hw0_mem, hw0_supp⟩ := (mem_t1FiberFinset_iff 0 w0).mp hw0
      exact (mem_t1FiberFinset_iff k _).mpr
        ⟨(cliffordActNonLocal_mem_merminT1VertexFinset_iff (t1TransIdx_mem k) w0).mpr hw0_mem,
          fun a ha => t1TransIdx_support hw0_supp ha⟩
    have himg_inj :
        Set.InjOn (cliffordActNonLocal (t1TransIdx k)) (t1FiberFinset 0 : Set NonLocalVec) :=
      fun x _ y _ h => by
        have hx := congrArg (cliffordActNonLocal (t1TransIdx k)⁻¹) h
        rwa [cliffordActNonLocal_inv_apply (t1TransIdx_mem k),
          cliffordActNonLocal_inv_apply (t1TransIdx_mem k)] at hx
    have himg_eq :
        (t1FiberFinset 0).image (cliffordActNonLocal (t1TransIdx k)) = t1FiberFinset k := by
      refine Finset.eq_of_subset_of_card_le himg_sub ?_
      rw [Finset.card_image_of_injOn himg_inj, card_t1FiberFinset 0, card_t1FiberFinset k]
    rw [← himg_eq, Finset.mem_image] at hp_mem
    obtain ⟨w0, hw0, hweq⟩ := hp_mem
    rw [t1FiberFinset, Finset.mem_image] at hw0
    obtain ⟨c, _, rfl⟩ := hw0
    rw [← hweq]
    exact cliffordActNonLocal_mem_orbit (vT1_mem_orbit c) (t1TransIdx_mem k)

private noncomputable def vT2 (c : ZMod 2 × ZMod 2 × ZMod 2) : NonLocalVec :=
  merminVertex (merminVertexParamEquiv.symm (Sum.inr (2, 2), c))

private lemma vT2_jointNonLocal (c1 c2 c3 : ZMod 2) (i j : Fin 3) :
    vT2 (c1, c2, c3) (jointNonLocal i j) =
      if (i = 2 ∧ j = 2) then (-1 : ℝ) ^ c1.val
      else if (i = 0 ∧ j = 0) then (-1 : ℝ) ^ c2.val
      else if (i = 0 ∧ j = 1) then (-1 : ℝ) ^ c3.val
      else if (i = 1 ∧ j = 0) then (-1 : ℝ) ^ (c1 + c3).val
      else if (i = 1 ∧ j = 1) then (-1 : ℝ) ^ (c1 + c2 + 1).val
      else 0 := by
  rw [vT2, merminVertex_apply, merminVertexParamEquiv_symm_inr_Ω, merminVertexParamEquiv_symm_inr_γ]
  have hmem : ∀ r c : Fin 3,
      ((jointNonLocal r c).1 ∈ t2BarCncOf 2 2 ↔
        (r = 2 ∧ c = 2) ∨ (r = 0 ∧ c = 0) ∨ (r = 0 ∧ c = 1) ∨
        (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 1)) := by decide
  have hγ22 : ∀ x1 x2 x3 : ZMod 2,
      mkT2BarGamma 2 2 (x1, x2, x3) (jointNonLocal 2 2).1 = x1 := by decide
  have hγ00 : ∀ x1 x2 x3 : ZMod 2,
      mkT2BarGamma 2 2 (x1, x2, x3) (jointNonLocal 0 0).1 = x2 := by decide
  have hγ01 : ∀ x1 x2 x3 : ZMod 2,
      mkT2BarGamma 2 2 (x1, x2, x3) (jointNonLocal 0 1).1 = x3 := by decide
  have hγ10 : ∀ x1 x2 x3 : ZMod 2,
      mkT2BarGamma 2 2 (x1, x2, x3) (jointNonLocal 1 0).1 = x1 + x3 := by decide
  have hγ11 : ∀ x1 x2 x3 : ZMod 2,
      mkT2BarGamma 2 2 (x1, x2, x3) (jointNonLocal 1 1).1 = x1 + x2 + 1 := by decide
  fin_cases i <;> fin_cases j <;> simp [hmem, hγ22, hγ00, hγ01, hγ10, hγ11]

private lemma vT2_zero : vT2 (0, 0, 0) = canonV := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  rw [nonLocalPauliEquiv_symm_eq, vT2_jointNonLocal, canonV_def, mkNonLocalVec_jointNonLocal]
  fin_cases i <;> fin_cases j <;> simp [ZMod.val_zero, ZMod.val_one 2]

private lemma vT2_mem_orbit (c : ZMod 2 × ZMod 2 × ZMod 2) :
    vT2 c ∈ {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g canonV} := by
  rcases c with ⟨c1, c2, c3⟩
  have hflip1 : ∀ x1 x2 x3 : ZMod 2,
      cliffordActNonLocal uXI (vT2 (x1, x2, x3)) = vT2 (x1 + 1, x2, x3) := by
    intro x1 x2 x3; ext a; obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    rw [nonLocalPauliEquiv_symm_eq, cliffordActNonLocal_uXI, vT2_jointNonLocal, vT2_jointNonLocal]
    fin_cases i <;> fin_cases j <;>
      simp [neg_one_pow_real_zmod2_add, ZMod.val_one 2]
  have hflip2 : ∀ x1 x2 x3 : ZMod 2,
      cliffordActNonLocal (uXI * (uIX * uZI)) (vT2 (x1, x2, x3)) = vT2 (x1, x2 + 1, x3) := by
    intro x1 x2 x3; ext a; obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    rw [nonLocalPauliEquiv_symm_eq, cliffordActNonLocal_mul uXI_mem, cliffordActNonLocal_uXI,
      cliffordActNonLocal_mul uIX_mem, cliffordActNonLocal_uIX, cliffordActNonLocal_uZI,
      vT2_jointNonLocal, vT2_jointNonLocal]
    fin_cases i <;> fin_cases j <;>
      simp [neg_one_pow_real_zmod2_add, ZMod.val_one 2]
  have hflip3 : ∀ x1 x2 x3 : ZMod 2,
      cliffordActNonLocal (uXI * uIX) (vT2 (x1, x2, x3)) = vT2 (x1, x2, x3 + 1) := by
    intro x1 x2 x3; ext a; obtain ⟨⟨i, j⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
    rw [nonLocalPauliEquiv_symm_eq, cliffordActNonLocal_mul uXI_mem, cliffordActNonLocal_uXI,
      cliffordActNonLocal_uIX, vT2_jointNonLocal, vT2_jointNonLocal]
    fin_cases i <;> fin_cases j <;>
      simp [neg_one_pow_real_zmod2_add, ZMod.val_one 2]
  have h0_orb : vT2 (0, 0, 0) ∈
      {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g canonV} :=
    vT2_zero ▸ ⟨1, one_mem _, (cliffordActNonLocal_one _).symm⟩
  have h1 := orbit_step_zmod2 (fun x => vT2 (x, 0, 0)) h0_orb uXI_mem
    (by simpa using hflip1 0 0 0) c1
  have h2 := orbit_step_zmod2 (fun x => vT2 (c1, x, 0)) h1
    (mul_mem uXI_mem (mul_mem uIX_mem uZI_mem)) (by simpa using hflip2 c1 0 0) c2
  exact orbit_step_zmod2 (fun x => vT2 (c1, c2, x)) h2 (mul_mem uXI_mem uIX_mem)
    (by simpa using hflip3 c1 c2 0) c3

private noncomputable def t2TransA : Fin 3 → Matrix.unitaryGroup Qubit2Idx ℂ
  | 0 => uHI
  | 1 => uSI * uHI
  | 2 => 1

private noncomputable def t2TransB : Fin 3 → Matrix.unitaryGroup Qubit2Idx ℂ
  | 0 => uIH
  | 1 => uIS * uIH
  | 2 => 1

private noncomputable def t2Trans (i j : Fin 3) : Matrix.unitaryGroup Qubit2Idx ℂ :=
  t2TransA i * t2TransB j

private lemma t2TransA_mem (i : Fin 3) : t2TransA i ∈ localCliffordGroup := by
  fin_cases i
  · exact uHI_mem_localCliffordGroup
  · exact mul_mem uSI_mem_localCliffordGroup uHI_mem_localCliffordGroup
  · exact one_mem _

private lemma t2TransB_mem (j : Fin 3) : t2TransB j ∈ localCliffordGroup := by
  fin_cases j
  · exact uIH_mem_localCliffordGroup
  · exact mul_mem uIS_mem_localCliffordGroup uIH_mem_localCliffordGroup
  · exact one_mem _

private lemma t2Trans_mem (i j : Fin 3) : t2Trans i j ∈ localCliffordGroup :=
  mul_mem (t2TransA_mem i) (t2TransB_mem j)

private def t2PermA : Fin 3 → Fin 3 → Fin 3
  | 0 => hPerm3
  | 1 => fun r => hPerm3 (sPerm3 r)
  | 2 => id

private def t2PermB : Fin 3 → Fin 3 → Fin 3
  | 0 => hPerm3
  | 1 => fun c => hPerm3 (sPerm3 c)
  | 2 => id

private lemma cliffordActNonLocal_t2TransA (i : Fin 3) (y : NonLocalVec) (r c : Fin 3) :
    ∃ s : ℝ, cliffordActNonLocal (t2TransA i) y (jointNonLocal r c) =
      s * y (jointNonLocal (t2PermA i r) c) := by
  fin_cases i
  · exact ⟨_, cliffordActNonLocal_uHI y r c⟩
  · change ∃ s : ℝ, cliffordActNonLocal (uSI * uHI) y (jointNonLocal r c) = _
    rw [cliffordActNonLocal_mul uSI_mem_localCliffordGroup, cliffordActNonLocal_uSI,
      cliffordActNonLocal_uHI, ← mul_assoc]
    exact ⟨_, rfl⟩
  · change ∃ s : ℝ, cliffordActNonLocal 1 y (jointNonLocal r c) = _
    rw [cliffordActNonLocal_one]
    exact ⟨1, (one_mul _).symm⟩

private lemma cliffordActNonLocal_t2TransB (j : Fin 3) (y : NonLocalVec) (r c : Fin 3) :
    ∃ s : ℝ, cliffordActNonLocal (t2TransB j) y (jointNonLocal r c) =
      s * y (jointNonLocal r (t2PermB j c)) := by
  fin_cases j
  · exact ⟨_, cliffordActNonLocal_uIH y r c⟩
  · change ∃ s : ℝ, cliffordActNonLocal (uIS * uIH) y (jointNonLocal r c) = _
    rw [cliffordActNonLocal_mul uIS_mem_localCliffordGroup, cliffordActNonLocal_uIS,
      cliffordActNonLocal_uIH, ← mul_assoc]
    exact ⟨_, rfl⟩
  · change ∃ s : ℝ, cliffordActNonLocal 1 y (jointNonLocal r c) = _
    rw [cliffordActNonLocal_one]
    exact ⟨1, (one_mul _).symm⟩

private lemma t2Trans_support {i j : Fin 3} {v : NonLocalVec}
    (hv : ∀ a : NonLocalPauli, a.1 ∉ t2BarCncOf 2 2 → v a = 0)
    {a : NonLocalPauli} (ha : a.1 ∉ t2BarCncOf i j) :
    cliffordActNonLocal (t2Trans i j) v a = 0 := by
  obtain ⟨⟨r, c⟩, rfl⟩ := nonLocalPauliEquiv.symm.surjective a
  rw [nonLocalPauliEquiv_symm_eq] at ha ⊢
  rw [t2Trans, cliffordActNonLocal_mul (t2TransA_mem i)]
  obtain ⟨s1, hs1⟩ := cliffordActNonLocal_t2TransA i (cliffordActNonLocal (t2TransB j) v) r c
  obtain ⟨s2, hs2⟩ := cliffordActNonLocal_t2TransB j v (t2PermA i r) c
  rw [hs1, hs2]
  have hmap : ∀ i' j' r' c' : Fin 3,
      (jointNonLocal r' c').1 ∉ t2BarCncOf i' j' →
      (jointNonLocal (t2PermA i' r') (t2PermB j' c')).1 ∉ t2BarCncOf 2 2 := by decide
  rw [hv _ (hmap i j r c ha), mul_zero, mul_zero]

private noncomputable def t2FiberFinset (i j : Fin 3) : Finset NonLocalVec := by
  classical
  exact Finset.univ.image (fun c : ZMod 2 × ZMod 2 × ZMod 2 =>
    merminVertex (merminVertexParamEquiv.symm (Sum.inr (i, j), c)))

private lemma eq_t2BarCncOf_of_support {p : MerminVertexParam} (hp : p.Ω ∈ t2BarCncFinset)
    (i j : Fin 3) (hsupp : ∀ a : NonLocalPauli, a.1 ∉ t2BarCncOf i j → merminVertex p a = 0) :
    p.Ω = t2BarCncOf i j := by
  have hp_cnc := isNonLocalCncSet_of_mem_maxNonLocalCncFinset p.hΩ
  have hp_card : p.Ω.card = 6 := card_eq_six_of_mem_t2BarCncFinset hp
  have hij_cnc := isNonLocalCncSet_t2BarCncOf i j
  have h0_ij : (0 : PauliIdx) ∈ t2BarCncOf i j :=
    ((isCncSet_iff _).mp ((isNonLocalCncSet_iff _).mp hij_cnc).1).1
  by_contra hne
  have hnot_sub : ¬ p.Ω ⊆ t2BarCncOf i j := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [card_t2BarCncOf, hp_card]))
  obtain ⟨x, hxΩ, hx_not⟩ := Finset.not_subset.mp hnot_sub
  have hx0 : x ≠ 0 := fun h => hx_not (h ▸ h0_ij)
  have hx_nl : IsNonLocalPauli x := ((isNonLocalCncSet_iff _).mp hp_cnc).2 x hxΩ hx0
  have hval : merminVertex p ⟨x, hx_nl⟩ = 0 := hsupp ⟨x, hx_nl⟩ hx_not
  rw [merminVertex_apply, ite_eq_left hxΩ] at hval
  rcases zmod2_cases (p.γ x) with hg | hg <;> simp [hg] at hval

private lemma mem_t2FiberFinset_iff (i j : Fin 3) (v : NonLocalVec) :
    v ∈ t2FiberFinset i j ↔
      v ∈ merminT2VertexFinset ∧ ∀ a : NonLocalPauli, a.1 ∉ t2BarCncOf i j → v a = 0 := by
  classical
  rw [t2FiberFinset, Finset.mem_image, mem_merminT2VertexFinset_iff]
  constructor
  · rintro ⟨c, _, rfl⟩
    refine ⟨⟨merminVertexParamEquiv.symm (Sum.inr (i, j), c),
      (mem_t2BarCncFinset_iff_exists _).mpr
        ⟨i, j, (merminVertexParamEquiv_symm_inr_Ω (i, j) c).symm⟩, rfl⟩, fun a ha => ?_⟩
    rw [merminVertex_apply, merminVertexParamEquiv_symm_inr_Ω, ite_eq_right ha]
  · rintro ⟨⟨p, hp2, rfl⟩, hsupp⟩
    have hpΩ : p.Ω = t2BarCncOf i j := eq_t2BarCncOf_of_support hp2 i j hsupp
    have heq := merminVertexParamEquiv.symm_apply_apply p
    rcases hm : merminVertexParamEquiv p with ⟨k' | q, c⟩
    · exfalso
      rw [hm] at heq
      have hk' : t1BarCncOf k' = p.Ω :=
        (merminVertexParamEquiv_symm_inl_Ω k' c).symm.trans (congrArg MerminVertexParam.Ω heq)
      exact Finset.disjoint_left.mp disjoint_t1BarCncFinset_t2BarCncFinset
        ((mem_t1BarCncFinset_iff_exists _).mpr ⟨k', hk'⟩) hp2
    · rw [hm] at heq
      have hq : t2BarCncOf q.1 q.2 = p.Ω :=
        (merminVertexParamEquiv_symm_inr_Ω q c).symm.trans (congrArg MerminVertexParam.Ω heq)
      have hq_eq : q = (i, j) := t2BarCncOf_injective (hq.trans hpΩ)
      subst hq_eq
      exact ⟨c, Finset.mem_univ _, congrArg merminVertex heq⟩

private lemma card_t2FiberFinset (i j : Fin 3) : (t2FiberFinset i j).card = 8 := by
  classical
  let f : ZMod 2 × ZMod 2 × ZMod 2 → NonLocalVec :=
    fun c => merminVertex (merminVertexParamEquiv.symm (Sum.inr (i, j), c))
  have hinj : Function.Injective f := fun c1 c2 h =>
    (Prod.mk.inj (merminVertexParamEquiv.symm.injective (merminVertex_injective h))).2
  rw [t2FiberFinset, Finset.card_image_of_injective _ hinj]
  decide

/-- The $G$-orbit of `canonV` equals `merminT2VertexFinset` (all $72$ $\bar T_2$ vertices). -/
theorem merminT2VertexFinset_eq_orbit :
    {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g canonV} =
      (merminT2VertexFinset : Set NonLocalVec) := by
  classical
  ext v
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (cliffordActNonLocal_mem_merminT2VertexFinset_iff hg canonV).mpr
      canonV_mem_merminT2VertexFinset
  · intro hv
    obtain ⟨p, hp2, rfl⟩ := (mem_merminT2VertexFinset_iff v).mp hv
    obtain ⟨i, j, hij⟩ := (mem_t2BarCncFinset_iff_exists p.Ω).mp hp2
    have hp_mem : merminVertex p ∈ t2FiberFinset i j :=
      (mem_t2FiberFinset_iff i j _).mpr ⟨(mem_merminT2VertexFinset_iff _).mpr ⟨p, hp2, rfl⟩,
        fun a ha => by rw [merminVertex_apply, ite_eq_right (hij ▸ ha)]⟩
    have himg_sub : (t2FiberFinset 2 2).image (cliffordActNonLocal (t2Trans i j)) ⊆
        t2FiberFinset i j := by
      intro w hw
      obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hw0_mem, hw0_supp⟩ := (mem_t2FiberFinset_iff 2 2 w0).mp hw0
      exact (mem_t2FiberFinset_iff i j _).mpr
        ⟨(cliffordActNonLocal_mem_merminT2VertexFinset_iff (t2Trans_mem i j) w0).mpr hw0_mem,
          fun a ha => t2Trans_support hw0_supp ha⟩
    have himg_inj :
        Set.InjOn (cliffordActNonLocal (t2Trans i j)) (t2FiberFinset 2 2 : Set NonLocalVec) :=
      fun x _ y _ h => by
        have hx := congrArg (cliffordActNonLocal (t2Trans i j)⁻¹) h
        rwa [cliffordActNonLocal_inv_apply (t2Trans_mem i j),
          cliffordActNonLocal_inv_apply (t2Trans_mem i j)] at hx
    have himg_eq :
        (t2FiberFinset 2 2).image (cliffordActNonLocal (t2Trans i j)) = t2FiberFinset i j := by
      refine Finset.eq_of_subset_of_card_le himg_sub ?_
      rw [Finset.card_image_of_injOn himg_inj, card_t2FiberFinset 2 2, card_t2FiberFinset i j]
    rw [← himg_eq, Finset.mem_image] at hp_mem
    obtain ⟨w0, hw0, hweq⟩ := hp_mem
    rw [t2FiberFinset, Finset.mem_image] at hw0
    obtain ⟨c, _, rfl⟩ := hw0
    rw [← hweq]
    exact cliffordActNonLocal_mem_orbit (vT2_mem_orbit c) (t2Trans_mem i j)

/-- The $\bar T_1$ and $\bar T_2$ $G$-orbits are disjoint. -/
theorem disjoint_mermin_orbits :
    Disjoint
      {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g repT1BarVertex}
      {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g canonV} := by
  rw [merminT1VertexFinset_eq_orbit, merminT2VertexFinset_eq_orbit, Finset.disjoint_coe]
  exact disjoint_merminT1VertexFinset_merminT2VertexFinset

/-- `merminVertexFinset` is the union of the two disjoint $G$-orbits of `repT1BarVertex` and
`canonV`. -/
theorem merminVertexFinset_eq_two_orbits :
    (merminVertexFinset : Set NonLocalVec) =
      {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g repT1BarVertex} ∪
      {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g canonV} := by
  rw [merminT1VertexFinset_eq_orbit, merminT2VertexFinset_eq_orbit, ← Finset.coe_union,
    ← merminVertexFinset_eq_union]

/-- The extreme points of $\mathrm{MP}$ decompose into the two $G$-orbits of `repT1BarVertex`
($48$ vertices) and `canonV` ($72$ vertices). -/
theorem merminPolytopeSet_extremePoints_eq_two_orbits :
    merminPolytopeSet.extremePoints ℝ =
      {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g repT1BarVertex} ∪
      {v | ∃ g ∈ localCliffordGroup, v = cliffordActNonLocal g canonV} :=
  merminPolytopeSet_extremePoints.trans merminVertexFinset_eq_two_orbits

/-- Exact cardinality split $48 + 72 = 120$ for the two disjoint $G$-orbits of Mermin vertices. -/
theorem card_merminT1VertexFinset_add_card_merminT2VertexFinset :
    merminT1VertexFinset.card + merminT2VertexFinset.card = 120 ∧
      merminT1VertexFinset.card = 48 ∧
      merminT2VertexFinset.card = 72 ∧
      merminVertexFinset.card = 120 :=
  ⟨by rw [card_merminT1VertexFinset, card_merminT2VertexFinset],
    card_merminT1VertexFinset, card_merminT2VertexFinset, card_merminVertexFinset⟩

end Papers.arxiv_2312_10734
