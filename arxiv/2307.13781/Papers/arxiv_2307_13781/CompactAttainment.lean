module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Das, Ankur Sinha, Sachin Jayaswal, "An
   Exact Algorithm for Optimization Problems with Inverse S-shaped Function", arXiv:2307.13781,
   https://arxiv.org/abs/2307.13781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2307_13781.CuttingPlane
public import Papers.arxiv_2307_13781.IOAAlgorithm

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Order.Compact

/-!
# Compact-Domain Minimizer Attainment for `Mod-S^c` and Its Reformulations

Establishes topological continuity and compact-domain minimizer attainment for the original
inverse S-shaped optimization problem, the bilevel inner-approximation relaxation, the
single-level KKT reformulation `Mod-S^c`, and the complementary-slackness linearized CMIP from
Arka Das, Ankur Sinha, and Sachin Jayaswal, *An Exact Algorithm for Optimization Problems with
Inverse S-shaped Function* (`arXiv:2307.13781`), under standard Lean axioms:

1. **Piecewise-linear inner-approximation continuity**: `innerApproxVal_continuousOn` proves that
   for any concave function `ψ` on `[e, K]` and any finite grid `S ⊆ [e, K]` containing `e` and
   `K`, the inner approximation `innerApproxVal ψ S` is continuous on `[e, K]`.
2. **Convexity-to-continuity helpers**: `convexOn_univ_continuous_prod2` and
   `convexOn_univ_continuous_prod3` derive global continuity of real-valued convex functions on
   finite-dimensional matrix-vector product spaces.
3. **Compactness of the original feasible set**: `InverseSProblem.isCompact_origFeasible_of_bound`
   and `InverseSProblem.isCompact_origFeasible_of_convex` show that boundedness together with
   continuous (or globally convex) constraints yields compactness of `P.origFeasible`.
4. **Minimizer attainment**: `InverseSProblem.exists_isOrigOptimal`,
   `InverseSProblem.exists_isBilevelOptimal_of_nonempty`, `InverseSProblem.exists_isBilevelOptimal`,
   `InverseSProblem.exists_isModSCOptimal_of_nonempty`, `InverseSProblem.exists_isModSCOptimal`,
   `InverseSProblem.exists_isModSCOptimal_of_convex`, and
   `InverseSProblem.exists_isModSCLinOptimal`.
-/

public section

namespace Papers.arxiv_2307_13781

open scoped Matrix

variable {ιI ιJ ιM ιN : Type*}

/-! ### 1. Continuity of the piecewise-linear inner approximation -/

section InnerApproxContinuity

private lemma exists_strict_adjacent_pair {e K z : ℝ} {S : Finset ℝ}
    (heK : e < K) (he : e ∈ S) (hK : K ∈ S) (hz : z ∈ Set.Icc e K) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (∀ q ∈ S, q ≤ a ∨ b ≤ q) ∧ z ∈ Set.Icc a b := by
  classical
  by_cases hzK : z < K
  · let SL := S.filter (· ≤ z)
    let SR := S.filter (z < ·)
    have hSL : SL.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, hz.1⟩⟩
    have hSR : SR.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨hK, hzK⟩⟩
    have ha_mem := Finset.mem_filter.mp (Finset.max'_mem SL hSL)
    have hb_mem := Finset.mem_filter.mp (Finset.min'_mem SR hSR)
    refine ⟨SL.max' hSL, ha_mem.1, SR.min' hSR, hb_mem.1,
      lt_of_le_of_lt ha_mem.2 hb_mem.2, fun q hq ↦ ?_, ⟨ha_mem.2, le_of_lt hb_mem.2⟩⟩
    rcases le_or_gt q z with hqz | hzq
    · exact Or.inl (Finset.le_max' SL q (Finset.mem_filter.mpr ⟨hq, hqz⟩))
    · exact Or.inr (Finset.min'_le SR q (Finset.mem_filter.mpr ⟨hq, hzq⟩))
  · have hzeq : z = K := le_antisymm hz.2 (not_lt.mp hzK)
    let SL := S.filter (· < K)
    have hSL : SL.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, heK⟩⟩
    have ha_mem := Finset.mem_filter.mp (Finset.max'_mem SL hSL)
    refine ⟨SL.max' hSL, ha_mem.1, K, hK, ha_mem.2, fun q hq ↦ ?_,
      ⟨hzeq ▸ le_of_lt ha_mem.2, hzeq ▸ le_rfl⟩⟩
    rcases lt_or_ge q K with hqK | hKq
    · exact Or.inl (Finset.le_max' SL q (Finset.mem_filter.mpr ⟨hq, hqK⟩))
    · exact Or.inr hKq

private lemma innerApproxVal_continuousOn_biUnion {ψ : ℝ → ℝ} {e K : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (hS : (S : Set ℝ) ⊆ Set.Icc e K)
    (s : Finset (ℝ × ℝ))
    (hs : ∀ p ∈ s, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ ∀ q ∈ S, q ≤ p.1 ∨ p.2 ≤ q) :
    IsClosed (⋃ p ∈ s, Set.Icc p.1 p.2) ∧
      ContinuousOn (innerApproxVal ψ S) (⋃ p ∈ s, Set.Icc p.1 p.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨isClosed_empty, continuousOn_empty _⟩
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self p s)
    have ih' := ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    have hunion : (⋃ r ∈ insert p s, Set.Icc r.1 r.2) =
        Set.Icc p.1 p.2 ∪ ⋃ r ∈ s, Set.Icc r.1 r.2 := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨r, rfl | hrs, hxr⟩
        · exact Or.inl hxr
        · exact Or.inr ⟨r, hrs, hxr⟩
      · rintro (hxp | ⟨r, hrs, hxr⟩)
        · exact ⟨p, Or.inl rfl, hxp⟩
        · exact ⟨r, Or.inr hrs, hxr⟩
    rw [hunion]
    have hp_cont : ContinuousOn (innerApproxVal ψ S) (Set.Icc p.1 p.2) := by
      have hlin : Continuous (fun z : ℝ ↦
          ((p.2 - z) / (p.2 - p.1)) * ψ p.1 + ((z - p.1) / (p.2 - p.1)) * ψ p.2) :=
        (((continuous_const.sub continuous_id).div_const _).mul continuous_const).add
          (((continuous_id.sub continuous_const).div_const _).mul continuous_const)
      exact hlin.continuousOn.congr fun z hz ↦
        innerApproxVal_eq_linear_interp hconc hS hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hz
    exact ⟨isClosed_Icc.union ih'.1,
      hp_cont.union_of_isClosed ih'.2 isClosed_Icc ih'.1⟩

/-- For any concave function `ψ` on `[e, K]` and finite grid `S ⊆ [e, K]` containing both
endpoints `e` and `K`, the piecewise-linear inner approximation `innerApproxVal ψ S` is
continuous on `[e, K]`. -/
theorem innerApproxVal_continuousOn {ψ : ℝ → ℝ} {e K : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (he : e ∈ S) (hK : K ∈ S)
    (hS : (S : Set ℝ) ⊆ Set.Icc e K) :
    ContinuousOn (innerApproxVal ψ S) (Set.Icc e K) := by
  classical
  have heK : e ≤ K := (hS he).2
  rcases eq_or_lt_of_le heK with rfl | hlt
  · rw [Set.Icc_self]
    exact continuousOn_singleton _ _
  · let pairs : Finset (ℝ × ℝ) :=
      (S ×ˢ S).filter (fun p ↦ p.1 < p.2 ∧ ∀ q ∈ S, q ≤ p.1 ∨ p.2 ≤ q)
    have hpairs : ∀ p ∈ pairs,
        p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ ∀ q ∈ S, q ≤ p.1 ∨ p.2 ≤ q := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt', hgap⟩
      rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
      exact ⟨hp1, hp2, hlt', hgap⟩
    have hcont := (innerApproxVal_continuousOn_biUnion hconc hS pairs hpairs).2
    refine hcont.mono fun z hz ↦ ?_
    obtain ⟨a, ha, b, hb, hab, hgap, hzab⟩ := exists_strict_adjacent_pair hlt he hK hz
    refine Set.mem_iUnion.mpr ⟨(a, b), Set.mem_iUnion.mpr ⟨?_, hzab⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab, hgap⟩

end InnerApproxContinuity

/-! ### 2. Convexity-to-continuity helpers on matrix-vector product spaces -/

section ConvexContinuity

/-- Every globally convex real-valued function on `Matrix ιI ιJ ℝ × (ιN → ℝ)` over finite index
types is continuous. -/
theorem convexOn_univ_continuous_prod2 [Finite ιI] [Finite ιJ] [Finite ιN]
    {h : Matrix ιI ιJ ℝ × (ιN → ℝ) → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    Continuous h := by
  have := Fintype.ofFinite ιI
  have := Fintype.ofFinite ιJ
  have := Fintype.ofFinite ιN
  open scoped Matrix.Norms.Elementwise in
  exact hh.locallyLipschitz.continuous

/-- Every globally convex real-valued function on `Matrix ιI ιJ ℝ × (ιN → ℝ) × (ιJ → ℝ)` over
finite index types is continuous. -/
theorem convexOn_univ_continuous_prod3 [Finite ιI] [Finite ιJ] [Finite ιN]
    {h : Matrix ιI ιJ ℝ × (ιN → ℝ) × (ιJ → ℝ) → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    Continuous h := by
  have := Fintype.ofFinite ιI
  have := Fintype.ofFinite ιJ
  have := Fintype.ofFinite ιN
  open scoped Matrix.Norms.Elementwise in
  exact hh.locallyLipschitz.continuous

end ConvexContinuity

/-! ### 3. Compactness of the original feasible set -/

section OriginalCompactness

private lemma continuous_intVecCast {ιN : Type*} :
    Continuous (intVecCast : (ιN → ℤ) → (ιN → ℝ)) := by
  have heq : (intVecCast : (ιN → ℤ) → (ιN → ℝ)) = fun y n ↦ (y n : ℝ) := by
    funext y
    exact intVecCast_def y
  rw [heq]
  refine continuous_pi fun n ↦ ?_
  have hcast : Continuous (fun k : ℤ ↦ (k : ℝ)) := continuous_of_discreteTopology
  exact hcast.comp (continuous_apply n)

private lemma continuousOn_finset_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} {t : Set α}
    (hf : ∀ b ∈ s, ContinuousOn (f b) t) :
    ContinuousOn (fun x ↦ ∑ b ∈ s, f b x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousOn_const
  | @insert b s hbs ih =>
    have heq : (fun x ↦ ∑ c ∈ insert b s, f c x) = fun x ↦ f b x + ∑ c ∈ s, f c x := by
      funext x
      exact Finset.sum_insert hbs
    rw [heq]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert b s hbs ih =>
    have heq : (fun x ↦ ∑ c ∈ insert b s, f c x) = fun x ↦ f b x + ∑ c ∈ s, f c x := by
      funext x
      exact Finset.sum_insert hbs
    rw [heq]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma phiCap_concaveOn_aux (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    ConcaveOn ℝ (Set.Icc (P.e j) (P.K j)) (P.phiCap j) := by
  have heq : P.phiCap j = concaveExt (P.φ j) (P.z₀ j) (P.dMinus j) := funext (P.phiCap_def j)
  rw [heq]
  exact hφ.concaveOn_concaveExt

private lemma phiCup_continuousOn_aux (P : InverseSProblem ιI ιJ ιM ιN) (j : ιJ)
    (hφ : IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    ContinuousOn (P.phiCup j) (Set.Icc (P.e j) (P.K j)) := by
  have heq : P.phiCup j = convexExt (P.φ j) (P.z₀ j) (P.dPlus j) := funext (P.phiCup_def j)
  rw [heq]
  exact hφ.continuousOn_convexExt

/-- If all constraint functions `P.g m` are continuous and the `(x, y)` coordinates of
`P.origFeasible` are uniformly bounded, then `P.origFeasible` is compact. -/
theorem InverseSProblem.isCompact_origFeasible_of_bound
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hg : ∀ m, Continuous (P.g m))
    (hBound : ∃ B : ℝ, ∀ p ∈ P.origFeasible,
      (∀ i j, |p.1 i j| ≤ B) ∧ (∀ n, |(p.2.1 n : ℝ)| ≤ B)) :
    IsCompact P.origFeasible := by
  obtain ⟨B, hB⟩ := hBound
  let Sx : Set (Matrix ιI ιJ ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-B) B
  let Sy : Set (ιN → ℤ) := Set.univ.pi fun _ ↦ Set.Icc ⌈-B⌉ ⌊B⌋
  let Sz : Set (ιJ → ℝ) := Set.univ.pi fun j ↦ Set.Icc (P.e j) (P.K j)
  have hSx : IsCompact Sx :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSy : IsCompact Sy :=
    isCompact_univ_pi fun _ ↦ (Set.finite_Icc ⌈-B⌉ ⌊B⌋).isCompact
  have hSz : IsCompact Sz := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hBox : IsCompact (Sx ×ˢ (Sy ×ˢ Sz)) := hSx.prod (hSy.prod hSz)
  have hClosed : IsClosed P.origFeasible := by
    have heq : P.origFeasible =
        (⋂ m, {p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) |
          P.g m (p.1, intVecCast p.2.1, p.2.2) ≤ 0}) ∩
        (⋂ j, {p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) |
          p.2.2 j ∈ Set.Icc (P.e j) (P.K j)}) := by
      ext p
      simp only [P.mem_origFeasible_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    have hmap : Continuous (fun p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) ↦
        (p.1, intVecCast p.2.1, p.2.2)) :=
      continuous_fst.prodMk
        ((continuous_intVecCast.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
    refine (isClosed_iInter fun m ↦ ?_).inter (isClosed_iInter fun j ↦ ?_)
    · exact isClosed_Iic.preimage ((hg m).comp hmap)
    · exact isClosed_Icc.preimage ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  refine hBox.of_isClosed_subset hClosed fun p hp ↦ ?_
  have hbp := hB p hp
  have hzp := (P.mem_origFeasible_iff.mp hp).2
  refine ⟨fun i _ j _ ↦ abs_le.mp (hbp.1 i j),
    ⟨fun n _ ↦ ?_, fun j _ ↦ hzp j⟩⟩
  have hn := abs_le.mp (hbp.2 n)
  exact ⟨Int.ceil_le.mpr hn.1, Int.le_floor.mpr hn.2⟩

/-- If all constraint functions `P.g m` are globally convex and the `(x, y)` coordinates of
`P.origFeasible` are uniformly bounded, then `P.origFeasible` is compact. -/
theorem InverseSProblem.isCompact_origFeasible_of_convex
    [Finite ιI] [Finite ιJ] [Finite ιN]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hg : ∀ m, ConvexOn ℝ Set.univ (P.g m))
    (hBound : ∃ B : ℝ, ∀ p ∈ P.origFeasible,
      (∀ i j, |p.1 i j| ≤ B) ∧ (∀ n, |(p.2.1 n : ℝ)| ≤ B)) :
    IsCompact P.origFeasible :=
  P.isCompact_origFeasible_of_bound (fun m ↦ convexOn_univ_continuous_prod3 (hg m)) hBound

end OriginalCompactness

/-! ### 4. Minimizer attainment for the original problem -/

section OriginalAttainment

/-- Compact-domain minimizer attainment for the original non-convex optimization problem: if
`P.f` is continuous, each `P.φ j` is inverse S-shaped, and `P.origFeasible` is compact and
nonempty, then `P.origObj` attains a global minimum on `P.origFeasible`. -/
theorem InverseSProblem.exists_isOrigOptimal
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty) :
    ∃ r, P.IsOrigOptimal r := by
  have hcont : ContinuousOn P.origObj P.origFeasible := by
    have hf_cont : Continuous (fun p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) ↦
        P.f (p.1, intVecCast p.2.1)) :=
      hf.comp (continuous_fst.prodMk
        (continuous_intVecCast.comp (continuous_fst.comp continuous_snd)))
    have hsum_cont : ContinuousOn
        (fun p : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ) ↦ ∑ j : ιJ, P.φ j (p.2.2 j))
        P.origFeasible :=
      continuousOn_finset_sum_real Finset.univ fun j _ ↦
        (hφ j).continuousOn.comp
          ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousOn
          fun p hp ↦ (P.mem_origFeasible_iff.mp hp).2 j
    have heq : P.origObj = fun p ↦ P.f (p.1, intVecCast p.2.1) + ∑ j : ιJ, P.φ j (p.2.2 j) :=
      funext P.origObj_def
    rw [heq]
    exact hf_cont.continuousOn.add hsum_cont
  obtain ⟨r, hr, hmin⟩ := hCompact.exists_isMinOn hne hcont
  refine ⟨r, ?_⟩
  rw [P.isOrigOptimal_def]
  exact ⟨hr, hmin⟩

end OriginalAttainment

/-! ### 5. Minimizer attainment for the bilevel lower-bound formulation -/

section BilevelAttainment

private abbrev BilevelTuple (ιI ιJ ιN : Type*) :=
  (Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) ×
    (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ)

private def bilevelToTuple (b : BilevelPoint ιI ιJ ιN) : BilevelTuple ιI ιJ ιN :=
  (b.toOrig, b.l₀, b.l₁, b.w, b.p, b.ζ)

private def tupleToBilevel (t : BilevelTuple ιI ιJ ιN) : BilevelPoint ιI ιJ ιN :=
  ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

private lemma tupleToBilevel_bilevelToTuple (b : BilevelPoint ιI ιJ ιN) :
    tupleToBilevel (bilevelToTuple b) = b := by
  cases b
  simp [tupleToBilevel, bilevelToTuple, BilevelPoint.toOrig_def]

private lemma tupleToBilevel_toOrig (t : BilevelTuple ιI ιJ ιN) :
    (tupleToBilevel t).toOrig = t.1 := by
  rw [BilevelPoint.toOrig_def, tupleToBilevel]

private noncomputable def bilevelBox (P : InverseSProblem ιI ιJ ιM ιN) (M0 M1 : ιJ → ℝ) :
    Set (BilevelTuple ιI ιJ ιN) :=
  P.origFeasible ×ˢ
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (max 0 (M0 j))) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (max 0 (M1 j))) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (P.bigM0 j))

private lemma isCompact_bilevelBox (P : InverseSProblem ιI ιJ ιM ιN) (M0 M1 : ιJ → ℝ)
    (hCompact : IsCompact P.origFeasible) :
    IsCompact (bilevelBox P M0 M1) :=
  hCompact.prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
            (isCompact_univ_pi fun _ ↦ isCompact_Icc)))))

private lemma bilevelToTuple_mem_box (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {M0 M1 : ιJ → ℝ}
    {b : BilevelPoint ιI ιJ ιN} (hb : b ∈ P.bilevelFeasible S M0 M1) :
    bilevelToTuple b ∈ bilevelBox P M0 M1 := by
  have hS' := (P.coversBounds_iff S).mp hS
  have hmem := (P.mem_bilevelFeasible_iff S M0 M1).mp hb
  have hbin := P.mem_binaryFeasible_iff.mp hmem.1
  have horig : b.toOrig ∈ P.origFeasible := by
    simpa only [BilevelPoint.toBinary_toOrig] using hbin.1
  have hz : ∀ j, b.z j ∈ Set.Icc (P.e j) (P.K j) := fun j ↦ by
    simpa only [BilevelPoint.toOrig_snd_snd] using (P.mem_origFeasible_iff.mp horig).2 j
  have hl0_bin : ∀ j, Optimization.IsBinary (b.l₀ j) := fun j ↦ by
    simpa only [BilevelPoint.toBinary_l₀] using (hbin.2.1 j).1
  have hl1_bin : ∀ j, Optimization.IsBinary (b.l₁ j) := fun j ↦ by
    simpa only [BilevelPoint.toBinary_l₁] using (hbin.2.1 j).2
  refine ⟨horig, fun j _ ↦ ?_, fun j _ ↦ ?_, fun j _ ↦ ?_, fun j _ ↦ ?_, fun j _ ↦ ?_⟩
  · change b.l₀ j ∈ Set.Icc 0 1
    rcases (Optimization.isBinary_iff (b.l₀ j)).mp (hl0_bin j) with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
  · change b.l₁ j ∈ Set.Icc 0 1
    rcases (Optimization.isBinary_iff (b.l₁ j)).mp (hl1_bin j) with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
  · change b.w j ∈ Set.Icc 0 (max 0 (M0 j))
    have hw := (bigMProdFeasible_iff _ _ _ _).mp (hmem.2.1 j).1
    refine ⟨hw.1, ?_⟩
    rcases (Optimization.isBinary_iff (b.l₀ j)).mp (hl0_bin j) with h0 | h1
    · rw [h0, mul_zero] at hw; exact hw.2.1.trans (le_max_left 0 (M0 j))
    · rw [h1, mul_one] at hw; exact hw.2.1.trans (le_max_right 0 (M0 j))
  · change b.p j ∈ Set.Icc 0 (max 0 (M1 j))
    have hp := (bigMProdFeasible_iff _ _ _ _).mp (hmem.2.1 j).2
    refine ⟨hp.1, ?_⟩
    rcases (Optimization.isBinary_iff (b.l₁ j)).mp (hl1_bin j) with h0 | h1
    · rw [h0, mul_zero] at hp; exact hp.2.1.trans (le_max_left 0 (M1 j))
    · rw [h1, mul_one] at hp; exact hp.2.1.trans (le_max_right 0 (M1 j))
  · change b.ζ j ∈ Set.Icc 0 (P.bigM0 j)
    rw [hmem.2.2 j]
    refine ⟨innerApproxVal_nonneg (hS' j).1 (hS' j).2.1 (hz j) fun r hr ↦ ?_,
      (innerApproxVal_le (phiCap_concaveOn_aux P j (hφ j)) (hS' j).1 (hS' j).2.1
        (hS' j).2.2 (hz j)).trans (P.phiCap_le_bigM0 j (hφ j) (hz j))⟩
    rw [P.phiCap_def]
    exact (hφ j).concaveExt_nonneg ((hS' j).2.2 hr)

private lemma isClosed_bilevelFeasible_subtype (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) (M0 M1 : ιJ → ℝ) :
    IsClosed {t : bilevelBox P M0 M1 | tupleToBilevel t.1 ∈ P.bilevelFeasible S M0 M1} := by
  have hS' := (P.coversBounds_iff S).mp hS
  let B := bilevelBox P M0 M1
  let zc : ιJ → B → ℝ := fun j t ↦ t.1.1.2.2 j
  let l0c : ιJ → B → ℝ := fun j t ↦ t.1.2.1 j
  let l1c : ιJ → B → ℝ := fun j t ↦ t.1.2.2.1 j
  let wc : ιJ → B → ℝ := fun j t ↦ t.1.2.2.2.1 j
  let pc : ιJ → B → ℝ := fun j t ↦ t.1.2.2.2.2.1 j
  let ζc : ιJ → B → ℝ := fun j t ↦ t.1.2.2.2.2.2 j
  have hz_cont : ∀ j, Continuous (zc j) := fun j ↦
    (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
      (continuous_fst.comp continuous_subtype_val)))
  have hl0_cont : ∀ j, Continuous (l0c j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have hl1_cont : ∀ j, Continuous (l1c j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtype_val)))
  have hw_cont : ∀ j, Continuous (wc j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  have hp_cont : ∀ j, Continuous (pc j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))))
  have hζ_cont : ∀ j, Continuous (ζc j) := fun j ↦
    (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))))
  have hz_mem : ∀ j (t : B), zc j t ∈ Set.Icc (P.e j) (P.K j) := fun j t ↦
    (P.mem_origFeasible_iff.mp t.2.1).2 j
  have hcup_cont : ∀ j, Continuous (fun t : B ↦ P.phiCup j (zc j t)) := fun j ↦
    (phiCup_continuousOn_aux P j (hφ j)).comp_continuous (hz_cont j) (hz_mem j)
  have hia_cont : ∀ j, Continuous (fun t : B ↦ innerApproxVal (P.phiCap j) (S j) (zc j t)) :=
    fun j ↦
      (innerApproxVal_continuousOn (phiCap_concaveOn_aux P j (hφ j))
        (hS' j).1 (hS' j).2.1 (hS' j).2.2).comp_continuous (hz_cont j) (hz_mem j)
  have hset : {t : B | tupleToBilevel t.1 ∈ P.bilevelFeasible S M0 M1} =
      (⋂ j, (({t : B | l0c j t = 0} ∪ {t : B | l0c j t = 1}) ∩
        ({t : B | l1c j t = 0} ∪ {t : B | l1c j t = 1}))) ∩
      (⋂ j, {t : B | l0c j t + l1c j t ≤ 1}) ∩
      (⋂ j, ({t : B | P.z₀ j * l1c j t ≤ zc j t} ∩
        {t : B | zc j t ≤ P.K j * l1c j t + P.z₀ j * l0c j t})) ∩
      (⋂ j, ({t : B | 0 ≤ wc j t} ∩ {t : B | wc j t ≤ M0 j * l0c j t} ∩
        {t : B | M0 j * l0c j t + ζc j t - M0 j ≤ wc j t})) ∩
      (⋂ j, ({t : B | 0 ≤ pc j t} ∩ {t : B | pc j t ≤ M1 j * l1c j t} ∩
        {t : B | M1 j * l1c j t + P.phiCup j (zc j t) - M1 j ≤ pc j t})) ∩
      (⋂ j, {t : B | ζc j t = innerApproxVal (P.phiCap j) (S j) (zc j t)}) := by
    ext t
    have horig : (tupleToBilevel t.1).toBinary.toOrig ∈ P.origFeasible := by
      rw [BilevelPoint.toBinary_toOrig, tupleToBilevel_toOrig]
      exact t.2.1
    simp only [P.mem_bilevelFeasible_iff, P.mem_binaryFeasible_iff, bigMProdFeasible_iff,
      Optimization.isBinary_iff, horig, true_and, BilevelPoint.toBinary_l₀,
      BilevelPoint.toBinary_l₁, BilevelPoint.toBinary_z, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_union]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun j ↦ ⟨⟨(h4 j).1.1, (h4 j).1.2.1⟩, (h4 j).1.2.2⟩⟩,
        fun j ↦ ⟨⟨(h4 j).2.1, (h4 j).2.2.1⟩, (h4 j).2.2.2⟩⟩, h5⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨⟨h1, h2, h3⟩, fun j ↦
        ⟨⟨(h4 j).1.1, (h4 j).1.2, (h4 j).2⟩, ⟨(h5 j).1.1, (h5 j).1.2, (h5 j).2⟩⟩, h6⟩
  rw [hset]
  refine (((((isClosed_iInter fun j ↦ ?_).inter (isClosed_iInter fun j ↦ ?_)).inter
    (isClosed_iInter fun j ↦ ?_)).inter (isClosed_iInter fun j ↦ ?_)).inter
    (isClosed_iInter fun j ↦ ?_)).inter (isClosed_iInter fun j ↦ ?_)
  · exact ((isClosed_eq (hl0_cont j) continuous_const).union
        (isClosed_eq (hl0_cont j) continuous_const)).inter
      ((isClosed_eq (hl1_cont j) continuous_const).union
        (isClosed_eq (hl1_cont j) continuous_const))
  · exact isClosed_le ((hl0_cont j).add (hl1_cont j)) continuous_const
  · exact (isClosed_le (continuous_const.mul (hl1_cont j)) (hz_cont j)).inter
      (isClosed_le (hz_cont j)
        ((continuous_const.mul (hl1_cont j)).add (continuous_const.mul (hl0_cont j))))
  · exact ((isClosed_le continuous_const (hw_cont j)).inter
        (isClosed_le (hw_cont j) (continuous_const.mul (hl0_cont j)))).inter
      (isClosed_le (((continuous_const.mul (hl0_cont j)).add (hζ_cont j)).sub continuous_const)
        (hw_cont j))
  · exact ((isClosed_le continuous_const (hp_cont j)).inter
        (isClosed_le (hp_cont j) (continuous_const.mul (hl1_cont j)))).inter
      (isClosed_le (((continuous_const.mul (hl1_cont j)).add (hcup_cont j)).sub continuous_const)
        (hp_cont j))
  · exact isClosed_eq (hζ_cont j) (hia_cont j)

/-- Compact-domain minimizer attainment for the bilevel lower-bound formulation whenever its
feasible set is nonempty. -/
theorem InverseSProblem.exists_isBilevelOptimal_of_nonempty
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {M0 M1 : ιJ → ℝ} (hne : (P.bilevelFeasible S M0 M1).Nonempty) :
    ∃ b, P.IsBilevelOptimal S M0 M1 b := by
  have : CompactSpace (bilevelBox P M0 M1) :=
    isCompact_iff_compactSpace.mp (isCompact_bilevelBox P M0 M1 hCompact)
  let F : Set (bilevelBox P M0 M1) :=
    {t | tupleToBilevel t.1 ∈ P.bilevelFeasible S M0 M1}
  have hF_compact : IsCompact F :=
    (isClosed_bilevelFeasible_subtype P hφ hS M0 M1).isCompact
  have hF_ne : F.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hne
    refine ⟨⟨bilevelToTuple b₀, bilevelToTuple_mem_box P hφ hS hb₀⟩, ?_⟩
    simpa only [F, Set.mem_ofPred_eq, tupleToBilevel_bilevelToTuple] using hb₀
  let obj : bilevelBox P M0 M1 → ℝ := fun t ↦ P.bilevelObj (tupleToBilevel t.1)
  have hObj_cont : Continuous obj := by
    have heq : obj = fun t : bilevelBox P M0 M1 ↦
        P.f (t.1.1.1, intVecCast t.1.1.2.1) +
          ∑ j : ιJ, t.1.2.2.2.1 j + ∑ j : ιJ, t.1.2.2.2.2.1 j := by
      ext t
      exact P.bilevelObj_def (tupleToBilevel t.1)
    rw [heq]
    have hf_cont : Continuous (fun t : bilevelBox P M0 M1 ↦
        P.f (t.1.1.1, intVecCast t.1.1.2.1)) :=
      hf.comp ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_intVecCast.comp (continuous_fst.comp (continuous_snd.comp
          (continuous_fst.comp continuous_subtype_val)))))
    have hw_sum : Continuous (fun t : bilevelBox P M0 M1 ↦ ∑ j : ιJ, t.1.2.2.2.1 j) :=
      continuous_finset_sum_real Finset.univ fun j _ ↦
        (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    have hp_sum : Continuous (fun t : bilevelBox P M0 M1 ↦ ∑ j : ιJ, t.1.2.2.2.2.1 j) :=
      continuous_finset_sum_real Finset.univ fun j _ ↦
        (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp
            (continuous_snd.comp continuous_subtype_val)))))
    exact (hf_cont.add hw_sum).add hp_sum
  obtain ⟨tStar, htStar_mem, htStar_min⟩ := hF_compact.exists_isMinOn hF_ne hObj_cont.continuousOn
  refine ⟨tupleToBilevel tStar.1, (P.isBilevelOptimal_iff S M0 M1 _).mpr ⟨htStar_mem, ?_⟩⟩
  intro b' hb'
  let t' : bilevelBox P M0 M1 := ⟨bilevelToTuple b', bilevelToTuple_mem_box P hφ hS hb'⟩
  have ht'_mem : t' ∈ F := by
    simpa only [F, Set.mem_ofPred_eq, t', tupleToBilevel_bilevelToTuple] using hb'
  have hle : obj tStar ≤ obj t' := htStar_min ht'_mem
  simpa only [obj, t', tupleToBilevel_bilevelToTuple] using hle

/-- Compact-domain minimizer attainment for the bilevel lower-bound formulation under valid Big-$M$
constants `M0 ≥ P.bigM0` and `M1 ≥ P.bigM1`. -/
theorem InverseSProblem.exists_isBilevelOptimal
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {M0 M1 : ιJ → ℝ} (hM0 : ∀ j, P.bigM0 j ≤ M0 j) (hM1 : ∀ j, P.bigM1 j ≤ M1 j) :
    ∃ b, P.IsBilevelOptimal S M0 M1 b := by
  obtain ⟨r, hr⟩ := hne
  obtain ⟨q, hq, _, _⟩ := P.exists_modSCFeasible_lift_of_orig hφ hS hr
  obtain ⟨b, hb, _, _⟩ := P.exists_bilevel_of_modSC hq
  have hbM : b ∈ P.bilevelFeasible S M0 M1 := by
    have hmem := (P.mem_bilevelFeasible_iff S P.bigM0 P.bigM1).mp hb
    have hbin := P.mem_binaryFeasible_iff.mp hmem.1
    rw [P.mem_bilevelFeasible_iff]
    refine ⟨hmem.1, fun j ↦ ⟨?_, ?_⟩, hmem.2.2⟩
    · exact (hmem.2.1 j).1.mono_const
        (by simpa only [BilevelPoint.toBinary_l₀] using (hbin.2.1 j).1) (hM0 j)
    · exact (hmem.2.1 j).2.mono_const
        (by simpa only [BilevelPoint.toBinary_l₁] using (hbin.2.1 j).2) (hM1 j)
  exact P.exists_isBilevelOptimal_of_nonempty hφ hf hCompact hS ⟨b, hbM⟩

end BilevelAttainment

/-! ### 6. Minimizer attainment for `Mod-S^c` and the CS-linearized CMIP -/

section ModSCAttainment

/-- Compact-domain minimizer attainment for the single-level KKT formulation `Mod-S^c` whenever
its feasible set is nonempty. -/
theorem InverseSProblem.exists_isModSCOptimal_of_nonempty
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {M0 M1 : ιJ → ℝ} (hne : (P.modSCFeasible S M0 M1).Nonempty) :
    ∃ q, P.IsModSCOptimal S M0 M1 q := by
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨b₀, hb₀, _, _⟩ := P.exists_bilevel_of_modSC hq₀
  obtain ⟨bStar, hbStar⟩ := P.exists_isBilevelOptimal_of_nonempty hφ hf hCompact hS ⟨b₀, hb₀⟩
  have hbStar' := (P.isBilevelOptimal_iff S M0 M1 bStar).mp hbStar
  obtain ⟨qStar, hqStar, _, hobjStar⟩ := P.exists_modSC_of_bilevel hφ hS hbStar'.1
  refine ⟨qStar, (P.isModSCOptimal_iff S M0 M1 qStar).mpr ⟨hqStar, fun q' hq' ↦ ?_⟩⟩
  obtain ⟨b', hb', _, hobj'⟩ := P.exists_bilevel_of_modSC hq'
  rw [hobjStar, ← hobj']
  exact hbStar'.2 b' hb'

/-- Compact-domain minimizer attainment for `Mod-S^c` under valid Big-$M$ constants
`M0 ≥ P.bigM0` and `M1 ≥ P.bigM1`. -/
theorem InverseSProblem.exists_isModSCOptimal
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {M0 M1 : ιJ → ℝ} (hM0 : ∀ j, P.bigM0 j ≤ M0 j) (hM1 : ∀ j, P.bigM1 j ≤ M1 j) :
    ∃ q, P.IsModSCOptimal S M0 M1 q := by
  obtain ⟨bStar, hbStar⟩ := P.exists_isBilevelOptimal hφ hf hCompact hne hS hM0 hM1
  have hbStar' := (P.isBilevelOptimal_iff S M0 M1 bStar).mp hbStar
  obtain ⟨qStar, hqStar, _, hobjStar⟩ := P.exists_modSC_of_bilevel hφ hS hbStar'.1
  refine ⟨qStar, (P.isModSCOptimal_iff S M0 M1 qStar).mpr ⟨hqStar, fun q' hq' ↦ ?_⟩⟩
  obtain ⟨b', hb', _, hobj'⟩ := P.exists_bilevel_of_modSC hq'
  rw [hobjStar, ← hobj']
  exact hbStar'.2 b' hb'

/-- Compact-domain minimizer attainment for `Mod-S^c` with tight Big-$M$ constants
`P.bigM0, P.bigM1` under global convexity of `P.f` and `P.g m` and a uniform `(x, y)` bound. -/
theorem InverseSProblem.exists_isModSCOptimal_of_convex
    [Finite ιI] [Fintype ιJ] [Finite ιN]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hf : ConvexOn ℝ Set.univ P.f)
    (hg : ∀ m, ConvexOn ℝ Set.univ (P.g m))
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hBound : ∃ B : ℝ, ∀ p ∈ P.origFeasible,
      (∀ i j, |p.1 i j| ≤ B) ∧ (∀ n, |(p.2.1 n : ℝ)| ≤ B))
    (hne : P.origFeasible.Nonempty)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) :
    ∃ q, P.IsModSCOptimal S P.bigM0 P.bigM1 q :=
  P.exists_isModSCOptimal hφ (convexOn_univ_continuous_prod2 hf)
    (P.isCompact_origFeasible_of_convex hg hBound) hne hS (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

/-- Compact-domain minimizer attainment for the complementary-slackness linearized CMIP with
uniform nonnegative Big-$M$ constants `M2` and `M3 = 1`. -/
theorem InverseSProblem.exists_isModSCLinOptimal
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {M0 M1 : ιJ → ℝ} (hM0 : ∀ j, P.bigM0 j ≤ M0 j) (hM1 : ∀ j, P.bigM1 j ≤ M1 j) :
    ∃ M2 : ιJ → ℝ, (∀ j, 0 ≤ M2 j) ∧
      ∃ qLin, P.IsModSCLinOptimal S M0 M1 M2 (fun _ ↦ 1) qLin := by
  obtain ⟨qStar, hqStar⟩ := P.exists_isModSCOptimal hφ hf hCompact hne hS hM0 hM1
  have hqStar' := (P.isModSCOptimal_iff S M0 M1 qStar).mp hqStar
  obtain ⟨M2, hM2_nn, hM2⟩ := P.exists_uniform_bigM2_modSCLin hφ hS
  obtain ⟨qLin, hqLin, _, hobj⟩ := hM2 M0 M1 qStar hqStar'.1
  refine ⟨M2, hM2_nn, qLin,
    (P.isModSCLinOptimal_iff S M0 M1 M2 (fun _ ↦ 1) qLin).mpr ⟨hqLin, fun q' hq' ↦ ?_⟩⟩
  rw [hobj, P.modSCLinObj_def]
  exact hqStar'.2 q'.toModSC (P.toModSC_mem_modSCFeasible hq')

end ModSCAttainment

end Papers.arxiv_2307_13781
