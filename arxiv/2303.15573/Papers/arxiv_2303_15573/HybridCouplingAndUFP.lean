module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Lamothe, Alain Haït, Emmanuel
   Rachelson, Claudio Contardo, Bernard Gendron, "On the integration of Dantzig-Wolfe and
   Fenchel decompositions via directional normalizations", arXiv:2303.15573,
   https://arxiv.org/abs/2303.15573. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15573.Defs
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Papers.arxiv_2303_15573.MasterDuality
import Papers.arxiv_2303_15573.DirectionalNormalizations
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Hybrid Dantzig–Wolfe–Fenchel Coupling, UFP Subproblems, and Sequential Lifting

This module formalizes the hybrid Dantzig–Wolfe–Fenchel decomposition coupling, the all-or-nothing
dual invalidation theorem (Proposition 1), the soft-capacity unsplittable flow problem (UFP)
arc-path projection, natural normalization duality (counterexample to the literal reversed
inequality and repaired strong duality), the Büther–Briskorn two-knapsack oracle reduction
(counterexample to the literal constant sign and repaired reduction), and the
dimensionality-reduction and sequential lifting framework of Lamothe, Haït, Rachelson, Contardo,
and Gendron (`arXiv:2303.15573`). All theorems in this file are proved under standard Lean axioms.

## Source correspondence

- **Section 6 (Coupling Fenchel and Dantzig–Wolfe decompositions; Proposition 1)**:
  `hybrid_master_bounds`, `hybrid_termination_of_bounds_eq`, `proposition_1_claim_degeneracy`,
  and `proposition_1_of_dirNorm_optimal`.
- **Section 7 and Section 7.1 (UFP arc-path projection and natural normalization)**:
  `ufpArcFlow`, `ufp_feasible_arc_mem_binary`, `ufp_feasible_arc_mem_poly`,
  `exists_ufp_nat_literal_counterexample`, `ufp_nat_weak_duality`, and `ufp_nat_strong_duality`.
- **Section 7.2 and Appendix B (Büther–Briskorn two-knapsack oracle reduction)**:
  `IsUFPKnapsackCase1`, `IsUFPKnapsackCase2`, `ufpKnapsackConstRepaired`,
  `ufpKnapsackConstLiteral`, `ufpKnapsackCase2Obj`, `exists_ufp_knapsack_constant_counterexample`,
  `ufp_knapsack_case2_identity`, `ufp_knapsack_two_case_equivalence`, and
  `ufp_knapsack_unbounded_of_neg`.
- **Appendix C (Dimensionality reduction and sequential lifting)**:
  `reducedSubpoly`, `reducedSubpoly_subset`, `mem_q2_iff_mem_reducedSubpoly`,
  `convex_reducedSubpoly`, `isClosed_reducedSubpoly`, `isCompactPolyhedron_reducedSubpoly`,
  `separable_q2_iff_separable_reducedSubpoly`, `liftCut`, `liftCut_dotProduct`,
  `liftCut_eq_on_one`, `liftCut_characterization`, and `liftCut_valid_iff_and_optimal_rhs`.
-/

public section

namespace Papers.arxiv_2303_15573

open scoped Matrix

/-! ### 1. Hybrid Dantzig–Wolfe–Fenchel coupling and Proposition 1 -/

section HybridCoupling

variable {m₁ m₂ n I : Type*} [Fintype n] [Fintype I]

/-- Primal–dual bound sandwich in the coupled Dantzig–Wolfe–Fenchel method: any feasible
Dantzig–Wolfe master iterate `xHat` over generators in `P.q2` yields a feasible point and lower
bound for `P.lr1 ∩ P.q2`, while any optimal Fenchel master iterate `xCheck` over a valid outer
approximation `C` yields an upper bound on `P.lr1 ∩ P.q2`. -/
theorem hybrid_master_bounds {P : MILPDecomp m₁ m₂ n} {pts : I → (n → ℝ)} {xHat : n → ℝ}
    {lam : I → ℝ} {C : Set (Optimization.LinearCut n)} {xCheck : n → ℝ}
    (hdw : P.IsDWMasterFeasible pts xHat lam) (hpts : ∀ i, pts i ∈ P.q2)
    (hfenchel : P.IsFenchelMasterOptimal C xCheck) (hC : IsValidOuterApprox P.q2 C) :
    xHat ∈ P.lr1 ∩ P.q2 ∧
    (∀ y ∈ P.lr1 ∩ P.q2, P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ xCheck) ∧
    P.obj ⬝ᵥ xHat ≤ sSup ((fun y ↦ P.obj ⬝ᵥ y) '' (P.lr1 ∩ P.q2)) ∧
    sSup ((fun y ↦ P.obj ⬝ᵥ y) '' (P.lr1 ∩ P.q2)) ≤ P.obj ⬝ᵥ xCheck ∧
    P.obj ⬝ᵥ xHat ≤ P.obj ⬝ᵥ xCheck := by
  have hxHat_dw := (P.mem_lr1_inter_innerApprox_iff_exists_dw pts xHat).mpr ⟨lam, hdw⟩
  have hxHat_in : xHat ∈ P.lr1 ∩ P.q2 :=
    ⟨hxHat_dw.1, innerApprox_subset_of_convex P.convex_q2 hpts hxHat_dw.2⟩
  obtain ⟨-, hmax⟩ := (MILPDecomp.isFenchelMasterOptimal_iff).mp hfenchel
  have hsub := subset_outerApprox_of_isValidOuterApprox hC
  have hupper : ∀ y ∈ P.lr1 ∩ P.q2, P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ xCheck := fun y hy ↦
    hmax y (by rw [MILPDecomp.isFenchelMasterFeasible_def]; exact ⟨hy.1, hsub hy.2⟩)
  have hbdd : BddAbove ((fun y ↦ P.obj ⬝ᵥ y) '' (P.lr1 ∩ P.q2)) :=
    ⟨P.obj ⬝ᵥ xCheck, by rintro _ ⟨y, hy, rfl⟩; exact hupper y hy⟩
  have hne : ((fun y ↦ P.obj ⬝ᵥ y) '' (P.lr1 ∩ P.q2)).Nonempty :=
    ⟨P.obj ⬝ᵥ xHat, xHat, hxHat_in, rfl⟩
  exact ⟨hxHat_in, hupper, le_csSup hbdd ⟨xHat, hxHat_in, rfl⟩,
    csSup_le hne (by rintro _ ⟨y, hy, rfl⟩; exact hupper y hy), hupper xHat hxHat_in⟩

/-- Termination criterion for the coupled Dantzig–Wolfe–Fenchel method: whenever the inner
Dantzig–Wolfe bound `P.obj ⬝ᵥ xHat` equals the outer Fenchel bound `P.obj ⬝ᵥ xCheck`, `xHat` is
optimal over `P.lr1 ∩ P.q2` and the common value equals the supremum over `P.lr1 ∩ P.q2`. -/
theorem hybrid_termination_of_bounds_eq {P : MILPDecomp m₁ m₂ n} {pts : I → (n → ℝ)}
    {xHat : n → ℝ} {lam : I → ℝ} {C : Set (Optimization.LinearCut n)} {xCheck : n → ℝ}
    (hdw : P.IsDWMasterFeasible pts xHat lam) (hpts : ∀ i, pts i ∈ P.q2)
    (hfenchel : P.IsFenchelMasterOptimal C xCheck) (hC : IsValidOuterApprox P.q2 C)
    (heq : P.obj ⬝ᵥ xHat = P.obj ⬝ᵥ xCheck) :
    (xHat ∈ P.lr1 ∩ P.q2 ∧ ∀ y ∈ P.lr1 ∩ P.q2, P.obj ⬝ᵥ y ≤ P.obj ⬝ᵥ xHat) ∧
    P.obj ⬝ᵥ xCheck = sSup ((fun y ↦ P.obj ⬝ᵥ y) '' (P.lr1 ∩ P.q2)) := by
  obtain ⟨hxHat_in, hupper, hle_sup, hsup_le, -⟩ := hybrid_master_bounds hdw hpts hfenchel hC
  exact ⟨⟨hxHat_in, fun y hy ↦ heq ▸ hupper y hy⟩, le_antisymm (heq ▸ hle_sup) hsup_le⟩

/-- **All-or-nothing invalidation of Dantzig–Wolfe dual solutions**:
for an optimal Dantzig–Wolfe master iterate `xHat`, a point `xCheck ∈ P.lr1` with strictly better
objective `P.obj ⬝ᵥ xHat < P.obj ⬝ᵥ xCheck`, and any segment point
`xStar = zStar • xHat + (1 - zStar) • xCheck ∈ P.q2` (`zStar ∈ [0, 1]`):
- if `xStar = xHat`, then `π ⬝ᵥ xStar ≤ π₀` for every Dantzig–Wolfe dual feasible `(u, π, π₀)`;
- if `xStar ≠ xHat`, then `xStar ∈ P.lr1 ∩ P.q2`, `P.obj ⬝ᵥ xHat < P.obj ⬝ᵥ xStar`, and for every
  Dantzig–Wolfe dual optimal `(u, π, π₀)`, `π₀ < π ⬝ᵥ xStar` (so any generator family `pts'`
  whose convex hull contains `xStar` contains a point invalidating `(u, π, π₀)`). -/
theorem proposition_1_claim_degeneracy [Fintype m₁] {P : MILPDecomp m₁ m₂ n}
    {pts : I → (n → ℝ)} {xHat : n → ℝ} {lam : I → ℝ} {xCheck : n → ℝ} {zStar : ℝ}
    (hopt : P.IsDWMasterOptimal pts xHat lam) (hxCheck : xCheck ∈ P.lr1)
    (hstrict : P.obj ⬝ᵥ xHat < P.obj ⬝ᵥ xCheck) (hz : zStar ∈ Set.Icc (0 : ℝ) 1)
    (hxStar_q2 : zStar • xHat + (1 - zStar) • xCheck ∈ P.q2) :
    let xStar : n → ℝ := zStar • xHat + (1 - zStar) • xCheck
    (xStar = xHat → ∀ u π π₀, P.IsDWDualFeasible pts u π π₀ → π ⬝ᵥ xStar ≤ π₀) ∧
    (xStar ≠ xHat →
      xStar ∈ P.lr1 ∩ P.q2 ∧
      P.obj ⬝ᵥ xHat < P.obj ⬝ᵥ xStar ∧
      ∀ u π π₀, P.IsDWDualOptimal pts u π π₀ →
        π₀ < π ⬝ᵥ xStar ∧
        ∀ {J : Type _} (pts' : J → (n → ℝ)), xStar ∈ innerApprox pts' →
          ∃ j, π₀ < π ⬝ᵥ pts' j) := by
  intro xStar
  have hfeas : P.IsDWMasterFeasible pts xHat lam := ((MILPDecomp.isDWMasterOptimal_iff).mp hopt).1
  have hxHat_dw := (P.mem_lr1_inter_innerApprox_iff_exists_dw pts xHat).mpr ⟨lam, hfeas⟩
  refine ⟨fun hEq u π π₀ hd ↦ hEq ▸ (dw_weak_duality hfeas hd).2.1 xHat hxHat_dw.2, fun hNe ↦ ?_⟩
  have hxStar_lr1 : xStar ∈ P.lr1 :=
    P.convex_lr1 hxHat_dw.1 hxCheck hz.1 (sub_nonneg.mpr hz.2) (add_sub_cancel zStar 1)
  have hz_lt : zStar < 1 := lt_of_le_of_ne hz.2 fun h1 ↦ hNe (by simp [xStar, h1])
  have hobj_lt : P.obj ⬝ᵥ xHat < P.obj ⬝ᵥ xStar := by
    have hdot : P.obj ⬝ᵥ xStar =
        zStar * (P.obj ⬝ᵥ xHat) + (1 - zStar) * (P.obj ⬝ᵥ xCheck) := by
      simp only [xStar, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hdot]; nlinarith
  obtain ⟨u₀, π₀', c₀, hdOpt₀, hgap₀⟩ := exists_isDWDualOptimal_of_isDWMasterOptimal hopt
  refine ⟨⟨hxStar_lr1, hxStar_q2⟩, hobj_lt, fun u π π₀ hdOpt ↦ ?_⟩
  obtain ⟨hdFeas, hmin⟩ := (MILPDecomp.isDWDualOptimal_iff).mp hdOpt
  obtain ⟨hdFeas₀, hmin₀⟩ := (MILPDecomp.isDWDualOptimal_iff).mp hdOpt₀
  have hgap : u ⬝ᵥ P.b₁ + π₀ = P.obj ⬝ᵥ xHat := by
    rw [MILPDecomp.dwDualObj_apply] at hgap₀
    linarith [hmin u₀ π₀' c₀ hdFeas₀, hmin₀ u π π₀ hdFeas]
  have hlr1_bd : (P.A₁ᵀ *ᵥ u) ⬝ᵥ xStar ≤ u ⬝ᵥ P.b₁ :=
    (dw_weak_duality hfeas hdFeas).1 xStar hxStar_lr1
  have hdecomp : P.A₁ᵀ *ᵥ u + π = P.obj := ((MILPDecomp.isDWDualFeasible_iff).mp hdFeas).2.1
  have hviol : π₀ < π ⬝ᵥ xStar := by
    have hsum : (P.A₁ᵀ *ᵥ u) ⬝ᵥ xStar + π ⬝ᵥ xStar = P.obj ⬝ᵥ xStar := by
      rw [← add_dotProduct, hdecomp]
    linarith
  refine ⟨hviol, fun {J} pts' hxStar_in ↦ ?_⟩
  by_contra hno; push Not at hno
  let cut : Optimization.LinearCut n := ⟨π, π₀⟩
  have hvalid : cut.ValidFor (Set.range pts') :=
    Optimization.LinearCut.validFor_iff.mpr (by rintro _ ⟨j, rfl⟩; exact hno j)
  rw [innerApprox_def] at hxStar_in
  linarith [Optimization.LinearCut.validFor_iff.mp hvalid.convexHull xStar hxStar_in]

/-- Corollary combining `dirNorm_optimal_boundary_segment` with the all-or-nothing dual
invalidation theorem: for a compact convex polyhedron `P.q2` and `xCheck ∈ P.lr1 \ P.q2`, an
optimal primal–dual directional separation pair places `xStar = zStar • xHat + (1 - zStar) • xCheck`
on `frontier P.q2 ∩ segment ℝ xCheck xHat` and either preserves all DW duals (`xStar = xHat`) or
yields a vertex `pts' j` invalidating every DW dual optimal solution (`xStar ≠ xHat`). -/
theorem proposition_1_of_dirNorm_optimal [Fintype m₁] {J : Type*} [Fintype J]
    {P : MILPDecomp m₁ m₂ n} {pts : I → (n → ℝ)} {xHat : n → ℝ} {lam : I → ℝ}
    {xCheck : n → ℝ} {cut : Optimization.LinearCut n}
    {pts' : J → (n → ℝ)} {lam' : J → ℝ} {zStar : ℝ}
    (hQ₂ : Convex.IsCompactPolyhedron P.q2)
    (hopt : P.IsDWMasterOptimal pts xHat lam) (hpts : ∀ i, pts i ∈ P.q2)
    (hxCheck_lr1 : xCheck ∈ P.lr1) (hxCheck_not : xCheck ∉ P.q2)
    (hstrict : P.obj ⬝ᵥ xHat < P.obj ⬝ᵥ xCheck)
    (hcut : IsDirNormCutFeasible P.q2 xHat xCheck cut)
    (hdual : IsDirDualFeasible P.q2 xHat xCheck pts' lam' zStar)
    (heq : sepObj xCheck cut = |zStar|) :
    let xStar : n → ℝ := zStar • xHat + (1 - zStar) • xCheck
    zStar ∈ Set.Ioc (0 : ℝ) 1 ∧ xStar ∈ frontier P.q2 ∩ segment ℝ xCheck xHat ∧
    xStar ∈ P.lr1 ∩ P.q2 ∧
    (xStar = xHat → ∀ u π π₀, P.IsDWDualFeasible pts u π π₀ → π ⬝ᵥ xStar ≤ π₀) ∧
    (xStar ≠ xHat → P.obj ⬝ᵥ xHat < P.obj ⬝ᵥ xStar ∧
      ∀ u π π₀, P.IsDWDualOptimal pts u π π₀ →
        π₀ < π ⬝ᵥ xStar ∧ ∃ j, π₀ < π ⬝ᵥ pts' j) := by
  intro xStar
  have hfeas : P.IsDWMasterFeasible pts xHat lam := ((MILPDecomp.isDWMasterOptimal_iff).mp hopt).1
  have hxHat_dw := (P.mem_lr1_inter_innerApprox_iff_exists_dw pts xHat).mpr ⟨lam, hfeas⟩
  have hxHat_q2 : xHat ∈ P.q2 := innerApprox_subset_of_convex P.convex_q2 hpts hxHat_dw.2
  obtain ⟨hzIoc, hfr_seg, -, -, -, -⟩ :=
    dirNorm_optimal_boundary_segment hQ₂ hxHat_q2 hxCheck_not hcut hdual heq
  have hxStar_q2 : xStar ∈ P.q2 := dirDual_point_mem_of_convex hQ₂.convex hdual
  have hxStar_lr1 : xStar ∈ P.lr1 := P.convex_lr1 hxHat_dw.1 hxCheck_lr1
    hzIoc.1.le (sub_nonneg.mpr hzIoc.2) (add_sub_cancel zStar 1)
  have hxStar_in : xStar ∈ innerApprox pts' := by
    obtain ⟨-, hnn, hcomb, hsum⟩ := isDirDualFeasible_iff.mp hdual
    exact mem_innerApprox_iff_exists_weights.mpr ⟨lam', hcomb.symm, hsum, hnn⟩
  obtain ⟨hcase1, hcase2⟩ :=
    proposition_1_claim_degeneracy hopt hxCheck_lr1 hstrict ⟨hzIoc.1.le, hzIoc.2⟩ hxStar_q2
  refine ⟨hzIoc, hfr_seg, ⟨hxStar_lr1, hxStar_q2⟩, hcase1, fun hNe ↦ ?_⟩
  obtain ⟨-, hobj_lt, hinval⟩ := hcase2 hNe
  exact ⟨hobj_lt, fun u π π₀ hdOpt ↦
    ⟨(hinval u π π₀ hdOpt).1, (hinval u π π₀ hdOpt).2 pts' hxStar_in⟩⟩

end HybridCoupling

/-! ### 2. UFP arc-path projection and natural normalization -/

section UFPNaturalNormalization

/-- Total commodity flow `f_a^k = ∑_{p ∈ P_k : a ∈ p} x_{k,p}` traversing arc `a` for
commodity `k` in a soft-capacity unsplittable flow instance. -/
def ufpArcFlow {A K : Type*} {Paths : K → Type*} [∀ k, Fintype (Paths k)]
    (U : SoftUFPInstance A K Paths) (x : ∀ k, Paths k → ℝ) (a : A) (k : K) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p ↦ U.usesArc k p a = true), x k p
lemma ufpArcFlow_def {A K : Type*} {Paths : K → Type*} [∀ k, Fintype (Paths k)]
    (U : SoftUFPInstance A K Paths) (x : ∀ k, Paths k → ℝ) (a : A) :
    ufpArcFlow U x a =
      fun k ↦ ∑ p ∈ Finset.univ.filter (fun p ↦ U.usesArc k p a = true), x k p := by rfl
@[simp, grind =] lemma ufpArcFlow_apply {A K : Type*} {Paths : K → Type*} [∀ k, Fintype (Paths k)]
    (U : SoftUFPInstance A K Paths) (x : ∀ k, Paths k → ℝ) (a : A) (k : K) :
    ufpArcFlow U x a k =
      ∑ p ∈ Finset.univ.filter (fun p ↦ U.usesArc k p a = true), x k p := by rfl

private lemma binary_sum_subset_eq_zero_or_one {α : Type*} [Fintype α] {v : α → ℝ}
    (hbin : ∀ p, v p = 0 ∨ v p = 1) (hsum : ∑ p : α, v p = 1) (S : Finset α) :
    (∑ p ∈ S, v p) = 0 ∨ (∑ p ∈ S, v p) = 1 := by
  classical
  have hnn : ∀ p, 0 ≤ v p := fun p ↦ (hbin p).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one)
  have hex : ∃ p₀ : α, v p₀ ≠ 0 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun p _ ↦ hall p]
  obtain ⟨p₀, hp₀_ne⟩ := hex
  have hp₀ : v p₀ = 1 := (hbin p₀).resolve_left hp₀_ne
  have hother : ∀ p : α, p ≠ p₀ → v p = 0 := fun p hne ↦ by
    rcases hbin p with h | h
    · exact h
    · have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p₀, p} : Finset α))
        fun q _ _ ↦ hnn q
      rw [Finset.sum_pair hne.symm, hp₀, h, hsum] at hle; linarith
  by_cases hmem : p₀ ∈ S
  · refine Or.inr ?_
    rw [← Finset.add_sum_erase S v hmem, hp₀,
      Finset.sum_eq_zero fun p hp ↦ hother p (Finset.ne_of_mem_erase hp), add_zero]
  · exact Or.inl (Finset.sum_eq_zero fun p hp ↦ hother p (fun heq ↦ hmem (heq ▸ hp)))

/-- Every feasible solution `(x, Δ)` of a soft-capacity UFP projects on each arc `a` into the
mixed-binary single-arc capacity set `ufpArcCapBinary U.demand (U.cap a)`. -/
theorem ufp_feasible_arc_mem_binary {A K : Type*} {Paths : K → Type*}
    [Fintype K] [∀ k, Fintype (Paths k)] {U : SoftUFPInstance A K Paths}
    {x : ∀ k, Paths k → ℝ} {Δ : A → ℝ} (hfeas : U.IsUFPFeasible x Δ) (a : A) :
    (ufpArcFlow U x a, Δ a) ∈ ufpArcCapBinary U.demand (U.cap a) := by
  obtain ⟨hbin, hsum, hΔ, hcap⟩ := SoftUFPInstance.isUFPFeasible_iff.mp hfeas
  refine mem_ufpArcCapBinary_iff.mpr ⟨fun k ↦ ?_, hΔ a, ?_⟩
  · dsimp only; rw [ufpArcFlow_apply]
    exact binary_sum_subset_eq_zero_or_one (hbin k) (hsum k) _
  · have heq : (∑ k : K, ufpArcFlow U x a k * U.demand k) =
        ∑ k : K, ∑ p ∈ Finset.univ.filter (fun p ↦ U.usesArc k p a = true),
          x k p * U.demand k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [ufpArcFlow_apply, Finset.sum_mul]
    dsimp only; rw [heq]; exact hcap a

/-- Every feasible solution `(x, Δ)` of a soft-capacity UFP projects on each arc `a` into the
convexified single-arc capacity polyhedron `ufpArcCapPoly U.demand (U.cap a)`. -/
theorem ufp_feasible_arc_mem_poly {A K : Type*} {Paths : K → Type*}
    [Fintype K] [∀ k, Fintype (Paths k)] {U : SoftUFPInstance A K Paths}
    {x : ∀ k, Paths k → ℝ} {Δ : A → ℝ} (hfeas : U.IsUFPFeasible x Δ) (a : A) :
    (ufpArcFlow U x a, Δ a) ∈ ufpArcCapPoly U.demand (U.cap a) :=
  ufpArcCapBinary_subset_ufpArcCapPoly U.demand (U.cap a) (ufp_feasible_arc_mem_binary hfeas a)

private lemma ufp_cut_valid_on_poly_iff {K : Type*} [Fintype K] (D : K → ℝ) (ca : ℝ)
    (π : K → ℝ) (πo π0 : ℝ) :
    (∀ p ∈ ufpArcCapPoly D ca, π ⬝ᵥ p.1 + πo * p.2 ≤ π0) ↔
      ∀ p ∈ ufpArcCapBinary D ca, π ⬝ᵥ p.1 + πo * p.2 ≤ π0 := by
  refine ⟨fun h p hp ↦ h p (ufpArcCapBinary_subset_ufpArcCapPoly D ca hp), fun h p hp ↦ ?_⟩
  rw [ufpArcCapPoly_def] at hp
  let S : Set ((K → ℝ) × ℝ) := {q | π ⬝ᵥ q.1 + πo * q.2 ≤ π0}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
    change π ⬝ᵥ (a • x.1 + b • y.1) + πo * (a * x.2 + b * y.2) ≤ π0
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hx' : a * (π ⬝ᵥ x.1 + πo * x.2) ≤ a * π0 := mul_le_mul_of_nonneg_left hx ha
    have hy' : b * (π ⬝ᵥ y.1 + πo * y.2) ≤ b * π0 := mul_le_mul_of_nonneg_left hy hb
    linarith [show a * π0 + b * π0 = π0 by rw [← add_mul, hab, one_mul]]
  exact convexHull_min (fun q hq ↦ h q hq) hS_conv hp

/-- Counterexample to the literal reversed inequality `πo ≤ -1` in the UFP natural-normalization
separation subproblem: for a single commodity of demand `2` on an arc of capacity `1`, at
`(fCheck, oCheck) = (1, 0)` the decomposition dual `(D)` is feasible at `z = 1`, whereas every
scaled triple `(![2 * M], -M, M)` (`1 ≤ M`) is literally feasible with objective `M`, making the
literal separation subproblem unbounded above and violating weak duality with `(D)`. -/
theorem exists_ufp_nat_literal_counterexample :
    let D : Fin 1 → ℝ := ![2]
    let ca : ℝ := 1
    let Q₂ : Set ((Fin 1 → ℝ) × ℝ) := ufpArcCapPoly D ca
    let fCheck : Fin 1 → ℝ := ![1]
    let oCheck : ℝ := 0
    (∃ (pts : Fin 1 → (Fin 1 → ℝ) × ℝ) (lam : Fin 1 → ℝ),
      IsUFPNatDualFeasible Q₂ fCheck oCheck pts lam 1) ∧
    (∀ M : ℝ, 1 ≤ M →
      IsUFPNatSepFeasibleLiteral Q₂ ![2 * M] (-M) M ∧
      ufpNatSepObj fCheck oCheck ![2 * M] (-M) M = M) ∧
    ¬ BddAbove ((fun t : (Fin 1 → ℝ) × ℝ × ℝ ↦
        ufpNatSepObj fCheck oCheck t.1 t.2.1 t.2.2) ''
      {t | IsUFPNatSepFeasibleLiteral Q₂ t.1 t.2.1 t.2.2}) := by
  intro D ca Q₂ fCheck oCheck
  have hdual : ∃ (pts : Fin 1 → (Fin 1 → ℝ) × ℝ) (lam : Fin 1 → ℝ),
      IsUFPNatDualFeasible Q₂ fCheck oCheck pts lam 1 := by
    refine ⟨fun _ ↦ (![1], 1), fun _ ↦ 1, isUFPNatDualFeasible_iff.mpr
      ⟨fun _ ↦ ufpArcCapBinary_subset_ufpArcCapPoly D ca (mem_ufpArcCapBinary_iff.mpr
          ⟨fun k ↦ by fin_cases k; exact Or.inr rfl, zero_le_one, by norm_num [D, ca]⟩),
        fun _ ↦ zero_le_one, zero_le_one,
        by ext k; fin_cases k; simp [fCheck], by simp [oCheck], by simp⟩⟩
  have hray : ∀ M : ℝ, 1 ≤ M →
      IsUFPNatSepFeasibleLiteral Q₂ ![2 * M] (-M) M ∧
      ufpNatSepObj fCheck oCheck ![2 * M] (-M) M = M := fun M hM ↦ by
    refine ⟨isUFPNatSepFeasibleLiteral_iff.mpr ⟨(ufp_cut_valid_on_poly_iff D ca _ _ _).mpr
      fun p hp ↦ ?_, by linarith⟩, by simp [ufpNatSepObj_apply, fCheck, oCheck, dotProduct]; ring⟩
    obtain ⟨-, -, hcap⟩ := mem_ufpArcCapBinary_iff.mp hp
    simp only [D, ca, Fin.sum_univ_one, Matrix.cons_val_zero] at hcap
    simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]; nlinarith
  refine ⟨hdual, hray, ?_⟩
  rintro ⟨B, hB⟩
  let M : ℝ := max 1 (B + 1)
  have hle : M ≤ B := hB ⟨(![2 * M], -M, M), (hray M (le_max_left _ _)).1,
    (hray M (le_max_left _ _)).2⟩
  linarith [le_max_right 1 (B + 1)]

/-- Weak duality for the repaired UFP natural-normalization separation subproblem (`-1 ≤ πo`):
every feasible cut `(π, πo, π0)` has objective value at most the overflow increment `z` of any
feasible dual decomposition `(pts, lam, z)`. -/
theorem ufp_nat_weak_duality {K G : Type*} [Fintype K] [Fintype G]
    {Q₂ : Set ((K → ℝ) × ℝ)} {fCheck : K → ℝ} {oCheck : ℝ}
    {π : K → ℝ} {πo π0 : ℝ} {pts : G → (K → ℝ) × ℝ} {lam : G → ℝ} {z : ℝ}
    (hsep : IsUFPNatSepFeasibleRepaired Q₂ π πo π0)
    (hdual : IsUFPNatDualFeasible Q₂ fCheck oCheck pts lam z) :
    ufpNatSepObj fCheck oCheck π πo π0 ≤ z := by
  obtain ⟨hvalid, hπo⟩ := isUFPNatSepFeasibleRepaired_iff.mp hsep
  obtain ⟨hpts, hlam, hz, hf, ho, hsum⟩ := isUFPNatDualFeasible_iff.mp hdual
  have hdot : π ⬝ᵥ fCheck + πo * (oCheck + z) ≤ π0 := by
    calc π ⬝ᵥ fCheck + πo * (oCheck + z)
        = π ⬝ᵥ (∑ g : G, lam g • (pts g).1) + πo * (∑ g : G, lam g * (pts g).2) := by rw [hf, ho]
      _ = ∑ g : G, lam g * (π ⬝ᵥ (pts g).1 + πo * (pts g).2) := by
            rw [dotProduct_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun g _ ↦ by rw [dotProduct_smul, smul_eq_mul]; ring
      _ ≤ ∑ g : G, lam g * π0 := Finset.sum_le_sum fun g _ ↦
            mul_le_mul_of_nonneg_left (hvalid (pts g) (hpts g)) (hlam g)
      _ = π0 := by rw [← Finset.sum_mul, hsum, one_mul]
  rw [ufpNatSepObj_apply]; nlinarith

private lemma ufp_nat_prod_weights {K : Type*} [Fintype K] [DecidableEq K] (fCheck : K → ℝ)
    (hfCheck : ∀ k, fCheck k ∈ Set.Icc (0 : ℝ) 1) :
    let w : (K → Bool) → ℝ := fun b ↦ ∏ k : K, if b k then fCheck k else 1 - fCheck k
    (∀ b, 0 ≤ w b) ∧ (∑ b : K → Bool, w b = 1) ∧
    ∀ k₀ : K, ∑ b : K → Bool, w b * (if b k₀ then (1 : ℝ) else 0) = fCheck k₀ := by
  intro w
  have hw_nn : ∀ b, 0 ≤ w b := fun b ↦ Finset.prod_nonneg fun k _ ↦ by
    split_ifs
    · exact (hfCheck k).1
    · linarith [(hfCheck k).2]
  have hw_sum : ∑ b : K → Bool, w b = 1 := by
    rw [← Fintype.prod_sum (fun k (t : Bool) ↦ if t then fCheck k else 1 - fCheck k)]
    exact Finset.prod_eq_one fun k _ ↦ by simp
  refine ⟨hw_nn, hw_sum, fun k₀ ↦ ?_⟩
  let g : K → Bool → ℝ := fun k t ↦
    if k = k₀ then (if t then fCheck k else 0) else (if t then fCheck k else 1 - fCheck k)
  have hterm : ∀ b : K → Bool, w b * (if b k₀ then (1 : ℝ) else 0) = ∏ k : K, g k (b k) := by
    intro b; cases hbk : b k₀ with
    | true =>
      simp only [↓reduceIte, mul_one, w]
      exact Finset.prod_congr rfl fun k _ ↦ by
        by_cases hk : k = k₀
        · subst hk; simp [g, hbk]
        · simp [g, hk]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [g, hbk])).symm
  calc ∑ b : K → Bool, w b * (if b k₀ then (1 : ℝ) else 0)
      = ∑ b : K → Bool, ∏ k : K, g k (b k) := Finset.sum_congr rfl fun b _ ↦ hterm b
    _ = ∏ k : K, ∑ t : Bool, g k t := (Fintype.prod_sum g).symm
    _ = ∏ k : K, (if k = k₀ then fCheck k₀ else 1) := Finset.prod_congr rfl fun k _ ↦ by
          by_cases hk : k = k₀
          · subst hk; simp [g]
          · simp [g, hk]
    _ = fCheck k₀ := by simp

/-- Strong duality for the repaired UFP natural-normalization separation subproblem (`-1 ≤ πo`):
for every fractional arc flow vector `fCheck ∈ [0, 1]^K` and every `oCheck : ℝ`, there exist a
finite decomposition `(pts, lam, z)` feasible for `(D)` and a cut `(π, πo, π0)` feasible for the
repaired separation subproblem `(S)` achieving equal optimal value
`ufpNatSepObj fCheck oCheck π πo π0 = z`. -/
theorem ufp_nat_strong_duality {K : Type*} [Fintype K] (D : K → ℝ) (ca : ℝ)
    {fCheck : K → ℝ} (hfCheck : ∀ k, fCheck k ∈ Set.Icc (0 : ℝ) 1) (oCheck : ℝ) :
    ∃ (m : ℕ) (pts : Fin m → (K → ℝ) × ℝ) (lam : Fin m → ℝ) (z : ℝ)
      (π : K → ℝ) (πo π0 : ℝ),
      IsUFPNatDualFeasible (ufpArcCapPoly D ca) fCheck oCheck pts lam z ∧
      IsUFPNatSepFeasibleRepaired (ufpArcCapPoly D ca) π πo π0 ∧
      ufpNatSepObj fCheck oCheck π πo π0 = z ∧
      (∀ π' πo' π0', IsUFPNatSepFeasibleRepaired (ufpArcCapPoly D ca) π' πo' π0' →
        ufpNatSepObj fCheck oCheck π' πo' π0' ≤ ufpNatSepObj fCheck oCheck π πo π0) ∧
      (∀ (m' : ℕ) (pts' : Fin m' → (K → ℝ) × ℝ) (lam' : Fin m' → ℝ) (z' : ℝ),
        IsUFPNatDualFeasible (ufpArcCapPoly D ca) fCheck oCheck pts' lam' z' → z ≤ z') := by
  classical
  let fb : (K → Bool) → K → ℝ := fun b k ↦ if b k then 1 else 0
  let ob : (K → Bool) → ℝ := fun b ↦ max 0 ((∑ k : K, fb b k * D k) - ca)
  let A : Matrix (K ⊕ Fin 2) ((K → Bool) ⊕ Fin 2) ℝ := Matrix.of fun r col ↦ match r, col with
    | .inl k, .inl b => fb b k | .inl _, .inr _ => 0
    | .inr i, .inl b => if i = 0 then ob b else 1
    | .inr i, .inr j => if i = 0 then (if j = 0 then 1 else -1) else 0
  let bVec : K ⊕ Fin 2 → ℝ := Sum.elim fCheck ![oCheck, 1]
  let cVec : (K → Bool) ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) ![0, 1]
  have hA_inl (v : (K → Bool) ⊕ Fin 2 → ℝ) (k : K) :
      (A *ᵥ v) (.inl k) = ∑ b : K → Bool, v (.inl b) * fb b k := by
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hA_inr0 (v : (K → Bool) ⊕ Fin 2 → ℝ) :
      (A *ᵥ v) (.inr 0) = (∑ b : K → Bool, v (.inl b) * ob b) + v (.inr 0) - v (.inr 1) := by
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, ↓reduceIte,
      Fin.sum_univ_two, Fin.one_eq_zero_iff, Nat.succ_ne_self, one_mul, neg_mul]
    rw [show ∑ b : K → Bool, ob b * v (.inl b) = ∑ b : K → Bool, v (.inl b) * ob b from
      Finset.sum_congr rfl fun b _ ↦ mul_comm _ _]; ring
  have hA_inr1 (v : (K → Bool) ⊕ Fin 2 → ℝ) :
      (A *ᵥ v) (.inr 1) = ∑ b : K → Bool, v (.inl b) := by
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hP : ∃ u, LinearProgramming.IsPrimalFeasible A bVec u := by
    let w : (K → Bool) → ℝ := fun b ↦ ∏ k : K, if b k then fCheck k else 1 - fCheck k
    obtain ⟨hw_nn, hw_sum, hw_flow⟩ := ufp_nat_prod_weights fCheck hfCheck
    let S : ℝ := ∑ b : K → Bool, w b * ob b
    let r₀ : ℝ := max (oCheck - S) 0; let z₀ : ℝ := max (S - oCheck) 0
    have hrz : r₀ - z₀ = oCheck - S := by
      dsimp only [r₀, z₀]
      rcases le_total oCheck S with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    refine ⟨Sum.elim w ![r₀, z₀], funext fun row ↦ ?_,
      Sum.rec hw_nn (fun j ↦ by fin_cases j <;> simp [r₀, z₀])⟩
    rcases row with k | i
    · simpa [bVec] using (hA_inl _ k).trans (hw_flow k)
    · fin_cases i
      · have h0 := hA_inr0 (Sum.elim w ![r₀, z₀]); simp only [Sum.elim_inl, Sum.elim_inr,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        change (A *ᵥ Sum.elim w ![r₀, z₀]) (.inr 0) = oCheck; linarith
      · simpa [bVec] using (hA_inr1 _).trans hw_sum
  have hD : ∃ y, LinearProgramming.IsDualFeasible A cVec y := ⟨0, fun col ↦ by
    rcases col with b | j
    · simp [cVec]
    · fin_cases j <;> simp [cVec]⟩
  obtain ⟨u, y, hu_opt, hy_opt, hgap⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  have hu := hu_opt.isPrimalFeasible; have hy := hy_opt.isDualFeasible
  let r : ℝ := u (.inr 0); let z : ℝ := u (.inr 1)
  have hr_nn : 0 ≤ r := hu.nonneg (.inr 0); have hz_nn : 0 ≤ z := hu.nonneg (.inr 1)
  let e : Fin (Fintype.card (K → Bool)) ≃ (K → Bool) := (Fintype.equivFin (K → Bool)).symm
  let pts : Fin (Fintype.card (K → Bool)) → (K → ℝ) × ℝ := fun j ↦ (fb (e j), ob (e j) + r)
  let lam : Fin (Fintype.card (K → Bool)) → ℝ := fun j ↦ u (.inl (e j))
  have hlam_sum : ∑ j, lam j = 1 := by
    have h1 := (hA_inr1 u).symm.trans (congrFun hu.mulVec_eq (.inr 1))
    simpa [lam, bVec] using (Equiv.sum_comp e (fun b ↦ u (.inl b))).trans h1
  have hdual_feas : IsUFPNatDualFeasible (ufpArcCapPoly D ca) fCheck oCheck pts lam z := by
    refine isUFPNatDualFeasible_iff.mpr ⟨fun j ↦ ?_, fun j ↦ hu.nonneg (.inl (e j)), hz_nn,
      ?_, ?_, hlam_sum⟩
    · refine ufpArcCapBinary_subset_ufpArcCapPoly D ca (mem_ufpArcCapBinary_iff.mpr
        ⟨fun k ↦ by dsimp only [pts, fb]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl],
          add_nonneg (le_max_left _ _) hr_nn, ?_⟩)
      dsimp only [pts, ob]; linarith [le_max_right (0 : ℝ) ((∑ k : K, fb (e j) k * D k) - ca)]
    · ext k
      have hk := (hA_inl u k).symm.trans (congrFun hu.mulVec_eq (.inl k))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pts, lam]
      exact (Equiv.sum_comp e (fun b ↦ u (.inl b) * fb b k)).trans (by simpa [bVec] using hk)
    · have h0 := (hA_inr0 u).symm.trans (congrFun hu.mulVec_eq (.inr 0))
      simp only [bVec, Sum.elim_inr, Matrix.cons_val_zero] at h0
      calc ∑ j, lam j * (pts j).2
          = (∑ j, lam j * ob (e j)) + (∑ j, lam j) * r := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [pts]; ring
        _ = (∑ b : K → Bool, u (.inl b) * ob b) + r := by
              rw [Equiv.sum_comp e (fun b ↦ u (.inl b) * ob b), hlam_sum, one_mul]
        _ = oCheck + z := by dsimp only [r, z]; linarith
  let π : K → ℝ := fun k ↦ y (.inl k); let πo : ℝ := y (.inr 0); let π0 : ℝ := -y (.inr 1)
  have hπo_nonpos : πo ≤ 0 := by
    have h0 := hy.le (.inr 0)
    simp only [A, cVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inr, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self, zero_mul, Finset.sum_const_zero, zero_add, one_mul, add_zero,
      Matrix.cons_val_zero] at h0; exact h0
  have hπo_ge : -1 ≤ πo := by
    have h1 := hy.le (.inr 1)
    simp only [A, cVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inr, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul, add_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1; dsimp only [πo]; linarith
  have hsep_feas : IsUFPNatSepFeasibleRepaired (ufpArcCapPoly D ca) π πo π0 := by
    refine isUFPNatSepFeasibleRepaired_iff.mpr
      ⟨(ufp_cut_valid_on_poly_iff D ca π πo π0).mpr fun p hp ↦ ?_, hπo_ge⟩
    obtain ⟨hbin, ho_nn, hcap⟩ := mem_ufpArcCapBinary_iff.mp hp
    let b : K → Bool := fun k ↦ decide (p.1 k = 1)
    have hfb : fb b = p.1 := funext fun k ↦ by rcases hbin k with hk | hk <;> simp [fb, b, hk]
    have hob_le : ob b ≤ p.2 := max_le ho_nn (by rw [hfb]; linarith)
    have hb := hy.le (.inl b)
    simp only [A, cVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self, one_mul] at hb
    rw [← hfb, show π ⬝ᵥ fb b = ∑ k : K, fb b k * y (.inl k) from
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]
    linarith [mul_le_mul_of_nonpos_left hob_le hπo_nonpos]
  have hobj_eq : ufpNatSepObj fCheck oCheck π πo π0 = z := by
    have hcu : cVec ⬝ᵥ u = z := by
      simp [cVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, z]
    have hby : bVec ⬝ᵥ y = ufpNatSepObj fCheck oCheck π πo π0 := by
      rw [ufpNatSepObj_apply]
      simp only [bVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, π, πo, π0]
      rw [show ∑ k : K, fCheck k * y (.inl k) = ∑ k : K, y (.inl k) * fCheck k from
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]; ring
    linarith
  exact ⟨Fintype.card (K → Bool), pts, lam, z, π, πo, π0, hdual_feas, hsep_feas, hobj_eq,
    fun π' πo' π0' hsep' ↦ (ufp_nat_weak_duality hsep' hdual_feas).trans_eq hobj_eq.symm,
    fun _ _ _ _ hdual' ↦ hobj_eq ▸ ufp_nat_weak_duality hsep_feas hdual'⟩

end UFPNaturalNormalization

/-! ### 3. Büther–Briskorn two-knapsack oracle reduction -/

section UFPKnapsackReduction

variable {K : Type*} [Fintype K]

/-- First case of the Büther–Briskorn 0-1 knapsack disjunction: binary commodity selection
`f ∈ {0, 1}^K` respecting the arc capacity `∑ k, f k * D k ≤ ca`. -/
def IsUFPKnapsackCase1 (D : K → ℝ) (ca : ℝ) (f : K → ℝ) : Prop :=
  (∀ k, f k = 0 ∨ f k = 1) ∧ (∑ k, f k * D k) ≤ ca
lemma isUFPKnapsackCase1_def (D : K → ℝ) (ca : ℝ) (f : K → ℝ) :
    IsUFPKnapsackCase1 D ca f = ((∀ k, f k = 0 ∨ f k = 1) ∧ (∑ k, f k * D k) ≤ ca) := by rfl
@[simp, grind =] lemma isUFPKnapsackCase1_iff {D : K → ℝ} {ca : ℝ} {f : K → ℝ} :
    IsUFPKnapsackCase1 D ca f ↔ (∀ k, f k = 0 ∨ f k = 1) ∧ (∑ k, f k * D k) ≤ ca := by rfl

/-- Second case of the Büther–Briskorn 0-1 knapsack disjunction in complemented variables
`fBar k = 1 - f k`: `fBar ∈ {0, 1}^K` with `∑ k, fBar k * D k ≤ (∑ k, D k) - ca`. -/
def IsUFPKnapsackCase2 (D : K → ℝ) (ca : ℝ) (fBar : K → ℝ) : Prop :=
  (∀ k, fBar k = 0 ∨ fBar k = 1) ∧ (∑ k, fBar k * D k) ≤ (∑ k, D k) - ca
lemma isUFPKnapsackCase2_def (D : K → ℝ) (ca : ℝ) (fBar : K → ℝ) :
    IsUFPKnapsackCase2 D ca fBar =
      ((∀ k, fBar k = 0 ∨ fBar k = 1) ∧ (∑ k, fBar k * D k) ≤ (∑ k, D k) - ca) := by rfl
@[simp, grind =] lemma isUFPKnapsackCase2_iff {D : K → ℝ} {ca : ℝ} {fBar : K → ℝ} :
    IsUFPKnapsackCase2 D ca fBar ↔
      (∀ k, fBar k = 0 ∨ fBar k = 1) ∧ (∑ k, fBar k * D k) ≤ (∑ k, D k) - ca := by rfl

/-- Repaired constant term `∑ k, (π k - πo * D k) + πo * ca` in the second 0-1 knapsack
reformulation of the UFP oracle. -/
def ufpKnapsackConstRepaired (π : K → ℝ) (πo : ℝ) (D : K → ℝ) (ca : ℝ) : ℝ :=
  (∑ k, (π k - πo * D k)) + πo * ca
lemma ufpKnapsackConstRepaired_def (π : K → ℝ) (πo : ℝ) (D : K → ℝ) (ca : ℝ) :
    ufpKnapsackConstRepaired π πo D ca = (∑ k, (π k - πo * D k)) + πo * ca := by rfl
@[simp, grind =] lemma ufpKnapsackConstRepaired_apply (π : K → ℝ) (πo : ℝ) (D : K → ℝ) (ca : ℝ) :
    ufpKnapsackConstRepaired π πo D ca = (∑ k, (π k - πo * D k)) + πo * ca := by rfl

/-- Literal constant term `∑ k, (π k - πo * D k) - πo * ca` printed with a negated capacity term
in the complementary knapsack reformulation. -/
def ufpKnapsackConstLiteral (π : K → ℝ) (πo : ℝ) (D : K → ℝ) (ca : ℝ) : ℝ :=
  (∑ k, (π k - πo * D k)) - πo * ca
lemma ufpKnapsackConstLiteral_def (π : K → ℝ) (πo : ℝ) (D : K → ℝ) (ca : ℝ) :
    ufpKnapsackConstLiteral π πo D ca = (∑ k, (π k - πo * D k)) - πo * ca := by rfl
@[simp, grind =] lemma ufpKnapsackConstLiteral_apply (π : K → ℝ) (πo : ℝ) (D : K → ℝ) (ca : ℝ) :
    ufpKnapsackConstLiteral π πo D ca = (∑ k, (π k - πo * D k)) - πo * ca := by rfl

/-- Objective function `(∑ k, (πo * D k - π k) * fBar k) + ufpKnapsackConstRepaired π πo D ca`
of the second 0-1 knapsack subproblem. -/
def ufpKnapsackCase2Obj (π : K → ℝ) (πo : ℝ) (D : K → ℝ) (ca : ℝ) (fBar : K → ℝ) : ℝ :=
  (∑ k, (πo * D k - π k) * fBar k) + ufpKnapsackConstRepaired π πo D ca
lemma ufpKnapsackCase2Obj_def (π : K → ℝ) (πo : ℝ) (D : K → ℝ) (ca : ℝ) (fBar : K → ℝ) :
    ufpKnapsackCase2Obj π πo D ca fBar =
      (∑ k, (πo * D k - π k) * fBar k) + ufpKnapsackConstRepaired π πo D ca := by rfl
@[simp, grind =] lemma ufpKnapsackCase2Obj_apply (π : K → ℝ) (πo : ℝ) (D : K → ℝ) (ca : ℝ)
    (fBar : K → ℝ) :
    ufpKnapsackCase2Obj π πo D ca fBar =
      (∑ k, (πo * D k - π k) * fBar k) + ufpKnapsackConstRepaired π πo D ca := by rfl

/-- Counterexample to the literal constant sign `- πo * ca` in the complementary knapsack
reformulation: for a single commodity (`D = ![5]`, `ca = 2`, `π = ![1]`, `πo = 1`, `f = ![1]`,
`o = 3`, `fBar = ![0]`), the true oracle objective is `-2` (matching `+ πo * ca`), whereas the
literal constant `- πo * ca` gives `-6`. -/
theorem exists_ufp_knapsack_constant_counterexample :
    let D : Fin 1 → ℝ := ![5]; let ca : ℝ := 2; let π : Fin 1 → ℝ := ![1]
    let πo : ℝ := 1; let f : Fin 1 → ℝ := ![1]; let o : ℝ := 3; let fBar : Fin 1 → ℝ := ![0]
    IsUFPKnapsackFeasible D ca f o ∧ ca ≤ ∑ k, f k * D k ∧ o = (∑ k, f k * D k) - ca ∧
    (∀ k, fBar k = 1 - f k) ∧ IsUFPKnapsackCase2 D ca fBar ∧ ufpKnapsackObj π πo f o = -2 ∧
    (∑ k, (πo * D k - π k) * fBar k) + ufpKnapsackConstLiteral π πo D ca = -6 ∧
    (∑ k, (πo * D k - π k) * fBar k) + ufpKnapsackConstLiteral π πo D ca ≠
      ufpKnapsackObj π πo f o ∧
    ufpKnapsackCase2Obj π πo D ca fBar = ufpKnapsackObj π πo f o := by
  intro D ca π πo f o fBar
  refine ⟨isUFPKnapsackFeasible_iff.mpr ⟨fun k ↦ by fin_cases k; exact Or.inr rfl,
      by norm_num [o], by norm_num [D, ca, f, o, Fin.sum_univ_one]⟩,
    by norm_num [D, ca, f, Fin.sum_univ_one], by norm_num [D, ca, f, o, Fin.sum_univ_one],
    fun k ↦ by fin_cases k; norm_num [f, fBar],
    isUFPKnapsackCase2_iff.mpr ⟨fun k ↦ by fin_cases k; exact Or.inl rfl,
      by norm_num [D, ca, fBar, Fin.sum_univ_one]⟩,
    by norm_num [ufpKnapsackObj_apply, π, πo, f, o, dotProduct, Fin.sum_univ_one],
    by norm_num [ufpKnapsackConstLiteral_apply, D, ca, π, πo, fBar, Fin.sum_univ_one],
    by norm_num [ufpKnapsackConstLiteral_apply, ufpKnapsackObj_apply, D, ca, π, πo, f, o, fBar,
      dotProduct, Fin.sum_univ_one],
    by norm_num [ufpKnapsackCase2Obj_apply, ufpKnapsackConstRepaired_apply, ufpKnapsackObj_apply,
      D, ca, π, πo, f, o, fBar, dotProduct, Fin.sum_univ_one]⟩

/-- Exact identity for the second knapsack case under `o = (∑ k, f k * D k) - ca` and
complemented variables `fBar k = 1 - f k`. -/
theorem ufp_knapsack_case2_identity (π D : K → ℝ) (πo ca : ℝ) {f fBar : K → ℝ} {o : ℝ}
    (hfBar : ∀ k, fBar k = 1 - f k) (ho : o = (∑ k, f k * D k) - ca) :
    ufpKnapsackObj π πo f o = ufpKnapsackCase2Obj π πo D ca fBar := by
  rw [ufpKnapsackObj_apply, ufpKnapsackCase2Obj_apply, ufpKnapsackConstRepaired_apply, ho,
    dotProduct, mul_sub, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  have hsum : (∑ k : K, ((πo * D k - π k) * fBar k + (π k - πo * D k))) =
      (∑ k : K, π k * f k) - ∑ k : K, πo * (f k * D k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hfBar k]; ring
  rw [hsum]; ring

/-- Büther–Briskorn two-knapsack equivalence for `0 ≤ πo`: every feasible UFP oracle point is
dominated by Case 1 or Case 2, both cases embed with exact objectives, upper bounds agree, and
the oracle supremum equals the supremum of the union of the two knapsack objective images. -/
theorem ufp_knapsack_two_case_equivalence (D π : K → ℝ) (ca πo : ℝ) (hπo : 0 ≤ πo) :
    (∀ f o, IsUFPKnapsackFeasible D ca f o →
      (IsUFPKnapsackCase1 D ca f ∧ ufpKnapsackObj π πo f o ≤ π ⬝ᵥ f) ∨
      (IsUFPKnapsackCase2 D ca (fun k ↦ 1 - f k) ∧
        ufpKnapsackObj π πo f o ≤ ufpKnapsackCase2Obj π πo D ca (fun k ↦ 1 - f k))) ∧
    (∀ f, IsUFPKnapsackCase1 D ca f →
      IsUFPKnapsackFeasible D ca f 0 ∧ ufpKnapsackObj π πo f 0 = π ⬝ᵥ f) ∧
    (∀ fBar, IsUFPKnapsackCase2 D ca fBar →
      let f : K → ℝ := fun k ↦ 1 - fBar k; let o : ℝ := (∑ k, f k * D k) - ca
      IsUFPKnapsackFeasible D ca f o ∧
        ufpKnapsackObj π πo f o = ufpKnapsackCase2Obj π πo D ca fBar) ∧
    (∀ M : ℝ,
      (∀ f o, IsUFPKnapsackFeasible D ca f o → ufpKnapsackObj π πo f o ≤ M) ↔
      (∀ f, IsUFPKnapsackCase1 D ca f → π ⬝ᵥ f ≤ M) ∧
      (∀ fBar, IsUFPKnapsackCase2 D ca fBar → ufpKnapsackCase2Obj π πo D ca fBar ≤ M)) ∧
    sSup ((fun p : (K → ℝ) × ℝ ↦ ufpKnapsackObj π πo p.1 p.2) ''
        {p | IsUFPKnapsackFeasible D ca p.1 p.2}) =
      sSup (((fun f ↦ π ⬝ᵥ f) '' {f | IsUFPKnapsackCase1 D ca f}) ∪
        ((fun fBar ↦ ufpKnapsackCase2Obj π πo D ca fBar) ''
          {fBar | IsUFPKnapsackCase2 D ca fBar})) := by
  have hcomp_bin : ∀ {g : K → ℝ}, (∀ k, g k = 0 ∨ g k = 1) →
      ∀ k, (1 - g k) = 0 ∨ (1 - g k) = 1 := fun hg k ↦
    (hg k).elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith))
  have hcomp_sum : ∀ g : K → ℝ,
      (∑ k : K, (1 - g k) * D k) = (∑ k : K, D k) - ∑ k : K, g k * D k := fun g ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdom : ∀ f o, IsUFPKnapsackFeasible D ca f o →
      (IsUFPKnapsackCase1 D ca f ∧ ufpKnapsackObj π πo f o ≤ π ⬝ᵥ f) ∨
      (IsUFPKnapsackCase2 D ca (fun k ↦ 1 - f k) ∧
        ufpKnapsackObj π πo f o ≤ ufpKnapsackCase2Obj π πo D ca (fun k ↦ 1 - f k)) := by
    intro f o hfeas
    obtain ⟨hbin, ho, hcap⟩ := isUFPKnapsackFeasible_iff.mp hfeas
    rcases le_total (∑ k : K, f k * D k) ca with hle | hge
    · exact Or.inl ⟨isUFPKnapsackCase1_iff.mpr ⟨hbin, hle⟩,
        by rw [ufpKnapsackObj_apply]; nlinarith⟩
    · refine Or.inr ⟨isUFPKnapsackCase2_iff.mpr ⟨hcomp_bin hbin, by rw [hcomp_sum]; linarith⟩, ?_⟩
      rw [← ufp_knapsack_case2_identity π D πo ca (fun _ ↦ rfl) rfl,
        ufpKnapsackObj_apply, ufpKnapsackObj_apply]; nlinarith
  have hemb1 : ∀ f, IsUFPKnapsackCase1 D ca f →
      IsUFPKnapsackFeasible D ca f 0 ∧ ufpKnapsackObj π πo f 0 = π ⬝ᵥ f := fun f hf ↦ by
    obtain ⟨hbin, hle⟩ := isUFPKnapsackCase1_iff.mp hf
    exact ⟨isUFPKnapsackFeasible_iff.mpr ⟨hbin, le_rfl, by linarith⟩,
      by simp [ufpKnapsackObj_apply]⟩
  have hemb2 : ∀ fBar, IsUFPKnapsackCase2 D ca fBar →
      let f : K → ℝ := fun k ↦ 1 - fBar k; let o : ℝ := (∑ k, f k * D k) - ca
      IsUFPKnapsackFeasible D ca f o ∧
        ufpKnapsackObj π πo f o = ufpKnapsackCase2Obj π πo D ca fBar := by
    intro fBar hfBar f o
    obtain ⟨hbin, hle⟩ := isUFPKnapsackCase2_iff.mp hfBar
    have hsum_f : (∑ k : K, f k * D k) = (∑ k : K, D k) - ∑ k : K, fBar k * D k := hcomp_sum fBar
    exact ⟨isUFPKnapsackFeasible_iff.mpr ⟨hcomp_bin hbin, by dsimp only [o]; linarith,
        by dsimp only [o]; linarith⟩,
      ufp_knapsack_case2_identity π D πo ca (fun k ↦ by dsimp only [f]; ring) rfl⟩
  have hiff : ∀ M : ℝ,
      (∀ f o, IsUFPKnapsackFeasible D ca f o → ufpKnapsackObj π πo f o ≤ M) ↔
      (∀ f, IsUFPKnapsackCase1 D ca f → π ⬝ᵥ f ≤ M) ∧
      (∀ fBar, IsUFPKnapsackCase2 D ca fBar → ufpKnapsackCase2Obj π πo D ca fBar ≤ M) := by
    intro M
    refine ⟨fun h ↦ ⟨fun f hf ↦ ?_, fun fBar hfBar ↦ ?_⟩, fun ⟨h1, h2⟩ f o hfeas ↦ ?_⟩
    · obtain ⟨hf0, heq⟩ := hemb1 f hf; exact heq ▸ h f 0 hf0
    · obtain ⟨hfo, heq⟩ := hemb2 fBar hfBar; exact heq ▸ h _ _ hfo
    · rcases hdom f o hfeas with ⟨hc1, hle⟩ | ⟨hc2, hle⟩
      · exact hle.trans (h1 f hc1)
      · exact hle.trans (h2 _ hc2)
  refine ⟨hdom, hemb1, hemb2, hiff, ?_⟩
  let Sfull : Set ℝ := (fun p : (K → ℝ) × ℝ ↦ ufpKnapsackObj π πo p.1 p.2) ''
    {p | IsUFPKnapsackFeasible D ca p.1 p.2}
  let Ssplit : Set ℝ := ((fun f ↦ π ⬝ᵥ f) '' {f | IsUFPKnapsackCase1 D ca f}) ∪
    ((fun fBar ↦ ufpKnapsackCase2Obj π πo D ca fBar) '' {fBar | IsUFPKnapsackCase2 D ca fBar})
  obtain ⟨p₀, hp₀⟩ := ufpArcCapBinary_nonempty D ca
  have hp₀' : IsUFPKnapsackFeasible D ca p₀.1 p₀.2 :=
    (isUFPKnapsackFeasible_def D ca p₀.1 p₀.2).mpr hp₀
  have hne_full : Sfull.Nonempty := ⟨ufpKnapsackObj π πo p₀.1 p₀.2, p₀, hp₀', rfl⟩
  have hne_split : Ssplit.Nonempty :=
    (hdom p₀.1 p₀.2 hp₀').elim (fun ⟨hc1, _⟩ ↦ ⟨π ⬝ᵥ p₀.1, Or.inl ⟨p₀.1, hc1, rfl⟩⟩)
      fun ⟨hc2, _⟩ ↦ ⟨ufpKnapsackCase2Obj π πo D ca (fun k ↦ 1 - p₀.1 k), Or.inr ⟨_, hc2, rfl⟩⟩
  have hbdd_full : BddAbove Sfull := ⟨∑ k : K, |π k|, by
    rintro _ ⟨⟨f, o⟩, hfeas, rfl⟩
    change IsUFPKnapsackFeasible D ca f o at hfeas
    obtain ⟨hbin, ho, -⟩ := isUFPKnapsackFeasible_iff.mp hfeas
    dsimp only; rw [ufpKnapsackObj_apply, dotProduct]
    have h1 : (∑ k : K, π k * f k) ≤ ∑ k : K, |π k| := Finset.sum_le_sum fun k _ ↦ by
      rcases hbin k with hk | hk
      · rw [hk, mul_zero]; exact abs_nonneg _
      · rw [hk, mul_one]; exact le_abs_self _
    nlinarith⟩
  have hsub : Ssplit ⊆ Sfull := by
    rintro y (⟨f, hf, rfl⟩ | ⟨fBar, hfBar, rfl⟩)
    · obtain ⟨hf0, heq⟩ := hemb1 f hf; exact ⟨(f, 0), hf0, heq⟩
    · obtain ⟨hfo, heq⟩ := hemb2 fBar hfBar; exact ⟨(_, _), hfo, heq⟩
  have hbdd_split : BddAbove Ssplit := hbdd_full.mono hsub
  refine le_antisymm (csSup_le hne_full ?_) (csSup_le_csSup hbdd_full hne_split hsub)
  rintro _ ⟨⟨f, o⟩, hfeas, rfl⟩
  rcases hdom f o hfeas with ⟨hc1, hle⟩ | ⟨hc2, hle⟩
  · exact hle.trans (le_csSup hbdd_split (Or.inl ⟨f, hc1, rfl⟩))
  · exact hle.trans (le_csSup hbdd_split (Or.inr ⟨_, hc2, rfl⟩))

/-- Unboundedness of the UFP knapsack oracle when `πo < 0` along the ray `(0, o)`. -/
theorem ufp_knapsack_unbounded_of_neg (D π : K → ℝ) (ca πo : ℝ) (hπo : πo < 0) :
    ¬ BddAbove ((fun p : (K → ℝ) × ℝ ↦ ufpKnapsackObj π πo p.1 p.2) ''
      {p | IsUFPKnapsackFeasible D ca p.1 p.2}) := by
  rintro ⟨M, hM⟩
  have hneg : 0 < -πo := by linarith
  let o : ℝ := max (max 0 (-ca)) ((M + 1) / (-πo))
  have ho_ca : -ca ≤ o := (le_max_right 0 (-ca)).trans (le_max_left _ _)
  have hfeas : IsUFPKnapsackFeasible D ca 0 o := isUFPKnapsackFeasible_iff.mpr
    ⟨fun _ ↦ Or.inl rfl, (le_max_left 0 (-ca)).trans (le_max_left _ _), by simp; linarith⟩
  have hle : ufpKnapsackObj π πo 0 o ≤ M := hM ⟨(0, o), hfeas, rfl⟩
  have hval : ufpKnapsackObj π πo 0 o = (-πo) * o := by
    rw [ufpKnapsackObj_apply, dotProduct_zero]; ring
  have hge : M + 1 ≤ (-πo) * o := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (max 0 (-ca)) ((M + 1) / (-πo))) hneg.le
    rwa [mul_div_cancel₀ _ hneg.ne'] at h1
  linarith

end UFPKnapsackReduction

/-! ### 4. Dimensionality reduction and sequential lifting -/

section DimensionalityReductionAndLifting

/-- Reduced sub-polyhedron `Q₂^f(xCheck)` obtained by fixing every coordinate `i` where `xCheck i`
already attains a binary bound `0` or `1`. -/
def reducedSubpoly {n : Type*} (Q₂ : Set (n → ℝ)) (xCheck : n → ℝ) : Set (n → ℝ) :=
  {x ∈ Q₂ | ∀ i, xCheck i = 0 ∨ xCheck i = 1 → x i = xCheck i}
lemma reducedSubpoly_def {n : Type*} (Q₂ : Set (n → ℝ)) (xCheck : n → ℝ) :
    reducedSubpoly Q₂ xCheck =
      {x ∈ Q₂ | ∀ i, xCheck i = 0 ∨ xCheck i = 1 → x i = xCheck i} := by rfl
@[simp, grind =] lemma mem_reducedSubpoly_iff {n : Type*} {Q₂ : Set (n → ℝ)} {xCheck x : n → ℝ} :
    x ∈ reducedSubpoly Q₂ xCheck ↔
      x ∈ Q₂ ∧ ∀ i, xCheck i = 0 ∨ xCheck i = 1 → x i = xCheck i := by rfl

/-- The reduced sub-polyhedron `reducedSubpoly Q₂ xCheck` is contained in `Q₂`. -/
theorem reducedSubpoly_subset {n : Type*} {Q₂ : Set (n → ℝ)} {xCheck : n → ℝ} :
    reducedSubpoly Q₂ xCheck ⊆ Q₂ := fun _ hx ↦ (mem_reducedSubpoly_iff.mp hx).1

/-- `xCheck` belongs to `Q₂` if and only if it belongs to `reducedSubpoly Q₂ xCheck`. -/
theorem mem_q2_iff_mem_reducedSubpoly {n : Type*} {Q₂ : Set (n → ℝ)} {xCheck : n → ℝ} :
    xCheck ∈ Q₂ ↔ xCheck ∈ reducedSubpoly Q₂ xCheck :=
  ⟨fun hx ↦ mem_reducedSubpoly_iff.mpr ⟨hx, fun _ _ ↦ rfl⟩, fun hx ↦ reducedSubpoly_subset hx⟩

/-- Dimensionality reduction preserves convexity. -/
theorem convex_reducedSubpoly {n : Type*} {Q₂ : Set (n → ℝ)} (hQ₂ : Convex ℝ Q₂)
    (xCheck : n → ℝ) : Convex ℝ (reducedSubpoly Q₂ xCheck) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hxQ, hxf⟩ := mem_reducedSubpoly_iff.mp hx
  obtain ⟨hyQ, hyf⟩ := mem_reducedSubpoly_iff.mp hy
  refine mem_reducedSubpoly_iff.mpr ⟨hQ₂ hxQ hyQ ha hb hab, fun i hi ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxf i hi, hyf i hi]
  rw [← add_mul, hab, one_mul]

/-- Dimensionality reduction preserves closedness. -/
theorem isClosed_reducedSubpoly {n : Type*} {Q₂ : Set (n → ℝ)} (hQ₂ : IsClosed Q₂)
    (xCheck : n → ℝ) : IsClosed (reducedSubpoly Q₂ xCheck) := by
  have heq : reducedSubpoly Q₂ xCheck =
      Q₂ ∩ ⋂ i : n, ⋂ (_ : xCheck i = 0 ∨ xCheck i = 1), {x : n → ℝ | x i = xCheck i} := by
    ext x; simp [mem_reducedSubpoly_iff]
  rw [heq]
  exact hQ₂.inter (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply i) continuous_const)

/-- When `Q₂` is a compact convex polyhedron in finite-dimensional coordinate space and
`reducedSubpoly Q₂ xCheck` is nonempty, `reducedSubpoly Q₂ xCheck` is a compact polyhedron. -/
theorem isCompactPolyhedron_reducedSubpoly {n : Type*} [Finite n] {Q₂ : Set (n → ℝ)}
    {xCheck : n → ℝ} (hQ₂ : Convex.IsCompactPolyhedron Q₂)
    (hne : (reducedSubpoly Q₂ xCheck).Nonempty) :
    Convex.IsCompactPolyhedron (reducedSubpoly Q₂ xCheck) := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨-, hcomp, r, l, c, hQeq⟩ := Convex.isCompactPolyhedron_iff_exists_halfspace.mp hQ₂
  have hcomp_red : IsCompact (reducedSubpoly Q₂ xCheck) :=
    hcomp.of_isClosed_subset (isClosed_reducedSubpoly hQ₂.isClosed xCheck) reducedSubpoly_subset
  let S : Finset n := Finset.univ.filter (fun i ↦ xCheck i = 0 ∨ xCheck i = 1)
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let proj : n → StrongDual ℝ (n → ℝ) := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i
  let idxType := Fin r ⊕ Fin S.card ⊕ Fin S.card
  let eIdx : Fin (Fintype.card idxType) ≃ idxType := (Fintype.equivFin idxType).symm
  let l' : idxType → StrongDual ℝ (n → ℝ) := fun idx ↦ match idx with
    | .inl k => l k | .inr (.inl j) => proj (eS j).1 | .inr (.inr j) => -(proj (eS j).1)
  let c' : idxType → ℝ := fun idx ↦ match idx with
    | .inl k => c k | .inr (.inl j) => xCheck (eS j).1 | .inr (.inr j) => -xCheck (eS j).1
  refine Convex.isCompactPolyhedron_iff_exists_halfspace.mpr
    ⟨hne, hcomp_red, Fintype.card idxType, fun t ↦ l' (eIdx t), fun t ↦ c' (eIdx t), ?_⟩
  ext x
  simp only [mem_reducedSubpoly_iff, Set.mem_iInter,
    ContinuousLinearMap.mem_supportingHalfspace_iff]
  constructor
  · rintro ⟨hxQ, hfix⟩ t
    rw [hQeq] at hxQ
    simp only [Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff] at hxQ
    rcases eIdx t with k | j | j
    · exact hxQ k
    · have hi := (Finset.mem_filter.mp (eS j).2).2
      simp only [l', c', proj, ContinuousLinearMap.proj_apply, hfix _ hi, le_rfl]
    · have hi := (Finset.mem_filter.mp (eS j).2).2
      simp only [l', c', proj, neg_apply, ContinuousLinearMap.proj_apply, hfix _ hi, le_rfl]
  · intro hall
    have hidx : ∀ idx : idxType, l' idx x ≤ c' idx := fun idx ↦ by
      simpa using hall (eIdx.symm idx)
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hQeq]; simp only [Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff]
      intro k; exact hidx (.inl k)
    · let j : Fin S.card := eS.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hj1 := hidx (.inr (.inl j)); have hj2 := hidx (.inr (.inr j))
      simp only [l', c', proj, j, Equiv.apply_symm_apply, ContinuousLinearMap.proj_apply,
        neg_apply] at hj1 hj2; linarith

/-- Strict separability equivalence under dimensionality reduction for closed convex `Q₂`. -/
theorem separable_q2_iff_separable_reducedSubpoly {n : Type*} [Fintype n] {Q₂ : Set (n → ℝ)}
    (hQ_closed : IsClosed Q₂) (hQ_conv : Convex ℝ Q₂) (xCheck : n → ℝ) :
    (∃ cut : Optimization.LinearCut n, IsSepCutFeasible Q₂ cut ∧ 0 < sepObj xCheck cut) ↔
      ∃ cut : Optimization.LinearCut n,
        IsSepCutFeasible (reducedSubpoly Q₂ xCheck) cut ∧ 0 < sepObj xCheck cut := by
  constructor
  · rintro ⟨cut, hfeas, hpos⟩
    exact ⟨cut, isSepCutFeasible_iff.mpr fun x hx ↦
      isSepCutFeasible_iff.mp hfeas x (reducedSubpoly_subset hx), hpos⟩
  · rintro ⟨cut, hfeas, hpos⟩
    have hx_not : xCheck ∉ Q₂ := fun hxQ ↦ by
      have hle := isSepCutFeasible_iff.mp hfeas xCheck (mem_q2_iff_mem_reducedSubpoly.mp hxQ)
      rw [sepObj_apply] at hpos; linarith
    exact exists_separating_cut_of_notMem_closed_convex hQ_closed hQ_conv hx_not

/-- Sequential lifting of `cut` valid on `{x ∈ Q₂ | x j = 1}` to right-hand side `γ₀` by updating
coordinate `j` to `γ₀ + cut.coeff j - cut.rhs`. -/
def liftCut {n : Type*} [DecidableEq n] (j : n) (cut : Optimization.LinearCut n) (γ₀ : ℝ) :
    Optimization.LinearCut n :=
  ⟨Function.update cut.coeff j (γ₀ + cut.coeff j - cut.rhs), γ₀⟩
lemma liftCut_def {n : Type*} [DecidableEq n] (j : n) (cut : Optimization.LinearCut n) (γ₀ : ℝ) :
    liftCut j cut γ₀ = ⟨Function.update cut.coeff j (γ₀ + cut.coeff j - cut.rhs), γ₀⟩ := by rfl
@[simp, grind =] lemma liftCut_coeff {n : Type*} [DecidableEq n] (j : n)
    (cut : Optimization.LinearCut n) (γ₀ : ℝ) :
    (liftCut j cut γ₀).coeff = Function.update cut.coeff j (γ₀ + cut.coeff j - cut.rhs) := by rfl
@[simp, grind =] lemma liftCut_rhs {n : Type*} [DecidableEq n] (j : n)
    (cut : Optimization.LinearCut n) (γ₀ : ℝ) : (liftCut j cut γ₀).rhs = γ₀ := by rfl

/-- Evaluation formula for a lifted cut at any vector `x : n → ℝ`. -/
theorem liftCut_dotProduct {n : Type*} [Fintype n] [DecidableEq n] (j : n)
    (cut : Optimization.LinearCut n) (γ₀ : ℝ) (x : n → ℝ) :
    (liftCut j cut γ₀).coeff ⬝ᵥ x = cut.coeff ⬝ᵥ x + (γ₀ - cut.rhs) * x j := by
  have hvec : (liftCut j cut γ₀).coeff = cut.coeff + (γ₀ - cut.rhs) • Pi.single j (1 : ℝ) := by
    ext i
    rw [liftCut_coeff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_apply,
      Pi.single_apply]
    split_ifs
    · subst_vars; ring
    · ring
  rw [hvec, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]

/-- The lifted cut agrees identically with `cut` on the hyperplane `{x | x j = 1}`. -/
theorem liftCut_eq_on_one {n : Type*} [Fintype n] [DecidableEq n] (j : n)
    (cut : Optimization.LinearCut n) (γ₀ : ℝ) {x : n → ℝ} (hx : x j = 1) :
    (liftCut j cut γ₀).coeff ⬝ᵥ x - (liftCut j cut γ₀).rhs = cut.coeff ⬝ᵥ x - cut.rhs := by
  rw [liftCut_dotProduct, liftCut_rhs, hx]; ring

/-- Exact algebraic characterization of sequential lifting: `cut'` agrees with `cut` on
`{x | x j = 1}` if and only if `cut' = liftCut j cut cut'.rhs`. -/
theorem liftCut_characterization {n : Type*} [Fintype n] [DecidableEq n] (j : n)
    (cut cut' : Optimization.LinearCut n) :
    (∀ x : n → ℝ, x j = 1 → cut'.coeff ⬝ᵥ x - cut'.rhs = cut.coeff ⬝ᵥ x - cut.rhs) ↔
      cut' = liftCut j cut cut'.rhs := by
  constructor
  · intro h
    have hej : cut'.coeff j - cut'.rhs = cut.coeff j - cut.rhs := by
      simpa [dotProduct_single] using h (Pi.single j 1) (by simp)
    have hcoeff : cut'.coeff =
        Function.update cut.coeff j (cut'.rhs + cut.coeff j - cut.rhs) := by
      ext i; rw [Function.update_apply]
      split_ifs with hij
      · subst hij; linarith
      · have h2 := h (Pi.single j 1 + Pi.single i 1) (by simp [Pi.add_apply, Ne.symm hij])
        simp only [dotProduct_add, dotProduct_single, mul_one] at h2; linarith
    cases cut' with
    | mk coeff rhs => rw [liftCut_def]; dsimp only at hcoeff ⊢; rw [hcoeff]
  · intro h x hx; rw [h]; exact liftCut_eq_on_one j cut cut'.rhs hx

/-- Validity characterization and optimal right-hand side for sequential lifting: when `Q₂` lies
in the convex hull of `{x ∈ Q₂ | x j = 0 ∨ x j = 1}`, `cut` is valid on `{x ∈ Q₂ | x j = 1}`, and
`{x ∈ Q₂ | x j = 0}` is nonempty and bounded above in `cut.coeff ⬝ᵥ ·`, the minimal valid lifted
right-hand side is `sSup ((cut.coeff ⬝ᵥ ·) '' {x ∈ Q₂ | x j = 0})`. -/
theorem liftCut_valid_iff_and_optimal_rhs {n : Type*} [Fintype n] [DecidableEq n]
    {Q₂ : Set (n → ℝ)} {j : n} {cut : Optimization.LinearCut n}
    (hbin : Q₂ ⊆ convexHull ℝ {x ∈ Q₂ | x j = 0 ∨ x j = 1})
    (hvalid1 : cut.ValidFor {x ∈ Q₂ | x j = 1})
    (hne0 : ({x ∈ Q₂ | x j = 0}).Nonempty)
    (hbdd0 : BddAbove ((fun x ↦ cut.coeff ⬝ᵥ x) '' {x ∈ Q₂ | x j = 0})) :
    (∀ γ₀ : ℝ, (liftCut j cut γ₀).ValidFor Q₂ ↔ ∀ x ∈ Q₂, x j = 0 → cut.coeff ⬝ᵥ x ≤ γ₀) ∧
    (∀ γ₀ : ℝ, (liftCut j cut γ₀).ValidFor Q₂ ↔
      sSup ((fun x ↦ cut.coeff ⬝ᵥ x) '' {x ∈ Q₂ | x j = 0}) ≤ γ₀) ∧
    (liftCut j cut (sSup ((fun x ↦ cut.coeff ⬝ᵥ x) '' {x ∈ Q₂ | x j = 0}))).ValidFor Q₂ := by
  have hval_iff : ∀ γ₀ : ℝ,
      (liftCut j cut γ₀).ValidFor Q₂ ↔ ∀ x ∈ Q₂, x j = 0 → cut.coeff ⬝ᵥ x ≤ γ₀ := fun γ₀ ↦ by
    constructor
    · intro hval x hxQ hx0
      have hle := Optimization.LinearCut.validFor_iff.mp hval x hxQ
      rwa [liftCut_dotProduct, liftCut_rhs, hx0, mul_zero, add_zero] at hle
    · intro h0
      have hslice : (liftCut j cut γ₀).ValidFor {x ∈ Q₂ | x j = 0 ∨ x j = 1} := by
        refine Optimization.LinearCut.validFor_iff.mpr fun x hx ↦ ?_
        rcases hx.2 with hx0 | hx1
        · rw [liftCut_dotProduct, liftCut_rhs, hx0, mul_zero, add_zero]; exact h0 x hx.1 hx0
        · linarith [liftCut_eq_on_one j cut γ₀ hx1,
            Optimization.LinearCut.validFor_iff.mp hvalid1 x ⟨hx.1, hx1⟩]
      exact Optimization.LinearCut.validFor_iff.mpr fun x hxQ ↦
        Optimization.LinearCut.validFor_iff.mp hslice.convexHull x (hbin hxQ)
  have hsup_iff : ∀ γ₀ : ℝ,
      (liftCut j cut γ₀).ValidFor Q₂ ↔
        sSup ((fun x ↦ cut.coeff ⬝ᵥ x) '' {x ∈ Q₂ | x j = 0}) ≤ γ₀ := fun γ₀ ↦ by
    rw [hval_iff γ₀, csSup_le_iff hbdd0 (hne0.image _)]
    exact ⟨fun h _ ⟨x, hx, hxEq⟩ ↦ hxEq ▸ h x hx.1 hx.2,
      fun h x hxQ hx0 ↦ h (cut.coeff ⬝ᵥ x) ⟨x, ⟨hxQ, hx0⟩, rfl⟩⟩
  exact ⟨hval_iff, hsup_iff, (hsup_iff _).mpr le_rfl⟩

end DimensionalityReductionAndLifting

end Papers.arxiv_2303_15573
