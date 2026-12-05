module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_15818.ClassGC
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Quasi-Linear Projections and Inheritance of Class $(GC)$

This module formalizes the first part of Subsection 1.3 (`Observations`, `main.tex` lines 219–229)
of Das and Paul (`arXiv:2311.15818v2`):
1. Quasi-linear projections `P : X → X` onto a closed subspace `Y` satisfy
   `rad_Y(F) = rad_X(F)` for every bounded subset `F ⊆ Y` (line 225).
2. Nonexistence of any quasi-linear projection `P : ℓ_∞(ℕ) → c₀` (`not_exists_isQuasiLinearProj_c0`,
   line 225), using the canonical embedding `ZeroAtInftyContinuousMap.toLpInfty : C₀(ℕ, ℝ) ↪ ℓ_∞`.
3. Class `(GC)` is inherited by `1`-complemented subspaces
   (`HasClassGC.of_isIdempotentElem_norm_le_one`, line 228).

See `VeselyCounterexample.lean` for the `ker(f) ⊆ c₀` and `L₁(μ, ker(f)) ∉ (GC)` counterexample
(lines 227–228) and `CentralSubspaces.lean` for the finite-tuple `wrcp` observations (line 229).

## Main declarations

* Quasi-linear projections: `IsQuasiLinearProj`, `IsQuasiLinearProj.apply_eq_self`,
  `IsQuasiLinearProj.sub_mem_eq`, `restrictedChebyshevRadius_eq_of_isQuasiLinearProj`,
  `not_exists_isQuasiLinearProj_c0`.
* Inheritance under norm-`1` projections: `HasClassGC.of_isIdempotentElem_norm_le_one`.

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Subsection 1.3:
  - Line 225: `IsQuasiLinearProj`, `restrictedChebyshevRadius_eq_of_isQuasiLinearProj`,
    `not_exists_isQuasiLinearProj_c0`.
  - Line 228: `HasClassGC.of_isIdempotentElem_norm_le_one`.
  - Line 229: see `CentralSubspaces.lean`
    (`HasClassGC.of_hasRestrictedWeightedChebyshevProp_finite`,
    `isCentralSubspace_of_wrcp_finite`,
    `isCentralSubspace_of_hasRestrictedWeightedChebyshevProp_finite`).
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2311_15818

/-! ### Quasi-Linear Projections and Equality of Restricted Chebyshev Radii -/

section QuasiLinearProjection

/-- A map `P : X → X` is a *quasi-linear projection* onto a subspace `Y` of `X` if `P(X) ⊆ Y`,
`P(c • x + y) = c • P(x) + y` for all `c : ℝ`, `x : X`, `y : Y`, and `‖P x‖ ≤ ‖x‖` for all
`x : X` (line 225). -/
@[expose] def IsQuasiLinearProj (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (P : X → X) : Prop :=
  (∀ x : X, P x ∈ Y) ∧
  (∀ (c : ℝ) (x : X) (y : Y), P (c • x + (y : X)) = c • P x + (y : X)) ∧
  (∀ x : X, ‖P x‖ ≤ ‖x‖)

/-- Definitional unfolding of `IsQuasiLinearProj`. -/
theorem isQuasiLinearProj_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (P : X → X) :
    IsQuasiLinearProj X Y P ↔
      (∀ x : X, P x ∈ Y) ∧
      (∀ (c : ℝ) (x : X) (y : Y), P (c • x + (y : X)) = c • P x + (y : X)) ∧
      (∀ x : X, ‖P x‖ ≤ ‖x‖) := Iff.rfl

/-- A quasi-linear projection onto `Y` fixes every element of `Y`. -/
theorem IsQuasiLinearProj.apply_eq_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} {P : X → X} (hP : IsQuasiLinearProj X Y P) (y : Y) :
    P (y : X) = (y : X) := by
  have h := hP.2.1 0 0 y
  simpa using h

/-- A quasi-linear projection onto `Y` commutes with translation by elements of `Y`. -/
theorem IsQuasiLinearProj.sub_mem_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Submodule ℝ X} {P : X → X} (hP : IsQuasiLinearProj X Y P) (x : X) (y : Y) :
    P (x - (y : X)) = P x - (y : X) := by
  have h := hP.2.1 1 x (-y)
  simpa [sub_eq_add_neg] using h

/-- If `Y` is the range of a quasi-linear projection `P : X → X`, then `rad_Y(F) = rad_X(F)` for
every nonempty bounded subset `F ⊆ Y` (line 225). -/
theorem restrictedChebyshevRadius_eq_of_isQuasiLinearProj {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Y : Submodule ℝ X} {P : X → X} (hP : IsQuasiLinearProj X Y P)
    {F : Set X} (hF_ne : F.Nonempty) (hF_bdd : Bornology.IsBounded F) (hFY : F ⊆ (Y : Set X)) :
    restrictedChebyshevRadius (Y : Set X) F = restrictedChebyshevRadius (Set.univ : Set X) F := by
  refine le_antisymm ?_ (restrictedChebyshevRadius_univ_le Y F)
  rw [restrictedChebyshevRadius_def, restrictedChebyshevRadius_def]
  have hbdd_Y : BddBelow ((fun y : X ↦ radiusFun F (weightedSupFun F (unitWeight F)) y) ''
      (Y : Set X)) :=
    bddBelow_radiusFun_image_of_isMonotoneRadiusFun _
      (isMonotoneRadiusFun_weightedSupFun fun _ ↦ zero_le_one)
  refine le_restrictedRadius Set.univ_nonempty fun x _ ↦ ?_
  refine (restrictedRadius_le_radiusFun hbdd_Y (hP.1 x)).trans ?_
  rw [radiusFun_def, weightedSupFun_le_iff hF_ne]
  intro t
  simp only [unitWeight_apply, one_mul, distProfile_apply hF_bdd]
  calc ‖P x - (t : X)‖ = ‖P (x - (t : X))‖ := by
        rw [← hP.sub_mem_eq x ⟨t.1, hFY t.2⟩]
    _ ≤ ‖x - (t : X)‖ := hP.2.2 _
    _ = unitWeight F t * distProfile x F t := by
        rw [unitWeight_apply, one_mul, distProfile_apply hF_bdd]
    _ ≤ weightedSupFun F (unitWeight F) (distProfile x F) :=
        mul_apply_le_weightedSupFun _ _ t
    _ = radiusFun F (weightedSupFun F (unitWeight F)) x := (radiusFun_def _ _ _).symm

/-- There does not exist any quasi-linear projection `P : ℓ_∞(ℕ) → c₀` onto the canonical image of
`C₀(ℕ, ℝ)` inside `ℓ_∞(ℕ)` (second sentence of `main.tex` line 225): for the closed bounded subset
`F = {0} ∪ {2 e_n | n : ℕ} ⊆ c₀`, `rad_{ℓ_∞}(F) ≤ 1` (witnessed by the constant-`1` sequence) while
`rad_{c₀}(F) ≥ 2`, contradicting `restrictedChebyshevRadius_eq_of_isQuasiLinearProj`. -/
theorem not_exists_isQuasiLinearProj_c0 :
    ¬ ∃ P : lp (fun _ : ℕ ↦ ℝ) ⊤ → lp (fun _ : ℕ ↦ ℝ) ⊤,
      IsQuasiLinearProj (lp (fun _ : ℕ ↦ ℝ) ⊤)
        (LinearMap.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)).toLinearMap)
        P := by
  rintro ⟨P, hP⟩
  let Y : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
    LinearMap.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)).toLinearMap
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    fun n ↦ ZeroAtInftyContinuousMap.toLpInfty ℝ (ZeroAtInftyContinuousMap.single n (2 : ℝ))
  let F : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := insert 0 (Set.range e)
  have he_apply (n m : ℕ) : (e n : ℕ → ℝ) m = if m = n then 2 else 0 := by
    change ZeroAtInftyContinuousMap.toLpInfty ℝ (ZeroAtInftyContinuousMap.single n (2 : ℝ)) m = _
    rw [ZeroAtInftyContinuousMap.toLpInfty_apply, ZeroAtInftyContinuousMap.single_apply]
  have he_norm (n : ℕ) : ‖e n‖ = 2 := by
    change ‖ZeroAtInftyContinuousMap.toLpInfty ℝ (ZeroAtInftyContinuousMap.single n (2 : ℝ))‖ = 2
    rw [(ZeroAtInftyContinuousMap.toLpInfty ℝ).norm_map, ZeroAtInftyContinuousMap.norm_single]
    norm_num
  have hF_ne : F.Nonempty := ⟨0, Set.mem_insert 0 _⟩
  have hFY : F ⊆ (Y : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
    rintro x (rfl | ⟨n, rfl⟩)
    · exact Y.zero_mem
    · exact ⟨ZeroAtInftyContinuousMap.single n (2 : ℝ), rfl⟩
  have hF_bdd : Bornology.IsBounded F := by
    refine (Metric.isBounded_closedBall (x := (0 : lp (fun _ : ℕ ↦ ℝ) ⊤)) (r := 2)).subset ?_
    rintro x (rfl | ⟨n, rfl⟩)
    · simp
    · simp [Metric.mem_closedBall, dist_zero_right, he_norm n]
  have hrad_eq :
      restrictedChebyshevRadius (Y : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) F =
        restrictedChebyshevRadius (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) F :=
    restrictedChebyshevRadius_eq_of_isQuasiLinearProj hP hF_ne hF_bdd hFY
  have hrad_univ_le :
      restrictedChebyshevRadius (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) F ≤ 1 := by
    let u : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨1, one_memℓp_infty⟩
    have hbdd_univ : BddBelow ((fun y : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦
        radiusFun F (weightedSupFun F (unitWeight F)) y) '' Set.univ) :=
      bddBelow_radiusFun_image_of_isMonotoneRadiusFun _
        (isMonotoneRadiusFun_weightedSupFun fun _ ↦ zero_le_one)
    rw [restrictedChebyshevRadius_def]
    refine (restrictedRadius_le_radiusFun hbdd_univ (Set.mem_univ u)).trans ?_
    change chebyshevRadius u F ≤ 1
    rw [chebyshevRadius_le_iff hF_ne hF_bdd]
    rintro ⟨x, rfl | ⟨n, rfl⟩⟩
    · rw [sub_zero]
      refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
      change ‖(1 : ℝ)‖ ≤ 1
      norm_num
    · refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, he_apply, Real.norm_eq_abs]
      change |1 - if m = n then (2 : ℝ) else 0| ≤ 1
      split_ifs <;> norm_num
  have hrad_Y_ge : 2 ≤ restrictedChebyshevRadius (Y : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) F := by
    rw [restrictedChebyshevRadius_def]
    refine le_restrictedRadius ⟨0, Y.zero_mem⟩ fun y hy ↦ ?_
    rcases hy with ⟨g, rfl⟩
    change 2 ≤ chebyshevRadius (ZeroAtInftyContinuousMap.toLpInfty ℝ g) F
    by_contra hlt
    push Not at hlt
    set ε : ℝ := 2 - chebyshevRadius (ZeroAtInftyContinuousMap.toLpInfty ℝ g) F
    have hε : 0 < ε := by linarith
    have hg_tend : Tendsto (g : ℕ → ℝ) atTop (nhds 0) := by
      simpa [Nat.cofinite_eq_atTop] using g.tendsto_cofinite
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_tend ε hε
    have hgN : |g N| < ε := by
      have h := hN N le_rfl
      rwa [Real.dist_eq, sub_zero] at h
    have hdist_le :
        ‖ZeroAtInftyContinuousMap.toLpInfty ℝ g - e N‖ ≤
          chebyshevRadius (ZeroAtInftyContinuousMap.toLpInfty ℝ g) F := by
      have hmem : e N ∈ F := Set.mem_insert_of_mem 0 ⟨N, rfl⟩
      have h := mul_apply_le_weightedSupFun (unitWeight F)
        (distProfile (ZeroAtInftyContinuousMap.toLpInfty ℝ g) F) ⟨e N, hmem⟩
      simpa [chebyshevRadius_def, weightedRadius_def, radiusFun_def, unitWeight_apply,
        distProfile_apply hF_bdd] using h
    have hcoord_le :
        |g N - 2| ≤ ‖ZeroAtInftyContinuousMap.toLpInfty ℝ g - e N‖ := by
      have h := lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero
        (ZeroAtInftyContinuousMap.toLpInfty ℝ g - e N) N
      rw [lp.coeFn_sub, Pi.sub_apply, ZeroAtInftyContinuousMap.toLpInfty_apply, he_apply,
        Real.norm_eq_abs] at h
      simpa using h
    have htri : 2 - |g N| ≤ |g N - 2| := by
      have h := abs_add_le (g N) (2 - g N)
      have h1 : g N + (2 - g N) = 2 := by ring
      have h2 : |2 - g N| = |g N - 2| := abs_sub_comm 2 (g N)
      rw [h1, h2] at h
      norm_num at h
      linarith
    linarith
  linarith

end QuasiLinearProjection

/-! ### Inheritance of Class $(GC)$ under Norm-1 Projections -/

section ComplementedGC

/-- If `Z` belongs to `(GC)` and `P : Z →L[ℝ] Z` is a norm-`1` projection, then `range P`
belongs to `(GC)` (line 228). -/
theorem HasClassGC.of_isIdempotentElem_norm_le_one {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (hZ : HasClassGC Z) {P : Z →L[ℝ] Z} (hP_idem : P.comp P = P)
    (hP_norm : ‖P‖ ≤ 1) :
    HasClassGC (LinearMap.range P.toLinearMap) := by
  rw [hasClassGC_def] at hZ ⊢
  intro n _ a
  rw [hasTupleDoubleDualBallIntersection_def]
  intro r hr ⟨z, hz⟩
  rw [Set.mem_iInter] at hz
  let Y := LinearMap.range P.toLinearMap
  let ι : Y →L[ℝ] Z := Y.subtypeL
  let preι : StrongDual ℝ Z →L[ℝ] StrongDual ℝ Y := ContinuousLinearMap.precomp ℝ ι
  have hpreι_norm : ‖preι‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    rw [one_mul]
    refine (ContinuousLinearMap.opNorm_comp_le g ι).trans ?_
    have hι_norm : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp [ι]
    exact mul_le_of_le_one_right (norm_nonneg _) hι_norm
  let zZ : StrongDual ℝ (StrongDual ℝ Z) := z.comp preι
  let jZ := NormedSpace.inclusionInDoubleDual ℝ Z
  let jY := NormedSpace.inclusionInDoubleDual ℝ Y
  have hzZ_ball : zZ ∈ ⋂ i, Metric.closedBall (jZ (a i : Z)) (r i) := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (hr i).le fun g ↦ ?_
    have heval : (zZ - jZ (a i : Z)) g = (z - jY (a i)) (preι g) := rfl
    rw [heval]
    have hzi : ‖z - jY (a i)‖ ≤ r i := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz i
    calc ‖(z - jY (a i)) (preι g)‖ ≤ ‖z - jY (a i)‖ * ‖preι g‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ r i * (1 * ‖g‖) :=
          mul_le_mul hzi ((preι.le_opNorm g).trans (mul_le_mul_of_nonneg_right hpreι_norm
            (norm_nonneg _))) (norm_nonneg _) (hr i).le
      _ = r i * ‖g‖ := by ring
  obtain ⟨x, hx⟩ := hZ n (fun i ↦ (a i : Z)) r hr ⟨zZ, hzZ_ball⟩
  rw [Set.mem_iInter] at hx
  refine ⟨⟨P x, ⟨x, rfl⟩⟩, Set.mem_iInter.mpr fun i ↦ ?_⟩
  rcases (a i).2 with ⟨xi, hxi⟩
  have hPai : P (a i : Z) = (a i : Z) := by
    rw [← hxi]
    exact DFunLike.congr_fun hP_idem xi
  rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
  calc ‖P x - (a i : Z)‖ = ‖P (x - (a i : Z))‖ := by rw [map_sub, hPai]
    _ ≤ ‖P‖ * ‖x - (a i : Z)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * r i := mul_le_mul hP_norm (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx i)
        (norm_nonneg _) zero_le_one
    _ = r i := one_mul _

end ComplementedGC

end Papers.arxiv_2311_15818
