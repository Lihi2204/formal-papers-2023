module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, Giovanni Fantuzzi,
   "Data-driven Discovery of Invariant Measures", arXiv:2308.15318,
   https://arxiv.org/abs/2308.15318, DOI: https://doi.org/10.1098/rspa.2023.0627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15318.EDMDConvergence

import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.PosDef

/-!
# Infinite-Data Strict Feasibility and Convergence of Data-Driven Moment SDPs

This module formalizes Sections 4.2–4.4 (`ss:analysis-feasibility`, `ss:analysis-convergence`, and
`ss:conv-failure`) of Bramburger and Fantuzzi (`arXiv:2308.15318`), establishing almost-sure strict
feasibility and infinite-data convergence of `MeasureSDPData` to `MeasureSDPExtended` as the
sample size `m → ∞`:

1. **Almost-sure strict feasibility (Proposition 4.1)**: construction of strictly feasible points
   `y^m = (1 - B_m† B_m) ȳ + B_m† c` for all sufficiently large `m` almost surely.
2. **Infinite-data convergence of optimal solutions (Theorem 4.3)**: compactness of the
   Archimedean moment LMI set `isCompact_momentLmiSet` and almost-sure subsequence convergence of
   `MeasureSDPData` optimizers to `MeasureSDPExtended` optimizers.
3. **Failure counterexample without strict feasibility (Section 4.4, Eq. (22)–(23))**:
   for `f(x) = 2x - x²` on `[0, 1]` at `(k, l) = (1, 2)`, `(1, 1)` minimizes `-y₁` on the exact
   feasible set, whereas every perturbation `α y₁ - β y₂ = 0` with `β > 0` and `α / β > 1`
   collapses the feasible set to `{(0, 0)}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Matrix MeasureTheory MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2308_15318

private lemma continuous_finsetSum'' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finsetSum'' {α ι : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Almost-sure strict feasibility (Proposition 4.1) -/

section StrictFeasibility

private lemma isOpen_setOf_isSymm_posDef {E ι : Type*} [TopologicalSpace E] [Finite ι]
    {Φ : E → Matrix ι ι ℝ} (hΦ_cont : Continuous Φ) (hΦ_symm : ∀ y, (Φ y).IsSymm) :
    IsOpen {y : E | (Φ y).PosDef} := by
  let proj : Matrix ι ι ℝ → selfAdjoint (Matrix ι ι ℝ) := fun A ↦
    ⟨(1 / 2 : ℝ) • (A + Aᵀ), selfAdjoint.mem_iff.mpr (by ext i j; simp; ring)⟩
  have hproj_cont : Continuous proj := Continuous.subtype_mk (by fun_prop) _
  have heq : {y : E | (Φ y).PosDef} =
      (proj ∘ Φ) ⁻¹' {A : selfAdjoint (Matrix ι ι ℝ) | (A : Matrix ι ι ℝ).PosDef} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, proj]
    have hA : (1 / 2 : ℝ) • (Φ y + (Φ y)ᵀ) = Φ y := by
      rw [(hΦ_symm y).eq, ← two_smul ℝ (Φ y), smul_smul]; norm_num
    rw [hA]
  rw [heq]
  exact Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage (hproj_cont.comp hΦ_cont)

private lemma continuous_localizingMomentMatrix {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (l : ℕ) (j : Fin (J + 1)) :
    Continuous fun y : BoundedDegreeIndex (Fin n) l → ℝ ↦ localizingMomentMatrix S l y j := by
  refine continuous_pi fun α ↦ continuous_pi fun β ↦ ?_
  have heq :
      (fun y : BoundedDegreeIndex (Fin n) l → ℝ ↦ localizingMomentMatrix S l y j α β) =
      fun y ↦
        ∑ s ∈ (S.sigmaExt j * monomial (α.1 + β.1) 1).support,
          (S.sigmaExt j * monomial (α.1 + β.1) 1).coeff s *
            if h : s.degree ≤ l then y ⟨s, h⟩ else 0 := by
    ext y
    rw [localizingMomentMatrix_apply]
    set p := S.sigmaExt j * monomial (α.1 + β.1) 1
    conv_lhs => rw [p.as_sum, map_sum]
    congr 1; ext s; rw [truncatedRieszFunctional_def, rieszFunctional_monomial]
  rw [heq]
  refine continuous_finsetSum'' fun s _ ↦ continuous_const.mul ?_
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

private lemma tendsto_mul_zero_of_eventually_abs_le {a b : ℕ → ℝ} {C : ℝ}
    (ha : ∀ᶠ m in atTop, |a m| ≤ C) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun m ↦ a m * b m) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m ↦ C * ‖b m‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hb.norm
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [ha] with m hm
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)

private lemma eventually_strictlyFeasible_projection {n d J k l : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d)
    (hFindep : PolyMapIndependentIncrements F) (hkl : d * k ≤ l)
    {yBar : BoundedDegreeIndex (Fin n) l → ℝ}
    (hyBar : MeasureSDPExtendedStrictlyFeasible S F k l yBar)
    {ω : ℕ → Fin n → ℝ}
    (hrankP : ∀ᶠ m in atTop,
      (edmdDataMatrixP l m (fun i ↦ ω i)).rank = Fintype.card (BoundedDegreeIndex (Fin n) l))
    (hLlim : Tendsto
      (fun m : ℕ ↦ approxLieMatrix k l m (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i)))
      atTop (𝓝 (extendedInvarianceMatrix F k l))) :
    let Bm : ℕ → Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) l) ℝ :=
      fun m ↦ reducedApproxLieMatrix k l m (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i))
    let ym : ℕ → BoundedDegreeIndex (Fin n) l → ℝ :=
      fun m ↦ (1 - (Bm m).pinv * Bm m).mulVec yBar + (Bm m).pinv.mulVec (reducedConstraintRhs k)
    Tendsto ym atTop (𝓝 yBar) ∧
      ∀ᶠ m in atTop,
        MeasureSDPDataStrictlyFeasible S k l m (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i)) (ym m) := by
  intro Bm ym
  obtain ⟨hyBar_lin, hyBar_0, hyBar_pd⟩ := measureSDPExtendedStrictlyFeasible_iff.mp hyBar
  set B := reducedExtendedInvarianceMatrix F k l
  set c := reducedConstraintRhs k
  have hB_eq : B.mulVec yBar = c :=
    (reducedExtendedInvarianceMatrix_mulVec_eq_iff F k l yBar).mpr ⟨hyBar_lin, hyBar_0⟩
  have hB_rank := rank_reducedExtendedInvarianceMatrix F hFindep hkl
  have hBm_lim : Tendsto Bm atTop (𝓝 B) := by
    refine tendsto_pi_nhds.mpr fun α ↦ tendsto_pi_nhds.mpr fun β ↦ ?_
    dsimp only [Bm, B]
    by_cases hα : α.1 = 0
    · simp only [reducedApproxLieMatrix_apply, reducedExtendedInvarianceMatrix_apply,
        hα, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [reducedApproxLieMatrix_apply, reducedExtendedInvarianceMatrix_apply,
        hα, ↓reduceIte]
      exact ((continuous_apply_apply α β).tendsto _).comp hLlim
  obtain ⟨hev_rankB, _, C, hev_bound⟩ := eventually_rank_eq_and_tendsto_pinv hB_rank hBm_lim
  have hym_lim : Tendsto ym atTop (𝓝 yBar) := by
    refine tendsto_pi_nhds.mpr fun β ↦ ?_
    have h0 : Tendsto (fun m ↦ ((Bm m).pinv.mulVec ((B - Bm m).mulVec yBar)) β) atTop (𝓝 0) := by
      simp only [Matrix.mulVec, dotProduct]
      have hsum0 :
          Tendsto
            (fun m ↦ ∑ α : BoundedDegreeIndex (Fin n) k,
              (Bm m).pinv β α * ∑ γ : BoundedDegreeIndex (Fin n) l, (B - Bm m) α γ * yBar γ)
            atTop (𝓝 (∑ _ : BoundedDegreeIndex (Fin n) k, (0 : ℝ))) := by
        refine tendsto_finsetSum'' fun α _ ↦
          tendsto_mul_zero_of_eventually_abs_le (hev_bound.mono fun _ h ↦ h β α) ?_
        have hinner :
            Tendsto (fun m ↦ ∑ γ : BoundedDegreeIndex (Fin n) l, (B - Bm m) α γ * yBar γ)
              atTop (𝓝 (∑ _ : BoundedDegreeIndex (Fin n) l, (0 : ℝ))) := by
          refine tendsto_finsetSum'' fun γ _ ↦ ?_
          have hγ : Tendsto (fun m ↦ (B - Bm m) α γ) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := B α γ)).sub
              (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hBm_lim α) γ)
          simpa using hγ.mul_const (yBar γ)
        simpa using hinner
      simpa using hsum0
    have hrew : (fun m ↦ ym m β) =
        fun m ↦ yBar β + ((Bm m).pinv.mulVec ((B - Bm m).mulVec yBar)) β := by
      ext m
      dsimp only [ym, c]
      exact sub_eq_iff_eq_add'.mp (congrFun (sub_pinv_projection_eq (B' := Bm m) hB_eq) β)
    rw [hrew]; simpa using tendsto_const_nhds.add h0
  have hev_posDef :
      ∀ᶠ m in atTop, ∀ j : Fin (J + 1), (localizingMomentMatrix S l (ym m) j).PosDef := by
    refine eventually_all.mpr fun j ↦ ?_
    have hopen : IsOpen {y : BoundedDegreeIndex (Fin n) l → ℝ |
        (localizingMomentMatrix S l y j).PosDef} :=
      isOpen_setOf_isSymm_posDef (continuous_localizingMomentMatrix S l j) fun y ↦ by
        rw [localizingMomentMatrix_def]; exact momentMatrix_isSymm _ _
    exact hym_lim (hopen.mem_nhds (hyBar_pd j))
  refine ⟨hym_lim, ?_⟩
  filter_upwards [hrankP, hev_rankB, hev_posDef] with m hP hB hpd
  have hBm_y : (Bm m).mulVec (ym m) = c := mulVec_pinv_projection_eq (mul_pinv_of_rank_eq hB) yBar c
  obtain ⟨hL_y, hy0⟩ := (reducedApproxLieMatrix_mulVec_eq_iff_of_rank_eq hP (ym m)).mp hBm_y
  exact measureSDPDataStrictlyFeasible_iff.mpr ⟨hL_y, hy0, hpd⟩

/-- **Proposition 4.1 (Almost-Sure Strict Feasibility)**: under Assumptions 4.1–4.3, for every
`k ≥ 1` and `l ≥ d * k`, almost surely there exists `m₀ : ℕ` such that for all `m ≥ m₀`,
`MeasureSDPData` has a strictly feasible point. -/
theorem ae_eventually_exists_measureSDPDataStrictlyFeasible {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (hσ : ∀ j : Fin J, S.sigma j ≠ 0)
    (F : PolyMapData n d) (hFS : MapsTo F.evalMap S.domain S.domain)
    (hFindep : PolyMapIndependentIncrements F)
    {μ : Measure (Fin n → ℝ)} (hμ : MeasureLPFeasible S.domain F μ)
    (hμ_supp : HasNonAlgebraicSupport μ)
    (ν : ProbabilityMeasure (Fin n → ℝ))
    (hνS : (ν : Measure (Fin n → ℝ)) S.domainᶜ = 0)
    (hν_supp : HasNonAlgebraicSupport (ν : Measure (Fin n → ℝ)))
    {k l : ℕ} (hk : 1 ≤ k) (hkl : d * k ≤ l) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      ∃ m₀ : ℕ, ∀ m ≥ m₀,
        ∃ y : BoundedDegreeIndex (Fin n) l → ℝ,
          MeasureSDPDataStrictlyFeasible S k l m
            (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i)) y := by
  have hyBar := hμ.truncation_strictlyFeasible_sdpExtended hσ hFS hμ_supp hk hkl
  filter_upwards [ae_eventually_rank_edmdDataMatrixP S.isCompact_domain ν hνS hν_supp l,
    ae_eventually_eq_approxLieMatrix_of_le S.isCompact_domain F ν hνS hν_supp hkl]
    with ω hrankP hL
  obtain ⟨_, hev_sfeas⟩ :=
    eventually_strictlyFeasible_projection S F hFindep hkl hyBar hrankP hL.2
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev_sfeas
  exact ⟨m₀, fun m hm ↦ ⟨_, hm₀ m hm⟩⟩

end StrictFeasibility

/-! ### Infinite-data convergence of optimal solutions (Theorem 4.3) -/

section InfiniteDataConvergence

/-- The Archimedean moment LMI set `{y ∈ ℝ^{ℓ_x} | y₀ = 1 ∧ ∀ j, M(σⱼ y) ⪰ 0}`. -/
def momentLmiSet {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J) (l : ℕ) :
    Set (BoundedDegreeIndex (Fin n) l → ℝ) :=
  {y | y ⟨0, Nat.zero_le _⟩ = 1 ∧
    ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosSemidef}

/-- Explicit definitional formula for `momentLmiSet`. -/
theorem momentLmiSet_def {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J) (l : ℕ) :
    momentLmiSet S l =
      {y | y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosSemidef} := by
  unfold momentLmiSet; rfl

/-- Characterization of membership in `momentLmiSet`. -/
@[simp, grind =] theorem mem_momentLmiSet_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {l : ℕ} {y : BoundedDegreeIndex (Fin n) l → ℝ} :
    y ∈ momentLmiSet S l ↔
      y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosSemidef :=
  Iff.rfl

private lemma posSemidef_entry_sq_le {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (u v : ι) :
    (M u v) ^ 2 ≤ M u u * M v v := by
  classical
  let _ := Fintype.ofFinite ι
  have ha : 0 ≤ M u u := hM.diag_nonneg
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * M u u + 2 * t * M u v + M v v := by
    intro t
    let w : ι → ℝ := fun i ↦ (if i = u then t else 0) + (if i = v then 1 else 0)
    have hnonneg : 0 ≤ w ⬝ᵥ (M.mulVec w) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg w
    have hvu : M v u = M u v := (congrFun (congrFun hM.isHermitian.eq v) u).symm
    have hexpand : w ⬝ᵥ (M.mulVec w) = t ^ 2 * M u u + 2 * t * M u v + M v v := by
      simp only [dotProduct, Matrix.mulVec, w, add_mul, mul_add, Finset.sum_add_distrib,
        ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hvu]
      ring
    rwa [hexpand] at hnonneg
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hb0 : M u v = 0 := by
      by_contra hb
      have hneg := hquad (-(M v v + 1) / (2 * M u v))
      rw [← ha0] at hneg
      have hcalc : (-(M v v + 1) / (2 * M u v)) ^ 2 * 0 +
          2 * (-(M v v + 1) / (2 * M u v)) * M u v + M v v = -1 := by field_simp [hb]; ring
      linarith
    rw [hb0, ← ha0]; simp
  · have hmin := hquad (-M u v / M u u)
    have hcalc : (-M u v / M u u) ^ 2 * M u u + 2 * (-M u v / M u u) * M u v + M v v =
        (M u u * M v v - (M u v) ^ 2) / M u u := by field_simp [hapos.ne']; ring
    rw [hcalc, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

private lemma exists_finsupp_add_of_degree_le {n : ℕ} (β : Fin n →₀ ℕ) {l : ℕ}
    (hl_even : Even l) (hβ : β.degree ≤ l) :
    ∃ u v : Fin n →₀ ℕ, β = u + v ∧ u.degree ≤ l / 2 ∧ v.degree ≤ l / 2 := by
  obtain ⟨r, rfl⟩ := hl_even
  have hr : (r + r) / 2 = r := by omega
  rw [hr]
  obtain ⟨m, hm⟩ : ∃ m, β.degree = m := ⟨β.degree, rfl⟩
  induction m using Nat.strong_induction_on generalizing β with
  | ind m ih =>
    by_cases hβ0 : β = 0
    · exact ⟨0, 0, by simp [hβ0], by simp, by simp⟩
    · obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hβ0
      have hai : 1 ≤ β a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
      let β' : Fin n →₀ ℕ := β - Finsupp.single a 1
      have hβ_eq : β = β' + Finsupp.single a 1 := by
        ext j; simp only [β', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji <;> [subst hji; skip] <;> omega
      have hβ'_deg : β'.degree + 1 = β.degree := by
        have := congrArg Finsupp.degree hβ_eq
        rw [map_add Finsupp.degree, Finsupp.degree_single] at this; exact this.symm
      obtain ⟨u, v, huv, hu, hv⟩ := ih β'.degree (by omega) β' (by omega) rfl
      have huv_deg : u.degree + v.degree = β'.degree := by
        have := congrArg Finsupp.degree huv
        rw [map_add Finsupp.degree] at this; exact this.symm
      by_cases hu_lt : u.degree < r
      · refine ⟨u + Finsupp.single a 1, v, ?_, ?_, hv⟩
        · rw [hβ_eq, huv]; abel
        · rw [map_add Finsupp.degree, Finsupp.degree_single]; omega
      · refine ⟨u, v + Finsupp.single a 1, ?_, hu, ?_⟩
        · rw [hβ_eq, huv]; abel
        · rw [map_add Finsupp.degree, Finsupp.degree_single]; omega

/-- **Compactness of the Archimedean Moment LMI Set**: when `l` is even and the ball
inequality `R² - ∑ᵢ Xᵢ²` appears among the defining polynomials `S.sigma`, the set
`momentLmiSet S l` is compact in `ℝ^{ℓ_x}`. -/
theorem isCompact_momentLmiSet {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (hball : ∃ j₀ : Fin J,
      S.sigma j₀ = (S.R : MvPolynomial (Fin n) ℝ) ^ 2 - ∑ i : Fin n, X i ^ 2)
    {l : ℕ} (hl_even : Even l) :
    IsCompact (momentLmiSet S l) := by
  have hclosed : IsClosed (momentLmiSet S l) := by
    rw [momentLmiSet_def, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq (f := fun y : BoundedDegreeIndex (Fin n) l → ℝ ↦ y ⟨0, Nat.zero_le l⟩)
      (g := fun _ ↦ (1 : ℝ)) (continuous_apply _) continuous_const).inter
      (isClosed_iInter fun j ↦
        isClosed_setOfPred_posSemidef.preimage (continuous_localizingMomentMatrix S l j))
  have hzero_half : (l - (S.sigmaExt 0).totalDegree) / 2 = l / 2 := by simp [S.sigmaExt_zero]
  have hloc0 : ∀ (y : BoundedDegreeIndex (Fin n) l → ℝ) (u v : Fin n →₀ ℕ)
      (hu : u.degree ≤ (l - (S.sigmaExt 0).totalDegree) / 2)
      (hv : v.degree ≤ (l - (S.sigmaExt 0).totalDegree) / 2)
      (huv : (u + v).degree ≤ l),
      localizingMomentMatrix S l y 0 ⟨u, hu⟩ ⟨v, hv⟩ = y ⟨u + v, huv⟩ := by
    intro y u v hu hv huv
    rw [localizingMomentMatrix_apply]
    simp only [S.sigmaExt_zero, one_mul, truncatedRieszFunctional_monomial_of_le _ huv]
  obtain ⟨j₀, hj₀⟩ := hball
  have hdeg_j₀ : (S.sigmaExt j₀.succ).totalDegree ≤ 2 := by
    rw [S.sigmaExt_succ, hj₀]
    have hRdeg : ((S.R : MvPolynomial (Fin n) ℝ) ^ 2).totalDegree ≤ 2 := by
      rw [← map_natCast C, ← map_pow, totalDegree_C]
      exact zero_le_two
    exact (totalDegree_sub _ _).trans
      (max_le hRdeg (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_pow _ _).trans (by simp)))
  have hbound_even : ∀ y ∈ momentLmiSet S l, ∀ (m : ℕ) (α : Fin n →₀ ℕ)
      (h2α : (2 • α).degree ≤ l), α.degree = m →
      0 ≤ y ⟨2 • α, h2α⟩ ∧ y ⟨2 • α, h2α⟩ ≤ ((S.R : ℝ) ^ 2) ^ m := by
    intro y hy m
    induction m with
    | zero =>
      intro α h2α hdeg
      have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).mp hdeg
      have h20 : (⟨2 • α, h2α⟩ : BoundedDegreeIndex (Fin n) l) = ⟨0, Nat.zero_le l⟩ := by
        ext; simp [hα0]
      rw [h20, hy.1]; simp
    | succ m ih =>
      intro α h2α hdeg
      obtain ⟨i, hi⟩ : α.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]; intro h0; simp [h0] at hdeg
      have hai : 1 ≤ α i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      let α' : Fin n →₀ ℕ := α - Finsupp.single i 1
      have hα_eq : α = α' + Finsupp.single i 1 := by
        ext j; simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji <;> [subst hji; skip] <;> omega
      have hα'_deg : α'.degree = m := by
        have := congrArg Finsupp.degree hα_eq
        rw [map_add Finsupp.degree, Finsupp.degree_single, hdeg] at this; omega
      have h2α'_deg : (2 • α').degree ≤ l := by
        rw [map_nsmul Finsupp.degree, smul_eq_mul, hα'_deg]
        rw [map_nsmul Finsupp.degree, smul_eq_mul, hdeg] at h2α; omega
      obtain ⟨_, hle'⟩ := ih α' h2α'_deg hα'_deg
      have hdiag0 : 0 ≤ y ⟨2 • α, h2α⟩ := by
        have hα_half : α.degree ≤ (l - (S.sigmaExt 0).totalDegree) / 2 := by
          rw [hzero_half]; rw [map_nsmul Finsupp.degree, smul_eq_mul] at h2α; omega
        have h0 := (hy.2 0).diag_nonneg (i := ⟨α, hα_half⟩)
        rwa [hloc0 y α α hα_half hα_half (by rwa [← two_nsmul]),
          show (⟨α + α, _⟩ : BoundedDegreeIndex (Fin n) l) = ⟨2 • α, h2α⟩ from
            Subtype.ext (two_nsmul α).symm] at h0
      refine ⟨hdiag0, ?_⟩
      have hα'_loc : α'.degree ≤ (l - (S.sigmaExt j₀.succ).totalDegree) / 2 := by
        rw [map_nsmul Finsupp.degree, smul_eq_mul, hdeg] at h2α; omega
      have hdiag_j₀ := (hy.2 j₀.succ).diag_nonneg (i := ⟨α', hα'_loc⟩)
      have hj0_eq :
          localizingMomentMatrix S l y j₀.succ ⟨α', hα'_loc⟩ ⟨α', hα'_loc⟩ =
            truncatedRieszFunctional y (S.sigmaExt j₀.succ * monomial (2 • α') 1) := by
        rw [localizingMomentMatrix_apply, ← two_nsmul]
      rw [hj0_eq, S.sigmaExt_succ, hj₀, sub_mul, map_sub, Finset.sum_mul, map_sum] at hdiag_j₀
      have hdeg_step : ∀ j : Fin n, (2 • (α' + Finsupp.single j 1)).degree ≤ l := by
        intro j
        rw [map_nsmul Finsupp.degree, smul_eq_mul, map_add Finsupp.degree,
          Finsupp.degree_single, hα'_deg]
        rw [map_nsmul Finsupp.degree, smul_eq_mul, hdeg] at h2α; exact h2α
      have hR_term :
          truncatedRieszFunctional y
            ((S.R : MvPolynomial (Fin n) ℝ) ^ 2 * monomial (2 • α') 1) =
          (S.R : ℝ) ^ 2 * y ⟨2 • α', h2α'_deg⟩ := by
        have hpoly : (S.R : MvPolynomial (Fin n) ℝ) ^ 2 * monomial (2 • α') 1 =
            monomial (2 • α') ((S.R : ℝ) ^ 2) := by
          rw [← Nat.cast_pow, ← C_eq_natCast, C_mul_monomial, mul_one, Nat.cast_pow]
        rw [hpoly, truncatedRieszFunctional_monomial_of_le _ h2α'_deg]
      have hsum_term :
          (∑ j : Fin n, truncatedRieszFunctional y (X j ^ 2 * monomial (2 • α') 1)) =
          ∑ j : Fin n, y ⟨2 • (α' + Finsupp.single j 1), hdeg_step j⟩ := by
        congr 1; ext j
        have hmon : X j ^ 2 * monomial (2 • α') (1 : ℝ) =
            monomial (2 • (α' + Finsupp.single j 1)) 1 := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
          congr 1; rw [smul_add, add_comm]; congr 1; ext idx; simp [two_mul]
        rw [hmon, truncatedRieszFunctional_monomial_of_le, one_mul]
      rw [hR_term, hsum_term] at hdiag_j₀
      have hi_le :
          y ⟨2 • α, h2α⟩ ≤ ∑ j : Fin n, y ⟨2 • (α' + Finsupp.single j 1), hdeg_step j⟩ := by
        have hi_eq : (⟨2 • α, h2α⟩ : BoundedDegreeIndex (Fin n) l) =
            ⟨2 • (α' + Finsupp.single i 1), hdeg_step i⟩ :=
          Subtype.ext (congrArg (2 • ·) hα_eq)
        rw [hi_eq]
        refine Finset.single_le_sum
          (f := fun j : Fin n ↦ y ⟨2 • (α' + Finsupp.single j 1), hdeg_step j⟩)
          (fun j _ ↦ ?_) (Finset.mem_univ i)
        have hj_half : (α' + Finsupp.single j 1).degree ≤ (l - (S.sigmaExt 0).totalDegree) / 2 := by
          rw [hzero_half, map_add Finsupp.degree, Finsupp.degree_single, hα'_deg]
          rw [map_nsmul Finsupp.degree, smul_eq_mul, hdeg] at h2α; omega
        have h0 := (hy.2 0).diag_nonneg (i := ⟨α' + Finsupp.single j 1, hj_half⟩)
        rw [hloc0 y _ _ hj_half hj_half (by rw [← two_nsmul]; exact hdeg_step j),
          show (⟨(α' + Finsupp.single j 1) + (α' + Finsupp.single j 1), _⟩ :
            BoundedDegreeIndex (Fin n) l) = ⟨2 • (α' + Finsupp.single j 1), hdeg_step j⟩ from
            Subtype.ext (two_nsmul _).symm] at h0
        exact h0
      calc y ⟨2 • α, h2α⟩
          ≤ (S.R : ℝ) ^ 2 * y ⟨2 • α', h2α'_deg⟩ := by linarith
        _ ≤ (S.R : ℝ) ^ 2 * ((S.R : ℝ) ^ 2) ^ m := mul_le_mul_of_nonneg_left hle' (sq_nonneg _)
        _ = ((S.R : ℝ) ^ 2) ^ (m + 1) := by ring
  have hsub : momentLmiSet S l ⊆
      Set.univ.pi fun β : BoundedDegreeIndex (Fin n) l ↦
        Set.Icc (-(S.R : ℝ) ^ β.1.degree) ((S.R : ℝ) ^ β.1.degree) := by
    intro y hy β _
    rw [Set.mem_Icc, ← abs_le]
    obtain ⟨u, v, huv, hu, hv⟩ := exists_finsupp_add_of_degree_le β.1 hl_even β.2
    have h2u : (2 • u).degree ≤ l := by rw [map_nsmul Finsupp.degree, smul_eq_mul]; omega
    have h2v : (2 • v).degree ≤ l := by rw [map_nsmul Finsupp.degree, smul_eq_mul]; omega
    have hcs := posSemidef_entry_sq_le (hy.2 0)
      ⟨u, hzero_half.symm ▸ hu⟩ ⟨v, hzero_half.symm ▸ hv⟩
    rw [hloc0 y u v _ _ (by rw [← huv]; exact β.2),
      show (⟨u + v, _⟩ : BoundedDegreeIndex (Fin n) l) = β from Subtype.ext huv.symm,
      hloc0 y u u _ _ (by rwa [← two_nsmul]),
      show (⟨u + u, _⟩ : BoundedDegreeIndex (Fin n) l) = ⟨2 • u, h2u⟩ from
        Subtype.ext (two_nsmul u).symm,
      hloc0 y v v _ _ (by rwa [← two_nsmul]),
      show (⟨v + v, _⟩ : BoundedDegreeIndex (Fin n) l) = ⟨2 • v, h2v⟩ from
        Subtype.ext (two_nsmul v).symm] at hcs
    obtain ⟨hu0, hule⟩ := hbound_even y hy u.degree u h2u rfl
    obtain ⟨hv0, hvle⟩ := hbound_even y hy v.degree v h2v rfl
    have hdeg_sum : u.degree + v.degree = β.1.degree := by rw [← map_add Finsupp.degree, ← huv]
    have hsq : (y β) ^ 2 ≤ ((S.R : ℝ) ^ β.1.degree) ^ 2 := by
      calc (y β) ^ 2 ≤ y ⟨2 • u, h2u⟩ * y ⟨2 • v, h2v⟩ := hcs
        _ ≤ ((S.R : ℝ) ^ 2) ^ u.degree * ((S.R : ℝ) ^ 2) ^ v.degree :=
            mul_le_mul hule hvle hv0 (by positivity)
        _ = ((S.R : ℝ) ^ 2) ^ (u.degree + v.degree) := by rw [← pow_add]
        _ = ((S.R : ℝ) ^ 2) ^ β.1.degree := by rw [hdeg_sum]
        _ = ((S.R : ℝ) ^ β.1.degree) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    nlinarith [abs_nonneg (y β), sq_abs (y β), pow_nonneg (Nat.cast_nonneg (α := ℝ) S.R) β.1.degree]
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

private lemma strictlyFeasible_convexCombo_ext {n d J k l : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d}
    {yOpt yFeas : BoundedDegreeIndex (Fin n) l → ℝ}
    (hyOpt : MeasureSDPExtendedFeasible S F k l yOpt)
    (hyFeas : MeasureSDPExtendedStrictlyFeasible S F k l yFeas)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    MeasureSDPExtendedStrictlyFeasible S F k l ((1 - δ) • yOpt + δ • yFeas) := by
  obtain ⟨hyOpt_lin, hyOpt_0, hyOpt_psd⟩ := measureSDPExtendedFeasible_iff.mp hyOpt
  obtain ⟨hyFeas_lin, hyFeas_0, hyFeas_pd⟩ := measureSDPExtendedStrictlyFeasible_iff.mp hyFeas
  refine measureSDPExtendedStrictlyFeasible_iff.mpr ⟨?_, ?_, fun j ↦ ?_⟩
  · ext α
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Pi.zero_apply]
    have h1 : (∑ β, extendedInvarianceMatrix F k l α β * ((1 - δ) * yOpt β)) =
        (1 - δ) * ((extendedInvarianceMatrix F k l).mulVec yOpt α) := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; congr 1; ext β; ring
    have h2 : (∑ β, extendedInvarianceMatrix F k l α β * (δ * yFeas β)) =
        δ * ((extendedInvarianceMatrix F k l).mulVec yFeas α) := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; congr 1; ext β; ring
    rw [h1, h2, hyOpt_lin, hyFeas_lin]; simp
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hyOpt_0, hyFeas_0]; ring
  · have hmat : localizingMomentMatrix S l ((1 - δ) • yOpt + δ • yFeas) j =
        (1 - δ) • localizingMomentMatrix S l yOpt j +
          δ • localizingMomentMatrix S l yFeas j := by
      ext α β
      simp only [localizingMomentMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      set p := S.sigmaExt j * monomial (α.1 + β.1) 1
      conv_lhs => rw [p.as_sum, map_sum]
      conv_rhs => arg 1; arg 2; rw [p.as_sum, map_sum]
      conv_rhs => arg 2; arg 2; rw [p.as_sum, map_sum]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext s
      simp only [truncatedRieszFunctional_def, rieszFunctional_monomial, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hmat, add_comm]
    exact ((hyFeas_pd j).smul hδ0).add_posSemidef ((hyOpt_psd j).smul (by linarith))

/-- **Theorem 4.3 (Infinite-Data Convergence of `MeasureSDPData` to `MeasureSDPExtended`)**:
under Assumptions 4.1–4.3 and continuity of the objective `cost`, any sequence `y^m` of optimal
solutions of `MeasureSDPData` almost surely has a convergent subsequence whose limit is optimal
for `MeasureSDPExtended`. -/
theorem ae_tendsto_subseq_isMeasureSDPDataOptimal {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (hσ : ∀ j : Fin J, S.sigma j ≠ 0)
    (hball : ∃ j₀ : Fin J,
      S.sigma j₀ = (S.R : MvPolynomial (Fin n) ℝ) ^ 2 - ∑ i : Fin n, X i ^ 2)
    (F : PolyMapData n d) (hFS : MapsTo F.evalMap S.domain S.domain)
    (hFindep : PolyMapIndependentIncrements F)
    {μ : Measure (Fin n → ℝ)} (hμ : MeasureLPFeasible S.domain F μ)
    (hμ_supp : HasNonAlgebraicSupport μ)
    (ν : ProbabilityMeasure (Fin n → ℝ))
    (hνS : (ν : Measure (Fin n → ℝ)) S.domainᶜ = 0)
    (hν_supp : HasNonAlgebraicSupport (ν : Measure (Fin n → ℝ)))
    {k l : ℕ} (hk : 1 ≤ k) (hkl : d * k ≤ l) (hl_even : Even l)
    {cost : (BoundedDegreeIndex (Fin n) l → ℝ) → ℝ} (hcost : Continuous cost)
    (ySeq : (ℕ → Fin n → ℝ) → ℕ → BoundedDegreeIndex (Fin n) l → ℝ)
    (hySeq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      ∀ᶠ m in atTop,
        IsMeasureSDPDataOptimal S k l m (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i)) cost (ySeq ω m)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (ν : Measure (Fin n → ℝ))),
      ∃ (yStar : BoundedDegreeIndex (Fin n) l → ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧
          Tendsto (ySeq ω ∘ φ) atTop (𝓝 yStar) ∧
          IsMeasureSDPExtendedOptimal S F k l cost yStar := by
  have hyFeas_strict := hμ.truncation_strictlyFeasible_sdpExtended hσ hFS hμ_supp hk hkl
  set yFeas := truncateMoments l (measureMoment μ)
  have hcomp_lmi : IsCompact (momentLmiSet S l) := isCompact_momentLmiSet S hball hl_even
  have hcomp_ext : IsCompact {y | MeasureSDPExtendedFeasible S F k l y} := by
    have hclosed_lin : IsClosed {y : BoundedDegreeIndex (Fin n) l → ℝ |
        (extendedInvarianceMatrix F k l).mulVec y = 0} := by
      refine isClosed_eq ?_ continuous_const
      refine continuous_pi fun α ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum'' fun β _ ↦ continuous_const.mul (continuous_apply β)
    have heq_inter : {y | MeasureSDPExtendedFeasible S F k l y} =
        {y | (extendedInvarianceMatrix F k l).mulVec y = 0} ∩ momentLmiSet S l := by
      ext y; simp [measureSDPExtendedFeasible_iff, momentLmiSet_def]
    rw [heq_inter]
    exact IsCompact.of_isClosed_subset hcomp_lmi (hclosed_lin.inter hcomp_lmi.isClosed)
      Set.inter_subset_right
  obtain ⟨yOpt, hyOpt_feas_mem, hyOpt_min⟩ :=
    hcomp_ext.exists_isMinOn ⟨yFeas, hyFeas_strict.toFeasible⟩ hcost.continuousOn
  have hyOpt : IsMeasureSDPExtendedOptimal S F k l cost yOpt :=
    isMeasureSDPExtendedOptimal_iff.mpr ⟨hyOpt_feas_mem, fun z hz ↦ hyOpt_min hz⟩
  filter_upwards [hySeq, ae_eventually_rank_edmdDataMatrixP S.isCompact_domain ν hνS hν_supp l,
    ae_eventually_eq_approxLieMatrix_of_le S.isCompact_domain F ν hνS hν_supp hkl]
    with ω hopt_ev hrankP hL
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hopt_ev
  have hmem_lmi : ∀ r : ℕ, ySeq ω (r + M₀) ∈ momentLmiSet S l := by
    intro r
    obtain ⟨_, hy0, hpsd⟩ := measureSDPDataFeasible_iff.mp
      (isMeasureSDPDataOptimal_iff.mp (hM₀ (r + M₀) (Nat.le_add_left M₀ r))).1
    exact ⟨hy0, hpsd⟩
  obtain ⟨yStar, hyStar_lmi, ψ, hψ_mono, hψ_lim⟩ := hcomp_lmi.tendsto_subseq hmem_lmi
  let φ : ℕ → ℕ := fun r ↦ ψ r + M₀
  have hφ_mono : StrictMono φ := hψ_mono.add_const M₀
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hyStar_lin : (extendedInvarianceMatrix F k l).mulVec yStar = 0 := by
    have hmul_lim :
        Tendsto
          (fun r : ℕ ↦
            (approxLieMatrix k l (φ r) (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i))).mulVec
              (ySeq ω (φ r)))
          atTop (𝓝 ((extendedInvarianceMatrix F k l).mulVec yStar)) := by
      refine tendsto_pi_nhds.mpr fun α ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine tendsto_finsetSum'' fun β _ ↦ ?_
      exact ((((continuous_apply_apply α β).tendsto _).comp hL.2).comp hφ_top).mul
        (((continuous_apply β).tendsto yStar).comp hψ_lim)
    have hmul_zero :
        (fun r : ℕ ↦
          (approxLieMatrix k l (φ r) (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i))).mulVec
            (ySeq ω (φ r))) = fun _ ↦ 0 := by
      ext r
      exact congrFun (measureSDPDataFeasible_iff.mp
        (isMeasureSDPDataOptimal_iff.mp (hM₀ (φ r) (Nat.le_add_left M₀ (ψ r)))).1).1 _
    rw [hmul_zero] at hmul_lim
    exact tendsto_nhds_unique hmul_lim tendsto_const_nhds
  have hyStar_feas : MeasureSDPExtendedFeasible S F k l yStar :=
    measureSDPExtendedFeasible_iff.mpr ⟨hyStar_lin, hyStar_lmi.1, hyStar_lmi.2⟩
  refine ⟨yStar, φ, hφ_mono, hψ_lim,
    isMeasureSDPExtendedOptimal_iff.mpr ⟨hyStar_feas, fun z hz ↦ ?_⟩⟩
  refine ((isMeasureSDPExtendedOptimal_iff.mp hyOpt).2 z hz).trans' ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let seg : ℝ → BoundedDegreeIndex (Fin n) l → ℝ := fun t ↦ (1 - t) • yOpt + t • yFeas
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨δ_ball, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hcost.comp hseg_cont).continuousAt ε hε
  let δ : ℝ := min (1 / 2) (δ_ball / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hδ_pos)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_dist : dist δ 0 < δ_ball := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  let yEps := seg δ
  have hcost_yEps : cost yEps ≤ cost yOpt + ε := by
    have hd := hδ_ball hδ_dist
    have hseg0 : (cost ∘ seg) 0 = cost yOpt := by simp [seg]
    rw [hseg0, Real.dist_eq] at hd
    linarith [(le_abs_self (cost yEps - cost yOpt)).trans hd.le]
  obtain ⟨hyEpsM_lim, hev_yEpsM_sfeas⟩ := eventually_strictlyFeasible_projection S F hFindep hkl
    (strictlyFeasible_convexCombo_ext hyOpt_feas_mem hyFeas_strict hδ0 hδ1) hrankP hL.2
  have hev_le : ∀ᶠ r in atTop, cost (ySeq ω (φ r)) ≤ cost
      (((1 - (reducedApproxLieMatrix k l (φ r) (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i))).pinv *
          reducedApproxLieMatrix k l (φ r) (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i))).mulVec yEps +
        (reducedApproxLieMatrix k l (φ r) (fun i ↦ ω i) (fun i ↦ F.evalMap (ω i))).pinv.mulVec
          (reducedConstraintRhs k))) := by
    filter_upwards [hφ_top.eventually hev_yEpsM_sfeas,
      hφ_top.eventually hopt_ev] with r hsfeas hopt
    exact (isMeasureSDPDataOptimal_iff.mp hopt).2 _ hsfeas.toFeasible
  exact (le_of_tendsto_of_tendsto ((hcost.tendsto yStar).comp hψ_lim)
    (((hcost.tendsto yEps).comp hyEpsM_lim).comp hφ_top) hev_le).trans hcost_yEps

end InfiniteDataConvergence

/-! ### Failure counterexample without strict feasibility (Section 4.4, Eq. (22)–(23)) -/

section FailureCounterexample

/-- Two-dimensional moment feasible region `{y = (y₁, y₂) ∈ ℝ² | y₁² ≤ y₂ ∧ y₂ ≤ y₁}` for
`f(x) = 2x - x²` on `[0, 1]` at `(k, l) = (1, 2)` (Section 4.4, Eq. (22)–(23)). -/
def failureMomentRegion : Set (ℝ × ℝ) :=
  {y | y.1 ^ 2 ≤ y.2 ∧ y.2 ≤ y.1}

/-- Explicit definitional formula for `failureMomentRegion`. -/
theorem failureMomentRegion_def :
    failureMomentRegion = {y : ℝ × ℝ | y.1 ^ 2 ≤ y.2 ∧ y.2 ≤ y.1} := by
  unfold failureMomentRegion; rfl

/-- Characterization of membership in `failureMomentRegion`. -/
@[simp, grind =] theorem mem_failureMomentRegion_iff {y : ℝ × ℝ} :
    y ∈ failureMomentRegion ↔ y.1 ^ 2 ≤ y.2 ∧ y.2 ≤ y.1 :=
  Iff.rfl

/-- Equivalence between `y ∈ failureMomentRegion` and the `2 × 2` moment matrix LMI
`![![1, y₁], ![y₁, y₂]] ⪰ 0` paired with `0 ≤ y₁ - y₂`. -/
theorem mem_failureMomentRegion_iff_posSemidef (y : ℝ × ℝ) :
    y ∈ failureMomentRegion ↔
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else y.1) else (if j = 0 then y.1 else y.2) :
        Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
        0 ≤ y.1 - y.2 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, sub_nonneg.mpr h2⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [star_trivial]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
        ↓reduceIte, one_ne_zero]
      have hsq :
          v 0 * (1 * v 0 + y.1 * v 1) + v 1 * (y.1 * v 0 + y.2 * v 1) =
            (v 0 + y.1 * v 1) ^ 2 + (y.2 - y.1 ^ 2) * v 1 ^ 2 := by ring
      rw [hsq]; nlinarith [sq_nonneg (v 0 + y.1 * v 1), sq_nonneg (v 1)]
  · rintro ⟨hpsd, h2⟩
    refine ⟨?_, sub_nonneg.mp h2⟩
    have hv := hpsd.dotProduct_mulVec_nonneg ![-y.1, 1]
    rw [star_trivial] at hv
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero] at hv
    linarith

/-- For the exact invariance constraint `y₁ - y₂ = 0` (Eq. (22)), `(1, 1)` is feasible and
minimizes `-y₁`. -/
theorem failureMomentRegion_exact_optimal :
    ((1 : ℝ), (1 : ℝ)) ∈ failureMomentRegion ∩ {y : ℝ × ℝ | y.1 - y.2 = 0} ∧
      ∀ y ∈ failureMomentRegion ∩ {y : ℝ × ℝ | y.1 - y.2 = 0}, -(1 : ℝ) ≤ -y.1 := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
  rintro ⟨y₁, y₂⟩ ⟨⟨h1, _⟩, heq⟩
  simp only [Set.mem_ofPred_eq] at heq
  have hy1 : y₁ ^ 2 ≤ y₁ := by linarith
  nlinarith

/-- For any perturbed linear constraint `α y₁ - β y₂ = 0` with `0 < β` and `1 < α / β`
(Eq. (23)), the feasible region collapses to the singleton `{(0, 0)}`. -/
theorem failureMomentRegion_perturbed_eq_singleton {α β : ℝ} (hβ : 0 < β) (hαβ : 1 < α / β) :
    failureMomentRegion ∩ {y : ℝ × ℝ | α * y.1 - β * y.2 = 0} = {((0 : ℝ), (0 : ℝ))} := by
  ext ⟨y₁, y₂⟩
  simp only [Set.mem_inter_iff, mem_failureMomentRegion_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, heq⟩
    have hβα : β < α := (one_lt_div hβ).mp hαβ
    have hnonneg : 0 ≤ y₁ := le_trans (sq_nonneg y₁) (le_trans h1 h2)
    have hmul : α * y₁ ≤ β * y₁ := by
      have := mul_le_mul_of_nonneg_left h2 hβ.le; linarith
    have hy1_zero : y₁ = 0 := by nlinarith
    have hy2_zero : y₂ = 0 := by
      rw [hy1_zero, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at heq
      exact heq.resolve_left hβ.ne'
    exact ⟨hy1_zero, hy2_zero⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, by ring⟩

/-- Consequently, for every perturbation `α y₁ - β y₂ = 0` with `0 < β` and `1 < α / β`, `(0, 0)`
is the unique feasible and optimal solution of Eq. (23). -/
theorem failureMomentRegion_perturbed_optimal {α β : ℝ} (hβ : 0 < β) (hαβ : 1 < α / β) :
    ((0 : ℝ), (0 : ℝ)) ∈ failureMomentRegion ∩ {y : ℝ × ℝ | α * y.1 - β * y.2 = 0} ∧
      ∀ y ∈ failureMomentRegion ∩ {y : ℝ × ℝ | α * y.1 - β * y.2 = 0}, -(0 : ℝ) ≤ -y.1 := by
  rw [failureMomentRegion_perturbed_eq_singleton hβ hαβ]
  simp

end FailureCounterexample

end Papers.arxiv_2308_15318
