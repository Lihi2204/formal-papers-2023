module

public import Papers.arxiv_2302_02279.LinearSystem

import Papers.arxiv_2302_02279.GlobalStability

/-!
# Sensitivity Analysis of Hoffman Constants for Semi-Infinite Linear Systems

Primal minimax criteria for uniform perturbation stability and lower bounds of Hoffman constants for
semi-infinite linear inequality systems in Banach spaces, an infeasibility counterexample to the
unqualified Hoffman lower bound, instability under vanishing boundary active-set minimax values, and
applications to planar linear systems, formalizing the remainder of Section 4 of Zhou Wei,
Michel Théra, and Jen-Chih Yao, *Primal Characterizations of Stability of Error Bounds for
Semi-infinite Convex Constraint Systems in Banach Spaces* (`arXiv:2302.02279v1`).

## Main declarations

* **Uniform perturbation bound and Hoffman constant lower bound**:
  `Papers.arxiv_2302_02279.hoffmanConstant_perturbation_bound`,
  `Papers.arxiv_2302_02279.iInf_compact_abs_linearMinimaxVal_le_hoffmanConstant`,
  `Papers.arxiv_2302_02279.hoffmanConstant_stability_and_lower_bound`.
* **Infeasible-system counterexample to the unqualified Hoffman lower bound**:
  `Papers.arxiv_2302_02279.hoffmanConstant_eq_zero_of_infeasible_witness`.
* **Instability of Hoffman constants under vanishing boundary minimax values**:
  `Papers.arxiv_2302_02279.exists_perturbation_hoffmanConstant_lt_of_iInf_eq_zero`.
* **Planar stability and instability applications**:
  `Papers.arxiv_2302_02279.example41_hoffman_stability_and_bound`,
  `Papers.arxiv_2302_02279.example42_hoffman_instability_via_thm41b`.

## Source correspondence

Read against `stability_of_error_bound_for_SCC.tex`
(`arXiv:2302.02279v1`, Section 4, lines 1253–1372):

* `\label{th4.1}` item `(a)`, `\label{4-8a}` (lines 1258–1270,
  1279–1308): `hoffmanConstant_perturbation_bound`,
  `iInf_compact_abs_linearMinimaxVal_le_hoffmanConstant`,
  `hoffmanConstant_stability_and_lower_bound`, and the infeasibility counterexample
  `hoffmanConstant_eq_zero_of_infeasible_witness`.
* `\label{th4.1}` item `(b)` and `\label{4-9a}` (lines 1271–1277, 1309–1310):
  `exists_perturbation_hoffmanConstant_lt_of_iInf_eq_zero`.
* Example 4.1 (`\label{4-10a}`, lines 1315–1342): `example41_hoffman_stability_and_bound`.
* Example 4.2 (`\label{4-12a}`, lines 1347–1372): `example42_hoffman_instability_via_thm41b`.

## Formalization Notes

* **Theorem 4.1(a) (`\label{th4.1}`, equation `\eqref{4-8a}`, lines 1266–1269 and 1303–1307)**:
  The Hoffman constant lower bound `\eqref{4-8a}` omits the feasibility assumption
  `\mathcal{S}_{a^*,b} \neq \emptyset` (`(linearSolSet aStar b).Nonempty`). In the proof at line
  1303, invoking `(i) \Rightarrow (ii)` of `\cref{th3.2}` for the unperturbed system requires
  `\mathrm{bdry}(\mathcal{S}_{a^*,b}) \neq \emptyset`; when `\mathcal{S}_{a^*,b} = \emptyset` (for
  example on `\mathbb{X} = \mathbb{R}` and `T = \{1, 2\}` with `a^*(1) = 1`, `a^*(2) = -1`, and
  `b(1) = b(2) = -1`), condition `\eqref{4-6a}` holds with value `1 > 0` while `\sigma(a^*,b) = 0`
  (`hoffmanConstant_eq_zero_of_infeasible_witness`). Restoring `(linearSolSet aStar b).Nonempty`
  repairs `\eqref{4-8a}` without needing positivity of the minimax infimum
  (`iInf_compact_abs_linearMinimaxVal_le_hoffmanConstant`), whereas the uniform perturbation bound
  `\eqref{4-7a}` holds unconditionally (`hoffmanConstant_perturbation_bound`). Compact subsets
  `J \subseteq T` in `\eqref{4-6a}` and `\eqref{4-8a}` range over nonempty compact subsets
  (`J.Nonempty ∧ IsCompact J`), matching the nonempty compact active index sets `J_{a^*,b}(x)`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2302_02279

/-! ### Private linear-system to max-constraint bridges -/

section LinearStabilityBridges

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma sublevelZero_maxConstraint_linearConstraintMap
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b) :
    sublevelZero (maxConstraint (linearConstraintMap ha hb) : X → ℝ) = linearSolSet aStar b := by
  rw [coe_maxConstraint, ← systemSolSet_eq_sublevelZero, systemSolSet_linearConstraintMap]

private lemma minUnitDirDeriv_maxConstraint_linearConstraintMap
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    (x : X) :
    minUnitDirDeriv (maxConstraint (linearConstraintMap ha hb) : X → ℝ) x =
      linearMinimaxVal aStar (linearActiveSet aStar b x) := by
  rw [coe_maxConstraint, maxConstraintFun_linearConstraintMap,
    minUnitDirDeriv_linearMaxResidual ha hb]

private lemma hoffmanConstant_perturbed_eq_globalErrorModulus_linearTilt
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    (x₀ : X) (uStar : StrongDual ℝ X) (ε : ℝ) :
    hoffmanConstant (perturbedLinearAStar aStar uStar ε) (perturbedLinearB b uStar x₀ ε) =
      globalErrorModulus
        (linearTiltFun (maxConstraint (linearConstraintMap ha hb)) x₀ uStar ε) := by
  rw [hoffmanConstant_eq_systemGlobalErrorModulus (continuous_perturbedLinearAStar ha uStar ε)
      (continuous_perturbedLinearB hb uStar x₀ ε),
    linearConstraintMap_perturbed ha hb x₀ uStar ε,
    systemGlobalErrorModulus_eq_globalErrorModulus,
    ← coe_maxConstraint, maxConstraint_systemLinearTilt]

end LinearStabilityBridges

/-! ### Uniform perturbation bound, Hoffman lower bound, and instability -/

section HoffmanSensitivity

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

/-- Uniform perturbation lower bound for the Hoffman constant of a semi-infinite linear system over
a nonempty compact index space `T` in a nontrivial Banach space `X`: if the infimum of
`ENNReal.ofReal |linearMinimaxVal aStar J|` over all nonempty compact subsets `J ⊆ T` is strictly
positive, then there exist `c > 0` and `ε > 0` such that every rank-one boundary-anchored
perturbation `(perturbedLinearAStar aStar uTilde ε, perturbedLinearB b uTilde xTilde ε)` with
`xTilde ∈ frontier (linearSolSet aStar b)` and `uTilde` in the dual closed unit ball satisfies
`ENNReal.ofReal c ≤ hoffmanConstant (perturbedLinearAStar aStar uTilde ε)
  (perturbedLinearB b uTilde xTilde ε)`. -/
theorem hoffmanConstant_perturbation_bound {aStar : T → StrongDual ℝ X} (ha : Continuous aStar)
    {b : T → ℝ} (hb : Continuous b)
    (hpos : 0 < ⨅ (J : Set T) (_ : J.Nonempty ∧ IsCompact J),
      ENNReal.ofReal |linearMinimaxVal aStar J|) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ xTilde ∈ frontier (linearSolSet aStar b),
        ∀ uTilde ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
          ENNReal.ofReal c ≤
            hoffmanConstant (perturbedLinearAStar aStar uTilde ε)
              (perturbedLinearB b uTilde xTilde ε) := by
  set m : ℝ≥0∞ :=
    ⨅ (J : Set T) (_ : J.Nonempty ∧ IsCompact J), ENNReal.ofReal |linearMinimaxVal aStar J|
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hm_lt_top : m < ⊤ :=
    (iInf₂_le ({t₀} : Set T) ⟨singleton_nonempty t₀, isCompact_singleton⟩).trans_lt
      ENNReal.ofReal_lt_top
  set τ : ℝ := m.toReal
  have hτ_pos : 0 < τ := ENNReal.toReal_pos hpos.ne' hm_lt_top.ne
  have hm_eq : ENNReal.ofReal τ = m := ENNReal.ofReal_toReal hm_lt_top.ne
  set F : C(T × X, ℝ) := linearConstraintMap ha hb
  have hdir_ge (x : X) : τ ≤ |minUnitDirDeriv (maxConstraint F) x| := by
    rw [minUnitDirDeriv_maxConstraint_linearConstraintMap ha hb x]
    have hle_enn : ENNReal.ofReal τ ≤
        ENNReal.ofReal |linearMinimaxVal aStar (linearActiveSet aStar b x)| := by
      rw [hm_eq]
      exact iInf₂_le (linearActiveSet aStar b x)
        ⟨nonempty_linearActiveSet ha hb x, isCompact_linearActiveSet ha hb x⟩
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 hle_enn
  have htfae := globalStability_maxConstraint_tfae
    (convexOn_constraintSlice_linearConstraintMap ha hb)
  have hcond1 : ∃ τ : ℝ, 0 < τ ∧
      (∀ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
        τ ≤ |minUnitDirDeriv (maxConstraint F) x₀|) ∧
      ∀ (z x : ℕ → X),
        (∀ k : ℕ, z k ∈ interior (sublevelZero (maxConstraint F)) ∧
          x k ∈ frontier (sublevelZero (maxConstraint F))) →
        Tendsto (fun k ↦ (maxConstraint F (z k) - maxConstraint F (x k)) / ‖z k - x k‖)
          atTop (𝓝 0) →
        ENNReal.ofReal τ ≤
          Filter.liminf
            (fun k ↦ ENNReal.ofReal |minUnitDirDeriv (maxConstraint F) (z k)|) atTop := by
    refine ⟨τ, hτ_pos, fun x₀ _ ↦ hdir_ge x₀, fun z _ _ _ ↦ ?_⟩
    exact Filter.le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal (hdir_ge (z k)))
  obtain ⟨c, hc, ε, hε, htilt⟩ := (htfae.out 1 3).1 hcond1
  refine ⟨c, hc, ε, hε, fun xTilde hxTilde uTilde huTilde ↦ ?_⟩
  rw [hoffmanConstant_perturbed_eq_globalErrorModulus_linearTilt ha hb xTilde uTilde ε]
  have hxTilde' : xTilde ∈ frontier (sublevelZero (maxConstraint F)) := by
    rwa [sublevelZero_maxConstraint_linearConstraintMap ha hb]
  exact htilt xTilde hxTilde' uTilde huTilde

/-- Lower bound of `hoffmanConstant aStar b` by the infimum of
`ENNReal.ofReal |linearMinimaxVal aStar J|` over all nonempty compact subsets `J ⊆ T` whenever
`linearSolSet aStar b` is nonempty over a nonempty compact index space `T` in a nontrivial Banach
space `X`. -/
theorem iInf_compact_abs_linearMinimaxVal_le_hoffmanConstant
    {aStar : T → StrongDual ℝ X} (ha : Continuous aStar) {b : T → ℝ} (hb : Continuous b)
    (hsol : (linearSolSet aStar b).Nonempty) :
    (⨅ (J : Set T) (_ : J.Nonempty ∧ IsCompact J), ENNReal.ofReal |linearMinimaxVal aStar J|) ≤
      hoffmanConstant aStar b := by
  set F : C(T × X, ℝ) := linearConstraintMap ha hb
  have hsub : (sublevelZero (maxConstraint F)).Nonempty := by
    rwa [sublevelZero_maxConstraint_linearConstraintMap ha hb]
  have hcor := iInf_frontier_abs_minUnitDirDeriv_le_globalErrorModulus
    (convexOn_constraintSlice_linearConstraintMap ha hb) hsub
  have hmod : globalErrorModulus (maxConstraint F) = hoffmanConstant aStar b := by
    rw [coe_maxConstraint, ← systemGlobalErrorModulus_eq_globalErrorModulus,
      ← hoffmanConstant_eq_systemGlobalErrorModulus ha hb]
  rw [hmod] at hcor
  refine (le_iInf fun x₀ ↦ le_iInf fun _ ↦ ?_).trans hcor
  rw [minUnitDirDeriv_maxConstraint_linearConstraintMap ha hb x₀]
  exact iInf₂_le (linearActiveSet aStar b x₀)
    ⟨nonempty_linearActiveSet ha hb x₀, isCompact_linearActiveSet ha hb x₀⟩

/-- Combined Hoffman constant perturbation stability and lower bound for a feasible semi-infinite
linear system over a nonempty compact index space `T` in a nontrivial Banach space `X` when the
nonempty-compact minimax infimum is strictly positive. -/
theorem hoffmanConstant_stability_and_lower_bound {aStar : T → StrongDual ℝ X}
    (ha : Continuous aStar) {b : T → ℝ} (hb : Continuous b)
    (hpos : 0 < ⨅ (J : Set T) (_ : J.Nonempty ∧ IsCompact J),
      ENNReal.ofReal |linearMinimaxVal aStar J|)
    (hsol : (linearSolSet aStar b).Nonempty) :
    (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ xTilde ∈ frontier (linearSolSet aStar b),
        ∀ uTilde ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
          ENNReal.ofReal c ≤
            hoffmanConstant (perturbedLinearAStar aStar uTilde ε)
              (perturbedLinearB b uTilde xTilde ε)) ∧
      (⨅ (J : Set T) (_ : J.Nonempty ∧ IsCompact J),
        ENNReal.ofReal |linearMinimaxVal aStar J|) ≤ hoffmanConstant aStar b :=
  ⟨hoffmanConstant_perturbation_bound ha hb hpos,
    iInf_compact_abs_linearMinimaxVal_le_hoffmanConstant ha hb hsol⟩

/-- Instability of the Hoffman constant under vanishing boundary active-set minimax values: if
there exists a sequence `xSeq` in `frontier (linearSolSet aStar b)` along which the infimum of
`ENNReal.ofReal |linearMinimaxVal aStar (linearActiveSet aStar b (xSeq k))|` equals `0`, then for
every `ε > 0` there exist `xEps ∈ frontier (linearSolSet aStar b)` and `uEps : StrongDual ℝ X` with
`‖uEps‖ ≤ ε` such that `hoffmanConstant (fun t ↦ aStar t + uEps) (fun t ↦ b t + uEps xEps) <
ENNReal.ofReal ε`. -/
theorem exists_perturbation_hoffmanConstant_lt_of_iInf_eq_zero
    {aStar : T → StrongDual ℝ X} (ha : Continuous aStar) {b : T → ℝ} (hb : Continuous b)
    {xSeq : ℕ → X} (hxSeq : ∀ k : ℕ, xSeq k ∈ frontier (linearSolSet aStar b))
    (hzero : (⨅ k : ℕ,
      ENNReal.ofReal |linearMinimaxVal aStar (linearActiveSet aStar b (xSeq k))|) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ xEps ∈ frontier (linearSolSet aStar b), ∃ uEps : StrongDual ℝ X,
      ‖uEps‖ ≤ ε ∧
        hoffmanConstant (fun t ↦ aStar t + uEps) (fun t ↦ b t + uEps xEps) <
          ENNReal.ofReal ε := by
  by_contra! hge
  set F : C(T × X, ℝ) := linearConstraintMap ha hb
  have hf : ConvexOn ℝ Set.univ (maxConstraint F : X → ℝ) :=
    convexOn_maxConstraint (convexOn_constraintSlice_linearConstraintMap ha hb)
  have htilt : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
        ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
          ENNReal.ofReal c ≤ globalErrorModulus (linearTiltFun (maxConstraint F) x₀ uStar δ) := by
    refine ⟨ε, hε, ε, hε, fun x₀ hx₀ uStar huStar ↦ ?_⟩
    have hx₀_lin : x₀ ∈ frontier (linearSolSet aStar b) := by
      rwa [sublevelZero_maxConstraint_linearConstraintMap ha hb] at hx₀
    have hu_norm : ‖uStar‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using huStar
    set uEps : StrongDual ℝ X := ε • uStar
    have huEps_norm : ‖uEps‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [norm_nonneg uStar]
    have ha_eq : (fun t : T ↦ aStar t + uEps) = perturbedLinearAStar aStar uStar ε := by
      rw [perturbedLinearAStar_def]
    have hb_eq : (fun t : T ↦ b t + uEps x₀) = perturbedLinearB b uStar x₀ ε := by
      rw [perturbedLinearB_def]
      ext t
      simp [uEps]
    have hle := hge x₀ hx₀_lin uEps huEps_norm
    rw [ha_eq, hb_eq, hoffmanConstant_perturbed_eq_globalErrorModulus_linearTilt ha hb x₀ uStar ε]
      at hle
    exact hle
  obtain ⟨τ, hτ_pos, hfront⟩ := exists_pos_forall_le_abs_minUnitDirDeriv_of_linearTilt hf htilt
  have hle_zero : ENNReal.ofReal τ ≤ 0 := by
    rw [← hzero]
    refine le_iInf fun k ↦ ENNReal.ofReal_le_ofReal ?_
    have hxk : xSeq k ∈ frontier (sublevelZero (maxConstraint F)) := by
      rw [sublevelZero_maxConstraint_linearConstraintMap ha hb]
      exact hxSeq k
    have hbound := hfront (xSeq k) hxk
    rwa [minUnitDirDeriv_maxConstraint_linearConstraintMap ha hb (xSeq k)] at hbound
  exact (ENNReal.ofReal_pos.2 hτ_pos).ne' (nonpos_iff_eq_zero.1 hle_zero)

end HoffmanSensitivity

/-! ### Infeasible-system counterexample and planar system applications -/

section CounterexampleAndExamples

/-- Infeasible semi-infinite linear system on `X = ℝ` and `T = Fin 2` with
`aStar = ![id, -id]` and `b = ![-1, -1]`: both `aStar` and `b` are continuous, `aStar t ≠ 0` for
all `t`, `linearSolSet aStar b = ∅`, and the infimum of `ENNReal.ofReal |linearMinimaxVal aStar J|`
over all nonempty compact subsets `J ⊆ Fin 2` equals `1 > 0`, yet `hoffmanConstant aStar b = 0`,
showing that the Hoffman lower bound fails without `(linearSolSet aStar b).Nonempty`. -/
theorem hoffmanConstant_eq_zero_of_infeasible_witness :
    let aStar : Fin 2 → StrongDual ℝ ℝ :=
      ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ]
    let b : Fin 2 → ℝ := ![-1, -1]
    Continuous aStar ∧ Continuous b ∧
      (∀ t : Fin 2, aStar t ≠ 0) ∧
      linearSolSet aStar b = ∅ ∧
      (⨅ (J : Set (Fin 2)) (_ : J.Nonempty ∧ IsCompact J),
        ENNReal.ofReal |linearMinimaxVal aStar J|) = 1 ∧
      0 < (⨅ (J : Set (Fin 2)) (_ : J.Nonempty ∧ IsCompact J),
        ENNReal.ofReal |linearMinimaxVal aStar J|) ∧
      hoffmanConstant aStar b = 0 ∧
      ¬ ((⨅ (J : Set (Fin 2)) (_ : J.Nonempty ∧ IsCompact J),
        ENNReal.ofReal |linearMinimaxVal aStar J|) ≤ hoffmanConstant aStar b) := by
  intro aStar b
  have ha : Continuous aStar := continuous_of_discreteTopology
  have hb : Continuous b := continuous_of_discreteTopology
  have hne_zero : ∀ t : Fin 2, aStar t ≠ 0 := by
    intro t ht
    have hev := DFunLike.congr_fun ht (1 : ℝ)
    fin_cases t <;> norm_num [aStar] at hev
  have hsol_empty : linearSolSet aStar b = ∅ := by
    ext x
    rw [mem_linearSolSet_iff, Fin.forall_fin_two]
    simp only [mem_empty_iff_false, iff_false, not_and, aStar, b, Matrix.cons_val_zero,
      ContinuousLinearMap.id_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_apply]
    intro hx0 hx1
    linarith
  have hsph : Metric.sphere (0 : ℝ) 1 = {(-1 : ℝ), 1} := by
    ext h
    simp [abs_eq zero_le_one, or_comm]
  have habs_J {J : Set (Fin 2)} (hJ : J.Nonempty) : |linearMinimaxVal aStar J| = 1 := by
    by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
    · have hJ_eq : J = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hJ_eq, linearMinimaxVal_def, hsph, image_pair, image_pair, image_pair, csSup_pair,
        csSup_pair, csInf_pair]
      norm_num [aStar]
    · have hJ_eq : J = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hJ_eq, linearMinimaxVal_def, hsph, image_pair, image_singleton, image_singleton,
        csSup_singleton, csSup_singleton, csInf_pair]
      norm_num [aStar]
    · have hJ_eq : J = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hJ_eq, linearMinimaxVal_def, hsph, image_pair, image_singleton, image_singleton,
        csSup_singleton, csSup_singleton, csInf_pair]
      norm_num [aStar]
    · obtain ⟨i, hi⟩ := hJ
      fin_cases i <;> contradiction
  have hinf_one :
      (⨅ (J : Set (Fin 2)) (_ : J.Nonempty ∧ IsCompact J),
        ENNReal.ofReal |linearMinimaxVal aStar J|) = 1 := by
    refine le_antisymm ?_ ?_
    · refine (iInf₂_le ({(0 : Fin 2)} : Set (Fin 2))
        ⟨singleton_nonempty 0, isCompact_singleton⟩).trans ?_
      rw [habs_J (singleton_nonempty 0), ENNReal.ofReal_one]
    · refine le_iInf fun J ↦ le_iInf fun ⟨hJ, _⟩ ↦ ?_
      rw [habs_J hJ, ENNReal.ofReal_one]
  have hhoff_zero : hoffmanConstant aStar b = 0 := by
    rw [hoffmanConstant_eq_systemGlobalErrorModulus ha hb,
      systemGlobalErrorModulus_eq_globalErrorModulus]
    apply globalErrorModulus_eq_zero_of_sublevelZero_eq_empty
    rw [← systemSolSet_eq_sublevelZero, systemSolSet_linearConstraintMap ha hb, hsol_empty]
  refine ⟨ha, hb, hne_zero, hsol_empty, hinf_one, ?_, hhoff_zero, ?_⟩
  · rw [hinf_one]
    exact zero_lt_one
  · rw [hinf_one, hhoff_zero]
    simp

/-- Hoffman constant lower bound `ENNReal.ofReal (Real.sqrt 2 / 2) ≤
hoffmanConstant example41AStar example41B` and uniform boundary-anchored perturbation stability for
the three-constraint planar system `(example41AStar, example41B)` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem example41_hoffman_stability_and_bound :
    ENNReal.ofReal (Real.sqrt 2 / 2) ≤ hoffmanConstant example41AStar example41B ∧
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ xTilde ∈ frontier (linearSolSet example41AStar example41B),
          ∀ uTilde ∈ Metric.closedBall (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 1,
            ENNReal.ofReal c ≤
              hoffmanConstant (perturbedLinearAStar example41AStar uTilde ε)
                (perturbedLinearB example41B uTilde xTilde ε) := by
  have hge_inf : ENNReal.ofReal (Real.sqrt 2 / 2) ≤
      ⨅ (J : Set (Fin 3)) (_ : J.Nonempty ∧ IsCompact J),
        ENNReal.ofReal |linearMinimaxVal example41AStar J| :=
    le_iInf fun J ↦ le_iInf fun ⟨hJ, _⟩ ↦
      ENNReal.ofReal_le_ofReal (example41_abs_linearMinimaxVal_ge hJ)
  have hpos : 0 < ⨅ (J : Set (Fin 3)) (_ : J.Nonempty ∧ IsCompact J),
      ENNReal.ofReal |linearMinimaxVal example41AStar J| :=
    (ENNReal.ofReal_pos.2 (by positivity)).trans_le hge_inf
  obtain ⟨hstab, hlow⟩ := hoffmanConstant_stability_and_lower_bound
    continuous_of_discreteTopology continuous_of_discreteTopology hpos
    ⟨0, zero_mem_linearSolSet_example41⟩
  exact ⟨hge_inf.trans hlow, hstab⟩

/-- Boundary-sequence instability for the two-constraint planar system
`(example42AStar, example42B)` via the constant origin sequence `fun _ ↦ 0` in
`frontier (linearSolSet example42AStar example42B)`: for every `ε > 0`, there exist
`xEps ∈ frontier (linearSolSet example42AStar example42B)` and
`uEps : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))` with `‖uEps‖ ≤ ε` such that
`hoffmanConstant (fun t ↦ example42AStar t + uEps) (fun t ↦ example42B t + uEps xEps) <
ENNReal.ofReal ε`. -/
theorem example42_hoffman_instability_via_thm41b {ε : ℝ} (hε : 0 < ε) :
    ∃ xEps ∈ frontier (linearSolSet example42AStar example42B),
      ∃ uEps : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
        ‖uEps‖ ≤ ε ∧
          hoffmanConstant (fun t ↦ example42AStar t + uEps)
            (fun t ↦ example42B t + uEps xEps) < ENNReal.ofReal ε := by
  refine exists_perturbation_hoffmanConstant_lt_of_iInf_eq_zero
    continuous_of_discreteTopology continuous_of_discreteTopology
    (xSeq := fun _ ↦ 0) (fun _ ↦ zero_mem_frontier_linearSolSet_example42) ?_ hε
  simp [linearActiveSet_example42_zero, example42_linearMinimaxVal_univ]

end CounterexampleAndExamples

end Papers.arxiv_2302_02279

end

end
