module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_09659.FinitePriceCuttingPlanes

/-!
# Double Column Generation and Separation Subproblems for Finite Price and Uncertainty Sets

This module formalizes Section 6 (`sec:finitePcal_finiteUcal_body`) and Section EC.7
(`sec:finitePcal_finiteUcal`, Sections EC.7.1–EC.7.3) of Xinyi Guan and Velibor V. Mišić,
"Randomized Robust Price Optimization" (`arXiv:2306.09659v2`), covering the primal–dual minimax
framework for finite price and uncertainty sets, the double column generation (`DoubleCG`)
framework with `PrimalCG` and `DualCG` subroutines, and the exact MILP and MIECP reformulations
of the separation subproblems under linear, semi-log, and log-log demand models:

1. **Primal–dual minimax duality and double column generation bounds**: `dualDiscreteValue`,
   von Neumann's finite-matrix minimax equality equating `rrpoDiscreteValue` and
   `dualDiscreteValue`, monotonicity of restricted primal values and antitonicity of
   restricted dual values, the sandwich bound `Z_{P, Phat} ≤ Z^*_RR ≤ Z_{D, Uhat}`, exact
   termination when the bounds coincide, and `PrimalCG`/`DualCG` optimality and strict-cut
   certificates.
2. **Primal and dual separation subproblems for linear, semi-log, and log-log demand**: convexity
   in `u` of all three `PrimalCG` separation objectives, exact MILP equivalence for linear-demand
   `DualCG` separation via the average demand parameter `avgDemandParams`, and exact
   MIECP reformulations for semi-log and log-log `DualCG` separation both under strictly positive
   weights and unconditionally on the positive support `Uhat.filter (fun u ↦ 0 < lam u)`.
3. **EC.7.1 dual separation marginalization quantifier/index mismatch**: formalization of the
   `arXiv:2306.09659v2` Section EC.7.1 dual separation constraints
   (`PublishedEC7DualSelectionFeasible`) together with a concrete two-product counterexample
   (`ec7_dualSep_index_mismatch_counterexample`,
   `not_existsUnique_mem_of_publishedEC7DualSelectionFeasible`) on `P = ![{1, 2}, {2, 3}]`.

## Main declarations

- `dualDiscreteValue`, `dualDiscreteValue_def`,
  `bddBelow_dualDiscreteValue`, `rrpoDiscreteValue_eq_dual_finite`,
  `rrpoDiscreteValue_mono_left`, `dualDiscreteValue_antimono_right`,
  `dcg_lower_upper_bounds`, `dcg_optimal_of_bounds_eq`.
- `IsPrimalEpigraphFeasible`, `isPrimalEpigraphFeasible_def`,
  `isPrimalEpigraphFeasible_iff`, `primalCG_optimal_of_separation_ge`,
  `primalCG_cut_not_mem`, `IsDualEpigraphFeasible`,
  `isDualEpigraphFeasible_def`, `isDualEpigraphFeasible_iff`,
  `dualCG_optimal_of_separation_le`, `dualCG_cut_not_mem`.
- `IsBinaryLinearFeasible`, `isBinaryLinearFeasible_def`,
  `isBinaryLinearFeasible_iff`, `binaryRepUncertaintySet`,
  `binaryRepUncertaintySet_def`, `mem_binaryRepUncertaintySet_iff`,
  `finite_binaryRepUncertaintySet`, `primalSep_binaryRep_eq`,
  `primalSepLinearMap`, `primalSepLinearMap_def`,
  `primalSepLinearMap_apply`, `convexOn_primalSep_linear`,
  `convexOn_primalSep_semiLog`, `convexOn_primalSep_logLog`.
- `avgDemandParams`, `avgDemandParams_def`,
  `sum_mul_linearRevenue_eq_linearRevenue_avg`, `dualSepLinearMILPObj`,
  `dualSepLinearMILPObj_def`, `dualSepLinear_eq_milp`,
  `PublishedEC7DualSelectionFeasible`, `publishedEC7DualSelectionFeasible_def`,
  `publishedEC7DualSelectionFeasible_iff`, `ec7_dualSep_index_mismatch_counterexample`,
  `not_existsUnique_mem_of_publishedEC7DualSelectionFeasible`.
- `dualSepSemiLogMIECPObj`, `dualSepSemiLogMIECPObj_def`,
  `dualSepSemiLog_log_eq_miecP`, `dualSepSemiLog_log_eq_miecP_of_simplex`,
  `dualSepLogLogMIECPObj`, `dualSepLogLogMIECPObj_def`,
  `dualSepLogLog_log_eq_miecP`, `dualSepLogLog_log_eq_miecP_of_simplex`.
- `rrpoDiscreteValue_eq_dual_finite_witness`, `dcg_optimal_of_bounds_eq_witness`,
  `dualSepLinear_eq_milp_witness`, `dualSepSemiLog_log_eq_miecP_witness`,
  `dualSepLogLog_log_eq_miecP_witness`: concrete two-product non-degenerate witnesses.

## Source correspondence

- Section 6 (`sec:finitePcal_finiteUcal_body`) and Section EC.7 (`sec:finitePcal_finiteUcal`,
  `prob:RRPO_DCG_primal`, `prob:RRPO_DCG_dual`, `prob:restricted_primal`, `prob:restricted_dual`,
  `prob:restricted_primal_epigraph`, `prob:restricted_dual_epigraph`, `alg:doubleCG`,
  `alg:primalCG`, `prob:primal_DR_epigraph`, `prob:primal_separation`, `alg:dualCG`,
  `prob:dual_DR_epigraph`, `prob:dual_separation`) of `arXiv:2306.09659v2`.
- Section EC.7.1 (`subsec:finitePcal_finiteUcal_linear`) of `arXiv:2306.09659v2`.
- Section EC.7.2 (`subsec:finitePcal_finiteUcal_semilog`,
  `eq:finitePcal_finiteUcal_semilog_biconjugate_precursor`,
  `prob:finitePcal_finiteUcal_semilog_dual_separation`) of `arXiv:2306.09659v2`.
- Section EC.7.3 (`subsec:finitePcal_finiteUcal_loglog`,
  `prob:finitePcal_finiteUcal_loglog_dual_separation`) of `arXiv:2306.09659v2`.

## Formalization notes

1. **Section EC.7.1 (`subsec:finitePcal_finiteUcal_linear`, dual separation MILP,
   `arXiv:2306.09659v2`, lines 2873–2874)**:
   - The first marginalization constraint writes
     `\sum_{t_2 \in \mathcal{P}_j} y_{i,j,t_1,t_2} = x_{i,t_1}` with quantifier
     `t_2 \in \mathcal{P}_j` instead of `t_1 \in \mathcal{P}_i`, and the second writes
     `\sum_{t_1 \in \mathcal{P}_i} y_{i,j,t_1,t_2} = x_{j,t_1}` with `x_{j,t_1}` and
     quantifier `t_1 \in \mathcal{P}_i` instead of `x_{j,t_2}` and `t_2 \in \mathcal{P}_j`.
   - Formalized in `PublishedEC7DualSelectionFeasible` and refuted on `P = ![{1, 2}, {2, 3}]` in
     `ec7_dualSep_index_mismatch_counterexample` and
     `not_existsUnique_mem_of_publishedEC7DualSelectionFeasible` (repaired in
     `LinearSelectionFeasible` and `dualSepLinear_eq_milp`).
-/

@[expose] public section

namespace Papers.arxiv_2306_09659

/-! ### Private helpers -/

section PrivateHelpers

private lemma bddAbove_finset_image {α : Type*} (s : Finset α) (f : α → ℝ) :
    BddAbove (f '' (s : Set α)) :=
  (s.finite_toSet.image f).bddAbove

private lemma bddBelow_finset_image {α : Type*} (s : Finset α) (f : α → ℝ) :
    BddBelow (f '' (s : Set α)) :=
  (s.finite_toSet.image f).bddBelow

private noncomputable def extendWeight {E : Type*} (P : Finset E)
    (π : {p : E // p ∈ P} → ℝ) (p : E) : ℝ := by
  classical
  exact if hp : p ∈ P then π ⟨p, hp⟩ else 0

private lemma isSimplex_extendWeight {E : Type*} {P : Finset E}
    (q : Convexity.StdSimplex ℝ {p : E // p ∈ P}) :
    P.IsSimplexWeightOn (extendWeight P (fun x ↦ q.weights x)) := by
  classical
  refine ⟨fun p hp ↦ by simp [extendWeight, hp, q.weights_nonneg ⟨p, hp⟩], ?_⟩
  rw [← Finset.sum_attach P (extendWeight P (fun x ↦ q.weights x)), ← Finset.univ_eq_attach]
  exact (Finset.sum_congr rfl fun x _ ↦ by simp [extendWeight, x.2]).trans q.total_of_fintype

private lemma exists_stdSimplex_of_isSimplexWeightOn {E : Type*} {P : Finset E} {π : E → ℝ}
    (hπ : P.IsSimplexWeightOn π) :
    ∃ q : Convexity.StdSimplex ℝ {p : E // p ∈ P}, ∀ x : {p : E // p ∈ P}, q.weights x = π x.1 := by
  have hmem : (fun x : {p : E // p ∈ P} ↦ π x.1) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ {p : E // p ∈ P} ↦
        (t.weights : {p : E // p ∈ P} → ℝ)) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    refine ⟨Set.mem_iInter.mpr fun x ↦ hπ.1 x.1 x.2, ?_⟩
    rw [Set.mem_ofPred_eq, Finset.univ_eq_attach]
    exact (Finset.sum_attach P π).trans hπ.2
  obtain ⟨q, hq⟩ := hmem
  exact ⟨q, fun x ↦ congrArg (fun f ↦ f x) hq⟩

private noncomputable def zeroPadWeight {E : Type*} (S : Finset E) (π : E → ℝ) (x : E) : ℝ := by
  classical
  exact if x ∈ S then π x else 0

private lemma isSimplex_zeroPad {E : Type*} {S T : Finset E} (hsub : S ⊆ T) {π : E → ℝ}
    (hπ : S.IsSimplexWeightOn π) : T.IsSimplexWeightOn (zeroPadWeight S π) := by
  classical
  refine ⟨fun x _ ↦ by
    by_cases hx : x ∈ S
    · simp [zeroPadWeight, hx, hπ.1 x hx]
    · simp [zeroPadWeight, hx], ?_⟩
  rw [← Finset.sum_subset hsub fun x _ hx ↦ by simp [zeroPadWeight, hx]]
  exact (Finset.sum_congr rfl fun x hx ↦ by simp [zeroPadWeight, hx]).trans hπ.2

private lemma sum_zeroPad {E : Type*} {S T : Finset E} (hsub : S ⊆ T) (f : E → ℝ) (π : E → ℝ) :
    ∑ x ∈ T, f x * zeroPadWeight S π x = ∑ x ∈ S, f x * π x := by
  classical
  rw [← Finset.sum_subset hsub fun x _ hx ↦ by simp [zeroPadWeight, hx]]
  exact Finset.sum_congr rfl fun x hx ↦ by simp [zeroPadWeight, hx]

private lemma convexOn_finset_sum_smul {ι Θ : Type*} [AddCommMonoid Θ] [Module ℝ Θ]
    (s : Finset ι) {U : Set Θ} (hU : Convex ℝ U)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {f : ι → Θ → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ U (f i)) :
    ConvexOn ℝ U (fun u ↦ ∑ i ∈ s, w i * f i u) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hU
  | insert a t ha ih =>
    have hhead : ConvexOn ℝ U (fun u ↦ w a * f a u) :=
      (hf a (Finset.mem_insert_self a t)).smul (hw a (Finset.mem_insert_self a t))
    have htail : ConvexOn ℝ U (fun u ↦ ∑ i ∈ t, w i * f i u) :=
      ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact (hhead.add htail).congr fun u _ ↦ by simp [Finset.sum_insert ha]

private lemma log_sSup_finset_eq {α : Type*} {C : Finset α} (hC : C.Nonempty) {f : α → ℝ}
    (hf : ∀ p ∈ C, 0 < f p) :
    Real.log (sSup (f '' (C : Set α))) = sSup ((fun p ↦ Real.log (f p)) '' (C : Set α)) := by
  obtain ⟨p₀, hp₀, hmax⟩ := C.exists_mem_eq_sup' hC f
  have hsup_f : sSup (f '' (C : Set α)) = f p₀ :=
    le_antisymm (csSup_le ((Finset.coe_nonempty.mpr hC).image f) fun _ ⟨p, hp, h⟩ ↦
      h ▸ hmax ▸ Finset.le_sup' f hp)
      (le_csSup (bddAbove_finset_image C f) ⟨p₀, hp₀, rfl⟩)
  have hsup_log : sSup ((fun p ↦ Real.log (f p)) '' (C : Set α)) = Real.log (f p₀) :=
    le_antisymm (csSup_le ((Finset.coe_nonempty.mpr hC).image _) fun _ ⟨p, hp, h⟩ ↦
      h ▸ Real.log_le_log (hf p hp) (hmax ▸ Finset.le_sup' f hp))
      (le_csSup (bddAbove_finset_image C _) ⟨p₀, hp₀, rfl⟩)
  rw [hsup_f, hsup_log]

private noncomputable def biconjugateObj' {ι : Type*} (S : Finset ι) (v μ : ι → ℝ) : ℝ :=
  ∑ s ∈ S, μ s * v s - ∑ s ∈ S, μ s * Real.log (μ s)

private lemma biconjugateObj'_def {ι : Type*} (S : Finset ι) (v μ : ι → ℝ) :
    biconjugateObj' S v μ = ∑ s ∈ S, μ s * v s - ∑ s ∈ S, μ s * Real.log (μ s) := rfl

private lemma isGreatest_biconjugateObj' {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (v : ι → ℝ) :
    IsGreatest ((fun μ : ι → ℝ ↦ biconjugateObj' S v μ) '' {μ | S.IsSimplexWeightOn μ})
      (S.logSumExp v) :=
  Finset.isGreatest_sum_mul_sub_entropy hS v

private lemma sSup_miecP_eq_sSup_kernel {ι : Type*} {I : ℕ} (S : Finset ι) (P : Fin I → Finset ℝ)
    (M : (ι → ℝ) → (ι → Fin I → ℝ → ℝ) → ℝ) (K : (ι → ℝ) → (Fin I → ℝ) → ℝ)
    (target : (Fin I → ℝ) → ℝ)
    (hfeas_eq : ∀ μ x w, SimplexLinearizationFeasible S P μ x w →
      ∃ p ∈ cartesianPriceSet P, M μ w = K μ p)
    (hmem_eq : ∀ μ, S.IsSimplexWeightOn μ → ∀ p ∈ cartesianPriceSet P,
      M μ (simplexLinVar μ p) = K μ p)
    (hK_greatest : ∀ p ∈ cartesianPriceSet P,
      IsGreatest ((fun μ ↦ K μ p) '' {μ | S.IsSimplexWeightOn μ}) (target p))
    (hP : ∀ i, (P i).Nonempty) :
    sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible S P μ x w ∧ z = M μ w} =
        sSup (target '' (cartesianPriceSet P : Set (Fin I → ℝ))) ∧
      ∃ μ x w, SimplexLinearizationFeasible S P μ x w ∧
        M μ w = sSup (target '' (cartesianPriceSet P : Set (Fin I → ℝ))) := by
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  obtain ⟨pStar, hpStar, hmax⟩ := (cartesianPriceSet P).exists_mem_eq_sup' hC_ne target
  have hsup_target : sSup (target '' (cartesianPriceSet P : Set (Fin I → ℝ))) = target pStar :=
    le_antisymm (csSup_le ((Finset.coe_nonempty.mpr hC_ne).image target) fun _ ⟨p, hp, h⟩ ↦
      h ▸ hmax ▸ Finset.le_sup' target hp)
      (le_csSup (bddAbove_finset_image (cartesianPriceSet P) target) ⟨pStar, hpStar, rfl⟩)
  obtain ⟨μStar, hμStar, hμStar_eq⟩ := (hK_greatest pStar hpStar).1
  have hfeas_star := simplexLinearizationFeasible_of_mem hμStar hpStar
  have hM_star : M μStar (simplexLinVar μStar pStar) = target pStar :=
    (hmem_eq μStar hμStar pStar hpStar).trans hμStar_eq
  have hle_all : ∀ z ∈ {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible S P μ x w ∧ z = M μ w},
      z ≤ target pStar := by
    rintro _ ⟨μ, x, w, hfeas, rfl⟩
    obtain ⟨p, hp, hMp⟩ := hfeas_eq μ x w hfeas
    exact hMp ▸ ((hK_greatest p hp).2 ⟨μ, hfeas.1, rfl⟩).trans (hmax ▸ Finset.le_sup' target hp)
  have hne_rhs : ({z : ℝ | ∃ μ x w, SimplexLinearizationFeasible S P μ x w ∧ z = M μ w}).Nonempty :=
    ⟨target pStar, μStar, priceIndicator pStar, simplexLinVar μStar pStar,
      hfeas_star, hM_star.symm⟩
  have hsup_eq := le_antisymm
    (csSup_le hne_rhs hle_all)
    (le_csSup ⟨target pStar, hle_all⟩
      ⟨μStar, priceIndicator pStar, simplexLinVar μStar pStar, hfeas_star, hM_star.symm⟩)
  exact ⟨hsup_eq.trans hsup_target.symm, μStar, priceIndicator pStar, simplexLinVar μStar pStar,
    hfeas_star, hM_star.trans hsup_target.symm⟩

end PrivateHelpers

/-! ### Section 6 & EC.7: Double column generation and primal–dual minimax duality -/

section DoubleColumnGeneration

/-- Optimal value $\inf_{\lambda \in \Delta_U} \sup_{p \in P} \sum_{u \in U} \lambda_u R(p, u)$
of the dual discrete RRPO problem over `P` and `U`. -/
noncomputable def dualDiscreteValue {E Θ : Type*} (P : Set E) (U : Finset Θ)
    (R : E → Θ → ℝ) : ℝ :=
  sInf ((fun lam : Θ → ℝ ↦ sSup ((fun p ↦ ∑ u ∈ U, lam u * R p u) '' P)) ''
    {lam | U.IsSimplexWeightOn lam})

/-- Definitional expansion of `dualDiscreteValue`. -/
lemma dualDiscreteValue_def {E Θ : Type*} (P : Set E) (U : Finset Θ) (R : E → Θ → ℝ) :
    dualDiscreteValue P U R =
      sInf ((fun lam : Θ → ℝ ↦ sSup ((fun p ↦ ∑ u ∈ U, lam u * R p u) '' P)) ''
        {lam | U.IsSimplexWeightOn lam}) := rfl

/-- On a nonempty finite price set `P`, the dual worst-case expected revenue over `Δ_U` is
always bounded below. -/
theorem bddBelow_dualDiscreteValue {E Θ : Type*} {P : Finset E} (hP : P.Nonempty)
    (U : Finset Θ) (R : E → Θ → ℝ) :
    BddBelow ((fun lam : Θ → ℝ ↦ sSup ((fun p ↦ ∑ u ∈ U, lam u * R p u) '' (P : Set E))) ''
      {lam | U.IsSimplexWeightOn lam}) := by
  by_cases hU : U.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hP
    refine ⟨U.inf' hU (fun u ↦ R p₀ u), ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    have hinf : U.inf' hU (fun u ↦ R p₀ u) ≤ ∑ u ∈ U, lam u * R p₀ u := by
      calc U.inf' hU (fun u ↦ R p₀ u) = ∑ u ∈ U, lam u * U.inf' hU (fun u ↦ R p₀ u) := by
            rw [← Finset.sum_mul, hlam.2, one_mul]
        _ ≤ ∑ u ∈ U, lam u * R p₀ u := Finset.sum_le_sum fun u hu ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le (fun u ↦ R p₀ u) hu) (hlam.1 u hu)
    exact hinf.trans (le_csSup (bddAbove_finset_image P _) ⟨p₀, hp₀, rfl⟩)
  · have hempty : {lam : Θ → ℝ | U.IsSimplexWeightOn lam} = ∅ := Set.eq_empty_of_forall_notMem
      fun _ hlam ↦ hU hlam.nonempty
    rw [hempty, Set.image_empty]; exact bddBelow_empty

/-- **Primal–dual minimax duality**: when both `P` and `U` are nonempty finite sets,
`rrpoDiscreteValue P (U : Set Θ) R` equals `dualDiscreteValue (P : Set E) U R` via von Neumann's
matrix minimax theorem. -/
theorem rrpoDiscreteValue_eq_dual_finite {E Θ : Type*} {P : Finset E} (hP : P.Nonempty)
    {U : Finset Θ} (hU : U.Nonempty) (R : E → Θ → ℝ) :
    rrpoDiscreteValue P (U : Set Θ) R = dualDiscreteValue (P : Set E) U R := by
  let M := {u : Θ // u ∈ U}
  let N := {p : E // p ∈ P}
  have : Nonempty M := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  have : Nonempty N := ⟨⟨hP.choose, hP.choose_spec⟩⟩
  let A : M → N → ℝ := fun u p ↦ R p.1 u.1
  have hvn := GameTheory.vonNeumann_minimax A
  have hmaximin : rrpoDiscreteValue P (U : Set Θ) R =
      GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) := by
    rw [rrpoDiscreteValue_def, GameTheory.maximinValue_def]
    refine congrArg sSup (Set.ext fun z ↦ ?_)
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    have hinner : ∀ (q : Convexity.StdSimplex ℝ N) (π : E → ℝ),
        (∀ p : N, q.weights p = π p.1) →
        sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' (U : Set Θ)) =
          sInf ((fun p : Convexity.StdSimplex ℝ M ↦
            GameTheory.matrixBilinearPayoff A p q) '' Set.univ) := by
      intro q π hqπ
      rw [GameTheory.sInf_matrixBilinearPayoff_eq_inf']
      have hU_inf : sInf ((fun u ↦ ∑ p ∈ P, R p u * π p) '' (U : Set Θ)) =
          U.inf' hU (fun u ↦ ∑ p ∈ P, R p u * π p) := by
        obtain ⟨u₀, hu₀, hmin⟩ := U.exists_mem_eq_inf' hU (fun u ↦ ∑ p ∈ P, R p u * π p)
        exact le_antisymm (csInf_le (bddBelow_finset_image U _) ⟨u₀, hu₀, hmin.symm⟩)
          (le_csInf ((Finset.coe_nonempty.mpr hU).image _) fun _ ⟨u, hu, h⟩ ↦
            h ▸ Finset.inf'_le (fun u ↦ ∑ p ∈ P, R p u * π p) hu)
      rw [hU_inf]
      refine le_antisymm
        (Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ by
          have hsum : ∑ p : N, A u p * q.weights p = ∑ p ∈ P, R p u.1 * π p := by
            have h1 : (∑ p : N, A u p * q.weights p) = ∑ p : N, R p.1 u.1 * π p.1 :=
              Finset.sum_congr rfl fun p _ ↦ by dsimp [A]; rw [hqπ p]
            rw [h1, Finset.univ_eq_attach]
            exact Finset.sum_attach P (fun p ↦ R p u.1 * π p)
          rw [hsum]; exact Finset.inf'_le (fun u' ↦ ∑ p ∈ P, R p u' * π p) u.2)
        (Finset.le_inf' hU _ fun u hu ↦ by
          have hsum : ∑ p : N, A ⟨u, hu⟩ p * q.weights p = ∑ p ∈ P, R p u * π p := by
            have h1 : (∑ p : N, A ⟨u, hu⟩ p * q.weights p) = ∑ p : N, R p.1 u * π p.1 :=
              Finset.sum_congr rfl fun p _ ↦ by dsimp [A]; rw [hqπ p]
            rw [h1, Finset.univ_eq_attach]
            exact Finset.sum_attach P (fun p ↦ R p u * π p)
          rw [← hsum]
          exact Finset.inf'_le (fun i : M ↦ ∑ j : N, A i j * q.weights j) (Finset.mem_univ _))
    constructor
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨q, hq⟩ := exists_stdSimplex_of_isSimplexWeightOn hπ
      exact ⟨q, (hinner q π hq).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨extendWeight P (fun x ↦ q.weights x), isSimplex_extendWeight q,
        hinner q (extendWeight P (fun x ↦ q.weights x)) fun p ↦ by
          classical simp [extendWeight, p.2]⟩
  have hminimax : dualDiscreteValue (P : Set E) U R =
      GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff A) := by
    rw [dualDiscreteValue_def, GameTheory.minimaxValue_def]
    refine congrArg sInf (Set.ext fun z ↦ ?_)
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    have hinner : ∀ (p : Convexity.StdSimplex ℝ M) (lam : Θ → ℝ),
        (∀ u : M, p.weights u = lam u.1) →
        sSup ((fun q ↦ ∑ u ∈ U, lam u * R q u) '' (P : Set E)) =
          sSup ((fun q : Convexity.StdSimplex ℝ N ↦
            GameTheory.matrixBilinearPayoff A p q) '' Set.univ) := by
      intro p lam hpl
      rw [GameTheory.sSup_matrixBilinearPayoff_eq_sup']
      have hP_sup : sSup ((fun q ↦ ∑ u ∈ U, lam u * R q u) '' (P : Set E)) =
          P.sup' hP (fun q ↦ ∑ u ∈ U, lam u * R q u) := by
        obtain ⟨q₀, hq₀, hmax⟩ := P.exists_mem_eq_sup' hP (fun q ↦ ∑ u ∈ U, lam u * R q u)
        exact le_antisymm (csSup_le ((Finset.coe_nonempty.mpr hP).image _) fun _ ⟨q, hq, h⟩ ↦
          h ▸ hmax ▸ Finset.le_sup' (fun q ↦ ∑ u ∈ U, lam u * R q u) hq)
          (le_csSup (bddAbove_finset_image P _) ⟨q₀, hq₀, hmax.symm⟩)
      rw [hP_sup]
      refine le_antisymm
        (Finset.sup'_le hP _ fun q hq ↦ by
          have hsum : ∑ u : M, p.weights u * A u ⟨q, hq⟩ = ∑ u ∈ U, lam u * R q u := by
            have h1 : (∑ u : M, p.weights u * A u ⟨q, hq⟩) = ∑ u : M, lam u.1 * R q u.1 :=
              Finset.sum_congr rfl fun u _ ↦ by dsimp [A]; rw [hpl u]
            rw [h1, Finset.univ_eq_attach]
            exact Finset.sum_attach U (fun u ↦ lam u * R q u)
          rw [← hsum]
          exact Finset.le_sup' (fun j : N ↦ ∑ i : M, p.weights i * A i j) (Finset.mem_univ _))
        (Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ by
          have hsum : ∑ u : M, p.weights u * A u q = ∑ u ∈ U, lam u * R q.1 u := by
            have h1 : (∑ u : M, p.weights u * A u q) = ∑ u : M, lam u.1 * R q.1 u.1 :=
              Finset.sum_congr rfl fun u _ ↦ by dsimp [A]; rw [hpl u]
            rw [h1, Finset.univ_eq_attach]
            exact Finset.sum_attach U (fun u ↦ lam u * R q.1 u)
          rw [hsum]; exact Finset.le_sup' (fun q' ↦ ∑ u ∈ U, lam u * R q' u) q.2)
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      obtain ⟨p, hp⟩ := exists_stdSimplex_of_isSimplexWeightOn hlam
      exact ⟨p, (hinner p lam hp).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨extendWeight U (fun x ↦ p.weights x), isSimplex_extendWeight p,
        hinner p (extendWeight U (fun x ↦ p.weights x)) fun u ↦ by
          classical simp [extendWeight, u.2]⟩
  exact hmaximin.trans (hvn.trans hminimax.symm)

/-- Monotonicity of `rrpoDiscreteValue` under enlarging the discrete price set `Phat ⊆ P`. -/
theorem rrpoDiscreteValue_mono_left {E Θ : Type*} {Phat P : Finset E} (hPhat : Phat.Nonempty)
    (hsub : Phat ⊆ P) (U : Set Θ) (R : E → Θ → ℝ) :
    rrpoDiscreteValue Phat U R ≤ rrpoDiscreteValue P U R := by
  rw [rrpoDiscreteValue_def, rrpoDiscreteValue_def]
  have hπ₀ := Finset.isSimplexWeightOn_softmax hPhat (fun _ ↦ (0 : ℝ))
  refine csSup_le ⟨_, _, hπ₀, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  refine le_csSup (bddAbove_rrpoDiscreteValue P U R)
    ⟨zeroPadWeight Phat π, isSimplex_zeroPad hsub hπ, ?_⟩
  exact congrArg sInf (Set.ext fun r ↦ by simp [sum_zeroPad hsub])

/-- Antitonicity of `dualDiscreteValue` under shrinking the discrete uncertainty set `Uhat ⊆ U`. -/
theorem dualDiscreteValue_antimono_right {E Θ : Type*} {P : Finset E} (hP : P.Nonempty)
    {Uhat U : Finset Θ} (hUhat : Uhat.Nonempty) (hsub : Uhat ⊆ U) (R : E → Θ → ℝ) :
    dualDiscreteValue (P : Set E) U R ≤ dualDiscreteValue (P : Set E) Uhat R := by
  rw [dualDiscreteValue_def, dualDiscreteValue_def]
  have hlam₀ := Finset.isSimplexWeightOn_softmax hUhat (fun _ ↦ (0 : ℝ))
  refine le_csInf ⟨_, _, hlam₀, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine csInf_le (bddBelow_dualDiscreteValue hP U R)
    ⟨zeroPadWeight Uhat lam, isSimplex_zeroPad hsub hlam, ?_⟩
  exact congrArg sSup (Set.ext fun r ↦ by
    simp only [Set.mem_image, Finset.mem_coe]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
    have hsum : ∑ u ∈ U, zeroPadWeight Uhat lam u * R p u = ∑ u ∈ Uhat, lam u * R p u := by
      simp_rw [mul_comm (zeroPadWeight Uhat lam _) _, mul_comm (lam _) _]
      exact sum_zeroPad hsub (fun u ↦ R p u) lam
    rw [hsum])

/-- **Double column generation bound invariant**: for any nonempty subsets `Phat ⊆ P` and
`Uhat ⊆ U`, the restricted primal and dual optimal values bracket $Z^*_{\mathrm{RR}}$. -/
theorem dcg_lower_upper_bounds {E Θ : Type*} {Phat P : Finset E} (hPhat : Phat.Nonempty)
    (hPsub : Phat ⊆ P) {Uhat U : Finset Θ} (hUhat : Uhat.Nonempty) (hUsub : Uhat ⊆ U)
    (R : E → Θ → ℝ) :
    rrpoDiscreteValue Phat (U : Set Θ) R ≤ rrpoDiscreteValue P (U : Set Θ) R ∧
      rrpoDiscreteValue P (U : Set Θ) R ≤ dualDiscreteValue (P : Set E) Uhat R := by
  have hP : P.Nonempty := ⟨hPhat.choose, hPsub hPhat.choose_spec⟩
  have hU : U.Nonempty := ⟨hUhat.choose, hUsub hUhat.choose_spec⟩
  exact ⟨rrpoDiscreteValue_mono_left hPhat hPsub (U : Set Θ) R,
    (rrpoDiscreteValue_eq_dual_finite hP hU R).symm ▸
      dualDiscreteValue_antimono_right hP hUhat hUsub R⟩

/-- Exact termination certificate for `DoubleCG`: if `Z_{P, Phat} = Z_{D, Uhat}`, both restricted
values coincide with the global optimal value $Z^*_{\mathrm{RR}}$. -/
theorem dcg_optimal_of_bounds_eq {E Θ : Type*} {Phat P : Finset E} (hPhat : Phat.Nonempty)
    (hPsub : Phat ⊆ P) {Uhat U : Finset Θ} (hUhat : Uhat.Nonempty) (hUsub : Uhat ⊆ U)
    (R : E → Θ → ℝ)
    (heq : rrpoDiscreteValue Phat (U : Set Θ) R = dualDiscreteValue (P : Set E) Uhat R) :
    rrpoDiscreteValue Phat (U : Set Θ) R = rrpoDiscreteValue P (U : Set Θ) R ∧
      rrpoDiscreteValue P (U : Set Θ) R = dualDiscreteValue (P : Set E) Uhat R := by
  have h := dcg_lower_upper_bounds hPhat hPsub hUhat hUsub R
  exact ⟨le_antisymm h.1 (h.2.trans heq.symm.le), le_antisymm h.2 (heq.symm.le.trans h.1)⟩

/-- Feasibility for the doubly restricted primal epigraph over `Phat` and `U'`. -/
def IsPrimalEpigraphFeasible {E Θ : Type*} (Phat : Finset E) (U' : Finset Θ)
    (R : E → Θ → ℝ) (π : E → ℝ) (t : ℝ) : Prop :=
  Phat.IsSimplexWeightOn π ∧ ∀ u ∈ U', t ≤ ∑ p ∈ Phat, R p u * π p

/-- Definitional expansion of `IsPrimalEpigraphFeasible`. -/
lemma isPrimalEpigraphFeasible_def {E Θ : Type*} (Phat : Finset E) (U' : Finset Θ)
    (R : E → Θ → ℝ) (π : E → ℝ) (t : ℝ) :
    IsPrimalEpigraphFeasible Phat U' R π t =
      (Phat.IsSimplexWeightOn π ∧ ∀ u ∈ U', t ≤ ∑ p ∈ Phat, R p u * π p) := rfl

@[simp, grind =]
lemma isPrimalEpigraphFeasible_iff {E Θ : Type*} {Phat : Finset E} {U' : Finset Θ}
    {R : E → Θ → ℝ} {π : E → ℝ} {t : ℝ} :
    IsPrimalEpigraphFeasible Phat U' R π t ↔
      Phat.IsSimplexWeightOn π ∧ ∀ u ∈ U', t ≤ ∑ p ∈ Phat, R p u * π p := Iff.rfl

/-- `PrimalCG` optimality certificate: if `(π, tStar)` attains the doubly restricted primal value
on `U' ⊆ U` and passes the separation check `∀ u ∈ U, tStar ≤ ∑ p ∈ Phat, R p u * π p`, then
`(π, tStar)` solves the full restricted primal problem over `U`. -/
theorem primalCG_optimal_of_separation_ge {E Θ : Type*} {Phat : Finset E} {U' U : Finset Θ}
    (hU' : U'.Nonempty) (hsub : U' ⊆ U) {R : E → Θ → ℝ} {π : E → ℝ} {tStar : ℝ}
    (hfeas : IsPrimalEpigraphFeasible Phat U' R π tStar)
    (hopt : tStar = rrpoDiscreteValue Phat (U' : Set Θ) R)
    (hsep : ∀ u ∈ U, tStar ≤ ∑ p ∈ Phat, R p u * π p) :
    IsPrimalEpigraphFeasible Phat U R π tStar ∧ tStar = rrpoDiscreteValue Phat (U : Set Θ) R := by
  have hU : U.Nonempty := ⟨hU'.choose, hsub hU'.choose_spec⟩
  have hle_full : tStar ≤ rrpoDiscreteValue Phat (U : Set Θ) R :=
    (le_csInf ((Finset.coe_nonempty.mpr hU).image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hsep u hu).trans
      (le_csSup (bddAbove_rrpoDiscreteValue Phat (U : Set Θ) R) ⟨π, hfeas.1, rfl⟩)
  have hfull_le : rrpoDiscreteValue Phat (U : Set Θ) R ≤ rrpoDiscreteValue Phat (U' : Set Θ) R := by
    rw [rrpoDiscreteValue_def, rrpoDiscreteValue_def]
    refine csSup_le ⟨_, π, hfeas.1, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    have hinf_le : sInf ((fun u ↦ ∑ p ∈ Phat, R p u * π' p) '' (U : Set Θ)) ≤
        sInf ((fun u ↦ ∑ p ∈ Phat, R p u * π' p) '' (U' : Set Θ)) :=
      le_csInf ((Finset.coe_nonempty.mpr hU').image _) fun _ ⟨u, hu, h⟩ ↦
        h ▸ csInf_le (bddBelow_finset_image U _) ⟨u, hsub hu, rfl⟩
    exact hinf_le.trans (le_csSup (bddAbove_rrpoDiscreteValue Phat (U' : Set Θ) R) ⟨π', hπ', rfl⟩)
  exact ⟨⟨hfeas.1, hsep⟩, le_antisymm hle_full (hfull_le.trans_eq hopt.symm)⟩

/-- `PrimalCG` progress certificate: any violated `uStar ∈ U` with `∑ p ∈ Phat, R p uStar * π p <
tStar` is absent from `U'`. -/
theorem primalCG_cut_not_mem {E Θ : Type*} [DecidableEq Θ] {Phat : Finset E} {U' : Finset Θ}
    {R : E → Θ → ℝ} {π : E → ℝ} {tStar : ℝ} (hfeas : IsPrimalEpigraphFeasible Phat U' R π tStar)
    {uStar : Θ} (hviol : ∑ p ∈ Phat, R p uStar * π p < tStar) :
    uStar ∉ U' ∧ U'.card < (insert uStar U').card := by
  have hnot : uStar ∉ U' := fun hm ↦ not_le_of_gt hviol (hfeas.2 uStar hm)
  exact ⟨hnot, by rw [Finset.card_insert_of_notMem hnot]; omega⟩

/-- Feasibility for the doubly restricted dual epigraph over `P'` and `Uhat`. -/
def IsDualEpigraphFeasible {E Θ : Type*} (P' : Finset E) (Uhat : Finset Θ)
    (R : E → Θ → ℝ) (lam : Θ → ℝ) (ρ : ℝ) : Prop :=
  Uhat.IsSimplexWeightOn lam ∧ ∀ p ∈ P', ∑ u ∈ Uhat, lam u * R p u ≤ ρ

/-- Definitional expansion of `IsDualEpigraphFeasible`. -/
lemma isDualEpigraphFeasible_def {E Θ : Type*} (P' : Finset E) (Uhat : Finset Θ)
    (R : E → Θ → ℝ) (lam : Θ → ℝ) (ρ : ℝ) :
    IsDualEpigraphFeasible P' Uhat R lam ρ =
      (Uhat.IsSimplexWeightOn lam ∧ ∀ p ∈ P', ∑ u ∈ Uhat, lam u * R p u ≤ ρ) := rfl

@[simp, grind =]
lemma isDualEpigraphFeasible_iff {E Θ : Type*} {P' : Finset E} {Uhat : Finset Θ}
    {R : E → Θ → ℝ} {lam : Θ → ℝ} {ρ : ℝ} :
    IsDualEpigraphFeasible P' Uhat R lam ρ ↔
      Uhat.IsSimplexWeightOn lam ∧ ∀ p ∈ P', ∑ u ∈ Uhat, lam u * R p u ≤ ρ := Iff.rfl

/-- `DualCG` optimality certificate: if `(lam, ρStar)` attains the doubly restricted dual value on
`P' ⊆ P` and passes the separation check `∀ p ∈ P, ∑ u ∈ Uhat, lam u * R p u ≤ ρStar`, then
`(lam, ρStar)` solves the full restricted dual problem over `P`. -/
theorem dualCG_optimal_of_separation_le {E Θ : Type*} {P' P : Finset E} {Uhat : Finset Θ}
    (hP' : P'.Nonempty) (hsub : P' ⊆ P) {R : E → Θ → ℝ} {lam : Θ → ℝ} {ρStar : ℝ}
    (hfeas : IsDualEpigraphFeasible P' Uhat R lam ρStar)
    (hopt : ρStar = dualDiscreteValue (P' : Set E) Uhat R)
    (hsep : ∀ p ∈ P, ∑ u ∈ Uhat, lam u * R p u ≤ ρStar) :
    IsDualEpigraphFeasible P Uhat R lam ρStar ∧ ρStar = dualDiscreteValue (P : Set E) Uhat R := by
  have hP : P.Nonempty := ⟨hP'.choose, hsub hP'.choose_spec⟩
  have hfull_le : dualDiscreteValue (P : Set E) Uhat R ≤ ρStar :=
    (csInf_le (bddBelow_dualDiscreteValue hP Uhat R) ⟨lam, hfeas.1, rfl⟩).trans
      (csSup_le ((Finset.coe_nonempty.mpr hP).image _) fun _ ⟨p, hp, h⟩ ↦ h ▸ hsep p hp)
  have hle_full : dualDiscreteValue (P' : Set E) Uhat R ≤ dualDiscreteValue (P : Set E) Uhat R := by
    rw [dualDiscreteValue_def, dualDiscreteValue_def]
    refine le_csInf ⟨_, lam, hfeas.1, rfl⟩ ?_
    rintro _ ⟨lam', hlam', rfl⟩
    have hsup_le : sSup ((fun p ↦ ∑ u ∈ Uhat, lam' u * R p u) '' (P' : Set E)) ≤
        sSup ((fun p ↦ ∑ u ∈ Uhat, lam' u * R p u) '' (P : Set E)) :=
      csSup_le ((Finset.coe_nonempty.mpr hP').image _) fun _ ⟨p, hp, h⟩ ↦
        h ▸ le_csSup (bddAbove_finset_image P _) ⟨p, hsub hp, rfl⟩
    exact (csInf_le (bddBelow_dualDiscreteValue hP' Uhat R) ⟨lam', hlam', rfl⟩).trans hsup_le
  exact ⟨⟨hfeas.1, hsep⟩, le_antisymm (hopt ▸ hle_full) hfull_le⟩

/-- `DualCG` progress certificate: any violated `pStar ∈ P` with `ρStar < ∑ u ∈ Uhat, lam u *
R pStar u` is absent from `P'`. -/
theorem dualCG_cut_not_mem {E Θ : Type*} [DecidableEq E] {P' : Finset E} {Uhat : Finset Θ}
    {R : E → Θ → ℝ} {lam : Θ → ℝ} {ρStar : ℝ} (hfeas : IsDualEpigraphFeasible P' Uhat R lam ρStar)
    {pStar : E} (hviol : ρStar < ∑ u ∈ Uhat, lam u * R pStar u) :
    pStar ∉ P' ∧ P'.card < (insert pStar P').card := by
  have hnot : pStar ∉ P' := fun hm ↦ not_le_of_gt hviol (hfeas.2 pStar hm)
  exact ⟨hnot, by rw [Finset.card_insert_of_notMem hnot]; omega⟩

end DoubleColumnGeneration

/-! ### Sections EC.7.1–EC.7.3: Separation subproblems for linear, semi-log, and log-log demand -/

section SeparationSubproblems

/-- Binary-linear feasibility $\mathbf{A}\mathbf{z} \le \mathbf{b}$ with $\mathbf{z} \in \{0,1\}^n$
defining a finite binary-representable uncertainty set. -/
def IsBinaryLinearFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (z : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, z j = 0 ∨ z j = 1) ∧ ∀ k : Fin m, A.mulVec z k ≤ b k

/-- Definitional expansion of `IsBinaryLinearFeasible`. -/
lemma isBinaryLinearFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (z : Fin n → ℝ) :
    IsBinaryLinearFeasible A b z =
      ((∀ j : Fin n, z j = 0 ∨ z j = 1) ∧ ∀ k : Fin m, A.mulVec z k ≤ b k) := rfl

@[simp, grind =]
lemma isBinaryLinearFeasible_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {z : Fin n → ℝ} :
    IsBinaryLinearFeasible A b z ↔
      (∀ j : Fin n, z j = 0 ∨ z j = 1) ∧ ∀ k : Fin m, A.mulVec z k ≤ b k := Iff.rfl

/-- Binary-representable uncertainty set
$\mathcal{U} = \{\mathbf{u} = \mathbf{F}\mathbf{z} \mid \mathbf{A}\mathbf{z} \le \mathbf{b},\,
\mathbf{z} \in \{0,1\}^n\}$. -/
def binaryRepUncertaintySet {m n : ℕ} {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (F : (Fin n → ℝ) →ₗ[ℝ] Θ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set Θ :=
  F '' {z : Fin n → ℝ | IsBinaryLinearFeasible A b z}

/-- Definitional expansion of `binaryRepUncertaintySet`. -/
lemma binaryRepUncertaintySet_def {m n : ℕ} {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (F : (Fin n → ℝ) →ₗ[ℝ] Θ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    binaryRepUncertaintySet F A b = F '' {z : Fin n → ℝ | IsBinaryLinearFeasible A b z} := rfl

@[simp, grind =]
lemma mem_binaryRepUncertaintySet_iff {m n : ℕ} {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    {F : (Fin n → ℝ) →ₗ[ℝ] Θ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {u : Θ} :
    u ∈ binaryRepUncertaintySet F A b ↔ ∃ z, IsBinaryLinearFeasible A b z ∧ F z = u := Iff.rfl

/-- Every binary-representable uncertainty set is finite (contained in the image of
$\{0, 1\}^n$). -/
theorem finite_binaryRepUncertaintySet {m n : ℕ} {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (F : (Fin n → ℝ) →ₗ[ℝ] Θ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (binaryRepUncertaintySet F A b).Finite := by
  have hcube : ({z : Fin n → ℝ | ∀ j, z j = 0 ∨ z j = 1}).Finite := by
    have hsub : {z : Fin n → ℝ | ∀ j, z j = 0 ∨ z j = 1} ⊆
        (Fintype.piFinset (fun _ : Fin n ↦ ({0, 1} : Finset ℝ)) : Set (Fin n → ℝ)) := by
      intro z hz
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
      exact hz
    exact (Finset.finite_toSet _).subset hsub
  have hfeas : ({z : Fin n → ℝ | IsBinaryLinearFeasible A b z}).Finite :=
    hcube.subset fun _ hz ↦ hz.1
  exact hfeas.image F

/-- Exact `PrimalCG` separation equivalence over a binary-representable uncertainty set
$\mathcal{U} = \{\mathbf{F}\mathbf{z} \mid \mathbf{A}\mathbf{z} \le \mathbf{b},\,
\mathbf{z} \in \{0,1\}^n\}$: minimizing $\sum_{p \in \hat{\mathcal{P}}} \pi_p R(p, u)$ over
$u \in \mathcal{U}$ is identical to minimizing $\sum_{p \in \hat{\mathcal{P}}} \pi_p R(p, F z)$
over binary-feasible $z \in \{0, 1\}^n$ with $A z \le b$ (directly covering linear, semi-log, and
log-log demand models). -/
theorem primalSep_binaryRep_eq {E Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] {m n : ℕ}
    (F : (Fin n → ℝ) →ₗ[ℝ] Θ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Phat : Finset E) (π : E → ℝ) (R : E → Θ → ℝ) :
    sInf ((fun u ↦ ∑ p ∈ Phat, π p * R p u) '' binaryRepUncertaintySet F A b) =
      sInf ((fun z ↦ ∑ p ∈ Phat, π p * R p (F z)) '' {z | IsBinaryLinearFeasible A b z}) := by
  rw [binaryRepUncertaintySet_def, Set.image_image]

/-- Linear `PrimalCG` separation objective $u \mapsto \sum_{p \in \hat{\mathcal{P}}} \pi_p R(p, u)$
packaged as an `ℝ`-linear map `DemandParams I →ₗ[ℝ] ℝ`. -/
def primalSepLinearMap {I : ℕ} (Phat : Finset (Fin I → ℝ)) (π : (Fin I → ℝ) → ℝ) :
    DemandParams I →ₗ[ℝ] ℝ :=
  ∑ p ∈ Phat, π p • linearRevenueLinearMap p

/-- Definitional expansion of `primalSepLinearMap`. -/
lemma primalSepLinearMap_def {I : ℕ} (Phat : Finset (Fin I → ℝ)) (π : (Fin I → ℝ) → ℝ) :
    primalSepLinearMap Phat π = ∑ p ∈ Phat, π p • linearRevenueLinearMap p := rfl

@[simp, grind =]
lemma primalSepLinearMap_apply {I : ℕ} (Phat : Finset (Fin I → ℝ)) (π : (Fin I → ℝ) → ℝ)
    (u : DemandParams I) :
    primalSepLinearMap Phat π u = ∑ p ∈ Phat, π p * linearRevenue u p := by
  simp [primalSepLinearMap_def, LinearMap.sum_apply]

/-- Convexity in `u` of the linear-demand `PrimalCG` separation objective
$\sum_{p \in \hat{\mathcal{P}}} \pi_p R(p, u)$. -/
theorem convexOn_primalSep_linear {I : ℕ} (Phat : Finset (Fin I → ℝ))
    (π : (Fin I → ℝ) → ℝ) :
    ConvexOn ℝ Set.univ (fun u : DemandParams I ↦ ∑ p ∈ Phat, π p * linearRevenue u p) := by
  have heq : (fun u : DemandParams I ↦ ∑ p ∈ Phat, π p * linearRevenue u p) =
      ⇑(primalSepLinearMap Phat π) := by
    ext u; exact (primalSepLinearMap_apply Phat π u).symm
  rw [heq]
  exact (primalSepLinearMap Phat π).convexOn convex_univ

/-- Convexity in `u` of the semi-log `PrimalCG` separation objective
$\sum_{p \in \hat{\mathcal{P}}} \pi_p R(p, u)$ when prices and weights are nonnegative. -/
theorem convexOn_primalSep_semiLog {I : ℕ} (Phat : Finset (Fin I → ℝ))
    {π : (Fin I → ℝ) → ℝ} (hπ : ∀ p ∈ Phat, 0 ≤ π p) (hPnn : ∀ p ∈ Phat, ∀ i, 0 ≤ p i) :
    ConvexOn ℝ Set.univ (fun u : DemandParams I ↦ ∑ p ∈ Phat, π p * semiLogRevenue u p) :=
  convexOn_finset_sum_smul Phat convex_univ hπ fun p hp ↦
    convexOn_semiLogRevenue_param (hPnn p hp)

/-- Convexity in `u` of the log-log `PrimalCG` separation objective
$\sum_{p \in \hat{\mathcal{P}}} \pi_p R(p, u)$ when prices and weights are nonnegative. -/
theorem convexOn_primalSep_logLog {I : ℕ} (Phat : Finset (Fin I → ℝ))
    {π : (Fin I → ℝ) → ℝ} (hπ : ∀ p ∈ Phat, 0 ≤ π p) (hPnn : ∀ p ∈ Phat, ∀ i, 0 ≤ p i) :
    ConvexOn ℝ Set.univ (fun u : DemandParams I ↦ ∑ p ∈ Phat, π p * logLogRevenue u p) :=
  convexOn_finset_sum_smul Phat convex_univ hπ fun p hp ↦
    convexOn_logLogRevenue_param (hPnn p hp)

/-- Weighted average demand parameter $\bar{\mathbf{u}} = \sum_{\mathbf{u} \in \hat{\mathcal{U}}}
\lambda_{\mathbf{u}} \mathbf{u}$. -/
def avgDemandParams {I : ℕ} (Uhat : Finset (DemandParams I)) (lam : DemandParams I → ℝ) :
    DemandParams I :=
  ∑ u ∈ Uhat, lam u • u

/-- Definitional expansion of `avgDemandParams`. -/
lemma avgDemandParams_def {I : ℕ} (Uhat : Finset (DemandParams I)) (lam : DemandParams I → ℝ) :
    avgDemandParams Uhat lam = ∑ u ∈ Uhat, lam u • u := rfl

/-- Linearity of `linearRevenue` in `u`: weighted sum of linear revenues equals `linearRevenue` at
`avgDemandParams Uhat lam`. -/
theorem sum_mul_linearRevenue_eq_linearRevenue_avg {I : ℕ} (Uhat : Finset (DemandParams I))
    (lam : DemandParams I → ℝ) (p : Fin I → ℝ) :
    ∑ u ∈ Uhat, lam u * linearRevenue u p = linearRevenue (avgDemandParams Uhat lam) p := by
  have h := map_sum (linearRevenueLinearMap p) (fun u ↦ lam u • u) Uhat
  simp only [map_smul, linearRevenueLinearMap_apply, smul_eq_mul] at h
  rw [avgDemandParams_def, h]

/-- Dual separation MILP objective for linear demand over `Uhat` and `P`. -/
def dualSepLinearMILPObj {I : ℕ} (Uhat : Finset (DemandParams I)) (lam : DemandParams I → ℝ)
    (P : Fin I → Finset ℝ) (x : Fin I → ℝ → ℝ) (y : Fin I → Fin I → ℝ → ℝ → ℝ) : ℝ :=
  ∑ u ∈ Uhat, lam u * linearMILPObj u P x y

/-- Definitional expansion of `dualSepLinearMILPObj`. -/
lemma dualSepLinearMILPObj_def {I : ℕ} (Uhat : Finset (DemandParams I)) (lam : DemandParams I → ℝ)
    (P : Fin I → Finset ℝ) (x : Fin I → ℝ → ℝ) (y : Fin I → Fin I → ℝ → ℝ → ℝ) :
    dualSepLinearMILPObj Uhat lam P x y = ∑ u ∈ Uhat, lam u * linearMILPObj u P x y := rfl

/-- Exact equivalence between the linear-demand `DualCG` separation problem and the MILP
(equivalently, `linearMILPObj (avgDemandParams Uhat lam) P`). -/
theorem dualSepLinear_eq_milp {I : ℕ} (Uhat : Finset (DemandParams I)) (lam : DemandParams I → ℝ)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) :
    sSup ((fun p ↦ ∑ u ∈ Uhat, lam u * linearRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ))) =
      sSup {z : ℝ | ∃ x y, LinearSelectionFeasible P x y ∧
        z = dualSepLinearMILPObj Uhat lam P x y} := by
  have heq : ∀ x y, dualSepLinearMILPObj Uhat lam P x y =
      linearMILPObj (avgDemandParams Uhat lam) P x y := fun x y ↦ by
    classical
    induction Uhat using Finset.induction with
    | empty => simp [dualSepLinearMILPObj, avgDemandParams, linearMILPObj_def]
    | insert a t ha ih =>
      rw [dualSepLinearMILPObj_def, Finset.sum_insert ha]
      rw [← dualSepLinearMILPObj_def t lam P x y, ih]
      change lam a * linearMILPObj a P x y + linearMILPObj (avgDemandParams t lam) P x y =
        linearMILPObj (∑ u ∈ insert a t, lam u • u) P x y
      rw [Finset.sum_insert ha, ← avgDemandParams_def]
      simp only [linearMILPObj_def, DemandParams.add_alpha, DemandParams.smul_alpha,
        DemandParams.add_beta, DemandParams.smul_beta, DemandParams.add_gamma,
        DemandParams.smul_gamma, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : lam a * (∑ i : Fin I, ∑ t' ∈ P i, a.alpha i * t' * x i t') +
          ∑ i : Fin I, ∑ t' ∈ P i, (avgDemandParams t lam).alpha i * t' * x i t' =
          ∑ i : Fin I, ∑ t' ∈ P i,
            (lam a * a.alpha i + (avgDemandParams t lam).alpha i) * t' * x i t' := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t' _ ↦ by ring
      have h2 : lam a * (∑ i : Fin I, ∑ t' ∈ P i, t' ^ 2 * a.beta i * x i t') +
          ∑ i : Fin I, ∑ t' ∈ P i, t' ^ 2 * (avgDemandParams t lam).beta i * x i t' =
          ∑ i : Fin I, ∑ t' ∈ P i,
            t' ^ 2 * (lam a * a.beta i + (avgDemandParams t lam).beta i) * x i t' := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t' _ ↦ by ring
      have h3 : lam a * (∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
            a.gamma i j * t₁ * t₂ * y i j t₁ t₂) +
          ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
            (avgDemandParams t lam).gamma i j * t₁ * t₂ * y i j t₁ t₂ =
          ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
            (lam a * a.gamma i j + (avgDemandParams t lam).gamma i j) * t₁ * t₂ * y i j t₁ t₂ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t₂ _ ↦ by ring
      calc lam a * (∑ i : Fin I, ∑ t' ∈ P i, a.alpha i * t' * x i t' -
              ∑ i : Fin I, ∑ t' ∈ P i, t' ^ 2 * a.beta i * x i t' +
              ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
                a.gamma i j * t₁ * t₂ * y i j t₁ t₂) +
            (∑ i : Fin I, ∑ t' ∈ P i, (avgDemandParams t lam).alpha i * t' * x i t' -
              ∑ i : Fin I, ∑ t' ∈ P i, t' ^ 2 * (avgDemandParams t lam).beta i * x i t' +
              ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
                (avgDemandParams t lam).gamma i j * t₁ * t₂ * y i j t₁ t₂)
          = (lam a * (∑ i : Fin I, ∑ t' ∈ P i, a.alpha i * t' * x i t') +
              ∑ i : Fin I, ∑ t' ∈ P i, (avgDemandParams t lam).alpha i * t' * x i t') -
            (lam a * (∑ i : Fin I, ∑ t' ∈ P i, t' ^ 2 * a.beta i * x i t') +
              ∑ i : Fin I, ∑ t' ∈ P i, t' ^ 2 * (avgDemandParams t lam).beta i * x i t') +
            (lam a * (∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
                a.gamma i j * t₁ * t₂ * y i j t₁ t₂) +
              ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, ∑ t₁ ∈ P i, ∑ t₂ ∈ P j,
                (avgDemandParams t lam).gamma i j * t₁ * t₂ * y i j t₁ t₂) := by ring
        _ = _ := by rw [h1, h2, h3]
  simp_rw [sum_mul_linearRevenue_eq_linearRevenue_avg, heq]
  exact linearNominal_eq_milp (avgDemandParams Uhat lam) hP

/-- Published Section EC.7.1 dual separation MILP feasible region (`arXiv:2306.09659v2`,
lines 2872–2876), where line 2873 writes the marginalization quantifier `t₂ ∈ P j` (in place of
`t₁ ∈ P i`) and line 2874 writes the marginalization quantifier `t₁ ∈ P i` with right-hand side
`x j t₁` (in place of `t₂ ∈ P j` and `x j t₂`). -/
def PublishedEC7DualSelectionFeasible {I : ℕ} (P : Fin I → Finset ℝ) (x : Fin I → ℝ → ℝ)
    (y : Fin I → Fin I → ℝ → ℝ → ℝ) : Prop :=
  (∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1) ∧
  (∀ i, ∑ t ∈ P i, x i t = 1) ∧
  (∀ i j, i ≠ j → ∀ t₂ ∈ P j, ∑ s₂ ∈ P j, y i j t₂ s₂ = x i t₂) ∧
  (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∑ s₁ ∈ P i, y i j s₁ t₁ = x j t₁) ∧
  (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = 0 ∨ y i j t₁ t₂ = 1)

/-- Definitional expansion of `PublishedEC7DualSelectionFeasible`. -/
lemma publishedEC7DualSelectionFeasible_def {I : ℕ} (P : Fin I → Finset ℝ) (x : Fin I → ℝ → ℝ)
    (y : Fin I → Fin I → ℝ → ℝ → ℝ) :
    PublishedEC7DualSelectionFeasible P x y =
      ((∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1) ∧
      (∀ i, ∑ t ∈ P i, x i t = 1) ∧
      (∀ i j, i ≠ j → ∀ t₂ ∈ P j, ∑ s₂ ∈ P j, y i j t₂ s₂ = x i t₂) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∑ s₁ ∈ P i, y i j s₁ t₁ = x j t₁) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = 0 ∨ y i j t₁ t₂ = 1)) := rfl

@[simp, grind =]
lemma publishedEC7DualSelectionFeasible_iff {I : ℕ} {P : Fin I → Finset ℝ} {x : Fin I → ℝ → ℝ}
    {y : Fin I → Fin I → ℝ → ℝ → ℝ} :
    PublishedEC7DualSelectionFeasible P x y ↔
      (∀ i, ∀ t ∈ P i, x i t = 0 ∨ x i t = 1) ∧
      (∀ i, ∑ t ∈ P i, x i t = 1) ∧
      (∀ i j, i ≠ j → ∀ t₂ ∈ P j, ∑ s₂ ∈ P j, y i j t₂ s₂ = x i t₂) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∑ s₁ ∈ P i, y i j s₁ t₁ = x j t₁) ∧
      (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = 0 ∨ y i j t₁ t₂ = 1) := Iff.rfl

/-- Concrete two-product counterexample on `P = ![{1, 2}, {2, 3}]` showing that the `v2` Section
EC.7.1 marginalization quantifier/index mismatch (`PublishedEC7DualSelectionFeasible`) fails to
force `(x, y)` to encode a valid price vector `p ∈ cartesianPriceSet P` (`y 0 1 1 3 = 1 ≠ x 0 1 *
x 1 3`) and strictly alters the linear `DualCG` separation supremum when paired with
`dualSepLinearMILPObj` (`44 ≠ 50`) even under positive `β`, nonnegative `γ`, and strictly positive
demands. -/
theorem ec7_dualSep_index_mismatch_counterexample :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {2, 3}]
    let p : Fin 2 → ℝ := ![2, 3]
    let x : Fin 2 → ℝ → ℝ := priceIndicator p
    let y : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun i j t₁ t₂ ↦
      @ite ℝ ((i = 0 ∧ j = 1 ∧ (t₁ = 1 ∨ t₁ = 2) ∧ t₂ = 3) ∨
        (i = 1 ∧ j = 0 ∧ t₁ = 3 ∧ (t₂ = 1 ∨ t₂ = 2))) (Classical.propDecidable _) 1 0
    let u₁ : DemandParams 2 := ⟨![10, 8], ![2, 1], fun i j ↦ if i ≠ j then 1 else 0⟩
    let u₂ : DemandParams 2 := ⟨![12, 10], ![2, 1], fun i j ↦ if i ≠ j then 1 else 0⟩
    let Uhat : Finset (DemandParams 2) := by classical exact {u₁, u₂}
    let lam : DemandParams 2 → ℝ := fun _ ↦ 1 / 2
    PublishedEC7DualSelectionFeasible P x y ∧ ¬ LinearSelectionFeasible P x y ∧
      y 0 1 1 3 ≠ x 0 1 * x 1 3 ∧ (∀ i, ∀ t ∈ P i, 0 < t) ∧
      (∀ u ∈ Uhat, ∀ i, 0 ≤ u.beta i) ∧
      (∀ u ∈ Uhat, ∀ q ∈ cartesianPriceSet P, ∀ i, 0 < linearDemand u q i) ∧
      Uhat.IsSimplexWeightOn lam ∧
      sSup ((fun q ↦ ∑ u ∈ Uhat, lam u * linearRevenue u q) ''
        (cartesianPriceSet P : Set (Fin 2 → ℝ))) = 44 ∧
      sSup {z : ℝ | ∃ x' y', LinearSelectionFeasible P x' y' ∧
        z = dualSepLinearMILPObj Uhat lam P x' y'} = 44 ∧
      dualSepLinearMILPObj Uhat lam P x y = 50 ∧
      sSup {z : ℝ | ∃ x' y', PublishedEC7DualSelectionFeasible P x' y' ∧
        z = dualSepLinearMILPObj Uhat lam P x' y'} = 50 := by
  classical
  intro P p x y u₁ u₂ Uhat lam
  have hp12 : (1 : ℝ) ≠ 2 := by norm_num
  have hp23 : (2 : ℝ) ≠ 3 := by norm_num
  have hPne : ∀ i, (P i).Nonempty :=
    fun i ↦ by fin_cases i; exacts [⟨1, by simp [P]⟩, ⟨2, by simp [P]⟩]
  have hPpos : ∀ i, ∀ t ∈ P i, 0 < t := fun i t ht ↦ by
    fin_cases i
    · rcases (by simpa [P] using ht : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num
    · rcases (by simpa [P] using ht : t = 2 ∨ t = 3) with rfl | rfl <;> norm_num
  have hpub : PublishedEC7DualSelectionFeasible P x y := by
    refine ⟨fun i t _ ↦ by by_cases h : t = p i <;> [right; left] <;> simp [x, h], ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp [x, priceIndicator_def, P, p, Finset.sum_pair hp12]
      · simp [x, priceIndicator_def, P, p, Finset.sum_pair hp23]
    · intro i j hij t₂ ht₂
      fin_cases i <;> fin_cases j <;> simp at hij
      · rcases (by simpa [P] using ht₂ : t₂ = 2 ∨ t₂ = 3) with rfl | rfl <;>
          simp [x, priceIndicator_def, y, P, p, Finset.sum_pair hp23]
      · rcases (by simpa [P] using ht₂ : t₂ = 1 ∨ t₂ = 2) with rfl | rfl <;>
          simp [x, y, P, p, Finset.sum_pair hp12]
    · intro i j hij t₁ ht₁
      fin_cases i <;> fin_cases j <;> simp at hij
      · rcases (by simpa [P] using ht₁ : t₁ = 1 ∨ t₁ = 2) with rfl | rfl <;>
          simp [x, y, P, p, Finset.sum_pair hp12]
      · rcases (by simpa [P] using ht₁ : t₁ = 2 ∨ t₁ = 3) with rfl | rfl <;>
          simp [x, priceIndicator_def, y, P, p, Finset.sum_pair hp23]
    · intro i j _ t₁ _ t₂ _
      dsimp only [y]; split_ifs <;> simp
  have hnot_feas : ¬ LinearSelectionFeasible P x y := fun hfeas ↦ by
    have hrow := hfeas.2.2.1 0 1 (by decide) 1 (by simp [P])
    simp [x, priceIndicator_def, y, P, p, Finset.sum_pair hp23] at hrow
  have hneq : y 0 1 1 3 ≠ x 0 1 * x 1 3 := by simp [x, priceIndicator_def, y, p]
  have hne_u : u₁ ≠ u₂ := fun h ↦ by
    have ha := congrArg (fun u ↦ u.alpha 0) h; norm_num [u₁, u₂] at ha
  have hUhat_eq : Uhat = ({u₁, u₂} : Finset (DemandParams 2)) := by ext z; simp [Uhat]
  have hbeta : ∀ u ∈ Uhat, ∀ i, 0 ≤ u.beta i := fun u hu i ↦ by
    fin_cases i
    · rcases (by simpa [Uhat] using hu : u = u₁ ∨ u = u₂) with rfl | rfl <;> norm_num [u₁, u₂]
    · rcases (by simpa [Uhat] using hu : u = u₁ ∨ u = u₂) with rfl | rfl <;> norm_num [u₁, u₂]
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hq_cases : ∀ q ∈ cartesianPriceSet P, (q 0 = 1 ∨ q 0 = 2) ∧ (q 1 = 2 ∨ q 1 = 3) :=
    fun q hq ↦ ⟨by simpa [P] using mem_cartesianPriceSet_iff.mp hq 0,
      by simpa [P] using mem_cartesianPriceSet_iff.mp hq 1⟩
  have hdem : ∀ u ∈ Uhat, ∀ q ∈ cartesianPriceSet P, ∀ i, 0 < linearDemand u q i := by
    intro u hu q hq i
    obtain ⟨hq0, hq1⟩ := hq_cases q hq
    rcases (by simpa [Uhat] using hu : u = u₁ ∨ u = u₂) with rfl | rfl <;> fin_cases i
    · change 0 < linearDemand u₁ q 0
      simp only [linearDemand_def, her0, Finset.sum_singleton, Fin.isValue, u₁]
      rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    · change 0 < linearDemand u₁ q 1
      simp only [linearDemand_def, her1, Finset.sum_singleton, Fin.isValue, u₁]
      rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    · change 0 < linearDemand u₂ q 0
      simp only [linearDemand_def, her0, Finset.sum_singleton, Fin.isValue, u₂]
      rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    · change 0 < linearDemand u₂ q 1
      simp only [linearDemand_def, her1, Finset.sum_singleton, Fin.isValue, u₂]
      rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
  have hlam : Uhat.IsSimplexWeightOn lam :=
    ⟨fun _ _ ↦ by norm_num [lam], by rw [hUhat_eq, Finset.sum_pair hne_u]; norm_num [lam]⟩
  have hp23_mem : p ∈ cartesianPriceSet P :=
    mem_cartesianPriceSet_iff.mpr fun i ↦ by fin_cases i <;> simp [P, p]
  have hrev_le : ∀ q ∈ cartesianPriceSet P, ∑ u ∈ Uhat, lam u * linearRevenue u q ≤ 44 :=
    fun q hq ↦ by
      obtain ⟨hq0, hq1⟩ := hq_cases q hq
      rw [hUhat_eq, Finset.sum_pair hne_u]
      simp only [linearRevenue_def, revenue_def, Fin.sum_univ_two, linearDemand_def, her0, her1,
        Finset.sum_singleton, Fin.isValue, u₁, u₂, lam]
      rcases hq0 with h0 | h0 <;> rcases hq1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
  have hrev_p : ∑ u ∈ Uhat, lam u * linearRevenue u p = 44 := by
    rw [hUhat_eq, Finset.sum_pair hne_u]
    simp only [linearRevenue_def, revenue_def, Fin.sum_univ_two, linearDemand_def, her0, her1,
      Finset.sum_singleton, Fin.isValue, u₁, u₂, lam, p]
    norm_num
  have htrue_rev : sSup ((fun q ↦ ∑ u ∈ Uhat, lam u * linearRevenue u q) ''
      (cartesianPriceSet P : Set (Fin 2 → ℝ))) = 44 := le_antisymm
    (csSup_le ((Finset.coe_nonempty.mpr (cartesianPriceSet_nonempty_iff.mpr hPne)).image _)
      fun _ ⟨q, hq, h⟩ ↦ h ▸ hrev_le q hq)
    (hrev_p ▸ le_csSup (bddAbove_finset_image (cartesianPriceSet P) _) ⟨p, hp23_mem, rfl⟩)
  have htrue_milp : sSup {z : ℝ | ∃ x' y', LinearSelectionFeasible P x' y' ∧
      z = dualSepLinearMILPObj Uhat lam P x' y'} = 44 :=
    (dualSepLinear_eq_milp Uhat lam hPne).symm.trans htrue_rev
  have hobj_expand : ∀ x' y', dualSepLinearMILPObj Uhat lam P x' y' =
      9 * x' 0 1 + 14 * x' 0 2 + 14 * x' 1 2 + 18 * x' 1 3 +
        (2 * y' 0 1 1 2 + 3 * y' 0 1 1 3 + 4 * y' 0 1 2 2 + 6 * y' 0 1 2 3) +
        (2 * y' 1 0 2 1 + 4 * y' 1 0 2 2 + 3 * y' 1 0 3 1 + 6 * y' 1 0 3 2) := fun x' y' ↦ by
    rw [dualSepLinearMILPObj_def, hUhat_eq, Finset.sum_pair hne_u]
    simp only [linearMILPObj_def, Fin.sum_univ_two, her0, her1, Finset.sum_singleton, P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, u₁, u₂, lam,
      Finset.sum_pair hp12, Finset.sum_pair hp23]
    norm_num; ring
  have hval_xy : dualSepLinearMILPObj Uhat lam P x y = 50 := by
    rw [hobj_expand]
    simp only [x, priceIndicator_def, y, p]
    norm_num
  have hpub_le : ∀ z ∈ {z : ℝ | ∃ x' y', PublishedEC7DualSelectionFeasible P x' y' ∧
      z = dualSepLinearMILPObj Uhat lam P x' y'}, z ≤ 50 := by
    rintro _ ⟨x', y', hfeas, rfl⟩
    rw [hobj_expand]
    have hx0sum : x' 0 1 + x' 0 2 = 1 := by
      simpa [P, Finset.sum_pair hp12] using hfeas.2.1 0
    have hx1sum : x' 1 2 + x' 1 3 = 1 := by
      simpa [P, Finset.sum_pair hp23] using hfeas.2.1 1
    have hx02_le : x' 0 2 ≤ 1 := by
      rcases hfeas.1 0 2 (by simp [P]) with h0 | h1 <;> linarith
    have hy01_r2 : y' 0 1 2 2 + y' 0 1 2 3 = x' 0 2 := by
      simpa [P, Finset.sum_pair hp23] using hfeas.2.2.1 0 1 (by decide) 2 (by simp [P])
    have hy01_c2 : y' 0 1 1 2 + y' 0 1 2 2 = x' 1 2 := by
      simpa [P, Finset.sum_pair hp12] using hfeas.2.2.2.1 0 1 (by decide) 2 (by simp [P])
    have hy10_c2 : y' 1 0 2 1 + y' 1 0 2 2 = x' 1 2 := by
      simpa [P, Finset.sum_pair hp12] using hfeas.2.2.1 1 0 (by decide) 2 (by simp [P])
    have hy10_r2 : y' 1 0 2 2 + y' 1 0 3 2 = x' 0 2 := by
      simpa [P, Finset.sum_pair hp23] using hfeas.2.2.2.1 1 0 (by decide) 2 (by simp [P])
    have hy01_22 : 0 ≤ y' 0 1 2 2 := by
      rcases hfeas.2.2.2.2 0 1 (by decide) 2 (by simp [P]) 2 (by simp [P]) with h0 | h1 <;> linarith
    have hy10_22 : 0 ≤ y' 1 0 2 2 := by
      rcases hfeas.2.2.2.2 1 0 (by decide) 2 (by simp [P]) 2 (by simp [P]) with h0 | h1 <;> linarith
    have hy01_13 : y' 0 1 1 3 ≤ 1 := by
      rcases hfeas.2.2.2.2 0 1 (by decide) 1 (by simp [P]) 3 (by simp [P]) with h0 | h1 <;> linarith
    have hy10_31 : y' 1 0 3 1 ≤ 1 := by
      rcases hfeas.2.2.2.2 1 0 (by decide) 3 (by simp [P]) 1 (by simp [P]) with h0 | h1 <;> linarith
    linarith
  have hpub_sup : sSup {z : ℝ | ∃ x' y', PublishedEC7DualSelectionFeasible P x' y' ∧
      z = dualSepLinearMILPObj Uhat lam P x' y'} = 50 := le_antisymm
    (csSup_le ⟨50, x, y, hpub, hval_xy.symm⟩ hpub_le)
    (hval_xy ▸ le_csSup ⟨50, hpub_le⟩ ⟨x, y, hpub, rfl⟩)
  exact ⟨hpub, hnot_feas, hneq, hPpos, hbeta, hdem, hlam, htrue_rev, htrue_milp, hval_xy,
    hpub_sup⟩

/-- **Negated universal refutation of product recovery under
`PublishedEC7DualSelectionFeasible`**: the `arXiv:2306.09659v2` Section EC.7.1 marginalization
constraints (`t₂ ∈ P j` and `x j t₁`) allow feasible `(x, y)` on `P = ![{1, 2}, {2, 3}]` that fail
to recover any (in particular, a unique) price vector `p ∈ cartesianPriceSet P` with
`x = priceIndicator p` and `y = pairIndicator p`. -/
theorem not_existsUnique_mem_of_publishedEC7DualSelectionFeasible :
    ¬ (∀ {I : ℕ} (P : Fin I → Finset ℝ) (x : Fin I → ℝ → ℝ) (y : Fin I → Fin I → ℝ → ℝ → ℝ),
        PublishedEC7DualSelectionFeasible P x y →
        ∃! p, p ∈ cartesianPriceSet P ∧
          (∀ i, ∀ t ∈ P i, x i t = priceIndicator p i t) ∧
          (∀ i j, i ≠ j → ∀ t₁ ∈ P i, ∀ t₂ ∈ P j, y i j t₁ t₂ = pairIndicator p i j t₁ t₂)) := by
  intro hall
  obtain ⟨hpub, -, hneq, -⟩ := ec7_dualSep_index_mismatch_counterexample
  obtain ⟨p, ⟨_, hx_eq, hy_eq⟩, _⟩ := hall _ _ _ hpub
  have hy01 := hy_eq 0 1 (by decide) 1 (by simp) 3 (by simp)
  have hx0 := hx_eq 0 1 (by simp)
  have hx1 := hx_eq 1 3 (by simp)
  rw [pairIndicator_def, ← hx0, ← hx1] at hy01
  exact hneq hy01

/-- Objective function of the semi-log `DualCG` separation MIECP over
`SimplexLinearizationFeasible (Uhat ×ˢ Finset.univ) P`. -/
noncomputable def dualSepSemiLogMIECPObj {I : ℕ} (Uhat : Finset (DemandParams I))
    (lam : DemandParams I → ℝ) (P : Fin I → Finset ℝ) (μ : DemandParams I × Fin I → ℝ)
    (w : DemandParams I × Fin I → Fin I → ℝ → ℝ) : ℝ :=
  ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * (Real.log (lam u) + u.alpha i) +
    ∑ u ∈ Uhat, ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w (u, i) i t +
    ∑ u ∈ Uhat, ∑ i : Fin I, ∑ t ∈ P i, (-u.beta i) * t * w (u, i) i t +
    ∑ u ∈ Uhat, ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i,
      u.gamma i j * ∑ t ∈ P j, t * w (u, i) j t -
    ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * Real.log (μ (u, i))

/-- Definitional expansion of `dualSepSemiLogMIECPObj`. -/
lemma dualSepSemiLogMIECPObj_def {I : ℕ} (Uhat : Finset (DemandParams I))
    (lam : DemandParams I → ℝ) (P : Fin I → Finset ℝ) (μ : DemandParams I × Fin I → ℝ)
    (w : DemandParams I × Fin I → Fin I → ℝ → ℝ) :
    dualSepSemiLogMIECPObj Uhat lam P μ w =
      ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * (Real.log (lam u) + u.alpha i) +
        ∑ u ∈ Uhat, ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w (u, i) i t +
        ∑ u ∈ Uhat, ∑ i : Fin I, ∑ t ∈ P i, (-u.beta i) * t * w (u, i) i t +
        ∑ u ∈ Uhat, ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i,
          u.gamma i j * ∑ t ∈ P j, t * w (u, i) j t -
        ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * Real.log (μ (u, i)) := rfl

private lemma dualSepSemiLog_eq_biconjugate {I : ℕ} (Uhat : Finset (DemandParams I))
    (lam : DemandParams I → ℝ) (P : Fin I → Finset ℝ) (μ : DemandParams I × Fin I → ℝ)
    {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P)
    {w : DemandParams I × Fin I → Fin I → ℝ → ℝ}
    (hw : ∀ s ∈ Uhat ×ˢ (Finset.univ : Finset (Fin I)), ∀ j, ∀ t ∈ P j,
      w s j t = simplexLinVar μ p s j t) :
    dualSepSemiLogMIECPObj Uhat lam P μ w =
      biconjugateObj' (Uhat ×ˢ Finset.univ) (fun (u, i) ↦
        Real.log (lam u) + Real.log (p i) + u.alpha i - u.beta i * p i +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) μ := by
  have hs1 : ∑ u ∈ Uhat, ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w (u, i) i t =
      ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * Real.log (p i) :=
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun i _ ↦
      sum_mul_eq_of_eq_simplexLinVar hp μ (u, i) i Real.log fun t ht ↦
        hw (u, i) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩) i t ht
  have hs2 : ∑ u ∈ Uhat, ∑ i : Fin I, ∑ t ∈ P i, (-u.beta i) * t * w (u, i) i t =
      ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * (-(u.beta i * p i)) :=
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun i _ ↦ by
      have heq : ∑ t ∈ P i, ((-u.beta i) * t) * w (u, i) i t =
          μ (u, i) * ((-u.beta i) * p i) :=
        sum_mul_eq_of_eq_simplexLinVar hp μ (u, i) i (fun t ↦ (-u.beta i) * t) fun t ht ↦
          hw (u, i) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩) i t ht
      simpa [mul_assoc] using heq
  have hs3 : ∑ u ∈ Uhat, ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i,
        u.gamma i j * ∑ t ∈ P j, t * w (u, i) j t =
      ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j :=
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq := sum_mul_eq_of_eq_simplexLinVar hp μ (u, i) j id fun t ht ↦
        hw (u, i) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩) j t ht
      simp only [id_eq] at heq
      rw [heq]; ring
  rw [dualSepSemiLogMIECPObj, hs1, hs2, hs3, biconjugateObj'_def, Finset.sum_product,
    Finset.sum_product]
  simp only [mul_add, mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← mul_assoc, Finset.sum_neg_distrib]
  ring

/-- Exact MIECP reformulation of the semi-log `DualCG` separation problem when all weights `lam u`
on `Uhat` are strictly positive. -/
theorem dualSepSemiLog_log_eq_miecP {I : ℕ} (hI : 0 < I) (Uhat : Finset (DemandParams I))
    (hUhat : Uhat.Nonempty) {lam : DemandParams I → ℝ} (hlam_pos : ∀ u ∈ Uhat, 0 < lam u)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    Real.log (sSup ((fun p ↦ ∑ u ∈ Uhat, lam u * semiLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ)))) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible (Uhat ×ˢ Finset.univ) P μ x w ∧
        z = dualSepSemiLogMIECPObj Uhat lam P μ w} := by
  let S := Uhat ×ˢ (Finset.univ : Finset (Fin I))
  have hS_ne : S.Nonempty := ⟨(hUhat.choose, ⟨0, hI⟩),
    Finset.mem_product.mpr ⟨hUhat.choose_spec, Finset.mem_univ _⟩⟩
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  have hpos : ∀ p ∈ cartesianPriceSet P, 0 < ∑ u ∈ Uhat, lam u * semiLogRevenue u p := fun p hp ↦
    Finset.sum_pos (fun u hu ↦ mul_pos (hlam_pos u hu)
      (semiLogRevenue_pos hI u (pos_of_mem_cartesianPriceSet hPpos hp))) hUhat
  have hlog_sSup := log_sSup_finset_eq hC_ne hpos
  let K : (DemandParams I × Fin I → ℝ) → (Fin I → ℝ) → ℝ := fun μ p ↦
    biconjugateObj' S (fun (u, i) ↦
      Real.log (lam u) + Real.log (p i) + u.alpha i - u.beta i * p i +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) μ
  have hmiecP := sSup_miecP_eq_sSup_kernel S P (dualSepSemiLogMIECPObj Uhat lam P) K
    (fun p ↦ Real.log (∑ u ∈ Uhat, lam u * semiLogRevenue u p))
    (fun μ x w hfeas ↦ by
      obtain ⟨p, ⟨hp, _, hw⟩, _⟩ := w_eq_mul_of_simplexLinearizationFeasible hfeas
      exact ⟨p, hp, dualSepSemiLog_eq_biconjugate Uhat lam P μ hp fun s hs j t ht ↦
        (hw s hs j t ht).2⟩)
    (fun μ _ p hp ↦ dualSepSemiLog_eq_biconjugate Uhat lam P μ hp fun _ _ _ _ _ ↦ rfl)
    (fun p hp ↦ by
      have hp_pos := pos_of_mem_cartesianPriceSet hPpos hp
      have hexp : ∑ u ∈ Uhat, lam u * semiLogRevenue u p = ∑ x ∈ S,
          Real.exp (Real.log (lam x.1) + Real.log (p x.2) + x.1.alpha x.2 -
            x.1.beta x.2 * p x.2 + ∑ j ∈ Finset.univ.erase x.2, x.1.gamma x.2 j * p j) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [semiLogRevenue_eq_sum_exp u hp_pos, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.exp_log (hlam_pos u hu), ← Real.exp_add]
        exact congrArg Real.exp (by rw [Real.log_exp]; ring)
      rw [hexp]; exact isGreatest_biconjugateObj' hS_ne _) hP
  exact hlog_sSup.trans hmiecP.1.symm

/-- Unconditional semi-log `DualCG` MIECP reformulation for any simplex weight `lam` on `Uhat`,
restricting `Uhat` to its strictly positive support `Upos := Uhat.filter (fun u ↦ 0 < lam u)`. -/
theorem dualSepSemiLog_log_eq_miecP_of_simplex {I : ℕ} (hI : 0 < I)
    (Uhat : Finset (DemandParams I)) {lam : DemandParams I → ℝ} (hlam : Uhat.IsSimplexWeightOn lam)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    let Upos := Uhat.filter (fun u ↦ 0 < lam u)
    Real.log (sSup ((fun p ↦ ∑ u ∈ Uhat, lam u * semiLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ)))) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible (Upos ×ˢ Finset.univ) P μ x w ∧
        z = dualSepSemiLogMIECPObj Upos lam P μ w} := by
  classical
  intro Upos
  have hUpos_ne : Upos.Nonempty := by
    by_contra hemp
    have hzero : ∀ u ∈ Uhat, lam u = 0 := fun u hu ↦
      le_antisymm (le_of_not_gt fun hlt ↦ hemp ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩)
        (hlam.1 u hu)
    linarith [Finset.sum_eq_zero hzero, hlam.2]
  have hsum_eq : ∀ p, ∑ u ∈ Uhat, lam u * semiLogRevenue u p =
      ∑ u ∈ Upos, lam u * semiLogRevenue u p := fun p ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Uhat (fun u ↦ 0 < lam u)]
    have h0 : ∑ u ∈ Uhat.filter (fun u ↦ ¬ 0 < lam u), lam u * semiLogRevenue u p = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        obtain ⟨huU, hle⟩ := Finset.mem_filter.mp hu
        rw [le_antisymm (le_of_not_gt hle) (hlam.1 u huU), zero_mul]
    rw [h0, add_zero]
  simp_rw [hsum_eq]
  exact dualSepSemiLog_log_eq_miecP hI Upos hUpos_ne (fun u hu ↦ (Finset.mem_filter.mp hu).2)
    hP hPpos

/-- Objective function of the log-log `DualCG` separation MIECP over
`SimplexLinearizationFeasible (Uhat ×ˢ Finset.univ) P`. -/
noncomputable def dualSepLogLogMIECPObj {I : ℕ} (Uhat : Finset (DemandParams I))
    (lam : DemandParams I → ℝ) (P : Fin I → Finset ℝ) (μ : DemandParams I × Fin I → ℝ)
    (w : DemandParams I × Fin I → Fin I → ℝ → ℝ) : ℝ :=
  ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * (Real.log (lam u) + u.alpha i) +
    ∑ u ∈ Uhat, ∑ i : Fin I, ∑ t ∈ P i, (1 - u.beta i) * Real.log t * w (u, i) i t +
    ∑ u ∈ Uhat, ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i,
      u.gamma i j * ∑ t ∈ P j, Real.log t * w (u, i) j t -
    ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * Real.log (μ (u, i))

/-- Definitional expansion of `dualSepLogLogMIECPObj`. -/
lemma dualSepLogLogMIECPObj_def {I : ℕ} (Uhat : Finset (DemandParams I))
    (lam : DemandParams I → ℝ) (P : Fin I → Finset ℝ) (μ : DemandParams I × Fin I → ℝ)
    (w : DemandParams I × Fin I → Fin I → ℝ → ℝ) :
    dualSepLogLogMIECPObj Uhat lam P μ w =
      ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * (Real.log (lam u) + u.alpha i) +
        ∑ u ∈ Uhat, ∑ i : Fin I, ∑ t ∈ P i, (1 - u.beta i) * Real.log t * w (u, i) i t +
        ∑ u ∈ Uhat, ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i,
          u.gamma i j * ∑ t ∈ P j, Real.log t * w (u, i) j t -
        ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * Real.log (μ (u, i)) := rfl

private lemma dualSepLogLog_eq_biconjugate {I : ℕ} (Uhat : Finset (DemandParams I))
    (lam : DemandParams I → ℝ) (P : Fin I → Finset ℝ) (μ : DemandParams I × Fin I → ℝ)
    {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P)
    {w : DemandParams I × Fin I → Fin I → ℝ → ℝ}
    (hw : ∀ s ∈ Uhat ×ˢ (Finset.univ : Finset (Fin I)), ∀ j, ∀ t ∈ P j,
      w s j t = simplexLinVar μ p s j t) :
    dualSepLogLogMIECPObj Uhat lam P μ w =
      biconjugateObj' (Uhat ×ˢ Finset.univ) (fun (u, i) ↦
        Real.log (lam u) + u.alpha i + (1 - u.beta i) * Real.log (p i) +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) μ := by
  have hs1 : ∑ u ∈ Uhat, ∑ i : Fin I, ∑ t ∈ P i, (1 - u.beta i) * Real.log t * w (u, i) i t =
      ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * ((1 - u.beta i) * Real.log (p i)) :=
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun i _ ↦
      sum_mul_eq_of_eq_simplexLinVar hp μ (u, i) i (fun t ↦ (1 - u.beta i) * Real.log t)
        fun t ht ↦ hw (u, i) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩) i t ht
  have hs2 : ∑ u ∈ Uhat, ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i,
        u.gamma i j * ∑ t ∈ P j, Real.log t * w (u, i) j t =
      ∑ u ∈ Uhat, ∑ i : Fin I, μ (u, i) * ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j) :=
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq := sum_mul_eq_of_eq_simplexLinVar hp μ (u, i) j Real.log fun t ht ↦
        hw (u, i) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩) j t ht
      rw [heq]; ring
  rw [dualSepLogLogMIECPObj, hs1, hs2, biconjugateObj'_def, Finset.sum_product, Finset.sum_product]
  simp only [mul_add, Finset.sum_add_distrib]

/-- Exact MIECP reformulation of the log-log `DualCG` separation problem when all weights `lam u`
on `Uhat` are strictly positive. -/
theorem dualSepLogLog_log_eq_miecP {I : ℕ} (hI : 0 < I) (Uhat : Finset (DemandParams I))
    (hUhat : Uhat.Nonempty) {lam : DemandParams I → ℝ} (hlam_pos : ∀ u ∈ Uhat, 0 < lam u)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    Real.log (sSup ((fun p ↦ ∑ u ∈ Uhat, lam u * logLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ)))) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible (Uhat ×ˢ Finset.univ) P μ x w ∧
        z = dualSepLogLogMIECPObj Uhat lam P μ w} := by
  let S := Uhat ×ˢ (Finset.univ : Finset (Fin I))
  have hS_ne : S.Nonempty := ⟨(hUhat.choose, ⟨0, hI⟩),
    Finset.mem_product.mpr ⟨hUhat.choose_spec, Finset.mem_univ _⟩⟩
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  have hpos : ∀ p ∈ cartesianPriceSet P, 0 < ∑ u ∈ Uhat, lam u * logLogRevenue u p := fun p hp ↦
    Finset.sum_pos (fun u hu ↦ mul_pos (hlam_pos u hu)
      (logLogRevenue_pos hI u (pos_of_mem_cartesianPriceSet hPpos hp))) hUhat
  have hlog_sSup := log_sSup_finset_eq hC_ne hpos
  let K : (DemandParams I × Fin I → ℝ) → (Fin I → ℝ) → ℝ := fun μ p ↦
    biconjugateObj' S (fun (u, i) ↦
      Real.log (lam u) + u.alpha i + (1 - u.beta i) * Real.log (p i) +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) μ
  have hmiecP := sSup_miecP_eq_sSup_kernel S P (dualSepLogLogMIECPObj Uhat lam P) K
    (fun p ↦ Real.log (∑ u ∈ Uhat, lam u * logLogRevenue u p))
    (fun μ x w hfeas ↦ by
      obtain ⟨p, ⟨hp, _, hw⟩, _⟩ := w_eq_mul_of_simplexLinearizationFeasible hfeas
      exact ⟨p, hp, dualSepLogLog_eq_biconjugate Uhat lam P μ hp fun s hs j t ht ↦
        (hw s hs j t ht).2⟩)
    (fun μ _ p hp ↦ dualSepLogLog_eq_biconjugate Uhat lam P μ hp fun _ _ _ _ _ ↦ rfl)
    (fun p hp ↦ by
      have hp_pos := pos_of_mem_cartesianPriceSet hPpos hp
      have hexp : ∑ u ∈ Uhat, lam u * logLogRevenue u p = ∑ x ∈ S,
          Real.exp (Real.log (lam x.1) + x.1.alpha x.2 + (1 - x.1.beta x.2) * Real.log (p x.2) +
            ∑ j ∈ Finset.univ.erase x.2, x.1.gamma x.2 j * Real.log (p j)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [logLogRevenue_eq_sum_exp u hp_pos, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.exp_log (hlam_pos u hu), ← Real.exp_add]
        exact congrArg Real.exp (by rw [Real.log_exp]; ring)
      rw [hexp]; exact isGreatest_biconjugateObj' hS_ne _) hP
  exact hlog_sSup.trans hmiecP.1.symm

/-- Unconditional log-log `DualCG` MIECP reformulation for any simplex weight `lam` on `Uhat`,
restricting `Uhat` to its strictly positive support `Upos := Uhat.filter (fun u ↦ 0 < lam u)`. -/
theorem dualSepLogLog_log_eq_miecP_of_simplex {I : ℕ} (hI : 0 < I)
    (Uhat : Finset (DemandParams I)) {lam : DemandParams I → ℝ} (hlam : Uhat.IsSimplexWeightOn lam)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    let Upos := Uhat.filter (fun u ↦ 0 < lam u)
    Real.log (sSup ((fun p ↦ ∑ u ∈ Uhat, lam u * logLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ)))) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible (Upos ×ˢ Finset.univ) P μ x w ∧
        z = dualSepLogLogMIECPObj Upos lam P μ w} := by
  classical
  intro Upos
  have hUpos_ne : Upos.Nonempty := by
    by_contra hemp
    have hzero : ∀ u ∈ Uhat, lam u = 0 := fun u hu ↦
      le_antisymm (le_of_not_gt fun hlt ↦ hemp ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩)
        (hlam.1 u hu)
    linarith [Finset.sum_eq_zero hzero, hlam.2]
  have hsum_eq : ∀ p, ∑ u ∈ Uhat, lam u * logLogRevenue u p =
      ∑ u ∈ Upos, lam u * logLogRevenue u p := fun p ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Uhat (fun u ↦ 0 < lam u)]
    have h0 : ∑ u ∈ Uhat.filter (fun u ↦ ¬ 0 < lam u), lam u * logLogRevenue u p = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        obtain ⟨huU, hle⟩ := Finset.mem_filter.mp hu
        rw [le_antisymm (le_of_not_gt hle) (hlam.1 u huU), zero_mul]
    rw [h0, add_zero]
  simp_rw [hsum_eq]
  exact dualSepLogLog_log_eq_miecP hI Upos hUpos_ne (fun u hu ↦ (Finset.mem_filter.mp hu).2)
    hP hPpos

end SeparationSubproblems

/-! ### Non-degenerate two-product joint-hypothesis witnesses -/

section NonDegenerateWitnesses

private lemma witnessP123_props :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {2, 3}]
    (∀ i, (P i).card = 2) ∧ (∀ i, (P i).Nonempty) ∧ (∀ i, ∀ t ∈ P i, 0 < t) := by
  intro P
  refine ⟨fun i ↦ by fin_cases i <;> [simp [P, Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)];
      simp [P, Finset.card_pair (by norm_num : (2 : ℝ) ≠ 3)]],
    fun i ↦ by fin_cases i; exacts [⟨1, by simp [P]⟩, ⟨2, by simp [P]⟩],
    fun i t ht ↦ by
      fin_cases i
      · rcases (by simpa [P] using ht : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num
      · rcases (by simpa [P] using ht : t = 2 ∨ t = 3) with rfl | rfl <;> norm_num⟩

private lemma witnessPair_simplex {u₁ u₂ : DemandParams 2} (hα : u₁.alpha 0 ≠ u₂.alpha 0) :
    let U : Finset (DemandParams 2) := by classical exact {u₁, u₂}
    U.card = 2 ∧ U.IsSimplexWeightOn (fun _ ↦ 1 / 2) := by
  classical
  intro U
  have hne : u₁ ≠ u₂ := fun h ↦ hα (congrArg (fun u ↦ u.alpha 0) h)
  refine ⟨by simpa [U] using Finset.card_pair hne, fun _ _ ↦ by norm_num, ?_⟩
  simpa [U] using (Finset.sum_pair hne (f :=
    fun _ : DemandParams 2 ↦ (1 / 2 : ℝ))).trans (by norm_num)

/-- Two-product witness for `rrpoDiscreteValue_eq_dual_finite` (`|P| = |U| = 2`). -/
theorem rrpoDiscreteValue_eq_dual_finite_witness :
    let P : Finset (Fin 2 → ℝ) := by classical exact {![1, 2], ![2, 1]}
    let u₁ : DemandParams 2 := ⟨![10, 8], ![2, 1], fun i j ↦ if i ≠ j then 1 / 2 else 0⟩
    let u₂ : DemandParams 2 := ⟨![8, 10], ![1, 2], fun i j ↦ if i ≠ j then 1 / 2 else 0⟩
    let U : Finset (DemandParams 2) := by classical exact {u₁, u₂}
    P.card = 2 ∧ U.card = 2 ∧
      rrpoDiscreteValue P (U : Set (DemandParams 2)) (fun p u ↦ linearRevenue u p) =
        dualDiscreteValue (P : Set (Fin 2 → ℝ)) U (fun p u ↦ linearRevenue u p) := by
  classical
  intro P u₁ u₂ U
  exact ⟨by simp [P], (witnessPair_simplex (u₁ := u₁) (u₂ := u₂) (by norm_num [u₁, u₂])).1,
    rrpoDiscreteValue_eq_dual_finite ⟨![1, 2], by simp [P]⟩ ⟨u₁, by simp [U]⟩ _⟩

/-- Two-product witness for `dcg_optimal_of_bounds_eq` (`|Phat| = 2 < |P| = 3`,
`|Uhat| = 2 < |U| = 3`). -/
theorem dcg_optimal_of_bounds_eq_witness :
    let Phat : Finset (Fin 2 → ℝ) := by classical exact {![2, 2], ![1, 2]}
    let P : Finset (Fin 2 → ℝ) := by classical exact {![2, 2], ![1, 2], ![1, 1]}
    let u₁ : DemandParams 2 := ⟨![4, 4], ![1, 1], fun _ _ ↦ 0⟩
    let u₂ : DemandParams 2 := ⟨![5, 4], ![1, 1], fun _ _ ↦ 0⟩
    let u₃ : DemandParams 2 := ⟨![5, 5], ![1, 1], fun _ _ ↦ 0⟩
    let Uhat : Finset (DemandParams 2) := by classical exact {u₁, u₂}
    let U : Finset (DemandParams 2) := by classical exact {u₁, u₂, u₃}
    let R : (Fin 2 → ℝ) → DemandParams 2 → ℝ := fun p u ↦ linearRevenue u p
    Phat ⊆ P ∧ Uhat ⊆ U ∧ Phat.card = 2 ∧ Uhat.card = 2 ∧
      rrpoDiscreteValue Phat (U : Set (DemandParams 2)) R =
        rrpoDiscreteValue P (U : Set (DemandParams 2)) R ∧
      rrpoDiscreteValue P (U : Set (DemandParams 2)) R =
        dualDiscreteValue (P : Set (Fin 2 → ℝ)) Uhat R := by
  classical
  intro Phat P u₁ u₂ u₃ Uhat U R
  have hPsub : Phat ⊆ P := fun p h ↦ by
    rcases (by simpa [Phat] using h : p = ![2, 2] ∨ p = ![1, 2]) with rfl | rfl <;> simp [P]
  have hUsub : Uhat ⊆ U := fun u h ↦ by
    rcases (by simpa [Uhat] using h : u = u₁ ∨ u = u₂) with rfl | rfl <;> simp [U]
  have hune : u₁ ≠ u₂ := fun h ↦ by
    have := congrArg (fun u ↦ u.alpha 0) h; norm_num [u₁, u₂] at this
  let π : (Fin 2 → ℝ) → ℝ := fun p ↦ if p = ![2, 2] then 1 else 0
  have hπ : Phat.IsSimplexWeightOn π :=
    ⟨fun _ _ ↦ by dsimp [π]; split_ifs <;> norm_num, by simp [Phat, π]⟩
  have hlo : 8 ≤ rrpoDiscreteValue Phat (U : Set (DemandParams 2)) R := by
    refine le_trans ?_ (le_csSup (bddAbove_rrpoDiscreteValue Phat (U : Set _) R) ⟨π, hπ, rfl⟩)
    refine le_csInf ((Finset.coe_nonempty.mpr ⟨u₁, by simp [U]⟩).image _) fun _ ⟨u, hu, h⟩ ↦ ?_
    rw [← h]; dsimp only
    rw [show ∑ p ∈ Phat, R p u * π p = R ![2, 2] u by simp [Phat, π]]
    rcases (by simpa [U] using hu : u = u₁ ∨ u = u₂ ∨ u = u₃) with rfl | rfl | rfl
    · simp [R, linearRevenue_def, revenue_def, linearDemand_def, Fin.sum_univ_two, u₁]; norm_num
    · simp [R, linearRevenue_def, revenue_def, linearDemand_def, Fin.sum_univ_two, u₂]; norm_num
    · simp [R, linearRevenue_def, revenue_def, linearDemand_def, Fin.sum_univ_two, u₃]; norm_num
  let lam : DemandParams 2 → ℝ := fun u ↦ if u = u₁ then 1 else 0
  have hlam : Uhat.IsSimplexWeightOn lam :=
    ⟨fun _ _ ↦ by dsimp [lam]; split_ifs <;> norm_num, by simp [Uhat, lam]⟩
  have hhi : dualDiscreteValue (P : Set (Fin 2 → ℝ)) Uhat R ≤ 8 := by
    have hPne : P.Nonempty := ⟨![2, 2], by simp [P]⟩
    refine (csInf_le (bddBelow_dualDiscreteValue hPne Uhat R) ⟨lam, hlam, rfl⟩).trans ?_
    refine csSup_le ((Finset.coe_nonempty.mpr hPne).image _) fun _ ⟨p, _, h⟩ ↦ ?_
    rw [← h]; dsimp only
    rw [show ∑ u ∈ Uhat, lam u * R p u = R p u₁ by simp [Uhat, lam]]
    simp [R, linearRevenue_def, revenue_def, linearDemand_def, Fin.sum_univ_two, u₁]
    nlinarith [sq_nonneg (p 0 - 2), sq_nonneg (p 1 - 2)]
  obtain ⟨hb1, hb2⟩ :=
    dcg_lower_upper_bounds ⟨![2, 2], by simp [Phat]⟩ hPsub ⟨u₁, by simp [Uhat]⟩ hUsub R
  have hopt := dcg_optimal_of_bounds_eq ⟨![2, 2], by simp [Phat]⟩ hPsub ⟨u₁, by simp [Uhat]⟩ hUsub
    R (by linarith)
  exact ⟨hPsub, hUsub, by simp [Phat],
    by simpa [Uhat] using Finset.card_pair hune, hopt.1, hopt.2⟩

/-- Two-product witness for `dualSepLinear_eq_milp` (`P = ![{1, 2}, {2, 3}]`, `|Uhat| = 2`). -/
theorem dualSepLinear_eq_milp_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {2, 3}]
    let u₁ : DemandParams 2 := ⟨![10, 8], ![2, 1], fun i j ↦ if i ≠ j then 1 / 2 else 0⟩
    let u₂ : DemandParams 2 := ⟨![8, 10], ![1, 2], fun i j ↦ if i ≠ j then 1 / 2 else 0⟩
    let Uhat : Finset (DemandParams 2) := by classical exact {u₁, u₂}
    let lam : DemandParams 2 → ℝ := fun _ ↦ 1 / 2
    (∀ i, (P i).card = 2) ∧ Uhat.card = 2 ∧ Uhat.IsSimplexWeightOn lam ∧
      sSup ((fun p ↦ ∑ u ∈ Uhat, lam u * linearRevenue u p) ''
        (cartesianPriceSet P : Set (Fin 2 → ℝ))) =
      sSup {z : ℝ | ∃ x y, LinearSelectionFeasible P x y ∧
        z = dualSepLinearMILPObj Uhat lam P x y} := by
  intro P u₁ u₂ Uhat lam
  obtain ⟨hcard, hP, _⟩ := witnessP123_props
  obtain ⟨hUcard, hlam⟩ := witnessPair_simplex (u₁ := u₁) (u₂ := u₂) (by norm_num [u₁, u₂])
  exact ⟨hcard, hUcard, hlam, dualSepLinear_eq_milp Uhat lam hP⟩

/-- Two-product witness for `dualSepSemiLog_log_eq_miecP_of_simplex` (`|Uhat| = 2`). -/
theorem dualSepSemiLog_log_eq_miecP_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {2, 3}]
    let u₁ : DemandParams 2 := ⟨![1, 2], ![1, 3 / 2], fun i j ↦ if i ≠ j then 1 / 4 else 0⟩
    let u₂ : DemandParams 2 := ⟨![2, 1], ![3 / 2, 1], fun i j ↦ if i ≠ j then 1 / 2 else 0⟩
    let Uhat : Finset (DemandParams 2) := by classical exact {u₁, u₂}
    let lam : DemandParams 2 → ℝ := fun _ ↦ 1 / 2
    let Upos := Uhat.filter (fun u ↦ 0 < lam u)
    (∀ i, (P i).card = 2) ∧ Uhat.card = 2 ∧
      Real.log (sSup ((fun p ↦ ∑ u ∈ Uhat, lam u * semiLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin 2 → ℝ)))) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible (Upos ×ˢ Finset.univ) P μ x w ∧
        z = dualSepSemiLogMIECPObj Upos lam P μ w} := by
  intro P u₁ u₂ Uhat lam Upos
  obtain ⟨hcard, hP, hPpos⟩ := witnessP123_props
  obtain ⟨hUcard, hlam⟩ := witnessPair_simplex (u₁ := u₁) (u₂ := u₂) (by norm_num [u₁, u₂])
  exact ⟨hcard, hUcard, dualSepSemiLog_log_eq_miecP_of_simplex (by omega) Uhat hlam hP hPpos⟩

/-- Two-product witness for `dualSepLogLog_log_eq_miecP_of_simplex` (`|Uhat| = 2`). -/
theorem dualSepLogLog_log_eq_miecP_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {2, 3}]
    let u₁ : DemandParams 2 := ⟨![1, 2], ![3 / 2, 2], fun i j ↦ if i ≠ j then 1 / 4 else 0⟩
    let u₂ : DemandParams 2 := ⟨![2, 1], ![2, 3 / 2], fun i j ↦ if i ≠ j then 1 / 2 else 0⟩
    let Uhat : Finset (DemandParams 2) := by classical exact {u₁, u₂}
    let lam : DemandParams 2 → ℝ := fun _ ↦ 1 / 2
    let Upos := Uhat.filter (fun u ↦ 0 < lam u)
    (∀ i, (P i).card = 2) ∧ Uhat.card = 2 ∧
      Real.log (sSup ((fun p ↦ ∑ u ∈ Uhat, lam u * logLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin 2 → ℝ)))) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible (Upos ×ˢ Finset.univ) P μ x w ∧
        z = dualSepLogLogMIECPObj Upos lam P μ w} := by
  intro P u₁ u₂ Uhat lam Upos
  obtain ⟨hcard, hP, hPpos⟩ := witnessP123_props
  obtain ⟨hUcard, hlam⟩ := witnessPair_simplex (u₁ := u₁) (u₂ := u₂) (by norm_num [u₁, u₂])
  exact ⟨hcard, hUcard, dualSepLogLog_log_eq_miecP_of_simplex (by omega) Uhat hlam hP hPpos⟩

end NonDegenerateWitnesses

end Papers.arxiv_2306_09659
