module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2302_02279.GlobalStability

import PaperLib.Optimization.Minimax.EnvelopeDirDeriv

/-!
# Primal Stability of Error Bounds for Semi-Infinite Convex Constraint Systems

Primal directional-derivative and minimax characterizations of stability for local and global error
bounds of semi-infinite convex constraint systems in Banach spaces, together with a concrete
infinite-index Banach-space witness on `[0, 1] × X` and `ℓ²(ℕ, ℝ)`, formalizing the main system
theorems of Section 3 and Section 3.2 in Zhou Wei, Michel Théra, and Jen-Chih Yao, *Primal
Characterizations of Stability of Error Bounds for Semi-infinite Convex Constraint Systems in
Banach Spaces* (`arXiv:2302.02279v1`).

## Main declarations

* **System directional derivative and minimax identity**:
  `Papers.arxiv_2302_02279.isGreatest_rightDirDeriv_systemActiveSet`,
  `Papers.arxiv_2302_02279.rightDirDeriv_maxConstraint_eq_sSup`,
  `Papers.arxiv_2302_02279.systemMinimaxVal_eq_minUnitDirDeriv`.
* **Local and global error-bound stability of semi-infinite convex constraint systems**:
  `Papers.arxiv_2302_02279.systemLocalStability_tfae`,
  `Papers.arxiv_2302_02279.systemGlobalStability_tfae`.
* **Infinite-index Banach-space witness on `[0, 1] × X` and `ℓ²(ℕ, ℝ)`**:
  `Papers.arxiv_2302_02279.unitBallSystem`,
  `Papers.arxiv_2302_02279.unitBallSystem_def`,
  `Papers.arxiv_2302_02279.unitBallSystem_apply`,
  `Papers.arxiv_2302_02279.convexOn_constraintSlice_unitBallSystem`,
  `Papers.arxiv_2302_02279.maxConstraintFun_unitBallSystem`,
  `Papers.arxiv_2302_02279.systemActiveSet_unitBallSystem`,
  `Papers.arxiv_2302_02279.systemSolSet_unitBallSystem`,
  `Papers.arxiv_2302_02279.interior_systemSolSet_unitBallSystem`,
  `Papers.arxiv_2302_02279.frontier_systemSolSet_unitBallSystem`,
  `Papers.arxiv_2302_02279.systemMinimaxVal_unitBallSystem_zero`,
  `Papers.arxiv_2302_02279.systemMinimaxVal_unitBallSystem_of_ne_zero`,
  `Papers.arxiv_2302_02279.abs_systemMinimaxVal_unitBallSystem`,
  `Papers.arxiv_2302_02279.infiniteIndex_banach_system_stability_witness`,
  `Papers.arxiv_2302_02279.infiniteIndex_lp2_system_stability_witness`.

## Source correspondence

Read against `stability_of_error_bound_for_SCC.tex`
(`arXiv:2302.02279v1`, Section 3 & Section 3.2, lines 435–508 & 1051–1155):

* `\label{4.6}` and minimax identity (lines 1056–1063):
  `isGreatest_rightDirDeriv_systemActiveSet`, `rightDirDeriv_maxConstraint_eq_sSup`,
  `systemMinimaxVal_eq_minUnitDirDeriv`.
* `\label{th3.1}` (lines 435–461 & 1056–1106): `systemLocalStability_tfae`.
* `\label{th3.2}` (lines 479–507 & 1110–1155): `systemGlobalStability_tfae`.
* Intended-domain infinite-index Banach-space witness for `\label{th3.1}` and `\label{th3.2}`:
  `unitBallSystem` through `infiniteIndex_lp2_system_stability_witness`.

## Formalization Notes

* Both `\label{th3.1}` and `\label{th3.2}` hold verbatim as stated in `arXiv:2302.02279v1`. In the
  proof of `\label{th3.2}` `(i) → (ii)` (lines 1112–1115 and 1138–1142), `\eqref{4.24}` holds for
  every threshold `τ' ∈ (0, τ)` (such as `τ' = τ / 2`) because `\eqref{3.20a}` provides a
  non-strict `liminf ≥ τ` bound, and at line 1138 one first chooses an active index `t ∈ T_g(x)` via
  compactness of `T` to deduce `f(x) > -ε₀ ‖x - z₀‖` and `minUnitDirDeriv f x ≤ -τ' < 0` before
  invoking the active-set inclusion `T_g(x) ⊆ T_f(x)` at line 1122.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2302_02279

/-! ### Directional derivative of the supremum constraint and minimax identity -/

section SystemDirDeriv

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Over a nonempty compact index space `T`, when every slice `constraintSlice F t` of
`F : C(T × X, ℝ)` is globally convex on `X`, the right directional derivative
`TauCeti.rightDirDeriv (maxConstraint F) x h` attains its maximum over the active index set
`systemActiveSet F x`. -/
theorem isGreatest_rightDirDeriv_systemActiveSet {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) (x h : X) :
    IsGreatest
      ((fun t : T ↦ TauCeti.rightDirDeriv (constraintSlice F t) x h) '' systemActiveSet F x)
      (TauCeti.rightDirDeriv (maxConstraint F) x h) := by
  have hslice_eq : ∀ t : T, (constraintSlice F t : X → ℝ) = fun y ↦ F (t, y) :=
    fun t ↦ funext (constraintSlice_apply F t)
  have hconv' : ∀ t : T, ConvexOn ℝ Set.univ (fun y ↦ F (t, y)) := by
    intro t
    rw [← hslice_eq t]
    exact hconv t
  rw [coe_maxConstraint, maxConstraintFun_def, systemActiveSet_def]
  simpa only [hslice_eq] using
    Optimization.isGreatest_rightDirDeriv_activeSupSet_univ hconv' F.continuous x h

/-- Right directional derivative formula for `maxConstraint F` over a nonempty compact index space
`T`: `TauCeti.rightDirDeriv (maxConstraint F) x h` equals the supremum of
`TauCeti.rightDirDeriv (constraintSlice F t) x h` over `t ∈ systemActiveSet F x`. -/
theorem rightDirDeriv_maxConstraint_eq_sSup {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) (x h : X) :
    TauCeti.rightDirDeriv (maxConstraint F) x h =
      sSup ((fun t : T ↦ TauCeti.rightDirDeriv (constraintSlice F t) x h) ''
        systemActiveSet F x) :=
  (isGreatest_rightDirDeriv_systemActiveSet hconv x h).csSup_eq.symm

/-- Over a nonempty compact index space `T`, when every slice of `F : C(T × X, ℝ)` is globally
convex on `X`, the minimax directional-derivative value `systemMinimaxVal F x` equals the single
envelope steepest directional derivative `minUnitDirDeriv (maxConstraint F) x`. -/
theorem systemMinimaxVal_eq_minUnitDirDeriv {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) (x : X) :
    systemMinimaxVal F x = minUnitDirDeriv (maxConstraint F) x := by
  rw [systemMinimaxVal_def, minUnitDirDeriv_def]
  congr 1
  exact image_congr fun h _ ↦ (rightDirDeriv_maxConstraint_eq_sSup hconv x h).symm

private lemma minUnitDirDeriv_maxConstraint_sub_le [Nontrivial X] {F G : C(T × X, ℝ)}
    (hconvF : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    (hconvG : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice G t))
    {x : X} {ε : ℝ} (hsub : systemActiveSet F x ⊆ systemActiveSet G x)
    (hdir : ∀ t ∈ systemActiveSet F x ∩ systemActiveSet G x,
      ∀ h ∈ Metric.sphere (0 : X) 1,
        |TauCeti.rightDirDeriv (constraintSlice F t) x h -
          TauCeti.rightDirDeriv (constraintSlice G t) x h| ≤ ε) :
    minUnitDirDeriv (maxConstraint F) x - ε ≤ minUnitDirDeriv (maxConstraint G) x := by
  have hf_conv : ConvexOn ℝ Set.univ (maxConstraint F : X → ℝ) := convexOn_maxConstraint hconvF
  have hg_conv : ConvexOn ℝ Set.univ (maxConstraint G : X → ℝ) := convexOn_maxConstraint hconvG
  refine (le_minUnitDirDeriv_iff hg_conv (maxConstraint G).continuous.continuousAt).2
    fun h hh ↦ ?_
  obtain ⟨⟨t₀, ht₀F, ht₀_eq⟩, -⟩ := isGreatest_rightDirDeriv_systemActiveSet hconvF x h
  dsimp only at ht₀_eq
  have ht₀G : t₀ ∈ systemActiveSet G x := hsub ht₀F
  have hdiff := (abs_sub_le_iff.1 (hdir t₀ ⟨ht₀F, ht₀G⟩ h hh)).1
  have hle_sup : TauCeti.rightDirDeriv (constraintSlice G t₀) x h ≤
      TauCeti.rightDirDeriv (maxConstraint G) x h :=
    (isGreatest_rightDirDeriv_systemActiveSet hconvG x h).2 ⟨t₀, ht₀G, rfl⟩
  have hmin_le : minUnitDirDeriv (maxConstraint F) x ≤
      TauCeti.rightDirDeriv (maxConstraint F) x h :=
    minUnitDirDeriv_le_rightDirDeriv hf_conv (maxConstraint F).continuous.continuousAt hh
  linarith

end SystemDirDeriv

/-! ### Stability of local and global error bounds for semi-infinite convex constraint systems -/

section SystemStabilityTheorems

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

/-- Primal characterization of local error-bound stability for a semi-infinite convex constraint
system `F : C(T × X, ℝ)` at `x₀ ∈ frontier (systemSolSet F)` on a nontrivial Banach space `X` over
a nonempty compact index space `T`: nonvanishing minimax value `systemMinimaxVal F x₀`, uniform
positive lower bounds on `systemLocalErrorModulus G x₀` across convex perturbations `G` with
`maxConstraintFun G x₀ = 0`, directional active-set inclusion, and small active-slice
`localPerturbSlope`, and uniform positive lower bounds across unit-ball continuous linear tilts
`systemLinearTilt F x₀ uStar ε` are mutually equivalent. -/
theorem systemLocalStability_tfae {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    {x₀ : X} (hx₀ : x₀ ∈ frontier (systemSolSet F)) :
    List.TFAE
      [systemMinimaxVal F x₀ ≠ 0,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ G : C(T × X, ℝ),
         (∀ t : T, ConvexOn ℝ Set.univ (constraintSlice G t)) →
           maxConstraintFun G x₀ = 0 →
             (systemMinimaxVal F x₀ < 0 → systemActiveSet G x₀ ⊆ systemActiveSet F x₀) →
               (0 < systemMinimaxVal F x₀ → systemActiveSet F x₀ ⊆ systemActiveSet G x₀) →
                 (∀ t ∈ systemActiveSet F x₀ ∩ systemActiveSet G x₀,
                   localPerturbSlope (constraintSlice F t) (constraintSlice G t) x₀ ≤
                     ENNReal.ofReal ε) →
                   ENNReal.ofReal c ≤ systemLocalErrorModulus G x₀,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
         ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
           ENNReal.ofReal c ≤ systemLocalErrorModulus (systemLinearTilt F x₀ uStar ε) x₀] := by
  have hmin_eq : systemMinimaxVal F x₀ = minUnitDirDeriv (maxConstraint F) x₀ :=
    systemMinimaxVal_eq_minUnitDirDeriv hconv x₀
  tfae_have 1 → 2 := fun hne ↦ by
    set γ : ℝ := systemMinimaxVal F x₀
    have habs_pos : 0 < |γ| := abs_pos.2 hne
    set ε : ℝ := |γ| / 2
    have hε : 0 < ε := half_pos habs_pos
    refine ⟨ε, hε, ε, hε, fun G hconvG hg0 hsub_neg hsub_pos hslope ↦ ?_⟩
    rw [systemLocalErrorModulus_eq_localErrorModulus, ← coe_maxConstraint]
    have hg_conv : ConvexOn ℝ Set.univ (maxConstraint G : X → ℝ) := convexOn_maxConstraint hconvG
    have hgx₀ : maxConstraint G x₀ = 0 := by rw [maxConstraint_apply, hg0]
    rcases lt_or_gt_of_ne hne with hγ_neg | hγ_pos
    · have hε_val : ε = -γ / 2 := by dsimp only [ε]; rw [abs_of_neg hγ_neg]
      have hdir_bound : minUnitDirDeriv (maxConstraint G) x₀ - ε ≤
          minUnitDirDeriv (maxConstraint F) x₀ := by
        refine minUnitDirDeriv_maxConstraint_sub_le hconvG hconv (hsub_neg hγ_neg)
          fun t ht h hh ↦ ?_
        rw [abs_sub_comm]
        exact abs_rightDirDeriv_sub_le_of_localPerturbSlope_le (hconv t) (hconvG t) hε.le
          (hslope t ⟨ht.2, ht.1⟩) hh
      have hminG_lt : minUnitDirDeriv (maxConstraint G) x₀ ≤ -ε := by
        linarith [hmin_eq, hε_val]
      have hx₀_mem : x₀ ∈ sublevelZero (maxConstraint G : X → ℝ) :=
        mem_sublevelZero_iff.2 hgx₀.le
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
        (ofReal_neg_minUnitDirDeriv_le_localErrorModulus_of_neg hg_conv hx₀_mem (by linarith))
    · have hε_val : ε = γ / 2 := by dsimp only [ε]; rw [abs_of_pos hγ_pos]
      have hdir_bound : minUnitDirDeriv (maxConstraint F) x₀ - ε ≤
          minUnitDirDeriv (maxConstraint G) x₀ := by
        refine minUnitDirDeriv_maxConstraint_sub_le hconv hconvG (hsub_pos hγ_pos)
          fun t ht h hh ↦ ?_
        exact abs_rightDirDeriv_sub_le_of_localPerturbSlope_le (hconv t) (hconvG t) hε.le
          (hslope t ht) hh
      have hminG_ge : ε ≤ minUnitDirDeriv (maxConstraint G) x₀ := by
        linarith [hmin_eq, hε_val]
      exact (ENNReal.ofReal_le_ofReal hminG_ge).trans
        (sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos hg_conv hgx₀
          (hε.trans_le hminG_ge)).2
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, ε, hε, hstab⟩
    have hf0 : maxConstraintFun F x₀ = 0 := apply_eq_zero_of_mem_frontier_systemSolSet hx₀
    refine ⟨c, hc, ε, hε, fun uStar huStar ↦ hstab (systemLinearTilt F x₀ uStar ε) ?_ ?_ ?_ ?_ ?_⟩
    · intro t
      rw [constraintSlice_systemLinearTilt]
      exact convexOn_linearTiltFun (hconv t) x₀ uStar ε
    · simp [maxConstraintFun_systemLinearTilt, hf0]
    · intro _
      rw [systemActiveSet_systemLinearTilt]
    · intro _
      rw [systemActiveSet_systemLinearTilt]
    · intro t _
      have hnorm : ‖uStar‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using huStar
      have hfn : (constraintSlice (systemLinearTilt F x₀ uStar ε) t : X → ℝ) =
          fun x ↦ constraintSlice F t x + ε * uStar (x - x₀) := by
        ext x
        simp
      rw [hfn]
      exact (localPerturbSlope_linear_tilt_le (constraintSlice F t) x₀ uStar hε.le).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith))
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, ε, hε, htilt⟩
    rw [hmin_eq]
    have hiff := (localStability_maxConstraint_tfae hconv hx₀).out 3 1
    refine hiff.1 ⟨c, hc, ε, hε, ?_⟩
    intro uStar huStar
    simpa only [systemLocalErrorModulus_eq_localErrorModulus, ← coe_maxConstraint,
      maxConstraint_systemLinearTilt] using htilt uStar huStar
  tfae_finish

/-- Primal characterization of global error-bound stability for a semi-infinite convex constraint
system `F : C(T × X, ℝ)` on a nontrivial Banach space `X` over a nonempty compact index space `T`:
the combination of a uniform frontier minimax lower bound and the asymptotic interior-boundary
minimax qualification is equivalent to uniform positive lower bounds on `systemGlobalErrorModulus G`
across convex perturbations `G` agreeing with `F` along all slices at some frontier point of
`systemSolSet F` with small uniform Lipschitz slice difference and directional active-set
inclusions, and also equivalent to uniform global error-bound stability across unit-ball continuous
linear tilts anchored at points of `frontier (systemSolSet F)`. -/
theorem systemGlobalStability_tfae {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) :
    List.TFAE
      [∃ τ : ℝ, 0 < τ ∧
        (∀ x₀ ∈ frontier (systemSolSet F), τ ≤ |systemMinimaxVal F x₀|) ∧
        ∀ (z x : ℕ → X),
          (∀ k : ℕ, z k ∈ interior (systemSolSet F) ∧ x k ∈ frontier (systemSolSet F)) →
          Tendsto (fun k ↦ (maxConstraintFun F (z k) - maxConstraintFun F (x k)) / ‖z k - x k‖)
            atTop (𝓝 0) →
          ENNReal.ofReal τ ≤
            Filter.liminf (fun k ↦ ENNReal.ofReal |systemMinimaxVal F (z k)|) atTop,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ G : C(T × X, ℝ),
         (∀ t : T, ConvexOn ℝ Set.univ (constraintSlice G t)) →
           {z ∈ frontier (systemSolSet F) | ∀ t : T, F (t, z) = G (t, z)}.Nonempty →
             (⨆ t : T, lipConst ((constraintSlice F t : X → ℝ) - (constraintSlice G t : X → ℝ))) <
               ENNReal.ofReal ε →
               (∀ x : X, systemMinimaxVal F x < 0 → systemActiveSet G x ⊆ systemActiveSet F x) →
                 (∀ x : X, 0 < systemMinimaxVal F x → systemActiveSet F x ⊆ systemActiveSet G x) →
                   ENNReal.ofReal c ≤ systemGlobalErrorModulus G,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
         ∀ x₀ ∈ frontier (systemSolSet F),
           ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
             ENNReal.ofReal c ≤ systemGlobalErrorModulus (systemLinearTilt F x₀ uStar ε)] := by
  have hf_conv : ConvexOn ℝ Set.univ (maxConstraint F : X → ℝ) := convexOn_maxConstraint hconv
  tfae_have 1 → 2 := by
    rintro ⟨τ, hτ, hfront_abs, hasymp⟩
    by_cases hpos : ∃ x₀ ∈ frontier (systemSolSet F), 0 < systemMinimaxVal F x₀
    · obtain ⟨x₀, hx₀_front, hγ_pos⟩ := hpos
      have hmin_pos : 0 < minUnitDirDeriv (maxConstraint F) x₀ := by
        rwa [← systemMinimaxVal_eq_minUnitDirDeriv hconv x₀]
      have hτ_le_min : τ ≤ minUnitDirDeriv (maxConstraint F) x₀ := by
        have habs := hfront_abs x₀ hx₀_front
        rwa [abs_of_pos hγ_pos, systemMinimaxVal_eq_minUnitDirDeriv hconv x₀] at habs
      have hsing : systemSolSet F = {x₀} :=
        (systemSolSet_eq_singleton_and_le_localErrorModulus_of_pos hconv hx₀_front hmin_pos).1
      set ε : ℝ := τ / 2
      have hε : 0 < ε := half_pos hτ
      refine ⟨ε, hε, ε, hε, fun G hconvG hne hlip _ hsub_pos ↦ ?_⟩
      obtain ⟨z₀, hz₀_front, hz₀_eq⟩ := hne
      have hz₀_mem : z₀ ∈ systemSolSet F := by
        have hcl : z₀ ∈ closure (systemSolSet F) := hz₀_front.1
        rwa [(isClosed_systemSolSet F).closure_eq] at hcl
      rw [hsing, mem_singleton_iff] at hz₀_mem
      subst hz₀_mem
      have hfx₀ : maxConstraintFun F z₀ = 0 :=
        apply_eq_zero_of_mem_frontier_systemSolSet hz₀_front
      have hgx₀ : maxConstraint G z₀ = 0 := by
        rw [maxConstraint_apply, maxConstraintFun_apply_eq_sSup, ← hfx₀,
          maxConstraintFun_apply_eq_sSup]
        congr 1
        exact image_congr fun t _ ↦ (hz₀_eq t).symm
      have hg_conv : ConvexOn ℝ Set.univ (maxConstraint G : X → ℝ) := convexOn_maxConstraint hconvG
      have hdir_bound : minUnitDirDeriv (maxConstraint F) z₀ - ε ≤
          minUnitDirDeriv (maxConstraint G) z₀ := by
        refine minUnitDirDeriv_maxConstraint_sub_le hconv hconvG (hsub_pos z₀ hγ_pos)
          fun t _ h hh ↦ ?_
        have hlip_t :
            lipConst (fun y : X ↦ constraintSlice F t y - constraintSlice G t y) ≤
              ENNReal.ofReal ε :=
          (le_iSup (fun s : T ↦
            lipConst ((constraintSlice F t : X → ℝ) - (constraintSlice G t : X → ℝ))) t) |>
            fun _ ↦ (le_iSup
              (fun s : T ↦ lipConst ((constraintSlice F s : X → ℝ) - (constraintSlice G s : X → ℝ)))
              t).trans hlip.le
        exact abs_rightDirDeriv_sub_le_of_localPerturbSlope_le (hconv t) (hconvG t) hε.le
          (localPerturbSlope_le_of_lipConst_le hlip_t) hh
      have hminG_ge : ε ≤ minUnitDirDeriv (maxConstraint G) z₀ := by
        dsimp only [ε] at hdir_bound ⊢
        linarith
      have hsingG : sublevelZero (maxConstraint G : X → ℝ) = {z₀} :=
        (sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos hg_conv hgx₀
          (hε.trans_le hminG_ge)).1
      rw [systemGlobalErrorModulus_eq_globalErrorModulus, ← coe_maxConstraint]
      refine (le_globalErrorModulus_iff hε).2 fun x ↦ ?_
      rw [hsingG, Metric.infEDist_singleton, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hε.le]
      have hsec :=
        minUnitDirDeriv_mul_norm_le_sub hg_conv
          ((maxConstraint G).continuous.continuousAt (x := z₀)) x
      rw [hgx₀, sub_zero] at hsec
      have hmul_le : ε * ‖x - z₀‖ ≤ max (maxConstraint G x) 0 := by
        have h1 : ε * ‖x - z₀‖ ≤ minUnitDirDeriv (maxConstraint G) z₀ * ‖x - z₀‖ :=
          mul_le_mul_of_nonneg_right hminG_ge (norm_nonneg _)
        linarith [le_max_left (maxConstraint G x) 0]
      exact ENNReal.ofReal_le_ofReal hmul_le
    · push Not at hpos
      have hsol_eq : systemSolSet F = sublevelZero (maxConstraint F : X → ℝ) := by
        rw [systemSolSet_eq_sublevelZero, coe_maxConstraint]
      have hfront_neg :
          ∀ x₀ ∈ frontier (sublevelZero (maxConstraint F : X → ℝ)),
            minUnitDirDeriv (maxConstraint F) x₀ ≤ -τ := by
        intro x₀ hx₀
        rw [← hsol_eq] at hx₀
        have hle0 := hpos x₀ hx₀
        have habs := hfront_abs x₀ hx₀
        rw [abs_of_nonpos hle0, systemMinimaxVal_eq_minUnitDirDeriv hconv x₀] at habs
        linarith
      have hasymp_f :
          ∀ (z x : ℕ → X),
            (∀ k : ℕ, z k ∈ interior (sublevelZero (maxConstraint F : X → ℝ)) ∧
              x k ∈ frontier (sublevelZero (maxConstraint F : X → ℝ))) →
            Tendsto (fun k ↦ (maxConstraint F (z k) - maxConstraint F (x k)) / ‖z k - x k‖)
              atTop (𝓝 0) →
            ENNReal.ofReal τ ≤
              Filter.liminf
                (fun k ↦ ENNReal.ofReal |minUnitDirDeriv (maxConstraint F) (z k)|) atTop := by
        intro z x hzx hlim
        rw [← hsol_eq] at hzx
        simpa only [systemMinimaxVal_eq_minUnitDirDeriv hconv] using hasymp z x hzx hlim
      obtain ⟨ε₀, hε₀_pos, _, hclaim⟩ := exists_pos_forall_minUnitDirDeriv_le_neg_of_asymp
        hf_conv hτ ⟨half_pos hτ, half_lt_self hτ⟩ hfront_neg hasymp_f
      set ε : ℝ := min ε₀ (τ / 4)
      have hε : 0 < ε := lt_min hε₀_pos (by positivity)
      have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
      have hε_le_quarter : ε ≤ τ / 4 := min_le_right _ _
      refine ⟨τ / 4, by positivity, ε, hε, fun G hconvG hne hlip hsub_neg _ ↦ ?_⟩
      obtain ⟨z₀, hz₀_front, hz₀_eq⟩ := hne
      have hz₀_f0 : maxConstraintFun F z₀ = 0 :=
        apply_eq_zero_of_mem_frontier_systemSolSet hz₀_front
      have hz₀_subG : z₀ ∈ sublevelZero (maxConstraint G : X → ℝ) := by
        rw [mem_sublevelZero_iff, maxConstraint_apply]
        refine (maxConstraintFun_le_iff G z₀).2 fun t ↦ ?_
        rw [← hz₀_eq t, ← hz₀_f0]
        exact le_maxConstraintFun F t z₀
      have hg_conv : ConvexOn ℝ Set.univ (maxConstraint G : X → ℝ) := convexOn_maxConstraint hconvG
      have hlip_t (t : T) :
          lipConst ((constraintSlice F t : X → ℝ) - (constraintSlice G t : X → ℝ)) ≤
            ENNReal.ofReal ε :=
        (le_iSup
          (fun s : T ↦ lipConst ((constraintSlice F s : X → ℝ) - (constraintSlice G s : X → ℝ)))
          t).trans hlip.le
      rw [systemGlobalErrorModulus_eq_globalErrorModulus, ← coe_maxConstraint,
        globalErrorModulus_eq_primalGlobalSlope hg_conv ⟨z₀, hz₀_subG⟩, primalGlobalSlope_def]
      refine le_iInf fun x ↦ le_iInf fun hgx ↦ ?_
      obtain ⟨t₀, ht₀G⟩ := nonempty_systemActiveSet G x
      have hgt₀_eq : G (t₀, x) = maxConstraintFun G x := mem_systemActiveSet_iff.1 ht₀G
      have hdiff_t₀ := norm_sub_le_of_lipConst_le hε.le (hlip_t t₀) x z₀
      simp only [Pi.sub_apply, constraintSlice_apply, Real.norm_eq_abs,
        hz₀_eq t₀, sub_self, sub_zero] at hdiff_t₀
      have hf_ge : -ε₀ * ‖x - z₀‖ ≤ maxConstraint F x := by
        have h1 : G (t₀, x) - ε * ‖x - z₀‖ ≤ F (t₀, x) := by
          linarith [(abs_le.1 hdiff_t₀).1]
        have h2 : F (t₀, x) ≤ maxConstraint F x := by
          rw [maxConstraint_apply]
          exact le_maxConstraintFun F t₀ x
        have hgx_fun : 0 < maxConstraintFun G x := by simpa using hgx
        nlinarith [norm_nonneg (x - z₀)]
      have hz₀_front_f : z₀ ∈ frontier (sublevelZero (maxConstraint F : X → ℝ)) := by
        rwa [← hsol_eq]
      have hminF_le : minUnitDirDeriv (maxConstraint F) x ≤ -(τ / 2) :=
        hclaim z₀ hz₀_front_f x hf_ge
      have hvalF_neg : systemMinimaxVal F x < 0 := by
        rw [systemMinimaxVal_eq_minUnitDirDeriv hconv x]
        linarith
      have hdir_bound : minUnitDirDeriv (maxConstraint G) x - ε ≤
          minUnitDirDeriv (maxConstraint F) x := by
        refine minUnitDirDeriv_maxConstraint_sub_le hconvG hconv (hsub_neg x hvalF_neg)
          fun t _ h hh ↦ ?_
        rw [abs_sub_comm]
        exact abs_rightDirDeriv_sub_le_of_localPerturbSlope_le (hconv t) (hconvG t) hε.le
          (localPerturbSlope_le_of_lipConst_le (hlip_t t)) hh
      exact ENNReal.ofReal_le_ofReal (by linarith)
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, ε, hε, hstab⟩
    set ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    refine ⟨c, hc, ε', hε', fun x₀ hx₀ uStar huStar ↦
      hstab (systemLinearTilt F x₀ uStar ε') ?_ ?_ ?_ ?_ ?_⟩
    · intro t
      rw [constraintSlice_systemLinearTilt]
      exact convexOn_linearTiltFun (hconv t) x₀ uStar ε'
    · refine ⟨x₀, hx₀, fun t ↦ ?_⟩
      simp
    · have hnorm : ‖uStar‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using huStar
      have hsup_le :
          (⨆ t : T,
            lipConst
              ((constraintSlice F t : X → ℝ) -
                (constraintSlice (systemLinearTilt F x₀ uStar ε') t : X → ℝ))) ≤
            ENNReal.ofReal ε' := by
        refine iSup_le fun t ↦ ?_
        have hfn :
            ((constraintSlice F t : X → ℝ) -
              (constraintSlice (systemLinearTilt F x₀ uStar ε') t : X → ℝ)) =
              fun x ↦ constraintSlice F t x - (constraintSlice F t x + ε' * uStar (x - x₀)) := by
          ext x
          simp
        rw [hfn]
        exact (lipConst_linear_tilt_le (constraintSlice F t) x₀ uStar hε'.le).trans
          (ENNReal.ofReal_le_ofReal (by nlinarith))
      exact hsup_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))
    · intro x _
      rw [systemActiveSet_systemLinearTilt]
    · intro x _
      rw [systemActiveSet_systemLinearTilt]
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, ε, hε, htilt⟩
    have hsol_eq : systemSolSet F = sublevelZero (maxConstraint F : X → ℝ) := by
      rw [systemSolSet_eq_sublevelZero, coe_maxConstraint]
    have htilt_f :
        ∀ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
          ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
            ENNReal.ofReal c ≤
              globalErrorModulus (linearTiltFun (maxConstraint F) x₀ uStar ε) := by
      intro x₀ hx₀ uStar huStar
      rw [← hsol_eq] at hx₀
      simpa only [systemGlobalErrorModulus_eq_globalErrorModulus, ← coe_maxConstraint,
        maxConstraint_systemLinearTilt] using htilt x₀ hx₀ uStar huStar
    have hiff := (globalStability_maxConstraint_tfae hconv).out 3 1
    obtain ⟨τ, hτ, hfront, hasymp⟩ := hiff.1 ⟨c, hc, ε, hε, htilt_f⟩
    refine ⟨τ, hτ, ?_, ?_⟩
    · intro x₀ hx₀
      rw [systemMinimaxVal_eq_minUnitDirDeriv hconv x₀]
      rw [hsol_eq] at hx₀
      exact hfront x₀ hx₀
    · intro z x hzx hlim
      rw [hsol_eq] at hzx
      simpa only [systemMinimaxVal_eq_minUnitDirDeriv hconv] using hasymp z x hzx hlim
  tfae_finish

end SystemStabilityTheorems

/-! ### Intended-domain infinite-index Banach-space witness -/

section InfiniteIndexWitness

/-- Semi-infinite norm-ball constraint system `(t, x) ↦ ‖x‖ - 2 + t` indexed by the infinite
compact interval `Set.Icc (0 : ℝ) 1` on any real normed space `X`. -/
def unitBallSystem (X : Type*) [NormedAddCommGroup X] : C(Set.Icc (0 : ℝ) 1 × X, ℝ) :=
  ⟨fun p ↦ ‖p.2‖ - 2 + (p.1 : ℝ), by fun_prop⟩

/-- Definitional equality for `unitBallSystem`. -/
theorem unitBallSystem_def (X : Type*) [NormedAddCommGroup X] :
    unitBallSystem X = ⟨fun p ↦ ‖p.2‖ - 2 + (p.1 : ℝ), by fun_prop⟩ :=
  rfl

@[simp, grind =]
theorem unitBallSystem_apply {X : Type*} [NormedAddCommGroup X] (p : Set.Icc (0 : ℝ) 1 × X) :
    unitBallSystem X p = ‖p.2‖ - 2 + (p.1 : ℝ) :=
  rfl

private lemma nonempty_unitIcc : Nonempty (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩

section NormedAddCommGroupWitness

variable {X : Type*} [NormedAddCommGroup X]

/-- Pointwise maximum constraint `maxConstraintFun (unitBallSystem X) x = ‖x‖ - 1`. -/
theorem maxConstraintFun_unitBallSystem (x : X) :
    maxConstraintFun (unitBallSystem X) x = ‖x‖ - 1 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := nonempty_unitIcc
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  refine le_antisymm ?_ ?_
  · refine (maxConstraintFun_le_iff (unitBallSystem X) x).2 fun t ↦ ?_
    simp only [unitBallSystem_apply]
    linarith [t.2.2]
  · have hle := le_maxConstraintFun (unitBallSystem X) t₁ x
    rw [unitBallSystem_apply] at hle
    dsimp only [t₁] at hle
    linarith

/-- Active index set of `unitBallSystem X`: at every `x : X`, only `t = 1` attains the maximum. -/
theorem systemActiveSet_unitBallSystem (x : X) :
    systemActiveSet (unitBallSystem X) x = {⟨1, right_mem_Icc.2 zero_le_one⟩} := by
  ext ⟨t, ht0, ht1⟩
  rw [mem_systemActiveSet_iff, mem_singleton_iff, Subtype.ext_iff,
    unitBallSystem_apply, maxConstraintFun_unitBallSystem]
  dsimp only
  constructor <;> intro h <;> linarith

/-- Solution set of `unitBallSystem X`:
`systemSolSet (unitBallSystem X) = Metric.closedBall (0 : X) 1`. -/
theorem systemSolSet_unitBallSystem :
    systemSolSet (unitBallSystem X) = Metric.closedBall (0 : X) 1 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := nonempty_unitIcc
  ext x
  rw [systemSolSet_eq_sublevelZero, mem_sublevelZero_iff, maxConstraintFun_unitBallSystem,
    Metric.mem_closedBall, dist_zero_right]
  exact sub_nonpos

end NormedAddCommGroupWitness

section GeneralNormedWitness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every component slice `constraintSlice (unitBallSystem X) t` is globally convex on `X`. -/
theorem convexOn_constraintSlice_unitBallSystem (t : Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (constraintSlice (unitBallSystem X) t) := by
  have hfn : (constraintSlice (unitBallSystem X) t : X → ℝ) = fun x : X ↦ ‖x‖ + ((t : ℝ) - 2) := by
    ext x
    simp only [constraintSlice_apply, unitBallSystem_apply]
    ring
  rw [hfn]
  exact convexOn_univ_norm.add (convexOn_const _ convex_univ)

/-- Interior of `systemSolSet (unitBallSystem X)` on any real normed space:
`interior (systemSolSet (unitBallSystem X)) = Metric.ball (0 : X) 1`. -/
theorem interior_systemSolSet_unitBallSystem :
    interior (systemSolSet (unitBallSystem X)) = Metric.ball (0 : X) 1 := by
  rw [systemSolSet_unitBallSystem, interior_closedBall (0 : X) one_ne_zero]

/-- Frontier of `systemSolSet (unitBallSystem X)` on any real normed space:
`frontier (systemSolSet (unitBallSystem X)) = Metric.sphere (0 : X) 1`. -/
theorem frontier_systemSolSet_unitBallSystem :
    frontier (systemSolSet (unitBallSystem X)) = Metric.sphere (0 : X) 1 := by
  rw [systemSolSet_unitBallSystem, frontier_closedBall (0 : X) one_ne_zero]

/-- At the origin, `systemMinimaxVal (unitBallSystem X) 0 = 1` on any nontrivial real normed space
`X`. -/
theorem systemMinimaxVal_unitBallSystem_zero [Nontrivial X] :
    systemMinimaxVal (unitBallSystem X) (0 : X) = 1 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := nonempty_unitIcc
  rw [systemMinimaxVal_eq_minUnitDirDeriv convexOn_constraintSlice_unitBallSystem,
    minUnitDirDeriv_def]
  have hmax : (maxConstraint (unitBallSystem X) : X → ℝ) = fun x ↦ ‖x‖ - 1 :=
    funext maxConstraintFun_unitBallSystem
  have hdir (h : X) (hh : h ∈ Metric.sphere (0 : X) 1) :
      TauCeti.rightDirDeriv (maxConstraint (unitBallSystem X)) 0 h = 1 := by
    have hh_norm : ‖h‖ = 1 := by simpa using hh
    have hconv : ConvexOn ℝ Set.univ (maxConstraint (unitBallSystem X) : X → ℝ) :=
      convexOn_maxConstraint convexOn_constraintSlice_unitBallSystem
    refine tendsto_nhds_unique (tendsto_rightDirDeriv hconv 0 h) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hmax]
    dsimp only
    rw [zero_add, norm_smul, Real.norm_of_nonneg ht.le, hh_norm, mul_one, norm_zero,
      sub_sub_sub_cancel_right, sub_zero, div_self ht.ne']
  have himg :
      (TauCeti.rightDirDeriv (maxConstraint (unitBallSystem X)) 0 '' Metric.sphere (0 : X) 1) =
        {1} := by
    obtain ⟨u, hu⟩ := nonempty_unitSphere (X := X)
    ext y
    simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨h, hh, hy⟩ ↦ hy.symm.trans (hdir h hh), fun hy ↦ ⟨u, hu, (hdir u hu).trans hy.symm⟩⟩
  rw [himg, csInf_singleton]

/-- Away from the origin (`x ≠ 0`), `systemMinimaxVal (unitBallSystem X) x = -1`. -/
theorem systemMinimaxVal_unitBallSystem_of_ne_zero {x : X} (hx : x ≠ 0) :
    systemMinimaxVal (unitBallSystem X) x = -1 := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := nonempty_unitIcc
  have : Nontrivial X := ⟨⟨x, 0, hx⟩⟩
  rw [systemMinimaxVal_eq_minUnitDirDeriv convexOn_constraintSlice_unitBallSystem]
  have hconv : ConvexOn ℝ Set.univ (maxConstraint (unitBallSystem X) : X → ℝ) :=
    convexOn_maxConstraint convexOn_constraintSlice_unitBallSystem
  have hmax : (maxConstraint (unitBallSystem X) : X → ℝ) = fun y ↦ ‖y‖ - 1 :=
    funext maxConstraintFun_unitBallSystem
  refine le_antisymm ?_ ?_
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    set h₀ : X := -(‖x‖⁻¹ • x)
    have hh₀ : h₀ ∈ Metric.sphere (0 : X) 1 := by
      simp [h₀, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hdir_h₀ : TauCeti.rightDirDeriv (maxConstraint (unitBallSystem X)) x h₀ = -1 := by
      refine tendsto_nhds_unique (tendsto_rightDirDeriv hconv x h₀) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx_pos] with t ⟨ht_pos, ht_lt⟩
      rw [hmax]
      dsimp only
      have hcomb : x + t • h₀ = (1 - t * ‖x‖⁻¹) • x := by
        dsimp only [h₀]
        rw [smul_neg, ← sub_eq_add_neg, smul_smul, sub_smul, one_smul]
      have hfac_nonneg : 0 ≤ 1 - t * ‖x‖⁻¹ := by
        have hlt_one : t * ‖x‖⁻¹ < 1 := by
          rwa [← div_eq_mul_inv, div_lt_one hx_pos]
        linarith
      have hnorm_comb : ‖x + t • h₀‖ = ‖x‖ - t := by
        rw [hcomb, norm_smul, Real.norm_of_nonneg hfac_nonneg, sub_mul, one_mul,
          mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
      rw [hnorm_comb]
      field_simp [ht_pos.ne']
      ring
    exact (minUnitDirDeriv_le_rightDirDeriv hconv
      (maxConstraint (unitBallSystem X)).continuous.continuousAt hh₀).trans_eq hdir_h₀
  · refine (le_minUnitDirDeriv_iff hconv
      (maxConstraint (unitBallSystem X)).continuous.continuousAt).2 fun h hh ↦ ?_
    have hh_norm : ‖h‖ = 1 := by simpa using hh
    refine ge_of_tendsto (tendsto_rightDirDeriv hconv x h) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hmax]
    dsimp only
    have htri : ‖x‖ - t ≤ ‖x + t • h‖ := by
      have h1 := norm_sub_le (x + t • h) (t • h)
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le, hh_norm, mul_one] at h1
      linarith
    rw [le_div_iff₀ ht]
    linarith

/-- At every point `x : X` of a nontrivial real normed space,
`|systemMinimaxVal (unitBallSystem X) x| = 1`. -/
theorem abs_systemMinimaxVal_unitBallSystem [Nontrivial X] (x : X) :
    |systemMinimaxVal (unitBallSystem X) x| = 1 := by
  by_cases hx : x = 0
  · subst hx
    rw [systemMinimaxVal_unitBallSystem_zero, abs_one]
  · rw [systemMinimaxVal_unitBallSystem_of_ne_zero hx, abs_neg, abs_one]

end GeneralNormedWitness

section BanachWitness

/-- Intended-domain infinite-index stability witness on an arbitrary nontrivial Banach space `X`
over the uncountable compact index space `Set.Icc (0 : ℝ) 1`: `unitBallSystem X` has globally
convex slices, nonempty interior `Metric.ball 0 1` and nonempty frontier `Metric.sphere 0 1`,
admits explicit interior-frontier sequences along which the normalized residual difference tends to
`0`, satisfies the primal global qualification with `τ = 1`, and enjoys both global perturbation
and tilt stability as well as local perturbation and tilt stability at every boundary point. -/
theorem infiniteIndex_banach_system_stability_witness (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    let F := unitBallSystem X
    (∀ t : Set.Icc (0 : ℝ) 1, ConvexOn ℝ Set.univ (constraintSlice F t)) ∧
      systemSolSet F = Metric.closedBall (0 : X) 1 ∧
      interior (systemSolSet F) = Metric.ball (0 : X) 1 ∧
      (interior (systemSolSet F)).Nonempty ∧
      frontier (systemSolSet F) = Metric.sphere (0 : X) 1 ∧
      (frontier (systemSolSet F)).Nonempty ∧
      (∃ z₀ x₀ : ℕ → X,
        (∀ k : ℕ, z₀ k ∈ interior (systemSolSet F) ∧ x₀ k ∈ frontier (systemSolSet F)) ∧
        Tendsto (fun k ↦ (maxConstraintFun F (z₀ k) - maxConstraintFun F (x₀ k)) / ‖z₀ k - x₀ k‖)
          atTop (𝓝 0)) ∧
      ((∀ x₀ ∈ frontier (systemSolSet F), (1 : ℝ) ≤ |systemMinimaxVal F x₀|) ∧
        ∀ (z x : ℕ → X),
          (∀ k : ℕ, z k ∈ interior (systemSolSet F) ∧ x k ∈ frontier (systemSolSet F)) →
          Tendsto (fun k ↦ (maxConstraintFun F (z k) - maxConstraintFun F (x k)) / ‖z k - x k‖)
            atTop (𝓝 0) →
          ENNReal.ofReal 1 ≤
            Filter.liminf (fun k ↦ ENNReal.ofReal |systemMinimaxVal F (z k)|) atTop) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ G : C(Set.Icc (0 : ℝ) 1 × X, ℝ),
        (∀ t : Set.Icc (0 : ℝ) 1, ConvexOn ℝ Set.univ (constraintSlice G t)) →
          {z ∈ frontier (systemSolSet F) | ∀ t : Set.Icc (0 : ℝ) 1, F (t, z) = G (t, z)}.Nonempty →
            (⨆ t : Set.Icc (0 : ℝ) 1,
              lipConst ((constraintSlice F t : X → ℝ) - (constraintSlice G t : X → ℝ))) <
              ENNReal.ofReal ε →
              (∀ x : X, systemMinimaxVal F x < 0 → systemActiveSet G x ⊆ systemActiveSet F x) →
                (∀ x : X, 0 < systemMinimaxVal F x → systemActiveSet F x ⊆ systemActiveSet G x) →
                  ENNReal.ofReal c ≤ systemGlobalErrorModulus G) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x₀ ∈ frontier (systemSolSet F),
          ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
            ENNReal.ofReal c ≤ systemGlobalErrorModulus (systemLinearTilt F x₀ uStar ε)) ∧
      (∀ x₀ ∈ frontier (systemSolSet F),
        systemMinimaxVal F x₀ = -1 ∧
          (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ G : C(Set.Icc (0 : ℝ) 1 × X, ℝ),
            (∀ t : Set.Icc (0 : ℝ) 1, ConvexOn ℝ Set.univ (constraintSlice G t)) →
              maxConstraintFun G x₀ = 0 →
                (systemMinimaxVal F x₀ < 0 → systemActiveSet G x₀ ⊆ systemActiveSet F x₀) →
                  (0 < systemMinimaxVal F x₀ → systemActiveSet F x₀ ⊆ systemActiveSet G x₀) →
                    (∀ t ∈ systemActiveSet F x₀ ∩ systemActiveSet G x₀,
                      localPerturbSlope (constraintSlice F t) (constraintSlice G t) x₀ ≤
                        ENNReal.ofReal ε) →
                      ENNReal.ofReal c ≤ systemLocalErrorModulus G x₀) ∧
          (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
            ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
              ENNReal.ofReal c ≤ systemLocalErrorModulus (systemLinearTilt F x₀ uStar ε) x₀)) := by
  intro F
  have : Nonempty (Set.Icc (0 : ℝ) 1) := nonempty_unitIcc
  have hconv : ∀ t : Set.Icc (0 : ℝ) 1, ConvexOn ℝ Set.univ (constraintSlice F t) :=
    convexOn_constraintSlice_unitBallSystem
  have hint_ne : (interior (systemSolSet F)).Nonempty := by
    rw [interior_systemSolSet_unitBallSystem]
    exact ⟨0, by simp⟩
  have hfront_ne : (frontier (systemSolSet F)).Nonempty := by
    rw [frontier_systemSolSet_unitBallSystem]
    exact nonempty_unitSphere
  have hseq : ∃ z₀ x₀ : ℕ → X,
      (∀ k : ℕ, z₀ k ∈ interior (systemSolSet F) ∧ x₀ k ∈ frontier (systemSolSet F)) ∧
      Tendsto (fun k ↦ (maxConstraintFun F (z₀ k) - maxConstraintFun F (x₀ k)) / ‖z₀ k - x₀ k‖)
        atTop (𝓝 0) := by
    obtain ⟨u, hu⟩ := nonempty_unitSphere (X := X)
    have hu_norm : ‖u‖ = 1 := by simpa using hu
    let z₀ : ℕ → X := fun k ↦ ((k : ℝ) / ((k : ℝ) + 1)) • u
    let x₀ : ℕ → X := fun _ ↦ -u
    refine ⟨z₀, x₀, fun k ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [interior_systemSolSet_unitBallSystem, Metric.mem_ball, dist_zero_right]
      have hpos : 0 < (k : ℝ) + 1 := by positivity
      have hnn : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := div_nonneg k.cast_nonneg hpos.le
      rw [norm_smul, Real.norm_of_nonneg hnn, hu_norm, mul_one, div_lt_one hpos]
      linarith
    · rw [frontier_systemSolSet_unitBallSystem, Metric.mem_sphere, dist_zero_right,
        norm_neg, hu_norm]
    · have hfn :
          (fun k : ℕ ↦ (maxConstraintFun F (z₀ k) - maxConstraintFun F (x₀ k)) / ‖z₀ k - x₀ k‖) =
            fun k : ℕ ↦ -((2 * (k : ℝ) + 1)⁻¹) := by
        ext k
        have hpos : 0 < (k : ℝ) + 1 := by positivity
        have hpos2 : 0 < 2 * (k : ℝ) + 1 := by positivity
        have hnn : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := div_nonneg k.cast_nonneg hpos.le
        have hz_norm : ‖z₀ k‖ = (k : ℝ) / ((k : ℝ) + 1) := by
          dsimp only [z₀]
          rw [norm_smul, Real.norm_of_nonneg hnn, hu_norm, mul_one]
        have hx_norm : ‖x₀ k‖ = 1 := by
          dsimp only [x₀]
          rw [norm_neg, hu_norm]
        have hdiff_vec : z₀ k - x₀ k = (((k : ℝ) / ((k : ℝ) + 1)) + 1) • u := by
          dsimp only [z₀, x₀]
          rw [sub_neg_eq_add, add_smul, one_smul]
        have hdiff_norm : ‖z₀ k - x₀ k‖ = (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) := by
          rw [hdiff_vec, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
          field_simp [hpos.ne']
          ring
        rw [maxConstraintFun_unitBallSystem, maxConstraintFun_unitBallSystem,
          hz_norm, hx_norm, hdiff_norm]
        field_simp [hpos.ne', hpos2.ne']
        ring
      rw [hfn]
      have hdiv : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
            tendsto_const_nhds)
      simpa using hdiv.neg
  have hqual :
      (∀ x₀ ∈ frontier (systemSolSet F), (1 : ℝ) ≤ |systemMinimaxVal F x₀|) ∧
      ∀ (z x : ℕ → X),
        (∀ k : ℕ, z k ∈ interior (systemSolSet F) ∧ x k ∈ frontier (systemSolSet F)) →
        Tendsto (fun k ↦ (maxConstraintFun F (z k) - maxConstraintFun F (x k)) / ‖z k - x k‖)
          atTop (𝓝 0) →
        ENNReal.ofReal 1 ≤
          Filter.liminf (fun k ↦ ENNReal.ofReal |systemMinimaxVal F (z k)|) atTop := by
    refine ⟨fun x₀ _ ↦ by rw [abs_systemMinimaxVal_unitBallSystem], fun z _ _ _ ↦ ?_⟩
    have hconst :
        (fun k : ℕ ↦ ENNReal.ofReal |systemMinimaxVal F (z k)|) =
          fun _ : ℕ ↦ ENNReal.ofReal 1 :=
      funext fun k ↦ by rw [abs_systemMinimaxVal_unitBallSystem]
    rw [hconst, Filter.liminf_const]
  have hglob1 :
      ∃ τ : ℝ, 0 < τ ∧
        (∀ x₀ ∈ frontier (systemSolSet F), τ ≤ |systemMinimaxVal F x₀|) ∧
        ∀ (z x : ℕ → X),
          (∀ k : ℕ, z k ∈ interior (systemSolSet F) ∧ x k ∈ frontier (systemSolSet F)) →
          Tendsto (fun k ↦ (maxConstraintFun F (z k) - maxConstraintFun F (x k)) / ‖z k - x k‖)
            atTop (𝓝 0) →
          ENNReal.ofReal τ ≤
            Filter.liminf (fun k ↦ ENNReal.ofReal |systemMinimaxVal F (z k)|) atTop :=
    ⟨1, zero_lt_one, hqual.1, hqual.2⟩
  have hglob2 := ((systemGlobalStability_tfae hconv).out 1 2).1 hglob1
  have hglob3 := ((systemGlobalStability_tfae hconv).out 1 3).1 hglob1
  refine ⟨hconv, systemSolSet_unitBallSystem, interior_systemSolSet_unitBallSystem, hint_ne,
    frontier_systemSolSet_unitBallSystem, hfront_ne, hseq, hqual, hglob2, hglob3,
    fun x₀ hx₀ ↦ ?_⟩
  have hx₀_ne : x₀ ≠ 0 := by
    have hsph : x₀ ∈ Metric.sphere (0 : X) 1 := by
      rwa [frontier_systemSolSet_unitBallSystem] at hx₀
    intro h0
    simp [h0] at hsph
  have hval_x₀ : systemMinimaxVal F x₀ = -1 := systemMinimaxVal_unitBallSystem_of_ne_zero hx₀_ne
  have hval_ne : systemMinimaxVal F x₀ ≠ 0 := by linarith
  exact ⟨hval_x₀,
    ((systemLocalStability_tfae hconv hx₀).out 1 2).1 hval_ne,
    ((systemLocalStability_tfae hconv hx₀).out 1 3).1 hval_ne⟩

/-- Parameter-free specialization of `infiniteIndex_banach_system_stability_witness` to the
concrete infinite-dimensional Hilbert–Banach sequence space `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem infiniteIndex_lp2_system_stability_witness :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let F := unitBallSystem X
    (∀ t : Set.Icc (0 : ℝ) 1, ConvexOn ℝ Set.univ (constraintSlice F t)) ∧
      systemSolSet F = Metric.closedBall (0 : X) 1 ∧
      interior (systemSolSet F) = Metric.ball (0 : X) 1 ∧
      (interior (systemSolSet F)).Nonempty ∧
      frontier (systemSolSet F) = Metric.sphere (0 : X) 1 ∧
      (frontier (systemSolSet F)).Nonempty ∧
      (∃ z₀ x₀ : ℕ → X,
        (∀ k : ℕ, z₀ k ∈ interior (systemSolSet F) ∧ x₀ k ∈ frontier (systemSolSet F)) ∧
        Tendsto (fun k ↦ (maxConstraintFun F (z₀ k) - maxConstraintFun F (x₀ k)) / ‖z₀ k - x₀ k‖)
          atTop (𝓝 0)) ∧
      ((∀ x₀ ∈ frontier (systemSolSet F), (1 : ℝ) ≤ |systemMinimaxVal F x₀|) ∧
        ∀ (z x : ℕ → X),
          (∀ k : ℕ, z k ∈ interior (systemSolSet F) ∧ x k ∈ frontier (systemSolSet F)) →
          Tendsto (fun k ↦ (maxConstraintFun F (z k) - maxConstraintFun F (x k)) / ‖z k - x k‖)
            atTop (𝓝 0) →
          ENNReal.ofReal 1 ≤
            Filter.liminf (fun k ↦ ENNReal.ofReal |systemMinimaxVal F (z k)|) atTop) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ G : C(Set.Icc (0 : ℝ) 1 × X, ℝ),
        (∀ t : Set.Icc (0 : ℝ) 1, ConvexOn ℝ Set.univ (constraintSlice G t)) →
          {z ∈ frontier (systemSolSet F) | ∀ t : Set.Icc (0 : ℝ) 1, F (t, z) = G (t, z)}.Nonempty →
            (⨆ t : Set.Icc (0 : ℝ) 1,
              lipConst ((constraintSlice F t : X → ℝ) - (constraintSlice G t : X → ℝ))) <
              ENNReal.ofReal ε →
              (∀ x : X, systemMinimaxVal F x < 0 → systemActiveSet G x ⊆ systemActiveSet F x) →
                (∀ x : X, 0 < systemMinimaxVal F x → systemActiveSet F x ⊆ systemActiveSet G x) →
                  ENNReal.ofReal c ≤ systemGlobalErrorModulus G) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x₀ ∈ frontier (systemSolSet F),
          ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
            ENNReal.ofReal c ≤ systemGlobalErrorModulus (systemLinearTilt F x₀ uStar ε)) ∧
      (∀ x₀ ∈ frontier (systemSolSet F),
        systemMinimaxVal F x₀ = -1 ∧
          (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ G : C(Set.Icc (0 : ℝ) 1 × X, ℝ),
            (∀ t : Set.Icc (0 : ℝ) 1, ConvexOn ℝ Set.univ (constraintSlice G t)) →
              maxConstraintFun G x₀ = 0 →
                (systemMinimaxVal F x₀ < 0 → systemActiveSet G x₀ ⊆ systemActiveSet F x₀) →
                  (0 < systemMinimaxVal F x₀ → systemActiveSet F x₀ ⊆ systemActiveSet G x₀) →
                    (∀ t ∈ systemActiveSet F x₀ ∩ systemActiveSet G x₀,
                      localPerturbSlope (constraintSlice F t) (constraintSlice G t) x₀ ≤
                        ENNReal.ofReal ε) →
                      ENNReal.ofReal c ≤ systemLocalErrorModulus G x₀) ∧
          (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
            ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
              ENNReal.ofReal c ≤ systemLocalErrorModulus (systemLinearTilt F x₀ uStar ε) x₀)) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := by
    refine ⟨⟨lp.single 2 (0 : ℕ) (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have hn : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (0 : ℕ) (1 : ℝ)‖ = 1 := by simp
    simp [h] at hn
  exact infiniteIndex_banach_system_stability_witness (lp (fun _ : ℕ ↦ ℝ) 2)

end BanachWitness

end InfiniteIndexWitness

end Papers.arxiv_2302_02279

end

end
