module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.SystemALG2

/-!
# System ALG2 Non-Vacuity Witness and §3.2 Discrepancy Counterexamples

Concrete non-vacuity verification for `systemAlg2FullStep` (`M = 2`, `R = 1`, arbitrary `d ≥ 1`)
and formal counterexamples for two compiled Section 3.2 display discrepancies in
`arXiv:2306.06287v1`, verified under standard Lean axioms.

## Main declarations

* **Non-vacuity witness**: `systemAlg2_nonvacuity_witness`.
* **Compiled §3.2 discrepancy counterexamples**: `ustarX4_literal_overbar_iff`,
  `ustarX4_literal_overbar_contradiction`, `exists_counterexample_ustarX4_literal_overbar`,
  `IsSystemCompSigmaStepLiteral`, `exists_counterexample_eqn_sigma1_literal_sum`.

## Source correspondence & errata

* Erratum (`ams.tex:1828`, `(eqn-sigma1)`): the literal RHS includes a stray `\sum_{i=1}^M`
  over all species (`IsSystemCompSigmaStepLiteral`), whereas the `i`-th species `H(div)`
  equation takes only the single species `i` (`IsSystemCompSigmaStep`). Even at `q = k + 1` with
  `M = 2`, a coupled Step A solution satisfying `IsSystemCompSigmaStep` violates
  `IsSystemCompSigmaStepLiteral` (`exists_counterexample_eqn_sigma1_literal_sum`).
* Erratum (`ams.tex:1893`, `(ustarX4)`): the literal LHS writes `\overline{s}_{p,ij}^\ell`
  instead of `s_{p,ij}^\ell` (`ustarX4_literal_overbar_iff`,
  `ustarX4_literal_overbar_contradiction`). At `r = 1` (`ams.tex:1946`), no nonzero `sBar`
  satisfies the literal equation, whereas `systemStepCPt` uniquely solves the proximal source
  minimization (`exists_counterexample_ustarX4_literal_overbar`).
-/

public section
noncomputable section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature Set TauCeti AugmentedLagrangian
open scoped NNReal InnerProductSpace

private def constOneSpaceTimeFEM (T : ℝ) (d N_T N_s k : ℕ) (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) : SpaceTimeFEMFun d T N_T N_s k where
  toFun p := @ite ℝ (p ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (Classical.propDecidable _) 1 0
  continuousOn_closure := continuousOn_const.congr fun p hp ↦ by
    classical exact ite_eq_left_iff.mpr fun h ↦ absurd hp h
  cell_mem_coordPoly j α := ⟨monomialFun 0,
    monomialFun_mem_coordPolySubmodule fun _ ↦ Nat.zero_le k, fun p hp ↦ by
      classical
      have hcl := subset_closure (spaceTimeCellBox_le_spaceTimeBox hT hNT hNs j α hp)
      dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcl h, monomialFun_def]; simp⟩
  eq_zero_of_notMem p hp := by classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Concrete non-vacuity verification for `M = 2`, `R = 1` in arbitrary spatial dimension `d`
(`T = 1`, `N_T = 1`, `N_s = 1`, `k = 1`, `q = 2`, `β = 1`, `r = 1`), with mass-conserving reaction
matrix, concave mobilities, logistic reaction `F`, quadratic terminal cost `G`, and `ρ⁰ ≡ 1`. -/
theorem systemAlg2_nonvacuity_witness (d : ℕ) :
    let Γ : Matrix (Fin 2) (Fin 1) ℝ := pairwiseReactionMatrix ![0] ![1]
    let V₁ : Fin 2 → ℝ → ℝ := fun _ ρ ↦ 1 + Convex.harmonicHalfMean ρ 1
    let V₃ : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let V₂ : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ ρ ↦ 1 + (ρ 0 + ρ 1) / 2
    let F : (Fin 2 → ℝ) → ℝ := fun ρ ↦ (ρ 0 - ρ 0 ^ 2) + (ρ 1 - ρ 1 ^ 2)
    let G : (Fin 2 → ℝ) → ℝ := fun ρ ↦ ((ρ 0 - 1) ^ 2 + (ρ 1 - 1) ^ 2) / 2
    let ρ0 : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
    IsMassConservingMatrix Γ ∧
    (∀ z zStar : SystemDiscreteDual 1 2 1 d 1 1 2 zero_lt_one le_rfl le_rfl,
      ∃! Φ : SystemDiscreteH1 1 2 d 1 1 1 zero_lt_one le_rfl le_rfl,
        IsSystemCoupledStepA 1 1 1 Γ zero_lt_one le_rfl le_rfl (q := 2) ρ0 z zStar Φ) ∧
    (∀ uBar : SystemPointSpace 2 1 d, ∃! ρ : EuclideanSpace ℝ (Fin 2),
      ρ ∈ systemNonnegOrthant 2 ∧
        IsMinOn (systemStepBProfile V₁ V₃ V₂ F 1 uBar) (systemNonnegOrthant 2) ρ) ∧
    (∀ ρTBar : EuclideanSpace ℝ (Fin 2), ∃! ρ : EuclideanSpace ℝ (Fin 2),
      ρ ∈ systemNonnegOrthant 2 ∧
        IsMinOn (systemTermStepBProfile G 1 ρTBar) (systemNonnegOrthant 2) ρ) ∧
    (∀ m : Fin 2, 0 < systemStepBMin V₁ V₃ V₂ F 1 (0 : SystemPointSpace 2 1 d) m) ∧
    systemAlg2FullStep 1 1 1 Γ zero_lt_one le_rfl le_rfl (q := 2) (k := 1) V₁ V₃ V₂ F G ρ0 0 ≠
      0 ∧
    (∀ s : SystemAlg2State 1 2 1 d 1 1 2 1 zero_lt_one le_rfl le_rfl,
      systemAlg2FullStep 1 1 1 Γ zero_lt_one le_rfl le_rfl (q := 2) V₁ V₃ V₂ F G ρ0 s = s ↔
        IsAugSplitSaddle (systemDiscretePhi 1 zero_lt_one le_rfl le_rfl (q := 2) V₁ V₃ V₂ F G)
          (systemDiscreteOpCLM 1 1 Γ zero_lt_one le_rfl le_rfl (q := 2))
          (systemInitCLM (q := 2) ρ0 1 zero_lt_one le_rfl le_rfl) 1 s.1 s.2.1 s.2.2) := by
  intro Γ V₁ V₃ V₂ F G ρ0
  have hV₁_nn : ∀ m : Fin 2, ∀ ρ ≥ 0, 0 ≤ V₁ m ρ :=
    fun _ ρ _ ↦ add_nonneg zero_le_one (Convex.harmonicHalfMean_nonneg ρ 1)
  have hV₃_nn : ∀ m : Fin 2, ∀ ρ ≥ 0, 0 ≤ V₃ m ρ := fun _ _ _ ↦ zero_le_one
  have hV₂_nn : ∀ p : Fin 1, ∀ ρ ∈ systemNonnegOrthant 2, 0 ≤ V₂ p (fun m ↦ ρ m) := by
    intro _ ρ hρ; have h := (mem_systemNonnegOrthant_iff ρ).mp hρ; dsimp [V₂]; linarith [h 0, h 1]
  have hV₁ : ∀ m : Fin 2, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ m) := fun _ ↦
    (concaveOn_const 1 (convex_Ici 0)).add ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
      simpa [V₁, hab, smul_eq_mul] using Convex.concaveOn_harmonicHalfMean.2
        (x := (x, 1)) ⟨hx, zero_le_one⟩ (y := (y, 1)) ⟨hy, zero_le_one⟩ ha hb hab⟩
  have hV₃ : ∀ m : Fin 2, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ m) :=
    fun _ ↦ concaveOn_const 1 (convex_Ici 0)
  have hV₂ : ∀ p : Fin 1, ConcaveOn ℝ (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) (V₂ p) :=
    fun _ ↦ ⟨convex_pi fun _ _ ↦ convex_Ici 0, fun x _ y _ a b _ _ hab ↦ by
      dsimp [V₂]; change a * _ + b * _ ≤ _; linarith⟩
  have hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) F :=
    ⟨convex_pi fun _ _ ↦ convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
      change a * F x + b * F y ≤ F (a • x + b • y)
      have hid : F (a • x + b • y) - (a * F x + b * F y) =
          a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
        have hb' : b = 1 - a := eq_sub_of_add_eq' hab; dsimp [F]; change _ - _ = _; rw [hb']; ring
      linarith [show 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) by positivity]⟩
  have hG : ConvexOn ℝ (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) G :=
    (convexOn_table2SqTerminal (by positivity : (0 : ℝ) ≤ 1 / 2) ![1, 1]).congr
      fun ρ _ ↦ by simp [G, Fin.sum_univ_two]; ring
  have hV₁_c : ∀ m : Fin 2, ContinuousOn (V₁ m) (Ici (0 : ℝ)) := fun _ ↦
    (continuousOn_const.add ((continuousOn_id.mul continuousOn_const).div
      (continuousOn_id.add continuousOn_const) fun ρ (hρ : 0 ≤ ρ) ↦ by
        change ρ + 1 ≠ 0; linarith)).congr fun ρ (hρ : 0 ≤ ρ) ↦ by
      dsimp [V₁]; rw [Convex.harmonicHalfMean_of_nonneg_of_add_pos hρ zero_le_one (by linarith)]
  have hV₂_c : ∀ p : Fin 1, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) :=
    fun _ ↦ (continuous_const.add (((continuous_apply 0).add (continuous_apply 1)).div_const
      2)).continuousOn
  have hF_c : ContinuousOn F (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) :=
    (((continuous_apply 0).sub ((continuous_apply 0).pow 2)).add
      ((continuous_apply 1).sub ((continuous_apply 1).pow 2))).continuousOn
  have hG_c : ContinuousOn G (Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)) :=
    ((((continuous_apply 0).sub continuous_const).pow 2).add
      (((continuous_apply 1).sub continuous_const).pow 2)).div_const 2 |>.continuousOn
  have hStepB := fun uBar : SystemPointSpace 2 1 d ↦ existsUnique_isMinOn_systemStepBProfile
    zero_lt_one hV₁_nn hV₃_nn hV₂_nn hV₁ hV₃ hV₂ hF hV₁_c (fun _ ↦ continuousOn_const) hV₂_c hF_c
    uBar
  refine ⟨isMassConservingMatrix_pairwiseReactionMatrix ![0] ![1], fun z zStar ↦
    existsUnique_isSystemCoupledStepA 1 zero_lt_one zero_lt_one Γ le_rfl le_rfl ρ0 z zStar,
    hStepB, fun ρTBar ↦ existsUnique_isMinOn_systemTermStepBProfile zero_lt_one hG hG_c ρTBar,
    ?_, ?_, fun s ↦ systemAlg2FullStep_eq_self_iff_isSystemAugSaddle 1 zero_lt_one zero_lt_one Γ
      le_rfl le_rfl hV₁_nn hV₃_nn hV₂_nn hV₁ hV₃ hV₂ hF hG hV₁_c (fun _ ↦ continuousOn_const)
      hV₂_c hF_c hG_c ρ0 s⟩
  · intro m; set ρStar := systemStepBMin V₁ V₃ V₂ F 1 (0 : SystemPointSpace 2 1 d)
    have hex₀ := hStepB (0 : SystemPointSpace 2 1 d)
    have hρeq : ρStar = hex₀.exists.choose := by
      dsimp only [ρStar]; rw [systemStepBMin_def]; simp only [hex₀, ↓reduceDIte]
    have hspec : ρStar ∈ systemNonnegOrthant 2 ∧
        IsMinOn (systemStepBProfile V₁ V₃ V₂ F 1 (0 : SystemPointSpace 2 1 d))
          (systemNonnegOrthant 2) ρStar := hρeq ▸ hex₀.exists.choose_spec
    have hnn := (mem_systemNonnegOrthant_iff ρStar).mp hspec.1
    refine lt_of_le_of_ne (hnn m) (Ne.symm fun hm0 ↦ ?_)
    let ρ' : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Function.update (fun i ↦ ρStar i) m (1 / 3))
    have hρ'_nn : ρ' ∈ systemNonnegOrthant 2 := (mem_systemNonnegOrthant_iff ρ').mpr fun i ↦ by
      by_cases hi : i = m
      · subst hi; simp [ρ']
      · simp only [ρ', Function.update_of_ne hi]; exact hnn i
    have hle := isMinOn_iff.mp hspec.2 ρ' hρ'_nn
    simp only [systemStepBProfile_apply, SystemPointSpace.ρ_zero, SystemPointSpace.m_zero,
      SystemPointSpace.s_zero, SystemPointSpace.n_zero, norm_zero, abs_zero, PiLp.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, sub_zero,
      div_one, Fin.sum_univ_two, Fin.sum_univ_one, add_zero, zero_add] at hle
    dsimp only [F] at hle
    fin_cases m
    · rw [show ρStar 0 = 0 from hm0, show ρ' 0 = 1 / 3 by simp [ρ'],
        show ρ' 1 = ρStar 1 by simp [ρ']] at hle; linarith
    · rw [show ρStar 1 = 0 from hm0, show ρ' 0 = ρStar 0 by simp [ρ'],
        show ρ' 1 = 1 / 3 by simp [ρ']] at hle; linarith
  · intro hfix; let φ₁ := constOneSpaceTimeFEM 1 d 1 1 1 zero_lt_one le_rfl le_rfl
    have hkkt := (isPrimalSaddle_iff_kkt.mp ((systemAlg2FullStep_eq_self_iff_isPrimalSaddle 1
      zero_lt_one zero_lt_one Γ le_rfl le_rfl hV₁_nn hV₃_nn hV₂_nn hV₁ hV₃ hV₂ hF hG hV₁_c
      (fun _ ↦ continuousOn_const) hV₂_c hF_c hG_c ρ0 0).mp hfix).1).2
      (WithLp.toLp 2 fun _ : Fin 2 ↦ (⟨φ₁⟩, 0))
    change ⟪(0 : SystemDiscreteDual 1 2 1 d 1 1 2 zero_lt_one le_rfl le_rfl), _⟫_ℝ = _ at hkkt
    rw [inner_zero_left, systemInitCLM_apply, spatialGLQuad_apply] at hkkt
    have ix₀ : SNodeIdx d 1 2 := (fun _ ↦ ⟨0, zero_lt_one⟩, fun _ ↦ ⟨0, zero_lt_two⟩)
    have hpos : 0 < ∑ ix : SNodeIdx d 1 2, spatialGLWeight 1 2 ix *
        ∑ i : Fin 2, ρ0 i (spatialGLNode 1 2 ix) * φ₁ (spaceTimePair 0 (spatialGLNode 1 2 ix)) :=
      Finset.sum_pos (fun ix _ ↦ mul_pos (spatialGLWeight_pos (d := d) (N_c := 1) le_rfl 2 ix)
        (by have hcl := spaceTimePair_mem_closure_spaceTimeBox zero_lt_one ⟨le_rfl, zero_le_one⟩
              (subset_closure (spatialGLNode_mem_openBox (N_c := 1) le_rfl 2 ix))
            rw [show φ₁ (spaceTimePair 0 (spatialGLNode 1 2 ix)) = 1 from by
              classical exact ite_eq_left_iff.mpr fun h ↦ absurd hcl h]; simp [ρ0]))
        ⟨ix₀, Finset.mem_univ ix₀⟩
    linarith

/-! ### Compiled §3.2 Discrepancy Counterexamples (`ams.tex:1893`, `ams.tex:1828`) -/

/-- Exact algebraic characterization of the literal `ustarX4` equation with the overbar typo
`\overline{s}_{p,ij}^\ell = (r V_{2,p} / (r + V_{2,p})) \overline{s}_{p,ij}^\ell`. -/
theorem ustarX4_literal_overbar_iff {r v sBar : ℝ} (hr : 0 < r) (hv : 0 ≤ v) :
    (r * v / (r + v)) * sBar = sBar ↔ sBar = 0 ∨ (r - 1) * v = r := by
  have hpos : r + v ≠ 0 := (add_pos_of_pos_of_nonneg hr hv).ne'
  refine ⟨fun heq ↦ ?_, fun h ↦ h.elim (fun h ↦ by simp [h])
    fun h ↦ by rw [show r * v = r + v by linarith, div_self hpos, one_mul]⟩
  by_cases hs : sBar = 0; · exact Or.inl hs
  right; have h1 : r * v / (r + v) = 1 := mul_right_cancel₀ hs (by simpa using heq)
  rw [div_eq_one_iff_eq hpos] at h1; linarith

/-- Impossibility of the literal `ustarX4` overbar equation whenever `sBar ≠ 0` and
`(r - 1) * v ≠ r` (in particular for all `0 < r ≤ 1` and `0 ≤ v`). -/
theorem ustarX4_literal_overbar_contradiction {r v sBar : ℝ} (hr : 0 < r) (hv : 0 ≤ v)
    (hs : sBar ≠ 0) (hne : (r - 1) * v ≠ r) : (r * v / (r + v)) * sBar ≠ sBar :=
  (ustarX4_literal_overbar_iff hr hv).not.mpr (not_or.mpr ⟨hs, hne⟩)

/-- Concrete `r = 1` counterexample to the literal `ustarX4` overbar typo: with `V₁ = V₃ = 1`,
`V₂ = 1`, `F = 0`, and nonzero `ū.s 0 = 1`, no `ρ` solves the literal overbar equation, whereas
the repaired `systemStepCPt` update uniquely solves `modifiedAlg2StepB (systemH V₁ V₃ V₂ F) 1 ū`.
-/
theorem exists_counterexample_ustarX4_literal_overbar {M R d : ℕ} (hR : 1 ≤ R) :
    let V₁ : Fin M → ℝ → ℝ := fun _ _ ↦ 1; let V₃ : Fin M → ℝ → ℝ := fun _ _ ↦ 1
    let V₂ : Fin R → (Fin M → ℝ) → ℝ := fun _ _ ↦ 1; let F : (Fin M → ℝ) → ℝ := fun _ ↦ 0
    let uBar : SystemPointSpace M R d := mkSystemPt 0 0 (WithLp.toLp 2 fun _ : Fin R ↦ (1 : ℝ)) 0
    (∀ ρ : EuclideanSpace ℝ (Fin M), uBar.s ⟨0, hR⟩ ≠
      (1 * V₂ ⟨0, hR⟩ (fun m ↦ ρ m) / (1 + V₂ ⟨0, hR⟩ (fun m ↦ ρ m))) * uBar.s ⟨0, hR⟩) ∧
    (∃! u : SystemPointSpace M R d, u = modifiedAlg2StepB (systemH V₁ V₃ V₂ F) 1 uBar) ∧
    let u := modifiedAlg2StepB (systemH V₁ V₃ V₂ F) 1 uBar
    u = systemStepCPt V₁ V₃ V₂ 1 uBar 0 ∧ u.s ⟨0, hR⟩ = 1 / 2 ∧ u.s ⟨0, hR⟩ ≠ uBar.s ⟨0, hR⟩ := by
  intro V₁ V₃ V₂ F uBar; have hsBar : uBar.s ⟨0, hR⟩ = 1 := by simp [uBar]
  refine ⟨fun ρ heq ↦ ustarX4_literal_overbar_contradiction zero_lt_one (v := 1) zero_le_one
    one_ne_zero (by norm_num) (by dsimp [V₂] at heq; simpa [hsBar] using heq.symm),
    ⟨_, rfl, fun _ h ↦ h⟩, ?_⟩
  have hu : modifiedAlg2StepB (systemH V₁ V₃ V₂ F) 1 uBar = systemStepCPt V₁ V₃ V₂ 1 uBar 0 :=
    ((eq_modifiedAlg2StepB_systemH_iff zero_lt_one (fun _ _ _ ↦ zero_le_one)
      (fun _ _ _ ↦ zero_le_one) (fun _ _ _ ↦ zero_le_one)
      (fun _ ↦ concaveOn_const 1 (convex_Ici 0)) (fun _ ↦ concaveOn_const 1 (convex_Ici 0))
      (fun _ ↦ concaveOn_const 1 (convex_pi fun _ _ ↦ convex_Ici 0))
      (concaveOn_const 0 (convex_pi fun _ _ ↦ convex_Ici 0)) (fun _ ↦ continuousOn_const)
      (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const) continuousOn_const uBar
      (systemStepCPt V₁ V₃ V₂ 1 uBar 0)).mpr ⟨by simp,
      isMinOn_iff.mpr fun ρ _ ↦ by
        simp only [systemStepBProfile_apply, systemStepCPt_ρ, uBar, SystemPointSpace.ρ_mk,
          SystemPointSpace.m_mk, SystemPointSpace.s_mk, SystemPointSpace.n_mk, PiLp.zero_apply,
          norm_zero, sq, mul_zero, zero_div, sub_zero, one_mul, div_one, PiLp.toLp_apply, abs_one]
        norm_num; exact Finset.sum_nonneg fun m _ ↦ mul_self_nonneg (ρ m),
      by rw [systemStepCPt_ρ]⟩).symm
  have hus : (modifiedAlg2StepB (systemH V₁ V₃ V₂ F) 1 uBar).s ⟨0, hR⟩ = 1 / 2 := by
    rw [hu, systemStepCPt_s]; simp [V₂, hsBar]; norm_num
  exact ⟨hu, hus, by rw [hus, hsBar]; norm_num⟩

/-- Literal `i`-th component `H(div)`-elliptic solver `(eqn-sigma1)` retaining the stray
`\sum_{i=1}^M` over all species on the right-hand side. -/
def IsSystemCompSigmaStepLiteral (β r T : ℝ) {M R d N_T N_s q k : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (z zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (φNext : Fin M → SpaceTimeFEMFun d T N_T N_s k)
    (σNext_i : SpaceTimeNormalZeroFEMFun d T N_T N_s k) : Prop :=
  ∀ τ : SpaceTimeNormalZeroFEMFun d T N_T N_s k, stepA2Bilin β T N_T N_s q k σNext_i τ =
    ∑ j : Fin M, ∑ idx : STNodeIdx d N_T N_s q, spaceTimeGLWeight T N_T N_s q idx *
      (β * (((WithLp.fst zStar).toFun idx).ρ j - ((WithLp.fst z).toFun idx).ρ j / r -
          (φNext j).dt (spaceTimeGLNode T N_T N_s q idx)) *
          τ.divX (spaceTimeGLNode T N_T N_s q idx) +
        ⟪((WithLp.fst zStar).toFun idx).n j - r⁻¹ • ((WithLp.fst z).toFun idx).n j,
          τ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)

/-- Concrete `M = 2` counterexample at `q = k + 1` showing that a coupled Step A solution `Φ`
satisfies every repaired specieswise equation `IsSystemCompPhiStep` and `IsSystemCompSigmaStep`,
yet violates `IsSystemCompSigmaStepLiteral` at species `i = 0`. -/
theorem exists_counterexample_eqn_sigma1_literal_sum (β : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    {R d N_T N_s k : ℕ} (Γ : Matrix (Fin 2) (Fin R) ℝ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hkNs : 2 ≤ k ∨ 2 ≤ N_s) :
    let q : ℕ := k + 1; let ρ0 : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
    ∃ (z zStar : SystemDiscreteDual T 2 R d N_T N_s q hT hNT hNs)
      (Φ : SystemDiscreteH1 T 2 d N_T N_s k hT hNT hNs),
      IsSystemCoupledStepA β r T Γ hT hNT hNs ρ0 z zStar Φ ∧
      (∀ i : Fin 2, IsSystemCompPhiStep β r T Γ hT hNT hNs ρ0 z zStar i (Φ i).2.val
          (fun j ↦ (Φ j).1.val) (fun j ↦ (Φ j).1.val) (Φ i).1.val ∧
        IsSystemCompSigmaStep β r T hT hNT hNs z zStar i (Φ i).1.val (Φ i).2.val) ∧
      ¬ IsSystemCompSigmaStepLiteral β r T hT hNT hNs z zStar (fun j ↦ (Φ j).1.val)
        (Φ 0).2.val := by
  intro q ρ0
  obtain ⟨σ₁, hσ₁_ne, _, _⟩ := exists_nonzero_stepA2Bilin_eq_zero_of_k_pts β hk hd hNT hNs hkNs hT
  let Φ : SystemDiscreteH1 T 2 d N_T N_s k hT hNT hNs := WithLp.toLp 2 ![(0, 0), (0, ⟨σ₁⟩)]
  let z : SystemDiscreteDual T 2 R d N_T N_s q hT hNT hNs := 0
  let zStar := systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) Φ
  have hcoup : IsSystemCoupledStepA β r T Γ hT hNT hNs ρ0 z zStar Φ := by
    rw [isSystemCoupledStepA_iff_isAlg2StepA β hr hT Γ hNT hNs ρ0 z zStar Φ, isAlg2StepA_def]
    intro Ψ; simp [z, zStar, systemInitCLM_apply, ρ0, spatialGLQuad_apply]
  refine ⟨z, zStar, Φ, hcoup,
    (isSystemCompStepA_fixed_iff_isSystemCoupledStepA β hr hT Γ hNT hNs ρ0 z zStar Φ).mpr hcoup,
    fun hlit ↦ ?_⟩
  have htest := hlit σ₁
  rw [Fin.sum_univ_two, stepA2Bilin_def, spaceTimeGLQuad_apply] at htest
  simp only [Φ, z, zStar, systemDiscreteOpCLM_fst_toFun, systemDiffOp_ρ_apply,
    systemDiffOp_n_apply, WithLp.zero_fst, WeightedPiL2.zero_toFun, SystemPointSpace.ρ_zero,
    SystemPointSpace.n_zero, PiLp.zero_apply, zero_div, sub_zero, smul_zero, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, FEMEvalHilbert.zero_val, SpaceTimeFEMFun.dt_zero,
    SpaceTimeNormalZeroFEMFun.divX_zero, SpaceTimeNormalZeroFEMFun.zero_apply, mul_zero, zero_mul,
    add_zero, zero_add, inner_zero_left, Finset.sum_const_zero] at htest
  have hR : stepA2Bilin β T N_T N_s q k σ₁ σ₁ = 0 := by
    rw [stepA2Bilin_def, spaceTimeGLQuad_apply]
    calc ∑ idx, spaceTimeGLWeight T N_T N_s q idx *
            (β ^ 2 * σ₁.divX (spaceTimeGLNode T N_T N_s q idx) *
              σ₁.divX (spaceTimeGLNode T N_T N_s q idx) +
            ⟪σ₁ (spaceTimeGLNode T N_T N_s q idx), σ₁ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ)
        = ∑ idx, spaceTimeGLWeight T N_T N_s q idx *
            (β * (β * σ₁.divX (spaceTimeGLNode T N_T N_s q idx)) *
              σ₁.divX (spaceTimeGLNode T N_T N_s q idx) +
            ⟪σ₁ (spaceTimeGLNode T N_T N_s q idx), σ₁ (spaceTimeGLNode T N_T N_s q idx)⟫_ℝ) :=
          Finset.sum_congr rfl fun idx _ ↦ by ring
      _ = 0 := htest.symm
  exact (stepA2Bilin_posDef_of_k_add_one_pts β hT hNT hNs hσ₁_ne).ne' hR

end Papers.arxiv_2306_06287

end
end
