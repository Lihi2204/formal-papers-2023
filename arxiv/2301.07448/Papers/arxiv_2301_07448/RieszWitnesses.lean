module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07448.RieszBiorthogonal
public import Papers.arxiv_2301_07448.InfimumCharacterization

/-!
# Universal Refutation of Unrestricted Local Converse and Non-Vacuity Witness (Theorem 1.4)

This module supplies two companion witnesses for Theorem 1.4 (`\label{Result-II}`, lines 260–297
and 863–911 of `main.tex`, `arXiv:2301.07448v1`):

* `Papers.«arxiv-2301.07448».not_thm_1_4_local_converse_all`: universal `(X M H ι : Type)`
  refutation of the unrestricted pointwise local converse in Theorem 1.4(ii), even when both
  `mgSystem g A` and `mgSystem g B` are `(1, 1)`-Riesz bases for `mgSpace g A` and `mgSpace g B`.
* `Papers.«arxiv-2301.07448».exists_nondegenerate_thm_1_4_witness`: explicit standing-hypothesis
  non-vacuity witness on `(XDual, μDual, Γℤ, dualEvalLp, HCoset)` exhibiting non-trivial,
  non-equal subspaces with intermediate infimum cosine angles `2⁻¹` and explicit biorthogonal
  global and local Riesz bases and reproducing expansions.

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- Universal refutation of the unrestricted pointwise local converse of the biorthogonal MG
Riesz-basis characterization under all standing hypotheses of the paper, including `(1, 1)`-Riesz
basis hypotheses for both subspaces. -/
theorem not_thm_1_4_local_converse_all :
    ¬ ∀ (X M H ι : Type) [MeasurableSpace X] [MeasurableSpace M]
      [MeasurableSingletonClass M] [Countable M] [DecidableEq M]
      [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (μX : Measure X) [IsFiniteMeasure μX] [SigmaFinite μX]
      [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace (Lp ℂ 2 μX)]
      (g : M → Lp ℂ ∞ μX) (A B : ι → Lp H 2 μX),
      IsParsevalDetermining μX Measure.count g →
      Orthonormal ℂ (fun s : M ↦ lpTopToTwo (g s)) →
      (Submodule.span ℂ (Set.range fun s : M ↦ lpTopToTwo (g s))).topologicalClosure = ⊤ →
      IsMultiplicationInvariant (Set.range g) (mgSpace g A) →
      IsMultiplicationInvariant (Set.range g) (mgSpace g B) →
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : M × ι ↦ (⟨mgSystem g A p, mgSystem_mem_mgSpace g A p⟩ : mgSpace g A)) 1 1 →
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : M × ι ↦ (⟨mgSystem g B p, mgSystem_mem_mgSpace g B p⟩ : mgSpace g B)) 1 1 →
      (∀ᵐ x ∂μX,
        0 < (rangeFunction A x).infCosineAngle (rangeFunction B x) ∧
        0 < (rangeFunction B x).infCosineAngle (rangeFunction A x)) →
      ∃ A' : ι → Lp H 2 μX,
        (∀ i : ι, A' i ∈ mgSpace g B) ∧
        (∀ᵐ x ∂μX, ∀ i j : ι,
          ⟪(A i : X → H) x, (A' j : X → H) x⟫_ℂ = if i = j then 1 else 0) := by
  classical
  intro hAll
  obtain ⟨⟨_, _, _, _, hsepH, hsepL⟩, g₀, _, _, hg_eq, hg₀, horth₀, hdense₀, _, _, _, _, _⟩ :=
    thm_1_4_local_converse_counterexample
  let g : Γℤ → Lp ℂ ∞ μDual := fun γ ↦ PontryaginDual.dualEvalLp γ
  have hfun : (fun s : Γℤ ↦ lpTopToTwo (g s)) = fun s : Γℤ ↦ lpTopToTwo (g₀ s) :=
    funext fun s ↦ congrArg lpTopToTwo (congrFun hg_eq.symm s)
  have hg : IsParsevalDetermining μDual (Measure.count : Measure Γℤ) g := by
    rw [show g = g₀ from hg_eq.symm]; exact hg₀
  have horth : Orthonormal ℂ (fun s : Γℤ ↦ lpTopToTwo (g s)) := by
    rwa [hfun]
  have hdense :
      (Submodule.span ℂ (Set.range fun s : Γℤ ↦ lpTopToTwo (g s))).topologicalClosure = ⊤ := by
    rwa [hfun]
  let B : Fin 1 → Lp HCoset 2 μDual :=
    B_rot dFun measurable_dFun.aestronglyMeasurable fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩
  have hmiA : IsMultiplicationInvariant (Set.range g) (mgSpace g A_e₀) :=
    isMultiplicationInvariant_mgSpace isParsevalDetermining_XDual A_e₀ (Set.range g)
  have hmiB : IsMultiplicationInvariant (Set.range g) (mgSpace g B) :=
    isMultiplicationInvariant_mgSpace isParsevalDetermining_XDual B (Set.range g)
  have hbA : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦
        (⟨mgSystem g A_e₀ p, mgSystem_mem_mgSpace g A_e₀ p⟩ : mgSpace g A_e₀)) 1 1 :=
    isRieszBasis_mgSpace_A_e₀
  have hbB : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦
        (⟨mgSystem g B p, mgSystem_mem_mgSpace g B p⟩ : mgSpace g B)) 1 1 :=
    isRieszBasis_mgSpace_B_rot dFun measurable_dFun.aestronglyMeasurable
      fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩
  have hae_pos : ∀ᵐ α ∂μDual,
      0 < (rangeFunction A_e₀ α).infCosineAngle (rangeFunction B α) ∧
      0 < (rangeFunction B α).infCosineAngle (rangeFunction A_e₀ α) := by
    filter_upwards [ae_dFun_pos,
      infCosineAngle_rangeFunction_A_e₀_B_rot_ae dFun measurable_dFun.aestronglyMeasurable
        (fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩),
      infCosineAngle_rangeFunction_B_rot_A_e₀_ae dFun measurable_dFun.aestronglyMeasurable
        (fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩)] with α hα h1 h2
    rw [h1, h2]
    exact ⟨hα, hα⟩
  obtain ⟨A', hA'W, hbio⟩ :=
    @hAll XDual Γℤ HCoset (Fin 1) _ _ _ _ _ _ _ _ _ _ μDual inferInstance inferInstance
      hsepH hsepL g A_e₀ B hg horth hdense hmiA hmiB hbA hbB hae_pos
  have hfmem : ∀ᵐ α ∂μDual, (A' 0 : XDual → HCoset) α ∈ rangeFunction B α :=
    (mem_mgSpace_iff_ae isParsevalDetermining_XDual B (A' 0)).1 (hA'W 0)
  have hbio0 : ∀ᵐ α ∂μDual, ⟪(A_e₀ 0 : XDual → HCoset) α, (A' 0 : XDual → HCoset) α⟫_ℂ = 1 := by
    filter_upwards [hbio] with α hα
    simpa using hα 0 0
  exact not_exists_local_biorthogonal_dFun A' hfmem hbio0

/-- Non-degenerate standing-hypothesis witness illustrating the global equivalence, iterated
reproducing series, local forward implication, and repaired uniform local converse on
`(XDual, μDual)` with `Γℤ` and `HCoset`. -/
theorem exists_nondegenerate_thm_1_4_witness :
    (IsFiniteMeasure μDual ∧ SigmaFinite μDual ∧ Countable Γℤ ∧ DiscreteTopology Γℤ ∧
      MeasurableSingletonClass Γℤ ∧ TopologicalSpace.SeparableSpace HCoset ∧
      TopologicalSpace.SeparableSpace (Lp ℂ 2 μDual)) ∧
    ∃ (g : Γℤ → Lp ℂ ∞ μDual) (A B : Fin 1 → Lp HCoset 2 μDual),
      let V := mgSpace g A
      let W := mgSpace g B
      g = (fun γ ↦ PontryaginDual.dualEvalLp γ) ∧
      IsParsevalDetermining μDual (Measure.count : Measure Γℤ) g ∧
      Orthonormal ℂ (fun γ : Γℤ ↦ lpTopToTwo (g γ)) ∧
      (Submodule.span ℂ (Set.range fun γ : Γℤ ↦ lpTopToTwo (g γ))).topologicalClosure = ⊤ ∧
      IsMultiplicationInvariant (Set.range g) V ∧
      IsMultiplicationInvariant (Set.range g) W ∧
      V ≠ ⊥ ∧
      W ≠ ⊥ ∧
      V ≠ W ∧
      V.infCosineAngle W = 2⁻¹ ∧
      W.infCosineAngle V = 2⁻¹ ∧
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γℤ × Fin 1 ↦ (⟨mgSystem g A p, mgSystem_mem_mgSpace g A p⟩ : V)) 1 1 ∧
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γℤ × Fin 1 ↦ (⟨mgSystem g B p, mgSystem_mem_mgSpace g B p⟩ : W)) 1 1 ∧
      (∀ᵐ α ∂μDual,
        (2⁻¹ : ℝ) ≤ (rangeFunction A α).infCosineAngle (rangeFunction B α) ∧
        (2⁻¹ : ℝ) ≤ (rangeFunction B α).infCosineAngle (rangeFunction A α)) ∧
      ∃ (A' : Fin 1 → Lp HCoset 2 μDual) (hA'W : ∀ p : Γℤ × Fin 1, mgSystem g A' p ∈ W),
        (∀ i : Fin 1, A' i ∈ W) ∧
        mgSpace g A' = W ∧
        (∀ᵐ α ∂μDual, rangeFunction A' α = rangeFunction B α) ∧
        InnerProductSpace.IsRieszBasis ℂ
          (fun p : Γℤ × Fin 1 ↦ (⟨mgSystem g A' p, hA'W p⟩ : W)) 4 4 ∧
        (∀ s s' : Γℤ, ∀ i i' : Fin 1,
          ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
            if i = i' ∧ s = s' then 1 else 0) ∧
        (∀ f ∈ V, HasSum (fun p : Γℤ × Fin 1 ↦ ⟪mgSystem g A' p, f⟫_ℂ • mgSystem g A p) f) ∧
        (∀ h ∈ W, HasSum (fun p : Γℤ × Fin 1 ↦ ⟪mgSystem g A p, h⟫_ℂ • mgSystem g A' p) h) ∧
        (∀ f ∈ V, HasSum (fun s : Γℤ ↦ ∑ i : Fin 1,
          ⟪mgSystem g A' (s, i), f⟫_ℂ • mgSystem g A (s, i)) f) ∧
        (∀ h ∈ W, HasSum (fun s : Γℤ ↦ ∑ i : Fin 1,
          ⟪mgSystem g A (s, i), h⟫_ℂ • mgSystem g A' (s, i)) h) ∧
        (∀ᵐ α ∂μDual,
          InnerProductSpace.IsRieszSequence ℂ (fun i : Fin 1 ↦ (A' i : XDual → HCoset) α) 4 4) ∧
        (∀ᵐ α ∂μDual, ∀ i j : Fin 1,
          ⟪(A i : XDual → HCoset) α, (A' j : XDual → HCoset) α⟫_ℂ =
            if i = j then 1 else 0) ∧
        (∀ᵐ α ∂μDual,
          (∀ u ∈ rangeFunction A α,
            u = ∑ i : Fin 1, ⟪(A' i : XDual → HCoset) α, u⟫_ℂ • (A i : XDual → HCoset) α) ∧
          (∀ v ∈ rangeFunction A' α,
            v = ∑ i : Fin 1, ⟪(A i : XDual → HCoset) α, v⟫_ℂ • (A' i : XDual → HCoset) α)) := by
  classical
  obtain ⟨⟨hfin, hcnt, hdisc, hmsing, hsepH, hsepL⟩,
    g₀, _, _, hg_eq, hg₀, horth₀, hdense₀, _, _, _, _, _⟩ := thm_1_4_local_converse_counterexample
  let g : Γℤ → Lp ℂ ∞ μDual := fun γ ↦ PontryaginDual.dualEvalLp γ
  have hfun : (fun γ : Γℤ ↦ lpTopToTwo (g γ)) = fun γ : Γℤ ↦ lpTopToTwo (g₀ γ) :=
    funext fun γ ↦ congrArg lpTopToTwo (congrFun hg_eq.symm γ)
  have hg : IsParsevalDetermining μDual (Measure.count : Measure Γℤ) g := by
    rw [show g = g₀ from hg_eq.symm]; exact hg₀
  have horth : Orthonormal ℂ (fun γ : Γℤ ↦ lpTopToTwo (g γ)) := by
    rwa [hfun]
  have hdense :
      (Submodule.span ℂ (Set.range fun γ : Γℤ ↦ lpTopToTwo (g γ))).topologicalClosure = ⊤ := by
    rwa [hfun]
  let w : XDual → ℝ := fun _ ↦ 2⁻¹
  have hw_meas : AEStronglyMeasurable w μDual := aestronglyMeasurable_const
  have hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  let A : Fin 1 → Lp HCoset 2 μDual := A_e₀
  let B : Fin 1 → Lp HCoset 2 μDual := B_rot w hw_meas hw_bnd
  let V := mgSpace g A
  let W := mgSpace g B
  have hmiA : IsMultiplicationInvariant (Set.range g) V :=
    isMultiplicationInvariant_mgSpace hg A (Set.range g)
  have hmiB : IsMultiplicationInvariant (Set.range g) W :=
    isMultiplicationInvariant_mgSpace hg B (Set.range g)
  have hbA : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦ (⟨mgSystem g A p, mgSystem_mem_mgSpace g A p⟩ : V)) 1 1 :=
    isRieszBasis_mgSpace_A_e₀
  have hbB : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦ (⟨mgSystem g B p, mgSystem_mem_mgSpace g B p⟩ : W)) 1 1 :=
    isRieszBasis_mgSpace_B_rot w hw_meas hw_bnd
  have horthA : Orthonormal ℂ (mgSystem g A) :=
    orthonormal_mgSystem_of_ae_norm_eq_one A_e₀
      (Eventually.mono coeFn_A_e₀ fun _ h ↦ by rw [h, norm_e₀])
  have horthB : Orthonormal ℂ (mgSystem g B) :=
    orthonormal_mgSystem_of_ae_norm_eq_one B
      (Eventually.mono (coeFn_B_rot w hw_meas hw_bnd) fun α h ↦ by
        rw [h]; exact norm_rotVec (hw_bnd α).1 (hw_bnd α).2)
  have hV_ne : V ≠ ⊥ := fun hbot ↦ by
    have h0 : mgSystem g A (1, 0) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ mgSystem_mem_mgSpace g A (1, 0))
    have h1 := horthA.1 (1, 0)
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hW_ne : W ≠ ⊥ := fun hbot ↦ by
    have h0 : mgSystem g B (1, 0) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ mgSystem_mem_mgSpace g B (1, 0))
    have h1 := horthB.1 (1, 0)
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hsupp_ae : ∀ᵐ α ∂μDual, α ∈ mgSupport A := by
    filter_upwards [rangeFunction_A_e₀_ae] with α hα
    rw [mem_mgSupport_iff, hα]
    intro hbot
    have he0 : e₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self e₀)
    have hnorm0 := norm_e₀
    rw [he0, norm_zero] at hnorm0
    exact zero_ne_one hnorm0
  have hinfAB_ae := infCosineAngle_rangeFunction_A_e₀_B_rot_ae w hw_meas hw_bnd
  have hinfBA_ae := infCosineAngle_rangeFunction_B_rot_A_e₀_ae w hw_meas hw_bnd
  have hgeAB : 2⁻¹ ≤ V.infCosineAngle W := by
    refine (le_infCosineAngle_mgSpace_iff_ae hg A B (by norm_num) (by norm_num)).2 ?_
    filter_upwards [hinfAB_ae] with α hα _
    exact hα.ge
  have hleAB : V.infCosineAngle W ≤ 2⁻¹ := by
    by_contra! hlt
    have hae := (le_infCosineAngle_mgSpace_iff_ae hg A B
      (Submodule.infCosineAngle_nonneg _ _) (Submodule.infCosineAngle_le_one _ _)).1 le_rfl
    obtain ⟨α, hα1, hα2, hα3⟩ := (hae.and (hsupp_ae.and hinfAB_ae)).exists
    have hle := hα1 hα2
    rw [hα3] at hle
    exact (hle.trans_lt hlt).false
  have hVW_eq : V.infCosineAngle W = 2⁻¹ := le_antisymm hleAB hgeAB
  have hgeBA : 2⁻¹ ≤ W.infCosineAngle V := by
    refine (le_infCosineAngle_mgSpace_iff_ae hg B A (by norm_num) (by norm_num)).2 ?_
    filter_upwards [hinfBA_ae] with α hα _
    exact hα.ge
  have hWV_eq : W.infCosineAngle V = 2⁻¹ := by
    have hposAB : 0 < V.infCosineAngle W := hVW_eq ▸ by norm_num
    have hposBA : 0 < W.infCosineAngle V := (by norm_num : (0 : ℝ) < 2⁻¹).trans_le hgeBA
    rw [Submodule.infCosineAngle_comm_of_pos _ _ hposBA hposAB, hVW_eq]
  have hVW_ne : V ≠ W := fun heq ↦ by
    have h1 := hVW_eq
    rw [heq, Submodule.infCosineAngle_self] at h1
    norm_num at h1
  have h_unif : ∀ᵐ α ∂μDual,
      (2⁻¹ : ℝ) ≤ (rangeFunction A α).infCosineAngle (rangeFunction B α) ∧
      (2⁻¹ : ℝ) ≤ (rangeFunction B α).infCosineAngle (rangeFunction A α) := by
    filter_upwards [hinfAB_ae, hinfBA_ae] with α h1 h2
    exact ⟨h1.ge, h2.ge⟩
  let A' : Fin 1 → Lp HCoset 2 μDual := fun _ ↦ (2 : ℂ) • B 0
  have hA'_eq : ∀ p : Γℤ × Fin 1, mgSystem g A' p = (2 : ℂ) • mgSystem g B p :=
    fun ⟨γ, i⟩ ↦ by
      fin_cases i
      rw [mgSystem_apply, mgSystem_apply]
      exact map_smul (Lp.multiplicationOperator (E := HCoset) (g γ)) (2 : ℂ) (B 0)
  have hA'W : ∀ p : Γℤ × Fin 1, mgSystem g A' p ∈ W := fun p ↦
    hA'_eq p ▸ Submodule.smul_mem W (2 : ℂ) (mgSystem_mem_mgSpace g B p)
  have hA'_mem : ∀ i : Fin 1, A' i ∈ W := fun i ↦ by
    rw [Fin.eq_zero i]
    exact Submodule.smul_mem W (2 : ℂ) (generator_mem_mgSpace hg B 0)
  have hbA' : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γℤ × Fin 1 ↦ (⟨mgSystem g A' p, hA'W p⟩ : W)) 4 4 := by
    refine InnerProductSpace.isRieszBasis_iff.mpr
      ⟨InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨by norm_num, le_rfl, fun s c ↦ ?_⟩, ?_⟩
    · have hsum_eq :
          ((∑ p ∈ s, c p • (⟨mgSystem g A' p, hA'W p⟩ : W) : W) : Lp HCoset 2 μDual) =
            (2 : ℂ) • ∑ p ∈ s, c p • mgSystem g B p := by
        rw [Submodule.coe_sum]
        simp_rw [Submodule.coe_smul_of_tower, hA'_eq, Finset.smul_sum, smul_smul, mul_comm]
      have hnorm : ‖∑ p ∈ s, c p • (⟨mgSystem g A' p, hA'W p⟩ : W)‖ ^ 2 =
          4 * ∑ p ∈ s, ‖c p‖ ^ 2 := by
        rw [← Submodule.norm_coe, hsum_eq, norm_smul, mul_pow]
        have hpyth : ‖∑ p ∈ s, c p • mgSystem g B p‖ ^ 2 = ∑ p ∈ s, ‖c p‖ ^ 2 := by
          simpa [LinearIsometry.toSpanSingleton_apply] using
            horthB.orthogonalFamily.norm_sum c s
        rw [hpyth]
        norm_num
      exact ⟨hnorm.ge, hnorm.le⟩
    · obtain ⟨_, hdenseB⟩ := InnerProductSpace.isRieszBasis_iff.1 hbB
      have hspan_eq :
          Submodule.span ℂ
              (Set.range fun p : Γℤ × Fin 1 ↦ (⟨mgSystem g A' p, hA'W p⟩ : W)) =
            Submodule.span ℂ
              (Set.range fun p : Γℤ × Fin 1 ↦
                (⟨mgSystem g B p, mgSystem_mem_mgSpace g B p⟩ : W)) := by
        refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
        · rintro _ ⟨p, rfl⟩
          dsimp only
          rw [show (⟨mgSystem g A' p, hA'W p⟩ : W) =
              (2 : ℂ) • (⟨mgSystem g B p, mgSystem_mem_mgSpace g B p⟩ : W) from
            Subtype.ext (hA'_eq p)]
          exact Submodule.smul_mem _ (2 : ℂ) (Submodule.subset_span ⟨p, rfl⟩)
        · rintro _ ⟨p, rfl⟩
          dsimp only
          rw [show (⟨mgSystem g B p, mgSystem_mem_mgSpace g B p⟩ : W) =
              (2⁻¹ : ℂ) • (⟨mgSystem g A' p, hA'W p⟩ : W) from Subtype.ext (by
                simp only [Submodule.coe_smul_of_tower, hA'_eq p, smul_smul]; norm_num)]
          exact Submodule.smul_mem _ (2⁻¹ : ℂ) (Submodule.subset_span ⟨p, rfl⟩)
      rwa [hspan_eq]
  have hW_eq : mgSpace g A' = W := (eq_mgSpace_of_isRieszBasis hmiB.isClosed hA'W hbA').symm
  have hae_range : ∀ᵐ α ∂μDual, rangeFunction A' α = rangeFunction B α := by
    filter_upwards [Lp.coeFn_smul (2 : ℂ) (B 0)] with α hα
    rw [rangeFunction_def, rangeFunction_def]
    have hsm : (A' 0 : XDual → HCoset) α = (2 : ℂ) • (B 0 : XDual → HCoset) α := hα
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      rw [Fin.eq_zero i]
      dsimp only
      rw [hsm]
      exact Submodule.smul_mem _ (2 : ℂ) (Submodule.subset_span ⟨0, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      rw [Fin.eq_zero i]
      dsimp only
      rw [show (B 0 : XDual → HCoset) α =
          (2⁻¹ : ℂ) • (A' 0 : XDual → HCoset) α by rw [hsm, smul_smul]; norm_num]
      exact Submodule.smul_mem _ (2⁻¹ : ℂ) (Submodule.subset_span ⟨0, rfl⟩)
  have hbio : ∀ s s' : Γℤ, ∀ i i' : Fin 1,
      ⟪mgSystem g A (s, i), mgSystem g A' (s', i')⟫_ℂ =
        if i = i' ∧ s = s' then 1 else 0 := fun s s' i i' ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : i' = 0 := Subsingleton.elim i' 0
    rw [hA'_eq (s', 0), inner_smul_right, L2.inner_def]
    have hae : (fun α : XDual ↦
        ⟪(mgSystem g A (s, 0) : XDual → HCoset) α,
         (mgSystem g B (s', 0) : XDual → HCoset) α⟫_ℂ) =ᵐ[μDual] fun α : XDual ↦
        (2⁻¹ : ℂ) *
          ⟪(ContinuousMap.toLp 2 μDual ℂ (PontryaginDual.dualEvalChar s) : XDual → ℂ) α,
           (ContinuousMap.toLp 2 μDual ℂ
             (PontryaginDual.dualEvalChar s') : XDual → ℂ) α⟫_ℂ := by
      filter_upwards [mgSystem_ae g A (s, 0), mgSystem_ae g B (s', 0),
        coeFn_A_e₀, coeFn_B_rot w hw_meas hw_bnd,
        PontryaginDual.coeFn_dualEvalLp (μ := μDual) s,
        PontryaginDual.coeFn_dualEvalLp (μ := μDual) s',
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μDual (PontryaginDual.dualEvalChar s),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μDual
          (PontryaginDual.dualEvalChar s')] with α hm1 hm2 hA0 hB0 hd1 hd2 ht1 ht2
      rw [hm1, hm2, hA0, hB0, hd1, hd2, ht1, ht2, inner_smul_left, inner_smul_right,
        inner_e₀_rotVec]
      simp only [w, RCLike.inner_apply]
      push_cast
      ring
    rw [integral_congr_ae hae, integral_const_mul, ← L2.inner_def,
      orthonormal_iff_ite.mp (PontryaginDual.orthonormal_dualEvalChar_toLp (Γ := Γℤ)) s s']
    by_cases hss : s = s' <;> simp [hss]
  obtain ⟨_, hrepV, hrepW⟩ :=
    thm_1_4_global_forward (mgSystem_mem_mgSpace g A) hbA hA'W hbA' hbio
  have hrepV_it : ∀ f ∈ V, HasSum (fun s : Γℤ ↦ ∑ i : Fin 1,
      ⟪mgSystem g A' (s, i), f⟫_ℂ • mgSystem g A (s, i)) f := fun f hf ↦
    (hrepV f hf).prod_fiberwise fun _ ↦ hasSum_fintype _
  have hrepW_it : ∀ h ∈ W, HasSum (fun s : Γℤ ↦ ∑ i : Fin 1,
      ⟪mgSystem g A (s, i), h⟫_ℂ • mgSystem g A' (s, i)) h := fun h hh ↦
    (hrepW h hh).prod_fiberwise fun _ ↦ hasSum_fintype _
  have hrA' : InnerProductSpace.IsRieszSequence ℂ (mgSystem g A') 4 4 := by
    obtain ⟨hr, _⟩ := InnerProductSpace.isRieszBasis_iff.1 hbA'
    obtain ⟨hA₀', hAB₀', hc⟩ := InnerProductSpace.isRieszSequence_iff.1 hr
    refine InnerProductSpace.isRieszSequence_iff.2 ⟨hA₀', hAB₀', fun c ↦ ?_⟩
    have hcoe : ((∑ p ∈ c.support, c p • (⟨mgSystem g A' p, hA'W p⟩ : W) : W) :
        Lp HCoset 2 μDual) = ∑ p ∈ c.support, c p • mgSystem g A' p := by
      rw [← Submodule.coe_subtype, map_sum]; rfl
    have hnorm : ‖∑ p ∈ c.support, c p • (⟨mgSystem g A' p, hA'W p⟩ : W)‖ =
        ‖∑ p ∈ c.support, c p • mgSystem g A' p‖ := by
      rw [← Submodule.norm_coe, hcoe]
    simpa only [hnorm] using hc c
  have hae_riesz := isRieszSequence_ae_of_isRieszSequence_mgSystem hg horth hrA'
  have hae_bio := biorthogonal_ae_of_mgSystem hg horth hbio
  have hae_rep := (thm_1_4_local_forward A A' hae_bio).2
  exact ⟨⟨hfin, inferInstance, hcnt, hdisc, hmsing, hsepH, hsepL⟩,
    g, A, B, rfl, hg, horth, hdense, hmiA, hmiB, hV_ne, hW_ne, hVW_ne, hVW_eq, hWV_eq, hbA, hbB,
    h_unif, A', hA'W, hA'_mem, hW_eq, hae_range, hbA', hbio, hrepV, hrepW, hrepV_it, hrepW_it,
    hae_riesz, hae_bio, hae_rep⟩

end Papers.arxiv_2301_07448
