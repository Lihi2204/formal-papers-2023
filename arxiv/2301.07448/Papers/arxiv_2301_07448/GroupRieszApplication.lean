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

public import Papers.arxiv_2301_07448.GroupZakBridges

/-!
# Biorthogonal Translation-Generated Riesz Bases (Theorem 4.2)

Formalization of the unnumbered biorthogonal `Γ`-TG Riesz-basis theorem (Theorem 4.2, lines
996–1027 of `main.tex`) of S. Sarkar and N. K. Shukla, *A
characterization of MG Dual frames using infimum cosine angle* (`arXiv:2301.07448v1`).

## Main declarations

* `Papers.«arxiv-2301.07448».thm_4_2_global_forward`,
  `Papers.«arxiv-2301.07448».thm_4_2_global`, `Papers.«arxiv-2301.07448».thm_4_2_global_iff`:
  global equivalence between mutual positivity of infimum cosine angles and biorthogonal `Γ`-TG
  Riesz bases, together with product-indexed and iterated unconditional reproducing formulas.
* `Papers.«arxiv-2301.07448».thm_4_2_global_to_local`,
  `Papers.«arxiv-2301.07448».thm_4_2_local_forward`,
  `Papers.«arxiv-2301.07448».thm_4_2_local_converse_uniform`: Zak-fiberwise localization, local
  forward reproducing implication, and the repaired local converse under uniform a.e. positivity of
  the Zak range-function infimum cosine angles.

## Source correspondence & formalization notes

* `main.tex` (`arXiv:2301.07448v1`), Section 4
  (`\label{Application}`, lines 996–1027).
* Repairs the typographical index `L_{\gamma'} f_i` (`main.tex:1011`) to `L_\gamma f_i` in the
  global reproducing formula (`thm_4_2_global`), and repairs the unrestricted pointwise local
  converse failure in Part (ii) under uniform a.e. positivity (`thm_4_2_local_converse_uniform`).
  Verified under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal lp

section Theorem42

private lemma reproducing_of_biorthogonal_rieszBasis {G J : Type*} [DecidableEq J]
    [MeasurableSpace G] {μG : Measure G} {V W : Submodule ℂ (Lp ℂ 2 μG)}
    [CompleteSpace V] [CompleteSpace W] {v w : J → Lp ℂ 2 μG} {A₀ B₀ A₀' B₀' : ℝ}
    (hvV : ∀ p : J, v p ∈ V)
    (hbv : InnerProductSpace.IsRieszBasis ℂ (fun p : J ↦ (⟨v p, hvV p⟩ : V)) A₀ B₀)
    (hwW : ∀ p : J, w p ∈ W)
    (hbw : InnerProductSpace.IsRieszBasis ℂ (fun p : J ↦ (⟨w p, hwW p⟩ : W)) A₀' B₀')
    (hbio : ∀ p q : J, ⟪v p, w q⟫_ℂ = if p = q then 1 else 0) :
    (∀ f ∈ V, HasSum (fun p : J ↦ ⟪w p, f⟫_ℂ • v p) f) ∧
      (∀ h ∈ W, HasSum (fun p : J ↦ ⟪v p, h⟫_ℂ • w p) h) := by
  have hdualV : (fun p : J ↦ V.orthogonalProjectionOnto (w p)) =
      hbv.isHilbertFrame.dualFamily := by
    refine hbv.eq_dualFamily_of_biorthogonal fun p q ↦ ?_
    rw [Submodule.coe_inner, V.coe_orthogonalProjectionOnto_apply,
      V.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (hvV q),
      ← inner_conj_symm, hbio q p]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  have hdualW : (fun p : J ↦ W.orthogonalProjectionOnto (v p)) =
      hbw.isHilbertFrame.dualFamily := by
    refine hbw.eq_dualFamily_of_biorthogonal fun p q ↦ ?_
    rw [Submodule.coe_inner, W.coe_orthogonalProjectionOnto_apply,
      W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (hwW q),
      hbio p q]
  refine ⟨fun f hf ↦ ?_, fun h hh ↦ ?_⟩
  · have hs := V.subtypeL.hasSum (hbv.isHilbertFrame.hasSum_dualFamily_inner ⟨f, hf⟩)
    refine hs.congr_fun fun p ↦ ?_
    have hcoeff : ⟪hbv.isHilbertFrame.dualFamily p, (⟨f, hf⟩ : V)⟫_ℂ = ⟪w p, f⟫_ℂ := by
      rw [← hdualV, Submodule.coe_inner, V.coe_orthogonalProjectionOnto_apply,
        V.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hf]
    rw [hcoeff]; rfl
  · have hs := W.subtypeL.hasSum (hbw.isHilbertFrame.hasSum_dualFamily_inner ⟨h, hh⟩)
    refine hs.congr_fun fun p ↦ ?_
    have hcoeff : ⟪hbw.isHilbertFrame.dualFamily p, (⟨h, hh⟩ : W)⟫_ℂ = ⟪v p, h⟫_ℂ := by
      rw [← hdualW, Submodule.coe_inner, W.coe_orthogonalProjectionOnto_apply,
        W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hh]
    rw [hcoeff]; rfl

private lemma infCosineAngle_pos_of_biorthogonal_rieszBases {E J : Type*} [DecidableEq J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V W : Submodule ℂ E}
    [CompleteSpace V] [CompleteSpace W] {v w : J → E} {A₀ B₀ A₀' B₀' : ℝ}
    (hvV : ∀ p : J, v p ∈ V)
    (hbv : InnerProductSpace.IsRieszBasis ℂ (fun p : J ↦ (⟨v p, hvV p⟩ : V)) A₀ B₀)
    (hwW : ∀ p : J, w p ∈ W)
    (hbw : InnerProductSpace.IsRieszBasis ℂ (fun p : J ↦ (⟨w p, hwW p⟩ : W)) A₀' B₀')
    (hbio : ∀ p q : J, ⟪v p, w q⟫_ℂ = if p = q then 1 else 0) :
    0 < W.infCosineAngle V := by
  by_cases hWbot : W = ⊥
  · simp [hWbot]
  have hB₀ : 0 < B₀ := by
    obtain ⟨hr, _⟩ := InnerProductSpace.isRieszBasis_iff.1 hbv
    obtain ⟨h1, h2, _⟩ := InnerProductSpace.isRieszSequence_iff.1 hr
    exact h1.trans_le h2
  have hB₀' : 0 < B₀' := by
    obtain ⟨hr, _⟩ := InnerProductSpace.isRieszBasis_iff.1 hbw
    obtain ⟨h1, h2, _⟩ := InnerProductSpace.isRieszSequence_iff.1 hr
    exact h1.trans_le h2
  let T_w := hbw.isHilbertFrame.isBesselFamily.synthesisCLM
  let T_v := hbv.isHilbertFrame.isBesselFamily.analysisCLM
  let L : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2 :=
    T_v.comp (V.orthogonalProjectionOnto.comp (W.subtypeL.comp T_w))
  have hL_single : ∀ (p : J) (c : ℂ), L (lp.single 2 p c) = lp.single 2 p c := fun p c ↦ by
    refine lp.ext (funext fun q ↦ ?_)
    dsimp only [L, ContinuousLinearMap.comp_apply]
    rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply, Submodule.coe_inner,
      V.coe_orthogonalProjectionOnto_apply, ← V.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (hvV q)]
    have hTw : ((W.subtypeL (T_w (lp.single 2 p c))) : E) = c • w p := by
      change ((T_w (lp.single 2 p c) : W) : E) = _
      rw [InnerProductSpace.IsBesselFamily.synthesisCLM_single]; rfl
    rw [hTw, inner_smul_right, hbio q p, lp.single_apply, Pi.single_apply]
    by_cases hqp : q = p <;> simp [hqp]
  have hL_id : ∀ c : lp (fun _ : J ↦ ℂ) 2, L c = c := fun c ↦ by
    have hs := L.hasSum (lp.hasSum_single (E := fun _ : J ↦ ℂ) (p := 2) (by norm_num) c)
    have hsingle : (fun p : J ↦ L (lp.single 2 p (c p))) =
        fun p : J ↦ lp.single 2 p (c p) := funext fun p ↦ hL_single p (c p)
    rw [hsingle] at hs
    exact hs.unique (lp.hasSum_single (E := fun _ : J ↦ ℂ) (p := 2) (by norm_num) c)
  have hc_pos : 0 < (√(B₀ * B₀'))⁻¹ := by positivity
  refine hc_pos.trans_le ((Submodule.le_infCosineAngle_iff W V hWbot).2 fun x hxW ↦ ?_)
  let c := hbw.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM ⟨x, hxW⟩
  have hTw_c : T_w c = ⟨x, hxW⟩ :=
    hbw.isHilbertFrame.synthesisCLM_dualFamily_analysisCLM ⟨x, hxW⟩
  have hc_eq : c = T_v (V.orthogonalProjectionOnto x) := by
    have h1 := hL_id c
    dsimp [L] at h1
    rw [hTw_c] at h1
    exact h1.symm
  have hx_sq : ‖x‖ ^ 2 ≤ B₀' * ‖c‖ ^ 2 := by
    have hx1 : ‖x‖ = ‖T_w c‖ := by rw [hTw_c]; rfl
    have hx2 : ‖T_w c‖ ≤ √B₀' * ‖c‖ :=
      (T_w.le_opNorm c).trans
        (mul_le_mul_of_nonneg_right hbw.isHilbertFrame.isBesselFamily.norm_synthesisCLM_le
          (norm_nonneg c))
    calc ‖x‖ ^ 2 = ‖T_w c‖ ^ 2 := by rw [hx1]
      _ ≤ (√B₀' * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx2 2
      _ = B₀' * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB₀'.le]
  have hc_sq : ‖c‖ ^ 2 ≤ B₀ * ‖V.starProjection x‖ ^ 2 := by
    have hc1 : ‖c‖ ≤ √B₀ * ‖V.starProjection x‖ := by
      rw [hc_eq]
      have hle := (T_v.le_opNorm (V.orthogonalProjectionOnto x)).trans
        (mul_le_mul_of_nonneg_right hbv.isHilbertFrame.isBesselFamily.norm_analysisCLM_le
          (norm_nonneg _))
      have hnorm : ‖V.orthogonalProjectionOnto x‖ = ‖V.starProjection x‖ := by
        rw [← Submodule.norm_coe, V.coe_orthogonalProjectionOnto_apply]
      rwa [hnorm] at hle
    calc ‖c‖ ^ 2 ≤ (√B₀ * ‖V.starProjection x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc1 2
      _ = B₀ * ‖V.starProjection x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB₀.le]
  have hsq : ((√(B₀ * B₀'))⁻¹ * ‖x‖) ^ 2 ≤ ‖V.starProjection x‖ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (mul_pos hB₀ hB₀').le]
    rw [inv_mul_le_iff₀ (mul_pos hB₀ hB₀')]
    calc ‖x‖ ^ 2 ≤ B₀' * ‖c‖ ^ 2 := hx_sq
      _ ≤ B₀' * (B₀ * ‖V.starProjection x‖ ^ 2) := mul_le_mul_of_nonneg_left hc_sq hB₀'.le
      _ = B₀ * B₀' * ‖V.starProjection x‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Global forward implication for biorthogonal `Γ`-TG Riesz bases: if `ℰ^Γ(A)` and `ℰ^Γ(A')`
are biorthogonal Riesz bases for `V` and `W`, then `R(V, W) > 0` and `R(W, V) > 0`, and both
the product-indexed and iterated `Γ`-TG reproducing formulas hold unconditionally. -/
theorem thm_4_2_global_forward {Γ : Subgroup G} [DecidableEq Γ] {μG : Measure G}
    [μG.IsMulLeftInvariant] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : Submodule ℂ (Lp ℂ 2 μG)} [CompleteSpace V] [CompleteSpace W]
    {A A' : ι → Lp ℂ 2 μG} {A₀ B₀ A₀' B₀' : ℝ}
    (hAV : ∀ p : Γ × ι, tgSystem Γ μG A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A p, hAV p⟩ : V))
      A₀ B₀)
    (hA'W : ∀ p : Γ × ι, tgSystem Γ μG A' p ∈ W)
    (hbA' : InnerProductSpace.IsRieszBasis ℂ (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W))
      A₀' B₀')
    (hbio : ∀ γ γ' : Γ, ∀ i i' : ι, ⟪tgSystem Γ μG A (γ, i), tgSystem Γ μG A' (γ', i')⟫_ℂ =
      if i = i' ∧ γ = γ' then 1 else 0) :
    (0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) ∧
      (∀ f ∈ V, HasSum (fun p : Γ × ι ↦ ⟪tgSystem Γ μG A' p, f⟫_ℂ • tgSystem Γ μG A p) f) ∧
      (∀ h ∈ W, HasSum (fun p : Γ × ι ↦ ⟪tgSystem Γ μG A p, h⟫_ℂ • tgSystem Γ μG A' p) h) ∧
      (∀ f ∈ V, HasSum (fun γ : Γ ↦ ∑ i : ι,
        ⟪tgSystem Γ μG A' (γ, i), f⟫_ℂ • tgSystem Γ μG A (γ, i)) f) ∧
      (∀ h ∈ W, HasSum (fun γ : Γ ↦ ∑ i : ι,
        ⟪tgSystem Γ μG A (γ, i), h⟫_ℂ • tgSystem Γ μG A' (γ, i)) h) := by
  have hbio_prod : ∀ p q : Γ × ι, ⟪tgSystem Γ μG A p, tgSystem Γ μG A' q⟫_ℂ =
      if p = q then 1 else 0 := fun ⟨γ, i⟩ ⟨γ', i'⟩ ↦ by
    rw [hbio γ γ' i i']
    by_cases h : (γ, i) = (γ', i')
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      simp
    · have h' : ¬ (i = i' ∧ γ = γ') := fun ⟨hi, hγ⟩ ↦ h (Prod.ext hγ hi)
      simp [h, h']
  have hbio_prod' : ∀ p q : Γ × ι, ⟪tgSystem Γ μG A' p, tgSystem Γ μG A q⟫_ℂ =
      if p = q then 1 else 0 := fun p q ↦ by
    rw [← inner_conj_symm, hbio_prod q p]
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h]
  have hWV := infCosineAngle_pos_of_biorthogonal_rieszBases hAV hbA hA'W hbA' hbio_prod
  have hVW := infCosineAngle_pos_of_biorthogonal_rieszBases hA'W hbA' hAV hbA hbio_prod'
  have hrep := reproducing_of_biorthogonal_rieszBasis hAV hbA hA'W hbA' hbio_prod
  exact ⟨⟨hVW, hWV⟩, hrep.1, hrep.2,
    fun f hf ↦ hasSum_iterated_of_prod
      (g := fun p : Γ × ι ↦ ⟪tgSystem Γ μG A' p, f⟫_ℂ • tgSystem Γ μG A p) (hrep.1 f hf),
    fun h hh ↦ hasSum_iterated_of_prod
      (g := fun p : Γ × ι ↦ ⟪tgSystem Γ μG A p, h⟫_ℂ • tgSystem Γ μG A' p) (hrep.2 h hh)⟩

variable [SecondCountableTopology G]

/-- Global setup of the biorthogonal `Γ`-TG Riesz-basis characterization: for `Γ`-TI subspaces
`V, W` with `ℰ^Γ(A)` a Riesz basis for `V`, `R(V, W) > 0` and `R(W, V) > 0` iff there exists
`A'` such that `ℰ^Γ(A')` is a biorthogonal Riesz basis for `W`, in which case both product and
iterated `Γ`-TG reproducing formulas hold unconditionally. -/
theorem thm_4_2_global {Γ : Subgroup G} [DiscreteTopology Γ] [IsMulCommutative Γ] [DecidableEq Γ]
    {μG : Measure G} [SigmaFinite μG] [μG.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : Submodule ℂ (Lp ℂ 2 μG)} [CompleteSpace V] [CompleteSpace W]
    (hV_ti : IsTranslationInvariant Γ μG V) (hW_ti : IsTranslationInvariant Γ μG W)
    {A : ι → Lp ℂ 2 μG} {A₀ B₀ : ℝ}
    (hAV : ∀ p : Γ × ι, tgSystem Γ μG A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A p, hAV p⟩ : V))
      A₀ B₀) :
    ((∃ (A' : ι → Lp ℂ 2 μG) (A₀' B₀' : ℝ) (hA'W : ∀ p : Γ × ι, tgSystem Γ μG A' p ∈ W),
        InnerProductSpace.IsRieszBasis ℂ (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W))
          A₀' B₀' ∧
        (∀ γ γ' : Γ, ∀ i i' : ι, ⟪tgSystem Γ μG A (γ, i), tgSystem Γ μG A' (γ', i')⟫_ℂ =
          if i = i' ∧ γ = γ' then 1 else 0)) →
        0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) ∧
      ((0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) →
        ∃ (A' : ι → Lp ℂ 2 μG) (A₀' B₀' : ℝ) (hA'W : ∀ p : Γ × ι, tgSystem Γ μG A' p ∈ W),
          InnerProductSpace.IsRieszBasis ℂ (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W))
            A₀' B₀' ∧
          (∀ γ γ' : Γ, ∀ i i' : ι, ⟪tgSystem Γ μG A (γ, i), tgSystem Γ μG A' (γ', i')⟫_ℂ =
            if i = i' ∧ γ = γ' then 1 else 0) ∧
          (∀ f ∈ V, HasSum (fun p : Γ × ι ↦ ⟪tgSystem Γ μG A' p, f⟫_ℂ • tgSystem Γ μG A p) f) ∧
          (∀ h ∈ W, HasSum (fun p : Γ × ι ↦ ⟪tgSystem Γ μG A p, h⟫_ℂ • tgSystem Γ μG A' p) h) ∧
          (∀ f ∈ V, HasSum (fun γ : Γ ↦ ∑ i : ι,
            ⟪tgSystem Γ μG A' (γ, i), f⟫_ℂ • tgSystem Γ μG A (γ, i)) f) ∧
          (∀ h ∈ W, HasSum (fun γ : Γ ↦ ∑ i : ι,
            ⟪tgSystem Γ μG A (γ, i), h⟫_ℂ • tgSystem Γ μG A' (γ, i)) h)) := by
  refine ⟨fun ⟨A', A₀', B₀', hA'W, hbA', hbio⟩ ↦
      (thm_4_2_global_forward hAV hbA hA'W hbA' hbio).1,
    fun hpos ↦ ?_⟩
  let _ : MeasurableSpace (PontryaginDual Γ) := borel (PontryaginDual Γ)
  have _ : BorelSpace (PontryaginDual Γ) := ⟨rfl⟩
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  have _ : Countable Γ := countable_discrete_subgroup Γ
  let Z := groupZakTransform Γ μG
  let gΓ : Γ → Lp ℂ ∞ (TauCeti.haarProb (PontryaginDual Γ)) :=
    fun γ ↦ PontryaginDual.dualEvalLp γ
  let V' := V.map Z.toLinearMap
  let W' := W.map Z.toLinearMap
  have hV'_mi : IsMultiplicationInvariant (Set.range gΓ) V' :=
    (isTranslationInvariant_iff_isMultiplicationInvariant_map Γ μG V).1 hV_ti
  have hW'_mi : IsMultiplicationInvariant (Set.range gΓ) W' :=
    (isTranslationInvariant_iff_isMultiplicationInvariant_map Γ μG W).1 hW_ti
  have _ : CompleteSpace V' := hV'_mi.isClosed.completeSpace_coe
  have _ : CompleteSpace W' := hW'_mi.isClosed.completeSpace_coe
  have hAV' : ∀ p : Γ × ι, mgSystem gΓ (fun i ↦ Z (A i)) p ∈ V' := fun p ↦ by
    rw [← groupZakTransform_tgSystem Γ μG A p]
    exact Submodule.mem_map_of_mem (hAV p)
  have hbA' : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γ × ι ↦ (⟨mgSystem gΓ (fun i ↦ Z (A i)) p, hAV' p⟩ : V')) A₀ B₀ :=
    isRieszBasis_tgSpace_map_groupZakTransform Γ μG hAV hbA hAV'
  have hpos' : 0 < V'.infCosineAngle W' ∧ 0 < W'.infCosineAngle V' := by
    rw [infCosineAngle_map_groupZakTransform Γ μG V W,
      infCosineAngle_map_groupZakTransform Γ μG W V]
    exact hpos
  obtain ⟨F', A₀', B₀', hF'W', hbF', hbio', _, _⟩ :=
    (thm_1_4_global isParsevalDetermining_dualEvalLp hW'_mi hAV' hbA').2 hpos'
  let A' : ι → Lp ℂ 2 μG := fun i ↦ Z.symm (F' i)
  have hZA' : (fun i ↦ Z (A' i)) = F' := funext fun i ↦ Z.apply_symm_apply (F' i)
  let eW := submoduleMapEquiv Z W
  have hA'W : ∀ p : Γ × ι, tgSystem Γ μG A' p ∈ W := fun p ↦ by
    have hmem : Z (tgSystem Γ μG A' p) ∈ W' := by
      rw [groupZakTransform_tgSystem, hZA']
      exact hF'W' p
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hmem
    exact Z.injective hwz ▸ hw
  have hsubF' : (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W)) =
      fun p : Γ × ι ↦ eW.symm ⟨mgSystem gΓ F' p, hF'W' p⟩ := funext fun p ↦ by
    apply Subtype.ext
    apply Z.injective
    change Z (tgSystem Γ μG A' p) = Z (eW.symm ⟨mgSystem gΓ F' p, hF'W' p⟩)
    rw [coe_submoduleMapEquiv_symm, Z.apply_symm_apply, groupZakTransform_tgSystem]
    exact congrArg (mgSystem gΓ · p) hZA'
  have hbA_dual : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W)) A₀' B₀' := by
    rw [hsubF']
    exact (InnerProductSpace.isRieszBasis_map_linearIsometryEquiv_iff eW.symm).2 hbF'
  have hbio : ∀ γ γ' : Γ, ∀ i i' : ι, ⟪tgSystem Γ μG A (γ, i), tgSystem Γ μG A' (γ', i')⟫_ℂ =
      if i = i' ∧ γ = γ' then 1 else 0 := fun γ γ' i i' ↦ by
    rw [← Z.inner_map_map, groupZakTransform_tgSystem, groupZakTransform_tgSystem, hZA']
    exact hbio' γ γ' i i'
  obtain ⟨_, hrepV, hrepW, hrepV_it, hrepW_it⟩ :=
    thm_4_2_global_forward hAV hbA hA'W hbA_dual hbio
  exact ⟨A', A₀', B₀', hA'W, hbA_dual, hbio, hrepV, hrepW, hrepV_it, hrepW_it⟩

/-- Global characterization of mutual positivity of infimum cosine angles in terms of
biorthogonal `Γ`-TG Riesz bases, together with the reproducing formulas for every biorthogonal
`Γ`-TG Riesz basis `A'`. -/
theorem thm_4_2_global_iff {Γ : Subgroup G} [DiscreteTopology Γ] [IsMulCommutative Γ]
    [DecidableEq Γ] {μG : Measure G} [SigmaFinite μG] [μG.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : Submodule ℂ (Lp ℂ 2 μG)} [CompleteSpace V] [CompleteSpace W]
    (hV_ti : IsTranslationInvariant Γ μG V) (hW_ti : IsTranslationInvariant Γ μG W)
    {A : ι → Lp ℂ 2 μG} {A₀ B₀ : ℝ}
    (hAV : ∀ p : Γ × ι, tgSystem Γ μG A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A p, hAV p⟩ : V))
      A₀ B₀) :
    ((0 < V.infCosineAngle W ∧ 0 < W.infCosineAngle V) ↔
      ∃ (A' : ι → Lp ℂ 2 μG) (A₀' B₀' : ℝ) (hA'W : ∀ p : Γ × ι, tgSystem Γ μG A' p ∈ W),
        InnerProductSpace.IsRieszBasis ℂ (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W))
          A₀' B₀' ∧
        (∀ γ γ' : Γ, ∀ i i' : ι, ⟪tgSystem Γ μG A (γ, i), tgSystem Γ μG A' (γ', i')⟫_ℂ =
          if i = i' ∧ γ = γ' then 1 else 0)) ∧
      ∀ (A' : ι → Lp ℂ 2 μG) (A₀' B₀' : ℝ) (hA'W : ∀ p : Γ × ι, tgSystem Γ μG A' p ∈ W),
        InnerProductSpace.IsRieszBasis ℂ (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A' p, hA'W p⟩ : W))
          A₀' B₀' →
        (∀ γ γ' : Γ, ∀ i i' : ι, ⟪tgSystem Γ μG A (γ, i), tgSystem Γ μG A' (γ', i')⟫_ℂ =
          if i = i' ∧ γ = γ' then 1 else 0) →
        (∀ f ∈ V, HasSum (fun p : Γ × ι ↦ ⟪tgSystem Γ μG A' p, f⟫_ℂ • tgSystem Γ μG A p) f) ∧
          (∀ h ∈ W, HasSum (fun p : Γ × ι ↦ ⟪tgSystem Γ μG A p, h⟫_ℂ • tgSystem Γ μG A' p) h) ∧
          (∀ f ∈ V, HasSum (fun γ : Γ ↦ ∑ i : ι,
            ⟪tgSystem Γ μG A' (γ, i), f⟫_ℂ • tgSystem Γ μG A (γ, i)) f) ∧
          (∀ h ∈ W, HasSum (fun γ : Γ ↦ ∑ i : ι,
            ⟪tgSystem Γ μG A (γ, i), h⟫_ℂ • tgSystem Γ μG A' (γ, i)) h) := by
  have hmain := thm_4_2_global hV_ti hW_ti hAV hbA
  refine ⟨⟨fun hpos ↦ ?_, hmain.1⟩, fun A' A₀' B₀' hA'W hbA' hbio ↦ ?_⟩
  · obtain ⟨A', A₀', B₀', hA'W, hbA', hbio, _, _, _, _⟩ := hmain.2 hpos
    exact ⟨A', A₀', B₀', hA'W, hbA', hbio⟩
  · exact (thm_4_2_global_forward hAV hbA hA'W hbA' hbio).2

/-- Global-to-local localization for biorthogonal `Γ`-TG Riesz sequences: if `ℰ^Γ(A)` and
`ℰ^Γ(A')` are globally biorthogonal Riesz sequences in `Lp ℂ 2 μG`, then their Zak transforms
form a.e. pointwise Riesz sequences in `Lp ℂ 2 (rightCosetMeasure Γ μG)` and are a.e.
pointwise biorthogonal. -/
theorem thm_4_2_global_to_local {Γ : Subgroup G} [DiscreteTopology Γ] [IsMulCommutative Γ]
    [DecidableEq Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μG : Measure G} [SigmaFinite μG] [μG.IsMulLeftInvariant]
    {ι : Type*} [Finite ι] [DecidableEq ι]
    {A A' : ι → Lp ℂ 2 μG} {A₀ B₀ A₀' B₀' : ℝ}
    (hrA : InnerProductSpace.IsRieszSequence ℂ (tgSystem Γ μG A) A₀ B₀)
    (hrA' : InnerProductSpace.IsRieszSequence ℂ (tgSystem Γ μG A') A₀' B₀')
    (hbio : ∀ γ γ' : Γ, ∀ i j : ι, ⟪tgSystem Γ μG A (γ, i), tgSystem Γ μG A' (γ', j)⟫_ℂ =
      if i = j ∧ γ = γ' then 1 else 0) :
    ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
      InnerProductSpace.IsRieszSequence ℂ
        (fun i : ι ↦ (groupZakTransform Γ μG (A i) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) A₀ B₀ ∧
      InnerProductSpace.IsRieszSequence ℂ
        (fun i : ι ↦ (groupZakTransform Γ μG (A' i) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) A₀' B₀' ∧
      (∀ i j : ι,
        ⟪(groupZakTransform Γ μG (A i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α,
          (groupZakTransform Γ μG (A' j) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α⟫_ℂ =
          if i = j then 1 else 0) := by
  cases nonempty_fintype ι
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  have _ : Countable Γ := countable_discrete_subgroup Γ
  let Z := groupZakTransform Γ μG
  let gΓ : Γ → Lp ℂ ∞ (TauCeti.haarProb (PontryaginDual Γ)) :=
    fun γ ↦ PontryaginDual.dualEvalLp γ
  have horth : Orthonormal ℂ (fun γ : Γ ↦ lpTopToTwo (gΓ γ)) := orthonormal_dualEvalLp
  have hrZA : InnerProductSpace.IsRieszSequence ℂ (mgSystem gΓ (fun i ↦ Z (A i))) A₀ B₀ := by
    have hmap := (InnerProductSpace.isRieszSequence_map_linearIsometryEquiv_iff Z).2 hrA
    dsimp only [Z] at hmap ⊢
    simpa only [groupZakTransform_tgSystem] using hmap
  have hrZA' : InnerProductSpace.IsRieszSequence ℂ (mgSystem gΓ (fun i ↦ Z (A' i))) A₀' B₀' := by
    have hmap := (InnerProductSpace.isRieszSequence_map_linearIsometryEquiv_iff Z).2 hrA'
    dsimp only [Z] at hmap ⊢
    simpa only [groupZakTransform_tgSystem] using hmap
  have hbioZ : ∀ γ γ' : Γ, ∀ i j : ι,
      ⟪mgSystem gΓ (fun i ↦ Z (A i)) (γ, i), mgSystem gΓ (fun i ↦ Z (A' i)) (γ', j)⟫_ℂ =
        if i = j ∧ γ = γ' then 1 else 0 := fun γ γ' i j ↦ by
    rw [← groupZakTransform_tgSystem, ← groupZakTransform_tgSystem, Z.inner_map_map]
    exact hbio γ γ' i j
  have haeA := isRieszSequence_ae_of_isRieszSequence_mgSystem
    isParsevalDetermining_dualEvalLp horth hrZA
  have haeA' := isRieszSequence_ae_of_isRieszSequence_mgSystem
    isParsevalDetermining_dualEvalLp horth hrZA'
  have hae_bio := biorthogonal_ae_of_mgSystem isParsevalDetermining_dualEvalLp horth hbioZ
  filter_upwards [haeA, haeA', hae_bio] with α h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Local forward implication for Zak-transformed biorthogonal families: a.e. fiberwise
biorthogonality implies a.e. strict positivity of both Zak range-function infimum cosine angles
and a.e. fiberwise reproducing expansions. -/
theorem thm_4_2_local_forward {Γ : Subgroup G} [DiscreteTopology Γ] [IsMulCommutative Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μG : Measure G} [SigmaFinite μG] [μG.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A A' : ι → Lp ℂ 2 μG)
    (hbio : ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ), ∀ i j : ι,
      ⟪(groupZakTransform Γ μG (A i) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α,
        (groupZakTransform Γ μG (A' j) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α⟫_ℂ =
        if i = j then 1 else 0) :
    (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
      0 < (zakRangeFunction Γ μG A α).infCosineAngle (zakRangeFunction Γ μG A' α) ∧
      0 < (zakRangeFunction Γ μG A' α).infCosineAngle (zakRangeFunction Γ μG A α)) ∧
    (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
      (∀ u ∈ zakRangeFunction Γ μG A α,
        u = ∑ i : ι, ⟪(groupZakTransform Γ μG (A' i) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, u⟫_ℂ •
          (groupZakTransform Γ μG (A i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) ∧
      (∀ v ∈ zakRangeFunction Γ μG A' α,
        v = ∑ i : ι, ⟪(groupZakTransform Γ μG (A i) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, v⟫_ℂ •
          (groupZakTransform Γ μG (A' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α)) := by
  simpa only [zakRangeFunction_apply] using
    thm_1_4_local_forward
      (fun i ↦ groupZakTransform Γ μG (A i)) (fun i ↦ groupZakTransform Γ μG (A' i)) hbio

/-- Repaired local converse under a uniform lower bound on the Zak range-function infimum cosine
angles: if `δ ≤ R(J_A(α), J_B(α))` and `δ ≤ R(J_B(α), J_A(α))` a.e. for some `δ > 0`, then
there exists `A'` generating `W = tgSpace Γ μG B` whose Zak-transformed fibers form an a.e.
Riesz sequence with uniform bounds, satisfy a.e. biorthogonality with `A`, and reproduce
`zakRangeFunction Γ μG A α` and `zakRangeFunction Γ μG A' α` a.e. -/
theorem thm_4_2_local_converse_uniform {Γ : Subgroup G} [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μG : Measure G} [SigmaFinite μG] [μG.IsMulLeftInvariant]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {V W : Submodule ℂ (Lp ℂ 2 μG)}
    (hV_ti : IsTranslationInvariant Γ μG V)
    {B : κ → Lp ℂ 2 μG} (hW : W = tgSpace Γ μG B)
    {A : ι → Lp ℂ 2 μG} {A₀ B₀ : ℝ}
    (hAV : ∀ p : Γ × ι, tgSystem Γ μG A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A p, hAV p⟩ : V))
      A₀ B₀)
    (h_unif : ∃ δ > 0, ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
      δ ≤ (zakRangeFunction Γ μG A α).infCosineAngle (zakRangeFunction Γ μG B α) ∧
      δ ≤ (zakRangeFunction Γ μG B α).infCosineAngle (zakRangeFunction Γ μG A α)) :
    ∃ A' : ι → Lp ℂ 2 μG,
      (∀ i : ι, A' i ∈ W) ∧
      tgSpace Γ μG A' = W ∧
      (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        zakRangeFunction Γ μG A' α = zakRangeFunction Γ μG B α) ∧
      (∃ A₀' B₀' : ℝ, ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        InnerProductSpace.IsRieszSequence ℂ
          (fun i : ι ↦ (groupZakTransform Γ μG (A' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) A₀' B₀') ∧
      (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ), ∀ i j : ι,
        ⟪(groupZakTransform Γ μG (A i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α,
          (groupZakTransform Γ μG (A' j) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α⟫_ℂ =
          if i = j then 1 else 0) ∧
      (∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        (∀ u ∈ zakRangeFunction Γ μG A α,
          u = ∑ i : ι, ⟪(groupZakTransform Γ μG (A' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, u⟫_ℂ •
            (groupZakTransform Γ μG (A i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) ∧
        (∀ v ∈ zakRangeFunction Γ μG A' α,
          v = ∑ i : ι, ⟪(groupZakTransform Γ μG (A i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, v⟫_ℂ •
            (groupZakTransform Γ μG (A' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α)) := by
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  have _ : Countable Γ := countable_discrete_subgroup Γ
  have horth : Orthonormal ℂ (fun γ : Γ ↦
      lpTopToTwo (PontryaginDual.dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ)) :=
    orthonormal_dualEvalLp
  let V' := V.map (groupZakTransform Γ μG).toLinearMap
  have hV'_mi : IsMultiplicationInvariant
      (Set.range fun γ : Γ ↦
        PontryaginDual.dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ) V' :=
    (isTranslationInvariant_iff_isMultiplicationInvariant_map Γ μG V).1 hV_ti
  have hW' : W.map (groupZakTransform Γ μG).toLinearMap =
      mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun j ↦ groupZakTransform Γ μG (B j)) := by
    rw [hW]
    exact map_tgSpace_groupZakTransform Γ μG B
  have hAV' : ∀ p : Γ × ι,
      mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun i ↦ groupZakTransform Γ μG (A i)) p ∈ V' := fun p ↦ by
    rw [← groupZakTransform_tgSystem Γ μG A p]
    exact Submodule.mem_map_of_mem (hAV p)
  have hbA' : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γ × ι ↦ (⟨mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun i ↦ groupZakTransform Γ μG (A i)) p, hAV' p⟩ : V')) A₀ B₀ :=
    isRieszBasis_tgSpace_map_groupZakTransform Γ μG hAV hbA hAV'
  have h_unif' : ∃ δ > 0, ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
      δ ≤ (rangeFunction (fun i ↦ groupZakTransform Γ μG (A i)) α).infCosineAngle
          (rangeFunction (fun j ↦ groupZakTransform Γ μG (B j)) α) ∧
        δ ≤ (rangeFunction (fun j ↦ groupZakTransform Γ μG (B j)) α).infCosineAngle
          (rangeFunction (fun i ↦ groupZakTransform Γ μG (A i)) α) := by
    simpa only [zakRangeFunction_apply] using h_unif
  obtain ⟨F', hF'W', hF'_mg, hae_range, hriesz, hbio, hrep⟩ :=
    thm_1_4_local_converse_uniform isParsevalDetermining_dualEvalLp horth hV'_mi hW' hAV' hbA'
      h_unif'
  let A' : ι → Lp ℂ 2 μG := fun i ↦ (groupZakTransform Γ μG).symm (F' i)
  have hZA' : ∀ i : ι, groupZakTransform Γ μG (A' i) = F' i :=
    fun i ↦ (groupZakTransform Γ μG).apply_symm_apply (F' i)
  refine ⟨A', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp (hF'W' i)
    have hEq : A' i = w := (groupZakTransform Γ μG).injective <| by
      dsimp only [A']
      rw [LinearIsometryEquiv.apply_symm_apply]
      change F' i = (groupZakTransform Γ μG) w
      exact hwz.symm
    exact hEq ▸ hw
  · ext f
    rw [mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γ μG A' f,
      show (fun i ↦ groupZakTransform Γ μG (A' i)) = F' from funext hZA',
      hF'_mg, Submodule.mem_map]
    exact ⟨fun ⟨g, hg, hgf⟩ ↦ (groupZakTransform Γ μG).injective hgf ▸ hg, fun hf ↦ ⟨f, hf, rfl⟩⟩
  · simpa only [zakRangeFunction_apply, hZA'] using hae_range
  · simpa only [hZA'] using hriesz
  · simpa only [hZA'] using hbio
  · simpa only [zakRangeFunction_apply, hZA'] using hrep

end Theorem42

end Papers.arxiv_2301_07448
