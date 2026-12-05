module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3Alpha

/-!
# Problem 3b: Frozen Newton for `F̃^α` (`cor:convfrozenNewton_alpha`, `arXiv:2309.13617v1`)

Formalizes the linearised uniqueness, joint range invariance, and exact/noisy frozen-Newton
convergence theorems (`cor:convfrozenNewton_alpha`, `fracCauchy.tex:1192–1215`) for the
repaired fractionally regularised all-at-once operator `ftilAlphaOp` on `State3Alpha L lbar s`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma withLp_prod_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simpa only [WithLp.ofLp_fst] using h1
  · simpa only [WithLp.ofLp_snd] using h2

/-- Collapse preserves the nonvanishing Wronskian hypothesis along `ℓ₀`. -/
theorem hW_collapse {L lbar s : ℝ} {hL : 0 < L}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {ξ₀ : State3Alpha L lbar s}
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0) :
    ∀ x ∈ Icc 0 L, stripWronskianA hL (stripState3U1 (collapseState3AlphaCLM ξ₀))
      (stripState3U2 (collapseState3AlphaCLM ξ₀))
      (stripState3Ell (collapseState3AlphaCLM ξ₀)) x ≠ 0 := by
  simpa only [stripState3U1_collapseState3AlphaCLM, stripState3U2_collapseState3AlphaCLM,
    stripState3Ell_collapseState3AlphaCLM] using hW_ne

private lemma ker_ftilAlphaSingleLinCLM {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {α₀ α_L : ℝ}
    (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u₀ : HoldAllSobolev L lbar s} {ℓ₀ : IntervalH1 L} {gam₀ : IntervalL2 L}
    {dup dum : HoldAllSobolev L lbar s} {dl : IntervalH1 L} {dgam : IntervalL2 L}
    (hF : ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
      (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam))) = 0) :
    dup = 0 ∧ dum = 0 ∧
      shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) = 0 := by
  have hdup : dup = 0 := holdAllSobolev_eq_zero_of_caputoRev_eq_zero hL hl hs hα0 hα1 hα₀ hαL _
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.snd.fst.fst) hF
      rwa [ftilAlphaSingleLinCLM_lat1, WithLp.zero_snd, WithLp.zero_snd, WithLp.zero_fst,
        WithLp.zero_fst] at h)
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.fst.fst) hF
      rwa [ftilAlphaSingleLinCLM_b1, WithLp.zero_snd, WithLp.zero_fst, WithLp.zero_fst] at h)
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.fst.fst) hF
      rwa [ftilAlphaSingleLinCLM_pde1, WithLp.zero_fst, WithLp.zero_fst] at h)
  have hdum : dum = 0 := holdAllSobolev_eq_zero_of_derivAdd_eq_zero hL hl hs hα₀ hαL _
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.snd.fst.snd) hF
      rwa [ftilAlphaSingleLinCLM_lat2, WithLp.zero_snd, WithLp.zero_snd, WithLp.zero_fst,
        WithLp.zero_snd] at h)
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.fst.snd) hF
      rwa [ftilAlphaSingleLinCLM_b2, WithLp.zero_snd, WithLp.zero_fst, WithLp.zero_snd] at h)
    (by
      have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.fst.snd) hF
      rwa [ftilAlphaSingleLinCLM_pde2, WithLp.zero_fst, WithLp.zero_snd] at h)
  have htop : shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) = 0 := by
    have h := congrArg (fun z : ObsSingle3Alpha L 0 lbar ↦ z.snd.snd.snd) hF
    rw [ftilAlphaSingleLinCLM_top, hdup, hdum, add_zero, map_zero, zero_sub,
      WithLp.zero_snd, WithLp.zero_snd, WithLp.zero_snd, neg_eq_zero] at h
    exact h
  exact ⟨hdup, hdum, htop⟩

private lemma collapseState3AlphaCLM_mk {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    collapseState3AlphaCLM (mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂) =
      mkStripState3 (up₁ + um₁) (up₂ + um₂) ℓ gam₁ gam₂ := by
  rw [collapseState3AlphaCLM_apply, state3AlphaUp1_mk, state3AlphaUm1_mk, state3AlphaUp2_mk,
    state3AlphaUm2_mk, state3AlphaEll_mk, state3AlphaGam1_mk, state3AlphaGam2_mk]

private lemma ftilSingleLinCLM_eq_zero_of_zero_u {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u₀ : HoldAllSobolev L lbar s} {ℓ₀ : IntervalH1 L} {gam₀ : IntervalL2 L}
    {dl : IntervalH1 L} {dgam : IntervalL2 L}
    (htop : shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) = 0) :
    ftilSingleLinCLM hL hl hs α₀ 0 α_L 0 u₀ ℓ₀ gam₀
      (WithLp.toLp 2 ((0 : HoldAllSobolev L lbar s), WithLp.toLp 2 (dl, dgam))) = 0 := by
  refine withLp_prod_ext
    (by rw [ftilSingleLinCLM_pde, map_zero, WithLp.zero_fst]) ?_
  refine withLp_prod_ext ?_ ?_
  · refine withLp_prod_ext
      (by rw [ftilSingleLinCLM_b0, map_zero, WithLp.zero_snd, WithLp.zero_fst, WithLp.zero_fst])
      (by rw [ftilSingleLinCLM_b1, map_zero, WithLp.zero_snd, WithLp.zero_fst, WithLp.zero_snd])
  · refine withLp_prod_ext
      (by rw [ftilSingleLinCLM_lat, map_zero, WithLp.zero_snd, WithLp.zero_snd, WithLp.zero_fst])
      (by rw [ftilSingleLinCLM_top, map_zero, htop, sub_self, WithLp.zero_snd, WithLp.zero_snd,
        WithLp.zero_snd])

private lemma state3Alpha_eq_zero_of_proj {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {dξ : State3Alpha L lbar s}
    (h1 : state3AlphaUp1 dξ = 0) (h2 : state3AlphaUm1 dξ = 0)
    (h3 : state3AlphaUp2 dξ = 0) (h4 : state3AlphaUm2 dξ = 0)
    (h5 : state3AlphaEll dξ = 0) (h6 : state3AlphaGam1 dξ = 0)
    (h7 : state3AlphaGam2 dξ = 0) : dξ = 0 := by
  have heta := (mkState3Alpha_eta dξ).symm
  rw [heta, h1, h2, h3, h4, h5, h6, h7, mkState3Alpha_zero]

private lemma collapseState3AlphaCLM_eq_zero_of_ker {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) (α₀ α_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {ξ₀ dξ : State3Alpha L lbar s}
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (hup₁ : state3AlphaUp1 dξ = 0) (hum₁ : state3AlphaUm1 dξ = 0)
    (hup₂ : state3AlphaUp2 dξ = 0) (hum₂ : state3AlphaUm2 dξ = 0)
    (htop₁ : shapeImpedanceLinCLM hL hs (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
      (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)
      (WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam1 dξ)) = 0)
    (htop₂ : shapeImpedanceLinCLM hL hs (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)
      (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)
      (WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam2 dξ)) = 0)
    (hP : penaltyOp3Alpha hL lbar s dξ = 0) : collapseState3AlphaCLM dξ = 0 := by
  have hker3 := (Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff _ _).mp
    (ker_ftilLinCLM_inf_ker_penaltyOp3_eq_bot hL (le_refl 0) hl hs α₀ 0 α_L 0
      (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀) (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)
      (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀) (state3AlphaGam2 ξ₀) hW_ne)
  have hu₁ : state3AlphaUp1 dξ + state3AlphaUm1 dξ = 0 := by rw [hup₁, hum₁, add_zero]
  have hu₂ : state3AlphaUp2 dξ + state3AlphaUm2 dξ = 0 := by rw [hup₂, hum₂, add_zero]
  refine hker3 (collapseState3AlphaCLM dξ) ?_ ?_
  · refine withLp_prod_ext ?_ ?_
    · have hs1 := stripState3U1_collapseState3AlphaCLM dξ
      have hs2 := stripState3Ell_collapseState3AlphaCLM dξ
      have hs3 := stripState3Gam1_collapseState3AlphaCLM dξ
      simp only [ftilLinCLM_fst_apply, hs1, hs2, hs3, hu₁, WithLp.zero_fst]
      exact ftilSingleLinCLM_eq_zero_of_zero_u hL ((le_refl 0).trans_lt hl) hs α₀ α_L htop₁
    · have hs1 := stripState3U2_collapseState3AlphaCLM dξ
      have hs2 := stripState3Ell_collapseState3AlphaCLM dξ
      have hs3 := stripState3Gam2_collapseState3AlphaCLM dξ
      simp only [ftilLinCLM_snd_apply, hs1, hs2, hs3, hu₂, WithLp.zero_snd]
      exact ftilSingleLinCLM_eq_zero_of_zero_u hL ((le_refl 0).trans_lt hl) hs α₀ α_L htop₂
  · rw [penaltyOp3Alpha_def, ContinuousLinearMap.comp_apply] at hP
    exact hP

/-- Linearised uniqueness `ker (F̃^α)'(ξ₀) ⊓ ker P₀^α = ⊥` (`fracCauchy.tex:1193`). -/
theorem ker_ftilAlphaLinCLM_inf_ker_penaltyOp3Alpha_eq_bot {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {α₀ α_L : ℝ}
    (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0) :
    LinearMap.ker (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀ :
        State3Alpha L lbar s →ₗ[ℝ] Obs3Alpha L lbar) ⊓
      LinearMap.ker (penaltyOp3Alpha hL lbar s :
        State3Alpha L lbar s →ₗ[ℝ] PenaltySpace3 L) = ⊥ := by
  rw [Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff]
  intro dξ hF hP
  have hF1 : ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L
      (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)
      (WithLp.toLp 2 (WithLp.toLp 2 (state3AlphaUp1 dξ, state3AlphaUm1 dξ),
        WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam1 dξ))) = 0 := by
    have h := congrArg WithLp.fst hF
    rwa [ftilAlphaLinCLM_fst_apply, WithLp.zero_fst] at h
  have hF2 : ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L
      (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)
      (WithLp.toLp 2 (WithLp.toLp 2 (state3AlphaUp2 dξ, state3AlphaUm2 dξ),
        WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam2 dξ))) = 0 := by
    have h := congrArg WithLp.snd hF
    rwa [ftilAlphaLinCLM_snd_apply, WithLp.zero_snd] at h
  obtain ⟨hup₁, hum₁, htop₁⟩ := ker_ftilAlphaSingleLinCLM hL hl hs hα0 hα1 hα₀ hαL hF1
  obtain ⟨hup₂, hum₂, htop₂⟩ := ker_ftilAlphaSingleLinCLM hL hl hs hα0 hα1 hα₀ hαL hF2
  have hcol_zero := collapseState3AlphaCLM_eq_zero_of_ker hL hl hs α₀ α_L hW_ne
    hup₁ hum₁ hup₂ hum₂ htop₁ htop₂ hP
  have hell : state3AlphaEll dξ = 0 := by
    have h := stripState3Ell_collapseState3AlphaCLM dξ
    simp only [hcol_zero, map_zero] at h
    exact h.symm
  have hgam₁ : state3AlphaGam1 dξ = 0 := by
    have h := stripState3Gam1_collapseState3AlphaCLM dξ
    simp only [hcol_zero, map_zero] at h
    exact h.symm
  have hgam₂ : state3AlphaGam2 dξ = 0 := by
    have h := stripState3Gam2_collapseState3AlphaCLM dξ
    simp only [hcol_zero, map_zero] at h
    exact h.symm
  exact state3Alpha_eq_zero_of_proj hup₁ hum₁ hup₂ hum₂ hell hgam₁ hgam₂

/-- Wronskian-coupled, `P₀^α`-preserving joint range-invariance operator on `State3Alpha L lbar s`
lifted from `rangeInvarCorr` via `collapseState3AlphaCLM`. -/
def rangeInvarMap3Alpha {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) : State3Alpha L lbar s :=
  let corr := rangeInvarCorr hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
    (collapseState3AlphaCLM ξ)
  (ξ - ξ₀) + mkState3Alpha 0 0 0 0 corr.fst corr.snd corr.snd

theorem rangeInvarMap3Alpha_def {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ =
      (ξ - ξ₀) + mkState3Alpha 0 0 0 0
        (rangeInvarCorr hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
          (collapseState3AlphaCLM ξ)).fst
        (rangeInvarCorr hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
          (collapseState3AlphaCLM ξ)).snd
        (rangeInvarCorr hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
          (collapseState3AlphaCLM ξ)).snd := by rfl

private lemma collapseState3AlphaCLM_mk_corr {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (a : IntervalH1 L) (b : IntervalL2 L) :
    collapseState3AlphaCLM (mkState3Alpha (0 : HoldAllSobolev L lbar s) 0 0 0 a b b) =
      mkStripState3 0 0 a b b := by
  have hz : (0 : HoldAllSobolev L lbar s) + 0 = 0 := add_zero 0
  rw [collapseState3AlphaCLM_mk, hz]

private lemma collapseState3AlphaCLM_rangeInvarMap3Alpha {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    collapseState3AlphaCLM (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) =
      rangeInvarMap3 hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
        (collapseState3AlphaCLM ξ) := by
  simp only [rangeInvarMap3Alpha_def, rangeInvarMap3_def, map_add, map_sub,
    collapseState3AlphaCLM_mk_corr]

private lemma ftilAlphaSingleRawOp_sub_eq {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₀ um₀ up um : HoldAllSobolev L lbar s) (ℓ₀ ℓ : IntervalH1 L) (gam₀ gam : IntervalL2 L)
    (rup rum : HoldAllSobolev L lbar s) (rl : IntervalH1 L) (rgam : IntervalL2 L)
    (hrup : rup = up - up₀) (hrum : rum = um - um₀)
    (htop : impedanceGraphL2 hL hs (up + um) ℓ gam -
        impedanceGraphL2 hL hs (up₀ + um₀) ℓ₀ gam₀ =
      impedanceGraphLinU hL hs ℓ₀ gam₀ (rup + rum) -
        shapeImpedanceLinCLM hL hs (up₀ + um₀) ℓ₀ gam₀ (WithLp.toLp 2 (rl, rgam))) :
    ftilAlphaSingleRawOp hL hl hs hα0 hα1 α₀ α_L up um ℓ gam -
        ftilAlphaSingleRawOp hL hl hs hα0 hα1 α₀ α_L up₀ um₀ ℓ₀ gam₀ =
      ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L (up₀ + um₀) ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (rup, rum), WithLp.toLp 2 (rl, rgam))) := by
  rw [ftilAlphaSingleRawOp_def, ftilAlphaSingleRawOp_def, mkObsSingle3Alpha_def,
    mkObsSingle3Alpha_def]
  refine withLp_prod_ext ?_ ?_
  · refine withLp_prod_ext
      (by simp only [WithLp.sub_fst, WithLp.toLp_fst, ftilAlphaSingleLinCLM_pde1, hrup,
        ContinuousLinearMap.map_sub]; abel)
      (by simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        ftilAlphaSingleLinCLM_pde2, hrum, ContinuousLinearMap.map_sub]; abel)
  · refine withLp_prod_ext ?_ ?_
    · refine withLp_prod_ext
        (by simp only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst,
          ftilAlphaSingleLinCLM_b1, hrup, ContinuousLinearMap.map_sub])
        (by simp only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst,
          ftilAlphaSingleLinCLM_b2, hrum, ContinuousLinearMap.map_sub])
    · refine withLp_prod_ext ?_ ?_
      · refine withLp_prod_ext
          (by simp only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst,
            ftilAlphaSingleLinCLM_lat1, hrup, ContinuousLinearMap.map_sub])
          (by simp only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst,
            ftilAlphaSingleLinCLM_lat2, hrum, ContinuousLinearMap.map_sub])
      · simp only [WithLp.sub_snd, WithLp.toLp_snd, ftilAlphaSingleLinCLM_top]
        exact htop

private lemma collapse_top_imp_eq₁ {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    impedanceGraphL2 hL hs (state3AlphaUp1 ξ + state3AlphaUm1 ξ)
        (state3AlphaEll ξ) (state3AlphaGam1 ξ) -
      impedanceGraphL2 hL hs (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀) =
      impedanceGraphLinU hL hs (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)
        (state3AlphaUp1 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) +
          state3AlphaUm1 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ)) -
      shapeImpedanceLinCLM hL hs (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)
        (WithLp.toLp 2 (state3AlphaEll (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ),
          state3AlphaGam1 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ))) := by
  have hcol := ftilOp_sub_eq_ftilLinCLM_rangeInvarMap3 hL hl hs 0 0 0 0 0 0 0 0 0 0
    (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne) (collapseState3AlphaCLM ξ)
  rw [ftilOp_sub_eq_ftilRawOp_sub,
    ← collapseState3AlphaCLM_rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ] at hcol
  have hcol1 := congrArg (fun z : Obs3 L lbar ↦ z.fst.snd.snd.snd) hcol
  simp only [WithLp.sub_fst, WithLp.sub_snd, ftilRawOp_def, ftilSingleRawOp_def,
    ftilLinCLM_fst_apply, ftilSingleLinCLM_top, WithLp.toLp_fst, WithLp.toLp_snd,
    stripState3U1_collapseState3AlphaCLM, stripState3Ell_collapseState3AlphaCLM,
    stripState3Gam1_collapseState3AlphaCLM] at hcol1
  exact hcol1

private lemma collapse_top_imp_eq₂ {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    impedanceGraphL2 hL hs (state3AlphaUp2 ξ + state3AlphaUm2 ξ)
        (state3AlphaEll ξ) (state3AlphaGam2 ξ) -
      impedanceGraphL2 hL hs (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)
        (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀) =
      impedanceGraphLinU hL hs (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)
        (state3AlphaUp2 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) +
          state3AlphaUm2 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ)) -
      shapeImpedanceLinCLM hL hs (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)
        (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)
        (WithLp.toLp 2 (state3AlphaEll (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ),
          state3AlphaGam2 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ))) := by
  have hcol := ftilOp_sub_eq_ftilLinCLM_rangeInvarMap3 hL hl hs 0 0 0 0 0 0 0 0 0 0
    (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne) (collapseState3AlphaCLM ξ)
  rw [ftilOp_sub_eq_ftilRawOp_sub,
    ← collapseState3AlphaCLM_rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ] at hcol
  have hcol2 := congrArg (fun z : Obs3 L lbar ↦ z.snd.snd.snd.snd) hcol
  simp only [WithLp.sub_snd, ftilRawOp_def, ftilSingleRawOp_def,
    ftilLinCLM_snd_apply, ftilSingleLinCLM_top, WithLp.toLp_snd,
    stripState3U2_collapseState3AlphaCLM, stripState3Ell_collapseState3AlphaCLM,
    stripState3Gam2_collapseState3AlphaCLM] at hcol2
  exact hcol2

private lemma state3AlphaUp1_rangeInvarMap3Alpha {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    state3AlphaUp1 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) =
      state3AlphaUp1 ξ - state3AlphaUp1 ξ₀ := by
  rw [rangeInvarMap3Alpha_def, state3AlphaUp1.map_add, state3AlphaUp1.map_sub,
    state3AlphaUp1_mk, add_zero]

private lemma state3AlphaUm1_rangeInvarMap3Alpha {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    state3AlphaUm1 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) =
      state3AlphaUm1 ξ - state3AlphaUm1 ξ₀ := by
  rw [rangeInvarMap3Alpha_def, state3AlphaUm1.map_add, state3AlphaUm1.map_sub,
    state3AlphaUm1_mk, add_zero]

private lemma state3AlphaUp2_rangeInvarMap3Alpha {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    state3AlphaUp2 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) =
      state3AlphaUp2 ξ - state3AlphaUp2 ξ₀ := by
  rw [rangeInvarMap3Alpha_def, state3AlphaUp2.map_add, state3AlphaUp2.map_sub,
    state3AlphaUp2_mk, add_zero]

private lemma state3AlphaUm2_rangeInvarMap3Alpha {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    state3AlphaUm2 (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) =
      state3AlphaUm2 ξ - state3AlphaUm2 ξ₀ := by
  rw [rangeInvarMap3Alpha_def, state3AlphaUm2.map_add, state3AlphaUm2.map_sub,
    state3AlphaUm2_mk, add_zero]

/-- Exact differential range-invariance identity `F̃^α(ξ) - F̃^α(ξ₀) = (F̃^α)'(ξ₀) r^α(ξ)` holding
globally on `State3Alpha L lbar s`. -/
theorem ftilAlphaOp_sub_eq_ftilAlphaLinCLM_rangeInvarMap3Alpha {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
    (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ -
        ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ₀ =
      ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀ (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) := by
  rw [ftilAlphaOp_sub_eq_ftilAlphaRawOp_sub]
  refine withLp_prod_ext ?_ ?_
  · have h := ftilAlphaSingleRawOp_sub_eq hL hl hs hα0 hα1 α₀ α_L
      (state3AlphaUp1 ξ₀) (state3AlphaUm1 ξ₀) (state3AlphaUp1 ξ) (state3AlphaUm1 ξ)
      (state3AlphaEll ξ₀) (state3AlphaEll ξ) (state3AlphaGam1 ξ₀) (state3AlphaGam1 ξ) _ _ _ _
      (state3AlphaUp1_rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ)
      (state3AlphaUm1_rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ)
      (collapse_top_imp_eq₁ hL hl hs ξ₀ hW_ne ξ)
    simp only [WithLp.sub_fst, ftilAlphaRawOp_def, WithLp.toLp_fst, ftilAlphaLinCLM_fst_apply]
    exact h
  · have h := ftilAlphaSingleRawOp_sub_eq hL hl hs hα0 hα1 α₀ α_L
      (state3AlphaUp2 ξ₀) (state3AlphaUm2 ξ₀) (state3AlphaUp2 ξ) (state3AlphaUm2 ξ)
      (state3AlphaEll ξ₀) (state3AlphaEll ξ) (state3AlphaGam2 ξ₀) (state3AlphaGam2 ξ) _ _ _ _
      (state3AlphaUp2_rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ)
      (state3AlphaUm2_rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ)
      (collapse_top_imp_eq₂ hL hl hs ξ₀ hW_ne ξ)
    simp only [WithLp.sub_snd, ftilAlphaRawOp_def, WithLp.toLp_snd, ftilAlphaLinCLM_snd_apply]
    exact h

/-- Penalty invariance `P₀^α(ξ - ξ₀) = P₀^α(rangeInvarMap3Alpha ξ)` on `State3Alpha`. -/
theorem penaltyOp3Alpha_rangeInvarMap3Alpha {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ : State3Alpha L lbar s) :
    penaltyOp3Alpha hL lbar s (ξ - ξ₀) =
      penaltyOp3Alpha hL lbar s (rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) := by
  rw [penaltyOp3Alpha_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    collapseState3AlphaCLM.map_sub, collapseState3AlphaCLM_rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ]
  exact penaltyOp3_rangeInvarMap3 hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
    (collapseState3AlphaCLM ξ)

private lemma state3Alpha_corr_diff {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ ξ₁ ξ₂ : State3Alpha L lbar s)
    (c₁ c₂ : WithLp 2 (IntervalH1 L × IntervalL2 L)) :
    ((ξ₁ - ξ₀) + mkState3Alpha 0 0 0 0 c₁.fst c₁.snd c₁.snd) -
      ((ξ₂ - ξ₀) + mkState3Alpha 0 0 0 0 c₂.fst c₂.snd c₂.snd) - (ξ₁ - ξ₂) =
      mkState3Alpha 0 0 0 0 c₁.fst c₁.snd c₁.snd -
        mkState3Alpha 0 0 0 0 c₂.fst c₂.snd c₂.snd := by abel

private lemma state3_corr_diff {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ ξ₁ ξ₂ : StripState3 L l_lo l_hi s)
    (c₁ c₂ : WithLp 2 (IntervalH1 L × IntervalL2 L)) :
    ((ξ₁ - ξ₀) + mkStripState3 0 0 c₁.fst c₁.snd c₁.snd) -
      ((ξ₂ - ξ₀) + mkStripState3 0 0 c₂.fst c₂.snd c₂.snd) - (ξ₁ - ξ₂) =
      mkStripState3 0 0 c₁.fst c₁.snd c₁.snd -
        mkStripState3 0 0 c₂.fst c₂.snd c₂.snd := by abel

private lemma norm_mkState3Alpha_corr_eq {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (c₁ c₂ : WithLp 2 (IntervalH1 L × IntervalL2 L)) :
    ‖mkState3Alpha (0 : HoldAllSobolev L lbar s) 0 0 0 c₁.fst c₁.snd c₁.snd -
        mkState3Alpha 0 0 0 0 c₂.fst c₂.snd c₂.snd‖ =
      ‖mkStripState3 (0 : StripSobolev L 0 lbar s) 0 c₁.fst c₁.snd c₁.snd -
        mkStripState3 0 0 c₂.fst c₂.snd c₂.snd‖ := by
  rw [← mkState3Alpha_sub, ← mkStripState3_sub, sub_zero]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_mkState3Alpha_sq, norm_mkStripState3_sq]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]

private lemma norm_rangeInvarMap3Alpha_diff_eq {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (ξ₁ ξ₂ : State3Alpha L lbar s) :
    ‖rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ₁ - rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ₂ - (ξ₁ - ξ₂)‖ =
      ‖rangeInvarMap3 hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
          (collapseState3AlphaCLM ξ₁) -
        rangeInvarMap3 hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
          (collapseState3AlphaCLM ξ₂) -
        (collapseState3AlphaCLM ξ₁ - collapseState3AlphaCLM ξ₂)‖ := by
  have h1 := rangeInvarMap3Alpha_def hL hs ξ₀ hW_ne ξ₁
  have h2 := rangeInvarMap3Alpha_def hL hs ξ₀ hW_ne ξ₂
  have h3 := rangeInvarMap3_def hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
    (collapseState3AlphaCLM ξ₁)
  have h4 := rangeInvarMap3_def hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
    (collapseState3AlphaCLM ξ₂)
  simp only [h1, h2, h3, h4, state3Alpha_corr_diff, state3_corr_diff]
  exact norm_mkState3Alpha_corr_eq _ _

/-- Joint `(F̃^α, P₀^α)` range invariance on `Metric.ball ξ_star ρ` with contraction factor `1 / 2`
whenever `0 < ρ ≤ ρ₀` and `‖ξ₀ - ξ_star‖ < ρ / 2`. -/
theorem exists_isJointRangeInvariantOn_ftilAlphaOp {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ : State3Alpha L lbar s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    (hℓ₀_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ₀) ⟨x, hx⟩ ∈ Ioo 0 lbar)
    {M₁ M₂ : ℝ≥0}
    (hLip₁ : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
      (closure (stripRect L 0 lbar)))
    (hLip₂ : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
      (closure (stripRect L 0 lbar))) :
    ∃ ρ₀ > 0, ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
      (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
      (ξ_star : State3Alpha L lbar s) {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ → ‖ξ₀ - ξ_star‖ < ρ / 2 →
      Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
        (ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂)
        (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
        (penaltyOp3Alpha hL lbar s) (rangeInvarMap3Alpha hL hs ξ₀ hW_ne)
        (Metric.ball ξ_star ρ) ξ_star (1 / 2) := by
  have hℓ_col : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL
        (stripState3Ell (collapseState3AlphaCLM ξ₀)) ⟨x, hx⟩ ∈ Ioo 0 lbar := by
    simpa only [stripState3Ell_collapseState3AlphaCLM] using hℓ₀_in
  have hL1_col : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (stripState3U1 (collapseState3AlphaCLM ξ₀))) q e2Plane) p)
      (closure (stripRect L 0 lbar)) := by
    simpa only [stripState3U1_collapseState3AlphaCLM] using hLip₁
  have hL2_col : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (stripState3U2 (collapseState3AlphaCLM ξ₀))) q e2Plane) p)
      (closure (stripRect L 0 lbar)) := by
    simpa only [stripState3U2_collapseState3AlphaCLM] using hLip₂
  obtain ⟨R₀, hR₀_pos, C, hC_pos, hdiff⟩ :=
    rangeInvarMap3_diff_est hL hl hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
      hℓ_col hL1_col hL2_col
  let R₁ := R₀ / √2
  let C₁ := 2 * C
  have hR₁_pos : 0 < R₁ := div_pos hR₀_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hC₁_pos : 0 < C₁ := mul_pos zero_lt_two hC_pos
  refine ⟨min (2 * R₁ / 3) (1 / (4 * C₁)), lt_min (by positivity) (by positivity),
    fun {α} hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ_star {ρ} hρ_pos hρ_le hξ₀_lt ↦ ?_⟩
  have hρ_R₁ : ρ ≤ 2 * R₁ / 3 := hρ_le.trans (min_le_left _ _)
  have hρ_C₁ : ρ ≤ 1 / (4 * C₁) := hρ_le.trans (min_le_right _ _)
  have hξs_dist : ‖ξ_star - ξ₀‖ < ρ / 2 := by simpa only [norm_sub_rev] using hξ₀_lt
  have hcb_col : ∀ η : State3Alpha L lbar s, ‖η - ξ₀‖ ≤ R₁ →
      collapseState3AlphaCLM η ∈ closedBall (collapseState3AlphaCLM ξ₀) R₀ := fun η hη ↦ by
    rw [mem_closedBall, dist_eq_norm, ← map_sub]
    calc ‖collapseState3AlphaCLM (η - ξ₀)‖ ≤ √2 * ‖η - ξ₀‖ := norm_collapseState3AlphaCLM_le _
      _ ≤ √2 * R₁ := mul_le_mul_of_nonneg_left hη (Real.sqrt_nonneg _)
      _ = R₀ := by dsimp only [R₁]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have hξs_cb : collapseState3AlphaCLM ξ_star ∈ closedBall (collapseState3AlphaCLM ξ₀) R₀ :=
    hcb_col ξ_star (by linarith)
  refine Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn.of_basepoint
    (x₀ := ξ₀) (Metric.mem_ball_self hρ_pos)
    (fun ξ _ ↦ ftilAlphaOp_sub_eq_ftilAlphaLinCLM_rangeInvarMap3Alpha hL hl hs hα0 hα1 α₀ α_L
      f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ₀ hW_ne ξ)
    (fun ξ _ ↦ penaltyOp3Alpha_rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) fun ξ hξ ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hξ
  have hξ_dist : ‖ξ - ξ₀‖ ≤ 3 * ρ / 2 := by
    calc ‖ξ - ξ₀‖ = ‖(ξ - ξ_star) + (ξ_star - ξ₀)‖ := by congr 1; abel
      _ ≤ ‖ξ - ξ_star‖ + ‖ξ_star - ξ₀‖ := norm_add_le _ _
      _ ≤ ρ + ρ / 2 := add_le_add hξ.le hξs_dist.le
      _ = 3 * ρ / 2 := by ring
  have hξ_cb : collapseState3AlphaCLM ξ ∈ closedBall (collapseState3AlphaCLM ξ₀) R₀ :=
    hcb_col ξ (by linarith)
  have hstep := hdiff (collapseState3AlphaCLM ξ) hξ_cb (collapseState3AlphaCLM ξ_star) hξs_cb
  have hnrm := norm_rangeInvarMap3Alpha_diff_eq hL hs ξ₀ hW_ne ξ ξ_star
  have hm1 := collapseState3AlphaCLM.map_sub ξ ξ₀
  have hm2 := collapseState3AlphaCLM.map_sub ξ_star ξ₀
  have hm3 := collapseState3AlphaCLM.map_sub ξ ξ_star
  simp only [← hnrm] at hstep
  simp only [← hm1, ← hm2, ← hm3] at hstep
  have hcol1 : ‖collapseState3AlphaCLM (ξ - ξ₀)‖ + ‖collapseState3AlphaCLM (ξ_star - ξ₀)‖ ≤
      √2 * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) := by
    have := add_le_add (norm_collapseState3AlphaCLM_le (ξ - ξ₀))
      (norm_collapseState3AlphaCLM_le (ξ_star - ξ₀))
    linarith
  have hcol2 := norm_collapseState3AlphaCLM_le (ξ - ξ_star)
  have hquad : ‖rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ -
        rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ_star - (ξ - ξ_star)‖ ≤
      C₁ * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) * ‖ξ - ξ_star‖ := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hcol1 hC_pos.le) hcol2 (norm_nonneg _)
      (by positivity)
    refine hstep.trans (hmul.trans_eq ?_)
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    calc C * (√2 * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖)) * (√2 * ‖ξ - ξ_star‖)
        = (√2 * √2) * C * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) * ‖ξ - ξ_star‖ := by ring
      _ = C₁ * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) * ‖ξ - ξ_star‖ := by
        dsimp only [C₁]; rw [hsq2]
  have hsum_le : C₁ * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) ≤ 1 / 2 := by
    have h1 : ‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖ ≤ 2 * ρ := by linarith [hξ_dist, hξs_dist]
    calc C₁ * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) ≤ C₁ * (2 * ρ) :=
          mul_le_mul_of_nonneg_left h1 hC₁_pos.le
      _ ≤ C₁ * (2 * (1 / (4 * C₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_C₁ zero_le_two) hC₁_pos.le
      _ = 1 / 2 := by field_simp [hC₁_pos.ne']; norm_num
  exact hquad.trans (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _))

private lemma isJointRangeInvariantOn_ftilAlphaRawOp_of_ftilAlphaOp {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ g₁ f₂ g₂ : IntervalL2 L} {h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar}
    {ξ₀ ξ_star : State3Alpha L lbar s}
    {hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0}
    {ρ : ℝ}
    (hr : Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
      (ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂)
      (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
      (penaltyOp3Alpha hL lbar s) (rangeInvarMap3Alpha hL hs ξ₀ hW_ne)
      (Metric.ball ξ_star ρ) ξ_star (1 / 2)) :
    Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
      (ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L)
      (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
      (penaltyOp3Alpha hL lbar s) (rangeInvarMap3Alpha hL hs ξ₀ hW_ne)
      (Metric.ball ξ_star ρ) ξ_star (1 / 2) := by
  rw [Optimization.RangeInvarianceNewton.isJointRangeInvariantOn_iff] at hr ⊢
  refine ⟨fun ξ hξ ↦ ?_, hr.2.1, hr.2.2⟩
  rw [← ftilAlphaOp_sub_eq_ftilAlphaRawOp_sub hL hl hs hα0 hα1 α₀ α_L
    f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ ξ_star]
  exact hr.1 ξ hξ

private lemma norm_rangeInvarMap3Alpha_step_le {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {ξ₀ ξ ξ_star : State3Alpha L lbar s}
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    {C : ℝ} (hC_pos : 0 < C)
    (hstep : ‖rangeInvarMap3 hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
          (collapseState3AlphaCLM ξ) -
        rangeInvarMap3 hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne)
          (collapseState3AlphaCLM ξ_star) -
        (collapseState3AlphaCLM ξ - collapseState3AlphaCLM ξ_star)‖ ≤
      C * (‖collapseState3AlphaCLM ξ - collapseState3AlphaCLM ξ₀‖ +
          ‖collapseState3AlphaCLM ξ_star - collapseState3AlphaCLM ξ₀‖) *
        ‖collapseState3AlphaCLM ξ - collapseState3AlphaCLM ξ_star‖) :
    ‖rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ - rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ_star -
        (ξ - ξ_star)‖ ≤
      (2 * C) * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) * ‖ξ - ξ_star‖ := by
  have hnrm := norm_rangeInvarMap3Alpha_diff_eq hL hs ξ₀ hW_ne ξ ξ_star
  rw [← hnrm, ← collapseState3AlphaCLM.map_sub ξ ξ₀,
    ← collapseState3AlphaCLM.map_sub ξ_star ξ₀,
    ← collapseState3AlphaCLM.map_sub ξ ξ_star] at hstep
  have hcol1 : ‖collapseState3AlphaCLM (ξ - ξ₀)‖ + ‖collapseState3AlphaCLM (ξ_star - ξ₀)‖ ≤
      √2 * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) := by
    have := add_le_add (norm_collapseState3AlphaCLM_le (ξ - ξ₀))
      (norm_collapseState3AlphaCLM_le (ξ_star - ξ₀))
    linarith
  have hcol2 := norm_collapseState3AlphaCLM_le (ξ - ξ_star)
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hcol1 hC_pos.le) hcol2 (norm_nonneg _)
    (by positivity)
  refine hstep.trans (hmul.trans_eq ?_)
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  calc C * (√2 * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖)) * (√2 * ‖ξ - ξ_star‖)
      = (√2 * √2) * C * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) * ‖ξ - ξ_star‖ := by ring
    _ = (2 * C) * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) * ‖ξ - ξ_star‖ := by rw [hsq2]

private lemma isJointRangeInvariantOn_ftilAlphaOp_of_strip_diff {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
    {ξ_star ξ₀ : State3Alpha L lbar s}
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    {R₀ C ρ : ℝ} (hC_pos : 0 < C) (hρ_pos : 0 < ρ)
    (hρ_R₁ : ρ ≤ 2 * (R₀ / √2) / 3) (hρ_C₁ : ρ ≤ 1 / (4 * (2 * C)))
    (hξ₀ : ‖ξ₀ - ξ_star‖ < ρ / 2)
    (hdiff : ∀ ξ₁ ∈ closedBall (collapseState3AlphaCLM ξ₀) R₀,
      ∀ ξ₂ ∈ closedBall (collapseState3AlphaCLM ξ₀) R₀,
        ‖rangeInvarMap3 hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne) ξ₁ -
            rangeInvarMap3 hL hs (collapseState3AlphaCLM ξ₀) (hW_collapse hW_ne) ξ₂ -
            (ξ₁ - ξ₂)‖ ≤
          C * (‖ξ₁ - collapseState3AlphaCLM ξ₀‖ + ‖ξ₂ - collapseState3AlphaCLM ξ₀‖) *
            ‖ξ₁ - ξ₂‖) :
    Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
      (ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂)
      (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
      (penaltyOp3Alpha hL lbar s) (rangeInvarMap3Alpha hL hs ξ₀ hW_ne)
      (Metric.ball ξ_star ρ) ξ_star (1 / 2) := by
  let R₁ := R₀ / √2
  let C₁ := 2 * C
  have hC₁_pos : 0 < C₁ := mul_pos zero_lt_two hC_pos
  have hξs_dist : ‖ξ_star - ξ₀‖ < ρ / 2 := by simpa only [norm_sub_rev] using hξ₀
  have hcb_col : ∀ η : State3Alpha L lbar s, ‖η - ξ₀‖ ≤ R₁ →
      collapseState3AlphaCLM η ∈ closedBall (collapseState3AlphaCLM ξ₀) R₀ := fun η hη ↦ by
    rw [mem_closedBall, dist_eq_norm, ← map_sub]
    calc ‖collapseState3AlphaCLM (η - ξ₀)‖ ≤ √2 * ‖η - ξ₀‖ := norm_collapseState3AlphaCLM_le _
      _ ≤ √2 * R₁ := mul_le_mul_of_nonneg_left hη (Real.sqrt_nonneg _)
      _ = R₀ := by dsimp only [R₁]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have hξs_cb : collapseState3AlphaCLM ξ_star ∈ closedBall (collapseState3AlphaCLM ξ₀) R₀ :=
    hcb_col ξ_star (by dsimp only [R₁] at hρ_R₁ ⊢; linarith)
  refine Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn.of_basepoint
    (x₀ := ξ₀) (Metric.mem_ball_self hρ_pos)
    (fun ξ _ ↦ ftilAlphaOp_sub_eq_ftilAlphaLinCLM_rangeInvarMap3Alpha hL hl hs hα0 hα1 α₀ α_L
      f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ₀ hW_ne ξ)
    (fun ξ _ ↦ penaltyOp3Alpha_rangeInvarMap3Alpha hL hs ξ₀ hW_ne ξ) fun ξ hξ ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hξ
  have hξ_dist : ‖ξ - ξ₀‖ ≤ 3 * ρ / 2 := by
    have htri : ‖ξ - ξ₀‖ ≤ ‖ξ - ξ_star‖ + ‖ξ_star - ξ₀‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (ξ - ξ_star) (ξ_star - ξ₀)
    linarith
  have hξ_cb : collapseState3AlphaCLM ξ ∈ closedBall (collapseState3AlphaCLM ξ₀) R₀ :=
    hcb_col ξ (by dsimp only [R₁] at hρ_R₁ ⊢; linarith)
  have hquad := norm_rangeInvarMap3Alpha_step_le hL hs hW_ne hC_pos
    (hdiff (collapseState3AlphaCLM ξ) hξ_cb (collapseState3AlphaCLM ξ_star) hξs_cb)
  have hsum_le : C₁ * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) ≤ 1 / 2 := by
    have h1 : ‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖ ≤ 2 * ρ := by linarith [hξ_dist, hξs_dist]
    calc C₁ * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) ≤ C₁ * (2 * ρ) :=
          mul_le_mul_of_nonneg_left h1 hC₁_pos.le
      _ ≤ C₁ * (2 * (1 / (4 * C₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_C₁ zero_le_two) hC₁_pos.le
      _ = 1 / 2 := by field_simp [hC₁_pos.ne']; norm_num
  exact hquad.trans (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _))

/-- Uniform joint `(F̃^α, P₀^α)` range invariance on `Metric.ball ξ_star ρ` with contraction
factor `1 / 2` for every `ξ_star` and `ξ₀` sufficiently close to a regular reference state
`ξ_ref`, with radius `ρ₀ > 0` uniform in `α ∈ (0, 1)`, data, `ξ_star`, and `ξ₀`. -/
theorem exists_isJointRangeInvariantOn_ftilAlphaOp_around {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ_ref : State3Alpha L lbar s)
    (hW_ref : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ_ref + state3AlphaUm1 ξ_ref)
        (state3AlphaUp2 ξ_ref + state3AlphaUm2 ξ_ref) (state3AlphaEll ξ_ref) x ≠ 0)
    (hℓ_ref : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_ref) ⟨x, hx⟩ ∈ Ioo 0 lbar)
    (M₁ M₂ : ℝ≥0) :
    ∃ ρ₀ > 0, ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
      (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
      (ξ_star ξ₀ : State3Alpha L lbar s) {ρ : ℝ},
      0 < ρ → ρ ≤ ρ₀ → ‖ξ_star - ξ_ref‖ < ρ / 4 → ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      ∃ hW_ne : ∀ x ∈ Icc 0 L,
          stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0,
        Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
          (ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) (rangeInvarMap3Alpha hL hs ξ₀ hW_ne)
          (Metric.ball ξ_star ρ) ξ_star (1 / 2) := by
  obtain ⟨r_ref, hr_ref_pos, R₀, hR₀_pos, C, hC_pos, hdiff_around⟩ :=
    rangeInvarMap3_diff_est_around hL hl hs (collapseState3AlphaCLM ξ_ref) (hW_collapse hW_ref)
      (by simpa only [stripState3Ell_collapseState3AlphaCLM] using hℓ_ref) M₁ M₂
  let r₁ := r_ref / √2
  let R₁ := R₀ / √2
  let C₁ := 2 * C
  have hr₁_pos : 0 < r₁ := div_pos hr_ref_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hR₁_pos : 0 < R₁ := div_pos hR₀_pos (Real.sqrt_pos.mpr zero_lt_two)
  have hC₁_pos : 0 < C₁ := mul_pos zero_lt_two hC_pos
  refine ⟨min r₁ (min (2 * R₁ / 3) (1 / (4 * C₁))),
    lt_min hr₁_pos (lt_min (by positivity) (by positivity)),
    fun {α} hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ_star ξ₀ {ρ}
      hρ_pos hρ_le hξ_star hξ₀ hLip₁ hLip₂ ↦ ?_⟩
  have hρ_r₁ : ρ ≤ r₁ := hρ_le.trans (min_le_left _ _)
  have hρ_R₁ : ρ ≤ 2 * R₁ / 3 := hρ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_C₁ : ρ ≤ 1 / (4 * C₁) := hρ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hξ₀_ref_le : ‖ξ₀ - ξ_ref‖ ≤ r₁ := by
    have htri : ‖ξ₀ - ξ_ref‖ ≤ ‖ξ₀ - ξ_star‖ + ‖ξ_star - ξ_ref‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (ξ₀ - ξ_star) (ξ_star - ξ_ref)
    linarith
  have hcol_ref : ‖collapseState3AlphaCLM ξ₀ - collapseState3AlphaCLM ξ_ref‖ ≤ r_ref := by
    rw [← map_sub]
    calc ‖collapseState3AlphaCLM (ξ₀ - ξ_ref)‖ ≤ √2 * ‖ξ₀ - ξ_ref‖ :=
          norm_collapseState3AlphaCLM_le _
      _ ≤ √2 * r₁ := mul_le_mul_of_nonneg_left hξ₀_ref_le (Real.sqrt_nonneg _)
      _ = r_ref := by dsimp only [r₁]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have hL1_col : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (stripState3U1 (collapseState3AlphaCLM ξ₀))) q e2Plane) p)
      (closure (stripRect L 0 lbar)) := by
    simpa only [stripState3U1_collapseState3AlphaCLM] using hLip₁
  have hL2_col : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (stripState3U2 (collapseState3AlphaCLM ξ₀))) q e2Plane) p)
      (closure (stripRect L 0 lbar)) := by
    simpa only [stripState3U2_collapseState3AlphaCLM] using hLip₂
  obtain ⟨hW_col, hdiff⟩ := hdiff_around (collapseState3AlphaCLM ξ₀) hcol_ref hL1_col hL2_col
  have hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0 := by
    simpa only [stripState3U1_collapseState3AlphaCLM, stripState3U2_collapseState3AlphaCLM,
      stripState3Ell_collapseState3AlphaCLM] using hW_col
  exact ⟨hW_ne, isJointRangeInvariantOn_ftilAlphaOp_of_strip_diff hL hl hs hα0 hα1 α₀ α_L
    f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ hW_ne hC_pos hρ_pos hρ_R₁ hρ_C₁ hξ₀ hdiff⟩

/-- Noise-free convergence of penalized frozen Newton iteration for the repaired fractionally
regularised all-at-once operator `F̃^α` on `State3Alpha L lbar s` (`cor:convfrozenNewton_alpha`,
`fracCauchy.tex:1207–1214`, with the invariant ball centered at `ξ_star = ξ^{α,†}`). -/
theorem cor_convfrozenNewton_alpha_exact {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar) (l0_val : ℝ)
    (ξ_star : State3Alpha L lbar s)
    (hF : ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ_star = 0)
    (hP : penaltyOp3Alpha hL lbar s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (hW_star : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x ≠ 0)
    (hℓ_star : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_star) ⟨x, hx⟩ ∈ Ioo 0 lbar)
    (M₁ M₂ : ℝ≥0) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : State3Alpha L lbar s),
      ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      ∀ {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
        (∀ n, Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
          ξ₀ (dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂) ε hε n ∈
            Metric.ball ξ_star ρ) ∧
        Tendsto (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
          ξ₀ (dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂) ε hε)
          atTop (𝓝 ξ_star) := by
  obtain ⟨ρ₀, hρ₀, hrange_all⟩ :=
    exists_isJointRangeInvariantOn_ftilAlphaOp_around hL hl hs ξ_star hW_star hℓ_star M₁ M₂
  have hF_raw : ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L ξ_star =
      dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ :=
    sub_eq_zero.mp (by rwa [← ftilAlphaOp_def])
  refine ⟨ρ₀, hρ₀, fun {ρ} hρ ξ₀ hξ₀ hLip₁ hLip₂ {ε} hε hε_lim ↦ ?_⟩
  obtain ⟨hW_ne, hr_op⟩ := hrange_all hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ_star ξ₀
    hρ.1 hρ.2.le
    (by simpa only [sub_self, norm_zero] using div_pos hρ.1 (by norm_num : (0 : ℝ) < 4))
    hξ₀ hLip₁ hLip₂
  have hker := (Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff _ _).mp
    (ker_ftilAlphaLinCLM_inf_ker_penaltyOp3Alpha_eq_bot hL hl hs hα0 hα1 hα₀ hαL ξ₀ hW_ne)
  have hr := isJointRangeInvariantOn_ftilAlphaRawOp_of_ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L hr_op
  exact Optimization.RangeInvarianceNewton.tendsto_frozenNewtonPenaltyIter_exact hr hF_raw hP
    (by norm_num) (by norm_num) (by linarith) hker hε hε_lim

private lemma tendsto_div_pos_nhdsWithin {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ' : ℝ ↦ δ' / c) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun _ h ↦ div_pos h hc⟩
  have hc0 : ContinuousAt (fun δ' : ℝ ↦ δ' / c) 0 := (continuous_id.div_const c).continuousAt
  simpa only [zero_div] using hc0.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_pos_nhdsWithin {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ ↦ c * δ) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun _ h ↦ mul_pos hc h⟩
  have hc0 : ContinuousAt (fun δ : ℝ ↦ c * δ) 0 := (continuous_const.mul continuous_id).continuousAt
  simpa only [mul_zero] using hc0.tendsto.mono_left nhdsWithin_le_nhds

private lemma noisy_dataVec3Alpha_scaled {L lbar : ℝ} (hL : 0 < L)
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
    {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 L}
    (hnoise : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - g₂‖ ^ 2) ≤ δ)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : max 1 ‖invSqrtNegLapXIntervalCLM hL‖ ≤ c) :
    ∀ᶠ δ' in nhdsWithin 0 (Ioi 0),
      ‖dataVec3Alpha L lbar hL (f₁δ (δ' / c)) (g₁δ (δ' / c)) (f₂δ (δ' / c)) (g₂δ (δ' / c))
          h2P₁ h2M₁ h2P₂ h2M₂ -
        dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂‖ ≤ δ' := by
  filter_upwards [(tendsto_div_pos_nhdsWithin hc_pos).eventually hnoise] with δ' hδ'
  calc ‖dataVec3Alpha L lbar hL (f₁δ (δ' / c)) (g₁δ (δ' / c)) (f₂δ (δ' / c)) (g₂δ (δ' / c))
          h2P₁ h2M₁ h2P₂ h2M₂ -
        dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂‖
      ≤ max 1 ‖invSqrtNegLapXIntervalCLM hL‖ *
          √(‖f₁δ (δ' / c) - f₁‖ ^ 2 + ‖g₁δ (δ' / c) - g₁‖ ^ 2 +
            ‖f₂δ (δ' / c) - f₂‖ ^ 2 + ‖g₂δ (δ' / c) - g₂‖ ^ 2) :=
        norm_dataVec3Alpha_sub_le hL f₁ _ g₁ _ f₂ _ g₂ _ h2P₁ h2M₁ h2P₂ h2M₂
    _ ≤ c * (δ' / c) := mul_le_mul hc_le hδ' (by positivity) hc_pos.le
    _ = δ' := mul_div_cancel₀ δ' hc_pos.ne'

private lemma stopping_rule_div_scaled {c ε₀ θ : ℝ} (hc : 0 < c) {n_star : ℝ → ℕ}
    (hδ_stop : Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Tendsto (fun δ' ↦ δ' ^ 2 / (ε₀ * θ ^ (n_star (δ' / c) - 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hcomp := (hδ_stop.comp (tendsto_div_pos_nhdsWithin hc)).const_mul (c ^ 2)
  rw [mul_zero] at hcomp
  refine hcomp.congr fun δ' ↦ ?_
  dsimp only [Function.comp_def]
  field_simp [hc.ne']

/-- Noisy convergence of penalized frozen Newton iteration for `F̃^α` under a geometric
regularization schedule `ε n = ε₀ * θ ^ n` and the stopping rule `n_*(δ)`
(`cor:convfrozenNewton_alpha`, `fracCauchy.tex:1207–1214`, with the invariant ball centered at
`ξ_star = ξ^{α,†}`). -/
theorem cor_convfrozenNewton_alpha_noisy_geom {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (hs : 3 < s) {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar) (l0_val : ℝ)
    (ξ_star : State3Alpha L lbar s)
    (hF : ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ_star = 0)
    (hP : penaltyOp3Alpha hL lbar s ξ_star = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (hW_star : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ_star + state3AlphaUm1 ξ_star)
        (state3AlphaUp2 ξ_star + state3AlphaUm2 ξ_star) (state3AlphaEll ξ_star) x ≠ 0)
    (hℓ_star : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_star) ⟨x, hx⟩ ∈ Ioo 0 lbar)
    (M₁ M₂ : ℝ≥0) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : State3Alpha L lbar s),
      ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      ∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (_hθ₁ : θ < 1)
        {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 L},
        (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
          √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - g₂‖ ^ 2) ≤ δ) →
        ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
          Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∀ n ≤ n_star δ,
            Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L)
              (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
              (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
              ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2M₁ h2P₂ h2M₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                Metric.ball ξ_star ρ) ∧
          Tendsto (fun δ ↦ Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
              (ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L)
              (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
              (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
              ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2M₁ h2P₂ h2M₂)
              (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ))
            (nhdsWithin 0 (Ioi 0)) (𝓝 ξ_star) := by
  obtain ⟨ρ₀, hρ₀, hrange_all⟩ :=
    exists_isJointRangeInvariantOn_ftilAlphaOp_around hL hl hs ξ_star hW_star hℓ_star M₁ M₂
  have hF_raw : ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L ξ_star =
      dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ :=
    sub_eq_zero.mp (by rwa [← ftilAlphaOp_def])
  let c : ℝ := max 1 ‖invSqrtNegLapXIntervalCLM hL‖
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_div := tendsto_div_pos_nhdsWithin hc_pos
  have ht_mul := tendsto_mul_pos_nhdsWithin hc_pos
  refine ⟨ρ₀, hρ₀, fun {ρ} hρ ξ₀ hξ₀ hLip₁ hLip₂ {ε₀ θ} hε₀ hθ₀ hθ₁
    {f₁δ g₁δ f₂δ g₂δ} hnoise {n_star} hn_top hδ_stop ↦ ?_⟩
  obtain ⟨hW_ne, hr_op⟩ := hrange_all hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ_star ξ₀
    hρ.1 hρ.2.le
    (by simpa only [sub_self, norm_zero] using div_pos hρ.1 (by norm_num : (0 : ℝ) < 4))
    hξ₀ hLip₁ hLip₂
  have hker := (Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff _ _).mp
    (ker_ftilAlphaLinCLM_inf_ker_penaltyOp3Alpha_eq_bot hL hl hs hα0 hα1 hα₀ hαL ξ₀ hW_ne)
  have hr := isJointRangeInvariantOn_ftilAlphaRawOp_of_ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L hr_op
  have hnoisy_le := noisy_dataVec3Alpha_scaled hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ hnoise hc_pos
    (le_refl c)
  have hstop' := stopping_rule_div_scaled hc_pos hδ_stop
  have hgeom :=
    Optimization.RangeInvarianceNewton.tendsto_frozenNewtonPenaltyIter_noisy_geom hr hF_raw hP
      (by norm_num) (by norm_num) (x₀ := ξ₀) (by linarith) hker hε₀ hθ₀ hθ₁
      (h_noisy := fun δ' ↦
        dataVec3Alpha L lbar hL (f₁δ (δ' / c)) (g₁δ (δ' / c)) (f₂δ (δ' / c)) (g₂δ (δ' / c))
          h2P₁ h2M₁ h2P₂ h2M₂)
      (hnoisy_le.mono fun δ' hδ' ↦ by convert hδ') (hn_top.comp ht_div) hstop'
  refine ⟨?_, ?_⟩
  · filter_upwards [ht_mul.eventually hgeom.1] with δ hδ
    simpa only [Function.comp_def, mul_div_cancel_left₀ _ hc_pos.ne'] using hδ
  · refine (hgeom.2.comp ht_mul).congr fun δ ↦ ?_
    simp only [Function.comp_def, mul_div_cancel_left₀ _ hc_pos.ne']

end Papers.arxiv_2309_13617
