module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Photios A. Stavrou, Yanina Shkel, Marios
   Kountouris, "Indirect Rate Distortion Functions with $f$-Separable Distortion Criterion",
   arXiv:2305.10549 (v1), https://arxiv.org/abs/2305.10549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10549.Defs
public import PaperLib.InformationTheory.RateDistortion.CodingTheorem

/-!
# Single-Letter Characterization of Operational `$f$-Separable` Indirect RDFs

Formalizes Sections III and IV of Stavrou, Shkel, and Kountouris (`arXiv:2305.10549v1`):
- **Section III** (Eqs. (6)–(11)): prior-work equivalences between average and excess-distortion
  rate-distortion functions in the separable direct, separable indirect, and `$f$-separable`
  direct regimes.
- **Lemma 1** (`\label{lemma:char_excess_dist}`, Eq. (14)):
  `\hat{ℐ}_{f, d}(D) = \hat{ℐ}_{\bar{d}}(f(D))` under excess distortion for any continuous,
  strictly increasing `f` on `[0, ∞)` and `D ≥ 0`.
- **Assumptions `(A1)`–`(A3)`**: i.i.d. finite-alphabet
  source with bounded non-negative single-letter distortion (`IidFiniteSourceAssumptions`).
- **Corollary 1** (`\label{cor:char_excess_dist}`, Eq. (15)):
  `\hat{ℐ}_{f, d}(D) = \hat{ℐ}_{\bar{d}}(f(D)) = \hat{ℛ}_{f, \hat{d}}(D) =`
  `\hat{ℛ}_{\tilde{d}}(f(D))`.
- **Lemma 2** (`\label{lemma:A1}`, Eq. (20)): eventual uniform upper boundedness of `{d^n}`
  implies excess-distortion achievability entails average-distortion achievability.
- **Theorem 1** (`\label{theorem:multi_char}`, Eqs. (19)–(21)): single-letter characterization of
  the `$f$-separable` iRDF under average distortion:
  `ℐ_{f, d}(D) = ℐ_{\bar{d}}(f(D)) = \hat{ℐ}_{f, d}(D) = ℛ_{f, \hat{d}}(D) = ℛ_{\tilde{d}}(f(D))`
  (in nats and bits, plus `= ⊤` below `D_min`).
- **Corollary 2** (`\label{lemma:implicit_sol}`, Eqs. (22)–(23)): Blahut–Arimoto / KKT implicit
  optimal test-channel and parametric rate equations when `D_min < f(D)` and `ℐ_{f, d}(D) > 0`.
-/

namespace Papers.arxiv_2305_10549

open Filter InformationTheory Set
open scoped Topology

public section

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h1 := μ.tsum_coe
  rw [tsum_fintype] at h1
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top μ a, h1, ENNReal.toReal_one]

/-! ### Section III: Prior-Work Equivalences (Eqs. (6)–(8)) -/

/-- **Eq. (6)**: for finite alphabets and bounded distortion, classical
separable direct RDF coincides under average and excess-distortion constraints. -/
theorem sepDirectRDF_eq_sepDirectExcessRDF {Z Y : Type*} [Fintype Z] [Finite Y] [Nonempty Y]
    (q : PMF Z) (d : Z → Y → ℝ) (D : ℝ) :
    sepDirectRDF q d D = sepDirectExcessRDF q d D := by
  rw [sepDirectRDF_def, sepDirectExcessRDF_def]
  exact opDirectRDF_eq_opDirectExcessRDF q d D

/-- **Eq. (7)** (`\label{eq:irdf_main}`, Dobrushin–Tsybakov 1962): for finite-alphabet i.i.d.
sources with `minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d) ≤ D`, the
separable indirect RDF equals the direct Shannon RDF of `p_Z` under `indirectAmendedDist p d`. -/
theorem sepIndirectRDF_eq_rateDistortion {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    [Nonempty Y] (p : PMF (X × Z)) (d : X → Y → ℝ) {D : ℝ}
    (hD : minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p d) ≤ D) :
    sepIndirectRDF p d D =
      (rateDistortion (p.map Prod.snd) (indirectAmendedDist p d) D : EReal) := by
  rw [sepIndirectRDF_def]
  exact opIndirectRDF_eq_rateDistortion p d hD

/-- **Eq. (8)** (`\label{eq:irdf_eqv}`, Kostina–Verdú 2016): for finite-alphabet i.i.d. sources,
the separable indirect RDF coincides under average and excess-distortion constraints. -/
theorem sepIndirectRDF_eq_sepIndirectExcessRDF {X Z Y : Type*} [Fintype X] [Fintype Z] [Finite Y]
    [Nonempty Y] (p : PMF (X × Z)) (d : X → Y → ℝ) (D : ℝ) :
    sepIndirectRDF p d D = sepIndirectExcessRDF p d D := by
  rw [sepIndirectRDF_def, sepIndirectExcessRDF_def]
  exact opIndirectRDF_eq_opIndirectExcessRDF p d D

/-! ### Lemma 1: Excess-Distortion Reduction -/

/-- Operational excess-distortion achievability equivalence between `fSepDist f d` at threshold `D`
and `separableBlockDistortion n (barDist f d)` at threshold `f D`. -/
theorem isIndirectExcessAchievable_fSepDist_iff_barDist {X Z Y : Type*} [Fintype X] [Fintype Z]
    (p : PMF (X × Z)) {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    (R : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    IsIndirectExcessAchievable p (fSepDist f d) R D ↔
      IsIndirectExcessAchievable p (fun n ↦ separableBlockDistortion n (barDist f d)) R (f D) := by
  constructor
  · intro h
    obtain ⟨hR0, h⟩ := h
    refine ⟨hR0, fun δ hδ ↦ ?_⟩
    have hcontD : ContinuousWithinAt f (Ici 0) D := hf_cont D hD
    rw [Metric.continuousWithinAt_iff] at hcontD
    obtain ⟨η, hη, hball⟩ := hcontD δ hδ
    let γ : ℝ := η / 2
    have hγ : 0 < γ := half_pos hη
    have hDγ_nn : 0 ≤ D + γ := by linarith
    have hf_ub : f (D + γ) ≤ f D + δ := by
      have hdist : dist (D + γ) D < η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ]
        exact half_lt_self hη
      have hfdist := hball hDγ_nn hdist
      rw [Real.dist_eq] at hfdist
      linarith [(le_abs_self (f (D + γ) - f D)).trans_lt hfdist]
    obtain ⟨M, C, hM, hRlim, hprob⟩ := h γ hγ
    refine ⟨M, C, hM, hRlim, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob ?_ ?_
    · exact Eventually.of_forall fun n ↦ indirectExcessProb_nonneg p _ (f D + δ) (C n)
    · refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
      rw [indirectExcessProb_def, indirectExcessProb_def]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        have hbar_fun : barDist f d = fun x y ↦ f (d x y) :=
          funext fun x ↦ funext fun y ↦ barDist_def f d x y
        rw [hbar_fun] at h1
        rw [lt_fSepDist_iff hf_cont hf_mono hd hn hDγ_nn]
        exact hf_ub.trans_lt h1
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  · intro h
    obtain ⟨hR0, h⟩ := h
    refine ⟨hR0, fun γ hγ ↦ ?_⟩
    have hDγ_nn : 0 ≤ D + γ := by linarith
    let δ : ℝ := f (D + γ) - f D
    have hδ : 0 < δ := sub_pos.mpr ((hf_mono.lt_iff_lt hD hDγ_nn).mpr (by linarith))
    obtain ⟨M, C, hM, hRlim, hprob⟩ := h δ hδ
    refine ⟨M, C, hM, hRlim, ?_⟩
    refine hprob.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    rw [indirectExcessProb_def, indirectExcessProb_def]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hev : (f D + δ < separableBlockDistortion n (barDist f d)
          (fun i ↦ (w i).1) ((C n).reconstruct fun i ↦ (w i).2)) ↔
        (D + γ < fSepDist f d n (fun i ↦ (w i).1) ((C n).reconstruct fun i ↦ (w i).2)) := by
      have hsum : f D + δ = f (D + γ) := by dsimp [δ]; ring
      have hbar_fun : barDist f d = fun x y ↦ f (d x y) :=
        funext fun x ↦ funext fun y ↦ barDist_def f d x y
      rw [hsum, hbar_fun, lt_fSepDist_iff hf_cont hf_mono hd hn hDγ_nn]
    by_cases h1 : f D + δ < separableBlockDistortion n (barDist f d)
        (fun i ↦ (w i).1) ((C n).reconstruct fun i ↦ (w i).2)
    · simp [h1, hev.mp h1]
    · have h2 : ¬ (D + γ < fSepDist f d n (fun i ↦ (w i).1)
          ((C n).reconstruct fun i ↦ (w i).2)) := fun h' ↦ h1 (hev.mpr h')
      simp [h1, h2]

/-- **Lemma 1** (`\label{lemma:char_excess_dist}`, Eq. (14)): for any non-negative single-letter
distortion `d`, continuous strictly increasing `f` on `[0, ∞)`, and `D ≥ 0`, the `$f$-separable`
excess-distortion iRDF equals the separable excess-distortion iRDF under `\bar{d} = f ∘ d` at
distortion level `f(D)`:
`\hat{ℐ}_{f, d}(D) = \hat{ℐ}_{\bar{d}}(f(D))`. -/
theorem fSepIndirectExcessRDF_eq_sepIndirectExcessRDF_barDist {X Z Y : Type*} [Fintype X]
    [Fintype Z] (p : PMF (X × Z)) {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D) :
    fSepIndirectExcessRDF p f d D = sepIndirectExcessRDF p (barDist f d) (f D) := by
  rw [fSepIndirectExcessRDF_def, sepIndirectExcessRDF_def,
    opIndirectExcessRDF_def, opIndirectExcessRDF_def]
  congr 1
  ext R
  simp only [Set.mem_image, Set.mem_ofPred_eq,
    isIndirectExcessAchievable_fSepDist_iff_barDist p hd hf_cont hf_mono _ hD]

/-- **Eq. (10)** (`\label{eq:fsep_avg_max}`, Shkel–Verdú 2018): direct `$f$-separable`
excess-distortion RDF reduces to separable direct excess-distortion RDF under `\bar{d} = f ∘ d`. -/
theorem fSepDirectExcessRDF_eq_sepDirectExcessRDF_barDist {Z Y : Type*} [Fintype Z]
    (q : PMF Z) {d : Z → Y → ℝ} (hd : ∀ z y, 0 ≤ d z y) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D) :
    fSepDirectExcessRDF q f d D = sepDirectExcessRDF q (barDist f d) (f D) := by
  rw [fSepDirectExcessRDF_def, opDirectExcessRDF_eq_opIndirectExcessRDF_diagPMF,
    sepDirectExcessRDF_def, opDirectExcessRDF_eq_opIndirectExcessRDF_diagPMF,
    ← fSepIndirectExcessRDF_def, ← sepIndirectExcessRDF_def]
  exact fSepIndirectExcessRDF_eq_sepIndirectExcessRDF_barDist (diagPMF q) hd hf_cont hf_mono hD

/-! ### Assumptions `(A1)`–`(A3)` & Corollary 1 -/

/-- **Assumptions `(A1)`–`(A3)`**:
- `(A1)` the joint source `(X^n, Z^n)` follows the i.i.d. product law `iidProdLaw n p`;
- `(A2)` the single-letter distortion `d : X → Y → ℝ` is non-negative and uniformly bounded above
  (`max_{(x, \hat{x})} d(x, \hat{x}) < ∞`);
- `(A3)` the source, observation, and reconstruction alphabets `X, Z, Y` are finite with
  `Nonempty Y`. -/
structure IidFiniteSourceAssumptions (X Z Y : Type*) [Fintype X] [Fintype Z] [Fintype Y]
    (p : PMF (X × Z)) (d : X → Y → ℝ) : Prop where
  /-- Non-negativity of the single-letter distortion `d(x, \hat{x}) ≥ 0`. -/
  nonneg_dist : ∀ x y, 0 ≤ d x y
  /-- Finite maximum single-letter distortion `d(x, \hat{x}) ≤ Δ` (Assumption `(A2)`). -/
  bounded_dist : ∃ Δ : ℝ, ∀ x y, d x y ≤ Δ
  /-- Non-emptiness of the reconstruction alphabet `\hat{𝒳}` (Assumption `(A3)`). -/
  nonempty_reconstruct : Nonempty Y

private lemma nonempty_fst_of_pmf {X Z : Type*} (p : PMF (X × Z)) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := p.tsum_coe
  have hempty : IsEmpty (X × Z) := ⟨fun w ↦ h.false w.1⟩
  rw [tsum_empty] at h1
  exact zero_ne_one h1

private lemma abs_barDist_le {X Y : Type*} {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) {Δ : ℝ} (hdΔ : ∀ x y, d x y ≤ Δ) (x : X) (y : Y) :
    |barDist f d x y| ≤ max |f 0| |f Δ| := by
  rw [barDist_def]
  have hΔ : 0 ≤ Δ := (hd x y).trans (hdΔ x y)
  have hlow : f 0 ≤ f (d x y) := hf_mono.monotoneOn le_rfl (hd x y) (hd x y)
  have hhigh : f (d x y) ≤ f Δ := hf_mono.monotoneOn (hd x y) hΔ (hdΔ x y)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_abs_le (f 0), le_max_left |f 0| |f Δ|]
  · linarith [le_abs_self (f Δ), le_max_right |f 0| |f Δ|]

private lemma directExcessProb_congr_of_support {Z Y : Type*} [Fintype Z] (q : PMF Z)
    {d₁ d₂ : Z → Y → ℝ} (hsupp : ∀ z, q z ≠ 0 → ∀ y, d₁ z y = d₂ z y)
    {n M : ℕ} (D : ℝ) (C : LossySourceCode Z Y n M) :
    directExcessProb q (separableBlockDistortion n d₁) D C =
      directExcessProb q (separableBlockDistortion n d₂) D C := by
  rw [directExcessProb_def, directExcessProb_def]
  refine Finset.sum_congr rfl fun zVec _ ↦ ?_
  by_cases hall : ∀ i : Fin n, q (zVec i) ≠ 0
  · have hdist : separableBlockDistortion n d₁ zVec (C.reconstruct zVec) =
        separableBlockDistortion n d₂ zVec (C.reconstruct zVec) := by
      simp only [separableBlockDistortion_def]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hsupp (zVec i) (hall i) _
    rw [hdist]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    rw [toReal_iidProdLaw_apply]
    have hp : ∏ i : Fin n, (q (zVec i)).toReal = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp [hp]

private lemma opDirectExcessRDF_congr_of_support {Z Y : Type*} [Fintype Z] (q : PMF Z)
    {d₁ d₂ : Z → Y → ℝ} (hsupp : ∀ z, q z ≠ 0 → ∀ y, d₁ z y = d₂ z y) (D : ℝ) :
    opDirectExcessRDF q (fun n ↦ separableBlockDistortion n d₁) D =
      opDirectExcessRDF q (fun n ↦ separableBlockDistortion n d₂) D := by
  rw [opDirectExcessRDF_def, opDirectExcessRDF_def]
  congr 2
  ext R
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isDirectExcessAchievable_def,
    isDirectExcessAchievable_def]
  simp_rw [directExcessProb_congr_of_support q hsupp]

/-- **Corollary 1** (`\label{cor:char_excess_dist}`, Eq. (15)): under Assumptions `(A1)`–`(A3)`,
for any continuous strictly increasing `f` on `[0, ∞)` and `D ≥ 0`,
`\hat{ℐ}_{f, d}(D) = \hat{ℐ}_{\bar{d}}(f(D)) = \hat{ℛ}_{f, \hat{d}}(D) = \hat{ℛ}_{\tilde{d}}(f(D))`.
-/
theorem fSepIndirectExcessRDF_chain {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    {p : PMF (X × Z)} {d : X → Y → ℝ} (hA : IidFiniteSourceAssumptions X Z Y p d)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D) :
    fSepIndirectExcessRDF p f d D = sepIndirectExcessRDF p (barDist f d) (f D) ∧
      sepIndirectExcessRDF p (barDist f d) (f D) =
        fSepDirectExcessRDF (p.map Prod.snd) f (hatDist p f d) D ∧
      fSepDirectExcessRDF (p.map Prod.snd) f (hatDist p f d) D =
        sepDirectExcessRDF (p.map Prod.snd) (tildeDist p f d) (f D) := by
  have : Nonempty X := nonempty_fst_of_pmf p
  obtain ⟨Δ, hdΔ⟩ := hA.bounded_dist
  let B : ℝ := max |f 0| |f Δ|
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hbar_B : ∀ x y, |barDist f d x y| ≤ B := abs_barDist_le hf_mono hA.nonneg_dist hdΔ
  have h1 : fSepIndirectExcessRDF p f d D = sepIndirectExcessRDF p (barDist f d) (f D) :=
    fSepIndirectExcessRDF_eq_sepIndirectExcessRDF_barDist p hA.nonneg_dist hf_cont hf_mono hD
  have h3 : fSepDirectExcessRDF (p.map Prod.snd) f (hatDist p f d) D =
      sepDirectExcessRDF (p.map Prod.snd) (tildeDist p f d) (f D) := by
    rw [fSepDirectExcessRDF_eq_sepDirectExcessRDF_barDist (p.map Prod.snd)
      (hatDist_nonneg p hf_mono hA.nonneg_dist) hf_cont hf_mono hD,
      sepDirectExcessRDF_def, sepDirectExcessRDF_def]
    exact opDirectExcessRDF_congr_of_support (p.map Prod.snd)
      (fun _ hz y ↦ barDist_hatDist_eq_tildeDist p hf_cont hf_mono hA.nonneg_dist hz y) (f D)
  have htilde_eq : tildeDist p f d = indirectAmendedDist p (barDist f d) := by
    ext z y
    exact tildeDist_def p f d z y
  have h23 : sepIndirectExcessRDF p (barDist f d) (f D) =
      sepDirectExcessRDF (p.map Prod.snd) (tildeDist p f d) (f D) := by
    rw [sepIndirectExcessRDF_def, sepDirectExcessRDF_def, htilde_eq]
    exact opIndirectExcessRDF_separable_eq_opDirectExcessRDF_map_snd p hB hbar_B (f D)
  exact ⟨h1, h23.trans h3.symm, h3⟩

/-! ### Lemma 2 & Theorem 1 -/

/-- **Lemma 2** (`\label{lemma:A1}`, Eq. (20)): if `{d^n}` is eventually uniformly bounded above
(`limsup_{n → ∞} sup_{(x^n, \hat{x}^n)} d^n(x^n, \hat{x}^n) ≤ Δ`), then excess-distortion
achievability implies average-distortion achievability. -/
theorem isPaperIndirectAvgAchievable_of_isPaperIndirectExcessAchievable {X Z Y : Type*}
    [Fintype X] [Fintype Z] (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) {Δ : ℝ}
    (hΔ : ∀ᶠ n in atTop, ∀ x y, dSeq n x y ≤ Δ) {R D : ℝ}
    (h : IsPaperIndirectExcessAchievable p dSeq R D) :
    IsPaperIndirectAvgAchievable p dSeq R D := by
  rw [isPaperIndirectAvgAchievable_def]
  rw [isPaperIndirectExcessAchievable_def] at h
  exact isIndirectAvgAchievable_of_isIndirectExcessAchievable p dSeq hΔ h

private noncomputable def condXPMF {X Z : Type*} [Fintype X] [Nonempty X] (p : PMF (X × Z))
    (z : Z) : PMF X := by
  classical
  by_cases hz : (p.map Prod.snd) z = 0
  · exact PMF.pure (Classical.arbitrary X)
  · refine ⟨fun x : X ↦ p (x, z) / (p.map Prod.snd) z, ?_⟩
    have hsum : ∑ x : X, p (x, z) = (p.map Prod.snd) z := by
      rw [PMF.map_apply,
        tsum_eq_sum (s := Finset.univ.image fun x : X ↦ (x, z)) fun w hw ↦ ?_,
        Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)]
      · simp
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hw
        have hne : z ≠ w.2 := fun h ↦ hw w.1 (Prod.ext rfl h)
        simp [hne]
    have hsum1 : ∑ x : X, p (x, z) / (p.map Prod.snd) z = 1 := by
      rw [← ENNReal.sum_div, hsum, ENNReal.div_self hz (PMF.apply_ne_top _ z)]
    have hhs := hasSum_fintype (fun x : X ↦ p (x, z) / (p.map Prod.snd) z)
    rwa [hsum1] at hhs

private lemma toReal_mul_condXPMF {X Z : Type*} [Fintype X] [Nonempty X] (p : PMF (X × Z))
    (x : X) (z : Z) :
    ((p.map Prod.snd) z).toReal * (condXPMF p z x).toReal = (p (x, z)).toReal := by
  classical
  by_cases hz : (p.map Prod.snd) z = 0
  · have hpxz : p (x, z) = 0 := by
      have hle : p (x, z) ≤ (p.map Prod.snd) z := by
        rw [PMF.map_apply]
        exact (by simp : p (x, z) ≤ if z = (x, z).2 then p (x, z) else 0).trans
          (le_tsum (fun w : X × Z ↦ if z = w.2 then p w else 0) (x, z))
      exact nonpos_iff_eq_zero.mp (hz ▸ hle)
    simp [condXPMF, hz, hpxz]
  · have hcond : (condXPMF p z : X → ENNReal) = fun x : X ↦ p (x, z) / (p.map Prod.snd) z :=
      congrArg Subtype.val (show condXPMF p z = _ by unfold condXPMF; exact dite_eq_right hz)
    have hcondx : condXPMF p z x = p (x, z) / (p.map Prod.snd) z := congrFun hcond x
    rw [hcondx, ENNReal.toReal_div, mul_div_cancel₀ _
      (ENNReal.toReal_pos hz (PMF.apply_ne_top _ z)).ne']

private lemma sum_condXPMF_mul_barDist {X Z Y : Type*} [Fintype X] [Nonempty X]
    (p : PMF (X × Z)) (f : ℝ → ℝ) (d : X → Y → ℝ) {z : Z} (hz : (p.map Prod.snd) z ≠ 0)
    (y : Y) :
    ∑ x : X, (condXPMF p z x).toReal * barDist f d x y = tildeDist p f d z y := by
  have hz_pos : 0 < ((p.map Prod.snd) z).toReal :=
    ENNReal.toReal_pos hz (PMF.apply_ne_top _ z)
  apply mul_left_cancel₀ hz_pos.ne'
  rw [Finset.mul_sum, tildeDist_def, toReal_map_snd_mul_indirectAmendedDist]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, toReal_mul_condXPMF]

private lemma piSplit_toReal_dep {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → PMF α) (i : ι) (a : α) (rest : {k : ι // k ≠ i} → α) :
    (PMF.pi μ ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal
  rw [hk]

private lemma sum_pi_eval_mul_dep {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) (g : α → ℝ) (i : ι) :
    (∑ w : ι → α, (PMF.pi μ w).toReal * g (w i)) = ∑ a : α, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i} → α),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal_dep μ i a rest]
      ring
  simp_rw [hterm, ← Finset.mul_sum,
    sum_pmf_toReal_eq_one (PMF.pi fun k : {k // k ≠ i} ↦ μ k.1), mul_one]

private lemma sum_pi_pair_mul_dep {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) {i j : ι} (hne : j ≠ i) (G : α → α → ℝ) :
    (∑ w : ι → α, (PMF.pi μ w).toReal * G (w i) (w j)) =
      ∑ a : α, ∑ b : α, (μ i a).toReal * (μ j b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  let j₀ : {k : ι // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {k : ι // k ≠ i} → α),
      (PMF.pi μ (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) i) (eqv1 (a, rest) j) =
        (μ i a).toReal *
          ((PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) i = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) j = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal_dep μ i a rest]
      ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {k : ι // k ≠ i} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {k : ι // k ≠ i} → α,
      (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ j b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {u // u ≠ j₀} → α),
        (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) (eqv2 (b, rest2))).toReal *
            G a (eqv2 (b, rest2) j₀) =
          ((μ j b).toReal * G a b) *
            (PMF.pi (fun u : {u // u ≠ j₀} ↦ μ u.1.1) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal_dep (fun k : {k // k ≠ i} ↦ μ k.1) j₀ b rest2]
        dsimp [j₀]
        ring
    simp_rw [hs2, ← Finset.mul_sum,
      sum_pmf_toReal_eq_one (PMF.pi fun u : {u // u ≠ j₀} ↦ μ u.1.1), mul_one]
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq_dep {X : Type*} [Fintype X] (n : ℕ) (μ : Fin n → PMF X)
    {g : Fin n → X → ℝ} (hmean : ∀ i : Fin n, ∑ x : X, (μ i x).toReal * g i x = 0) :
    (∑ xVec : Fin n → X, (PMF.pi μ xVec).toReal * (∑ i : Fin n, g i (xVec i)) ^ 2) =
      ∑ i : Fin n, ∑ x : X, (μ i x).toReal * (g i x) ^ 2 := by
  have hexp : ∀ xVec : Fin n → X,
      (PMF.pi μ xVec).toReal * (∑ i : Fin n, g i (xVec i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (PMF.pi μ xVec).toReal * (g i (xVec i) * g j (xVec j)) :=
    fun xVec ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hpair : ∀ j : Fin n,
      (∑ xVec : Fin n → X, (PMF.pi μ xVec).toReal * (g i (xVec i) * g j (xVec j))) =
        if j = i then ∑ x : X, (μ i x).toReal * (g i x) ^ 2 else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, ← sq]
      exact sum_pi_eval_mul_dep μ (fun x ↦ (g j x) ^ 2) j
    · simp only [hji, ↓reduceIte]
      rw [sum_pi_pair_mul_dep μ hji (fun a b ↦ g i a * g j b)]
      have hfac : ∀ a : X, (∑ b : X, (μ i a).toReal * (μ j b).toReal * (g i a * g j b)) =
          ((μ i a).toReal * g i a) * ∑ b : X, (μ j b).toReal * g j b := fun a ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hfac, ← Finset.sum_mul, hmean j, mul_zero]
  simp_rw [hpair]
  rw [Finset.sum_ite_eq' Finset.univ i (fun _ ↦ ∑ x : X, (μ i x).toReal * (g i x) ^ 2)]
  simp [Finset.mem_univ]

private lemma one_sub_indirectExcessProb_barDist_tendsto_zero_of_lt_min {X Z Y : Type*}
    [Fintype X] [Fintype Z] [Fintype Y] [Nonempty Y] {p : PMF (X × Z)} {d : X → Y → ℝ}
    (hA : IidFiniteSourceAssumptions X Z Y p d) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D)
    (hD_lt : f D < minExpectedDistortion (p.map Prod.snd) (tildeDist p f d)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z Y n (M n)),
      Tendsto (fun n : ℕ ↦
        1 - indirectExcessProb p (separableBlockDistortion n (barDist f d))
          (f (D + γ)) (C n)) atTop (nhds 0) := by
  classical
  have : Nonempty X := nonempty_fst_of_pmf p
  obtain ⟨Δ, hdΔ⟩ := hA.bounded_dist
  let B : ℝ := max |f 0| |f Δ|
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hbar_B : ∀ x y, |barDist f d x y| ≤ B := abs_barDist_le hf_mono hA.nonneg_dist hdΔ
  have htilde_B : ∀ z y, |tildeDist p f d z y| ≤ B := fun z y ↦ by
    rw [tildeDist_def]
    exact abs_indirectAmendedDist_le_const p hB hbar_B z y
  let Dmin : ℝ := minExpectedDistortion (p.map Prod.snd) (tildeDist p f d)
  let minTilde : Z → ℝ := fun z ↦
    Finset.univ.inf' Finset.univ_nonempty (fun y : Y ↦ tildeDist p f d z y)
  have hminTilde_le : ∀ z y, minTilde z ≤ tildeDist p f d z y := fun z y ↦
    Finset.inf'_le _ (Finset.mem_univ y)
  have hminTilde_B : ∀ z, |minTilde z| ≤ B := fun z ↦ by
    obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun y : Y ↦ tildeDist p f d z y)
    have heq : minTilde z = tildeDist p f d z y₀ := hy₀
    rw [heq]
    exact htilde_B z y₀
  have hmean_minTilde : ∑ z : Z, ((p.map Prod.snd) z).toReal * minTilde z = Dmin :=
    (minExpectedDistortion_def (p.map Prod.snd) (tildeDist p f d)).symm
  have hcontD : ContinuousWithinAt f (Ici 0) D := hf_cont D hD
  rw [Metric.continuousWithinAt_iff] at hcontD
  obtain ⟨η, hη, hball⟩ := hcontD ((Dmin - f D) / 2) (half_pos (sub_pos.mpr hD_lt))
  let γ : ℝ := η / 2
  have hγ : 0 < γ := half_pos hη
  have hfDγ_lt : f (D + γ) < Dmin := by
    have hdist : dist (D + γ) D < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ]
      exact half_lt_self hη
    have hfdist := hball (show (0 : ℝ) ≤ D + γ by linarith) hdist
    rw [Real.dist_eq] at hfdist
    have hle1 : f (D + γ) - f D < (Dmin - f D) / 2 := (le_abs_self _).trans_lt hfdist
    have hlt2 : f D < Dmin := hD_lt
    calc f (D + γ) = f D + (f (D + γ) - f D) := (add_sub_cancel _ _).symm
      _ < f D + (Dmin - f D) / 2 := add_lt_add_right hle1 _
      _ < Dmin := add_lt_of_lt_sub_left (half_lt_self (sub_pos.mpr hlt2))
  let ε : ℝ := (Dmin - f (D + γ)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hfDγ_lt)
  refine ⟨γ, hγ, fun M C ↦ ?_⟩
  have hbound : ∀ {n : ℕ}, 1 ≤ n →
      1 - indirectExcessProb p (separableBlockDistortion n (barDist f d))
        (f (D + γ)) (C n) ≤ 2 * ((2 * B) ^ 2 / ((n : ℝ) * ε ^ 2)) := by
    intro n hn
    let eqv : (Fin n → X) × (Fin n → Z) ≃ (Fin n → X × Z) :=
      { toFun := fun xz i ↦ (xz.1 i, xz.2 i)
        invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hnon : 1 - indirectExcessProb p
        (separableBlockDistortion n (barDist f d)) (f (D + γ)) (C n) =
        ∑ zVec : Fin n → Z, (iidProdLaw n (p.map Prod.snd) zVec).toReal *
          ∑ xVec : Fin n → X,
            if separableBlockDistortion n (barDist f d) xVec ((C n).reconstruct zVec) ≤
                f (D + γ) then
              (PMF.pi (fun i : Fin n ↦ condXPMF p (zVec i)) xVec).toReal
            else 0 := by
      have htot : (∑ w : Fin n → X × Z, (iidProdLaw n p w).toReal) = 1 :=
        sum_pmf_toReal_eq_one (iidProdLaw n p)
      rw [← htot, indirectExcessProb_def, ← Finset.sum_sub_distrib]
      have hrewrite :
          (∑ w : Fin n → X × Z,
              ((iidProdLaw n p w).toReal -
                if f (D + γ) < separableBlockDistortion n (barDist f d)
                    (fun i ↦ (w i).1) ((C n).reconstruct fun i ↦ (w i).2) then
                  (iidProdLaw n p w).toReal
                else 0)) =
            ∑ w : Fin n → X × Z,
              if separableBlockDistortion n (barDist f d)
                  (fun i ↦ (w i).1) ((C n).reconstruct fun i ↦ (w i).2) ≤ f (D + γ) then
                (iidProdLaw n p w).toReal
              else 0 := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs with h1 h2
        · linarith
        · ring
        · ring
        · linarith
      rw [hrewrite, ← eqv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun zVec _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xVec _ ↦ ?_
      have hprod_eq : (iidProdLaw n p (eqv (xVec, zVec))).toReal =
          (iidProdLaw n (p.map Prod.snd) zVec).toReal *
            (PMF.pi (fun i : Fin n ↦ condXPMF p (zVec i)) xVec).toReal := by
        rw [toReal_iidProdLaw_apply, toReal_iidProdLaw_apply, PMF.pi_apply, ENNReal.toReal_prod,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : eqv (xVec, zVec) i = (xVec i, zVec i) := rfl
        rw [hi, toReal_mul_condXPMF]
      have hx_eq : (fun i : Fin n ↦ (eqv (xVec, zVec) i).1) = xVec := rfl
      have hz_eq : (fun i : Fin n ↦ (eqv (xVec, zVec) i).2) = zVec := rfl
      rw [hx_eq, hz_eq, hprod_eq]
      split_ifs <;> ring
    rw [hnon]
    have hz_cheb_good : ∀ zVec : Fin n → Z,
        f (D + γ) + ε < (∑ i : Fin n, minTilde (zVec i)) / (n : ℝ) →
        (iidProdLaw n (p.map Prod.snd) zVec).toReal *
            (∑ xVec : Fin n → X,
              if separableBlockDistortion n (barDist f d) xVec ((C n).reconstruct zVec) ≤
                  f (D + γ) then
                (PMF.pi (fun i : Fin n ↦ condXPMF p (zVec i)) xVec).toReal
              else 0) ≤
          (iidProdLaw n (p.map Prod.snd) zVec).toReal * ((2 * B) ^ 2 / ((n : ℝ) * ε ^ 2)) := by
      intro zVec hz_good
      by_cases hall : ∀ i : Fin n, (p.map Prod.snd) (zVec i) ≠ 0
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        let μ : Fin n → PMF X := fun i ↦ condXPMF p (zVec i)
        let yVec : Fin n → Y := (C n).reconstruct zVec
        let g : Fin n → X → ℝ := fun i x ↦
          barDist f d x (yVec i) - tildeDist p f d (zVec i) (yVec i)
        have hmean : ∀ i : Fin n, ∑ x : X, (μ i x).toReal * g i x = 0 := fun i ↦ by
          dsimp [μ, g]
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, sum_condXPMF_mul_barDist p f d (hall i) (yVec i),
            ← Finset.sum_mul, sum_pmf_toReal_eq_one (condXPMF p (zVec i)), one_mul, sub_self]
        have hvar_eq := sum_pi_centered_sq_dep n μ hmean
        have hvar_le : (∑ xVec : Fin n → X,
            (PMF.pi μ xVec).toReal * (∑ i : Fin n, g i (xVec i)) ^ 2) ≤
            (n : ℝ) * (2 * B) ^ 2 := by
          rw [hvar_eq]
          calc ∑ i : Fin n, ∑ x : X, (μ i x).toReal * (g i x) ^ 2
              ≤ ∑ _i : Fin n, ∑ x : X, (μ _i x).toReal * (2 * B) ^ 2 := by
                  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
                  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  have hg_abs : |g i x| ≤ 2 * B := by
                    dsimp [g]
                    calc |barDist f d x (yVec i) - tildeDist p f d (zVec i) (yVec i)|
                        ≤ |barDist f d x (yVec i)| + |tildeDist p f d (zVec i) (yVec i)| :=
                          abs_sub _ _
                      _ ≤ B + B := add_le_add (hbar_B _ _) (htilde_B _ _)
                      _ = 2 * B := by ring
                  exact sq_le_sq.mpr (hg_abs.trans_eq (abs_of_nonneg (by linarith)).symm)
            _ = (n : ℝ) * (2 * B) ^ 2 := by
                  have hrow : ∀ i : Fin n, ∑ x : X, (μ i x).toReal * (2 * B) ^ 2 = (2 * B) ^ 2 :=
                    fun i ↦ by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one (μ i), one_mul]
                  simp_rw [hrow]
                  simp
        have hpt : ∀ xVec : Fin n → X,
            (if separableBlockDistortion n (barDist f d) xVec yVec ≤ f (D + γ) then
                (PMF.pi μ xVec).toReal
              else 0) ≤
              (PMF.pi μ xVec).toReal * (∑ i : Fin n, g i (xVec i)) ^ 2 / ((n : ℝ) * ε) ^ 2 := by
          intro xVec
          split_ifs with hle
          · rw [le_div_iff₀ (sq_pos_of_pos (mul_pos hn_pos hε))]
            have hsum_bar : ∑ i : Fin n, barDist f d (xVec i) (yVec i) ≤ (n : ℝ) * f (D + γ) := by
              rw [separableBlockDistortion_def, div_le_iff₀ hn_pos] at hle
              linarith
            have hsum_min : (n : ℝ) * (f (D + γ) + ε) ≤ ∑ i : Fin n, minTilde (zVec i) := by
              rw [lt_div_iff₀ hn_pos] at hz_good
              linarith
            have hsum_tilde : (n : ℝ) * (f (D + γ) + ε) ≤
                ∑ i : Fin n, tildeDist p f d (zVec i) (yVec i) :=
              hsum_min.trans (Finset.sum_le_sum fun i _ ↦ hminTilde_le _ _)
            have hsum_g : ∑ i : Fin n, g i (xVec i) ≤ -((n : ℝ) * ε) := by
              dsimp [g]
              rw [Finset.sum_sub_distrib]
              linarith
            have hneg : (n : ℝ) * ε ≤ -(∑ i : Fin n, g i (xVec i)) := by linarith
            have hsq : ((n : ℝ) * ε) ^ 2 ≤ (∑ i : Fin n, g i (xVec i)) ^ 2 := by
              nlinarith [mul_self_le_mul_self (mul_pos hn_pos hε).le hneg]
            exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
          · exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (sq_nonneg _)
        calc ∑ xVec : Fin n → X,
                (if separableBlockDistortion n (barDist f d) xVec yVec ≤ f (D + γ) then
                  (PMF.pi μ xVec).toReal else 0)
            ≤ ∑ xVec : Fin n → X,
                (PMF.pi μ xVec).toReal * (∑ i : Fin n, g i (xVec i)) ^ 2 / ((n : ℝ) * ε) ^ 2 :=
              Finset.sum_le_sum fun xVec _ ↦ hpt xVec
          _ = (∑ xVec : Fin n → X, (PMF.pi μ xVec).toReal * (∑ i : Fin n, g i (xVec i)) ^ 2) /
                ((n : ℝ) * ε) ^ 2 := (Finset.sum_div _ _ _).symm
          _ ≤ ((n : ℝ) * (2 * B) ^ 2) / ((n : ℝ) * ε) ^ 2 :=
              div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
          _ = (2 * B) ^ 2 / ((n : ℝ) * ε ^ 2) := by
              field_simp [hn_pos.ne', hε.ne']
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        rw [toReal_iidProdLaw_apply]
        have hp : ∏ i : Fin n, ((p.map Prod.snd) (zVec i)).toReal = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [hp, zero_mul, zero_mul]
    have hz_bad : (∑ zVec : Fin n → Z,
        if (∑ i : Fin n, minTilde (zVec i)) / (n : ℝ) ≤ f (D + γ) + ε then
          (iidProdLaw n (p.map Prod.snd) zVec).toReal
        else 0) ≤ (2 * B) ^ 2 / ((n : ℝ) * ε ^ 2) := by
      let μZ : Fin n → PMF Z := fun _ ↦ p.map Prod.snd
      let gZ : Fin n → Z → ℝ := fun _ z ↦ minTilde z - Dmin
      have hmeanZ : ∀ i : Fin n, ∑ z : Z, (μZ i z).toReal * gZ i z = 0 := fun _ ↦ by
        dsimp [μZ, gZ]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, hmean_minTilde, ← Finset.sum_mul,
          sum_pmf_toReal_eq_one (p.map Prod.snd), one_mul, sub_self]
      have hvarZ_eq := sum_pi_centered_sq_dep n μZ hmeanZ
      have hDmin_B : |Dmin| ≤ B := by
        rw [← hmean_minTilde]
        calc |∑ z : Z, ((p.map Prod.snd) z).toReal * minTilde z|
            ≤ ∑ z : Z, |((p.map Prod.snd) z).toReal * minTilde z| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ z : Z, ((p.map Prod.snd) z).toReal * |minTilde z| :=
              Finset.sum_congr rfl fun z _ ↦ by
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ ∑ z : Z, ((p.map Prod.snd) z).toReal * B :=
              Finset.sum_le_sum fun z _ ↦
                mul_le_mul_of_nonneg_left (hminTilde_B z) ENNReal.toReal_nonneg
          _ = B := by
              rw [← Finset.sum_mul, sum_pmf_toReal_eq_one (p.map Prod.snd), one_mul]
      have hvarZ_le : (∑ zVec : Fin n → Z,
          (PMF.pi μZ zVec).toReal * (∑ i : Fin n, gZ i (zVec i)) ^ 2) ≤
          (n : ℝ) * (2 * B) ^ 2 := by
        rw [hvarZ_eq]
        calc ∑ i : Fin n, ∑ z : Z, (μZ i z).toReal * (gZ i z) ^ 2
            ≤ ∑ _i : Fin n, ∑ z : Z, (μZ _i z).toReal * (2 * B) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hgZ_abs : |gZ i z| ≤ 2 * B := by
                  dsimp [gZ]
                  calc |minTilde z - Dmin| ≤ |minTilde z| + |Dmin| := abs_sub _ _
                    _ ≤ B + B := add_le_add (hminTilde_B z) hDmin_B
                    _ = 2 * B := by ring
                exact sq_le_sq.mpr (hgZ_abs.trans_eq (abs_of_nonneg (by linarith)).symm)
          _ = (n : ℝ) * (2 * B) ^ 2 := by
                have hrow : ∀ i : Fin n, ∑ z : Z, (μZ i z).toReal * (2 * B) ^ 2 = (2 * B) ^ 2 :=
                  fun i ↦ by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one (μZ i), one_mul]
                simp_rw [hrow]
                simp
      have hptZ : ∀ zVec : Fin n → Z,
          (if (∑ i : Fin n, minTilde (zVec i)) / (n : ℝ) ≤ f (D + γ) + ε then
              (iidProdLaw n (p.map Prod.snd) zVec).toReal
            else 0) ≤
            (PMF.pi μZ zVec).toReal * (∑ i : Fin n, gZ i (zVec i)) ^ 2 / ((n : ℝ) * ε) ^ 2 := by
        intro zVec
        split_ifs with hle
        · rw [le_div_iff₀ (sq_pos_of_pos (mul_pos hn_pos hε)), iidProdLaw_def]
          have hsum_m : ∑ i : Fin n, minTilde (zVec i) ≤ (n : ℝ) * (f (D + γ) + ε) := by
            rw [div_le_iff₀ hn_pos] at hle
            linarith
          have hsum_m' : ∑ i : Fin n, minTilde (zVec i) ≤ (n : ℝ) * f (D + γ) + (n : ℝ) * ε := by
            linarith [show (n : ℝ) * (f (D + γ) + ε) = (n : ℝ) * f (D + γ) + (n : ℝ) * ε by ring]
          have hε2 : (n : ℝ) * Dmin - (n : ℝ) * f (D + γ) = 2 * ((n : ℝ) * ε) := by
            dsimp [ε]
            ring
          have hsum_gZ : ∑ i : Fin n, gZ i (zVec i) ≤ -((n : ℝ) * ε) := by
            dsimp [gZ]
            rw [Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith
          have hneg : (n : ℝ) * ε ≤ -(∑ i : Fin n, gZ i (zVec i)) := by linarith
          have hsq : ((n : ℝ) * ε) ^ 2 ≤ (∑ i : Fin n, gZ i (zVec i)) ^ 2 := by
            nlinarith [mul_self_le_mul_self (mul_pos hn_pos hε).le hneg]
          exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
        · exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (sq_nonneg _)
      calc ∑ zVec : Fin n → Z,
              (if (∑ i : Fin n, minTilde (zVec i)) / (n : ℝ) ≤ f (D + γ) + ε then
                (iidProdLaw n (p.map Prod.snd) zVec).toReal else 0)
          ≤ ∑ zVec : Fin n → Z,
              (PMF.pi μZ zVec).toReal * (∑ i : Fin n, gZ i (zVec i)) ^ 2 / ((n : ℝ) * ε) ^ 2 :=
            Finset.sum_le_sum fun zVec _ ↦ hptZ zVec
        _ = (∑ zVec : Fin n → Z, (PMF.pi μZ zVec).toReal * (∑ i : Fin n, gZ i (zVec i)) ^ 2) /
              ((n : ℝ) * ε) ^ 2 := (Finset.sum_div _ _ _).symm
        _ ≤ ((n : ℝ) * (2 * B) ^ 2) / ((n : ℝ) * ε) ^ 2 :=
            div_le_div_of_nonneg_right hvarZ_le (sq_nonneg _)
        _ = (2 * B) ^ 2 / ((n : ℝ) * ε ^ 2) := by
            field_simp [hn_pos.ne', hε.ne']
    have hsplit_z : ∀ zVec : Fin n → Z,
        (iidProdLaw n (p.map Prod.snd) zVec).toReal *
            (∑ xVec : Fin n → X,
              if separableBlockDistortion n (barDist f d) xVec ((C n).reconstruct zVec) ≤
                  f (D + γ) then
                (PMF.pi (fun i : Fin n ↦ condXPMF p (zVec i)) xVec).toReal
              else 0) ≤
          (if (∑ i : Fin n, minTilde (zVec i)) / (n : ℝ) ≤ f (D + γ) + ε then
              (iidProdLaw n (p.map Prod.snd) zVec).toReal else 0) +
            (iidProdLaw n (p.map Prod.snd) zVec).toReal * ((2 * B) ^ 2 / ((n : ℝ) * ε ^ 2)) := by
      intro zVec
      by_cases hlow : (∑ i : Fin n, minTilde (zVec i)) / (n : ℝ) ≤ f (D + γ) + ε
      · simp only [hlow, ↓reduceIte]
        have hinner_le_one :
            (∑ xVec : Fin n → X,
              if separableBlockDistortion n (barDist f d) xVec ((C n).reconstruct zVec) ≤
                  f (D + γ) then
                (PMF.pi (fun i : Fin n ↦ condXPMF p (zVec i)) xVec).toReal
              else 0) ≤ 1 := by
          calc ∑ xVec : Fin n → X,
                  (if separableBlockDistortion n (barDist f d) xVec ((C n).reconstruct zVec) ≤
                      f (D + γ) then
                    (PMF.pi (fun i : Fin n ↦ condXPMF p (zVec i)) xVec).toReal else 0)
              ≤ ∑ xVec : Fin n → X,
                  (PMF.pi (fun i : Fin n ↦ condXPMF p (zVec i)) xVec).toReal :=
                Finset.sum_le_sum fun xVec _ ↦ by
                  split_ifs
                  · exact le_rfl
                  · exact ENNReal.toReal_nonneg
            _ = 1 := sum_pmf_toReal_eq_one _
        have h1 : (iidProdLaw n (p.map Prod.snd) zVec).toReal *
            (∑ xVec : Fin n → X,
              if separableBlockDistortion n (barDist f d) xVec ((C n).reconstruct zVec) ≤
                  f (D + γ) then
                (PMF.pi (fun i : Fin n ↦ condXPMF p (zVec i)) xVec).toReal
              else 0) ≤ (iidProdLaw n (p.map Prod.snd) zVec).toReal :=
          (mul_le_mul_of_nonneg_left hinner_le_one ENNReal.toReal_nonneg).trans_eq (mul_one _)
        exact h1.trans (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
      · push Not at hlow
        simp only [not_le.mpr hlow, ↓reduceIte, zero_add]
        exact hz_cheb_good zVec hlow
    calc ∑ zVec : Fin n → Z, (iidProdLaw n (p.map Prod.snd) zVec).toReal * _
        ≤ ∑ zVec : Fin n → Z,
            ((if (∑ i : Fin n, minTilde (zVec i)) / (n : ℝ) ≤ f (D + γ) + ε then
                (iidProdLaw n (p.map Prod.snd) zVec).toReal else 0) +
              (iidProdLaw n (p.map Prod.snd) zVec).toReal *
                ((2 * B) ^ 2 / ((n : ℝ) * ε ^ 2))) :=
          Finset.sum_le_sum fun zVec _ ↦ hsplit_z zVec
      _ = (∑ zVec : Fin n → Z,
              if (∑ i : Fin n, minTilde (zVec i)) / (n : ℝ) ≤ f (D + γ) + ε then
                (iidProdLaw n (p.map Prod.snd) zVec).toReal else 0) +
            (∑ zVec : Fin n → Z, (iidProdLaw n (p.map Prod.snd) zVec).toReal) *
              ((2 * B) ^ 2 / ((n : ℝ) * ε ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (2 * B) ^ 2 / ((n : ℝ) * ε ^ 2) + 1 * ((2 * B) ^ 2 / ((n : ℝ) * ε ^ 2)) := by
          rw [sum_pmf_toReal_eq_one (iidProdLaw n (p.map Prod.snd))]
          exact add_le_add_left hz_bad _
      _ = 2 * ((2 * B) ^ 2 / ((n : ℝ) * ε ^ 2)) := by ring
  have ht_lim : Tendsto (fun n : ℕ ↦ 2 * ((2 * B) ^ 2 / ((n : ℝ) * ε ^ 2))) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 * (2 * B) ^ 2 / ε ^ 2) * (1 / (n : ℝ))) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := 2 * (2 * B) ^ 2 / ε ^ 2)).mul
        tendsto_one_div_atTop_nhds_zero_nat
      rwa [mul_zero] at h
    refine h1.congr fun n ↦ ?_
    field_simp [hε.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_lim ?_ ?_
  · exact Eventually.of_forall fun n ↦
      sub_nonneg.mpr (indirectExcessProb_le_one p _ (f (D + γ)) (C n))
  · exact (eventually_ge_atTop 1).mono fun _ hn ↦ hbound hn

private lemma one_sub_indirectExcessProb_barDist_tendsto_zero {X Z Y : Type*}
    [Fintype X] [Fintype Z] [Fintype Y] {p : PMF (X × Z)} {d : X → Y → ℝ}
    (hA : IidFiniteSourceAssumptions X Z Y p d) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D) {R : ℝ}
    (hR : (R : EReal) < sepIndirectRDF p (barDist f d) (f D)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z Y n (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n) →
      Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
        (R : EReal) →
      Tendsto (fun n : ℕ ↦
        1 - indirectExcessProb p (separableBlockDistortion n (barDist f d))
          (f (D + γ)) (C n)) atTop (nhds 0) := by
  have : Nonempty Y := hA.nonempty_reconstruct
  obtain ⟨Δ, hdΔ⟩ := hA.bounded_dist
  let B : ℝ := max |f 0| |f Δ|
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hbar_B : ∀ x y, |barDist f d x y| ≤ B := abs_barDist_le hf_mono hA.nonneg_dist hdΔ
  by_cases hDmin : minExpectedDistortion (p.map Prod.snd) (tildeDist p f d) ≤ f D
  · have hDmin' :
        minExpectedDistortion (p.map Prod.snd) (indirectAmendedDist p (barDist f d)) ≤ f D := by
      convert hDmin using 2
      ext z y
      exact (tildeDist_def p f d z y).symm
    rw [sepIndirectRDF_def,
      opIndirectRDF_eq_rateDistortion p (barDist f d) hDmin', EReal.coe_lt_coe_iff] at hR
    let qZ : PMF Z := p.map Prod.snd
    let dTilde : Z → Y → ℝ := indirectAmendedDist p (barDist f d)
    have hfeas : (rdFeasibleChannels qZ dTilde (f D)).Nonempty :=
      (rdFeasibleChannels_nonempty_iff qZ dTilde (f D)).mpr hDmin'
    have hcontR := continuousWithinAt_Ici_rateDistortion qZ dTilde hfeas
    have hevR := hcontR.eventually (Ioi_mem_nhds hR)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevR
    obtain ⟨εR, hεR, hballR⟩ := hevR
    have hcontF : ContinuousWithinAt f (Ici 0) D := hf_cont D hD
    rw [Metric.continuousWithinAt_iff] at hcontF
    obtain ⟨η, hη, hballF⟩ := hcontF (εR / 2) (half_pos hεR)
    let γ : ℝ := η / 2
    have hγ : 0 < γ := half_pos hη
    have hDγ_nn : 0 ≤ D + γ := by linarith
    have hfDγ_ge : f D ≤ f (D + γ) := hf_mono.monotoneOn hD hDγ_nn (by linarith)
    have hfDγ_lt_add : f (D + γ) < f D + εR / 2 := by
      have hdist : dist (D + γ) D < η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ]
        exact half_lt_self hη
      have hfdist := hballF hDγ_nn hdist
      rw [Real.dist_eq] at hfdist
      linarith [(le_abs_self (f (D + γ) - f D)).trans_lt hfdist]
    have hRDγ_gt : R < rateDistortion qZ dTilde (f (D + γ)) := by
      refine hballR ?_ hfDγ_ge
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hfDγ_ge)]
      linarith [half_lt_self hεR]
    have hfeas' : (rdFeasibleChannels qZ dTilde (f (D + γ))).Nonempty :=
      (rdFeasibleChannels_nonempty_iff qZ dTilde (f (D + γ))).mpr (hDmin'.trans hfDγ_ge)
    have hcontR' := continuousWithinAt_Ici_rateDistortion qZ dTilde hfeas'
    have hevR' := hcontR'.eventually (Ioi_mem_nhds hRDγ_gt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevR'
    obtain ⟨ε', hε', hballR'⟩ := hevR'
    let δ : ℝ := ε' / 2
    have hδ : 0 < δ := half_pos hε'
    have hRD'_gt : R < rateDistortion qZ dTilde (f (D + γ) + δ) := by
      refine hballR' ?_ (le_add_of_nonneg_right hδ.le)
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      exact half_lt_self hε'
    have hD'_min : minExpectedDistortion qZ dTilde < f (D + γ) + δ :=
      (hDmin'.trans hfDγ_ge).trans_lt (lt_add_of_pos_right _ hδ)
    obtain ⟨K, hK0, hsc⟩ := one_sub_directExcessProb_le_strong_converse qZ dTilde hD'_min hRD'_gt
    let σ : ℝ := (rateDistortion qZ dTilde (f (D + γ) + δ) - R) / 3
    have hσ : 0 < σ := by dsimp [σ]; linarith
    refine ⟨γ, hγ, fun M C hM hRlim ↦ ?_⟩
    have hrate_ev : ∀ᶠ n : ℕ in atTop, Real.log (M n : ℝ) / (n : ℝ) ≤ R + σ := by
      have hev := eventually_lt_of_limsup_lt
        (hRlim.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : R < R + σ)))
      exact hev.mono fun n hn ↦ (EReal.coe_lt_coe_iff.mp hn).le
    have hupper : ∀ᶠ n : ℕ in atTop,
        1 - indirectExcessProb p (separableBlockDistortion n (barDist f d))
          (f (D + γ)) (C n) ≤
          K / (n : ℝ) + Real.exp (-(n : ℝ) * σ) +
            (2 * B) ^ 2 / ((n : ℝ) * δ ^ 2) := by
      refine ((eventually_ge_atTop 1).and hrate_ev).mono fun n ⟨hn1, hr_n⟩ ↦ ?_
      have hbridge := directExcessProb_le_indirectExcessProb_add hn1 p hB hbar_B
        (f (D + γ)) hδ (C n)
      have hsc_n := hsc hn1 (hM n hn1) hr_n (C n)
      change 1 - directExcessProb (p.map Prod.snd)
          (separableBlockDistortion n (indirectAmendedDist p (barDist f d)))
          (f (D + γ) + δ) (C n) ≤ K / (n : ℝ) + Real.exp (-(n : ℝ) * σ) at hsc_n
      have hsq4 : (2 * B) ^ 2 / ((n : ℝ) * δ ^ 2) = 4 * B ^ 2 / ((n : ℝ) * δ ^ 2) := by ring
      rw [← hsq4] at hbridge
      have h1 : 1 - indirectExcessProb p (separableBlockDistortion n (barDist f d))
              (f (D + γ)) (C n) ≤
          (1 - directExcessProb (p.map Prod.snd)
              (separableBlockDistortion n (indirectAmendedDist p (barDist f d)))
              (f (D + γ) + δ) (C n)) + (2 * B) ^ 2 / ((n : ℝ) * δ ^ 2) := by
        linarith [hbridge]
      exact h1.trans (by gcongr)
    have ht_rhs : Tendsto (fun n : ℕ ↦
        K / (n : ℝ) + Real.exp (-(n : ℝ) * σ) + (2 * B) ^ 2 / ((n : ℝ) * δ ^ 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ K / (n : ℝ)) atTop (nhds 0) := by
        have h := (tendsto_const_nhds (x := K)).mul tendsto_one_div_atTop_nhds_zero_nat
        rw [mul_zero] at h
        exact h.congr fun n ↦ (div_eq_mul_one_div K (n : ℝ)).symm
      have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * σ)) atTop (nhds 0) := by
        have ht : Tendsto (fun n : ℕ ↦ (1 / σ) * (1 / (n : ℝ))) atTop (nhds 0) := by
          have h := (tendsto_const_nhds (x := 1 / σ)).mul tendsto_one_div_atTop_nhds_zero_nat
          rwa [mul_zero] at h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
        refine (eventually_ge_atTop 1).mono fun n hn1 ↦ ?_
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hu_pos : 0 < (n : ℝ) * σ := mul_pos hn_pos hσ
        calc Real.exp (-(n : ℝ) * σ)
            = Real.exp (-((n : ℝ) * σ)) := by ring_nf
          _ ≤ 1 / ((n : ℝ) * σ) := by
              rw [Real.exp_neg, one_div]
              exact inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp ((n : ℝ) * σ)])
          _ = (1 / σ) * (1 / (n : ℝ)) := by field_simp [hn_pos.ne', hσ.ne']
      have h3 : Tendsto (fun n : ℕ ↦ (2 * B) ^ 2 / ((n : ℝ) * δ ^ 2)) atTop (nhds 0) := by
        have ht : Tendsto (fun n : ℕ ↦ ((2 * B) ^ 2 / δ ^ 2) * (1 / (n : ℝ))) atTop (nhds 0) := by
          have h := (tendsto_const_nhds (x := (2 * B) ^ 2 / δ ^ 2)).mul
            tendsto_one_div_atTop_nhds_zero_nat
          rwa [mul_zero] at h
        exact ht.congr fun n ↦ by ring
      simpa using (h1.add h2).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rhs ?_ hupper
    exact Eventually.of_forall fun n ↦
      sub_nonneg.mpr (indirectExcessProb_le_one p _ (f (D + γ)) (C n))
  · push Not at hDmin
    obtain ⟨γ, hγ, hlim⟩ := one_sub_indirectExcessProb_barDist_tendsto_zero_of_lt_min
      hA hf_cont hf_mono hD hDmin
    exact ⟨γ, hγ, fun M C _ _ ↦ hlim M C⟩

/-- **Theorem 1 (part 1)** (`\label{theorem:multi_char}`, Eq. (19)): under Assumptions
`(A1)`–`(A3)`, for any continuous strictly increasing `f` on `[0, ∞)` and `D ≥ 0`, the
`$f$-separable` iRDF under average distortion equals the separable iRDF under `\bar{d} = f ∘ d` at
level `f(D)`: `ℐ_{f, d}(D) = ℐ_{\bar{d}}(f(D))`. -/
theorem fSepIndirectRDF_eq_sepIndirectRDF_barDist {X Z Y : Type*} [Fintype X] [Fintype Z]
    [Fintype Y] {p : PMF (X × Z)} {d : X → Y → ℝ}
    (hA : IidFiniteSourceAssumptions X Z Y p d) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D) :
    fSepIndirectRDF p f d D = sepIndirectRDF p (barDist f d) (f D) := by
  have : Nonempty Y := hA.nonempty_reconstruct
  obtain ⟨Δ, hdΔ⟩ := hA.bounded_dist
  let Δ₀ : ℝ := max 0 Δ
  have hΔ₀ : 0 ≤ Δ₀ := le_max_left 0 Δ
  have hdΔ₀ : ∀ x y, d x y ≤ Δ₀ := fun x y ↦ (hdΔ x y).trans (le_max_right 0 Δ)
  have h_le : fSepIndirectRDF p f d D ≤ sepIndirectRDF p (barDist f d) (f D) := by
    calc fSepIndirectRDF p f d D
        ≤ fSepIndirectExcessRDF p f d D := by
          rw [fSepIndirectRDF_def, fSepIndirectExcessRDF_def]
          exact opIndirectRDF_le_opIndirectExcessRDF p (fSepDist f d)
            (Eventually.of_forall fun n x y ↦
              fSepDist_le_const hf_cont hf_mono hA.nonneg_dist hΔ₀ hdΔ₀ n x y) D
      _ = sepIndirectExcessRDF p (barDist f d) (f D) :=
          fSepIndirectExcessRDF_eq_sepIndirectExcessRDF_barDist p hA.nonneg_dist hf_cont hf_mono hD
      _ = sepIndirectRDF p (barDist f d) (f D) :=
          (sepIndirectRDF_eq_sepIndirectExcessRDF p (barDist f d) (f D)).symm
  refine le_antisymm h_le ?_
  by_contra hlt
  push Not at hlt
  rw [fSepIndirectRDF_def, opIndirectRDF_def] at hlt
  rw [sInf_lt_iff] at hlt
  obtain ⟨_, ⟨R, hach, rfl⟩, hR_lt⟩ := hlt
  obtain ⟨γ, hγ, hconv⟩ := one_sub_indirectExcessProb_barDist_tendsto_zero
    hA hf_cont hf_mono hD hR_lt
  have hDγ_nn : 0 ≤ D + γ := by linarith
  obtain ⟨_, M, Dseq, C, hMC, hRlim, hDlim⟩ := hach
  have hM : ∀ n, 1 ≤ n → 1 ≤ M n := fun n hn ↦ (hMC n hn).1
  have h1sub_lim := hconv M C hM hRlim
  have hD_ev : ∀ᶠ n : ℕ in atTop,
      indirectAvgDistortion p (fSepDist f d n) (C n) ≤ D + γ / 2 := by
    have hev := eventually_lt_of_limsup_lt
      (hDlim.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith : D < D + γ / 2)))
    refine ((eventually_ge_atTop 1).and hev).mono fun n ⟨hn1, hn⟩ ↦ ?_
    exact (hMC n hn1).2.trans (EReal.coe_lt_coe_iff.mp hn).le
  have hmarkov : ∀ᶠ n : ℕ in atTop,
      γ / (2 * (D + γ)) ≤
        1 - indirectExcessProb p (separableBlockDistortion n (barDist f d))
          (f (D + γ)) (C n) := by
    refine ((eventually_ge_atTop 1).and hD_ev).mono fun n ⟨hn1, hDn⟩ ↦ ?_
    have hex_eq :
        indirectExcessProb p (separableBlockDistortion n (barDist f d))
          (f (D + γ)) (C n) =
        indirectExcessProb p (fSepDist f d n) (D + γ) (C n) := by
      rw [indirectExcessProb_def, indirectExcessProb_def]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hev : (f (D + γ) < separableBlockDistortion n (barDist f d)
            (fun i ↦ (w i).1) ((C n).reconstruct fun i ↦ (w i).2)) ↔
          (D + γ < fSepDist f d n (fun i ↦ (w i).1) ((C n).reconstruct fun i ↦ (w i).2)) := by
        have hbar_fun : barDist f d = fun x y ↦ f (d x y) :=
          funext fun x ↦ funext fun y ↦ barDist_def f d x y
        rw [hbar_fun, lt_fSepDist_iff hf_cont hf_mono hA.nonneg_dist hn1 hDγ_nn]
      by_cases h1 : f (D + γ) < separableBlockDistortion n (barDist f d)
          (fun i ↦ (w i).1) ((C n).reconstruct fun i ↦ (w i).2)
      · simp [h1, hev.mp h1]
      · have h2 : ¬ (D + γ < fSepDist f d n (fun i ↦ (w i).1)
            ((C n).reconstruct fun i ↦ (w i).2)) := fun h' ↦ h1 (hev.mpr h')
        simp [h1, h2]
    rw [hex_eq]
    have hmk : (D + γ) * indirectExcessProb p (fSepDist f d n) (D + γ) (C n) ≤
        indirectAvgDistortion p (fSepDist f d n) (C n) := by
      rw [indirectExcessProb_def, indirectAvgDistortion_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      split_ifs with hgt
      · exact (mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg).trans_eq' (mul_comm _ _)
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg
          (fSepDist_nonneg hf_mono hA.nonneg_dist n _ _)
    have hDγ_pos : 0 < D + γ := by linarith
    have hex_le : indirectExcessProb p (fSepDist f d n) (D + γ) (C n) ≤
        (D + γ / 2) / (D + γ) := by
      rw [le_div_iff₀ hDγ_pos]
      linarith
    have hrem : 1 - (D + γ / 2) / (D + γ) = γ / (2 * (D + γ)) := by
      field_simp [hDγ_pos.ne']
      ring
    linarith
  have hev_lt := h1sub_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < γ / (2 * (D + γ))))
  obtain ⟨n, h1, h2⟩ := (hmarkov.and hev_lt).exists
  linarith

private lemma directAvgDistortion_congr_of_support {Z Y : Type*} [Fintype Z] (q : PMF Z)
    {d₁ d₂ : Z → Y → ℝ} (hsupp : ∀ z, q z ≠ 0 → ∀ y, d₁ z y = d₂ z y)
    {n M : ℕ} (C : LossySourceCode Z Y n M) :
    directAvgDistortion q (separableBlockDistortion n d₁) C =
      directAvgDistortion q (separableBlockDistortion n d₂) C := by
  rw [directAvgDistortion_def, directAvgDistortion_def]
  refine Finset.sum_congr rfl fun zVec _ ↦ ?_
  by_cases hall : ∀ i : Fin n, q (zVec i) ≠ 0
  · have hdist : separableBlockDistortion n d₁ zVec (C.reconstruct zVec) =
        separableBlockDistortion n d₂ zVec (C.reconstruct zVec) := by
      simp only [separableBlockDistortion_def]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hsupp (zVec i) (hall i) _
    rw [hdist]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    rw [toReal_iidProdLaw_apply]
    have hp : ∏ i : Fin n, (q (zVec i)).toReal = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp [hp]

private lemma opDirectRDF_congr_of_support {Z Y : Type*} [Fintype Z] (q : PMF Z)
    {d₁ d₂ : Z → Y → ℝ} (hsupp : ∀ z, q z ≠ 0 → ∀ y, d₁ z y = d₂ z y) (D : ℝ) :
    opDirectRDF q (fun n ↦ separableBlockDistortion n d₁) D =
      opDirectRDF q (fun n ↦ separableBlockDistortion n d₂) D := by
  rw [opDirectRDF_def, opDirectRDF_def]
  congr 2
  ext R
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isDirectAvgAchievable_def, isDirectAvgAchievable_def]
  simp_rw [directAvgDistortion_congr_of_support q hsupp]

/-- **Eq. (9) & Eq. (11)** (Shkel–Verdú 2018 Theorem 1): for finite alphabets and bounded
non-negative single-letter distortion `d`, `ℛ_{f, d}(D) = ℛ_{\bar{d}}(f(D)) = ℛ̂_{f, d}(D)`. -/
theorem fSepDirectRDF_eq_sepDirectRDF_barDist {Z Y : Type*} [Fintype Z] [Finite Y]
    [Nonempty Y] (q : PMF Z) {d : Z → Y → ℝ} (hd : ∀ z y, 0 ≤ d z y)
    {Δ : ℝ} (hdΔ : ∀ z y, d z y ≤ Δ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D) :
    fSepDirectRDF q f d D = sepDirectRDF q (barDist f d) (f D) := by
  cases nonempty_fintype Y
  rw [fSepDirectRDF_def, opDirectRDF_eq_opIndirectRDF_diagPMF,
    sepDirectRDF_def, opDirectRDF_eq_opIndirectRDF_diagPMF,
    ← fSepIndirectRDF_def, ← sepIndirectRDF_def]
  exact fSepIndirectRDF_eq_sepIndirectRDF_barDist
    ⟨hd, ⟨Δ, hdΔ⟩, inferInstance⟩ hf_cont hf_mono hD

/-- **Theorem 1 (part 2)** (`\label{theorem:multi_char}`, Eq. (20)): under Assumptions
`(A1)`–`(A3)`, for any continuous strictly increasing `f` on `[0, ∞)` and `D ≥ 0`,
`ℐ_{f, d}(D) = \hat{ℐ}_{f, d}(D) = ℛ_{f, \hat{d}}(D) = ℛ_{\tilde{d}}(f(D))`. -/
theorem fSepIndirectRDF_chain {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    {p : PMF (X × Z)} {d : X → Y → ℝ} (hA : IidFiniteSourceAssumptions X Z Y p d)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D) :
    fSepIndirectRDF p f d D = fSepIndirectExcessRDF p f d D ∧
      fSepIndirectExcessRDF p f d D =
        fSepDirectRDF (p.map Prod.snd) f (hatDist p f d) D ∧
      fSepDirectRDF (p.map Prod.snd) f (hatDist p f d) D =
        sepDirectRDF (p.map Prod.snd) (tildeDist p f d) (f D) := by
  classical
  have : Nonempty X := nonempty_fst_of_pmf p
  have : Nonempty Y := hA.nonempty_reconstruct
  obtain ⟨Δ, hdΔ⟩ := hA.bounded_dist
  let Δ₀ : ℝ := max 0 Δ
  have hΔ₀ : 0 ≤ Δ₀ := le_max_left 0 Δ
  have hdΔ₀ : ∀ x y, d x y ≤ Δ₀ := fun x y ↦ (hdΔ x y).trans (le_max_right 0 Δ)
  obtain ⟨hc1, _, _⟩ := fSepIndirectExcessRDF_chain hA hf_cont hf_mono hD
  have h_avg_ex : fSepIndirectRDF p f d D = fSepIndirectExcessRDF p f d D := by
    rw [fSepIndirectRDF_eq_sepIndirectRDF_barDist hA hf_cont hf_mono hD,
      sepIndirectRDF_eq_sepIndirectExcessRDF, ← hc1]
  have hhat_bd : ∀ z y, hatDist p f d z y ≤ Δ₀ := fun z y ↦ by
    rw [hatDist_def]
    split_ifs with hz
    · exact hΔ₀
    · have hle : tildeDist p f d z y ≤ f Δ₀ := by
        have hsum1 : ∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal = 1 := by
          have hz_pos : 0 < ((p.map Prod.snd) z).toReal :=
            ENNReal.toReal_pos hz (PMF.apply_ne_top _ z)
          rw [← Finset.sum_div, div_eq_one_iff_eq hz_pos.ne']
          rw [PMF.map_apply,
            tsum_eq_sum (s := Finset.univ.image fun x : X ↦ (x, z)) fun w hw ↦ ?_,
            Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)]
          · simp [ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top p (x, z)]
          · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hw
            have hne : z ≠ w.2 := fun h ↦ hw w.1 (Prod.ext rfl h)
            simp [hne]
        rw [tildeDist_def, indirectAmendedDist_def]
        calc ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * barDist f d x y
            ≤ ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * f Δ₀ := by
                refine Finset.sum_le_sum fun x _ ↦
                  mul_le_mul_of_nonneg_left ?_
                    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                rw [barDist_def]
                exact hf_mono.monotoneOn (hA.nonneg_dist x y) hΔ₀ (hdΔ₀ x y)
          _ = (∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * f Δ₀ :=
                (Finset.sum_mul _ _ _).symm
          _ = f Δ₀ := by rw [hsum1, one_mul]
      have h0 : f 0 ≤ tildeDist p f d z y := by
        have hz_pos : 0 < ((p.map Prod.snd) z).toReal :=
          ENNReal.toReal_pos hz (PMF.apply_ne_top _ z)
        have hsum1 : ∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal = 1 := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hz_pos.ne']
          rw [PMF.map_apply,
            tsum_eq_sum (s := Finset.univ.image fun x : X ↦ (x, z)) fun w hw ↦ ?_,
            Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)]
          · simp [ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top p (x, z)]
          · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hw
            have hne : z ≠ w.2 := fun h ↦ hw w.1 (Prod.ext rfl h)
            simp [hne]
        rw [tildeDist_def, indirectAmendedDist_def]
        calc f 0
            = (∑ x : X, (p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * f 0 := by
                rw [hsum1, one_mul]
          _ = ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * f 0 :=
                Finset.sum_mul _ _ _
          _ ≤ ∑ x : X, ((p (x, z)).toReal / ((p.map Prod.snd) z).toReal) * barDist f d x y := by
                refine Finset.sum_le_sum fun x _ ↦
                  mul_le_mul_of_nonneg_left ?_ (div_nonneg ENNReal.toReal_nonneg hz_pos.le)
                rw [barDist_def]
                exact hf_mono.monotoneOn le_rfl (hA.nonneg_dist x y) (hA.nonneg_dist x y)
      exact fInvOnNonneg_le_of_le_apply hf_mono h0 hΔ₀ hle
  have h3 : fSepDirectRDF (p.map Prod.snd) f (hatDist p f d) D =
      sepDirectRDF (p.map Prod.snd) (tildeDist p f d) (f D) := by
    rw [fSepDirectRDF_eq_sepDirectRDF_barDist (p.map Prod.snd)
      (hatDist_nonneg p hf_mono hA.nonneg_dist) hhat_bd hf_cont hf_mono hD,
      sepDirectRDF_def, sepDirectRDF_def]
    exact opDirectRDF_congr_of_support (p.map Prod.snd)
      (fun _ hz y ↦ barDist_hatDist_eq_tildeDist p hf_cont hf_mono hA.nonneg_dist hz y) (f D)
  let B : ℝ := max |f 0| |f Δ|
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hbar_B : ∀ x y, |barDist f d x y| ≤ B := abs_barDist_le hf_mono hA.nonneg_dist hdΔ
  have htilde_eq : tildeDist p f d = indirectAmendedDist p (barDist f d) := by
    ext z y
    exact tildeDist_def p f d z y
  have h23 : sepIndirectExcessRDF p (barDist f d) (f D) =
      sepDirectRDF (p.map Prod.snd) (tildeDist p f d) (f D) := by
    rw [sepIndirectExcessRDF_def, sepDirectRDF_def, htilde_eq,
      opIndirectExcessRDF_separable_eq_opDirectExcessRDF_map_snd p hB hbar_B (f D),
      ← opDirectRDF_eq_opDirectExcessRDF]
  exact ⟨h_avg_ex, hc1.trans (h23.trans h3.symm), h3⟩

/-- **Theorem 1 (part 3, single-letter mutual-information formula)** (`\label{theorem:multi_char}`,
Eq. (21)): under Assumptions `(A1)`–`(A3)`, for any continuous strictly increasing `f` on `[0, ∞)`
and `D ≥ 0` with `minExpectedDistortion (p.map Prod.snd) (tildeDist p f d) ≤ f D`,
`ℐ_{f, d}(D) = inf_{q(\hat{x}|z) : 𝔼[\tilde{d}(z, \hat{x})] ≤ f(D)} I(z; \hat{x})` (in nats). -/
theorem fSepIndirectRDF_eq_rateDistortion {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    [Nonempty Y] {p : PMF (X × Z)} {d : X → Y → ℝ} (hA : IidFiniteSourceAssumptions X Z Y p d)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D)
    (hDmin : minExpectedDistortion (p.map Prod.snd) (tildeDist p f d) ≤ f D) :
    fSepIndirectRDF p f d D =
      (rateDistortion (p.map Prod.snd) (tildeDist p f d) (f D) : EReal) := by
  obtain ⟨hc1, hc2, hc3⟩ := fSepIndirectRDF_chain hA hf_cont hf_mono hD
  rw [hc1, hc2, hc3, sepDirectRDF_def]
  exact opDirectRDF_eq_rateDistortion (p.map Prod.snd) (tildeDist p f d) hDmin

/-- **Theorem 1 in bits**: base-2 logarithm form `ℐ_{f, d}(D) / log 2` of
`fSepIndirectRDF_eq_rateDistortion` for finite `D` (`minExpectedDistortion ≤ f D`). -/
noncomputable def fSepIndirectRDFBits {X Z Y : Type*} [Fintype X] [Fintype Z]
    (p : PMF (X × Z)) (f : ℝ → ℝ) (d : X → Y → ℝ) (D : ℝ) : ℝ :=
  (fSepIndirectRDF p f d D).toReal / Real.log 2

theorem fSepIndirectRDFBits_eq {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    [Nonempty Y] {p : PMF (X × Z)} {d : X → Y → ℝ} (hA : IidFiniteSourceAssumptions X Z Y p d)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D)
    (hDmin : minExpectedDistortion (p.map Prod.snd) (tildeDist p f d) ≤ f D) :
    fSepIndirectRDFBits p f d D =
      rateDistortion (p.map Prod.snd) (tildeDist p f d) (f D) / Real.log 2 := by
  rw [fSepIndirectRDFBits, fSepIndirectRDF_eq_rateDistortion hA hf_cont hf_mono hD hDmin,
    EReal.toReal_coe]

/-- Infeasible regime below the minimum achievable amended distortion: when
`f D < minExpectedDistortion (p.map Prod.snd) (tildeDist p f d)`, `ℐ_{f, d}(D) = ⊤`. -/
theorem fSepIndirectRDF_eq_top_of_lt_minExpectedDistortion {X Z Y : Type*} [Fintype X] [Fintype Z]
    [Fintype Y] [Nonempty Y] {p : PMF (X × Z)} {d : X → Y → ℝ}
    (hA : IidFiniteSourceAssumptions X Z Y p d) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D)
    (hDmin : f D < minExpectedDistortion (p.map Prod.snd) (tildeDist p f d)) :
    fSepIndirectRDF p f d D = ⊤ := by
  obtain ⟨hc1, hc2, hc3⟩ := fSepIndirectRDF_chain hA hf_cont hf_mono hD
  rw [hc1, hc2, hc3, sepDirectRDF_def]
  exact opDirectRDF_eq_top_of_lt_minExpectedDistortion (p.map Prod.snd) (tildeDist p f d) hDmin

/-! ### Corollary 2: Implicit KKT Solution -/

/-- **Corollary 2** (`\label{lemma:implicit_sol}`, Eqs. (22)–(23)): under Assumptions
`(A1)`–`(A3)`, when `minExpectedDistortion (p.map Prod.snd) (tildeDist p f d) < f D` and
`0 < rateDistortion (p.map Prod.snd) (tildeDist p f d) (f D)`, any optimal test channel
`Wopt ∈ rdFeasibleChannels (p.map Prod.snd) (tildeDist p f d) (f D)` achieving
`I(p_Z, Wopt) = R(p_Z, \tilde{d}, f(D))` admits a Lagrange multiplier `s < 0` such that:
1. For every support symbol `z` with `(p.map Prod.snd) z ≠ 0` and every `\hat{x} : Y`,
   `p^*(\hat{x} | z) = p^*(\hat{x}) e^{s \tilde{d}(z, \hat{x})} /`
   `∑_{\hat{x}'} p^*(\hat{x}') e^{s \tilde{d}(z, \hat{x}')}`;
2. `ℐ_{f, d}(D) = s f(D) - ∑_z p(z) log(∑_{\hat{x}} p^*(\hat{x}) e^{s \tilde{d}(z, \hat{x})})`. -/
theorem fSepIndirectRDF_implicit_kkt_solution {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y]
    [Nonempty Y] {p : PMF (X × Z)} {d : X → Y → ℝ} (hA : IidFiniteSourceAssumptions X Z Y p d)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf_mono : StrictMonoOn f (Ici 0))
    {D : ℝ} (hD : 0 ≤ D)
    (hD_strict : minExpectedDistortion (p.map Prod.snd) (tildeDist p f d) < f D)
    (hR_pos : 0 < rateDistortion (p.map Prod.snd) (tildeDist p f d) (f D))
    {Wopt : DiscreteChannel Z Y}
    (hWopt_mem : Wopt ∈ rdFeasibleChannels (p.map Prod.snd) (tildeDist p f d) (f D))
    (hWopt_opt : channelMutualInfoNat (p.map Prod.snd) Wopt =
      rateDistortion (p.map Prod.snd) (tildeDist p f d) (f D)) :
    ∃ s : ℝ, s < 0 ∧
      (∀ z : Z, (p.map Prod.snd) z ≠ 0 → ∀ y : Y,
        (Wopt z y).toReal =
          (channelOutputPMF (p.map Prod.snd) Wopt y).toReal *
              Real.exp (s * tildeDist p f d z y) /
            ∑ y' : Y,
              (channelOutputPMF (p.map Prod.snd) Wopt y').toReal *
                Real.exp (s * tildeDist p f d z y')) ∧
      fSepIndirectRDF p f d D =
        ((s * f D - ∑ z : Z, ((p.map Prod.snd) z).toReal *
          Real.log (∑ y' : Y,
            (channelOutputPMF (p.map Prod.snd) Wopt y').toReal *
              Real.exp (s * tildeDist p f d z y'))) : EReal) := by
  obtain ⟨s, hs_neg, hker, hval⟩ := blahutArimoto_kkt_of_optimal
    (p.map Prod.snd) (tildeDist p f d) hD_strict hR_pos hWopt_mem hWopt_opt
  refine ⟨s, hs_neg, hker, ?_⟩
  rw [fSepIndirectRDF_eq_rateDistortion hA hf_cont hf_mono hD hD_strict.le, hval]
  push_cast
  rfl

end

end Papers.arxiv_2305_10549
