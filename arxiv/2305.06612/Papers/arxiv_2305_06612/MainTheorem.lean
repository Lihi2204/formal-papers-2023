module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.ComplexWatson
public import PaperLib.Analysis.SpecialFunctions.PlasmaDispersion
public import Papers.arxiv_2305_06612.CriticalWaveNumber
public import Papers.arxiv_2305_06612.GhostModesAndBifurcation
public import Papers.arxiv_2305_06612.HydrodynamicBranches
public import Papers.arxiv_2305_06612.HydrodynamicManifold
public import Papers.arxiv_2305_06612.PhaseSpaceOp

/-!
# Global Spectral Theorem (Theorem 1) and Appendix II Recalls

This module synthesizes the global phase-space spectral decomposition of the non-dimensional
linearized Shakhov operator $\mathcal{L}$ (`shakhovOp τ r`) from Introduction Theorem 1
(`arXiv:2305.06612v1`, `main.tex:132--148`), proves finiteness and
isolation of the global discrete spectrum above and below the essential line
$\{\mathrm{Re}\,\lambda = -1/\tau\}$, connects the $\mathrm{Modes}_1$ and $\mathrm{Modes}_2$
eigenvalue families directly to `(shakhovOp τ r).pointSpectrum`, and recalls Lemma `\label{GWatson}`
(Generalized Watson's Lemma) and the Appendix II plasma dispersion asymptotic theorems together
with counterexamples to the Appendix II sign, exponent, and Stokes-sector errata under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.finite_waveVec_waveNumber_le`: finiteness of the lattice ball
  $\{\mathbf{k} \in \mathbb{Z}^3 : |\mathbf{k}| \le B\}$.
- `Papers.arxiv_2305_06612.shakhovOp_spectrum_eq_essential_union_bounded_modes`,
  `Papers.arxiv_2305_06612.finite_discreteSpectrum_shakhovOp`,
  `Papers.arxiv_2305_06612.discreteSpectrum_shakhovOp_subset_pointSpectrum`,
  `Papers.arxiv_2305_06612.discreteSpectrum_shakhovOp_isolated`,
  `Papers.arxiv_2305_06612.shakhov_main_spectral_theorem`: global Theorem 1 spectral
  decomposition, essential spectrum, critical wave number, finiteness, and isolation of all
  discrete eigenvalues of `shakhovOp τ r`.
- `Papers.arxiv_2305_06612.shakhovOp_modes1_regime`,
  `Papers.arxiv_2305_06612.shakhovOp_modes1_to_modes2_regime`: realization of the
  $\mathrm{Modes}_1$ and $\mathrm{Modes}_2$ (second-sound) eigenvalue families inside the global
  point spectrum `(shakhovOp τ r).pointSpectrum`.
- `Papers.arxiv_2305_06612.generalized_watson_lemma`,
  `Papers.arxiv_2305_06612.erfi_asymptotic_expansion`,
  `Papers.arxiv_2305_06612.plasmaDispersionPos_asymptotic_expansion`,
  `Papers.arxiv_2305_06612.plasmaDispersion_asymptotic_expansion`: 1-to-1 paper-namespace
  recalls of Appendix II Lemma `\label{GWatson}` and asymptotic expansions `\label{erfireal}`,
  `\label{Zasymptotic}`.
- `Papers.arxiv_2305_06612.im_plasmaDispersionPos_ofReal_sign_typo_counterexample`,
  `Papers.arxiv_2305_06612.erfi_asymp_denom_typo_counterexample`,
  `Papers.arxiv_2305_06612.erfi_stokes_sector_counterexample`,
  `Papers.arxiv_2305_06612.plasmaDispersionPos_stokes_sector_counterexample`: counterexamples to
  Appendix II sign, exponent, and Stokes-sector errata (`main.tex:1330,1379,1382--1390`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped Nat Topology

/-! ### 1. Global Spectral Decomposition, Finiteness, and Isolation (Theorem 1) -/

/-- Only finitely many integer wave vectors $\mathbf{k} \in \mathbb{Z}^3$ satisfy
$|\mathbf{k}| \le B$. -/
theorem finite_waveVec_waveNumber_le (B : ℝ) :
    {k : WaveVec | waveNumber k ≤ B}.Finite := by
  let N : ℤ := ⌈max B 0⌉
  have hsub : {k : WaveVec | waveNumber k ≤ B} ⊆
      Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-N) N) := fun k hk i _ ↦ by
    have hi_le : |(k i : ℝ)| ≤ waveNumber k := by
      have hsq : ((k i : ℝ)) ^ 2 ≤ ∑ j : Fin 3, (k j : ℝ) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
      rw [waveNumber_def, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hB : |(k i : ℝ)| ≤ (N : ℝ) :=
      hi_le.trans (hk.trans ((le_max_left B 0).trans (Int.le_ceil _)))
    obtain ⟨hl, hr⟩ := abs_le.mp hB
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  exact (Set.Finite.pi fun _ ↦ Set.finite_Icc (-N) N).subset hsub

/-- Exact global spectrum decomposition of `shakhovOp τ r` (`arXiv:2305.06612v1`, Theorem 1,
`main.tex:135`): the spectrum is the essential line $\{\mathrm{Re}\,\lambda = -1/\tau\}$ united
with the off-line discrete spectra over the finite ball $|\mathbf{k}| \le k_{\mathrm{crit}}$. -/
theorem shakhovOp_spectrum_eq_essential_union_bounded_modes {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    (shakhovOp τ r).spectrum =
      {lam : ℂ | lam.re = -(1 / τ)} ∪
        ⋃ (k : WaveVec) (_ : waveNumber k ≤ kCrit τ r),
          ((shakhovModeOp τ r k).spectrum \ {lam : ℂ | lam.re = -(1 / τ)}) := by
  ext lam
  rw [shakhovOp_spectrum hτ.ne' r, Set.mem_union, Set.mem_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨k, hlam⟩
    by_cases hre : lam.re = -(1 / τ)
    · exact Or.inl hre
    · refine Or.inr ⟨k, ?_⟩
      refine Set.mem_iUnion.mpr ⟨?_, hlam, hre⟩
      by_contra hgt
      push Not at hgt
      have hk : k ≠ 0 := fun h0 ↦ by
        subst h0
        have h0w : waveNumber 0 = 0 := by simp [waveNumber_def]
        linarith [kCrit_pos hτ r]
      rw [shakhovModeOp_spectrum_eq_essential_of_gt_kCrit hτ r hk hgt] at hlam
      exact hre hlam
  · rintro (hre | ⟨k, hmem⟩)
    · refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_⟩
      have hk : (fun i : Fin 3 ↦ if i = 0 then (1 : ℤ) else 0) ≠ 0 := fun h ↦ by
        have := congr_fun h 0; simp at this
      rw [mem_spectrum_shakhovModeOp_iff hk hτ.ne' r lam]
      exact Or.inl hre
    · obtain ⟨_, hlam, _⟩ := Set.mem_iUnion.mp hmem
      exact ⟨k, hlam⟩

/-- The global discrete spectrum $\sigma(\mathcal{L}) \setminus \sigma_{\mathrm{ess}}(\mathcal{L})$
of the full phase-space linearized Shakhov operator `shakhovOp τ r` is finite. -/
theorem finite_discreteSpectrum_shakhovOp {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    ((shakhovOp τ r).spectrum \ (shakhovOp τ r).essentialSpectrum).Finite := by
  have hsub : (shakhovOp τ r).spectrum \ (shakhovOp τ r).essentialSpectrum ⊆
      ⋃ k ∈ {k : WaveVec | waveNumber k ≤ kCrit τ r},
        ((shakhovModeOp τ r k).spectrum \ (shakhovModeOp τ r k).essentialSpectrum) := by
    intro lam ⟨hspec, hnot_ess⟩
    rw [shakhovOp_essentialSpectrum hτ.ne' r] at hnot_ess
    rw [shakhovOp_spectrum_eq_essential_union_bounded_modes hτ r] at hspec
    rcases hspec with hess | hmodes
    · exact absurd hess hnot_ess
    · obtain ⟨k, hmem⟩ := Set.mem_iUnion.mp hmodes
      obtain ⟨hk_le, hlam_k, hre_ne⟩ := Set.mem_iUnion.mp hmem
      refine Set.mem_biUnion hk_le ⟨hlam_k, ?_⟩
      by_cases hk0 : k = 0
      · subst hk0
        rw [shakhovModeOp_zero_essentialSpectrum hτ.ne' r, Set.mem_singleton_iff]
        intro hEq
        apply hre_ne
        have : lam.re = (-1 / τ : ℂ).re := congrArg Complex.re hEq
        simpa [neg_div] using this
      · rwa [shakhovModeOp_essentialSpectrum hk0 hτ.ne' r]
  exact ((finite_waveVec_waveNumber_le (kCrit τ r)).biUnion fun k _ ↦
    finite_discreteSpectrum_shakhovModeOp hτ r k).subset hsub

/-- Every element of the global discrete spectrum $\sigma(\mathcal{L}) \setminus
\sigma_{\mathrm{ess}}(\mathcal{L})$ is a genuine eigenvalue of `shakhovOp τ r`. -/
theorem discreteSpectrum_shakhovOp_subset_pointSpectrum {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    (shakhovOp τ r).spectrum \ (shakhovOp τ r).essentialSpectrum ⊆
      (shakhovOp τ r).pointSpectrum := by
  intro lam ⟨hspec, hnot_ess⟩
  rw [shakhovOp_essentialSpectrum hτ.ne' r] at hnot_ess
  rw [shakhovOp_spectrum hτ.ne' r] at hspec
  obtain ⟨k, hlam_k⟩ := Set.mem_iUnion.mp hspec
  rw [shakhovOp_pointSpectrum]
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [shakhovModeOp_zero_spectrum hτ.ne' r] at hlam_k
    rcases hlam_k with rfl | rfl | rfl
    · exfalso; apply hnot_ess; simp [neg_div]
    · exact (LinearPMap.mem_pointSpectrum_iff _).mpr ⟨⟨shakhovBasis 5, by simp⟩,
        fun h ↦ by
          dsimp only at h
          have := norm_shakhovBasis 5; rw [h, norm_zero] at this; norm_num at this,
        shakhovModeOp_zero_shakhovBasis_of_five_le τ r (by decide)⟩
    · exact (LinearPMap.mem_pointSpectrum_iff _).mpr ⟨⟨shakhovBasis 0, by simp⟩,
        fun h ↦ by
          dsimp only at h
          have := norm_shakhovBasis 0; rw [h, norm_zero] at this; norm_num at this,
        by rw [zero_smul]; exact shakhovModeOp_zero_shakhovBasis_of_lt_five τ r (by decide)⟩
  · exact (mem_spectrum_shakhovModeOp_iff_pointSpectrum hτ.ne' r k hnot_ess).mp hlam_k

/-- Every element of $\sigma(\mathcal{L}) \setminus \sigma_{\mathrm{ess}}(\mathcal{L})$ is an
isolated point of $\sigma(\mathcal{L})$. -/
theorem discreteSpectrum_shakhovOp_isolated {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {lam : ℂ}
    (hlam : lam ∈ (shakhovOp τ r).spectrum \ (shakhovOp τ r).essentialSpectrum) :
    lam ∉ closure ((shakhovOp τ r).spectrum \ {lam}) := by
  have hclosed_ess : IsClosed ((shakhovOp τ r).essentialSpectrum) := by
    rw [shakhovOp_essentialSpectrum hτ.ne' r]
    exact isClosed_eq Complex.continuous_re continuous_const
  have hclosed_disc :
      IsClosed (((shakhovOp τ r).spectrum \ (shakhovOp τ r).essentialSpectrum) \ {lam}) :=
    ((finite_discreteSpectrum_shakhovOp hτ r).subset Set.sdiff_subset).isClosed
  have hsub : (shakhovOp τ r).spectrum \ {lam} ⊆
      (shakhovOp τ r).essentialSpectrum ∪
        (((shakhovOp τ r).spectrum \ (shakhovOp τ r).essentialSpectrum) \ {lam}) := by
    intro z ⟨hz_spec, hz_ne⟩
    by_cases hz_ess : z ∈ (shakhovOp τ r).essentialSpectrum
    · exact Or.inl hz_ess
    · exact Or.inr ⟨⟨hz_spec, hz_ess⟩, hz_ne⟩
  intro hcl
  have hmem := closure_minimal hsub (hclosed_ess.union hclosed_disc) hcl
  rcases hmem with hess | ⟨_, hne⟩
  · exact hlam.2 hess
  · exact hne rfl

/-- **Theorem 1 (Global Spectral Theorem for the Linearized Shakhov Operator)**
(`arXiv:2305.06612v1`, Introduction, `main.tex:132--148`): for any relaxation time $\tau > 0$
and parameter $r = 1 - \mathrm{Pr} \in \mathbb{R}$,
1. the essential spectrum of $\mathcal{L}$ is the vertical line
   $\{\mathrm{Re}\,\lambda = -1/\tau\}$;
2. the full spectrum equals the essential line united with the off-line discrete eigenvalues over
   the finite set of modes $|\mathbf{k}| \le k_{\mathrm{crit}}(\tau, r)$;
3. every nonzero mode with $|\mathbf{k}| > k_{\mathrm{crit}}(\tau, r)$ has empty point spectrum;
4. the global discrete spectrum $\sigma(\mathcal{L}) \setminus \sigma_{\mathrm{ess}}(\mathcal{L})$
   is finite and consists exclusively of isolated eigenvalues of $\mathcal{L}$;
5. $k_{\mathrm{crit}}(\tau, r) = k_{\mathrm{crit}}(1, r) / \tau > 0$. -/
theorem shakhov_main_spectral_theorem {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    (shakhovOp τ r).essentialSpectrum = {lam : ℂ | lam.re = -(1 / τ)} ∧
    (shakhovOp τ r).spectrum =
      (shakhovOp τ r).essentialSpectrum ∪
        ⋃ (k : WaveVec) (_ : waveNumber k ≤ kCrit τ r),
          ((shakhovModeOp τ r k).spectrum \ (shakhovOp τ r).essentialSpectrum) ∧
    {k : WaveVec | waveNumber k ≤ kCrit τ r}.Finite ∧
    (∀ k : WaveVec, k ≠ 0 → kCrit τ r < waveNumber k →
      (shakhovModeOp τ r k).pointSpectrum = ∅) ∧
    ((shakhovOp τ r).spectrum \ (shakhovOp τ r).essentialSpectrum).Finite ∧
    (∀ lam ∈ (shakhovOp τ r).spectrum \ (shakhovOp τ r).essentialSpectrum,
      lam ∈ (shakhovOp τ r).pointSpectrum ∧
        lam ∉ closure ((shakhovOp τ r).spectrum \ {lam})) ∧
    kCrit τ r = kCrit 1 r / τ ∧ 0 < kCrit τ r := by
  have hess := shakhovOp_essentialSpectrum hτ.ne' r
  refine ⟨hess, ?_, finite_waveVec_waveNumber_le (kCrit τ r),
    fun k hk hkcrit ↦ shakhovModeOp_pointSpectrum_eq_empty_of_gt_kCrit hτ r hk hkcrit,
    finite_discreteSpectrum_shakhovOp hτ r,
    fun lam hlam ↦ ⟨discreteSpectrum_shakhovOp_subset_pointSpectrum hτ r hlam,
      discreteSpectrum_shakhovOp_isolated hτ r hlam⟩,
    kCrit_scaling τ r, kCrit_pos hτ r⟩
  rw [hess]
  exact shakhovOp_spectrum_eq_essential_union_bounded_modes hτ r

/-- **Theorem 1 ($\mathrm{Modes}_1$ regime)** (`arXiv:2305.06612v1`): for
$0 < r < 1$ and $\tau > 0$, at small $\tau |\mathbf{k}| > 0$, the six branches
`{shear_1, shear_2, diff_1, diff_2, ac_1, ac_1*}` yield six pairwise distinct eigenvalues of the
global operator `shakhovOp τ r` strictly above the essential spectrum $\{\mathrm{Re}\,\lambda =
-1/\tau\}$, with each shear eigenvalue having geometric multiplicity at least $2$. -/
theorem shakhovOp_modes1_regime {τ r : ℝ} (hτ : 0 < τ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ κ₀ > 0, ∀ k : WaveVec, k ≠ 0 → τ * waveNumber k < κ₀ →
      let t : ℝ := τ * waveNumber k
      let lamS1 : ℂ := (primaryShearW r t - 1) / (τ : ℂ)
      let lamS2 : ℂ := (secondaryShearW r t - 1) / (τ : ℂ)
      let lamD1 : ℂ := (waveNumber k : ℂ) * primaryDiffMu r t
      let lamD2 : ℂ := (secondaryDiffW r t - 1) / (τ : ℂ)
      let lamA1 : ℂ := (waveNumber k : ℂ) * primaryAcousticMu r t
      let lamA1c : ℂ := (waveNumber k : ℂ) * primaryAcousticConjMu r t
      (∀ lam ∈ [lamS1, lamS2, lamD1, lamD2, lamA1, lamA1c],
          lam ∈ (shakhovOp τ r).pointSpectrum ∧ -(1 / τ) < lam.re) ∧
        lamS1.im = 0 ∧ lamS2.im = 0 ∧ lamD1.im = 0 ∧ lamD2.im = 0 ∧
        0 < lamA1.im ∧ lamA1c = starRingEnd ℂ lamA1 ∧
        ([lamS1, lamS2, lamD1, lamD2, lamA1, lamA1c] : List ℂ).Nodup := by
  obtain ⟨κ₀, hκ₀, hspec⟩ := exists_six_distinct_hydrodynamic_eigenvalues hτ hr0 hr1
  refine ⟨κ₀, hκ₀, fun k hk hlt ↦ ?_⟩
  obtain ⟨hmem, hrest⟩ := hspec k hk hlt
  refine ⟨fun lam hl ↦ ?_, hrest⟩
  have ⟨hpt, hre⟩ := hmem lam hl
  exact ⟨by rw [shakhovOp_pointSpectrum]; exact Set.mem_iUnion.mpr ⟨k, hpt⟩, hre⟩

/-- **Theorem 1 ($\mathrm{Modes}_1 \to \mathrm{Modes}_2$ second-sound transition)**
(`arXiv:2305.06612v1`, Subsection 4.5): for sufficiently small
Prandtl number $\mathrm{Pr} = \varepsilon = 1 - r > 0$, fixed $\mathbf{k} \neq 0$, and
$\tau = (\varepsilon / 5) / |\mathbf{k}|$, the mode $\mathbf{k}$ exhibits six $\mathrm{Modes}_1$
eigenvalues while $5\mathbf{k}$ exhibits six $\mathrm{Modes}_2$ second-sound eigenvalues, all
belonging to the global point spectrum `(shakhovOp τ r).pointSpectrum` above $-1/\tau$. -/
theorem shakhovOp_modes1_to_modes2_regime :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ k : WaveVec, k ≠ 0 →
      let r := 1 - ε
      let τ := (ε / 5) / waveNumber k
      let kHigh : WaveVec := fun i ↦ 5 * k i
      (∃ sh1 sh2 diff1 diff2 ac : ℂ,
        sh1.im = 0 ∧ sh2.im = 0 ∧ diff1.im = 0 ∧ diff2.im = 0 ∧ 0 < ac.im ∧
        ([sh1, sh2, diff1, diff2, ac, conj ac] : List ℂ).Nodup ∧
        ∀ lam ∈ ([sh1, sh2, diff1, diff2, ac, conj ac] : List ℂ),
          lam ∈ (shakhovModeOp τ r k).pointSpectrum ∧
          lam ∈ (shakhovOp τ r).pointSpectrum ∧ -(1 / τ) < lam.re) ∧
      (∃ sh1 sh2 ac1 ac2 : ℂ,
        sh1.im = 0 ∧ sh2.im = 0 ∧ 0 < ac1.im ∧ 0 < ac2.im ∧ ac1 ≠ ac2 ∧
        ([sh1, sh2, ac1, conj ac1, ac2, conj ac2] : List ℂ).Nodup ∧
        ∀ lam ∈ ([sh1, sh2, ac1, conj ac1, ac2, conj ac2] : List ℂ),
          lam ∈ (shakhovModeOp τ r kHigh).pointSpectrum ∧
          lam ∈ (shakhovOp τ r).pointSpectrum ∧ -(1 / τ) < lam.re) := by
  obtain ⟨ε₀, hε₀, htr⟩ := exists_modes1_to_modes2_transition_for_small_prandtl
  refine ⟨ε₀, hε₀, fun ε hε k hk ↦ ?_⟩
  obtain ⟨⟨sh1, sh2, diff1, diff2, ac, h1, h2, h3, h4, h5, hnd1, hm1⟩,
    ⟨sh1', sh2', ac1, ac2, h1', h2', h3', h4', h5', hnd2, hm2⟩⟩ := htr ε hε k hk
  refine ⟨⟨sh1, sh2, diff1, diff2, ac, h1, h2, h3, h4, h5, hnd1, fun lam hl ↦ ?_⟩,
    ⟨sh1', sh2', ac1, ac2, h1', h2', h3', h4', h5', hnd2, fun lam hl ↦ ?_⟩⟩
  · obtain ⟨hpt, hre⟩ := hm1 lam hl
    exact ⟨hpt, by rw [shakhovOp_pointSpectrum]; exact Set.mem_iUnion.mpr ⟨k, hpt⟩, hre⟩
  · obtain ⟨hpt, hre⟩ := hm2 lam hl
    exact ⟨hpt, by rw [shakhovOp_pointSpectrum]; exact Set.mem_iUnion.mpr ⟨_, hpt⟩, hre⟩

/-! ### 2. Appendix II Paper-Namespace Recalls and Errata Counterexamples -/

/-- **Generalized Watson's Lemma** (`arXiv:2305.06612v1`, Appendix II, Lemma `\label{GWatson}`,
`main.tex:1344--1356`), recalled from `PaperLib.Analysis.Asymptotics.ComplexWatson`. -/
theorem generalized_watson_lemma {f : ℝ → ℂ} {ζ₀ : ℂ} {N : ℕ} {a β : ℕ → ℂ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi / 2)
    (hint : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-ζ₀ * (x : ℂ))) (Set.Ioi 0))
    (hβ0 : 0 < (β 0).re) (hβ_mono : ∀ n < N, (β n).re < (β (n + 1)).re)
    (hf : (fun x : ℝ ↦ f x - ∑ n ∈ Finset.range (N + 1), a n * (x : ℂ) ^ (β n - 1))
      =o[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ (x : ℂ) ^ (β N - 1))) :
    (fun ζ : ℂ ↦
      Asymptotics.complexLaplaceTransform f ζ -
        ∑ n ∈ Finset.range (N + 1), a n * Complex.Gamma (β n) * ζ ^ (-β n))
      =o[Filter.principal {ζ : ℂ | |ζ.arg| ≤ Real.pi / 2 - δ} ⊓ Bornology.cobounded ℂ]
      (fun ζ : ℂ ↦ ζ ^ (-β N)) :=
  Asymptotics.complex_watson_lemma hδ_pos hδ_le hint hβ0 hβ_mono hf

/-- Sectorial asymptotic expansion of `Complex.erfi` in the sharp sector
$|\arg \zeta| \le \pi/4 - \delta$ (`arXiv:2305.06612v1`, Appendix II,
`main.tex:1358--1382`), recalled from `PaperLib.Analysis.Asymptotics.ComplexWatson`. -/
theorem erfi_asymptotic_expansion {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi / 4) (N : ℕ) :
    (fun z : ℂ ↦
      Complex.erfi z -
        (Complex.exp (z ^ 2) / (Real.sqrt Real.pi * z)) *
          ∑ k ∈ Finset.range (N + 1), ((2 * k - 1)‼ : ℂ) / (2 * z ^ 2) ^ k)
      =o[Filter.principal {z : ℂ | 0 < z.re ∧ |z.arg| ≤ Real.pi / 4 - δ} ⊓
        Bornology.cobounded ℂ]
      (fun z : ℂ ↦ Complex.exp (z ^ 2) / z ^ (2 * N + 1)) :=
  Complex.isLittleO_erfi_sector_asymp hδ_pos hδ_le N

/-- Uniform upper-half-plane asymptotic expansion of $Z_+(\zeta)$ (`arXiv:2305.06612v1`,
Appendix II, `main.tex:1335--1337,1388`), recalled from
`PaperLib.Analysis.SpecialFunctions.PlasmaDispersion`. -/
theorem plasmaDispersionPos_asymptotic_expansion (N : ℕ) :
    ∃ C > 0, ∀ ζ : ℂ, 0 ≤ ζ.im → ζ ≠ 0 →
      ‖Complex.plasmaDispersionPos ζ +
        ∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1)‖ ≤
      C / ‖ζ‖ ^ (2 * N + 1) :=
  Complex.exists_bound_plasmaDispersionPos_asymp N

/-- Two-sided asymptotic expansion of $Z(\zeta)$ off the real axis (`arXiv:2305.06612v1`,
Subsection 4.3, `main.tex:776`), recalled from
`PaperLib.Analysis.SpecialFunctions.PlasmaDispersion`. -/
theorem plasmaDispersion_asymptotic_expansion (N : ℕ) :
    ∃ C > 0, ∀ ζ : ℂ, ζ.im ≠ 0 →
      ‖Complex.plasmaDispersion ζ +
        ∑ n ∈ Finset.range N, ((2 * n - 1)‼ : ℂ) / ζ ^ (2 * n + 1)‖ ≤
      C / ‖ζ‖ ^ (2 * N + 1) :=
  Complex.exists_bound_plasmaDispersion_asymp N

/-- Counterexample to the sign typo in `arXiv:2305.06612v1` Appendix II (`\label{ReImIplus}`,
`main.tex:1330`), which prints $\Im Z_+(x) = -\sqrt{\pi/2}\,e^{-x^2/2}$ instead of
$+\sqrt{\pi/2}\,e^{-x^2/2}$: at $x = 0$, $\Im Z_+(0) = \sqrt{\pi/2} \neq -\sqrt{\pi/2}$. -/
theorem im_plasmaDispersionPos_ofReal_sign_typo_counterexample :
    (Complex.plasmaDispersionPos ((0 : ℝ) : ℂ)).im ≠
      -Real.sqrt (Real.pi / 2) * Real.exp (-(0 : ℝ) ^ 2 / 2) := by
  rw [Complex.im_plasmaDispersionPos_ofReal]
  have hpos : 0 < Real.sqrt Real.pi / Real.sqrt 2 := by positivity
  norm_num
  linarith

/-- Counterexample to the denominator exponent typo in `arXiv:2305.06612v1` Appendix II
(`main.tex:1379`), which prints $(2\zeta)^n$ instead of $(2\zeta^2)^n$: at $n = 1, \zeta = 2$,
the exact coefficient is $1 / (2 \cdot 2^2)^1 = 1/8 \neq 1/4 = 1 / (2 \cdot 2)^1$. -/
theorem erfi_asymp_denom_typo_counterexample :
    (((2 * 1 - 1)‼ : ℂ) / (2 * (2 : ℂ) ^ 2) ^ 1) ≠
      (((2 * 1 - 1)‼ : ℂ) / (2 * (2 : ℂ)) ^ 1) := by
  norm_num

/-- Counterexample to the overly wide sector $|\arg \zeta| \le \pi/2 - \delta$ in
`arXiv:2305.06612v1` Appendix II (`main.tex:1382`) for the asymptotic expansion of $\mathrm{erfi}$:
along the ray $\zeta(t) = t(1 + 2\mathrm{i})$ (which satisfies $\pi/4 < |\arg \zeta(t)| < \pi/2$),
the expansion fails for every truncation order $N$. -/
theorem erfi_stokes_sector_counterexample (N : ℕ) :
    (∀ t : ℝ, 0 < t →
      0 < ((t : ℂ) * (1 + 2 * Complex.I)).re ∧
        Real.pi / 4 < |((t : ℂ) * (1 + 2 * Complex.I)).arg| ∧
        |((t : ℂ) * (1 + 2 * Complex.I)).arg| < Real.pi / 2) ∧
      ¬ ((fun t : ℝ ↦
          Complex.erfi ((t : ℂ) * (1 + 2 * Complex.I)) -
            (Complex.exp (((t : ℂ) * (1 + 2 * Complex.I)) ^ 2) /
                (Real.sqrt Real.pi * ((t : ℂ) * (1 + 2 * Complex.I)))) *
              ∑ k ∈ Finset.range (N + 1),
                ((2 * k - 1)‼ : ℂ) / (2 * ((t : ℂ) * (1 + 2 * Complex.I)) ^ 2) ^ k)
        =o[atTop]
        (fun t : ℝ ↦
          Complex.exp (((t : ℂ) * (1 + 2 * Complex.I)) ^ 2) /
            ((t : ℂ) * (1 + 2 * Complex.I)) ^ (2 * N + 1))) :=
  Complex.not_isLittleO_erfi_ray_one_add_two_I N

/-- Counterexample to the overly wide sector $|\arg \zeta| \le \pi/2 - \delta$ in
`arXiv:2305.06612v1` Appendix II (`\label{Ipsymptotic}`, `main.tex:1336,1388`) for the asymptotic
expansion of $Z_+(\zeta)$: along the lower-half-plane Stokes ray $\zeta(R) = R(1 - 2\mathrm{i})$,
$\|Z_+(\zeta(R))\| \to +\infty$ super-exponentially instead of decaying as $O(1/\zeta)$. -/
theorem plasmaDispersionPos_stokes_sector_counterexample :
    Tendsto (fun R : ℝ ↦ ‖Complex.plasmaDispersionPos ((R : ℂ) * (1 - 2 * Complex.I))‖)
      atTop atTop :=
  Complex.tendsto_norm_plasmaDispersionPos_stokes_ray

end Papers.arxiv_2305_06612

end
