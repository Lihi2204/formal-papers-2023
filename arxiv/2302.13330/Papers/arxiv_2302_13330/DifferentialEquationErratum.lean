module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.DifferentialEquationMethod

/-!
# Erratum 1 Counterexample: Untruncated Trend Hypothesis with `γ > 0`

Explicit counterexample disproving the literal untruncated statement of Theorem 2.1
(`\label{thm:differential_equation_method}`, `arXiv:2302.13330` lines 210--239) when $\gamma > 0$
under standard Lean axioms for *Power of $k$ Choices in the Semi-Random Graph Process* by Paweł
Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `erratum1_counterexample`: for $a = 1$, $n = 1024$, $L = 0$, $R = 1$, $S = \sigma_0 = 1$,
  $\delta = 0$, $\beta = 1 / 256$, $\gamma = 1 / 8$, $\lambda = 1 / 1024$, and
  $F \equiv 0$ on $\mathcal{D} = (-2, 2) \times (-5, 5)$, a finite-state adapted i.i.d. process
  satisfies all literal hypotheses of Theorem 2.1—including the untruncated Trend Hypothesis with
  $\delta = 0$ and the Boundedness Hypothesis on an event `Good` with `μ.real Goodᶜ ≤ γ`—while the
  good-trajectory event has probability at most
  `1 / 8 < 111 / 128 ≤ 1 - 2 a exp(-n λ^2 / (8 S β^2)) - γ`.

## Source correspondence

Source file: `main.tex`:
* Section 2.3 (`\label{thm:differential_equation_method}`, lines 210--239): explicit `γ > 0`
  counterexample to the literal untruncated Trend Hypothesis.

## Formalization Notes

* Erratum 1: in `main.tex` lines 221--225, the `Boundedness Hypothesis` allows bad increments of
  arbitrarily large negative size with probability $\le \gamma$, which can cancel rare upward drift
  so that the untruncated `Trend Hypothesis` holds with $\delta = 0$ while the `Good` trajectory
  escapes the $O(\lambda n)$ tube deterministically.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section Erratum1Counterexample

private def errN : ℕ := 1024

private abbrev ErrSample : Type := Fin 1024 → Bool

private noncomputable def errWeight (ω : ErrSample) : ℝ≥0∞ :=
  ∏ i : Fin 1024, if ω i then (1 / 8192 : ℝ≥0∞) else (8191 / 8192 : ℝ≥0∞)

private lemma errWeight_sum : ∑ ω : ErrSample, errWeight ω = 1 := by
  let w : Fin 1024 → Bool → ℝ≥0∞ :=
    fun _ b ↦ if b then (1 / 8192 : ℝ≥0∞) else (8191 / 8192 : ℝ≥0∞)
  have h1 : ∀ i : Fin 1024, ∑ b : Bool, w i b = 1 := fun _ ↦ by
    simp only [w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 8191 = 8192 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hprod : (∏ i : Fin 1024, ∑ b : Bool, w i b) = ∑ ω : ErrSample, ∏ i : Fin 1024, w i (ω i) :=
    Fintype.prod_sum w
  calc ∑ ω : ErrSample, errWeight ω
      = ∑ ω : ErrSample, ∏ i : Fin 1024, w i (ω i) := rfl
    _ = ∏ i : Fin 1024, ∑ b : Bool, w i b := hprod.symm
    _ = ∏ _ : Fin 1024, (1 : ℝ≥0∞) := Finset.prod_congr rfl fun i _ ↦ h1 i
    _ = 1 := Finset.prod_const_one

private noncomputable def errPMF : PMF ErrSample :=
  PMF.ofFintype errWeight errWeight_sum

private noncomputable def errMeas : Measure ErrSample :=
  errPMF.toMeasure

private lemma errMeas_isProb : IsProbabilityMeasure errMeas :=
  PMF.toMeasure.isProbabilityMeasure errPMF

private noncomputable def errStepRV (i : Fin 1024) (ω : ErrSample) : ℝ :=
  if ω i then -((8191 : ℝ) / 256) else (1 / 256 : ℝ)

private noncomputable def errY : Fin 1 → ℕ → ErrSample → ℝ
  | _, t, ω => ∑ s ∈ Finset.range (min t 1024), if h : s < 1024 then errStepRV ⟨s, h⟩ ω else 0

private def errProj (t : ℕ) (ω : ErrSample) : Fin (min t 1024) → Bool :=
  fun s ↦ ω ⟨s.1, lt_of_lt_of_le s.2 (min_le_right t 1024)⟩

private def errFilt : Filtration ℕ (inferInstance : MeasurableSpace ErrSample) where
  seq t := MeasurableSpace.comap (errProj t) inferInstance
  mono' t₁ t₂ ht s hs := by
    obtain ⟨A, _, rfl⟩ := hs
    refine ⟨(fun f : Fin (min t₂ 1024) → Bool ↦
      fun i : Fin (min t₁ 1024) ↦ f ⟨i.1, lt_of_lt_of_le i.2 (min_le_min_right 1024 ht)⟩) ⁻¹' A,
      MeasurableSet.of_discrete, rfl⟩
  le' t := (Measurable.of_discrete (f := errProj t)).comap_le

private lemma errY_stronglyAdapted : ∀ k : Fin 1, StronglyAdapted errFilt (errY k) := fun k t ↦ by
  have hk0 : k = 0 := Fin.eq_zero k
  subst hk0
  let g : (Fin (min t 1024) → Bool) → ℝ := fun p ↦
    ∑ s ∈ Finset.range (min t 1024),
      if h : s < min t 1024 then (if p ⟨s, h⟩ then -((8191 : ℝ) / 256) else (1 / 256 : ℝ)) else 0
  have heq : errY 0 t = g ∘ errProj t := by
    funext ω
    dsimp [errY, g, errProj]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_min : s < min t 1024 := Finset.mem_range.mp hs
    have hs_1024 : s < 1024 := lt_of_lt_of_le hs_min (min_le_right t 1024)
    simp [hs_min, hs_1024, errStepRV]
  rw [heq]
  exact (Measurable.of_discrete (f := g)).stronglyMeasurable.comp_measurable
    (measurable_iff_comap_le.mpr le_rfl)

private lemma errWeight_flip {i : Fin 1024} (ω : ErrSample) (hi : ω i = false) :
    (errMeas {Function.update ω i true}).toReal * (-((8191 : ℝ) / 256)) +
      (errMeas {ω}).toReal * (1 / 256 : ℝ) = 0 := by
  let rest : ℝ := ∏ j ∈ (Finset.univ.erase i),
    (if ω j then (1 / 8192 : ℝ) else (8191 / 8192 : ℝ))
  have hw_eq : ∀ ω' : ErrSample, (errMeas {ω'}).toReal =
      ∏ j : Fin 1024, (if ω' j then (1 / 8192 : ℝ) else (8191 / 8192 : ℝ)) := fun ω' ↦ by
    rw [errMeas, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
      errPMF, PMF.ofFintype_apply, errWeight, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    · simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  have h1 : (errMeas {Function.update ω i true}).toReal = (1 / 8192 : ℝ) * rest := by
    rw [hw_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      ite_eq_left_iff.mpr (by simp)]
    exact congrArg ((1 / 8192 : ℝ) * ·)
      (Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have h2 : (errMeas {ω}).toReal = (8191 / 8192 : ℝ) * rest := by
    rw [hw_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi,
      ite_eq_right_iff.mpr (by simp)]
  rw [h1, h2]
  ring

private lemma errStepRV_condExp_zero (_ : IsProbabilityMeasure errMeas) {t : ℕ} (ht : t < 1024) :
    errMeas[errStepRV ⟨t, ht⟩ | errFilt t] =ᵐ[errMeas] 0 := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (errFilt.le t)
    (Integrable.of_finite) (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable
  classical
  change MeasurableSet[MeasurableSpace.comap (errProj t) inferInstance] s at hs
  obtain ⟨A, _, rfl⟩ := hs
  simp only [Pi.zero_apply, integral_zero]
  change 0 = ∫ ω in errProj t ⁻¹' A, errStepRV ⟨t, ht⟩ ω ∂errMeas
  symm
  rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
  let f : ErrSample → ℝ := fun ω ↦
    (errMeas {ω}).toReal * (if errProj t ω ∈ A then errStepRV ⟨t, ht⟩ ω else 0)
  have hf_sum : ∑ ω : ErrSample,
      errMeas.real {ω} • (errProj t ⁻¹' A).indicator (errStepRV ⟨t, ht⟩) ω =
      ∑ ω : ErrSample, f ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp [f, Measure.real_def, smul_eq_mul, Set.indicator_apply]
  rw [hf_sum]
  let flip : ErrSample → ErrSample := fun ω ↦ Function.update ω ⟨t, ht⟩ (!(ω ⟨t, ht⟩))
  have hflip_inv : Function.Involutive flip := fun ω ↦ by
    funext j
    by_cases hj : j = ⟨t, ht⟩
    · subst hj; simp [flip]
    · simp [flip, Function.update_of_ne hj]
  have hsum_flip : ∑ ω : ErrSample, f (flip ω) = ∑ ω : ErrSample, f ω :=
    Fintype.sum_bijective flip hflip_inv.bijective _ _ fun _ ↦ rfl
  have hpair_zero : ∀ ω : ErrSample, f ω + f (flip ω) = 0 := fun ω ↦ by
    have hproj : errProj t (flip ω) = errProj t ω := by
      funext j
      have hj : (⟨j.1, lt_of_lt_of_le j.2 (min_le_right t 1024)⟩ : Fin 1024) ≠ ⟨t, ht⟩ := by
        intro h
        have hj_lt : j.1 < t := lt_of_lt_of_le j.2 (min_le_left t 1024)
        have h1 : j.1 = t := congrArg Fin.val h
        omega
      exact Function.update_of_ne hj _ _
    dsimp only [f]
    rw [hproj]
    by_cases hA : errProj t ω ∈ A
    · simp only [hA, ↓reduceIte]
      cases hwt : ω ⟨t, ht⟩
      · have hfl : flip ω = Function.update ω ⟨t, ht⟩ true := by
          dsimp only [flip]; rw [hwt]; rfl
        have hstep1 : errStepRV ⟨t, ht⟩ ω = (1 / 256 : ℝ) := by simp [errStepRV, hwt]
        have hstep2 : errStepRV ⟨t, ht⟩ (flip ω) = -((8191 : ℝ) / 256) := by
          rw [hfl, errStepRV, Function.update_self]; rfl
        rw [hstep1, hstep2, hfl, add_comm]
        exact errWeight_flip ω hwt
      · have hfl : flip ω = Function.update ω ⟨t, ht⟩ false := by
          dsimp only [flip]; rw [hwt]; rfl
        have hfl_self : Function.update (flip ω) ⟨t, ht⟩ true = ω := by
          funext j
          by_cases hj : j = ⟨t, ht⟩
          · subst hj; simp [hwt]
          · simp [flip, Function.update_of_ne hj]
        have hfl_0 : flip ω ⟨t, ht⟩ = false := by rw [hfl, Function.update_self]
        have hstep1 : errStepRV ⟨t, ht⟩ ω = -((8191 : ℝ) / 256) := by simp [errStepRV, hwt]
        have hstep2 : errStepRV ⟨t, ht⟩ (flip ω) = (1 / 256 : ℝ) := by
          rw [errStepRV, hfl_0]; rfl
        rw [hstep1, hstep2]
        simpa [hfl_self] using errWeight_flip (flip ω) hfl_0
    · simp [hA]
  have h2 : ∑ ω : ErrSample, f ω + ∑ ω : ErrSample, f (flip ω) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun ω _ ↦ hpair_zero ω
  rw [hsum_flip] at h2
  linarith

private lemma errMeas_coord_true (i : Fin 1024) :
    errMeas.real {ω : ErrSample | ω i = true} = (1 / 8192 : ℝ) := by
  have _ : IsProbabilityMeasure errMeas := errMeas_isProb
  have hw_eq : ∀ ω : ErrSample, (errMeas {ω}).toReal =
      ∏ j : Fin 1024, (if ω j then (1 / 8192 : ℝ) else (8191 / 8192 : ℝ)) := fun ω ↦ by
    rw [errMeas, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
      errPMF, PMF.ofFintype_apply, errWeight, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs
    · simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    · simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  let w' : Fin 1024 → Bool → ℝ := fun j b ↦
    if j = i then (if b then (1 / 8192 : ℝ) else 0)
    else (if b then (1 / 8192 : ℝ) else (8191 / 8192 : ℝ))
  have hreal_int : errMeas.real {ω : ErrSample | ω i = true} =
      ∫ ω, ({ω : ErrSample | ω i = true}.indicator fun _ ↦ (1 : ℝ)) ω ∂errMeas := by
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  have hprod_ω : ∀ ω : ErrSample,
      (errMeas {ω}).toReal * (if ω i then (1 : ℝ) else 0) = ∏ j : Fin 1024, w' j (ω j) :=
    fun ω ↦ by
      by_cases hω : ω i = true
      · rw [hω, ite_eq_left_iff.mpr (by simp), mul_one, hw_eq]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; simp [w', hω]
        · simp [w', hj]
      · have hωf : ω i = false := Bool.eq_false_iff.mpr hω
        rw [hωf, ite_eq_right_iff.mpr (by simp), mul_zero]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp [w', hωf]
  have hsum_w' : ∀ j : Fin 1024, ∑ b : Bool, w' j b = if j = i then (1 / 8192 : ℝ) else 1 :=
    fun j ↦ by
      by_cases hj : j = i
      · simp [w', hj]
      · simp only [w', hj, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]; norm_num
  rw [hreal_int]
  have hind_eq : ({ω : ErrSample | ω i = true}.indicator fun _ ↦ (1 : ℝ)) =
      fun ω ↦ if ω i then (1 : ℝ) else 0 := by
    funext ω; simp [Set.indicator_apply]
  rw [hind_eq, integral_fintype Integrable.of_finite]
  calc ∑ ω : ErrSample, (errMeas {ω}).toReal • (if ω i then (1 : ℝ) else 0)
      = ∑ ω : ErrSample, (errMeas {ω}).toReal * (if ω i then (1 : ℝ) else 0) := by
          simp_rw [smul_eq_mul]
    _ = ∑ ω : ErrSample, ∏ j : Fin 1024, w' j (ω j) := Finset.sum_congr rfl fun ω _ ↦ hprod_ω ω
    _ = ∏ j : Fin 1024, ∑ b : Bool, w' j b := (Fintype.prod_sum w').symm
    _ = ∏ j : Fin 1024, (if j = i then (1 / 8192 : ℝ) else 1) :=
          Finset.prod_congr rfl fun j _ ↦ hsum_w' j
    _ = (1 / 8192 : ℝ) := by simp

/-- **Erratum 1 Counterexample (`γ > 0`)**: there exists a concrete finite probability space,
bounded open domain `𝒟`, `L = 0`-Lipschitz drift `F ≡ 0` bounded by `R = 1` on `[0, 1]`,
`errFilt`-adapted process `errY` (`a = 1`, `n = 1024`), stopping time `T ≡ 1023`, and constants
`δ = 0`, `β = 1 / 256`, `γ = 1 / 8`, `lam = 1 / 1024`, `σ₀ = 1` satisfying **all** literal
hypotheses of `main.tex` Theorem 2.1—including the untruncated `Trend Hypothesis` (`δ = 0`) and
the `Boundedness Hypothesis` on `Good` (`μ.real Goodᶜ ≤ γ`)—while the trajectory fails to stay
within `< 3 * lam * exp (L * S) * n = 3` on `Good`, contradicting the stated lower bound
`1 - 2 * a * exp (-n * lam^2 / (8 * S * β^2)) - γ`. -/
theorem erratum1_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a n : ℕ) (𝒟 : Set (ℝ × (Fin a → ℝ))) (F : Fin a → ℝ × (Fin a → ℝ) → ℝ)
      (L R S : ℝ) (ℱ : Filtration ℕ mΩ) (Y : Fin a → ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
      (δ β γ lam σ₀ : ℝ) (y₀ : Fin a → ℝ) (y : ℝ → Fin a → ℝ) (Good : Set Ω),
      1 ≤ n ∧ IsOpen 𝒟 ∧ Bornology.IsBounded 𝒟 ∧ (0, y₀) ∈ 𝒟 ∧
      0 ≤ L ∧ 1 ≤ R ∧ 0 < S ∧ 0 ≤ σ₀ ∧ σ₀ ≤ S ∧ 0 ≤ δ ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      δ * (if 0 < L then min S L⁻¹ else S) + R / n ≤ lam ∧
      (∀ k : Fin a, ∀ p ∈ 𝒟, ∀ q ∈ 𝒟, |F k p - F k q| ≤ L * dist p q) ∧
      (∀ k : Fin a, ∀ p ∈ 𝒟, p.1 ∈ Set.Icc 0 S → |F k p| ≤ R) ∧
      (∀ k : Fin a, StronglyAdapted ℱ (Y k)) ∧
      (∀ k : Fin a, ∀ t : ℕ, Integrable (Y k t) μ) ∧
      IsStoppingTime ℱ T ∧
      (∀ ω, ∀ k : Fin a, |Y k 0 ω - y₀ k * n| ≤ lam * n) ∧
      (∀ t : ℕ, ∀ k : Fin a, ∀ᵐ ω ∂μ,
        (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime n 𝒟 Y ω →
        |μ[fun ω' ↦ Y k (t + 1) ω' - Y k t ω' | ℱ t] ω - F k (scaledState n Y t ω)| ≤ δ) ∧
      MeasurableSet Good ∧ μ.real Goodᶜ ≤ γ ∧
      (∀ ω ∈ Good, ∀ t : ℕ, ∀ k : Fin a, |Y k (t + 1) ω - Y k t ω| ≤ β) ∧
      IsODESystemSolOn F 𝒟 y₀ σ₀ y ∧
      (∀ s ∈ Set.Ico 0 σ₀,
        3 * lam * Real.exp (L * S) ≤ Metric.infDist (s, y s) (frontier 𝒟)) ∧
      μ.real {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω → t ≤ ⌊σ₀ * n⌋₊ →
        ∀ k : Fin a, |Y k t ω - y ((t : ℝ) / n) k * n| < 3 * lam * Real.exp (L * S) * n} <
        1 - 2 * (a : ℝ) * Real.exp (-(n : ℝ) * lam ^ 2 / (8 * S * β ^ 2)) - γ := by
  have _ : IsProbabilityMeasure errMeas := errMeas_isProb
  let 𝒟 : Set (ℝ × (Fin 1 → ℝ)) := {p | p.1 ∈ Set.Ioo (-2) 2 ∧ p.2 0 ∈ Set.Ioo (-5) 5}
  let F : Fin 1 → ℝ × (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
  let T : ErrSample → WithTop ℕ := fun _ ↦ ((1023 : ℕ) : WithTop ℕ)
  let y₀ : Fin 1 → ℝ := fun _ ↦ 0
  let y : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  let Good : Set ErrSample := {ω | ∀ i : Fin 1024, ω i = false}
  refine ⟨ErrSample, inferInstance, errMeas, errMeas_isProb, 1, 1024, 𝒟, F,
    0, 1, 1, errFilt, errY, T, 0, (1 / 256 : ℝ), (1 / 8 : ℝ), (1 / 1024 : ℝ), 1, y₀, y, Good, ?_⟩
  have h𝒟_eq : 𝒟 = Set.Ioo (-2 : ℝ) 2 ×ˢ
      Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioo (-5 : ℝ) 5) := by
    ext ⟨s, z⟩
    simp [𝒟]
  have h𝒟_open : IsOpen 𝒟 := by
    rw [h𝒟_eq]
    exact isOpen_Ioo.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have h𝒟_bdd : Bornology.IsBounded 𝒟 := by
    refine (Metric.isBounded_ball (x := (0 : ℝ × (Fin 1 → ℝ))) (r := 6)).subset ?_
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · change dist s 0 < 6
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [dist_pi_lt_iff (by norm_num)]
      intro k
      have hk0 : k = 0 := Fin.eq_zero k
      subst hk0
      rw [Real.dist_eq, Prod.snd_zero, Pi.zero_apply, sub_zero, abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hT_stop : IsStoppingTime errFilt T := fun t ↦ by
    change MeasurableSet[errFilt t] {ω | T ω ≤ (t : WithTop ℕ)}
    by_cases ht : 1023 ≤ t
    · exact (show {ω : ErrSample | T ω ≤ (t : WithTop ℕ)} = Set.univ from by
        ext ω; simp [T, ht]) ▸ (@MeasurableSet.univ ErrSample (errFilt t))
    · exact (show {ω : ErrSample | T ω ≤ (t : WithTop ℕ)} = ∅ from by
        ext ω; simp [T]; omega) ▸ (@MeasurableSet.empty ErrSample (errFilt t))
  have hGood_compl : Goodᶜ = ⋃ i : Fin 1024, {ω : ErrSample | ω i = true} := by
    ext ω
    simp [Good]
  have hGood_prob : errMeas.real Goodᶜ ≤ (1 / 8 : ℝ) := by
    rw [hGood_compl]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hsum : ∑ i : Fin 1024, errMeas.real {ω : ErrSample | ω i = true} = (1 / 8 : ℝ) := by
      simp_rw [errMeas_coord_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    exact hsum.le
  have htrend : ∀ t : ℕ, ∀ k : Fin 1, ∀ᵐ ω ∂errMeas,
      (t : WithTop ℕ) ≤ T ω → (t : WithTop ℕ) < domainExitTime 1024 𝒟 errY ω →
      |errMeas[fun ω' ↦ errY k (t + 1) ω' - errY k t ω' | errFilt t] ω -
        F k (scaledState 1024 errY t ω)| ≤ 0 := fun t k ↦ by
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    by_cases ht : t < 1024
    · have hdiff : (fun ω' ↦ errY 0 (t + 1) ω' - errY 0 t ω') = errStepRV ⟨t, ht⟩ := by
        funext ω'
        dsimp [errY]
        rw [Nat.min_eq_left (Nat.succ_le_of_lt ht), Nat.min_eq_left ht.le, Finset.sum_range_succ]
        simp [ht]
      rw [hdiff]
      filter_upwards [errStepRV_condExp_zero errMeas_isProb ht] with ω hce _ _
      simp [F, hce]
    · filter_upwards with ω htT _
      exfalso
      have h1 : t ≤ 1023 := by
        change (t : WithTop ℕ) ≤ ((1023 : ℕ) : WithTop ℕ) at htT
        exact_mod_cast htT
      omega
  have hdist : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      3 * (1 / 1024 : ℝ) * Real.exp (0 * 1) ≤ Metric.infDist (s, y s) (frontier 𝒟) := fun s hs ↦ by
    have hsub : Metric.ball (s, y s) 1 ⊆ 𝒟 := fun ⟨u, v⟩ huv ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at huv
      have hu : |u - s| < 1 := by simpa [Real.dist_eq] using huv.1
      have hv : |v 0 - 0| < 1 := by
        have hpi := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1)).mp huv.2 0
        simpa [y, Real.dist_eq] using hpi
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [abs_lt.mp hu, abs_lt.mp hv, hs.1, hs.2]
    have hinf_ge : 1 ≤ Metric.infDist (s, y s) 𝒟ᶜ := by
      have hcompl_ne : 𝒟ᶜ.Nonempty := compl_nonempty_of_isBounded h𝒟_bdd
      rw [Metric.le_infDist hcompl_ne]
      intro q hq
      by_contra! hlt
      exact hq (hsub (Metric.mem_ball.mpr (dist_comm q (s, y s) ▸ hlt)))
    have hmem_s : (s, y s) ∈ 𝒟 := ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp [y]⟩
    rw [← infDist_compl_eq_infDist_frontier_of_isBounded h𝒟_bdd hmem_s]
    norm_num; linarith
  have hsol : IsODESystemSolOn F 𝒟 y₀ 1 y := by
    rw [isODESystemSolOn_iff]
    refine ⟨by norm_num, rfl, continuousOn_const, ?_, ?_⟩
    · intro s hs
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp [y]⟩
    · intro s _ k
      have hk0 : k = 0 := Fin.eq_zero k
      subst hk0
      simpa [F, y] using hasDerivWithinAt_const s (Set.Ico 0 1) (0 : ℝ)
  have hevent_sub : {ω : ErrSample | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω → t ≤ ⌊(1 : ℝ) * 1024⌋₊ →
      ∀ k : Fin 1, |errY k t ω - y ((t : ℝ) / 1024) k * 1024| <
        3 * (1 / 1024 : ℝ) * Real.exp (0 * 1) * 1024} ⊆ Goodᶜ := by
    intro ω hω hgood
    have h1023 := hω 1023 (by simp [T]) (by norm_num) 0
    have hy_val : errY 0 1023 ω = (1023 : ℝ) / 256 := by
      dsimp [errY]
      rw [Nat.min_eq_left (by omega)]
      have hterm : ∀ s ∈ Finset.range 1023,
          (if h : s < 1024 then errStepRV ⟨s, h⟩ ω else 0) = (1 / 256 : ℝ) := fun s hs ↦ by
        have hs1024 : s < 1024 := lt_trans (Finset.mem_range.mp hs) (by omega)
        simp [hs1024, errStepRV, hgood ⟨s, hs1024⟩]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    dsimp only [y] at h1023
    rw [hy_val, zero_mul, sub_zero, zero_mul, Real.exp_zero] at h1023
    norm_num at h1023
  refine ⟨by norm_num, h𝒟_open, h𝒟_bdd, ⟨⟨by norm_num, by norm_num⟩, by simp [y₀]⟩,
    le_rfl, le_rfl, by norm_num, by norm_num, le_rfl, le_rfl, by norm_num, by norm_num,
    by norm_num, fun _ _ _ _ _ ↦ by simp [F], fun _ _ _ _ ↦ by simp [F],
    errY_stronglyAdapted, fun _ _ ↦ Integrable.of_finite, hT_stop,
    fun ω k ↦ by have hk0 : k = 0 := Fin.eq_zero k; subst hk0; simp [errY, y₀],
    htrend, MeasurableSet.of_discrete, hGood_prob, ?_, hsol, hdist, ?_⟩
  · intro ω hgood t k
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    by_cases ht : t < 1024
    · have hdiff : errY 0 (t + 1) ω - errY 0 t ω = errStepRV ⟨t, ht⟩ ω := by
        dsimp [errY]
        rw [Nat.min_eq_left (Nat.succ_le_of_lt ht), Nat.min_eq_left ht.le, Finset.sum_range_succ]
        simp [ht]
      rw [hdiff, errStepRV, hgood ⟨t, ht⟩]
      norm_num
    · have hdiff : errY 0 (t + 1) ω - errY 0 t ω = 0 := by
        dsimp [errY]
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), sub_self]
      rw [hdiff, abs_zero]
      norm_num
  · have hmeas_le : errMeas.real {ω : ErrSample | ∀ t : ℕ, (t : WithTop ℕ) ≤ T ω →
        t ≤ ⌊(1 : ℝ) * 1024⌋₊ → ∀ k : Fin 1,
          |errY k t ω - y ((t : ℝ) / 1024) k * 1024| <
            3 * (1 / 1024 : ℝ) * Real.exp (0 * 1) * 1024} ≤ (1 / 8 : ℝ) :=
      (measureReal_mono hevent_sub (measure_ne_top _ _)).trans hGood_prob
    have hexp_lt : Real.exp (-8 : ℝ) < (1 / 256 : ℝ) := by
      have he2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hpow : (256 : ℝ) < Real.exp 8 := by
        have h1 : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at h1
        norm_num at h1 ⊢
        exact h1
      rw [show (-8 : ℝ) = -(8 : ℝ) by norm_num, Real.exp_neg, inv_eq_one_div,
        div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hrhs : -(1024 : ℝ) * (1 / 1024 : ℝ) ^ 2 / (8 * 1 * (1 / 256 : ℝ) ^ 2) = -8 := by
      norm_num
    push_cast
    rw [hrhs]
    linarith

end Erratum1Counterexample

end Papers.arxiv_2302_13330
