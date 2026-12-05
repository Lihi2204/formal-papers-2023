module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Shuang Chen, Lianyong Qian,
   "Bell-INGARCH Model", arXiv:2311.11352, https://arxiv.org/abs/2311.11352. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11352.Defs
public import TauCeti.Probability.Process.MarkovChain

/-!
# One-Sided Markov Chain Realization for General, Linear, and Nonlinear Bell-INGARCH$(p, q)$

Constructs the Bell probability transition kernel `bellKernel`, the state-window update
`bellIngarchNextState`, and the homogeneous Markov transition kernels `bellIngarchKernel`,
`linearBellIngarchKernel`, and `nonlinearBellIngarchKernel` on `(Fin p → ℕ) × (Fin q → ℝ≥0)` for
Section 3 of Ying Wang, Shuang Chen, and Lianyong Qian, *Bell-INGARCH Model* (`arXiv:2311.11352v1`),
verifying the one-step recursion, strict intensity positivity, and conditional Bell singleton law
under `TauCeti.Probability.markovChainLaw`.

## Main declarations

- **Bell Markov kernel and state-window update**:
  `bellKernel`, `bellKernel_def`, `bellKernel_apply`, `instIsMarkovKernelBellKernel`,
  `bellIngarchNextState`, `bellIngarchNextState_def`, `bellIngarchNextState_apply`,
  `bellIngarchNextState_fst_zero`, `bellIngarchNextState_snd_zero`.
- **General, linear, and nonlinear Bell-INGARCH$(p, q)$ Markov kernels and step laws**:
  `bellIngarchKernel`, `bellIngarchKernel_def`, `instIsMarkovKernelBellIngarchKernel`,
  `bellIngarchKernel_apply`, `markovChainLaw_state_succ_ae_eq`,
  `markovChainLaw_intensity_succ_ae_eq`, `markovChainLaw_intensity_succ_pos_ae`,
  `markovChainLaw_condExp_singleton`, `linearBellIngarchKernel`,
  `instIsMarkovKernelLinearBellIngarchKernel`, `linearBellIngarchKernel_step_spec`,
  `nonlinearBellIngarchKernel`, `instIsMarkovKernelNonlinearBellIngarchKernel`,
  `nonlinearBellIngarchKernel_step_spec`.
- **One-sided `ℕ`-indexed model realizations and non-vacuity**:
  `isOneSidedGeneralBellIngarch11_markovChainLaw`, `isOneSidedLinearBellIngarch11_markovChainLaw`,
  `isNonlinearBellIngarch_markovChainLaw`, `exists_isNonlinearBellIngarch`.

## Source correspondence

Corresponds to Section 3 (`main.tex`, lines 122–145):
- General Bell-INGARCH$(p, q)$ feedback specification `\label{e3.1}` (`main.tex`, lines 124–129):
  `bellKernel`, `bellIngarchNextState`, `bellIngarchKernel`, `markovChainLaw_state_succ_ae_eq`,
  `markovChainLaw_intensity_succ_ae_eq`, `markovChainLaw_condExp_singleton`,
  `isOneSidedGeneralBellIngarch11_markovChainLaw`.
- Linear BELL-INGARCH$(p, q)$ recursion `\label{e3.2}` (`main.tex`, lines 135–138):
  `linearBellIngarchKernel`, `linearBellIngarchKernel_step_spec`,
  `isOneSidedLinearBellIngarch11_markovChainLaw`.
- Nonlinear perturbed BELL-INGARCH$(1, 1)$ recursion `\label{e3.3}` (`main.tex`, lines 140–145):
  `nonlinearBellIngarchKernel`, `nonlinearBellIngarchKernel_step_spec`,
  `isNonlinearBellIngarch_markovChainLaw`, `exists_isNonlinearBellIngarch`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_11352

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

private lemma condExp_indicator_of_forall_setLIntegral_eq {Ω : Type*} {mΩ m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {D : Set Ω} (hD : MeasurableSet[mΩ] D)
    {p : Ω → ℝ≥0∞} (hp_meas : Measurable[m] p) (hp_le : ∀ ω, p ω ≤ 1)
    (hlint : ∀ E, MeasurableSet[m] E →
      ∫⁻ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ = ∫⁻ ω in E, p ω ∂μ) :
    μ[Set.indicator D (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ] fun ω ↦ (p ω).toReal := by
  have h_trim : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hind_int : Integrable (Set.indicator D (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hD
  have hrhs_meas : Measurable[m] (fun ω ↦ (p ω).toReal) := hp_meas.ennreal_toReal
  have hrhs_int : Integrable (fun ω ↦ (p ω).toReal) μ := by
    refine Integrable.of_bound (hrhs_meas.mono hm le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hp_le ω)).trans_eq ENNReal.toReal_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hind_int
    (fun _ _ _ ↦ hrhs_int.integrableOn) (fun E hE _ ↦ ?_)
    hrhs_meas.stronglyMeasurable.aestronglyMeasurable).symm
  have hlhs_ofReal : ENNReal.ofReal (∫ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      ∫⁻ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hind_int.restrict
      (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ D <;> simp [hω]
  have hrhs_ofReal : ENNReal.ofReal (∫ ω in E, (p ω).toReal ∂μ) = ∫⁻ ω in E, p ω ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hrhs_int.restrict
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr fun ω ↦ ENNReal.ofReal_toReal ((hp_le ω).trans_lt ENNReal.one_lt_top).ne
  have h_eq : ENNReal.ofReal (∫ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      ENNReal.ofReal (∫ ω in E, (p ω).toReal ∂μ) := by
    rw [hlhs_ofReal, hrhs_ofReal, hlint E hE]
  rw [← ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
    h_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

private lemma markovChainLaw_setLIntegral_next_mem {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (κ : Kernel S S) [IsMarkovKernel κ]
    (n : ℕ) {A : Set (Fin (n + 1) → S)} (hA : MeasurableSet A) {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ ω in (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' A,
        Set.indicator {ω' : ℕ → S | ω' (n + 1) ∈ B} (fun _ ↦ (1 : ℝ≥0∞)) ω
        ∂TauCeti.Probability.markovChainLaw ν κ =
      ∫⁻ ω in (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' A, κ (ω n) B
        ∂TauCeti.Probability.markovChainLaw ν κ := by
  let μ := TauCeti.Probability.markovChainLaw ν κ
  let preMap : (ℕ → S) → (Fin (n + 1) → S) := fun ω i ↦ ω i.1
  have hpreMap : Measurable preMap := by fun_prop
  have hEv : MeasurableSet {ω : ℕ → S | ω (n + 1) ∈ B} :=
    hB.preimage (measurable_pi_apply (n + 1))
  have hrect : (preMap ⁻¹' A) ∩ {ω : ℕ → S | ω (n + 1) ∈ B} =
      (fun ω : ℕ → S ↦ (preMap ω, ω (n + 1))) ⁻¹' (A ×ˢ B) := by
    ext ω; simp [preMap]
  have hp_eq : μ.map preMap = TauCeti.Probability.prefixLaw μ (fun k ω ↦ ω k) (n + 1) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  rw [lintegral_indicator hEv, setLIntegral_const, one_mul, Measure.restrict_apply hEv,
    Set.inter_comm, hrect, ← Measure.map_apply (hpreMap.prodMk (measurable_pi_apply (n + 1)))
      (hA.prod hB),
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ n, hp_eq]
  exact TauCeti.Probability.prefixLaw_compProd_apply_prod (X := fun k (ω : ℕ → S) ↦ ω k)
    κ (fun k ↦ measurable_pi_apply k) n hA hB

private lemma markovChainLaw_condExp_indicator_mem {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (κ : Kernel S S) [IsMarkovKernel κ]
    (n : ℕ) {B : Set S} (hB : MeasurableSet B) :
    (TauCeti.Probability.markovChainLaw ν κ)[
        Set.indicator {ω : ℕ → S | ω (n + 1) ∈ B} (fun _ ↦ (1 : ℝ)) |
          Filtration.piLE n] =ᵐ[TauCeti.Probability.markovChainLaw ν κ]
      fun ω ↦ (κ (ω n)).real B := by
  refine condExp_indicator_of_forall_setLIntegral_eq (Filtration.piLE.le n)
    (hB.preimage (measurable_pi_apply (n + 1)))
    ((κ.measurable_coe hB).comp (Filtration.adapted_piLE (X := fun _ : ℕ ↦ S) n))
    (fun _ ↦ prob_le_one) fun E hE ↦ ?_
  rw [Filtration.piLE_eq_comap_prefix n] at hE
  obtain ⟨A, hA, rfl⟩ := hE
  exact markovChainLaw_setLIntegral_next_mem ν κ n hA hB

/-- The Bell distribution Markov kernel `θ ↦ bellMeasure θ` from `ℝ≥0` to `ℕ`. -/
def bellKernel : Kernel ℝ≥0 ℕ :=
  Kernel.mk bellMeasure measurable_bellMeasure

theorem bellKernel_def : bellKernel = Kernel.mk bellMeasure measurable_bellMeasure := by rfl

@[simp, grind =]
theorem bellKernel_apply (θ : ℝ≥0) : bellKernel θ = bellMeasure θ := by rfl

/-- `bellKernel` is a Markov kernel. -/
instance instIsMarkovKernelBellKernel : IsMarkovKernel bellKernel :=
  ⟨fun θ ↦ by rw [bellKernel_apply]; infer_instance⟩

/-- State-transition map on `(Fin p → ℕ) × (Fin q → ℝ≥0)` shifting the count window by a newly
sampled count `x : ℕ` and shifting the intensity window by `f s.1 s.2`. -/
def bellIngarchNextState (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (s : (Fin p → ℕ) × (Fin q → ℝ≥0)) (x : ℕ) : (Fin p → ℕ) × (Fin q → ℝ≥0) :=
  (fun i : Fin p ↦ if _ : i.1 = 0 then x else s.1 ⟨i.1 - 1, by omega⟩,
   fun j : Fin q ↦ if _ : j.1 = 0 then f s.1 s.2 else s.2 ⟨j.1 - 1, by omega⟩)

theorem bellIngarchNextState_def (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0) :
    bellIngarchNextState p q f = fun s x ↦
      (fun i : Fin p ↦ if _ : i.1 = 0 then x else s.1 ⟨i.1 - 1, by omega⟩,
       fun j : Fin q ↦ if _ : j.1 = 0 then f s.1 s.2 else s.2 ⟨j.1 - 1, by omega⟩) := by rfl

@[simp, grind =]
theorem bellIngarchNextState_apply (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (s : (Fin p → ℕ) × (Fin q → ℝ≥0)) (x : ℕ) :
    bellIngarchNextState p q f s x =
      (fun i : Fin p ↦ if _ : i.1 = 0 then x else s.1 ⟨i.1 - 1, by omega⟩,
       fun j : Fin q ↦ if _ : j.1 = 0 then f s.1 s.2 else s.2 ⟨j.1 - 1, by omega⟩) := by rfl

@[grind =]
theorem bellIngarchNextState_fst_zero {p q : ℕ} (hp : 1 ≤ p)
    (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0) (s : (Fin p → ℕ) × (Fin q → ℝ≥0)) (x : ℕ) :
    (bellIngarchNextState p q f s x).1 ⟨0, hp⟩ = x := by simp [bellIngarchNextState_apply]

@[grind =]
theorem bellIngarchNextState_snd_zero {p q : ℕ} (hq : 1 ≤ q)
    (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0) (s : (Fin p → ℕ) × (Fin q → ℝ≥0)) (x : ℕ) :
    (bellIngarchNextState p q f s x).2 ⟨0, hq⟩ = f s.1 s.2 := by simp [bellIngarchNextState_apply]

private lemma measurable_bellIngarchNextState (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2) :
    Measurable (fun sx : ((Fin p → ℕ) × (Fin q → ℝ≥0)) × ℕ ↦
      bellIngarchNextState p q f sx.1 sx.2) := by
  simp_rw [bellIngarchNextState_apply]
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_) (measurable_pi_iff.mpr fun j ↦ ?_)
  · by_cases hi : i.1 = 0
    · simp only [hi, dite_true]; exact measurable_snd
    · simp only [hi, dite_false]
      exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
  · by_cases hj : j.1 = 0
    · simp only [hj, dite_true]; exact hf.comp measurable_fst
    · simp only [hj, dite_false]
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)

/-- Homogeneous Markov transition kernel on `(Fin p → ℕ) × (Fin q → ℝ≥0)` for the general
Bell-INGARCH$(p, q)$ feedback map `f`: given `s = (xs, ls)`, draw `x ~ bellMeasure (f xs ls)` and
move to `bellIngarchNextState p q f s x`. -/
def bellIngarchKernel (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2) :
    Kernel ((Fin p → ℕ) × (Fin q → ℝ≥0)) ((Fin p → ℕ) × (Fin q → ℝ≥0)) :=
  (Kernel.id ×ₖ bellKernel.comap (fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2) hf).map
    (fun sx ↦ bellIngarchNextState p q f sx.1 sx.2)

theorem bellIngarchKernel_def (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2) :
    bellIngarchKernel p q f hf =
      (Kernel.id ×ₖ bellKernel.comap (fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2) hf).map
        (fun sx ↦ bellIngarchNextState p q f sx.1 sx.2) := by rfl

/-- `bellIngarchKernel p q f hf` is a Markov kernel. -/
instance instIsMarkovKernelBellIngarchKernel (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2) :
    IsMarkovKernel (bellIngarchKernel p q f hf) := by
  rw [bellIngarchKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_bellIngarchNextState p q f hf)

@[simp, grind =]
theorem bellIngarchKernel_apply (p q : ℕ) (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2)
    (s : (Fin p → ℕ) × (Fin q → ℝ≥0)) :
    bellIngarchKernel p q f hf s =
      (bellMeasure (f s.1 s.2)).map (bellIngarchNextState p q f s) := by
  rw [bellIngarchKernel_def, Kernel.map_apply _ (measurable_bellIngarchNextState p q f hf),
    Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, bellKernel_apply, Measure.dirac_prod,
    Measure.map_map (measurable_bellIngarchNextState p q f hf) measurable_prodMk_left]
  rfl

/-- Under `markovChainLaw ν (bellIngarchKernel p q f hf)`, for `1 ≤ p` and every `n : ℕ`, the
next state `ω (n + 1)` almost surely equals the deterministic window update of `ω n` driven by the
leading count `(ω (n + 1)).1 ⟨0, hp⟩`. -/
theorem markovChainLaw_state_succ_ae_eq {p q : ℕ} (hp : 1 ≤ p)
    (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2)
    (ν : Measure ((Fin p → ℕ) × (Fin q → ℝ≥0))) [IsProbabilityMeasure ν] (n : ℕ) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (bellIngarchKernel p q f hf),
      ω (n + 1) = bellIngarchNextState p q f (ω n) ((ω (n + 1)).1 ⟨0, hp⟩) := by
  let S := (Fin p → ℕ) × (Fin q → ℝ≥0)
  let μ := TauCeti.Probability.markovChainLaw ν (bellIngarchKernel p q f hf)
  let bad : Set (S × S) :=
    {ss' : S × S | ss'.2 ≠ bellIngarchNextState p q f ss'.1 (ss'.2.1 ⟨0, hp⟩)}
  have hbad_meas : MeasurableSet bad := by
    have hmap_rhs : Measurable (fun ss' : S × S ↦
        bellIngarchNextState p q f ss'.1 (ss'.2.1 ⟨0, hp⟩)) :=
      (measurable_bellIngarchNextState p q f hf).comp
        (measurable_fst.prodMk ((measurable_pi_apply (⟨0, hp⟩ : Fin p)).comp
          (measurable_fst.comp measurable_snd)))
    exact (measurableSet_eq_fun measurable_snd hmap_rhs).compl
  have hpair_meas : Measurable (fun ω : ℕ → S ↦ (ω n, ω (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  rw [ae_iff]
  change μ ((fun ω : ℕ → S ↦ (ω n, ω (n + 1))) ⁻¹' bad) = 0
  rw [← Measure.map_apply hpair_meas hbad_meas,
    TauCeti.Probability.markovChainLaw_map_pair_succ ν (bellIngarchKernel p q f hf) n,
    Measure.compProd_apply hbad_meas]
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hbad_meas)).mpr
    (Eventually.of_forall fun s ↦ ?_)
  have hstep_meas : Measurable (bellIngarchNextState p q f s) :=
    (measurable_bellIngarchNextState p q f hf).comp measurable_prodMk_left
  dsimp only [Pi.zero_apply]
  rw [bellIngarchKernel_apply,
    Measure.map_apply hstep_meas (hbad_meas.preimage measurable_prodMk_left)]
  have hempty : bellIngarchNextState p q f s ⁻¹' (Prod.mk s ⁻¹' bad) = ∅ := by
    ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hmem; exact hmem (by rw [bellIngarchNextState_fst_zero])
  rw [hempty, measure_empty]

/-- Under `markovChainLaw ν (bellIngarchKernel p q f hf)`, for `1 ≤ q` and every `n : ℕ`, the
leading intensity `(ω (n + 1)).2 ⟨0, hq⟩` satisfies the exact recursion `f (ω n).1 (ω n).2` almost
surely. -/
theorem markovChainLaw_intensity_succ_ae_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2)
    (ν : Measure ((Fin p → ℕ) × (Fin q → ℝ≥0))) [IsProbabilityMeasure ν] (n : ℕ) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (bellIngarchKernel p q f hf),
      (ω (n + 1)).2 ⟨0, hq⟩ = f (ω n).1 (ω n).2 := by
  filter_upwards [markovChainLaw_state_succ_ae_eq hp f hf ν n] with ω hω
  simpa only [bellIngarchNextState_snd_zero] using
    congrArg (fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ s.2 ⟨0, hq⟩) hω

/-- When `0 < f xs ls` everywhere, the Markov chain intensity `(ω (n + 1)).2 ⟨0, hq⟩` is almost
surely strictly positive for every `n : ℕ`. -/
theorem markovChainLaw_intensity_succ_pos_ae {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0} (hf_pos : ∀ xs ls, 0 < f xs ls)
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2)
    (ν : Measure ((Fin p → ℕ) × (Fin q → ℝ≥0))) [IsProbabilityMeasure ν] (n : ℕ) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (bellIngarchKernel p q f hf),
      0 < (ω (n + 1)).2 ⟨0, hq⟩ := by
  filter_upwards [markovChainLaw_intensity_succ_ae_eq hp hq f hf ν n] with ω hω
  rw [hω]; exact hf_pos (ω n).1 (ω n).2

/-- One-step conditional Bell singleton law for `markovChainLaw ν (bellIngarchKernel p q f hf)`:
for every `n : ℕ` and `k : ℕ`, the conditional probability that the newly generated count
`(ω (n + 1)).1 ⟨0, hp⟩` equals `k` given `Filtration.piLE n` is almost surely
`(bellMeasure (f (ω n).1 (ω n).2)).real {k}`. -/
theorem markovChainLaw_condExp_singleton {p q : ℕ} (hp : 1 ≤ p)
    (f : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0)
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2)
    (ν : Measure ((Fin p → ℕ) × (Fin q → ℝ≥0))) [IsProbabilityMeasure ν] (n k : ℕ) :
    (TauCeti.Probability.markovChainLaw ν (bellIngarchKernel p q f hf))[
        Set.indicator {ω | (ω (n + 1)).1 ⟨0, hp⟩ = k} (fun _ ↦ (1 : ℝ)) |
          Filtration.piLE n] =ᵐ[TauCeti.Probability.markovChainLaw ν (bellIngarchKernel p q f hf)]
      fun ω ↦ (bellMeasure (f (ω n).1 (ω n).2)).real {k} := by
  let B : Set ((Fin p → ℕ) × (Fin q → ℝ≥0)) := {s | s.1 ⟨0, hp⟩ = k}
  have hB : MeasurableSet B :=
    (measurableSet_singleton k).preimage
      ((measurable_pi_apply (⟨0, hp⟩ : Fin p)).comp measurable_fst)
  filter_upwards [markovChainLaw_condExp_indicator_mem ν (bellIngarchKernel p q f hf) n hB]
    with ω hω
  have hstep_meas : Measurable (bellIngarchNextState p q f (ω n)) :=
    (measurable_bellIngarchNextState p q f hf).comp measurable_prodMk_left
  have hpre : bellIngarchNextState p q f (ω n) ⁻¹' B = {k} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, B, Set.mem_ofPred_eq,
      bellIngarchNextState_fst_zero]
  refine hω.trans ?_
  rw [Measure.real, bellIngarchKernel_apply, Measure.map_apply hstep_meas hB, hpre, ← Measure.real]

/-- Markov transition kernel for the parameter-linear Bell-INGARCH$(p, q)$ recursion
`α₀ + ∑ i, α i * xs i + ∑ j, β j * ls j`. -/
def linearBellIngarchKernel (p q : ℕ) (α₀ : ℝ≥0) (α : Fin p → ℝ≥0) (β : Fin q → ℝ≥0) :
    Kernel ((Fin p → ℕ) × (Fin q → ℝ≥0)) ((Fin p → ℕ) × (Fin q → ℝ≥0)) :=
  bellIngarchKernel p q (fun xs ls ↦ α₀ + ∑ i, α i * (xs i : ℝ≥0) + ∑ j, β j * ls j) (by
    refine (measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)).add
      (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    · exact measurable_const.mul (Measurable.of_discrete.comp
        ((measurable_pi_apply i).comp measurable_fst))
    · exact measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))

/-- `linearBellIngarchKernel` is a Markov kernel. -/
instance instIsMarkovKernelLinearBellIngarchKernel (p q : ℕ) (α₀ : ℝ≥0) (α : Fin p → ℝ≥0)
    (β : Fin q → ℝ≥0) : IsMarkovKernel (linearBellIngarchKernel p q α₀ α β) := by
  dsimp only [linearBellIngarchKernel]; infer_instance

/-- For `0 < α₀`, the one-sided Markov chain driven by `linearBellIngarchKernel` satisfies the
linear recursion, strict intensity positivity, and conditional Bell singleton law at every step
`n : ℕ`. -/
theorem linearBellIngarchKernel_step_spec {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {α₀ : ℝ≥0} (hα₀ : 0 < α₀) (α : Fin p → ℝ≥0) (β : Fin q → ℝ≥0)
    (ν : Measure ((Fin p → ℕ) × (Fin q → ℝ≥0))) [IsProbabilityMeasure ν] (n : ℕ) :
    (∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (linearBellIngarchKernel p q α₀ α β),
      (ω (n + 1)).2 ⟨0, hq⟩ =
        α₀ + ∑ i, α i * ((ω n).1 i : ℝ≥0) + ∑ j, β j * (ω n).2 j ∧
      0 < (ω (n + 1)).2 ⟨0, hq⟩) ∧
    ∀ k : ℕ,
      (TauCeti.Probability.markovChainLaw ν (linearBellIngarchKernel p q α₀ α β))[
          Set.indicator {ω | (ω (n + 1)).1 ⟨0, hp⟩ = k} (fun _ ↦ (1 : ℝ)) |
            Filtration.piLE n] =ᵐ[TauCeti.Probability.markovChainLaw ν
              (linearBellIngarchKernel p q α₀ α β)]
        fun ω ↦ (bellMeasure
          (α₀ + ∑ i, α i * ((ω n).1 i : ℝ≥0) + ∑ j, β j * (ω n).2 j)).real {k} := by
  dsimp only [linearBellIngarchKernel]
  refine ⟨?_, fun k ↦ markovChainLaw_condExp_singleton hp _ _ ν n k⟩
  filter_upwards [markovChainLaw_intensity_succ_ae_eq hp hq _ _ ν n,
    markovChainLaw_intensity_succ_pos_ae hp hq (fun _ _ ↦ by positivity) _ ν n] with ω h1 h2
  exact ⟨h1, h2⟩

/-- Markov transition kernel for the nonlinear Bell-INGARCH$(1, 1)$ recursion
`α₀ / (1 + ls 0) ^ γ + α₁ * xs 0 + β₁ * ls 0`. -/
def nonlinearBellIngarchKernel (α₀ α₁ β₁ γ : ℝ≥0) :
    Kernel ((Fin 1 → ℕ) × (Fin 1 → ℝ≥0)) ((Fin 1 → ℕ) × (Fin 1 → ℝ≥0)) :=
  bellIngarchKernel 1 1
    (fun xs ls ↦ α₀ / (1 + ls 0) ^ (γ : ℝ) + α₁ * (xs 0 : ℝ≥0) + β₁ * ls 0) (by
      have hls : Measurable (fun s : (Fin 1 → ℕ) × (Fin 1 → ℝ≥0) ↦ s.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have hxs : Measurable (fun s : (Fin 1 → ℕ) × (Fin 1 → ℝ≥0) ↦ (s.1 0 : ℝ≥0)) :=
        Measurable.of_discrete.comp ((measurable_pi_apply 0).comp measurable_fst)
      exact ((measurable_const.div ((measurable_const.add hls).pow_const (γ : ℝ))).add
        (measurable_const.mul hxs)).add (measurable_const.mul hls))

/-- `nonlinearBellIngarchKernel` is a Markov kernel. -/
instance instIsMarkovKernelNonlinearBellIngarchKernel (α₀ α₁ β₁ γ : ℝ≥0) :
    IsMarkovKernel (nonlinearBellIngarchKernel α₀ α₁ β₁ γ) := by
  dsimp only [nonlinearBellIngarchKernel]; infer_instance

/-- For `0 < α₀`, the one-sided Markov chain driven by `nonlinearBellIngarchKernel` satisfies the
nonlinear `(1, 1)` recursion, strict intensity positivity, and conditional Bell singleton law at
every step `n : ℕ`. -/
theorem nonlinearBellIngarchKernel_step_spec {α₀ : ℝ≥0} (hα₀ : 0 < α₀) (α₁ β₁ γ : ℝ≥0)
    (ν : Measure ((Fin 1 → ℕ) × (Fin 1 → ℝ≥0))) [IsProbabilityMeasure ν] (n : ℕ) :
    (∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (nonlinearBellIngarchKernel α₀ α₁ β₁ γ),
      (ω (n + 1)).2 0 =
        α₀ / (1 + (ω n).2 0) ^ (γ : ℝ) + α₁ * ((ω n).1 0 : ℝ≥0) + β₁ * (ω n).2 0 ∧
      0 < (ω (n + 1)).2 0) ∧
    ∀ k : ℕ,
      (TauCeti.Probability.markovChainLaw ν (nonlinearBellIngarchKernel α₀ α₁ β₁ γ))[
          Set.indicator {ω | (ω (n + 1)).1 0 = k} (fun _ ↦ (1 : ℝ)) |
            Filtration.piLE n] =ᵐ[TauCeti.Probability.markovChainLaw ν
              (nonlinearBellIngarchKernel α₀ α₁ β₁ γ)]
        fun ω ↦ (bellMeasure
          (α₀ / (1 + (ω n).2 0) ^ (γ : ℝ) + α₁ * ((ω n).1 0 : ℝ≥0) + β₁ * (ω n).2 0)).real {k} := by
  have hpos_link (xs : Fin 1 → ℕ) (ls : Fin 1 → ℝ≥0) :
      0 < α₀ / (1 + ls 0) ^ (γ : ℝ) + α₁ * (xs 0 : ℝ≥0) + β₁ * ls 0 := by
    have hden_pos : (0 : ℝ≥0) < (1 + ls 0) ^ (γ : ℝ) := by
      have hbase : (0 : ℝ) < ((1 + ls 0 : ℝ≥0) : ℝ) := by
        exact_mod_cast (by positivity : 0 < 1 + ls 0)
      exact NNReal.coe_pos.mp (by rw [NNReal.coe_rpow]; exact Real.rpow_pos_of_pos hbase _)
    have hdiv_pos : 0 < α₀ / (1 + ls 0) ^ (γ : ℝ) := div_pos hα₀ hden_pos
    positivity
  dsimp only [nonlinearBellIngarchKernel]
  refine ⟨?_, fun k ↦ markovChainLaw_condExp_singleton le_rfl _ _ ν n k⟩
  filter_upwards [markovChainLaw_intensity_succ_ae_eq le_rfl le_rfl _ _ ν n,
    markovChainLaw_intensity_succ_pos_ae le_rfl le_rfl hpos_link _ ν n] with ω h1 h2
  exact ⟨h1, h2⟩

private lemma bellIngarchKernel_congr {p q : ℕ} {f g : (Fin p → ℕ) → (Fin q → ℝ≥0) → ℝ≥0}
    (hf : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ f s.1 s.2)
    (hg : Measurable fun s : (Fin p → ℕ) × (Fin q → ℝ≥0) ↦ g s.1 s.2)
    (h : f = g) : bellIngarchKernel p q f hf = bellIngarchKernel p q g hg := by
  subst h; rfl

private lemma markovChainLaw_congr {S : Type*} [MeasurableSpace S]
    (ν : Measure S) {κ₁ κ₂ : Kernel S S}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) :
    TauCeti.Probability.markovChainLaw ν κ₁ = TauCeti.Probability.markovChainLaw ν κ₂ := by
  subst h; rfl

/-- Under `markovChainLaw ν (bellIngarchKernel 1 1 (fun xs ls ↦ f (xs 0) (ls 0)) hf)`, the
coordinate count process and one-step predictable intensity satisfy
`IsOneSidedGeneralBellIngarch11 f Filtration.piLE`. -/
theorem isOneSidedGeneralBellIngarch11_markovChainLaw (f : ℕ → ℝ≥0 → ℝ≥0)
    (hf : Measurable fun s : (Fin 1 → ℕ) × (Fin 1 → ℝ≥0) ↦ f (s.1 0) (s.2 0))
    (hf_pos : ∀ x l, 0 < f x l)
    (ν : Measure ((Fin 1 → ℕ) × (Fin 1 → ℝ≥0))) [IsProbabilityMeasure ν] :
    IsOneSidedGeneralBellIngarch11 f Filtration.piLE
      (fun t ω ↦ (ω t).1 0)
      (fun t ω ↦ match t with
        | 0 => (ω 0).2 0
        | t + 1 => f ((ω t).1 0) ((ω t).2 0))
      (TauCeti.Probability.markovChainLaw ν
        (bellIngarchKernel 1 1 (fun xs ls ↦ f (xs 0) (ls 0)) hf)) := by
  refine isOneSidedGeneralBellIngarch11_iff.mpr ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    exact ((measurable_pi_apply 0).comp measurable_fst).comp (Filtration.adapted_piLE t)
  · exact ((measurable_pi_apply 0).comp measurable_snd).comp (Filtration.adapted_piLE 0)
  · intro t
    exact hf.comp (Filtration.adapted_piLE t)
  · intro t
    exact Eventually.of_forall fun ω ↦ hf_pos ((ω t).1 0) ((ω t).2 0)
  · intro t k
    exact markovChainLaw_condExp_singleton le_rfl (fun xs ls ↦ f (xs 0) (ls 0)) hf ν t k
  · intro t
    cases t with
    | zero => exact Eventually.of_forall fun _ ↦ rfl
    | succ s =>
      filter_upwards [markovChainLaw_intensity_succ_ae_eq le_rfl le_rfl
        (fun xs ls ↦ f (xs 0) (ls 0)) hf ν s] with ω hω
      exact congrArg (f ((ω (s + 1)).1 0)) hω

/-- For `0 < α₀`, the one-sided Markov chain driven by
`linearBellIngarchKernel 1 1 α₀ (fun _ ↦ α₁) (fun _ ↦ β₁)` satisfies
`IsOneSidedLinearBellIngarch11 α₀ α₁ β₁ Filtration.piLE`. -/
theorem isOneSidedLinearBellIngarch11_markovChainLaw {α₀ : ℝ≥0} (hα₀ : 0 < α₀) (α₁ β₁ : ℝ≥0)
    (ν : Measure ((Fin 1 → ℕ) × (Fin 1 → ℝ≥0))) [IsProbabilityMeasure ν] :
    IsOneSidedLinearBellIngarch11 α₀ α₁ β₁ Filtration.piLE
      (fun t ω ↦ (ω t).1 0)
      (fun t ω ↦ match t with
        | 0 => (ω 0).2 0
        | t + 1 => α₀ + α₁ * ((ω t).1 0 : ℝ≥0) + β₁ * (ω t).2 0)
      (TauCeti.Probability.markovChainLaw ν
        (linearBellIngarchKernel 1 1 α₀ (fun _ ↦ α₁) (fun _ ↦ β₁))) := by
  have hf : Measurable (fun s : (Fin 1 → ℕ) × (Fin 1 → ℝ≥0) ↦
      α₀ + α₁ * (s.1 0 : ℝ≥0) + β₁ * s.2 0) :=
    (measurable_const.add (measurable_const.mul
      (Measurable.of_discrete.comp ((measurable_pi_apply 0).comp measurable_fst)))).add
      (measurable_const.mul ((measurable_pi_apply 0).comp measurable_snd))
  have hkern : linearBellIngarchKernel 1 1 α₀ (fun _ ↦ α₁) (fun _ ↦ β₁) =
      bellIngarchKernel 1 1 (fun xs ls ↦ α₀ + α₁ * (xs 0 : ℝ≥0) + β₁ * ls 0) hf :=
    bellIngarchKernel_congr _ hf (by funext xs ls; simp)
  rw [markovChainLaw_congr ν hkern]
  exact isOneSidedLinearBellIngarch11_iff.mpr <| isOneSidedGeneralBellIngarch11_iff.mp <|
    isOneSidedGeneralBellIngarch11_markovChainLaw
      (fun x l ↦ α₀ + α₁ * (x : ℝ≥0) + β₁ * l) hf (fun _ _ ↦ by positivity) ν

/-- For `0 < α₀`, the one-sided Markov chain driven by `nonlinearBellIngarchKernel α₀ α₁ β₁ γ`
satisfies `IsNonlinearBellIngarch α₀ α₁ β₁ γ Filtration.piLE`. -/
theorem isNonlinearBellIngarch_markovChainLaw {α₀ : ℝ≥0} (hα₀ : 0 < α₀) (α₁ β₁ γ : ℝ≥0)
    (ν : Measure ((Fin 1 → ℕ) × (Fin 1 → ℝ≥0))) [IsProbabilityMeasure ν] :
    IsNonlinearBellIngarch α₀ α₁ β₁ γ Filtration.piLE
      (fun t ω ↦ (ω t).1 0)
      (fun t ω ↦ match t with
        | 0 => (ω 0).2 0
        | t + 1 =>
            α₀ / (1 + (ω t).2 0) ^ (γ : ℝ) + α₁ * ((ω t).1 0 : ℝ≥0) + β₁ * (ω t).2 0)
      (TauCeti.Probability.markovChainLaw ν (nonlinearBellIngarchKernel α₀ α₁ β₁ γ)) := by
  have hpos (x : ℕ) (l : ℝ≥0) :
      0 < α₀ / (1 + l) ^ (γ : ℝ) + α₁ * (x : ℝ≥0) + β₁ * l := by
    have hden_pos : (0 : ℝ≥0) < (1 + l) ^ (γ : ℝ) := by
      have hbase : (0 : ℝ) < ((1 + l : ℝ≥0) : ℝ) := by
        exact_mod_cast (by positivity : 0 < 1 + l)
      exact NNReal.coe_pos.mp (by rw [NNReal.coe_rpow]; exact Real.rpow_pos_of_pos hbase _)
    have hdiv_pos : 0 < α₀ / (1 + l) ^ (γ : ℝ) := div_pos hα₀ hden_pos
    positivity
  rw [isNonlinearBellIngarch_def]
  dsimp only [nonlinearBellIngarchKernel]
  exact isOneSidedGeneralBellIngarch11_markovChainLaw
    (fun x l ↦ α₀ / (1 + l) ^ (γ : ℝ) + α₁ * (x : ℝ≥0) + β₁ * l) _ hpos ν

/-- Unconditional non-vacuity witness for `IsNonlinearBellIngarch`: for every `α₀ > 0` and
`α₁, β₁, γ : ℝ≥0`, there exists a filtered probability space carrying a one-sided nonlinear
Bell-INGARCH$(1, 1)$ process with those parameters. -/
theorem exists_isNonlinearBellIngarch {α₀ : ℝ≥0} (hα₀ : 0 < α₀) (α₁ β₁ γ : ℝ≥0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℕ)
      (lam : ℕ → Ω → ℝ≥0) (μ : Measure[mΩ] Ω),
      IsProbabilityMeasure μ ∧ IsNonlinearBellIngarch α₀ α₁ β₁ γ ℱ X lam μ := by
  let ν : Measure ((Fin 1 → ℕ) × (Fin 1 → ℝ≥0)) := Measure.dirac (fun _ ↦ 0, fun _ ↦ 1)
  exact ⟨ℕ → (Fin 1 → ℕ) × (Fin 1 → ℝ≥0), inferInstance, Filtration.piLE,
    (fun t ω ↦ (ω t).1 0),
    (fun t ω ↦ match t with
      | 0 => (ω 0).2 0
      | t + 1 =>
          α₀ / (1 + (ω t).2 0) ^ (γ : ℝ) + α₁ * ((ω t).1 0 : ℝ≥0) + β₁ * (ω t).2 0),
    TauCeti.Probability.markovChainLaw ν (nonlinearBellIngarchKernel α₀ α₁ β₁ γ),
    inferInstance, isNonlinearBellIngarch_markovChainLaw hα₀ α₁ β₁ γ ν⟩

end Papers.arxiv_2311_11352
