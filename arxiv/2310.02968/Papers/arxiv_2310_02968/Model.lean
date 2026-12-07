module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v3), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Statistics.Nonparametric.GaussianWhiteNoise.Concentration
public import PaperLib.Statistics.Nonparametric.GaussianWhiteNoise.SequenceModel
public import PaperLib.Statistics.Nonparametric.GaussianWhiteNoise.SobolevMeasure
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.BrownianMotion.TimeIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Two-Level Hierarchical Gaussian White Noise Models and Canonical Realization

Continuous-time Bayesian (`\eqref{eq:gwnmodelbayes}`) and frequentist (`\eqref{eq:gwnmodelfreq}`)
two-level Gaussian white noise sampling models on `Lp ℝ 2 (timeMeasure 1)`, canonical probability
space existence witnesses, and exact coordinate Gaussian laws and mutual independence under
standard Lean axioms.

## Source correspondence
From `bodytext.tex`:
- Section 2.1 (`bodytext.tex:49-92`): Bayesian model `\eqref{eq:gwnmodelbayes}`, frequentist model
  `\eqref{eq:gwnmodelfreq}`, Sobolev ellipsoid `\eqref{eq:ellipsoid}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-- Canonical Hilbert space $L^2((0, 1])$ for the continuous-time white noise model on $[0, 1]$. -/
abbrev L2Unit : Type := Lp ℝ 2 (timeMeasure 1)

/-! ### 1. Disjoint-block independence and product-measure helpers -/

/-- Mutual independence of variables measurable with respect to pairwise disjoint coordinate
blocks of an `iIndepFun` family. -/
theorem iIndepFun_of_disjoint_blockSigma {Ω κ ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : κ → Ω → ℝ}
    (hZ : iIndepFun Z P) (hZ_meas : ∀ a, Measurable (Z a))
    {S : ι → Set κ} (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Y : ∀ i, Ω → β i}
    (hY : ∀ i, Measurable[blockSigma Z (S i)] (Y i)) :
    iIndepFun Y P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s E hE
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s' hi₀ ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert hi₀]
      let A : Set Ω := Y i₀ ⁻¹' E i₀
      let B : Set Ω := ⋂ j ∈ s', Y j ⁻¹' E j
      have hA : MeasurableSet[blockSigma Z (S i₀)] A :=
        hY i₀ (hE i₀ (Finset.mem_insert_self i₀ s'))
      let U : Set κ := ⋃ j ∈ s', S j
      have hB : MeasurableSet[blockSigma Z U] B := by
        refine MeasurableSet.biInter s'.countable_toSet fun j hj ↦ ?_
        have hsub : S j ⊆ U := subset_biUnion_of_mem hj
        exact blockSigma_mono hsub _ (hY j (hE j (Finset.mem_insert_of_mem hj)))
      have hSU : Disjoint (S i₀) U :=
        Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hdisj i₀ j (fun h ↦ hi₀ (h ▸ hj))
      have hind := indep_blockSigma_of_disjoint hZ hZ_meas hSU
      rw [Indep_iff] at hind
      rw [hind A B hA hB, ih (fun j hj ↦ hE j (Finset.mem_insert_of_mem hj))]

private lemma iIndepFun_sumElim_prod {Ω₁ Ω₂ ι₁ ι₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : ι₁ → Ω₁ → ℝ} {Y : ι₂ → Ω₂ → ℝ}
    (hX : iIndepFun X μ₁) (hY : iIndepFun Y μ₂) :
    iIndepFun (Sum.elim (fun i (ω : Ω₁ × Ω₂) ↦ X i ω.1) (fun j (ω : Ω₁ × Ω₂) ↦ Y j ω.2))
      (μ₁.prod μ₂) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX hY ⊢
  intro s E hE
  let s₁ : Finset ι₁ := s.preimage Sum.inl Sum.inl_injective.injOn
  let s₂ : Finset ι₂ := s.preimage Sum.inr Sum.inr_injective.injOn
  let A : Set Ω₁ := ⋂ i ∈ s₁, X i ⁻¹' E (Sum.inl i)
  let B : Set Ω₂ := ⋂ j ∈ s₂, Y j ⁻¹' E (Sum.inr j)
  have hrect : (⋂ k ∈ s,
      (Sum.elim (fun i (ω : Ω₁ × Ω₂) ↦ X i ω.1) (fun j (ω : Ω₁ × Ω₂) ↦ Y j ω.2) k) ⁻¹' E k) =
      A ×ˢ B := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A, B, s₁, s₂, Finset.mem_preimage]
    constructor
    · intro h
      exact ⟨fun i hi ↦ h (Sum.inl i) hi, fun j hj ↦ h (Sum.inr j) hj⟩
    · rintro ⟨h₁, h₂⟩ (i | j) hk
      · exact h₁ i hk
      · exact h₂ j hk
  rw [hrect, Measure.prod_prod,
    hX s₁ (sets := fun i ↦ E (Sum.inl i))
      (fun i hi ↦ hE (Sum.inl i) (Finset.mem_preimage.mp hi)),
    hY s₂ (sets := fun j ↦ E (Sum.inr j))
      (fun j hj ↦ hE (Sum.inr j) (Finset.mem_preimage.mp hj))]
  have hmargin₁ : ∀ i : ι₁,
      (μ₁.prod μ₂) ((fun ω : Ω₁ × Ω₂ ↦ X i ω.1) ⁻¹' E (Sum.inl i)) =
        μ₁ (X i ⁻¹' E (Sum.inl i)) := by
    intro i
    have hpre : ((fun ω : Ω₁ × Ω₂ ↦ X i ω.1) ⁻¹' E (Sum.inl i)) =
        (X i ⁻¹' E (Sum.inl i)) ×ˢ Set.univ := by
      ext ⟨_, _⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hmargin₂ : ∀ j : ι₂,
      (μ₁.prod μ₂) ((fun ω : Ω₁ × Ω₂ ↦ Y j ω.2) ⁻¹' E (Sum.inr j)) =
        μ₂ (Y j ⁻¹' E (Sum.inr j)) := by
    intro j
    have hpre : ((fun ω : Ω₁ × Ω₂ ↦ Y j ω.2) ⁻¹' E (Sum.inr j)) =
        Set.univ ×ˢ (Y j ⁻¹' E (Sum.inr j)) := by
      ext ⟨_, _⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have hsplit : s = s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (i | j) <;> simp [s₁, s₂]
  have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨j, _, h⟩
    exact Sum.inl_ne_inr h.symm
  conv_rhs => rw [hsplit, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, hmargin₁, hmargin₂]

private lemma iIndepFun_prod_pi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (m : ℕ) {X : ℕ → α → ℝ} (hX : iIndepFun X μ) :
    iIndepFun (fun (p : Fin m × ℕ) (ω : Fin m → α) ↦ X p.2 (ω p.1))
      (Measure.pi fun _ : Fin m ↦ μ) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX ⊢
  intro s E hE
  let s_j : Fin m → Finset ℕ := fun j ↦
    (s.filter (fun p ↦ p.1 = j)).image Prod.snd
  let A_j : Fin m → Set α := fun j ↦ ⋂ k ∈ s_j j, X k ⁻¹' E (j, k)
  have hrect : (⋂ p ∈ s, (fun ω : Fin m → α ↦ X p.2 (ω p.1)) ⁻¹' E p) =
      Set.univ.pi A_j := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi, A_j, s_j, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro h j k ⟨⟨j', k'⟩, ⟨hp, rfl⟩, rfl⟩
      exact h (j', k') hp
    · intro h ⟨j, k⟩ hp
      exact h j k ⟨(j, k), ⟨hp, rfl⟩, rfl⟩
  rw [hrect, Measure.pi_pi]
  have hprod_j : ∀ j : Fin m, μ (A_j j) = ∏ k ∈ s_j j, μ (X k ⁻¹' E (j, k)) := by
    intro j
    refine hX (s_j j) (sets := fun k ↦ E (j, k)) fun k hk ↦ ?_
    rcases Finset.mem_image.mp hk with ⟨⟨j', k'⟩, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hps, rfl⟩
    exact hE (j', k') hps
  simp_rw [hprod_j]
  have hmargin : ∀ (j : Fin m) (k : ℕ),
      (Measure.pi fun _ : Fin m ↦ μ) ((fun ω : Fin m → α ↦ X k (ω j)) ⁻¹' E (j, k)) =
        μ (X k ⁻¹' E (j, k)) := by
    intro j k
    have hpre : ((fun ω : Fin m → α ↦ X k (ω j)) ⁻¹' E (j, k)) =
        Set.univ.pi
          (Function.update (fun _ : Fin m ↦ (Set.univ : Set α)) j (X k ⁻¹' E (j, k))) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h i
        by_cases hij : i = j
        · subst hij; simpa using h
        · simp [hij]
      · intro h
        simpa using h j
    rw [hpre, Measure.pi_pi]
    have hupd : (fun i : Fin m ↦ μ (Function.update (fun _ : Fin m ↦ (Set.univ : Set α)) j
        (X k ⁻¹' E (j, k)) i)) =
        Function.update (fun _ : Fin m ↦ μ Set.univ) j (μ (X k ⁻¹' E (j, k))) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hupd]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j)]
    simp
  let emb : Fin m → ℕ ↪ Fin m × ℕ := fun j ↦ ⟨fun k ↦ (j, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hpart : s = Finset.univ.biUnion (fun j : Fin m ↦ (s_j j).map (emb j)) := by
    ext ⟨j, k⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, s_j, emb,
      Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · exact fun h ↦ ⟨j, k, ⟨j, k, ⟨h, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, b, ⟨_, _, ⟨h, rfl⟩, rfl⟩, heq⟩
      exact heq ▸ h
  conv_rhs => rw [hpart]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact (hmargin j k).symm
  · intro j₁ _ j₂ _ hj
    change Disjoint ((s_j j₁).map (emb j₁)) ((s_j j₂).map (emb j₂))
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨k₂, _, h⟩
    exact hj (Prod.mk.inj h).1.symm

/-! ### 2. Two-level frequentist and Bayesian sampling models -/

/-- Frequentist two-level Gaussian white noise sampling model with `m`
subjects on `L²((0, 1])`: orthonormal Mercer eigenbasis `ψ`, cross-subject covariance eigenvalues
`tlam` with polynomial decay `αtilde > 0`, independent standard Brownian motions `W^{(j)}`, and
independent subject-level Karhunen–Loève innovations `ξ^{(j)}_k ~ N(0, 1)`. -/
structure TwoLevelFreqSetup (m : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  /-- Orthonormal Mercer eigenbasis $\{\psi_k\}$ of $L^2((0, 1])$. -/
  ψ : HilbertBasis ℕ ℝ L2Unit
  /-- Cross-subject covariance eigenvalues $\{\tilde\lambda_k\}$. -/
  tlam : ℕ → ℝ≥0
  /-- Subject-deviation regularity hyperparameter $\tilde\alpha > 0$. -/
  αtilde : ℝ
  /-- Lower spectral decay constant for $\tilde\lambda_k$. -/
  d₁ : ℝ
  /-- Upper spectral decay constant for $\tilde\lambda_k$. -/
  d₂ : ℝ
  /-- Positivity of $\tilde\alpha$. -/
  hαtilde : 0 < αtilde
  /-- Polynomial spectral decay $\tilde\lambda_k \asymp (k + 1)^{-1 - 2\tilde\alpha}$. -/
  htlam : IsPolyDecay tlam αtilde d₁ d₂
  /-- Subject-level observation Brownian motions $W^{(1)}, \dots, W^{(m)}$. -/
  W : Fin m → ℝ≥0 → Ω → ℝ
  /-- Mutual independence and a.s. path continuity of $W^{(1)}, \dots, W^{(m)}$. -/
  hW : IsIndepBrownian W P
  /-- Subject-level Karhunen–Loève Gaussian coordinates $\xi^{(j)}_k$. -/
  ξ : Fin m → ℕ → Ω → ℝ
  /-- Standard normal marginal law $\xi^{(j)}_k \sim \mathcal{N}(0, 1)$. -/
  hξ_law : ∀ (j : Fin m) (k : ℕ), HasLaw (ξ j k) (gaussianReal 0 1) P
  /-- Mutual independence of all subject innovations $\xi^{(j)}_k$ and projected Wiener noises
  $\int_0^1 \psi_k\,\mathrm{d}W^{(j)}$. -/
  h_indep : iIndepFun
    (Sum.elim (fun (p : Fin m × ℕ) ω ↦ ξ p.1 p.2 ω)
      (fun (p : Fin m × ℕ) ω ↦ (hW.toIsIndepPreBrownian.coord p.1).wienerIntegralL2 1 (ψ p.2) ω)) P

namespace TwoLevelFreqSetup

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Underlying probability measure instance for `TwoLevelFreqSetup`. -/
theorem isProbabilityMeasure (M : TwoLevelFreqSetup m Ω P) : IsProbabilityMeasure P :=
  M.hW.toIsIndepPreBrownian.isProbabilityMeasure

/-- Projected Wiener observation noise $Z^{(j)}_k = \int_0^1 \psi_k(t)\,\mathrm{d}W^{(j)}_t$. -/
def wienerCoord (M : TwoLevelFreqSetup m Ω P) (j : Fin m) (k : ℕ) (ω : Ω) : ℝ :=
  (M.hW.toIsIndepPreBrownian.coord j).wienerIntegralL2 1 (M.ψ k) ω

/-- Definitional unfolding of `wienerCoord`. -/
theorem wienerCoord_def (M : TwoLevelFreqSetup m Ω P) (j : Fin m) (k : ℕ) (ω : Ω) :
    M.wienerCoord j k ω = (M.hW.toIsIndepPreBrownian.coord j).wienerIntegralL2 1 (M.ψ k) ω := by
  rfl

/-- Standard normal marginal law of each projected Wiener noise coordinate `wienerCoord j k`. -/
theorem wienerCoord_hasLaw (M : TwoLevelFreqSetup m Ω P) (j : Fin m) (k : ℕ) :
    HasLaw (M.wienerCoord j k) (gaussianReal 0 1) P :=
  (M.hW.toIsIndepPreBrownian.coord j).hasLaw_wienerIntegralL2_orthonormal 1 M.ψ.orthonormal k

/-- Coordinate independence of `ξ j` across `k : ℕ` for each subject `j`. -/
theorem ξ_iIndepFun_coord (M : TwoLevelFreqSetup m Ω P) (j : Fin m) :
    iIndepFun (M.ξ j) P := by
  have hinj : Function.Injective (fun k : ℕ ↦ (Sum.inl (j, k) : (Fin m × ℕ) ⊕ (Fin m × ℕ))) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  exact M.h_indep.precomp (g := fun k : ℕ ↦ Sum.inl (j, k)) hinj

/-- Subject-specific random function
$f^{(j)} \mid g^*, \tilde\Lambda \sim \mathrm{GP}(g^*, \tilde\Lambda)$
in the frequentist two-level sampling model. -/
def subjFunc (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (j : Fin m) (ω : Ω) : L2Unit :=
  karhunenLoeve M.ψ gStar M.tlam (M.ξ j) ω

/-- Definitional unfolding of `subjFunc`. -/
theorem subjFunc_def (M : TwoLevelFreqSetup m Ω P) (gStar : L2Unit) (j : Fin m) (ω : Ω) :
    M.subjFunc gStar j ω = karhunenLoeve M.ψ gStar M.tlam (M.ξ j) ω := by
  rfl

/-- Continuous-time Gaussian white noise observation functional
$\langle Y^{(j)}, \varphi \rangle = \langle f^{(j)}, \varphi \rangle +
n^{-1/2} \int_0^1 \varphi\,\mathrm{d}W^{(j)}$
for test function $\varphi \in L^2((0, 1])$. -/
def obsInner (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) (j : Fin m)
    (φ : L2Unit) (ω : Ω) : ℝ :=
  whiteNoiseInner (M.hW.toIsIndepPreBrownian.coord j) (M.subjFunc gStar j ω)
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) φ ω

/-- Definitional unfolding of `obsInner`. -/
theorem obsInner_def (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) (j : Fin m)
    (φ : L2Unit) (ω : Ω) :
    M.obsInner n gStar j φ ω =
      whiteNoiseInner (M.hW.toIsIndepPreBrownian.coord j) (M.subjFunc gStar j ω)
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) φ ω := by
  rfl

/-- Integrated continuous-time sample path
$Y^{(j)}_t = \int_0^t f^{(j)}(s)\,\mathrm{d}s + n^{-1/2} W^{(j)}_t$
for $t \in [0, 1]$. -/
def obsPath (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) (j : Fin m)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  whiteNoisePath (M.hW.toIsIndepPreBrownian.coord j) (M.subjFunc gStar j ω)
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) t ω

/-- Definitional unfolding of `obsPath`. -/
theorem obsPath_def (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) (j : Fin m)
    (t : ℝ≥0) (ω : Ω) :
    M.obsPath n gStar j t ω =
      whiteNoisePath (M.hW.toIsIndepPreBrownian.coord j) (M.subjFunc gStar j ω)
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) t ω := by
  rfl

/-- Sequence observation matrix $Y^{(j)}_k = \langle Y^{(j)}, \psi_k \rangle$. -/
def obsMatrix (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) (ω : Ω) : Fin m → ℕ → ℝ :=
  fun j k ↦ M.obsInner n gStar j (M.ψ k) ω

/-- Definitional unfolding of `obsMatrix`. -/
theorem obsMatrix_def (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) (ω : Ω) :
    M.obsMatrix n gStar ω = fun j k ↦ M.obsInner n gStar j (M.ψ k) ω := by
  rfl

/-- Summability of the subject-deviation eigenvalues `tlam`. -/
theorem summable_tlam (M : TwoLevelFreqSetup m Ω P) :
    Summable (fun k : ℕ ↦ (M.tlam k : ℝ)) :=
  NNReal.summable_coe.mpr (M.htlam.summable M.hαtilde)

/-- Subject-mode additive noise $\sqrt{\tilde\lambda_k}\xi^{(j)}_k + n^{-1/2} Z^{(j)}_k$. -/
def rawObsNoise (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (j : Fin m) (k : ℕ) (ω : Ω) : ℝ :=
  √(M.tlam k : ℝ) * M.ξ j k ω + ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω

/-- Definitional unfolding of `rawObsNoise`. -/
theorem rawObsNoise_def (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (j : Fin m) (k : ℕ) (ω : Ω) :
    M.rawObsNoise n j k ω =
      √(M.tlam k : ℝ) * M.ξ j k ω + ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω := by
  rfl

/-- Exact almost-sure coordinate representation
$Y^{(j)}_k = \langle g^*, \psi_k \rangle + \sqrt{\tilde\lambda_k}\xi^{(j)}_k +
n^{-1/2} Z^{(j)}_k$. -/
theorem obsMatrix_ae_eq (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) :
    ∀ᵐ ω ∂P, ∀ (j : Fin m) (k : ℕ),
      M.obsMatrix n gStar ω j k =
        ⟪gStar, M.ψ k⟫_ℝ + √(M.tlam k : ℝ) * M.ξ j k ω +
          ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω := by
  have := M.isProbabilityMeasure
  have hj_ae : ∀ j : Fin m, ∀ᵐ ω ∂P, ∀ k : ℕ,
      ⟪M.subjFunc gStar j ω, M.ψ k⟫_ℝ = ⟪gStar, M.ψ k⟫_ℝ + √(M.tlam k : ℝ) * M.ξ j k ω :=
    fun j ↦ ae_all_iff.mpr fun k ↦
      karhunenLoeve_inner_basis_ae M.ψ gStar M.summable_tlam (M.hξ_law j) k
  filter_upwards [ae_all_iff.mpr hj_ae] with ω hω j k
  change M.obsInner n gStar j (M.ψ k) ω = _
  rw [obsInner_def, whiteNoiseInner_def, hω j k, wienerCoord_def, add_assoc]

/-- Almost-everywhere measurability of the observation matrix `obsMatrix` into `Fin m → ℕ → ℝ`. -/
theorem aemeasurable_obsMatrix (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) :
    AEMeasurable (M.obsMatrix n gStar) P := by
  refine AEMeasurable.of_eval fun j ↦ AEMeasurable.of_eval fun k ↦ ?_
  have hf : AEStronglyMeasurable (fun ω ↦ ⟪M.subjFunc gStar j ω, M.ψ k⟫_ℝ) P :=
    (aestronglyMeasurable_karhunenLoeve M.ψ gStar M.tlam
      fun i ↦ (M.hξ_law j i).aemeasurable).inner aestronglyMeasurable_const
  have hw : AEMeasurable (fun ω ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω) P :=
    (M.wienerCoord_hasLaw j k).aemeasurable.const_mul _
  have hsum : AEMeasurable
      (fun ω ↦ ⟪M.subjFunc gStar j ω, M.ψ k⟫_ℝ +
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω) P :=
    hf.aemeasurable.add hw
  refine hsum.congr ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    change _ = M.obsInner n gStar j (M.ψ k) ω
    rw [obsInner_def, whiteNoiseInner_def]
    rfl

/-- Variance parameter $\tilde\lambda_k + n^{-1}$ of each subject-mode observation for $n \ge 1$. -/
def obsVar (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (k : ℕ) : ℝ≥0 :=
  M.tlam k + (n : ℝ≥0)⁻¹

/-- Coercion of `obsVar` to `ℝ`. -/
@[simp, grind =]
theorem coe_obsVar (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (k : ℕ) :
    (M.obsVar n k : ℝ) = (M.tlam k : ℝ) + (n : ℝ)⁻¹ := by
  simp [obsVar]

/-- Exact Gaussian marginal law `N(0, tlam k + n⁻¹)` of `rawObsNoise` when `1 ≤ n`. -/
theorem rawObsNoise_hasLaw (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin m) (k : ℕ) :
    HasLaw (M.rawObsNoise n j k) (gaussianReal 0 (M.obsVar n k)) P := by
  have hind_pair : IndepFun (M.ξ j k) (M.wienerCoord j k) P := by
    have hneq : (Sum.inl (j, k) : (Fin m × ℕ) ⊕ (Fin m × ℕ)) ≠ Sum.inr (j, k) := Sum.inl_ne_inr
    exact M.h_indep.indepFun hneq
  have hind_scaled : IndepFun (fun ω ↦ √(M.tlam k : ℝ) * M.ξ j k ω)
      (fun ω ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω) P :=
    hind_pair.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have h1 := gaussianReal_const_mul (M.hξ_law j k) √(M.tlam k : ℝ)
  have h2 := gaussianReal_const_mul (M.wienerCoord_hasLaw j k) ((n : ℝ) ^ (-(1 / 2 : ℝ)))
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind_scaled h1 h2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar : NNReal.mk (√(M.tlam k : ℝ) ^ 2) (sq_nonneg _) * 1 +
      NNReal.mk (((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) (sq_nonneg _) * 1 = M.obsVar n k := by
    ext
    simp only [NNReal.coe_add, NNReal.coe_mk, mul_one, Real.sq_sqrt (M.tlam k).coe_nonneg,
      coe_obsVar]
    congr 1
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    norm_num
    exact Real.rpow_neg_one (n : ℝ)
  have hmean : √(M.tlam k : ℝ) * 0 + ((n : ℝ) ^ (-(1 / 2 : ℝ))) * 0 = 0 := by ring
  have hmeas_eq : gaussianReal (√(M.tlam k : ℝ) * 0 + ((n : ℝ) ^ (-(1 / 2 : ℝ))) * 0)
      (NNReal.mk (√(M.tlam k : ℝ) ^ 2) (sq_nonneg _) * 1 +
        NNReal.mk (((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) (sq_nonneg _) * 1) =
      gaussianReal 0 (M.obsVar n k) := by
    rw [hmean, hvar]
  exact ⟨h1.aemeasurable.add h2.aemeasurable, hsum.trans hmeas_eq⟩

/-- Mutual independence of `rawObsNoise` across all subject-mode pairs `(j, k) : Fin m × ℕ`. -/
theorem rawObsNoise_iIndepFun (M : TwoLevelFreqSetup m Ω P) (n : ℕ) :
    iIndepFun (fun (p : Fin m × ℕ) ω ↦ M.rawObsNoise n p.1 p.2 ω) P := by
  have := M.isProbabilityMeasure
  let U : (Fin m × ℕ) ⊕ (Fin m × ℕ) → Ω → ℝ :=
    Sum.elim (fun p ω ↦ M.ξ p.1 p.2 ω) (fun p ω ↦ M.wienerCoord p.1 p.2 ω)
  have hU_law : ∀ a, HasLaw (U a) (gaussianReal 0 1) P := by
    rintro (p | p)
    · exact M.hξ_law p.1 p.2
    · exact M.wienerCoord_hasLaw p.1 p.2
  let U' : (Fin m × ℕ) ⊕ (Fin m × ℕ) → Ω → ℝ := fun a ↦ (hU_law a).aemeasurable.mk (U a)
  have hU'_meas : ∀ a, Measurable (U' a) := fun a ↦ (hU_law a).aemeasurable.measurable_mk
  have hU'_ae : ∀ a, U a =ᵐ[P] U' a := fun a ↦ (hU_law a).aemeasurable.ae_eq_mk
  have hind' : iIndepFun U' P := M.h_indep.congr hU'_ae
  let S : Fin m × ℕ → Set ((Fin m × ℕ) ⊕ (Fin m × ℕ)) := fun p ↦ {Sum.inl p, Sum.inr p}
  have hdisj : ∀ p₁ p₂, p₁ ≠ p₂ → Disjoint (S p₁) (S p₂) := by
    intro p₁ p₂ hp
    rw [Set.disjoint_iff]
    intro x ⟨hx₁, hx₂⟩
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hp (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h.symm
    · exact hp (Sum.inr.inj h)
  let Y' : Fin m × ℕ → Ω → ℝ := fun p ω ↦
    √(M.tlam p.2 : ℝ) * U' (Sum.inl p) ω + ((n : ℝ) ^ (-(1 / 2 : ℝ))) * U' (Sum.inr p) ω
  have hY'_meas : ∀ p, Measurable[blockSigma U' (S p)] (Y' p) := by
    intro p
    have h₁ : Measurable[blockSigma U' (S p)] (U' (Sum.inl p)) :=
      measurable_blockSigma_of_mem (by simp [S])
    have h₂ : Measurable[blockSigma U' (S p)] (U' (Sum.inr p)) :=
      measurable_blockSigma_of_mem (by simp [S])
    exact (measurable_const.mul h₁).add (measurable_const.mul h₂)
  have hind_Y' := iIndepFun_of_disjoint_blockSigma hind' hU'_meas hdisj hY'_meas
  refine hind_Y'.congr fun p ↦ ?_
  filter_upwards [hU'_ae (Sum.inl p), hU'_ae (Sum.inr p)] with ω h₁ h₂
  simp only [Y', rawObsNoise_def, ← h₁, ← h₂, U, Sum.elim_inl, Sum.elim_inr]

/-- Exact Gaussian marginal law `N(⟪gStar, ψ k⟫, tlam k + n⁻¹)` of each `obsMatrix` entry when
`1 ≤ n`. -/
theorem obsMatrix_hasLaw (M : TwoLevelFreqSetup m Ω P) {n : ℕ} (hn : 1 ≤ n)
    (gStar : L2Unit) (j : Fin m) (k : ℕ) :
    HasLaw (fun ω ↦ M.obsMatrix n gStar ω j k)
      (gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k)) P := by
  have h1 := gaussianReal_const_add (M.rawObsNoise_hasLaw hn j k) ⟪gStar, M.ψ k⟫_ℝ
  have hmeas_eq : gaussianReal (0 + ⟪gStar, M.ψ k⟫_ℝ) (M.obsVar n k) =
      gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k) := by
    rw [zero_add]
  have h1' : HasLaw (fun ω ↦ ⟪gStar, M.ψ k⟫_ℝ + M.rawObsNoise n j k ω)
      (gaussianReal ⟪gStar, M.ψ k⟫_ℝ (M.obsVar n k)) P :=
    ⟨h1.aemeasurable, h1.map_eq.trans hmeas_eq⟩
  refine h1'.congr ?_
  filter_upwards [M.obsMatrix_ae_eq n gStar] with ω hω
  rw [hω j k, rawObsNoise_def, add_assoc]

/-- Mutual independence of `obsMatrix` entries across all `(j, k) : Fin m × ℕ`. -/
theorem obsMatrix_iIndepFun (M : TwoLevelFreqSetup m Ω P) (n : ℕ) (gStar : L2Unit) :
    iIndepFun (fun (p : Fin m × ℕ) ω ↦ M.obsMatrix n gStar ω p.1 p.2) P := by
  have := M.isProbabilityMeasure
  have hind := (M.rawObsNoise_iIndepFun n).comp
    (fun (p : Fin m × ℕ) (x : ℝ) ↦ ⟪gStar, M.ψ p.2⟫_ℝ + x)
    (fun _ ↦ measurable_const.add measurable_id)
  refine hind.congr fun p ↦ ?_
  filter_upwards [M.obsMatrix_ae_eq n gStar] with ω hω
  simp only [Function.comp_apply, hω p.1 p.2, rawObsNoise_def, add_assoc]

end TwoLevelFreqSetup

/-- Bayesian hierarchical Gaussian white noise model on `L²((0, 1])`:
extends the two-level sampling channel with a population Gaussian process prior
$g \mid \Lambda \sim \pi_\Lambda = \mathrm{GP}(0, \Lambda)$ having matching eigenbasis `ψ` and
eigenvalues `lam` of polynomial decay `α > 0`. -/
structure TwoLevelBayesSetup (m : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  /-- Orthonormal Mercer eigenbasis $\{\psi_k\}$ of $L^2((0, 1])$. -/
  ψ : HilbertBasis ℕ ℝ L2Unit
  /-- Population prior covariance eigenvalues $\{\lambda_k\}$. -/
  lam : ℕ → ℝ≥0
  /-- Population regularity hyperparameter $\alpha > 0$. -/
  α : ℝ
  /-- Lower spectral decay constant for $\lambda_k$. -/
  c₁ : ℝ
  /-- Upper spectral decay constant for $\lambda_k$. -/
  c₂ : ℝ
  /-- Positivity of $\alpha$. -/
  hα : 0 < α
  /-- Polynomial spectral decay $\lambda_k \asymp (k + 1)^{-1 - 2\alpha}$. -/
  hlam : IsPolyDecay lam α c₁ c₂
  /-- Subject-deviation covariance eigenvalues $\{\tilde\lambda_k\}$. -/
  tlam : ℕ → ℝ≥0
  /-- Subject-deviation regularity hyperparameter $\tilde\alpha > 0$. -/
  αtilde : ℝ
  /-- Lower spectral decay constant for $\tilde\lambda_k$. -/
  d₁ : ℝ
  /-- Upper spectral decay constant for $\tilde\lambda_k$. -/
  d₂ : ℝ
  /-- Positivity of $\tilde\alpha$. -/
  hαtilde : 0 < αtilde
  /-- Polynomial spectral decay $\tilde\lambda_k \asymp (k + 1)^{-1 - 2\tilde\alpha}$. -/
  htlam : IsPolyDecay tlam αtilde d₁ d₂
  /-- Subject-level observation Brownian motions $W^{(1)}, \dots, W^{(m)}$. -/
  W : Fin m → ℝ≥0 → Ω → ℝ
  /-- Mutual independence and a.s. path continuity of $W^{(1)}, \dots, W^{(m)}$. -/
  hW : IsIndepBrownian W P
  /-- Population Karhunen–Loève standard Gaussian coordinates $\zeta_k \sim \mathcal{N}(0, 1)$. -/
  ζ : ℕ → Ω → ℝ
  /-- Standard normal marginal law of $\zeta_k$. -/
  hζ_law : ∀ k : ℕ, HasLaw (ζ k) (gaussianReal 0 1) P
  /-- Subject-level Karhunen–Loève Gaussian coordinates $\xi^{(j)}_k$. -/
  ξ : Fin m → ℕ → Ω → ℝ
  /-- Standard normal marginal law of $\xi^{(j)}_k$. -/
  hξ_law : ∀ (j : Fin m) (k : ℕ), HasLaw (ξ j k) (gaussianReal 0 1) P
  /-- Joint mutual independence of population innovations $\zeta_k$, subject innovations
  $\xi^{(j)}_k$, and projected Wiener noises $\int_0^1 \psi_k\,\mathrm{d}W^{(j)}$. -/
  h_bayes_indep : iIndepFun
    (Sum.elim ζ
      (Sum.elim (fun (p : Fin m × ℕ) ω ↦ ξ p.1 p.2 ω)
        (fun (p : Fin m × ℕ) ω ↦
          (hW.toIsIndepPreBrownian.coord p.1).wienerIntegralL2 1 (ψ p.2) ω))) P

namespace TwoLevelBayesSetup

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Underlying frequentist observation channel associated with a `TwoLevelBayesSetup`. -/
def toFreq (B : TwoLevelBayesSetup m Ω P) : TwoLevelFreqSetup m Ω P where
  ψ := B.ψ
  tlam := B.tlam
  αtilde := B.αtilde
  d₁ := B.d₁
  d₂ := B.d₂
  hαtilde := B.hαtilde
  htlam := B.htlam
  W := B.W
  hW := B.hW
  ξ := B.ξ
  hξ_law := B.hξ_law
  h_indep := B.h_bayes_indep.precomp (g := Sum.inr) Sum.inr_injective

/-- Underlying probability measure instance for `TwoLevelBayesSetup`. -/
theorem isProbabilityMeasure (B : TwoLevelBayesSetup m Ω P) : IsProbabilityMeasure P :=
  B.hW.toIsIndepPreBrownian.isProbabilityMeasure

/-- Summability of the population prior eigenvalues `lam`. -/
theorem summable_lam (B : TwoLevelBayesSetup m Ω P) :
    Summable (fun k : ℕ ↦ (B.lam k : ℝ)) :=
  NNReal.summable_coe.mpr (B.hlam.summable B.hα)

/-- Summability of the subject-deviation eigenvalues `tlam`. -/
theorem summable_tlam (B : TwoLevelBayesSetup m Ω P) :
    Summable (fun k : ℕ ↦ (B.tlam k : ℝ)) :=
  NNReal.summable_coe.mpr (B.htlam.summable B.hαtilde)

/-- Mutual independence of the population prior innovations `ζ`. -/
theorem ζ_iIndepFun (B : TwoLevelBayesSetup m Ω P) : iIndepFun B.ζ P :=
  B.h_bayes_indep.precomp (g := Sum.inl) Sum.inl_injective

/-- Projected Wiener noise coordinate in the Bayesian model. -/
def wienerCoord (B : TwoLevelBayesSetup m Ω P) (j : Fin m) (k : ℕ) (ω : Ω) : ℝ :=
  (B.hW.toIsIndepPreBrownian.coord j).wienerIntegralL2 1 (B.ψ k) ω

/-- Definitional unfolding of `wienerCoord`. -/
theorem wienerCoord_def (B : TwoLevelBayesSetup m Ω P) (j : Fin m) (k : ℕ) (ω : Ω) :
    B.wienerCoord j k ω = (B.hW.toIsIndepPreBrownian.coord j).wienerIntegralL2 1 (B.ψ k) ω := by
  rfl

/-- Random population-level function $g \sim \pi_\Lambda = \mathrm{GP}(0, \Lambda)$ in the
Bayesian hierarchical model. -/
def popFunc (B : TwoLevelBayesSetup m Ω P) (ω : Ω) : L2Unit :=
  karhunenLoeve B.ψ 0 B.lam B.ζ ω

/-- Definitional unfolding of `popFunc`. -/
theorem popFunc_def (B : TwoLevelBayesSetup m Ω P) (ω : Ω) :
    B.popFunc ω = karhunenLoeve B.ψ 0 B.lam B.ζ ω := by
  rfl

/-- Subject-specific random function
$f^{(j)} \mid g, \tilde\Lambda \sim \mathrm{GP}(g, \tilde\Lambda)$
in the Bayesian hierarchical model. -/
def bayesSubjFunc (B : TwoLevelBayesSetup m Ω P) (j : Fin m) (ω : Ω) : L2Unit :=
  karhunenLoeve B.ψ (B.popFunc ω) B.tlam (B.ξ j) ω

/-- Definitional unfolding of `bayesSubjFunc`. -/
theorem bayesSubjFunc_def (B : TwoLevelBayesSetup m Ω P) (j : Fin m) (ω : Ω) :
    B.bayesSubjFunc j ω = karhunenLoeve B.ψ (B.popFunc ω) B.tlam (B.ξ j) ω := by
  rfl

/-- Sequence observation matrix $Y^{(j)}_k = \langle Y^{(j)}, \psi_k \rangle$ in the hierarchical
Bayesian model. -/
def bayesObsMatrix (B : TwoLevelBayesSetup m Ω P) (n : ℕ) (ω : Ω) : Fin m → ℕ → ℝ :=
  fun j k ↦ whiteNoiseInner (B.hW.toIsIndepPreBrownian.coord j) (B.bayesSubjFunc j ω)
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) (B.ψ k) ω

/-- Definitional unfolding of `bayesObsMatrix`. -/
theorem bayesObsMatrix_def (B : TwoLevelBayesSetup m Ω P) (n : ℕ) (ω : Ω) :
    B.bayesObsMatrix n ω =
      fun j k ↦ whiteNoiseInner (B.hW.toIsIndepPreBrownian.coord j) (B.bayesSubjFunc j ω)
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) (B.ψ k) ω := by
  rfl

/-- Compatibility between `bayesObsMatrix` and `B.toFreq.obsMatrix n (B.popFunc ω) ω`. -/
theorem bayesObsMatrix_eq_toFreq_obsMatrix (B : TwoLevelBayesSetup m Ω P) (n : ℕ) (ω : Ω) :
    B.bayesObsMatrix n ω = B.toFreq.obsMatrix n (B.popFunc ω) ω := by
  rfl

/-- Almost-sure coordinate representation of `(popFunc, bayesSubjFunc, bayesObsMatrix)` in the
Bayesian hierarchical model. -/
theorem bayes_coords_ae_eq (B : TwoLevelBayesSetup m Ω P) (n : ℕ) :
    ∀ᵐ ω ∂P,
      (∀ k : ℕ, ⟪B.popFunc ω, B.ψ k⟫_ℝ = √(B.lam k : ℝ) * B.ζ k ω) ∧
      (∀ (j : Fin m) (k : ℕ),
        ⟪B.bayesSubjFunc j ω, B.ψ k⟫_ℝ =
          √(B.lam k : ℝ) * B.ζ k ω + √(B.tlam k : ℝ) * B.ξ j k ω) ∧
      (∀ (j : Fin m) (k : ℕ),
        B.bayesObsMatrix n ω j k =
          √(B.lam k : ℝ) * B.ζ k ω + √(B.tlam k : ℝ) * B.ξ j k ω +
            ((n : ℝ) ^ (-(1 / 2 : ℝ))) * B.wienerCoord j k ω) := by
  have := B.isProbabilityMeasure
  have hpop : ∀ᵐ ω ∂P, ∀ k : ℕ, ⟪B.popFunc ω, B.ψ k⟫_ℝ = √(B.lam k : ℝ) * B.ζ k ω := by
    filter_upwards [ae_all_iff.mpr fun k ↦
      karhunenLoeve_inner_basis_ae B.ψ 0 B.summable_lam B.hζ_law k] with ω hω k
    have h1 := hω k
    rw [inner_zero_left, zero_add] at h1
    exact h1
  have hξ_sum : ∀ᵐ ω ∂P, ∀ j : Fin m,
      Summable (fun k : ℕ ↦ (√(B.tlam k : ℝ) * B.ξ j k ω) ^ 2) :=
    ae_all_iff.mpr fun j ↦ ae_summable_sq_mul_gaussianReal B.summable_tlam (B.hξ_law j)
  filter_upwards [hpop, hξ_sum] with ω hω_pop hω_ξ
  have hsubj : ∀ (j : Fin m) (k : ℕ),
      ⟪B.bayesSubjFunc j ω, B.ψ k⟫_ℝ =
        √(B.lam k : ℝ) * B.ζ k ω + √(B.tlam k : ℝ) * B.ξ j k ω := by
    intro j k
    have hhs : ⟪hilbertSeries B.ψ (fun i ↦ √(B.tlam i : ℝ) * B.ξ j i ω), B.ψ k⟫_ℝ =
        √(B.tlam k : ℝ) * B.ξ j k ω :=
      inner_hilbertSeries_right B.ψ (hω_ξ j) k
    rw [bayesSubjFunc_def, karhunenLoeve_def, inner_add_left, hω_pop k, hhs]
  refine ⟨hω_pop, hsubj, fun j k ↦ ?_⟩
  change whiteNoiseInner (B.hW.toIsIndepPreBrownian.coord j) (B.bayesSubjFunc j ω)
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) (B.ψ k) ω = _
  rw [whiteNoiseInner_def, hsubj j k, wienerCoord_def]

/-- Almost-everywhere measurability of `bayesObsMatrix`. -/
theorem aemeasurable_bayesObsMatrix (B : TwoLevelBayesSetup m Ω P) (n : ℕ) :
    AEMeasurable (B.bayesObsMatrix n) P := by
  have := B.isProbabilityMeasure
  have hae := B.bayes_coords_ae_eq n
  refine AEMeasurable.of_eval fun j ↦ AEMeasurable.of_eval fun k ↦ ?_
  have hζ : AEMeasurable (fun ω ↦ √(B.lam k : ℝ) * B.ζ k ω) P :=
    (B.hζ_law k).aemeasurable.const_mul _
  have hξ : AEMeasurable (fun ω ↦ √(B.tlam k : ℝ) * B.ξ j k ω) P :=
    (B.hξ_law j k).aemeasurable.const_mul _
  have hw : AEMeasurable (fun ω ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ))) * B.wienerCoord j k ω) P :=
    ((B.hW.toIsIndepPreBrownian.coord j).hasLaw_wienerIntegralL2_orthonormal 1 B.ψ.orthonormal
      k).aemeasurable.const_mul _
  have hsum : AEMeasurable
      (fun ω ↦ (√(B.lam k : ℝ) * B.ζ k ω + √(B.tlam k : ℝ) * B.ξ j k ω) +
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) * B.wienerCoord j k ω) P :=
    (hζ.add hξ).add hw
  refine hsum.congr ?_
  filter_upwards [hae] with ω hω
  exact (hω.2.2 j k).symm

end TwoLevelBayesSetup

/-! ### 3. Intended-domain Hilbert basis and canonical model existence witnesses -/

private lemma dense_span_indicator_L2Unit :
    (Submodule.span ℝ {g : L2Unit | ∃ a c : ℝ≥0,
      g = indicatorConstLp 2 (s := Ioc a c) measurableSet_Ioc
        (measure_ne_top _ _) 1}).topologicalClosure = ⊤ := by
  let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a c : ℝ≥0, s = Ioc a c}
  have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
      apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, c, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, c, rfl⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro s (rfl | ⟨a, c, rfl⟩)
      · exact measurableSet_singleton 0
      · exact measurableSet_Ioc
  have hpi : IsPiSystem S := by
    rintro u (rfl | ⟨a, c, rfl⟩) v (rfl | ⟨d, e, rfl⟩) hne
    · exact Or.inl (inter_self {0})
    · obtain ⟨x, hx0, hx⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · obtain ⟨x, hx, hx0⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · exact Or.inr ⟨max a d, min c e, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Ioc 0 (m + 1), ?_, ?_⟩
    · rintro (_ | m)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, m + 1, rfl⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge x
        refine ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans ?_⟩
        exact_mod_cast Nat.le_succ m
  have hfin : ∀ s ∈ S, timeMeasure 1 s ≠ ∞ := fun _ _ ↦ measure_ne_top _ _
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  apply top_unique
  rw [← hd]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro g ⟨s, hs, rfl⟩
  rcases hs with rfl | ⟨a, c, rfl⟩
  · have hz : indicatorConstLp (μ := timeMeasure 1) 2 (s := {0})
        (measurableSet_singleton 0) (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0 := by
      apply norm_eq_zero.mp
      simp [norm_indicatorConstLp, measureReal_def]
    rw [hz]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨a, c, rfl⟩

/-- The Hilbert space $L^2((0, 1])$ admits a countably infinite orthonormal basis indexed by `ℕ`. -/
theorem nonempty_hilbertBasis_L2Unit : Nonempty (HilbertBasis ℕ ℝ L2Unit) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ L2Unit
  have hcount : Countable w := by
    let ind0 : ℝ≥0 → L2Unit := fun t ↦
      indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
    let dyad : ℕ × ℕ → ℝ≥0 := fun p ↦ (p.1 : ℝ≥0) / ((2 : ℝ≥0) ^ p.2)
    let C : Set w := ⋃ p : ℕ × ℕ, {x : w | ⟪ind0 (dyad p), b x⟫_ℝ ≠ 0}
    have hC_cnt : Countable C := by
      refine Set.countable_iUnion fun p ↦ ?_
      have hsum := b.summable_inner_mul_inner (ind0 (dyad p)) (ind0 (dyad p))
      refine hsum.countable_support.mono fun x hx ↦ ?_
      have hx' : ⟪ind0 (dyad p), b x⟫_ℝ ≠ 0 := hx
      have hx'' : ⟪b x, ind0 (dyad p)⟫_ℝ ≠ 0 := by rwa [real_inner_comm]
      exact mul_ne_zero hx' hx''
    have hC_univ : C = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hxC
      have hzero_dyad : ∀ p : ℕ × ℕ, ⟪b x, ind0 (dyad p)⟫_ℝ = 0 := by
        intro p
        rw [real_inner_comm (ind0 (dyad p)) (b x)]
        by_contra hne
        exact hxC (Set.mem_iUnion.mpr ⟨p, hne⟩)
      have hzero_all : ∀ t : ℝ≥0, ⟪b x, ind0 t⟫_ℝ = 0 := by
        intro t
        let seq : ℕ → ℝ≥0 := fun n ↦ dyad (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n), n)
        have hle_t : ∀ n : ℕ, seq n ≤ t := by
          intro n
          rw [← NNReal.coe_le_coe]
          dsimp [seq, dyad]
          push_cast
          rw [div_le_iff₀ (by positivity)]
          exact Nat.floor_le (by positivity)
        have hdiff_le : ∀ n : ℕ, (t : ℝ) - (seq n : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by
          intro n
          dsimp [seq, dyad]
          push_cast
          have hlt := Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ n)
          have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr hlt
          rw [add_div, one_div] at hdiv
          linarith
        have hnorm_le : ∀ n : ℕ, ‖ind0 t - ind0 (seq n)‖ ^ 2 ≤ ((2 : ℝ) ^ n)⁻¹ := by
          intro n
          have hsub_ind : ind0 t - ind0 (seq n) =
              indicatorConstLp 2 (s := Ioc (seq n) t) measurableSet_Ioc
                (measure_ne_top _ _) (1 : ℝ) := by
            apply Lp.ext
            filter_upwards [Lp.coeFn_sub (ind0 t) (ind0 (seq n)),
              indicatorConstLp_coeFn (μ := timeMeasure 1) (p := 2) (hs := measurableSet_Ioc)
                (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              indicatorConstLp_coeFn (μ := timeMeasure 1) (p := 2)
                (s := Ioc 0 (seq n)) (hs := measurableSet_Ioc)
                (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              indicatorConstLp_coeFn (μ := timeMeasure 1) (p := 2)
                (s := Ioc (seq n) t) (hs := measurableSet_Ioc)
                (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with u hu₁ hu₂ hu₃ hu₄
            rw [hu₁, Pi.sub_apply, hu₂, hu₃, hu₄]
            by_cases h1 : u ∈ Ioc (seq n) t
            · have ht : u ∈ Ioc 0 t := ⟨lt_of_le_of_lt zero_le h1.1, h1.2⟩
              have hns : u ∉ Ioc 0 (seq n) := fun h ↦ absurd (h1.1.trans_le h.2) (lt_irrefl _)
              simp [h1, ht, hns]
            · by_cases h2 : u ∈ Ioc 0 (seq n)
              · have ht : u ∈ Ioc 0 t := ⟨h2.1, h2.2.trans (hle_t n)⟩
                simp [h1, h2, ht]
              · have ht : u ∉ Ioc 0 t := fun h ↦
                  h1 ⟨lt_of_not_ge fun hle ↦ h2 ⟨h.1, hle⟩, h.2⟩
                simp [h1, h2, ht]
          rw [hsub_ind, ← real_inner_self_eq_norm_sq,
            L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Set.inter_self]
          change (timeMeasure 1 (Ioc (seq n) t)).toReal ≤ _
          rw [timeMeasure_Ioc]
          by_cases hsn1 : seq n ≤ 1
          · have hnn : 0 ≤ ((min t 1 : ℝ≥0) : ℝ) - (seq n : ℝ) := by
              have hmin : seq n ≤ min t 1 := le_min (hle_t n) hsn1
              exact sub_nonneg.mpr (by exact_mod_cast hmin)
            rw [ENNReal.toReal_ofReal hnn]
            have hmin_le : ((min t 1 : ℝ≥0) : ℝ) ≤ (t : ℝ) := by exact_mod_cast min_le_left t 1
            linarith [hdiff_le n]
          · push Not at hsn1
            have hmt : min t 1 = 1 := min_eq_right (hsn1.le.trans (hle_t n))
            have hnp : ((min t 1 : ℝ≥0) : ℝ) - (seq n : ℝ) ≤ 0 := by
              rw [hmt, NNReal.coe_one]
              have : (1 : ℝ) < (seq n : ℝ) := by exact_mod_cast hsn1
              linarith
            rw [ENNReal.ofReal_of_nonpos hnp, ENNReal.toReal_zero]
            positivity
        have hbound_n : ∀ n : ℕ, |⟪b x, ind0 t⟫_ℝ| ^ 2 ≤ ((2 : ℝ) ^ n)⁻¹ := by
          intro n
          have heq : ⟪b x, ind0 t⟫_ℝ = ⟪b x, ind0 t - ind0 (seq n)⟫_ℝ := by
            rw [inner_sub_right, hzero_dyad (_, n), sub_zero]
          rw [heq]
          calc |⟪b x, ind0 t - ind0 (seq n)⟫_ℝ| ^ 2
              ≤ (‖b x‖ * ‖ind0 t - ind0 (seq n)‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
            _ = ‖ind0 t - ind0 (seq n)‖ ^ 2 := by rw [b.orthonormal.1 x, one_mul]
            _ ≤ ((2 : ℝ) ^ n)⁻¹ := hnorm_le n
        have htend0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div, inv_pow] using
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
        have hsq0 : |⟪b x, ind0 t⟫_ℝ| ^ 2 ≤ 0 :=
          le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 hbound_n
        exact abs_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
      have hzero_Ioc : ∀ a c : ℝ≥0,
          ⟪b x, indicatorConstLp 2 (s := Ioc a c) measurableSet_Ioc
            (measure_ne_top _ _) (1 : ℝ)⟫_ℝ = 0 := by
        intro a c
        rcases le_or_gt a c with hac | hac
        · have hsub_eq : indicatorConstLp (μ := timeMeasure 1) 2 (s := Ioc a c)
              measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) = ind0 c - ind0 a := by
            apply Lp.ext
            filter_upwards [Lp.coeFn_sub (ind0 c) (ind0 a),
              indicatorConstLp_coeFn (μ := timeMeasure 1) (p := 2)
                (s := Ioc a c) (hs := measurableSet_Ioc)
                (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              indicatorConstLp_coeFn (μ := timeMeasure 1) (p := 2)
                (s := Ioc 0 c) (hs := measurableSet_Ioc)
                (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
              indicatorConstLp_coeFn (μ := timeMeasure 1) (p := 2)
                (s := Ioc 0 a) (hs := measurableSet_Ioc)
                (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with u hu₁ hu₂ hu₃ hu₄
            rw [hu₁, Pi.sub_apply, hu₂, hu₃, hu₄]
            by_cases h1 : u ∈ Ioc a c
            · have hc : u ∈ Ioc 0 c := ⟨lt_of_le_of_lt zero_le h1.1, h1.2⟩
              have hna : u ∉ Ioc 0 a := fun h ↦ absurd (h1.1.trans_le h.2) (lt_irrefl _)
              simp [h1, hc, hna]
            · by_cases h2 : u ∈ Ioc 0 a
              · have hc : u ∈ Ioc 0 c := ⟨h2.1, h2.2.trans hac⟩
                simp [h1, h2, hc]
              · have hc : u ∉ Ioc 0 c := fun h ↦
                  h1 ⟨lt_of_not_ge fun hle ↦ h2 ⟨h.1, hle⟩, h.2⟩
                simp [h1, h2, hc]
          rw [hsub_eq, inner_sub_right, hzero_all c, hzero_all a, sub_self]
        · have hemp : Ioc a c = ∅ := Set.Ioc_eq_empty hac.not_gt
          have hz : indicatorConstLp (μ := timeMeasure 1) 2 (s := Ioc a c)
              measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ) = 0 := by
            apply norm_eq_zero.mp
            simp [hemp]
          rw [hz, inner_zero_right]
      let K := Submodule.span ℝ {g : L2Unit | ∃ a c : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a c) measurableSet_Ioc (measure_ne_top _ _) 1}
      have hK_sub : (K : Set L2Unit) ⊆ {u : L2Unit | ⟪b x, u⟫_ℝ = 0} := by
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨a, c, rfl⟩
          exact hzero_Ioc a c
        · exact inner_zero_right _
        · intro y₁ y₂ _ _ h₁ h₂
          change ⟪b x, y₁ + y₂⟫_ℝ = 0
          rw [inner_add_right, h₁, h₂, add_zero]
        · intro r y _ hy
          change ⟪b x, r • y⟫_ℝ = 0
          rw [inner_smul_right, hy, mul_zero]
      have hclosed : IsClosed {u : L2Unit | ⟪b x, u⟫_ℝ = 0} :=
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
      have hclos_sub : (K.topologicalClosure : Set L2Unit) ⊆ {u : L2Unit | ⟪b x, u⟫_ℝ = 0} := by
        rw [Submodule.topologicalClosure_coe]
        exact closure_minimal hK_sub hclosed
      rw [dense_span_indicator_L2Unit] at hclos_sub
      have hself0 : ⟪b x, b x⟫_ℝ = 0 := hclos_sub (Set.mem_univ (b x))
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 x] at hself0
      norm_num at hself0
    exact countable_univ_iff.mp (hC_univ ▸ hC_cnt)
  have hinf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Fintype w := Fintype.ofFinite w
    let N : ℕ := Fintype.card w + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    let a : Fin N → ℝ≥0 := fun i ↦ (i.1 : ℝ≥0) / (N : ℝ≥0)
    let c : Fin N → ℝ≥0 := fun i ↦ ((i.1 + 1 : ℕ) : ℝ≥0) / (N : ℝ≥0)
    let u : Fin N → L2Unit := fun i ↦
      (√(N : ℝ)) • indicatorConstLp 2 (s := Ioc (a i) (c i))
        measurableSet_Ioc (measure_ne_top (timeMeasure 1) _) (1 : ℝ)
    have horth : Orthonormal ℝ u := by
      rw [orthonormal_iff_ite]
      intro i j
      dsimp only [u]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one]
      by_cases hij : i = j
      · subst hij
        rw [Set.inter_self]
        change √(N : ℝ) * (√(N : ℝ) * (timeMeasure 1 (Ioc (a i) (c i))).toReal) = _
        rw [timeMeasure_Ioc]
        have hci : min (c i) 1 = c i := by
          refine min_eq_left ?_
          dsimp [c]
          rw [div_le_one₀ (Nat.cast_pos.mpr hN_pos)]
          exact_mod_cast i.2
        have hdiff : ((c i : ℝ≥0) : ℝ) - (a i : ℝ) = (N : ℝ)⁻¹ := by
          dsimp [a, c]
          push_cast
          field_simp
          ring
        rw [hci, hdiff, ENNReal.toReal_ofReal (by positivity)]
        simp [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg N),
          (Nat.cast_pos.mpr hN_pos : (0 : ℝ) < N).ne']
      · have hdisj : Ioc (a i) (c i) ∩ Ioc (a j) (c j) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro t ⟨⟨hi₁, hi₂⟩, ⟨hj₁, hj₂⟩⟩
          have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
          rcases lt_or_gt_of_ne hij_val with hlt | hgt
          · have hle : c i ≤ a j := by
              dsimp [a, c]
              gcongr
              exact_mod_cast hlt
            exact absurd (hj₁.trans_le (hi₂.trans hle)) (lt_irrefl _)
          · have hle : c j ≤ a i := by
              dsimp [a, c]
              gcongr
              exact_mod_cast hgt
            exact absurd (hi₁.trans_le (hj₂.trans hle)) (lt_irrefl _)
        change √(N : ℝ) * (√(N : ℝ) * (timeMeasure 1 (Ioc (a i) (c i) ∩ Ioc (a j) (c j))).toReal) =
          _
        simp [hdisj, hij]
    let toPi : L2Unit →ₗ[ℝ] (w → ℝ) :=
      { toFun := fun f x ↦ b.repr f x
        map_add' := fun f g ↦ by ext x; simp
        map_smul' := fun r f ↦ by ext x; simp }
    have htoPi_inj : Function.Injective toPi := by
      intro f g hfg
      apply b.repr.injective
      ext x
      exact congr_fun hfg x
    have hli : LinearIndependent ℝ (toPi ∘ u) :=
      horth.linearIndependent.map' toPi (LinearMap.ker_eq_bot.mpr htoPi_inj)
    have hcard := hli.fintype_card_le_finrank
    rw [Module.finrank_pi] at hcard
    simp [N] at hcard
  have : Infinite w := hinf
  have : Countable w := hcount
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := w) (β := ℕ)
  have horth_nat : Orthonormal ℝ (b ∘ e.symm) := b.orthonormal.comp _ e.symm.injective
  have hspan_nat : ⊤ ≤ (Submodule.span ℝ (Set.range (b ∘ e.symm))).topologicalClosure := by
    rw [e.symm.surjective.range_comp, b.dense_span]
  exact ⟨HilbertBasis.mk horth_nat hspan_nat⟩

private lemma wienerIntegralL2_comp_measurePreserving_ae
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    {proj : Ω₁ → Ω₂} (hmp : MeasurePreserving proj P₁ P₂)
    (hB₂ : IsPreBrownianReal B₂ P₂)
    (hB₁ : IsPreBrownianReal (fun t ω₁ ↦ B₂ t (proj ω₁)) P₁)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    (hB₁.wienerIntegralL2 T f : Ω₁ → ℝ) =ᵐ[P₁] fun ω₁ ↦ hB₂.wienerIntegralL2 T f (proj ω₁) := by
  let C : Lp ℝ 2 P₂ →L[ℝ] Lp ℝ 2 P₁ :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) (𝕜 := ℝ) proj hmp).toContinuousLinearMap
  let L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P₁ :=
    C.comp (hB₂.wienerIntegralL2 T).toContinuousLinearMap
  have hC_ae : ∀ g : Lp ℝ 2 P₂, (C g : Ω₁ → ℝ) =ᵐ[P₁] fun ω₁ ↦ g (proj ω₁) := by
    intro g
    exact Lp.coeFn_compMeasurePreserving g hmp
  have hL_eq : L = (hB₁.wienerIntegralL2 T).toContinuousLinearMap := by
    refine hB₁.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T L fun a b hab ↦ ?_
    apply Lp.ext_iff.mpr
    have hstep : L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1) =
        C (hB₂.toL2 (min b T) - hB₂.toL2 (min a T)) := by
      dsimp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [hB₂.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hab 1, one_smul]
    rw [hstep]
    filter_upwards [hC_ae (hB₂.toL2 (min b T) - hB₂.toL2 (min a T)),
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_sub (hB₂.toL2 (min b T)) (hB₂.toL2 (min a T))),
      hmp.quasiMeasurePreserving.ae (hB₂.coeFn_toL2 (min b T)),
      hmp.quasiMeasurePreserving.ae (hB₂.coeFn_toL2 (min a T)),
      Lp.coeFn_sub (hB₁.toL2 (min b T)) (hB₁.toL2 (min a T)),
      hB₁.coeFn_toL2 (min b T),
      hB₁.coeFn_toL2 (min a T)] with ω₁ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁, h₂, Pi.sub_apply, h₃, h₄, h₅, Pi.sub_apply, h₆, h₇]
  have hfun := congr_arg (fun T_op : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P₁ ↦ T_op f) hL_eq.symm
  dsimp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hfun
  rw [hfun]
  exact hC_ae (hB₂.wienerIntegralL2 T f)

/-- Canonical sample space realizing both `TwoLevelBayesSetup` and `TwoLevelFreqSetup`. -/
abbrev CanonicalBayesSpace (m : ℕ) : Type :=
  (ℕ → ℝ) × (Fin m × ℕ → ℝ) × (Fin m → ℕ → C(unitInterval, ℝ))

/-- Canonical product probability measure on `CanonicalBayesSpace m`. -/
def canonicalBayesMeasure (m : ℕ) : Measure (CanonicalBayesSpace m) :=
  (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).prod
    ((Measure.infinitePi fun _ : Fin m × ℕ ↦ gaussianReal 0 1).prod (piGluedWienerMeasure (Fin m)))

/-- `canonicalBayesMeasure m` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalBayesMeasure (m : ℕ) :
    IsProbabilityMeasure (canonicalBayesMeasure m) := by
  unfold canonicalBayesMeasure
  infer_instance

/-- For every subject count `m : ℕ` and every pair of polynomial-decay eigenvalue sequences
`(lam, tlam)`, there exists a genuine continuous-time `TwoLevelBayesSetup` (and hence
`TwoLevelFreqSetup`) on `CanonicalBayesSpace m`. -/
theorem exists_canonical_twoLevelBayesSetup (m : ℕ)
    (ψ : HilbertBasis ℕ ℝ L2Unit)
    {lam : ℕ → ℝ≥0} {α c₁ c₂ : ℝ} (hα : 0 < α) (hlam : IsPolyDecay lam α c₁ c₂)
    {tlam : ℕ → ℝ≥0} {αtilde d₁ d₂ : ℝ} (hαtilde : 0 < αtilde)
    (htlam : IsPolyDecay tlam αtilde d₁ d₂) :
    Nonempty (TwoLevelBayesSetup m (CanonicalBayesSpace m) (canonicalBayesMeasure m)) := by
  let μζ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let μξ : Measure (Fin m × ℕ → ℝ) := Measure.infinitePi fun _ : Fin m × ℕ ↦ gaussianReal 0 1
  let μW : Measure (Fin m → ℕ → C(unitInterval, ℝ)) := piGluedWienerMeasure (Fin m)
  have hmp_snd1 : MeasurePreserving Prod.snd (canonicalBayesMeasure m) (μξ.prod μW) := by
    unfold canonicalBayesMeasure
    exact measurePreserving_snd
  have hmp_W : MeasurePreserving (fun ω : CanonicalBayesSpace m ↦ ω.2.2)
      (canonicalBayesMeasure m) μW :=
    measurePreserving_snd.comp hmp_snd1
  have hmp_ζ : MeasurePreserving (fun ω : CanonicalBayesSpace m ↦ ω.1)
      (canonicalBayesMeasure m) μζ := by
    unfold canonicalBayesMeasure
    exact measurePreserving_fst
  have hmp_ξ : MeasurePreserving (fun ω : CanonicalBayesSpace m ↦ ω.2.1)
      (canonicalBayesMeasure m) μξ :=
    measurePreserving_fst.comp hmp_snd1
  let W : Fin m → ℝ≥0 → CanonicalBayesSpace m → ℝ :=
    fun j t ω ↦ piGluedWienerProcess (Fin m) j t ω.2.2
  have hW_base := isIndepBrownian_piGluedWienerProcess (Fin m)
  have hW : IsIndepBrownian W (canonicalBayesMeasure m) := by
    rw [isIndepBrownian_iff] at hW_base ⊢
    rcases hW_base with ⟨hpre_base, hcont_base⟩
    refine ⟨?_, fun j ↦ hmp_W.quasiMeasurePreserving.ae (hcont_base j)⟩
    rw [isIndepPreBrownian_iff] at hpre_base ⊢
    rcases hpre_base with ⟨_, hcoord_base, hind_base⟩
    refine ⟨inferInstance, fun j ↦ ?_, ?_⟩
    · exact ⟨fun I ↦ ((hcoord_base j).hasLaw I).comp hmp_W.hasLaw⟩
    · rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_base ⊢
      intro s E hE
      have hmeas_proc : ∀ j : Fin m, Measurable (fun w : Fin m → ℕ → C(unitInterval, ℝ) ↦
          fun t : ℝ≥0 ↦ piGluedWienerProcess (Fin m) j t w) := by
        intro j
        rw [measurable_pi_iff]
        intro t
        exact (measurable_gluedWienerProcess t).comp (measurable_pi_apply j)
      let S_base : Set (Fin m → ℕ → C(unitInterval, ℝ)) :=
        ⋂ j ∈ s, (fun w t ↦ piGluedWienerProcess (Fin m) j t w) ⁻¹' E j
      have hS_meas : MeasurableSet S_base :=
        MeasurableSet.biInter s.countable_toSet fun j hj ↦ (hmeas_proc j) (hE j hj)
      have hpre_eq : (⋂ j ∈ s, (fun ω : CanonicalBayesSpace m ↦ fun t ↦ W j t ω) ⁻¹' E j) =
          (fun ω : CanonicalBayesSpace m ↦ ω.2.2) ⁻¹' S_base := by
        ext ω; simp [W, S_base]
      rw [hpre_eq, hmp_W.measure_preimage hS_meas.nullMeasurableSet,
        hind_base s (sets := E) hE]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hsingle : ((fun ω : CanonicalBayesSpace m ↦ fun t ↦ W j t ω) ⁻¹' E j) =
          (fun ω : CanonicalBayesSpace m ↦ ω.2.2) ⁻¹'
            ((fun w t ↦ piGluedWienerProcess (Fin m) j t w) ⁻¹' E j) := rfl
      rw [hsingle, hmp_W.measure_preimage ((hmeas_proc j) (hE j hj)).nullMeasurableSet]
  let ζ : ℕ → CanonicalBayesSpace m → ℝ := fun k ω ↦ ω.1 k
  let ξ : Fin m → ℕ → CanonicalBayesSpace m → ℝ := fun j k ω ↦ ω.2.1 (j, k)
  have hζ_law : ∀ k : ℕ, HasLaw (ζ k) (gaussianReal 0 1) (canonicalBayesMeasure m) :=
    fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) k).hasLaw.comp
      hmp_ζ.hasLaw
  have hξ_law : ∀ (j : Fin m) (k : ℕ), HasLaw (ξ j k) (gaussianReal 0 1)
      (canonicalBayesMeasure m) :=
    fun j k ↦ (measurePreserving_eval_infinitePi
      (fun _ : Fin m × ℕ ↦ gaussianReal 0 1) (j, k)).hasLaw.comp hmp_ξ.hasLaw
  have hind_glued : iIndepFun
      (fun (p : Fin m × ℕ) (w : Fin m → ℕ → C(unitInterval, ℝ)) ↦
        isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 1 (ψ p.2) (w p.1)) μW := by
    change iIndepFun _ (piGluedWienerMeasure (Fin m))
    rw [piGluedWienerMeasure_def]
    exact iIndepFun_prod_pi m
      (isPreBrownianReal_gluedWienerProcess.iIndepFun_wienerIntegralL2_orthonormal 1 ψ.orthonormal)
  have hind_ξW := iIndepFun_sumElim_prod
    (iIndepFun_eval_infinitePi (fun _ : Fin m × ℕ ↦ gaussianReal 0 1)) hind_glued
  have hind_all := iIndepFun_sumElim_prod
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)) hind_ξW
  have hind_congr : iIndepFun
      (Sum.elim ζ
        (Sum.elim (fun (p : Fin m × ℕ) ω ↦ ξ p.1 p.2 ω)
          (fun (p : Fin m × ℕ) ω ↦
            (hW.toIsIndepPreBrownian.coord p.1).wienerIntegralL2 1 (ψ p.2) ω)))
      (canonicalBayesMeasure m) := by
    refine hind_all.congr ?_
    rintro (k | (p | p))
    · exact Filter.EventuallyEq.rfl
    · exact Filter.EventuallyEq.rfl
    · simp only [Sum.elim_inr]
      have hmp_j : MeasurePreserving
          (fun ω : CanonicalBayesSpace m ↦ ω.2.2 p.1) (canonicalBayesMeasure m)
          stdWienerInfinitePi := by
        have hpi : MeasurePreserving
            (fun w : Fin m → ℕ → C(unitInterval, ℝ) ↦ w p.1) μW stdWienerInfinitePi := by
          dsimp [μW]
          rw [piGluedWienerMeasure_def]
          exact measurePreserving_eval (fun _ : Fin m ↦ stdWienerInfinitePi) p.1
        exact hpi.comp hmp_W
      exact (wienerIntegralL2_comp_measurePreserving_ae hmp_j
        isPreBrownianReal_gluedWienerProcess (hW.toIsIndepPreBrownian.coord p.1) 1 (ψ p.2)).symm
  exact ⟨{
    ψ := ψ, lam := lam, α := α, c₁ := c₁, c₂ := c₂, hα := hα, hlam := hlam,
    tlam := tlam, αtilde := αtilde, d₁ := d₁, d₂ := d₂, hαtilde := hαtilde, htlam := htlam,
    W := W, hW := hW, ζ := ζ, hζ_law := hζ_law, ξ := ξ, hξ_law := hξ_law,
    h_bayes_indep := hind_congr }⟩

/-- Canonical frequentist setup existence witness on `CanonicalBayesSpace m`. -/
theorem exists_canonical_twoLevelFreqSetup (m : ℕ)
    (ψ : HilbertBasis ℕ ℝ L2Unit)
    {tlam : ℕ → ℝ≥0} {αtilde d₁ d₂ : ℝ} (hαtilde : 0 < αtilde)
    (htlam : IsPolyDecay tlam αtilde d₁ d₂) :
    Nonempty (TwoLevelFreqSetup m (CanonicalBayesSpace m) (canonicalBayesMeasure m)) := by
  obtain ⟨B⟩ := exists_canonical_twoLevelBayesSetup m ψ zero_lt_one
    (isPolyDecay_stdPolyDecay 1) hαtilde htlam
  exact ⟨B.toFreq⟩

end Papers.arxiv_2310_02968
