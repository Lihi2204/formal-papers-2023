module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Rahmatullaev, M. A. Rasulova, J. N
   Asqarov, "Ground states and Gibbs measures of Ising model with competing interactions and an
   external field on a Cayley tree", arXiv:2303.03045 (v1), https://arxiv.org/abs/2303.03045v1,
   DOI: https://doi.org/10.1007/s10955-023-03129-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.GibbsExistence
public import Papers.arxiv_2303_03045.ContourBounds
public import Papers.arxiv_2303_03045.ContourCounting

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Volume Gibbs Specifications and Infinite-Volume Gibbs Measures (Theorem 7)

Formalization of the Dobrushin–Lanford–Ruelle (DLR) Gibbs measure construction from Section 5 of
Rahmatullaev, Rasulova, and Asqarov (`arXiv:2303.03045v1`, lines 627–633): finite-volume Boltzmann
specification kernels `isingVolKernel` associated with the conditional Hamiltonian `condHam`,
boundary-only and Feller continuity properties, finite-volume DLR compatibility, the Peierls
upper bound on flipped-spin probabilities for large inverse temperature $\beta$, existence of
infinite-volume DLR Gibbs measures in $\mathrm{int}\, A_{+, 0}$ and $\mathrm{int}\, A_{-, 0}$
(Theorem 7 I & II), and concrete intended-domain witnesses with distinct $+1$-phase and
$-1$-phase Gibbs measures across $\mathrm{int}\,A_{+,0}$ and $\mathrm{int}\,A_{-,0}$.

## Main declarations

* `Papers.arxiv_2303_03045.extendOnFinset`, `Papers.arxiv_2303_03045.isingVolWeight`,
  `Papers.arxiv_2303_03045.isingVolPartition`, `Papers.arxiv_2303_03045.isingFinVolMeasure`,
  `Papers.arxiv_2303_03045.isingVolKernel`: finite-volume Boltzmann weights and Markov
  specification kernels on `CayleyGroup k → Bool`.
* `Papers.arxiv_2303_03045.isBoundaryOnlyVolKernel_isingVolKernel`,
  `Papers.arxiv_2303_03045.isFellerVolKernel_isingVolKernel`,
  `Papers.arxiv_2303_03045.isingFinVolMeasure_isVolDLRCompatible_of_subset`,
  `Papers.arxiv_2303_03045.eventually_isVolDLRCompatible_plusBallMeasure`: boundary-only
  invariance, Feller continuity, and finite-volume DLR compatibility of $+1$-boundary Boltzmann
  measures.
* `Papers.arxiv_2303_03045.plusBallProbMeasure`,
  `Papers.arxiv_2303_03045.plusBallProbMeasure_real_spin_false_le`: Peierls contour estimate
  showing $\mu_n^+(\{\sigma : \sigma(x) = -1\}) \le 1/4$ whenever
  $\beta \ge (\log 320) / \lambda_0$.
* `Papers.arxiv_2303_03045.theorem7_part1_of_peierls_beta`,
  `Papers.arxiv_2303_03045.theorem7_part2_of_peierls_beta`,
  `Papers.arxiv_2303_03045.theorem7_gibbs_existence`,
  `Papers.arxiv_2303_03045.exists_theorem7_intended_domain_witness`: Theorem 7 (Parts I and II)
  and explicit intended-domain witness with distinct $+1$-phase and $-1$-phase Gibbs measures
  across $\mathrm{int}\,A_{+,0}$ and $\mathrm{int}\,A_{-,0}$.

## Source correspondence

Corresponds to Section 5 (Theorem 7, `main.tex` lines 627–633) of `arXiv:2303.03045v1`:
* Theorem 7 I & II: `theorem7_part1_of_peierls_beta`, `theorem7_part2_of_peierls_beta`,
  `theorem7_gibbs_existence`.

## Formalization Notes

None for Theorem 7 (the proof combines the finite-volume Hamiltonian representation and
contour bounds from `ContourBounds.lean` with the contour counting bound from
`ContourCounting.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03045

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Topology

/-- Countability of `Group.InvolutionFreeProduct α` for countable `α`. -/
noncomputable local instance instCountableInvolutionFreeProduct {α : Type*} [Countable α] :
    Countable (Group.InvolutionFreeProduct α) :=
  Function.Injective.countable
    (f := fun w : Group.InvolutionFreeProduct α ↦ (Monoid.CoprodI.toWord w).toList)
    fun _ _ h ↦ Monoid.CoprodI.toWord_injective (Monoid.CoprodI.Word.ext h)

section SpecificationSetup

/-- Extension of a finite-volume spin configuration $\sigma : \Gamma \to \mathrm{Bool}$ by
boundary configuration $\omega$ outside $\Gamma$. -/
noncomputable def extendOnFinset {k : ℕ} (Γ : Finset (CayleyGroup k)) (σ : Γ → Bool)
    (ω : CayleyGroup k → Bool) (x : CayleyGroup k) : Bool :=
  @dite Bool (x ∈ Γ) (Classical.propDecidable _) (fun hx ↦ σ ⟨x, hx⟩) (fun _ ↦ ω x)

/-- Definitional unfolding of `extendOnFinset`. -/
theorem extendOnFinset_def {k : ℕ} (Γ : Finset (CayleyGroup k)) (σ : Γ → Bool)
    (ω : CayleyGroup k → Bool) (x : CayleyGroup k) :
    extendOnFinset Γ σ ω x =
      @dite Bool (x ∈ Γ) (Classical.propDecidable _) (fun hx ↦ σ ⟨x, hx⟩) (fun _ ↦ ω x) := rfl

@[simp, grind =] theorem extendOnFinset_of_mem {k : ℕ} {Γ : Finset (CayleyGroup k)}
    (σ : Γ → Bool) (ω : CayleyGroup k → Bool) {x : CayleyGroup k} (hx : x ∈ Γ) :
    extendOnFinset Γ σ ω x = σ ⟨x, hx⟩ := by
  simp [extendOnFinset_def, hx]

@[simp, grind =] theorem extendOnFinset_of_notMem {k : ℕ} {Γ : Finset (CayleyGroup k)}
    (σ : Γ → Bool) (ω : CayleyGroup k → Bool) {x : CayleyGroup k} (hx : x ∉ Γ) :
    extendOnFinset Γ σ ω x = ω x := by
  simp [extendOnFinset_def, hx]

/-- `extendOnFinset Γ · ω` is injective for any fixed boundary condition `ω`. -/
theorem extendOnFinset_injective {k : ℕ} (Γ : Finset (CayleyGroup k))
    (ω : CayleyGroup k → Bool) :
    Function.Injective (fun σ : Γ → Bool ↦ extendOnFinset Γ σ ω) := by
  intro σ₁ σ₂ heq
  ext ⟨x, hx⟩
  have h := congrFun heq x
  simpa [hx] using h

private lemma extendOnFinset_cayleyBall_true (k n : ℕ) (σ : cayleyBall k n → Bool) :
    extendOnFinset (cayleyBall k n) σ (fun _ ↦ true) = extendPlusConfig k n σ := by
  ext x
  by_cases hx : x ∈ cayleyBall k n <;> simp [hx]

private lemma spliceConfig_extendOnFinset_eq {k : ℕ} (Γ : Finset (CayleyGroup k))
    (σ : Γ → Bool) (ω₀ ω : CayleyGroup k → Bool) :
    spliceConfig Γ (extendOnFinset Γ σ ω₀) ω = extendOnFinset Γ σ ω := by
  ext x
  by_cases hx : x ∈ Γ <;> simp [hx]

/-- Unnormalized finite-volume Boltzmann weight
$\exp(-\beta H(\sigma_\Gamma \mid \omega_{\Gamma'}))$ on $\Gamma \to \mathrm{Bool}$. -/
noncomputable def isingVolWeight (k : ℕ) (J₁ J₂ α β : ℝ) (Γ : Finset (CayleyGroup k))
    (ω : CayleyGroup k → Bool) (σ : Γ → Bool) : ℝ :=
  Real.exp (-β * condHam k J₁ J₂ α Γ (extendOnFinset Γ σ ω) ω)

/-- Definitional unfolding of `isingVolWeight`. -/
theorem isingVolWeight_def (k : ℕ) (J₁ J₂ α β : ℝ) (Γ : Finset (CayleyGroup k))
    (ω : CayleyGroup k → Bool) (σ : Γ → Bool) :
    isingVolWeight k J₁ J₂ α β Γ ω σ =
      Real.exp (-β * condHam k J₁ J₂ α Γ (extendOnFinset Γ σ ω) ω) := rfl

/-- Strict positivity of `isingVolWeight`. -/
theorem isingVolWeight_pos (k : ℕ) (J₁ J₂ α β : ℝ) (Γ : Finset (CayleyGroup k))
    (ω : CayleyGroup k → Bool) (σ : Γ → Bool) :
    0 < isingVolWeight k J₁ J₂ α β Γ ω σ :=
  Real.exp_pos _

/-- Finite-volume partition function $Z_\Gamma(\omega) = \sum_{\sigma_\Gamma} w_\Gamma(\sigma_\Gamma
\mid \omega)$. -/
noncomputable def isingVolPartition (k : ℕ) (J₁ J₂ α β : ℝ) (Γ : Finset (CayleyGroup k))
    (ω : CayleyGroup k → Bool) : ℝ :=
  @Finset.sum (Γ → Bool) ℝ _ (@Finset.univ (Γ → Bool) (Fintype.ofFinite (Γ → Bool)))
    (isingVolWeight k J₁ J₂ α β Γ ω)

/-- Definitional unfolding of `isingVolPartition`. -/
theorem isingVolPartition_def (k : ℕ) (J₁ J₂ α β : ℝ) (Γ : Finset (CayleyGroup k))
    (ω : CayleyGroup k → Bool) :
    isingVolPartition k J₁ J₂ α β Γ ω =
      @Finset.sum (Γ → Bool) ℝ _ (@Finset.univ (Γ → Bool) (Fintype.ofFinite (Γ → Bool)))
        (isingVolWeight k J₁ J₂ α β Γ ω) := rfl

/-- Strict positivity of `isingVolPartition`. -/
theorem isingVolPartition_pos (k : ℕ) (J₁ J₂ α β : ℝ) (Γ : Finset (CayleyGroup k))
    (ω : CayleyGroup k → Bool) :
    0 < isingVolPartition k J₁ J₂ α β Γ ω := by
  let _ : Fintype (Γ → Bool) := Fintype.ofFinite (Γ → Bool)
  exact Finset.sum_pos (fun σ _ ↦ isingVolWeight_pos k J₁ J₂ α β Γ ω σ) Finset.univ_nonempty

/-- Finite-volume Gibbs probability measure on `CayleyGroup k → Bool` obtained by embedding the
normalized Boltzmann distribution on `Γ → Bool` with fixed default `+1` outside `Γ`. -/
noncomputable def isingFinVolMeasure (k : ℕ) (J₁ J₂ α β : ℝ) (Γ : Finset (CayleyGroup k))
    (ω : CayleyGroup k → Bool) : Measure (CayleyGroup k → Bool) :=
  (@latticeGibbsMeasure (Γ → Bool) (Fintype.ofFinite (Γ → Bool)) _
    (isingVolWeight k J₁ J₂ α β Γ ω)).map (fun σ ↦ extendOnFinset Γ σ (fun _ ↦ true))

/-- Definitional unfolding of `isingFinVolMeasure`. -/
theorem isingFinVolMeasure_def (k : ℕ) (J₁ J₂ α β : ℝ) (Γ : Finset (CayleyGroup k))
    (ω : CayleyGroup k → Bool) :
    isingFinVolMeasure k J₁ J₂ α β Γ ω =
      (@latticeGibbsMeasure (Γ → Bool) (Fintype.ofFinite (Γ → Bool)) _
        (isingVolWeight k J₁ J₂ α β Γ ω)).map (fun σ ↦ extendOnFinset Γ σ (fun _ ↦ true)) := rfl

private lemma constFieldBallEnergy_eq_of_eq_on_unitBall {k : ℕ} (J₁ J₂ α : ℝ)
    {σ₁ σ₂ : CayleyGroup k → Bool} {c : CayleyGroup k}
    (hag : ∀ x ∈ unitBall k c, σ₁ x = σ₂ x) :
    constFieldBallEnergy k J₁ J₂ α σ₁ c = constFieldBallEnergy k J₁ J₂ α σ₂ c := by
  have hdn : ∑ x ∈ directNeighbors k c, isingSpin (σ₁ x) * isingSpin (σ₁ c) =
      ∑ x ∈ directNeighbors k c, isingSpin (σ₂ x) * isingSpin (σ₂ c) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [hag x (Finset.mem_insert_of_mem hx), hag c (self_mem_unitBall k c)]
  have hd2 : ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd σ₁ p =
      ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd σ₂ p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    induction p using Sym2.ind with
    | _ x y =>
      rw [Finset.mem_filter, Finset.mk_mem_sym2_iff] at hp
      simp only [sym2SpinProd_mk]
      rw [hag x hp.1.1, hag y hp.1.2]
  have hce : σ₁ c = σ₂ c := hag c (self_mem_unitBall k c)
  rw [constFieldBallEnergy_def, constFieldBallEnergy_def, ballEnergy_def, ballEnergy_def,
    hdn, hd2, hce]

private lemma condHam_eq_of_eq_on_ballWindow {k : ℕ} (J₁ J₂ α : ℝ)
    (Γ : Finset (CayleyGroup k)) {σ₁ σ₂ ω₁ ω₂ : CayleyGroup k → Bool}
    (hσ : ∀ x ∈ Γ, σ₁ x = σ₂ x)
    (hω : ∀ x ∈ (ballDomainCenters k Γ).biUnion (unitBall k), x ∉ Γ → ω₁ x = ω₂ x) :
    condHam k J₁ J₂ α Γ σ₁ ω₁ = condHam k J₁ J₂ α Γ σ₂ ω₂ := by
  rw [condHam_def, condHam_def]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hc : unitBallCenter b ∈ ballDomainCenters k Γ := by
    rw [mem_ballDomainCenters_iff, unitBall_unitBallCenter]
    exact mem_ballDomain_iff.mp hb
  refine constFieldBallEnergy_eq_of_eq_on_unitBall J₁ J₂ α fun x hx ↦ ?_
  by_cases hxΓ : x ∈ Γ
  · simp only [spliceConfig_of_mem hxΓ]
    exact hσ x hxΓ
  · simp only [spliceConfig_of_notMem hxΓ]
    exact hω x (Finset.mem_biUnion.mpr ⟨unitBallCenter b, hc, hx⟩) hxΓ

private lemma isingVolWeight_eq_of_eq_on_window {k : ℕ} (J₁ J₂ α β : ℝ)
    (Γ : Finset (CayleyGroup k)) {η ζ : CayleyGroup k → Bool}
    (heq : ∀ x ∈ (ballDomainCenters k Γ).biUnion (unitBall k), η x = ζ x) :
    isingVolWeight k J₁ J₂ α β Γ η = isingVolWeight k J₁ J₂ α β Γ ζ := by
  funext σ
  rw [isingVolWeight_def, isingVolWeight_def]
  congr 2
  refine condHam_eq_of_eq_on_ballWindow J₁ J₂ α Γ (fun x hx ↦ ?_) (fun x hx _ ↦ heq x hx)
  simp [hx]

/-- Finite-volume Markov specification kernel $\gamma_\Gamma$ on `CayleyGroup k → Bool`. -/
noncomputable def isingVolKernel (k : ℕ) (J₁ J₂ α β : ℝ)
    (Γ : Finset (CayleyGroup k)) : Kernel (CayleyGroup k → Bool) (CayleyGroup k → Bool) where
  toFun := isingFinVolMeasure k J₁ J₂ α β Γ
  measurable' := by
    classical
    let W := (ballDomainCenters k Γ).biUnion (unitBall k)
    let restrictW : (CayleyGroup k → Bool) → (W → Bool) := fun ω x ↦ ω x.1
    let liftW : (W → Bool) → (CayleyGroup k → Bool) := fun v x ↦
      if hx : x ∈ W then v ⟨x, hx⟩ else true
    have hcomp : isingFinVolMeasure k J₁ J₂ α β Γ =
        (fun v : W → Bool ↦ isingFinVolMeasure k J₁ J₂ α β Γ (liftW v)) ∘ restrictW := by
      ext ω : 1
      have hw : isingVolWeight k J₁ J₂ α β Γ ω =
          isingVolWeight k J₁ J₂ α β Γ (liftW (restrictW ω)) :=
        isingVolWeight_eq_of_eq_on_window J₁ J₂ α β Γ fun x hx ↦ by
          dsimp only [W, liftW, restrictW]
          rw [dite_eq_left hx]
      simp [isingFinVolMeasure_def, hw]
    rw [hcomp]
    refine (measurable_of_finite _).comp ?_
    exact measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x.1

/-- Pointwise evaluation of `isingVolKernel`. -/
@[simp, grind =] theorem isingVolKernel_apply (k : ℕ) (J₁ J₂ α β : ℝ)
    (Γ : Finset (CayleyGroup k)) (ω : CayleyGroup k → Bool) :
    isingVolKernel k J₁ J₂ α β Γ ω = isingFinVolMeasure k J₁ J₂ α β Γ ω := rfl

/-- Each finite-volume kernel `isingVolKernel k J₁ J₂ α β Γ` is a Markov kernel. -/
instance instIsMarkovKernelIsingVolKernel (k : ℕ) (J₁ J₂ α β : ℝ)
    (Γ : Finset (CayleyGroup k)) : IsMarkovKernel (isingVolKernel k J₁ J₂ α β Γ) where
  isProbabilityMeasure ω := by
    rw [isingVolKernel_apply, isingFinVolMeasure_def]
    let _ : Fintype (Γ → Bool) := Fintype.ofFinite (Γ → Bool)
    have hprob : IsProbabilityMeasure
        (latticeGibbsMeasure (isingVolWeight k J₁ J₂ α β Γ ω)) :=
      isProbabilityMeasure_latticeGibbsMeasure
        (fun σ ↦ (isingVolWeight_pos k J₁ J₂ α β Γ ω σ).le)
        (isingVolPartition_pos k J₁ J₂ α β Γ ω)
    exact inferInstance

/-- `isingVolKernel` depends only on coordinates outside $\Gamma$ (`IsBoundaryOnlyVolKernel`). -/
theorem isBoundaryOnlyVolKernel_isingVolKernel (k : ℕ) (J₁ J₂ α β : ℝ) :
    IsBoundaryOnlyVolKernel (isingVolKernel k J₁ J₂ α β) := by
  intro Γ η ζ heq
  rw [isingVolKernel_apply, isingVolKernel_apply, isingFinVolMeasure_def, isingFinVolMeasure_def]
  have hw : isingVolWeight k J₁ J₂ α β Γ η = isingVolWeight k J₁ J₂ α β Γ ζ := by
    funext σ
    rw [isingVolWeight_def, isingVolWeight_def]
    congr 2
    exact condHam_eq_of_eq_on_ballWindow J₁ J₂ α Γ (fun x hx ↦ by simp [hx])
      (fun x _ hxΓ ↦ heq x hxΓ)
  rw [hw]

/-- `isingVolKernel` is a Feller specification (`IsFellerVolKernel`) by finite dependence on the
boundary window `(ballDomainCenters k Γ).biUnion (unitBall k)`. -/
theorem isFellerVolKernel_isingVolKernel (k : ℕ) (J₁ J₂ α β : ℝ) :
    IsFellerVolKernel (isingVolKernel k J₁ J₂ α β) := by
  refine isFellerVolKernel_of_finiteDependence fun Γ ↦
    ⟨(ballDomainCenters k Γ).biUnion (unitBall k), fun η ζ heq ↦ ?_⟩
  rw [isingVolKernel_apply, isingVolKernel_apply, isingFinVolMeasure_def, isingFinVolMeasure_def,
    isingVolWeight_eq_of_eq_on_window J₁ J₂ α β Γ heq]

end SpecificationSetup

section FiniteVolumeDLRCompatibility

private theorem integral_isingFinVolMeasure {k : ℕ} (J₁ J₂ α β : ℝ)
    (Γ : Finset (CayleyGroup k)) (ω : CayleyGroup k → Bool)
    {g : (CayleyGroup k → Bool) → ℝ} (hg : Continuous g) :
    ∫ ξ, g ξ ∂(isingFinVolMeasure k J₁ J₂ α β Γ ω) =
      (@Finset.sum (Γ → Bool) ℝ _ (@Finset.univ (Γ → Bool) (Fintype.ofFinite (Γ → Bool)))
        fun σ ↦ isingVolWeight k J₁ J₂ α β Γ ω σ * g (extendOnFinset Γ σ (fun _ ↦ true))) /
        isingVolPartition k J₁ J₂ α β Γ ω := by
  rw [isingFinVolMeasure_def]
  let _ : Fintype (Γ → Bool) := Fintype.ofFinite (Γ → Bool)
  have hmeas_emb : Measurable fun σ : Γ → Bool ↦ extendOnFinset Γ σ (fun _ ↦ true) :=
    measurable_of_finite _
  rw [integral_map hmeas_emb.aemeasurable hg.measurable.aestronglyMeasurable,
    integral_latticeGibbsMeasure (fun σ ↦ (isingVolWeight_pos k J₁ J₂ α β Γ ω σ).le),
    isingVolPartition_def]

private lemma condHam_split_of_subset {k : ℕ} (J₁ J₂ α : ℝ)
    {Γ Λ : Finset (CayleyGroup k)} (hsub : Γ ⊆ Λ)
    (σ₁ : Γ → Bool) (τ₂ : ↥(Λ \ Γ) → Bool) (ω₀ : CayleyGroup k → Bool) :
    let outCfg : CayleyGroup k → Bool :=
      fun x ↦ @dite Bool (x ∈ Λ \ Γ) (Classical.propDecidable _)
        (fun hx ↦ τ₂ ⟨x, hx⟩) (fun _ ↦ ω₀ x)
    let σΛ : Λ → Bool := fun x ↦
      @dite Bool (x.1 ∈ Γ) (Classical.propDecidable _)
        (fun hx ↦ σ₁ ⟨x.1, hx⟩)
        (fun hx ↦ τ₂ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)
    let restHam : ℝ := ∑ b ∈ ballDomain k Λ \ ballDomain k Γ,
      constFieldBallEnergy k J₁ J₂ α outCfg (unitBallCenter b)
    condHam k J₁ J₂ α Λ (extendOnFinset Λ σΛ ω₀) ω₀ =
      condHam k J₁ J₂ α Γ (extendOnFinset Γ σ₁ outCfg) outCfg + restHam := by
  intro outCfg σΛ restHam
  have hdom_sub : ballDomain k Γ ⊆ ballDomain k Λ := ballDomain_mono hsub
  have hpart : ballDomain k Λ = ballDomain k Γ ∪ (ballDomain k Λ \ ballDomain k Γ) :=
    (Finset.union_sdiff_of_subset hdom_sub).symm
  have hdisj : Disjoint (ballDomain k Γ) (ballDomain k Λ \ ballDomain k Γ) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
  have hsp_eq : spliceConfig Λ (extendOnFinset Λ σΛ ω₀) ω₀ =
      spliceConfig Γ (extendOnFinset Γ σ₁ outCfg) outCfg := by
    ext x
    by_cases hxΓ : x ∈ Γ
    · simp only [spliceConfig_of_mem (hsub hxΓ), extendOnFinset_of_mem _ _ (hsub hxΓ),
        spliceConfig_of_mem hxΓ, extendOnFinset_of_mem _ _ hxΓ, σΛ]
      simp [hxΓ]
    · by_cases hxΛ : x ∈ Λ
      · have hxs : x ∈ Λ \ Γ := Finset.mem_sdiff.mpr ⟨hxΛ, hxΓ⟩
        simp only [spliceConfig_of_mem hxΛ, extendOnFinset_of_mem _ _ hxΛ,
          spliceConfig_of_notMem hxΓ, σΛ, outCfg]
        simp [hxΓ, hxs]
      · have hxs : x ∉ Λ \ Γ := fun h ↦ hxΛ (Finset.mem_sdiff.mp h).1
        simp only [spliceConfig_of_notMem hxΛ, spliceConfig_of_notMem hxΓ, outCfg]
        simp [hxs]
  have hfirst : ∑ b ∈ ballDomain k Γ,
        constFieldBallEnergy k J₁ J₂ α (spliceConfig Λ (extendOnFinset Λ σΛ ω₀) ω₀)
          (unitBallCenter b) =
      condHam k J₁ J₂ α Γ (extendOnFinset Γ σ₁ outCfg) outCfg := by
    rw [hsp_eq, ← condHam_def]
  have hrest : ∑ b ∈ ballDomain k Λ \ ballDomain k Γ,
        constFieldBallEnergy k J₁ J₂ α (spliceConfig Λ (extendOnFinset Λ σΛ ω₀) ω₀)
          (unitBallCenter b) =
      restHam := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb_not : b ∉ ballDomain k Γ := (Finset.mem_sdiff.mp hb).2
    have hdisj_b : ∀ x ∈ unitBall k (unitBallCenter b), x ∉ Γ := by
      intro x hx hxΓ
      rw [unitBall_unitBallCenter] at hx
      exact hb_not (mem_ballDomain_iff.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxΓ⟩⟩)
    refine constFieldBallEnergy_eq_of_eq_on_unitBall J₁ J₂ α fun x hx ↦ ?_
    rw [hsp_eq, spliceConfig_of_notMem (hdisj_b x hx)]
  rw [condHam_def, hpart, Finset.sum_union hdisj, hfirst, hrest]

private lemma continuous_spliceConfig_left {k : ℕ} (Γ : Finset (CayleyGroup k))
    (ξ : CayleyGroup k → Bool) : Continuous fun ξ' ↦ spliceConfig Γ ξ' ξ := by
  refine continuous_pi fun x ↦ ?_
  by_cases hx : x ∈ Γ
  · simp only [spliceConfig_of_mem hx]
    exact continuous_apply x
  · simp only [spliceConfig_of_notMem hx]
    exact continuous_const

/-- Exact finite-volume DLR compatibility of `isingFinVolMeasure k J₁ J₂ α β Λ (fun _ ↦ true)`
with `isingVolKernel k J₁ J₂ α β Γ` whenever `Γ ⊆ Λ`. -/
theorem isingFinVolMeasure_isVolDLRCompatible_of_subset {k : ℕ} (J₁ J₂ α β : ℝ)
    {Γ Λ : Finset (CayleyGroup k)} (hsub : Γ ⊆ Λ) (f : C(CayleyGroup k → Bool, ℝ)) :
    ∫ ξ, f ξ ∂(isingFinVolMeasure k J₁ J₂ α β Λ (fun _ ↦ true)) =
      ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(isingVolKernel k J₁ J₂ α β Γ ξ))
        ∂(isingFinVolMeasure k J₁ J₂ α β Λ (fun _ ↦ true)) := by
  classical
  let ω₀ : CayleyGroup k → Bool := fun _ ↦ true
  let _ : Fintype (Λ → Bool) := Fintype.ofFinite (Λ → Bool)
  let _ : Fintype (Γ → Bool) := Fintype.ofFinite (Γ → Bool)
  let _ : Fintype (↥(Λ \ Γ) → Bool) := Fintype.ofFinite (↥(Λ \ Γ) → Bool)
  let eSplit : (Λ → Bool) ≃ (Γ → Bool) × (↥(Λ \ Γ) → Bool) :=
    { toFun := fun τ ↦
        (fun x ↦ τ ⟨x.1, hsub x.2⟩, fun y ↦ τ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      invFun := fun p x ↦
        @dite Bool (x.1 ∈ Γ) (Classical.propDecidable _)
          (fun hx ↦ p.1 ⟨x.1, hx⟩)
          (fun hx ↦ p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)
      left_inv := fun τ ↦ by
        ext ⟨x, hx⟩
        by_cases hxΓ : x ∈ Γ <;> simp [hxΓ]
      right_inv := fun p ↦ by
        ext ⟨x, hx⟩
        · simp [hx]
        · simp [(Finset.mem_sdiff.mp hx).2] }
  let outCfg : (↥(Λ \ Γ) → Bool) → (CayleyGroup k → Bool) := fun τ₂ x ↦
    @dite Bool (x ∈ Λ \ Γ) (Classical.propDecidable _) (fun hx ↦ τ₂ ⟨x, hx⟩) (fun _ ↦ ω₀ x)
  let restHam : (↥(Λ \ Γ) → Bool) → ℝ := fun τ₂ ↦
    ∑ b ∈ ballDomain k Λ \ ballDomain k Γ,
      constFieldBallEnergy k J₁ J₂ α (outCfg τ₂) (unitBallCenter b)
  let innerG : (CayleyGroup k → Bool) → ℝ := fun ξ ↦
    ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(isingVolKernel k J₁ J₂ α β Γ ξ)
  have hinnerG_cont : Continuous innerG :=
    isFellerVolKernel_isingVolKernel k J₁ J₂ α β Γ f
  have hw_split : ∀ (σ₁ : Γ → Bool) (τ₂ : ↥(Λ \ Γ) → Bool),
      isingVolWeight k J₁ J₂ α β Λ ω₀ (eSplit.symm (σ₁, τ₂)) =
        isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ₁ * Real.exp (-β * restHam τ₂) := by
    intro σ₁ τ₂
    have hham := condHam_split_of_subset J₁ J₂ α hsub σ₁ τ₂ ω₀
    change condHam k J₁ J₂ α Λ (extendOnFinset Λ (eSplit.symm (σ₁, τ₂)) ω₀) ω₀ =
      condHam k J₁ J₂ α Γ (extendOnFinset Γ σ₁ (outCfg τ₂)) (outCfg τ₂) + restHam τ₂ at hham
    rw [isingVolWeight_def, isingVolWeight_def, hham, mul_add, Real.exp_add]
  have hout_eq : ∀ (σ₁ : Γ → Bool) (τ₂ : ↥(Λ \ Γ) → Bool) (x : CayleyGroup k), x ∉ Γ →
      extendOnFinset Λ (eSplit.symm (σ₁, τ₂)) ω₀ x = outCfg τ₂ x := by
    intro σ₁ τ₂ x hxΓ
    by_cases hxΛ : x ∈ Λ
    · have hxs : x ∈ Λ \ Γ := Finset.mem_sdiff.mpr ⟨hxΛ, hxΓ⟩
      simp only [extendOnFinset_of_mem _ _ hxΛ, eSplit, Equiv.coe_fn_symm_mk, outCfg]
      simp [hxΓ, hxs]
    · have hxs : x ∉ Λ \ Γ := fun h ↦ hxΛ (Finset.mem_sdiff.mp h).1
      simp only [extendOnFinset_of_notMem _ _ hxΛ, outCfg]
      simp [hxs]
  have hsplice_eq : ∀ (σ' σ₁ : Γ → Bool) (τ₂ : ↥(Λ \ Γ) → Bool),
      spliceConfig Γ (extendOnFinset Γ σ' ω₀)
          (extendOnFinset Λ (eSplit.symm (σ₁, τ₂)) ω₀) =
        extendOnFinset Λ (eSplit.symm (σ', τ₂)) ω₀ := by
    intro σ' σ₁ τ₂
    ext x
    by_cases hxΓ : x ∈ Γ
    · simp only [spliceConfig_of_mem hxΓ, extendOnFinset_of_mem _ _ hxΓ,
        extendOnFinset_of_mem _ _ (hsub hxΓ), eSplit, Equiv.coe_fn_symm_mk]
      simp [hxΓ]
    · rw [spliceConfig_of_notMem hxΓ, hout_eq σ₁ τ₂ x hxΓ, hout_eq σ' τ₂ x hxΓ]
  have hinner_eval : ∀ (σ₁ : Γ → Bool) (τ₂ : ↥(Λ \ Γ) → Bool),
      innerG (extendOnFinset Λ (eSplit.symm (σ₁, τ₂)) ω₀) =
        (∑ σ' : Γ → Bool, isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ' *
          f (extendOnFinset Λ (eSplit.symm (σ', τ₂)) ω₀)) /
          isingVolPartition k J₁ J₂ α β Γ (outCfg τ₂) := by
    intro σ₁ τ₂
    let ξ := extendOnFinset Λ (eSplit.symm (σ₁, τ₂)) ω₀
    have hk_eq : isingVolKernel k J₁ J₂ α β Γ ξ = isingFinVolMeasure k J₁ J₂ α β Γ (outCfg τ₂) := by
      rw [← isingVolKernel_apply]
      exact isBoundaryOnlyVolKernel_isingVolKernel k J₁ J₂ α β Γ ξ (outCfg τ₂)
        (hout_eq σ₁ τ₂)
    have hg_cont : Continuous fun ξ' ↦ f (spliceConfig Γ ξ' ξ) :=
      f.continuous.comp (continuous_spliceConfig_left Γ ξ)
    change ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(isingVolKernel k J₁ J₂ α β Γ ξ) = _
    rw [hk_eq, integral_isingFinVolMeasure J₁ J₂ α β Γ (outCfg τ₂) hg_cont]
    congr 1
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    change isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ' *
        f (spliceConfig Γ (extendOnFinset Γ σ' ω₀) ξ) = _
    rw [hsplice_eq σ' σ₁ τ₂]
  rw [integral_isingFinVolMeasure J₁ J₂ α β Λ ω₀ f.continuous,
    integral_isingFinVolMeasure J₁ J₂ α β Λ ω₀ hinnerG_cont]
  congr 1
  rw [Fintype.sum_equiv eSplit
    (fun σ ↦ isingVolWeight k J₁ J₂ α β Λ ω₀ σ * f (extendOnFinset Λ σ ω₀))
    (fun p ↦ isingVolWeight k J₁ J₂ α β Λ ω₀ (eSplit.symm p) *
      f (extendOnFinset Λ (eSplit.symm p) ω₀))
    (fun σ ↦ by simp)]
  rw [Fintype.sum_equiv eSplit
    (fun σ ↦ isingVolWeight k J₁ J₂ α β Λ ω₀ σ * innerG (extendOnFinset Λ σ ω₀))
    (fun p ↦ isingVolWeight k J₁ J₂ α β Λ ω₀ (eSplit.symm p) *
      innerG (extendOnFinset Λ (eSplit.symm p) ω₀))
    (fun σ ↦ by simp)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  have hZpos : isingVolPartition k J₁ J₂ α β Γ (outCfg τ₂) ≠ 0 :=
    (isingVolPartition_pos k J₁ J₂ α β Γ (outCfg τ₂)).ne'
  have hLHS : ∑ σ₁ : Γ → Bool,
        isingVolWeight k J₁ J₂ α β Λ ω₀ (eSplit.symm (σ₁, τ₂)) *
          f (extendOnFinset Λ (eSplit.symm (σ₁, τ₂)) ω₀) =
      Real.exp (-β * restHam τ₂) *
        ∑ σ₁ : Γ → Bool, isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ₁ *
          f (extendOnFinset Λ (eSplit.symm (σ₁, τ₂)) ω₀) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [hw_split σ₁ τ₂]
    ring
  have hRHS : ∑ σ₁ : Γ → Bool,
        isingVolWeight k J₁ J₂ α β Λ ω₀ (eSplit.symm (σ₁, τ₂)) *
          innerG (extendOnFinset Λ (eSplit.symm (σ₁, τ₂)) ω₀) =
      Real.exp (-β * restHam τ₂) *
        ∑ σ' : Γ → Bool, isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ' *
          f (extendOnFinset Λ (eSplit.symm (σ', τ₂)) ω₀) := by
    calc ∑ σ₁ : Γ → Bool,
          isingVolWeight k J₁ J₂ α β Λ ω₀ (eSplit.symm (σ₁, τ₂)) *
            innerG (extendOnFinset Λ (eSplit.symm (σ₁, τ₂)) ω₀)
      _ = ∑ σ₁ : Γ → Bool,
            (isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ₁ * Real.exp (-β * restHam τ₂)) *
              ((∑ σ' : Γ → Bool, isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ' *
                f (extendOnFinset Λ (eSplit.symm (σ', τ₂)) ω₀)) /
                isingVolPartition k J₁ J₂ α β Γ (outCfg τ₂)) := by
        refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        rw [hw_split σ₁ τ₂, hinner_eval σ₁ τ₂]
      _ = (∑ σ₁ : Γ → Bool, isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ₁) *
            (Real.exp (-β * restHam τ₂) *
              ((∑ σ' : Γ → Bool, isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ' *
                f (extendOnFinset Λ (eSplit.symm (σ', τ₂)) ω₀)) /
                isingVolPartition k J₁ J₂ α β Γ (outCfg τ₂))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        ring
      _ = isingVolPartition k J₁ J₂ α β Γ (outCfg τ₂) *
            (Real.exp (-β * restHam τ₂) *
              ((∑ σ' : Γ → Bool, isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ' *
                f (extendOnFinset Λ (eSplit.symm (σ', τ₂)) ω₀)) /
                isingVolPartition k J₁ J₂ α β Γ (outCfg τ₂))) := by
        rfl
      _ = Real.exp (-β * restHam τ₂) *
            ∑ σ' : Γ → Bool, isingVolWeight k J₁ J₂ α β Γ (outCfg τ₂) σ' *
              f (extendOnFinset Λ (eSplit.symm (σ', τ₂)) ω₀) := by
        field_simp [hZpos]
  rw [hLHS, hRHS]

/-- Probability measure $\mu_n^+$ on `CayleyGroup k → Bool` corresponding to finite ball $V_n$ with
$+1$ boundary conditions. -/
noncomputable def plusBallProbMeasure (k n : ℕ) (J₁ J₂ α β : ℝ) :
    ProbabilityMeasure (CayleyGroup k → Bool) :=
  ⟨isingFinVolMeasure k J₁ J₂ α β (cayleyBall k n) (fun _ ↦ true),
    (instIsMarkovKernelIsingVolKernel k J₁ J₂ α β (cayleyBall k n)).isProbabilityMeasure _⟩

/-- Definitional unfolding of the underlying measure of `plusBallProbMeasure`. -/
theorem plusBallProbMeasure_coe (k n : ℕ) (J₁ J₂ α β : ℝ) :
    (plusBallProbMeasure k n J₁ J₂ α β : Measure (CayleyGroup k → Bool)) =
      isingFinVolMeasure k J₁ J₂ α β (cayleyBall k n) (fun _ ↦ true) := rfl

/-- Along $n \to \infty$, `plusBallProbMeasure` satisfies eventual finite-volume DLR compatibility
with `isingVolKernel` for every finite volume $\Gamma \subseteq G_k$. -/
theorem eventually_isVolDLRCompatible_plusBallMeasure (k : ℕ) (J₁ J₂ α β : ℝ)
    (Γ : Finset (CayleyGroup k)) :
    ∀ᶠ n in atTop, ∀ (f : C(CayleyGroup k → Bool, ℝ)),
      ∫ ξ, f ξ ∂(plusBallProbMeasure k n J₁ J₂ α β : Measure (CayleyGroup k → Bool)) =
        ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(isingVolKernel k J₁ J₂ α β Γ ξ))
          ∂(plusBallProbMeasure k n J₁ J₂ α β : Measure (CayleyGroup k → Bool)) := by
  refine eventually_atTop.mpr ⟨Γ.sup cayleyWordLen, fun n hn f ↦ ?_⟩
  have hsub : Γ ⊆ cayleyBall k n := fun x hx ↦
    mem_cayleyBall_iff.mpr ((Finset.le_sup (f := cayleyWordLen) hx).trans hn)
  exact isingFinVolMeasure_isVolDLRCompatible_of_subset J₁ J₂ α β hsub f

end FiniteVolumeDLRCompatibility

section PeierlsProbabilityEstimateAndTheorem7

private lemma interior_paramRegion_two_true_zero_props {J₁ J₂ α : ℝ}
    (hJ : (J₁, J₂, α) ∈ interior (paramRegion 2 true 0)) :
    J₁ < 0 ∧ J₁ + 4 * J₂ < 0 ∧ α < 0 := by
  have hmemP : (J₁, J₂, α) ∈ peierlsParamSet := by
    rw [← peierlsParamSet_eq_interior_union]
    exact Or.inl hJ
  rw [mem_peierlsParamSet_iff] at hmemP
  have hmemA : (J₁, J₂, α) ∈ paramRegion 2 true 0 := interior_subset hJ
  rw [paramRegion_two_true_zero] at hmemA
  exact ⟨hmemP.1, hmemP.2.1, lt_of_le_of_ne hmemA.2.2 hmemP.2.2⟩

private lemma interior_paramRegion_two_false_zero_neg {J₁ J₂ α : ℝ}
    (hJ : (J₁, J₂, α) ∈ interior (paramRegion 2 false 0)) :
    (J₁, J₂, -α) ∈ interior (paramRegion 2 true 0) := by
  have hmemP : (J₁, J₂, α) ∈ peierlsParamSet := by
    rw [← peierlsParamSet_eq_interior_union]
    exact Or.inr hJ
  rw [mem_peierlsParamSet_iff] at hmemP
  have hmemA : (J₁, J₂, α) ∈ paramRegion 2 false 0 := interior_subset hJ
  rw [paramRegion_two_false_zero] at hmemA
  have hαpos : 0 < α := lt_of_le_of_ne hmemA.2.2 hmemP.2.2.symm
  have hnegP : (J₁, J₂, -α) ∈ peierlsParamSet := by
    rw [mem_peierlsParamSet_iff]
    exact ⟨hmemP.1, hmemP.2.1, neg_ne_zero.mpr hmemP.2.2⟩
  rw [← peierlsParamSet_eq_interior_union, Set.mem_union] at hnegP
  rcases hnegP with h | h
  · exact h
  · have hbad := interior_subset h
    rw [paramRegion_two_false_zero] at hbad
    linarith

private lemma plusBallProbMeasure_real_eq_sum_div (n : ℕ) (J₁ J₂ α β : ℝ)
    (x : CayleyGroup 2) [Fintype (cayleyBall 2 n → Bool)]
    [DecidablePred fun σ : cayleyBall 2 n → Bool ↦ extendPlusConfig 2 n σ x = false] :
    (plusBallProbMeasure 2 n J₁ J₂ α β : Measure (CayleyGroup 2 → Bool)).real
        {σ | σ x = false} =
      (∑ σ ∈ (Finset.univ : Finset (cayleyBall 2 n → Bool)).filter
          (fun σ ↦ extendPlusConfig 2 n σ x = false),
        Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ))) /
        plusVolPartition 2 n J₁ J₂ α β := by
  let E : Set (CayleyGroup 2 → Bool) := {σ | σ x = false}
  have hE_clopen : IsClopen E := by
    have heq : E = (({x} : Finset (CayleyGroup 2)) : Set (CayleyGroup 2)).pi
        (fun _ ↦ {false}) := by
      ext σ; simp [E]
    rw [heq]
    exact isClopen_finset_pi_of_discrete {x} _
  have hE_meas : MeasurableSet E := hE_clopen.isOpen.measurableSet
  have hmeas_emb : Measurable fun σ : cayleyBall 2 n → Bool ↦
      extendOnFinset (cayleyBall 2 n) σ (fun _ ↦ true) :=
    measurable_of_finite _
  have hreal : (plusBallProbMeasure 2 n J₁ J₂ α β : Measure (CayleyGroup 2 → Bool)).real E =
      (@latticeGibbsMeasure (cayleyBall 2 n → Bool) (Fintype.ofFinite _) _
        (isingVolWeight 2 J₁ J₂ α β (cayleyBall 2 n) (fun _ ↦ true))).real
        ((fun σ ↦ extendOnFinset (cayleyBall 2 n) σ (fun _ ↦ true)) ⁻¹' E) := by
    rw [plusBallProbMeasure_coe, isingFinVolMeasure_def, Measure.real_def,
      Measure.map_apply hmeas_emb hE_meas, Measure.real_def]
  rw [hreal, @latticeGibbsMeasure_real_apply _ (Fintype.ofFinite _) _ _ _
    (fun σ ↦ (isingVolWeight_pos 2 J₁ J₂ α β (cayleyBall 2 n) (fun _ ↦ true) σ).le)]
  have hw_eq : ∀ σ : cayleyBall 2 n → Bool,
      isingVolWeight 2 J₁ J₂ α β (cayleyBall 2 n) (fun _ ↦ true) σ =
        Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ)) := by
    intro σ
    rw [isingVolWeight_def, finiteVolPlusHam_def, extendOnFinset_cayleyBall_true]
  have hZ_eq : (@Finset.sum (cayleyBall 2 n → Bool) ℝ _
        (@Finset.univ (cayleyBall 2 n → Bool) (Fintype.ofFinite _))
        (isingVolWeight 2 J₁ J₂ α β (cayleyBall 2 n) (fun _ ↦ true))) =
      plusVolPartition 2 n J₁ J₂ α β := by
    rw [@plusVolPartition_eq_sum 2 n J₁ J₂ α β (Fintype.ofFinite _)]
    refine Finset.sum_congr rfl fun σ _ ↦ hw_eq σ
  have hnum_eq : (@Finset.sum (cayleyBall 2 n → Bool) ℝ _
        (@Finset.univ (cayleyBall 2 n → Bool) (Fintype.ofFinite _))
        (((fun σ ↦ extendOnFinset (cayleyBall 2 n) σ (fun _ ↦ true)) ⁻¹' E).indicator
          (isingVolWeight 2 J₁ J₂ α β (cayleyBall 2 n) (fun _ ↦ true)))) =
      ∑ σ ∈ (Finset.univ : Finset (cayleyBall 2 n → Bool)).filter
          (fun σ ↦ extendPlusConfig 2 n σ x = false),
        Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ)) := by
    rw [Finset.sum_filter]
    have hinst : (@Finset.univ (cayleyBall 2 n → Bool) (Fintype.ofFinite _)) =
        Finset.univ := congrArg (@Finset.univ _) (Subsingleton.elim _ _)
    rw [hinst]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hmem : σ ∈ (fun σ ↦ extendOnFinset (cayleyBall 2 n) σ (fun _ ↦ true)) ⁻¹' E ↔
        extendPlusConfig 2 n σ x = false := by
      simp [E, extendOnFinset_cayleyBall_true]
    by_cases h : extendPlusConfig 2 n σ x = false
    · rw [Set.indicator_of_mem (hmem.mpr h), ite_eq_left h, hw_eq]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), ite_eq_right h]
  rw [hZ_eq, hnum_eq]

private lemma sum_pow_range_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ j ≤ 2 := by
  have hhalf : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hle : ∑ j ∈ Finset.range m, q ^ j ≤ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j :=
    Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hq0 hq1 j
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ m := pow_nonneg (by norm_num) m
  linarith [hhalf m]

private lemma sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ b ∈ t a ∪ s.biUnion t, f b
      _ ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
        have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
        have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
          Finset.sum_nonneg fun b _ ↦ hf b
        linarith
      _ ≤ ∑ b ∈ t a, f b + ∑ a' ∈ s, ∑ b ∈ t a', f b := add_le_add le_rfl ih

/-- For $(J_1, J_2, \alpha) \in \mathrm{int}\, A_{+, 0}$ and $\beta \ge (\log 320)/\lambda_0$,
every finite-volume $+1$-boundary Gibbs measure satisfies
$\mu_n^+(\{\sigma : \sigma(x) = -1\}) \le 1/4$ at all sites $x \in G_2$. -/
theorem plusBallProbMeasure_real_spin_false_le {J₁ J₂ α β : ℝ}
    (hJ : (J₁, J₂, α) ∈ interior (paramRegion 2 true 0))
    (hβ : Real.log 320 / peierlsGap 2 J₁ J₂ α ≤ β) (n : ℕ) (x : CayleyGroup 2) :
    (plusBallProbMeasure 2 n J₁ J₂ α β : Measure (CayleyGroup 2 → Bool)).real
        {σ | σ x = false} ≤ 1 / 4 := by
  classical
  obtain ⟨hJ1, hJ12, hα⟩ := interior_paramRegion_two_true_zero_props hJ
  have hJ12_gen : J₁ + 2 * (2 : ℝ) * J₂ < 0 := by linarith
  have hlam : 0 < peierlsGap 2 J₁ J₂ α := peierlsGap_pos hJ1 hJ12_gen hα.ne
  have hβ_nonneg : 0 ≤ β := by
    have hlog : 0 ≤ Real.log 320 := Real.log_nonneg (by norm_num)
    exact (div_nonneg hlog hlam.le).trans hβ
  rw [plusBallProbMeasure_real_eq_sum_div]
  let hk : 1 ≤ 2 := by decide
  let R : ℕ := (ballDomain 2 (cayleyBall 2 (n + 1))).card
  let CFin : Finset (Finset (Finset (Sym2 (CayleyGroup 2)))) :=
    (Finset.Icc 4 R).biUnion fun r ↦ (finite_contourSetAtVertex x r).toFinset
  let Ωγ : Finset (Finset (Sym2 (CayleyGroup 2))) → Finset (cayleyBall 2 n → Bool) :=
    fun γ ↦ Finset.univ.filter fun σ ↦ γ ∈ configContours 2 n (extendPlusConfig 2 n σ)
  have hsub_cover :
      (Finset.univ : Finset (cayleyBall 2 n → Bool)).filter
          (fun σ ↦ extendPlusConfig 2 n σ x = false) ⊆
        CFin.biUnion Ωγ := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hplus : ∀ y ∉ cayleyBall 2 n, extendPlusConfig 2 n σ y = true :=
      fun _ hy ↦ extendPlusConfig_of_notMem σ hy
    have hrec := contourToSpinConfig_configContours hk hplus
    have hf : contourToSpinConfig 2 hk (configContours 2 n (extendPlusConfig 2 n σ)) x = false := by
      rw [hrec]; exact hσ.2
    rw [contourToSpinConfig_eq_false_iff] at hf
    obtain ⟨γ, hγ_mem, hxγ⟩ := hf
    have hγc : IsContour 2 hk γ := isContour_of_mem_configContours hk hγ_mem
    have h4 : 4 ≤ contourLen 2 hk γ := (card_contourSupp_lt_contourLen hγc).2
    have hcfg := configContours_isContourConfig (n := n) hk (extendPlusConfig 2 n σ)
    have hsupp_sub : edgeFinsetVertices (contourSupp γ) ⊆ cayleyBall 2 (n + 1) :=
      hcfg.2.1 γ hγ_mem
    have himp_sub : impBalls 2 hk γ ⊆ ballDomain 2 (cayleyBall 2 (n + 1)) := by
      intro b hb
      rw [mem_impBalls_iff] at hb
      have hdom : b ∈ ballDomain 2 (edgeFinsetVertices (contourSupp γ)) := by
        rcases hb with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
        · exact (mem_impPlusBalls_iff.mp hi).1
        · exact (mem_impMinusBalls_iff.mp hi).1
      exact ballDomain_mono hsupp_sub hdom
    have hleR : contourLen 2 hk γ ≤ R := by
      rw [contourLen_def]
      exact Finset.card_le_card himp_sub
    have hγ_CFin : γ ∈ CFin := by
      rw [Finset.mem_biUnion]
      refine ⟨contourLen 2 hk γ, Finset.mem_Icc.mpr ⟨h4, hleR⟩, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨hγc, hxγ, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨γ, hγ_CFin, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hγ_mem⟩⟩
  have hZpos : 0 < plusVolPartition 2 n J₁ J₂ α β := plusVolPartition_pos 2 n J₁ J₂ α β
  have hnum_le :
      (∑ σ ∈ (Finset.univ : Finset (cayleyBall 2 n → Bool)).filter
          (fun σ ↦ extendPlusConfig 2 n σ x = false),
        Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ))) ≤
      ∑ γ ∈ CFin, ∑ σ ∈ Ωγ γ,
        Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ)) := by
    calc (∑ σ ∈ (Finset.univ : Finset (cayleyBall 2 n → Bool)).filter
            (fun σ ↦ extendPlusConfig 2 n σ x = false),
          Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ)))
      _ ≤ ∑ σ ∈ CFin.biUnion Ωγ,
            Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_cover fun _ _ _ ↦ (Real.exp_pos _).le
      _ ≤ ∑ γ ∈ CFin, ∑ σ ∈ Ωγ γ,
            Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ)) :=
        sum_biUnion_le CFin Ωγ fun _ ↦ (Real.exp_pos _).le
  have hprob_le :
      (∑ σ ∈ (Finset.univ : Finset (cayleyBall 2 n → Bool)).filter
          (fun σ ↦ extendPlusConfig 2 n σ x = false),
        Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ))) /
        plusVolPartition 2 n J₁ J₂ α β ≤
      ∑ γ ∈ CFin, Real.exp (-β * peierlsGap 2 J₁ J₂ α * (contourLen 2 hk γ : ℝ)) := by
    calc _ ≤ (∑ γ ∈ CFin, ∑ σ ∈ Ωγ γ,
            Real.exp (-β * finiteVolPlusHam 2 n J₁ J₂ α (extendPlusConfig 2 n σ))) /
          plusVolPartition 2 n J₁ J₂ α β :=
        div_le_div_of_nonneg_right hnum_le hZpos.le
      _ = ∑ γ ∈ CFin, contourProb 2 n J₁ J₂ α β γ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun γ _ ↦ (contourProb_eq_div 2 n J₁ J₂ α β γ).symm
      _ ≤ ∑ γ ∈ CFin, Real.exp (-β * peierlsGap 2 J₁ J₂ α * (contourLen 2 hk γ : ℝ)) :=
        Finset.sum_le_sum fun γ _ ↦
          lemma5_peierls_contourProb_le hk hJ1 hJ12_gen hα hβ_nonneg γ
  have hdisj_r : (Finset.Icc 4 R : Set ℕ).PairwiseDisjoint
      fun r ↦ (finite_contourSetAtVertex x r).toFinset := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro γ h1 h2
    rw [Set.Finite.mem_toFinset, mem_contourSetAtVertex_iff] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
  have hsum_r :
      ∑ γ ∈ CFin, Real.exp (-β * peierlsGap 2 J₁ J₂ α * (contourLen 2 hk γ : ℝ)) =
      ∑ r ∈ Finset.Icc 4 R,
        ((contourSetAtVertex x r).ncard : ℝ) * Real.exp (-β * peierlsGap 2 J₁ J₂ α * r) := by
    rw [Finset.sum_biUnion hdisj_r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcon : ∀ γ ∈ (finite_contourSetAtVertex x r).toFinset,
        Real.exp (-β * peierlsGap 2 J₁ J₂ α * (contourLen 2 hk γ : ℝ)) =
          Real.exp (-β * peierlsGap 2 J₁ J₂ α * r) := by
      intro γ hγ
      rw [Set.Finite.mem_toFinset, mem_contourSetAtVertex_iff] at hγ
      rw [hγ.2.2]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul,
      Set.ncard_eq_toFinset_card _ (finite_contourSetAtVertex x r)]
  let q : ℝ := (4 * Real.exp 1) ^ 2 * Real.exp (-β * peierlsGap 2 J₁ J₂ α)
  have hcount_le :
      ∑ r ∈ Finset.Icc 4 R,
          ((contourSetAtVertex x r).ncard : ℝ) * Real.exp (-β * peierlsGap 2 J₁ J₂ α * r) ≤
        2 * ∑ r ∈ Finset.Icc 4 R, q ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hL3 := lemma3_ncard_contourSetAtVertex_le x r
    have hexp_mul : Real.exp (-β * peierlsGap 2 J₁ J₂ α * r) =
        (Real.exp (-β * peierlsGap 2 J₁ J₂ α)) ^ r := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hterm := mul_le_mul_of_nonneg_right hL3
      (Real.exp_pos (-β * peierlsGap 2 J₁ J₂ α * r)).le
    refine hterm.trans_eq ?_
    rw [hexp_mul]
    simp only [q, mul_pow, pow_mul]
    ring
  have hq0 : 0 ≤ q := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hq_half : q ≤ 1 / 2 := by
    have hbl : Real.log 320 ≤ β * peierlsGap 2 J₁ J₂ α := (div_le_iff₀ hlam).mp hβ
    have hexp_le : Real.exp (-β * peierlsGap 2 J₁ J₂ α) ≤ 1 / 320 := by
      rw [show -β * peierlsGap 2 J₁ J₂ α = -(β * peierlsGap 2 J₁ J₂ α) by ring, Real.exp_neg]
      calc (Real.exp (β * peierlsGap 2 J₁ J₂ α))⁻¹
        _ ≤ (Real.exp (Real.log 320))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hbl)
        _ = 1 / 320 := by rw [Real.exp_log (by norm_num)]; norm_num
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : (4 * Real.exp 1) ^ 2 ≤ 144 := by nlinarith [Real.exp_pos 1]
    calc q ≤ 144 * (1 / 320) := mul_le_mul he2 hexp_le (Real.exp_pos _).le (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hIcc_le : ∑ r ∈ Finset.Icc 4 R, q ^ r ≤ 1 / 8 := by
    rcases lt_or_ge R 4 with hlt | hge
    · have hemp : Finset.Icc 4 R = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      norm_num
    · have hbij : ∑ j ∈ Finset.range (R + 1 - 4), q ^ (4 + j) =
          ∑ r ∈ Finset.Icc 4 R, q ^ r := by
        refine Finset.sum_bij (fun j _ ↦ 4 + j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_)
          (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_range] at hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · omega
        · rw [Finset.mem_Icc] at hr
          exact ⟨r - 4, Finset.mem_range.mpr (by omega), by omega⟩
      rw [← hbij]
      have hfactor : ∑ j ∈ Finset.range (R + 1 - 4), q ^ (4 + j) =
          q ^ 4 * ∑ j ∈ Finset.range (R + 1 - 4), q ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ pow_add q 4 j
      rw [hfactor]
      have hq4 : q ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hq0 hq_half 4
      have hsum2 := sum_pow_range_le_two hq0 hq_half (R + 1 - 4)
      calc q ^ 4 * ∑ j ∈ Finset.range (R + 1 - 4), q ^ j
        _ ≤ (1 / 2 : ℝ) ^ 4 * 2 :=
          mul_le_mul hq4 hsum2 (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _) (by norm_num)
        _ = 1 / 8 := by norm_num
  linarith

/-- **Theorem 7 (Part I, explicit Peierls threshold)** (`arXiv:2303.03045`, Sec. 5): for
$(J_1, J_2, \alpha) \in \mathrm{int}\, A_{+, 0}$ and $\beta \ge (\log 320)/\lambda_0$, there
exists an infinite-volume DLR Gibbs measure $\mu$ for `isingVolKernel` satisfying
$\mu(\{\sigma : \sigma(x) = -1\}) \le 1/4$ at every site $x \in G_2$. -/
theorem theorem7_part1_of_peierls_beta {J₁ J₂ α β : ℝ}
    (hJ : (J₁, J₂, α) ∈ interior (paramRegion 2 true 0))
    (hβ : Real.log 320 / peierlsGap 2 J₁ J₂ α ≤ β) :
    ∃ μ : ProbabilityMeasure (CayleyGroup 2 → Bool),
      IsVolDLRCompatible (isingVolKernel 2 J₁ J₂ α β)
          (μ : Measure (CayleyGroup 2 → Bool)) ∧
        ∀ x : CayleyGroup 2,
          (μ : Measure (CayleyGroup 2 → Bool)).real {σ | σ x = false} ≤ 1 / 4 := by
  obtain ⟨μ, hclus, hdlr⟩ := exists_isVolDLRCompatible_and_mapClusterPt (L := atTop)
    (isFellerVolKernel_isingVolKernel 2 J₁ J₂ α β)
    (fun n ↦ plusBallProbMeasure 2 n J₁ J₂ α β)
    (eventually_isVolDLRCompatible_plusBallMeasure 2 J₁ J₂ α β)
  refine ⟨μ, hdlr, fun x ↦ ?_⟩
  let E : Set (CayleyGroup 2 → Bool) := {σ | σ x = false}
  have hE_clopen : IsClopen E := by
    have heq : E = (({x} : Finset (CayleyGroup 2)) : Set (CayleyGroup 2)).pi
        (fun _ ↦ {false}) := by
      ext σ; simp [E]
    rw [heq]
    exact isClopen_finset_pi_of_discrete {x} _
  exact clusterPt_measureReal_le_of_isClopen hclus hE_clopen
    (Eventually.of_forall fun n ↦ plusBallProbMeasure_real_spin_false_le hJ hβ n x)

private lemma constFieldBallEnergy_flipConfig_neg_alpha {k : ℕ} (J₁ J₂ α : ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) :
    constFieldBallEnergy k J₁ J₂ (-α) (flipConfig σ) c = constFieldBallEnergy k J₁ J₂ α σ c := by
  rw [constFieldBallEnergy_def, constFieldBallEnergy_def, ballEnergy_def, ballEnergy_def]
  have h1 : ∑ x ∈ directNeighbors k c, isingSpin (flipConfig σ x) * isingSpin (flipConfig σ c) =
      ∑ x ∈ directNeighbors k c, isingSpin (σ x) * isingSpin (σ c) :=
    Finset.sum_congr rfl fun x _ ↦ by simp
  have h2 : ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd (flipConfig σ) p =
      ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd σ p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    induction p using Sym2.ind with
    | _ x y => simp [sym2SpinProd_mk]
  rw [h1, h2, isingSpin_flipConfig]
  ring

private lemma condHam_flipConfig_neg_alpha {k : ℕ} (J₁ J₂ α : ℝ)
    (Γ : Finset (CayleyGroup k)) (σ ω : CayleyGroup k → Bool) :
    condHam k J₁ J₂ (-α) Γ (flipConfig σ) (flipConfig ω) = condHam k J₁ J₂ α Γ σ ω := by
  rw [condHam_def, condHam_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsp : spliceConfig Γ (flipConfig σ) (flipConfig ω) =
      flipConfig (spliceConfig Γ σ ω) := by
    ext x
    by_cases hx : x ∈ Γ <;> simp [hx]
  rw [hsp, constFieldBallEnergy_flipConfig_neg_alpha]

private lemma measurable_constFieldBallEnergy_splice {k : ℕ} (J₁ J₂ α : ℝ)
    (Γ : Finset (CayleyGroup k)) (σ : Γ → Bool) (b : unitBallSet k) :
    Measurable fun ξ : CayleyGroup k → Bool ↦
      constFieldBallEnergy k J₁ J₂ α (spliceConfig Γ (extendOnFinset Γ σ ξ) ξ)
        (unitBallCenter b) := by
  classical
  let W := unitBall k (unitBallCenter b)
  let rW : (CayleyGroup k → Bool) → (W → Bool) := fun ξ x ↦ ξ x.1
  let lW : (W → Bool) → (CayleyGroup k → Bool) := fun v x ↦
    if hx : x ∈ W then v ⟨x, hx⟩ else true
  have hcomp : (fun ξ ↦ constFieldBallEnergy k J₁ J₂ α
        (spliceConfig Γ (extendOnFinset Γ σ ξ) ξ) (unitBallCenter b)) =
      (fun v : W → Bool ↦ constFieldBallEnergy k J₁ J₂ α
        (spliceConfig Γ (extendOnFinset Γ σ (lW v)) (lW v)) (unitBallCenter b)) ∘ rW := by
    ext ξ
    refine constFieldBallEnergy_eq_of_eq_on_unitBall J₁ J₂ α fun x hx ↦ ?_
    by_cases hxΓ : x ∈ Γ
    · simp [hxΓ]
    · dsimp only [W, lW, rW]
      simp only [spliceConfig_of_notMem hxΓ]
      rw [dite_eq_left hx]
  rw [hcomp]
  exact (measurable_of_finite _).comp (measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x.1)

private lemma measurable_isingVolWeight {k : ℕ} (J₁ J₂ α β : ℝ)
    (Γ : Finset (CayleyGroup k)) (σ : Γ → Bool) :
    Measurable fun ξ : CayleyGroup k → Bool ↦ isingVolWeight k J₁ J₂ α β Γ ξ σ := by
  rw [funext fun ξ ↦ isingVolWeight_def k J₁ J₂ α β Γ ξ σ]
  refine Real.measurable_exp.comp (measurable_const.mul ?_)
  rw [funext fun ξ ↦ condHam_def k J₁ J₂ α Γ _ ξ]
  exact Finset.measurable_sum _ fun b _ ↦ measurable_constFieldBallEnergy_splice J₁ J₂ α Γ σ b

private lemma isVolDLRCompatible_flipConfig_of_neg_alpha {k : ℕ} (J₁ J₂ α β : ℝ)
    {ν : Measure (CayleyGroup k → Bool)}
    (hν : IsVolDLRCompatible (isingVolKernel k J₁ J₂ (-α) β) ν) :
    IsVolDLRCompatible (isingVolKernel k J₁ J₂ α β) (ν.map flipConfig) := by
  intro Γ g hg ⟨M, hM⟩
  have hflip_meas : Measurable (flipConfig (ι := CayleyGroup k)) := measurable_flipConfig
  have hg_flip : Measurable (fun ξ : CayleyGroup k → Bool ↦ g (flipConfig ξ)) :=
    hg.comp hflip_meas
  have hM_flip : ∃ M', ∀ ξ, |g (flipConfig ξ)| ≤ M' := ⟨M, fun ξ ↦ hM (flipConfig ξ)⟩
  rw [integral_map hflip_meas.aemeasurable hg.aestronglyMeasurable, hν Γ _ hg_flip hM_flip]
  let innerFn : (CayleyGroup k → Bool) → ℝ := fun ξ ↦
    ∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(isingVolKernel k J₁ J₂ α β Γ ξ)
  have hinner_meas : Measurable innerFn := by
    let _ : Fintype (Γ → Bool) := Fintype.ofFinite (Γ → Bool)
    have heq_fn : innerFn = fun ξ ↦
        (∑ σ : Γ → Bool, isingVolWeight k J₁ J₂ α β Γ ξ σ *
          g (spliceConfig Γ (extendOnFinset Γ σ (fun _ ↦ true)) ξ)) /
          isingVolPartition k J₁ J₂ α β Γ ξ := by
      ext ξ
      dsimp only [innerFn]
      have hm_sp : Measurable fun ξ' ↦ g (spliceConfig Γ ξ' ξ) :=
        hg.comp ((measurable_uncurry_spliceConfig Γ).comp
          (measurable_id.prodMk measurable_const))
      rw [isingVolKernel_apply, isingFinVolMeasure_def, integral_map
        (measurable_of_finite _).aemeasurable hm_sp.aestronglyMeasurable,
        integral_latticeGibbsMeasure
          (fun σ ↦ (isingVolWeight_pos k J₁ J₂ α β Γ ξ σ).le),
        isingVolPartition_def]
    rw [heq_fn]
    refine Measurable.div ?_ ?_
    · refine Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.mul
        (measurable_isingVolWeight J₁ J₂ α β Γ σ) ?_
      exact hg.comp ((measurable_uncurry_spliceConfig Γ).comp
        (measurable_const.prodMk measurable_id))
    · rw [funext fun ξ ↦ isingVolPartition_def k J₁ J₂ α β Γ ξ]
      exact Finset.measurable_sum Finset.univ fun σ _ ↦ measurable_isingVolWeight J₁ J₂ α β Γ σ
  rw [integral_map hflip_meas.aemeasurable hinner_meas.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [innerFn]
  let hflip_inv : Equiv.Perm (Γ → Bool) :=
    { toFun := fun σ i ↦ !(σ i)
      invFun := fun σ i ↦ !(σ i)
      left_inv := fun σ ↦ funext fun i ↦ Bool.not_not (σ i)
      right_inv := fun σ ↦ funext fun i ↦ Bool.not_not (σ i) }
  let _ : Fintype (Γ → Bool) := Fintype.ofFinite (Γ → Bool)
  have hm_flip_sp : Measurable fun ξ' ↦ g (flipConfig (spliceConfig Γ ξ' ξ)) :=
    hg_flip.comp ((measurable_uncurry_spliceConfig Γ).comp
      (measurable_id.prodMk measurable_const))
  have hm_sp_flip : Measurable fun ξ' ↦ g (spliceConfig Γ ξ' (flipConfig ξ)) :=
    hg.comp ((measurable_uncurry_spliceConfig Γ).comp
      (measurable_id.prodMk measurable_const))
  rw [isingVolKernel_apply, isingFinVolMeasure_def, integral_map
    (measurable_of_finite _).aemeasurable hm_flip_sp.aestronglyMeasurable,
    integral_latticeGibbsMeasure
      (fun σ ↦ (isingVolWeight_pos k J₁ J₂ (-α) β Γ ξ σ).le)]
  rw [isingVolKernel_apply, isingFinVolMeasure_def, integral_map
    (measurable_of_finite _).aemeasurable hm_sp_flip.aestronglyMeasurable,
    integral_latticeGibbsMeasure
      (fun σ ↦ (isingVolWeight_pos k J₁ J₂ α β Γ (flipConfig ξ) σ).le)]
  have hw_flip : ∀ σ : Γ → Bool,
      isingVolWeight k J₁ J₂ α β Γ (flipConfig ξ) (hflip_inv σ) =
        isingVolWeight k J₁ J₂ (-α) β Γ ξ σ := by
    intro σ
    rw [isingVolWeight_def, isingVolWeight_def]
    have hext : extendOnFinset Γ (hflip_inv σ) (flipConfig ξ) =
        flipConfig (extendOnFinset Γ σ ξ) := by
      ext x
      by_cases hx : x ∈ Γ <;> simp [hx, hflip_inv]
    have hneg := condHam_flipConfig_neg_alpha J₁ J₂ (-α) Γ (extendOnFinset Γ σ ξ) ξ
    rw [neg_neg] at hneg
    rw [hext, hneg]
  have hsp_flip : ∀ σ : Γ → Bool,
      spliceConfig Γ (extendOnFinset Γ (hflip_inv σ) (fun _ ↦ true)) (flipConfig ξ) =
        flipConfig (spliceConfig Γ (extendOnFinset Γ σ (fun _ ↦ true)) ξ) := by
    intro σ
    ext x
    by_cases hx : x ∈ Γ <;> simp [hx, hflip_inv]
  congr 1
  · exact Fintype.sum_equiv hflip_inv _ _ fun σ ↦ by rw [hw_flip σ, hsp_flip σ]
  · exact Fintype.sum_equiv hflip_inv _ _ fun σ ↦ (hw_flip σ).symm

/-- **Theorem 7 (Part II, explicit Peierls threshold)** (`arXiv:2303.03045`, Sec. 5): for
$(J_1, J_2, \alpha) \in \mathrm{int}\, A_{-, 0}$ and $\beta \ge (\log 320)/\lambda_0(- \alpha)$,
there exists an infinite-volume DLR Gibbs measure $\mu$ for `isingVolKernel` satisfying
$\mu(\{\sigma : \sigma(x) = +1\}) \le 1/4$ at every site $x \in G_2$. -/
theorem theorem7_part2_of_peierls_beta {J₁ J₂ α β : ℝ}
    (hJ : (J₁, J₂, α) ∈ interior (paramRegion 2 false 0))
    (hβ : Real.log 320 / peierlsGap 2 J₁ J₂ (-α) ≤ β) :
    ∃ μ : ProbabilityMeasure (CayleyGroup 2 → Bool),
      IsVolDLRCompatible (isingVolKernel 2 J₁ J₂ α β)
          (μ : Measure (CayleyGroup 2 → Bool)) ∧
        ∀ x : CayleyGroup 2,
          (μ : Measure (CayleyGroup 2 → Bool)).real {σ | σ x = true} ≤ 1 / 4 := by
  obtain ⟨ν, hdlr, hbound⟩ := theorem7_part1_of_peierls_beta
    (interior_paramRegion_two_false_zero_neg hJ) hβ
  let μ : ProbabilityMeasure (CayleyGroup 2 → Bool) :=
    ⟨(ν : Measure (CayleyGroup 2 → Bool)).map flipConfig, inferInstance⟩
  refine ⟨μ, isVolDLRCompatible_flipConfig_of_neg_alpha J₁ J₂ α β hdlr, fun x ↦ ?_⟩
  let E : Set (CayleyGroup 2 → Bool) := {σ | σ x = true}
  have hE_meas : MeasurableSet E := by
    have heq : E = (({x} : Finset (CayleyGroup 2)) : Set (CayleyGroup 2)).pi
        (fun _ ↦ {true}) := by
      ext σ; simp [E]
    rw [heq]
    exact (isClopen_finset_pi_of_discrete {x} _).isOpen.measurableSet
  have hpre : flipConfig ⁻¹' E = {σ : CayleyGroup 2 → Bool | σ x = false} := by
    ext σ
    simp [E]
  change ((ν : Measure (CayleyGroup 2 → Bool)).map flipConfig).real E ≤ 1 / 4
  rw [Measure.real_def, Measure.map_apply measurable_flipConfig hE_meas, hpre, ← Measure.real_def]
  exact hbound x

/-- **Theorem 7** (`arXiv:2303.03045`, Sec. 5): on the Cayley tree of order $k = 2$:
I. if $(J_1, J_2, \alpha) \in \mathrm{int}\, A_{+, 0}$, then for all sufficiently large $\beta$
there exists an infinite-volume DLR Gibbs measure for model (1) (concentrated near $+1$);
II. if $(J_1, J_2, \alpha) \in \mathrm{int}\, A_{-, 0}$, then for all sufficiently large $\beta$
there exists an infinite-volume DLR Gibbs measure for model (1) (concentrated near $-1$). -/
theorem theorem7_gibbs_existence (J₁ J₂ α : ℝ) :
    ((J₁, J₂, α) ∈ interior (paramRegion 2 true 0) →
      ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
        ∃ μ : ProbabilityMeasure (CayleyGroup 2 → Bool),
          IsVolDLRCompatible (isingVolKernel 2 J₁ J₂ α β)
              (μ : Measure (CayleyGroup 2 → Bool)) ∧
            ∀ x : CayleyGroup 2,
              (μ : Measure (CayleyGroup 2 → Bool)).real {σ | σ x = false} ≤ 1 / 4) ∧
    ((J₁, J₂, α) ∈ interior (paramRegion 2 false 0) →
      ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
        ∃ μ : ProbabilityMeasure (CayleyGroup 2 → Bool),
          IsVolDLRCompatible (isingVolKernel 2 J₁ J₂ α β)
              (μ : Measure (CayleyGroup 2 → Bool)) ∧
            ∀ x : CayleyGroup 2,
              (μ : Measure (CayleyGroup 2 → Bool)).real {σ | σ x = true} ≤ 1 / 4) :=
  ⟨fun hJ ↦ ⟨Real.log 320 / peierlsGap 2 J₁ J₂ α,
      fun _ hβ ↦ theorem7_part1_of_peierls_beta hJ hβ⟩,
   fun hJ ↦ ⟨Real.log 320 / peierlsGap 2 J₁ J₂ (-α),
      fun _ hβ ↦ theorem7_part2_of_peierls_beta hJ hβ⟩⟩

/-- Concrete intended-domain witness with distinct $+1$-phase and $-1$-phase Gibbs measures
across $\mathrm{int}\,A_{+,0}$ and $\mathrm{int}\,A_{-,0}$ for Theorem 7 on $\Gamma^2$:
parameters $(-2, -1, -1) \in \mathrm{int}\, A_{+, 0}$ and $(-2, -1, 1) \in \mathrm{int}\, A_{-, 0}$
admit a positive inverse temperature $\beta > 0$ and distinct infinite-volume DLR Gibbs measures
$\mu^+$ and $\mu^-$ with $\mu^+(\{\sigma : \sigma(1) = -1\}) \le 1/4$ and
$\mu^-(\{\sigma : \sigma(1) = +1\}) \le 1/4$. -/
theorem exists_theorem7_intended_domain_witness :
    ((-2 : ℝ), -1, -1) ∈ interior (paramRegion 2 true 0) ∧
      ((-2 : ℝ), -1, 1) ∈ interior (paramRegion 2 false 0) ∧
      ∃ (β : ℝ) (_ : 0 < β) (μPlus μMinus : ProbabilityMeasure (CayleyGroup 2 → Bool)),
        IsVolDLRCompatible (isingVolKernel 2 (-2) (-1) (-1) β)
          (μPlus : Measure (CayleyGroup 2 → Bool)) ∧
        IsVolDLRCompatible (isingVolKernel 2 (-2) (-1) 1 β)
          (μMinus : Measure (CayleyGroup 2 → Bool)) ∧
        (μPlus : Measure (CayleyGroup 2 → Bool)).real {σ | σ 1 = false} ≤ 1 / 4 ∧
        (μMinus : Measure (CayleyGroup 2 → Bool)).real {σ | σ 1 = true} ≤ 1 / 4 ∧
        μPlus ≠ μMinus := by
  have hP : ((-2 : ℝ), -1, -1) ∈ interior (paramRegion 2 true 0) := by
    have hmem : ((-2 : ℝ), -1, -1) ∈ peierlsParamSet := by
      rw [mem_peierlsParamSet_iff]; norm_num
    rw [← peierlsParamSet_eq_interior_union, Set.mem_union] at hmem
    rcases hmem with h | h
    · exact h
    · have hbad := interior_subset h
      rw [paramRegion_two_false_zero] at hbad
      norm_num at hbad
  have hM : ((-2 : ℝ), -1, 1) ∈ interior (paramRegion 2 false 0) := by
    have hmem : ((-2 : ℝ), -1, 1) ∈ peierlsParamSet := by
      rw [mem_peierlsParamSet_iff]; norm_num
    rw [← peierlsParamSet_eq_interior_union, Set.mem_union] at hmem
    rcases hmem with h | h
    · have hbad := interior_subset h
      rw [paramRegion_two_true_zero] at hbad
      norm_num at hbad
    · exact h
  have hlam : 0 < peierlsGap 2 (-2) (-1) (-1) :=
    peierlsGap_pos (k := 2) (by norm_num) (by norm_num) (by norm_num)
  let β : ℝ := Real.log 320 / peierlsGap 2 (-2) (-1) (-1)
  have hβ_pos : 0 < β := div_pos (Real.log_pos (by norm_num)) hlam
  obtain ⟨μPlus, hdlrP, hbP⟩ := theorem7_part1_of_peierls_beta hP (le_rfl : β ≤ β)
  obtain ⟨μMinus, hdlrM, hbM⟩ := theorem7_part2_of_peierls_beta hM (by simpa [β] using le_rfl)
  have hne : μPlus ≠ μMinus := by
    intro heq
    have h1 := hbP 1
    have h2 := hbM 1
    rw [heq] at h1
    let Et : Set (CayleyGroup 2 → Bool) := {σ | σ 1 = true}
    let Ef : Set (CayleyGroup 2 → Bool) := {σ | σ 1 = false}
    have hEt_meas : MeasurableSet Et := by
      have h' : Et = (({1} : Finset (CayleyGroup 2)) : Set (CayleyGroup 2)).pi
          (fun _ ↦ {true}) := by ext σ; simp [Et]
      rw [h']
      exact (isClopen_finset_pi_of_discrete {1} _).isOpen.measurableSet
    have hcomp : Ef = Etᶜ := by
      ext σ
      simp [Et, Ef]
    have hsum : (μMinus : Measure (CayleyGroup 2 → Bool)).real Et +
        (μMinus : Measure (CayleyGroup 2 → Bool)).real Ef = 1 := by
      rw [hcomp, measureReal_compl hEt_meas, probReal_univ]
      ring
    linarith
  exact ⟨hP, hM, β, hβ_pos, μPlus, μMinus, hdlrP, hdlrM, hbP 1, hbM 1, hne⟩

end PeierlsProbabilityEstimateAndTheorem7

end Papers.arxiv_2303_03045
