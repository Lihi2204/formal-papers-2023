module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06069.TransferMLMC

/-!
# Filtered Multilevel Monte Carlo (F-MLMC) on Hilbert Spaces

Formalization of Section 2.4 of Briant et al. (`arXiv:2311.06069`):
pre-filtered restriction operators, post-filtered prolongation operators, composed filtered
transfers, filtered simulators, and $L^2$-membership, unbiasedness, variance decomposition, and
MSE theorems for `fmlmcEstimator` under general measurable $L^2$-preserving operators, continuous
linear operators, and matrix-induced operators on `WeightedVec`.

## Source correspondence

- `body-final.tex`, Section 2.4:
  - `filteredStepRestriction`, `filteredStepProlongation`, `filteredProlongation`,
    `filteredRestriction`, `filteredSimulator`, `fmlmcEstimator`, `fmlmcEstimator_id`.
  - `memLp_fmlmcEstimator_of_step`, `memLp_fmlmcEstimator_of_clm`,
    `integral_fmlmcEstimator_eq_of_step`, `integral_fmlmcEstimator_eq`,
    `hilbertVariance_fmlmcEstimator_eq_of_step`, `hilbertVariance_fmlmcEstimator_eq`,
    `hilbertMSE_fmlmcEstimator_unbiased_of_step`, `hilbertMSE_fmlmcEstimator_unbiased`,
    `WeightedVec.hilbertVariance_fmlmcEstimator_weightedVec_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open Finset MeasureTheory ProbabilityTheory

section FilteredMLMC

/-- Pre-filtered restriction step $\bar{R}_{m+1}^m = R_{m+1}^m \circ S^{\mathrm{pre}}_{m+1}$. -/
def filteredStepRestriction {H : ℕ → Type*} (S_pre : ∀ ℓ, H ℓ → H ℓ)
    (R_step : ∀ m, H (m + 1) → H m) (m : ℕ) : H (m + 1) → H m :=
  R_step m ∘ S_pre (m + 1)

lemma filteredStepRestriction_def {H : ℕ → Type*} (S_pre : ∀ ℓ, H ℓ → H ℓ)
    (R_step : ∀ m, H (m + 1) → H m) (m : ℕ) :
    filteredStepRestriction S_pre R_step m = R_step m ∘ S_pre (m + 1) := rfl

@[simp, grind =] lemma filteredStepRestriction_apply {H : ℕ → Type*} (S_pre : ∀ ℓ, H ℓ → H ℓ)
    (R_step : ∀ m, H (m + 1) → H m) (m : ℕ) (x : H (m + 1)) :
    filteredStepRestriction S_pre R_step m x = R_step m (S_pre (m + 1) x) := rfl

/-- Post-filtered prolongation step $\bar{P}_m^{m+1} = S^{\mathrm{post}}_{m+1} \circ P_m^{m+1}$. -/
def filteredStepProlongation {H : ℕ → Type*} (S_post : ∀ ℓ, H ℓ → H ℓ)
    (P_step : ∀ m, H m → H (m + 1)) (m : ℕ) : H m → H (m + 1) :=
  S_post (m + 1) ∘ P_step m

lemma filteredStepProlongation_def {H : ℕ → Type*} (S_post : ∀ ℓ, H ℓ → H ℓ)
    (P_step : ∀ m, H m → H (m + 1)) (m : ℕ) :
    filteredStepProlongation S_post P_step m = S_post (m + 1) ∘ P_step m := rfl

@[simp, grind =] lemma filteredStepProlongation_apply {H : ℕ → Type*} (S_post : ∀ ℓ, H ℓ → H ℓ)
    (P_step : ∀ m, H m → H (m + 1)) (m : ℕ) (x : H m) :
    filteredStepProlongation S_post P_step m x = S_post (m + 1) (P_step m x) := rfl

/-- Composed filtered prolongation $\bar{P}_\ell^{\ell'} : H_\ell \to H_{\ell'}$. -/
def filteredProlongation {H : ℕ → Type*} (S_post : ∀ ℓ, H ℓ → H ℓ)
    (P_step : ∀ m, H m → H (m + 1)) (ℓ ℓ' : ℕ) (h : ℓ ≤ ℓ') : H ℓ → H ℓ' :=
  composedProlongation (filteredStepProlongation S_post P_step) ℓ ℓ' h

/-- Composed filtered restriction $\bar{R}_{\ell'}^\ell : H_{\ell'} \to H_\ell$. -/
def filteredRestriction {H : ℕ → Type*} (S_pre : ∀ ℓ, H ℓ → H ℓ)
    (R_step : ∀ m, H (m + 1) → H m) (ℓ ℓ' : ℕ) (h : ℓ ≤ ℓ') : H ℓ' → H ℓ :=
  composedRestriction (filteredStepRestriction S_pre R_step) ℓ ℓ' h

section FilteredProps
variable {H : ℕ → Type*} (S_pre S_post : ∀ ℓ, H ℓ → H ℓ)
  (P_step : ∀ m, H m → H (m + 1)) (R_step : ∀ m, H (m + 1) → H m)

lemma filteredProlongation_def (ℓ ℓ' : ℕ) (h : ℓ ≤ ℓ') :
    filteredProlongation S_post P_step ℓ ℓ' h =
      composedProlongation (filteredStepProlongation S_post P_step) ℓ ℓ' h := rfl

@[simp, grind =] theorem filteredProlongation_self (ℓ : ℕ) (h : ℓ ≤ ℓ) (x : H ℓ) :
    filteredProlongation S_post P_step ℓ ℓ h x = x := composedProlongation_self _ ℓ h x

@[simp, grind =] theorem filteredProlongation_succ (ℓ : ℕ) (h : ℓ ≤ ℓ + 1) (x : H ℓ) :
    filteredProlongation S_post P_step ℓ (ℓ + 1) h x = S_post (ℓ + 1) (P_step ℓ x) :=
  composedProlongation_succ _ ℓ h x

theorem filteredProlongation_comp {ℓ ℓ' ℓ'' : ℕ} (h₁ : ℓ ≤ ℓ') (h₂ : ℓ' ≤ ℓ'') (x : H ℓ) :
    filteredProlongation S_post P_step ℓ' ℓ'' h₂ (filteredProlongation S_post P_step ℓ ℓ' h₁ x) =
      filteredProlongation S_post P_step ℓ ℓ'' (h₁.trans h₂) x :=
  composedProlongation_comp _ h₁ h₂ x

lemma filteredRestriction_def (ℓ ℓ' : ℕ) (h : ℓ ≤ ℓ') :
    filteredRestriction S_pre R_step ℓ ℓ' h =
      composedRestriction (filteredStepRestriction S_pre R_step) ℓ ℓ' h := rfl

@[simp, grind =] theorem filteredRestriction_self (ℓ : ℕ) (h : ℓ ≤ ℓ) (x : H ℓ) :
    filteredRestriction S_pre R_step ℓ ℓ h x = x := composedRestriction_self _ ℓ h x

@[simp, grind =] theorem filteredRestriction_succ (ℓ : ℕ) (h : ℓ ≤ ℓ + 1) (x : H (ℓ + 1)) :
    filteredRestriction S_pre R_step ℓ (ℓ + 1) h x = R_step ℓ (S_pre (ℓ + 1) x) :=
  composedRestriction_succ _ ℓ h x

theorem filteredRestriction_comp {ℓ ℓ' ℓ'' : ℕ} (h₁ : ℓ ≤ ℓ') (h₂ : ℓ' ≤ ℓ'') (x : H ℓ'') :
    filteredRestriction S_pre R_step ℓ ℓ' h₁ (filteredRestriction S_pre R_step ℓ' ℓ'' h₂ x) =
      filteredRestriction S_pre R_step ℓ ℓ'' (h₁.trans h₂) x :=
  composedRestriction_comp _ h₁ h₂ x
end FilteredProps

/-- Filtered transferred simulator $\bar{f}_\ell = \bar{P}_\ell^L \circ \tilde{f}_\ell \circ
\bar{R}_L^\ell$. -/
def filteredSimulator {H : ℕ → Type*} (S_pre S_post : ∀ ℓ, H ℓ → H ℓ)
    (P_step : ∀ m, H m → H (m + 1)) (R_step : ∀ m, H (m + 1) → H m) (L ℓ : ℕ) (hℓ : ℓ ≤ L)
    (fTilde : H ℓ → H ℓ) : H L → H L :=
  transferredSimulator (filteredStepProlongation S_post P_step)
    (filteredStepRestriction S_pre R_step) L ℓ hℓ fTilde

lemma filteredSimulator_def {H : ℕ → Type*} (S_pre S_post : ∀ ℓ, H ℓ → H ℓ)
    (P_step : ∀ m, H m → H (m + 1)) (R_step : ∀ m, H (m + 1) → H m) (L ℓ : ℕ) (hℓ : ℓ ≤ L)
    (fTilde : H ℓ → H ℓ) :
    filteredSimulator S_pre S_post P_step R_step L ℓ hℓ fTilde =
      transferredSimulator (filteredStepProlongation S_post P_step)
        (filteredStepRestriction S_pre R_step) L ℓ hℓ fTilde := rfl

@[simp, grind =] theorem filteredSimulator_top {H : ℕ → Type*} (S_pre S_post : ∀ ℓ, H ℓ → H ℓ)
    (P_step : ∀ m, H m → H (m + 1)) (R_step : ∀ m, H (m + 1) → H m) (L : ℕ) (hL : L ≤ L)
    (fTilde : H L → H L) : filteredSimulator S_pre S_post P_step R_step L L hL fTilde = fTilde :=
  transferredSimulator_top _ _ L hL fTilde

/-- Filtered MLMC estimator $\hat{\mu}^{\mathrm{F-MLMC}}_L$ in $H_L$. -/
noncomputable def fmlmcEstimator {Ω : Type*} {H : ℕ → Type*} (L : ℕ) [AddCommGroup (H L)]
    [Module ℝ (H L)] (S_pre S_post : ∀ ℓ, H ℓ → H ℓ) (P_step : ∀ m, H m → H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (M : ℕ → ℕ) (fTilde : ∀ k, H k → H k)
    (X : ℕ → ℕ → Ω → H L) : Ω → H L :=
  mlmcTransferredEstimator L (filteredStepProlongation S_post P_step)
    (filteredStepRestriction S_pre R_step) M fTilde X

lemma fmlmcEstimator_def {Ω : Type*} {H : ℕ → Type*} (L : ℕ) [AddCommGroup (H L)]
    [Module ℝ (H L)] (S_pre S_post : ∀ ℓ, H ℓ → H ℓ) (P_step : ∀ m, H m → H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (M : ℕ → ℕ) (fTilde : ∀ k, H k → H k)
    (X : ℕ → ℕ → Ω → H L) :
    fmlmcEstimator L S_pre S_post P_step R_step M fTilde X =
      mlmcTransferredEstimator L (filteredStepProlongation S_post P_step)
        (filteredStepRestriction S_pre R_step) M fTilde X := rfl

section FilteredStep

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : ℕ → Type*}
  [∀ m, NormedAddCommGroup (H m)]

/-- $L^2(\mu)$ membership of `fmlmcEstimator` under general $L^2$-preserving filters and steps. -/
theorem memLp_fmlmcEstimator_of_step {L : ℕ} [NormedSpace ℝ (H L)] {S_pre S_post : ∀ ℓ, H ℓ → H ℓ}
    {P_step : ∀ m, H m → H (m + 1)} {R_step : ∀ m, H (m + 1) → H m}
    {M : ℕ → ℕ} {fTilde : ∀ k, H k → H k} {X : ℕ → ℕ → Ω → H L}
    (hX : ∀ ℓ ≤ L, ∀ i < M ℓ, MemLp (X ℓ i) 2 μ)
    (hSpre_mem : ∀ m < L, ∀ Y : Ω → H (m + 1),
      MemLp Y 2 μ → MemLp (fun ω ↦ S_pre (m + 1) (Y ω)) 2 μ)
    (hSpost_mem : ∀ m < L, ∀ Y : Ω → H (m + 1),
      MemLp Y 2 μ → MemLp (fun ω ↦ S_post (m + 1) (Y ω)) 2 μ)
    (hP_mem : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    (hR_mem : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ) :
    MemLp (fmlmcEstimator L S_pre S_post P_step R_step M fTilde X) 2 μ :=
  memLp_mlmcTransferredEstimator_of_step hX
    (fun m hm Y hY ↦ hSpost_mem m hm _ (hP_mem m hm Y hY))
    (fun m hm Y hY ↦ hR_mem m hm _ (hSpre_mem m hm Y hY)) hf_mem

variable [∀ m, MeasurableSpace (H m)] {L : ℕ} [BorelSpace (H L)] [SecondCountableTopology (H L)]
  {M : ℕ → ℕ} {fTilde : ∀ k, H k → H k} {X_ref : Ω → H L} {X : ℕ → ℕ → Ω → H L}

/-- Unbiasedness of `fmlmcEstimator` for general measurable $L^2$-preserving filters and steps. -/
theorem integral_fmlmcEstimator_eq_of_step [NormedSpace ℝ (H L)] [IsProbabilityMeasure μ]
    {S_pre S_post : ∀ ℓ, H ℓ → H ℓ} {P_step : ∀ m, H m → H (m + 1)}
    {R_step : ∀ m, H (m + 1) → H m} (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    (hSpre_meas : ∀ m < L, Measurable (S_pre (m + 1)))
    (hSpost_meas : ∀ m < L, Measurable (S_post (m + 1)))
    (hP_meas : ∀ m < L, Measurable (P_step m)) (hR_meas : ∀ m < L, Measurable (R_step m))
    (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hSpre_mem : ∀ m < L, ∀ Y : Ω → H (m + 1),
      MemLp Y 2 μ → MemLp (fun ω ↦ S_pre (m + 1) (Y ω)) 2 μ)
    (hSpost_mem : ∀ m < L, ∀ Y : Ω → H (m + 1),
      MemLp Y 2 μ → MemLp (fun ω ↦ S_post (m + 1) (Y ω)) 2 μ)
    (hP_mem : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    (hR_mem : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    ∫ ω, fmlmcEstimator L S_pre S_post P_step R_step M fTilde X ω ∂μ =
      ∫ ω, fTilde L (X_ref ω) ∂μ :=
  integral_mlmcTransferredEstimator_eq_of_step hM
    (fun m hm ↦ (hSpost_meas m hm).comp (hP_meas m hm))
    (fun m hm ↦ (hR_meas m hm).comp (hSpre_meas m hm)) hf_meas hX_ref
    (fun m hm Y hY ↦ hSpost_mem m hm _ (hP_mem m hm Y hY))
    (fun m hm Y hY ↦ hR_mem m hm _ (hSpre_mem m hm Y hY)) hf_mem hX_id

/-- Level-wise variance decomposition of `fmlmcEstimator` for general measurable $L^2$ steps. -/
theorem hilbertVariance_fmlmcEstimator_eq_of_step [InnerProductSpace ℝ (H L)]
    [CompleteSpace (H L)] {S_pre S_post : ∀ ℓ, H ℓ → H ℓ}
    {P_step : ∀ m, H m → H (m + 1)} {R_step : ∀ m, H (m + 1) → H m} (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    (hSpre_meas : ∀ m < L, Measurable (S_pre (m + 1)))
    (hSpost_meas : ∀ m < L, Measurable (S_post (m + 1)))
    (hP_meas : ∀ m < L, Measurable (P_step m)) (hR_meas : ∀ m < L, Measurable (R_step m))
    (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hSpre_mem : ∀ m < L, ∀ Y : Ω → H (m + 1),
      MemLp Y 2 μ → MemLp (fun ω ↦ S_pre (m + 1) (Y ω)) 2 μ)
    (hSpost_mem : ∀ m < L, ∀ Y : Ω → H (m + 1),
      MemLp Y 2 μ → MemLp (fun ω ↦ S_post (m + 1) (Y ω)) 2 μ)
    (hP_mem : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    (hR_mem : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ)
    (hindep : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (X p.1 p.2) (X q.1 q.2) μ)) :
    let P_f := filteredStepProlongation S_post P_step
    let R_f := filteredStepRestriction S_pre R_step
    hilbertVariance (fmlmcEstimator L S_pre S_post P_step R_step M fTilde X) μ =
      (M 0 : ℝ)⁻¹ * hilbertVariance (fun ω ↦
        filteredSimulator S_pre S_post P_step R_step L 0 (Nat.zero_le L) (fTilde 0) (X_ref ω)) μ +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ * hilbertVariance (fun ω ↦
          transferredLevelSimulator P_f R_f L fTilde ℓ (X_ref ω) -
          transferredLevelSimulator P_f R_f L fTilde (ℓ - 1) (X_ref ω)) μ :=
  hilbertVariance_mlmcTransferredEstimator_eq_of_step hM
    (fun m hm ↦ (hSpost_meas m hm).comp (hP_meas m hm))
    (fun m hm ↦ (hR_meas m hm).comp (hSpre_meas m hm)) hf_meas hX_ref
    (fun m hm Y hY ↦ hSpost_mem m hm _ (hP_mem m hm Y hY))
    (fun m hm Y hY ↦ hR_mem m hm _ (hSpre_mem m hm Y hY)) hf_mem hX_id hindep

/-- Unbiased MSE identity for `fmlmcEstimator` with general measurable $L^2$ filters and steps. -/
theorem hilbertMSE_fmlmcEstimator_unbiased_of_step [InnerProductSpace ℝ (H L)]
    [CompleteSpace (H L)] [IsProbabilityMeasure μ] {S_pre S_post : ∀ ℓ, H ℓ → H ℓ}
    {P_step : ∀ m, H m → H (m + 1)} {R_step : ∀ m, H (m + 1) → H m} (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    (hSpre_meas : ∀ m < L, Measurable (S_pre (m + 1)))
    (hSpost_meas : ∀ m < L, Measurable (S_post (m + 1)))
    (hP_meas : ∀ m < L, Measurable (P_step m)) (hR_meas : ∀ m < L, Measurable (R_step m))
    (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hSpre_mem : ∀ m < L, ∀ Y : Ω → H (m + 1),
      MemLp Y 2 μ → MemLp (fun ω ↦ S_pre (m + 1) (Y ω)) 2 μ)
    (hSpost_mem : ∀ m < L, ∀ Y : Ω → H (m + 1),
      MemLp Y 2 μ → MemLp (fun ω ↦ S_post (m + 1) (Y ω)) 2 μ)
    (hP_mem : ∀ m < L, ∀ Y : Ω → H m, MemLp Y 2 μ → MemLp (fun ω ↦ P_step m (Y ω)) 2 μ)
    (hR_mem : ∀ m < L, ∀ Y : Ω → H (m + 1), MemLp Y 2 μ → MemLp (fun ω ↦ R_step m (Y ω)) 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    hilbertMSE (fmlmcEstimator L S_pre S_post P_step R_step M fTilde X)
        (∫ ω, fTilde L (X_ref ω) ∂μ) μ =
      hilbertVariance (fmlmcEstimator L S_pre S_post P_step R_step M fTilde X) μ :=
  hilbertMSE_mlmcTransferredEstimator_unbiased_of_step hM
    (fun m hm ↦ (hSpost_meas m hm).comp (hP_meas m hm))
    (fun m hm ↦ (hR_meas m hm).comp (hSpre_meas m hm)) hf_meas hX_ref
    (fun m hm Y hY ↦ hSpost_mem m hm _ (hP_mem m hm Y hY))
    (fun m hm Y hY ↦ hR_mem m hm _ (hSpre_mem m hm Y hY)) hf_mem hX_id

end FilteredStep

section FilteredCLM

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : ℕ → Type*}
  [∀ m, NormedAddCommGroup (H m)]

/-- $L^2(\mu)$ membership of `fmlmcEstimator` for continuous linear filters and transfer steps. -/
theorem memLp_fmlmcEstimator_of_clm [∀ m, NormedSpace ℝ (H m)]
    (S_pre S_post : ∀ ℓ, H ℓ →L[ℝ] H ℓ) (P_step : ∀ m, H m →L[ℝ] H (m + 1))
    (R_step : ∀ m, H (m + 1) →L[ℝ] H m) {L : ℕ} {M : ℕ → ℕ} {fTilde : ∀ k, H k → H k}
    {X : ℕ → ℕ → Ω → H L} (hX : ∀ ℓ ≤ L, ∀ i < M ℓ, MemLp (X ℓ i) 2 μ)
    (hf : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ) :
    MemLp (fmlmcEstimator L (fun ℓ ↦ S_pre ℓ) (fun ℓ ↦ S_post ℓ)
      (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X) 2 μ :=
  memLp_mlmcTransferredEstimator_of_clm (fun m ↦ (S_post (m + 1)).comp (P_step m))
    (fun m ↦ (R_step m).comp (S_pre (m + 1))) hX hf

variable [∀ m, MeasurableSpace (H m)] [∀ m, BorelSpace (H m)] {L : ℕ}
  [SecondCountableTopology (H L)] {M : ℕ → ℕ} {fTilde : ∀ k, H k → H k} {X_ref : Ω → H L}
  {X : ℕ → ℕ → Ω → H L}

/-- Unbiasedness of `fmlmcEstimator` for continuous linear filters and transfer steps. -/
theorem integral_fmlmcEstimator_eq [∀ m, NormedSpace ℝ (H m)] [IsProbabilityMeasure μ]
    (S_pre S_post : ∀ ℓ, H ℓ →L[ℝ] H ℓ) (P_step : ∀ m, H m →L[ℝ] H (m + 1))
    (R_step : ∀ m, H (m + 1) →L[ℝ] H m) (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    ∫ ω, fmlmcEstimator L (fun ℓ ↦ S_pre ℓ) (fun ℓ ↦ S_post ℓ)
        (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X ω ∂μ = ∫ ω, fTilde L (X_ref ω) ∂μ :=
  integral_mlmcTransferredEstimator_eq (fun m ↦ (S_post (m + 1)).comp (P_step m))
    (fun m ↦ (R_step m).comp (S_pre (m + 1))) hM hf_meas hX_ref hf_mem hX_id

/-- Variance decomposition of `fmlmcEstimator` for continuous linear filters and steps. -/
theorem hilbertVariance_fmlmcEstimator_eq [∀ m, InnerProductSpace ℝ (H m)]
    [∀ m, CompleteSpace (H m)] (S_pre S_post : ∀ ℓ, H ℓ →L[ℝ] H ℓ)
    (P_step : ∀ m, H m →L[ℝ] H (m + 1)) (R_step : ∀ m, H (m + 1) →L[ℝ] H m)
    (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ)
    (hindep : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (X p.1 p.2) (X q.1 q.2) μ)) :
    let P_f := filteredStepProlongation (fun ℓ ↦ S_post ℓ) (fun m ↦ P_step m)
    let R_f := filteredStepRestriction (fun ℓ ↦ S_pre ℓ) (fun m ↦ R_step m)
    hilbertVariance (fmlmcEstimator L (fun ℓ ↦ S_pre ℓ) (fun ℓ ↦ S_post ℓ)
      (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X) μ =
      (M 0 : ℝ)⁻¹ * hilbertVariance (fun ω ↦ transferredSimulator P_f R_f L 0 (Nat.zero_le L)
        (fTilde 0) (X_ref ω)) μ +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ * hilbertVariance (fun ω ↦
          transferredLevelSimulator P_f R_f L fTilde ℓ (X_ref ω) -
          transferredLevelSimulator P_f R_f L fTilde (ℓ - 1) (X_ref ω)) μ :=
  hilbertVariance_mlmcTransferredEstimator_eq (fun m ↦ (S_post (m + 1)).comp (P_step m))
    (fun m ↦ (R_step m).comp (S_pre (m + 1))) hM hf_meas hX_ref hf_mem hX_id hindep

/-- Unbiased MSE identity for `fmlmcEstimator` with continuous linear filters and steps. -/
theorem hilbertMSE_fmlmcEstimator_unbiased [∀ m, InnerProductSpace ℝ (H m)]
    [∀ m, CompleteSpace (H m)] [IsProbabilityMeasure μ] (S_pre S_post : ∀ ℓ, H ℓ →L[ℝ] H ℓ)
    (P_step : ∀ m, H m →L[ℝ] H (m + 1)) (R_step : ∀ m, H (m + 1) →L[ℝ] H m)
    (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → H k, MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ) :
    hilbertMSE (fmlmcEstimator L (fun ℓ ↦ S_pre ℓ) (fun ℓ ↦ S_post ℓ)
        (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X) (∫ ω, fTilde L (X_ref ω) ∂μ) μ =
      hilbertVariance (fmlmcEstimator L (fun ℓ ↦ S_pre ℓ) (fun ℓ ↦ S_post ℓ)
        (fun m ↦ P_step m) (fun m ↦ R_step m) M fTilde X) μ :=
  hilbertMSE_mlmcTransferredEstimator_unbiased (fun m ↦ (S_post (m + 1)).comp (P_step m))
    (fun m ↦ (R_step m).comp (S_pre (m + 1))) hM hf_meas hX_ref hf_mem hX_id

end FilteredCLM

/-- Matrix-induced F-MLMC variance decomposition on weighted discrete Hilbert spaces
`WeightedVec (W k)`. -/
theorem WeightedVec.hilbertVariance_fmlmcEstimator_weightedVec_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ → ℕ} {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ}
    [∀ m, Fact (W m).PosDef] (S_pre_mat S_post_mat : ∀ ℓ, Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℝ)
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) {L : ℕ} {M : ℕ → ℕ}
    {fTilde : ∀ k, WeightedVec (W k) → WeightedVec (W k)} {X_ref : Ω → WeightedVec (W L)}
    {X : ℕ → ℕ → Ω → WeightedVec (W L)} (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    (hf_meas : ∀ k ≤ L, Measurable (fTilde k)) (hX_ref : MemLp X_ref 2 μ)
    (hf_mem : ∀ k ≤ L, ∀ Y : Ω → WeightedVec (W k),
      MemLp Y 2 μ → MemLp (fun ω ↦ fTilde k (Y ω)) 2 μ)
    (hX_id : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_ref μ μ)
    (hindep : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (X p.1 p.2) (X q.1 q.2) μ)) :
    let S_pre := fun ℓ ↦ (WeightedVec.matrixCLM (W₀ := W ℓ) (W₁ := W ℓ) (S_pre_mat ℓ) :
      WeightedVec (W ℓ) → WeightedVec (W ℓ))
    let S_post := fun ℓ ↦ (WeightedVec.matrixCLM (W₀ := W ℓ) (W₁ := W ℓ) (S_post_mat ℓ) :
      WeightedVec (W ℓ) → WeightedVec (W ℓ))
    let P_s := fun m ↦ (WeightedVec.stepProlongationCLM P_mat m :
      WeightedVec (W m) → WeightedVec (W (m + 1)))
    let R_s := fun m ↦ (WeightedVec.stepRestrictionCLM R_mat m :
      WeightedVec (W (m + 1)) → WeightedVec (W m))
    let P_f := filteredStepProlongation S_post P_s
    let R_f := filteredStepRestriction S_pre R_s
    hilbertVariance (fmlmcEstimator L S_pre S_post P_s R_s M fTilde X) μ =
      (M 0 : ℝ)⁻¹ * hilbertVariance (fun ω ↦
        filteredSimulator S_pre S_post P_s R_s L 0 (Nat.zero_le L) (fTilde 0) (X_ref ω)) μ +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ * hilbertVariance (fun ω ↦
          transferredLevelSimulator P_f R_f L fTilde ℓ (X_ref ω) -
          transferredLevelSimulator P_f R_f L fTilde (ℓ - 1) (X_ref ω)) μ :=
  hilbertVariance_fmlmcEstimator_eq
    (fun ℓ ↦ WeightedVec.matrixCLM (W₀ := W ℓ) (W₁ := W ℓ) (S_pre_mat ℓ))
    (fun ℓ ↦ WeightedVec.matrixCLM (W₀ := W ℓ) (W₁ := W ℓ) (S_post_mat ℓ))
    (WeightedVec.stepProlongationCLM P_mat) (WeightedVec.stepRestrictionCLM R_mat)
    hM hf_meas hX_ref hf_mem hX_id hindep

/-- Identity filtering specializes `fmlmcEstimator` back to `mlmcTransferredEstimator`. -/
@[simp, grind =] theorem fmlmcEstimator_id {Ω : Type*} {H : ℕ → Type*} (L : ℕ)
    [AddCommGroup (H L)] [Module ℝ (H L)] (P_step : ∀ m, H m → H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (M : ℕ → ℕ) (fTilde : ∀ k, H k → H k)
    (X : ℕ → ℕ → Ω → H L) :
    fmlmcEstimator L (fun _ ↦ id) (fun _ ↦ id) P_step R_step M fTilde X =
      mlmcTransferredEstimator L P_step R_step M fTilde X := rfl

end FilteredMLMC

end Papers.arxiv_2311_06069
