module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.Model
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lipschitz Linear Program, McShane Population Bounds, Nearest-Neighbor Approximations, and
Monotonicity Counterexample

Finite-sample Lipschitz linear programs, closed-form no-interaction solutions, equivalence with the
empirical Lipschitz infimum of Ben-Michael et al., population McShane-Whitney extensions and sharp
partial identification bounds without compactness assumptions, nearest-neighbor conservative
approximations (with counterexample for the omitted Lipschitz constant), and the Lipschitz-plus-
monotonicity counterexample for Khan, Saveski, and Ugander (2023),
"Off-policy evaluation beyond overlap: partial identification through smoothness"
(`arXiv:2305.11812v1`).

## Main declarations

- `Papers.«arxiv-2305.11812».IsFeasibleLipLP`, `IsFeasibleLipBoundedLP`, `lpObj`,
  `lpPointwiseLower`, `lpPointwiseBoundedLower`, `lpPointwiseUpper`, `lpPointwiseBoundedUpper`,
  `psi2HatLip`, `psi2HatLipBounded`, `psi2HatLipUpper`, `psi2HatLipBoundedUpper`: finite-sample
  Lipschitz linear programs and closed-form envelopes.
- `Papers.«arxiv-2305.11812».psi2HatLip_le_lpObj`, `sInf_lpObj_eq_psi2HatLip`,
  `psi2HatLipBounded_le_lpObj`, `sInf_lpObj_eq_psi2HatLipBounded`,
  `benMichael_empirical_iInf_eq_psi2HatLip`: closed-form optimality for unbounded and bounded
  Lipschitz linear programs and exact equality with the empirical Lipschitz infimum.
- `Papers.«arxiv-2305.11812».mcShaneLower`, `mcShaneBoundedLower`, `mcShaneUpper`,
  `mcShaneBoundedUpper`, `psi2Inf_lipBoundedFamily_eq`, `psi2Sup_lipBoundedFamily_eq`,
  `psi2Inf_lipschitzFamily_eq`, `psi2Sup_lipschitzFamily_eq`: population McShane extensions and
  sharp partial identification bounds.
- `Papers.«arxiv-2305.11812».nnIndex`, `nnLitEst`, `nnLitEst_not_conservative`, `nnApproxConsEst`,
  `nnConsEst`, `nnApproxConsEst_le_psi2HatLip`, `nnConsEst_le_psi2HatLip`: nearest-neighbor
  approximations, literal missing-`L` counterexample, and repaired conservativeness theorems.
- `Papers.«arxiv-2305.11812».compOrder`, `IsFeasibleLipMonoLP`, `lipMono_noInteraction_fails`:
  componentwise order and three-point counterexample for Lipschitz-plus-monotonicity LPs.
- `Papers.«arxiv-2305.11812».nonvacuity_witness`: intended-domain non-vacuity witness on
  `lipschitzFamily` and `lipBoundedFamily`.

## Source correspondence

- `contents/estimator.tex`: Section 3.2 (`\label{eq:estim_lp}`, `\label{thm:mu_hat_lip}`).
- `contents/proofs.tex`: Appendix A.2 (`\label{eq:estim_lp_gen}`, `\label{thm:mu_hat_lip_gen}`,
  `\label{eq:closed_form}`, `\label{eq:manski_sup}`).
- `contents/nn.tex`: Section 4 / Appendix B (`\label{sec:nn}`, `\label{eq:app_psi2_hat}`).
- `contents/lip_mono.tex`: Appendix C / `fig:counter` (`\label{sec:counter}`).
- `contents/compare.tex`: Appendix D (`\label{sec:ben_compare}`, `\label{eq:bm_result}`).

## Formalization notes

- Section 4 (`contents/nn.tex:15`) omits the Lipschitz constant $L$ in
  $\hat{\mu}(X_{\mathrm{nn}(i)}) - d(X_i, X_{\mathrm{nn}(i)})$. We formalize both the literal
  expression `nnLitEst` (with counterexample `nnLitEst_not_conservative`) and the repaired form
  `nnConsEst` with $L$ (`nnConsEst_le_psi2HatLip`).
- Appendix C (`contents/lip_mono.tex:17`) calls the order on $\mathbb{R}^2$ "the dictionary
  order" in prose while explicitly defining the componentwise order
  $(x_1, y_1) \prec (x_2, y_2) \iff x_1 \le x_2 \land y_1 \le y_2$. We formalize `compOrder` as
  the componentwise order explicitly defined in the source.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2305_11812

public section

/-! ### Finite-sample Lipschitz linear program and closed form -/

section FiniteSampleLP

variable {𝒳 : Type*} [PseudoMetricSpace 𝒳]

/-- Feasibility predicate for the finite-sample Lipschitz linear program over `t : Fin n → ℝ`. -/
def IsFeasibleLipLP (π_b μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) (t : Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, |t i - t j| ≤ L * dist (X i) (X j)) ∧
    ∀ i : Fin n, 0 < π_b (X i) → t i = μ_hat (X i)

/-- Definitional unfolding of `IsFeasibleLipLP`. -/
theorem isFeasibleLipLP_def (π_b μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) (t : Fin n → ℝ) :
    IsFeasibleLipLP π_b μ_hat L X t = ((∀ i j : Fin n, |t i - t j| ≤ L * dist (X i) (X j)) ∧
      ∀ i : Fin n, 0 < π_b (X i) → t i = μ_hat (X i)) := by rfl

/-- Equivalence characterization for `IsFeasibleLipLP`. -/
@[simp] theorem isFeasibleLipLP_iff {π_b μ_hat : 𝒳 → ℝ} {L : ℝ} {n : ℕ} {X : Fin n → 𝒳}
    {t : Fin n → ℝ} : IsFeasibleLipLP π_b μ_hat L X t ↔
      (∀ i j : Fin n, |t i - t j| ≤ L * dist (X i) (X j)) ∧
        ∀ i : Fin n, 0 < π_b (X i) → t i = μ_hat (X i) := by rfl

/-- Feasibility predicate for the bounded finite-sample Lipschitz LP with values in `[l, u]`. -/
def IsFeasibleLipBoundedLP (π_b μ_hat : 𝒳 → ℝ) (L l u : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (t : Fin n → ℝ) : Prop := IsFeasibleLipLP π_b μ_hat L X t ∧ ∀ i : Fin n, t i ∈ Set.Icc l u

/-- Definitional unfolding of `IsFeasibleLipBoundedLP`. -/
theorem isFeasibleLipBoundedLP_def (π_b μ_hat : 𝒳 → ℝ) (L l u : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (t : Fin n → ℝ) : IsFeasibleLipBoundedLP π_b μ_hat L l u X t =
      (IsFeasibleLipLP π_b μ_hat L X t ∧ ∀ i : Fin n, t i ∈ Set.Icc l u) := by rfl

/-- Equivalence characterization for `IsFeasibleLipBoundedLP`. -/
@[simp] theorem isFeasibleLipBoundedLP_iff {π_b μ_hat : 𝒳 → ℝ} {L l u : ℝ} {n : ℕ}
    {X : Fin n → 𝒳} {t : Fin n → ℝ} : IsFeasibleLipBoundedLP π_b μ_hat L l u X t ↔
      IsFeasibleLipLP π_b μ_hat L X t ∧ ∀ i : Fin n, t i ∈ Set.Icc l u := by rfl

omit [PseudoMetricSpace 𝒳] in
/-- Linear program objective $\frac{1}{n}\sum_{i=1}^n \pi_e(X_i)t_i\mathbf{1}\{\pi_b(X_i)=0\}$. -/
noncomputable def lpObj (π_b π_e : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) (t : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * t i * noOverlapInd π_b (X i)

omit [PseudoMetricSpace 𝒳] in
/-- Definitional unfolding of `lpObj`. -/
theorem lpObj_def (π_b π_e : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) (t : Fin n → ℝ) : lpObj π_b π_e X t =
    (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) * t i * noOverlapInd π_b (X i) := by rfl

/-- Pointwise lower envelope $\sup_{j : \pi_b(X_j) > 0} (\hat{\mu}(X_j) - L d(X_i, X_j))$. -/
noncomputable def lpPointwiseLower (π_b μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (i : Fin n) : ℝ :=
  sSup ((fun j : Fin n ↦ μ_hat (X j) - L * dist (X i) (X j)) '' {j | 0 < π_b (X j)})

/-- Definitional unfolding of `lpPointwiseLower`. -/
theorem lpPointwiseLower_def (π_b μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) (i : Fin n) :
    lpPointwiseLower π_b μ_hat L X i = sSup ((fun j : Fin n ↦
      μ_hat (X j) - L * dist (X i) (X j)) '' {j | 0 < π_b (X j)}) := by rfl

/-- Bounded lower envelope $\ell \vee \sup_{j : \pi_b(X_j) > 0} (\hat{\mu}(X_j)-Ld(X_i,X_j))$. -/
noncomputable def lpPointwiseBoundedLower (π_b μ_hat : 𝒳 → ℝ) (L l : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (i : Fin n) : ℝ := max l (lpPointwiseLower π_b μ_hat L X i)

/-- Definitional unfolding of `lpPointwiseBoundedLower`. -/
theorem lpPointwiseBoundedLower_def (π_b μ_hat : 𝒳 → ℝ) (L l : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (i : Fin n) : lpPointwiseBoundedLower π_b μ_hat L l X i =
      max l (lpPointwiseLower π_b μ_hat L X i) := by rfl

/-- Pointwise upper envelope $\inf_{j : \pi_b(X_j) > 0} (\hat{\mu}(X_j) + L d(X_i, X_j))$. -/
noncomputable def lpPointwiseUpper (π_b μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (i : Fin n) : ℝ :=
  sInf ((fun j : Fin n ↦ μ_hat (X j) + L * dist (X i) (X j)) '' {j | 0 < π_b (X j)})

/-- Definitional unfolding of `lpPointwiseUpper`. -/
theorem lpPointwiseUpper_def (π_b μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) (i : Fin n) :
    lpPointwiseUpper π_b μ_hat L X i = sInf ((fun j : Fin n ↦
      μ_hat (X j) + L * dist (X i) (X j)) '' {j | 0 < π_b (X j)}) := by rfl

/-- Bounded upper envelope $u \wedge \inf_{j : \pi_b(X_j) > 0} (\hat{\mu}(X_j)+Ld(X_i,X_j))$. -/
noncomputable def lpPointwiseBoundedUpper (π_b μ_hat : 𝒳 → ℝ) (L u : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (i : Fin n) : ℝ := min u (lpPointwiseUpper π_b μ_hat L X i)

/-- Definitional unfolding of `lpPointwiseBoundedUpper`. -/
theorem lpPointwiseBoundedUpper_def (π_b μ_hat : 𝒳 → ℝ) (L u : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (i : Fin n) : lpPointwiseBoundedUpper π_b μ_hat L u X i =
      min u (lpPointwiseUpper π_b μ_hat L X i) := by rfl

/-- Closed-form lower estimator $\hat{\psi}_2^-$ for the unbounded Lipschitz LP. -/
noncomputable def psi2HatLip (π_b π_e μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) : ℝ :=
  lpObj π_b π_e X (lpPointwiseLower π_b μ_hat L X)

/-- Definitional unfolding of `psi2HatLip`. -/
theorem psi2HatLip_def (π_b π_e μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    psi2HatLip π_b π_e μ_hat L X = (n : ℝ)⁻¹ * ∑ i : Fin n,
      π_e (X i) * lpPointwiseLower π_b μ_hat L X i * noOverlapInd π_b (X i) := by rfl

/-- Closed-form lower estimator $\hat{\psi}_2^-$ for the bounded Lipschitz LP. -/
noncomputable def psi2HatLipBounded (π_b π_e μ_hat : 𝒳 → ℝ) (L l : ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    ℝ := lpObj π_b π_e X (lpPointwiseBoundedLower π_b μ_hat L l X)

/-- Definitional unfolding of `psi2HatLipBounded`. -/
theorem psi2HatLipBounded_def (π_b π_e μ_hat : 𝒳 → ℝ) (L l : ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    psi2HatLipBounded π_b π_e μ_hat L l X = (n : ℝ)⁻¹ * ∑ i : Fin n,
      π_e (X i) * lpPointwiseBoundedLower π_b μ_hat L l X i * noOverlapInd π_b (X i) := by rfl

/-- Closed-form upper estimator $\hat{\psi}_2^+$ for the unbounded Lipschitz LP. -/
noncomputable def psi2HatLipUpper (π_b π_e μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    ℝ := lpObj π_b π_e X (lpPointwiseUpper π_b μ_hat L X)

/-- Definitional unfolding of `psi2HatLipUpper`. -/
theorem psi2HatLipUpper_def (π_b π_e μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    psi2HatLipUpper π_b π_e μ_hat L X = (n : ℝ)⁻¹ * ∑ i : Fin n,
      π_e (X i) * lpPointwiseUpper π_b μ_hat L X i * noOverlapInd π_b (X i) := by rfl

/-- Closed-form upper estimator $\hat{\psi}_2^+$ for the bounded Lipschitz LP. -/
noncomputable def psi2HatLipBoundedUpper (π_b π_e μ_hat : 𝒳 → ℝ) (L u : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) : ℝ := lpObj π_b π_e X (lpPointwiseBoundedUpper π_b μ_hat L u X)

/-- Definitional unfolding of `psi2HatLipBoundedUpper`. -/
theorem psi2HatLipBoundedUpper_def (π_b π_e μ_hat : 𝒳 → ℝ) (L u : ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    psi2HatLipBoundedUpper π_b π_e μ_hat L u X = (n : ℝ)⁻¹ * ∑ i : Fin n,
      π_e (X i) * lpPointwiseBoundedUpper π_b μ_hat L u X i * noOverlapInd π_b (X i) := by rfl

omit [PseudoMetricSpace 𝒳] in
private lemma sInf_image_eq {α : Type*} {S : Set α} {f : α → ℝ} {x₀ : α}
    (hx₀ : x₀ ∈ S) (hmin : ∀ x ∈ S, f x₀ ≤ f x) : sInf (f '' S) = f x₀ :=
  le_antisymm (csInf_le ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨_, _, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx))

omit [PseudoMetricSpace 𝒳] in
private lemma sSup_image_eq {α : Type*} {S : Set α} {f : α → ℝ} {x₀ : α}
    (hx₀ : x₀ ∈ S) (hmax : ∀ x ∈ S, f x ≤ f x₀) : sSup (f '' S) = f x₀ :=
  le_antisymm (csSup_le ⟨_, _, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx))
    (le_csSup ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩ ⟨x₀, hx₀, rfl⟩)

omit [PseudoMetricSpace 𝒳] in
private lemma sInf_eq_neg_sSup_neg {α : Type*} {S : Set α} {f g : α → ℝ}
    (hfg : ∀ x, f x = -g x) : sInf (f '' S) = -sSup (g '' S) := by
  rw [Real.sInf_def]; congr 2; ext r; simp only [Set.mem_neg, Set.mem_image, hfg]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith⟩⟩

omit [PseudoMetricSpace 𝒳] in
private lemma lpObj_le_of_noOverlap {π_b π_e : 𝒳 → ℝ} {n : ℕ} {X : Fin n → 𝒳}
    (hπe : ∀ x, 0 ≤ π_e x) {t₁ t₂ : Fin n → ℝ}
    (hle : ∀ i : Fin n, π_b (X i) = 0 → t₁ i ≤ t₂ i) :
    lpObj π_b π_e X t₁ ≤ lpObj π_b π_e X t₂ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
    by_cases hz : π_b (X i) = 0
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle i hz) (hπe _))
        (noOverlapInd_nonneg _ _)
    · simp [hz]) (inv_nonneg.mpr (Nat.cast_nonneg n))

section FiniteSampleBounds

variable {π_b π_e μ_hat : 𝒳 → ℝ} {L l u : ℝ} {n : ℕ} {X : Fin n → 𝒳}

private lemma lpPointwiseUpper_eq_neg (π_b μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (i : Fin n) : lpPointwiseUpper π_b μ_hat L X i =
      -lpPointwiseLower π_b (fun y ↦ -μ_hat y) L X i :=
  sInf_eq_neg_sSup_neg fun j ↦ by dsimp; ring

private lemma lpPointwiseBoundedUpper_eq_neg (π_b μ_hat : 𝒳 → ℝ) (L u : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (i : Fin n) : lpPointwiseBoundedUpper π_b μ_hat L u X i =
      -lpPointwiseBoundedLower π_b (fun y ↦ -μ_hat y) L (-u) X i := by
  rw [lpPointwiseBoundedUpper_def, lpPointwiseBoundedLower_def, lpPointwiseUpper_eq_neg,
    ← min_neg_neg, neg_neg]

private lemma isFeasibleLipLP_neg_iff {t : Fin n → ℝ} :
    IsFeasibleLipLP π_b μ_hat L X (-t) ↔ IsFeasibleLipLP π_b (fun y ↦ -μ_hat y) L X t := by
  simp only [isFeasibleLipLP_iff, Pi.neg_apply, neg_sub_neg, abs_sub_comm, neg_eq_iff_eq_neg]

private lemma isFeasibleLipBoundedLP_neg_iff {t : Fin n → ℝ} :
    IsFeasibleLipBoundedLP π_b μ_hat L l u X (-t) ↔
      IsFeasibleLipBoundedLP π_b (fun y ↦ -μ_hat y) L (-u) (-l) X t := by
  simp only [isFeasibleLipBoundedLP_iff, isFeasibleLipLP_neg_iff, Pi.neg_apply, Set.mem_Icc]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦
    ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma satisfiesOverlapLipschitz_neg (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X) :
    SatisfiesOverlapLipschitz π_b (fun y ↦ -μ_hat y) L X :=
  satisfiesOverlapLipschitz_iff.mpr fun i j hi hj ↦ by
    rw [neg_sub_neg, abs_sub_comm]; exact satisfiesOverlapLipschitz_iff.mp hLip i j hi hj

/-- Any observed overlap index bounds `lpPointwiseLower` from below. -/
theorem le_lpPointwiseLower {i j : Fin n} (hj : 0 < π_b (X j)) :
    μ_hat (X j) - L * dist (X i) (X j) ≤ lpPointwiseLower π_b μ_hat L X i :=
  lpPointwiseLower_def π_b μ_hat L X i ▸
    le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨j, hj, rfl⟩

/-- Upper bound for `lpPointwiseLower` from a uniform upper bound on observed overlap points. -/
theorem lpPointwiseLower_le (hov : ∃ j : Fin n, 0 < π_b (X j)) {i : Fin n} {c : ℝ}
    (hc : ∀ j : Fin n, 0 < π_b (X j) → μ_hat (X j) - L * dist (X i) (X j) ≤ c) :
    lpPointwiseLower π_b μ_hat L X i ≤ c :=
  let ⟨j₀, hj₀⟩ := hov; lpPointwiseLower_def π_b μ_hat L X i ▸
    csSup_le ⟨_, ⟨j₀, hj₀, rfl⟩⟩ fun _ ⟨j, hj, h⟩ ↦ h ▸ hc j hj

/-- Attainment of `lpPointwiseLower` at an observed overlap index. -/
theorem exists_eq_lpPointwiseLower (hov : ∃ j : Fin n, 0 < π_b (X j)) (i : Fin n) :
    ∃ j : Fin n, 0 < π_b (X j) ∧
      lpPointwiseLower π_b μ_hat L X i = μ_hat (X j) - L * dist (X i) (X j) := by
  let ⟨j₀, hj₀⟩ := hov; let S := Finset.univ.filter fun j : Fin n ↦ 0 < π_b (X j)
  rcases Finset.exists_max_image S (fun j ↦ μ_hat (X j) - L * dist (X i) (X j))
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩ with ⟨j, hm, hmax⟩
  exact ⟨j, (Finset.mem_filter.mp hm).2, sSup_image_eq (Finset.mem_filter.mp hm).2
    fun k hk ↦ hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩

/-- Any observed overlap index bounds `lpPointwiseUpper` from above. -/
theorem lpPointwiseUpper_le {i j : Fin n} (hj : 0 < π_b (X j)) :
    lpPointwiseUpper π_b μ_hat L X i ≤ μ_hat (X j) + L * dist (X i) (X j) := by
  rw [lpPointwiseUpper_eq_neg]
  linarith [le_lpPointwiseLower (μ_hat := fun y ↦ -μ_hat y) (L := L) (i := i) hj]

/-- Lower bound for `lpPointwiseUpper` from a uniform lower bound on observed overlap points. -/
theorem le_lpPointwiseUpper (hov : ∃ j : Fin n, 0 < π_b (X j)) {i : Fin n} {c : ℝ}
    (hc : ∀ j : Fin n, 0 < π_b (X j) → c ≤ μ_hat (X j) + L * dist (X i) (X j)) :
    c ≤ lpPointwiseUpper π_b μ_hat L X i := by
  rw [lpPointwiseUpper_eq_neg]
  linarith [lpPointwiseLower_le (μ_hat := fun y ↦ -μ_hat y) (L := L) hov (i := i) (c := -c)
    fun j hj ↦ by linarith [hc j hj]]

/-- Attainment of `lpPointwiseUpper` at an observed overlap index. -/
theorem exists_eq_lpPointwiseUpper (hov : ∃ j : Fin n, 0 < π_b (X j)) (i : Fin n) :
    ∃ j : Fin n, 0 < π_b (X j) ∧
      lpPointwiseUpper π_b μ_hat L X i = μ_hat (X j) + L * dist (X i) (X j) :=
  let ⟨j, hj, heq⟩ := exists_eq_lpPointwiseLower (μ_hat := fun y ↦ -μ_hat y) (L := L) hov i
  ⟨j, hj, by rw [lpPointwiseUpper_eq_neg, heq]; ring⟩

private lemma lpPointwiseLower_lip (hL : 0 ≤ L) (hov : ∃ j : Fin n, 0 < π_b (X j))
    (i j : Fin n) : |lpPointwiseLower π_b μ_hat L X i - lpPointwiseLower π_b μ_hat L X j| ≤
      L * dist (X i) (X j) :=
  let hs (a b : Fin n) : lpPointwiseLower π_b μ_hat L X a - lpPointwiseLower π_b μ_hat L X b ≤
      L * dist (X a) (X b) := sub_le_iff_le_add'.mpr (lpPointwiseLower_le hov fun k hk ↦ by
    have := mul_le_mul_of_nonneg_left (dist_triangle_left (X b) (X k) (X a)) hL
    linarith [le_lpPointwiseLower (μ_hat := μ_hat) (L := L) (i := b) hk])
  abs_sub_le_iff.mpr ⟨hs i j, by rw [dist_comm]; exact hs j i⟩

private lemma lpPointwiseLower_eq_of_overlap (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X)
    {i : Fin n} (hi : 0 < π_b (X i)) : lpPointwiseLower π_b μ_hat L X i = μ_hat (X i) :=
  le_antisymm (lpPointwiseLower_le ⟨i, hi⟩ fun j hj ↦ by
    have h := (abs_sub_le_iff.mp (satisfiesOverlapLipschitz_iff.mp hLip j i hj hi)).1
    rw [dist_comm] at h; linarith)
    (by simpa using le_lpPointwiseLower (L := L) (μ_hat := μ_hat) (i := i) (j := i) hi)

/-- Feasibility of `lpPointwiseLower` for the unbounded Lipschitz linear program. -/
theorem lpPointwiseLower_isFeasible (hL : 0 ≤ L) (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X)
    (hov : ∃ j : Fin n, 0 < π_b (X j)) :
    IsFeasibleLipLP π_b μ_hat L X (lpPointwiseLower π_b μ_hat L X) :=
  ⟨lpPointwiseLower_lip hL hov, fun _ hi ↦ lpPointwiseLower_eq_of_overlap hLip hi⟩

/-- Objective value of `lpPointwiseLower` equals `psi2HatLip`. -/
theorem lpObj_lpPointwiseLower :
    lpObj π_b π_e X (lpPointwiseLower π_b μ_hat L X) = psi2HatLip π_b π_e μ_hat L X := by rfl

/-- Optimality lower bound: every feasible vector for the unbounded Lipschitz LP has objective at
least `psi2HatLip`. -/
theorem psi2HatLip_le_lpObj (hπe : ∀ x, 0 ≤ π_e x) (hov : ∃ j : Fin n, 0 < π_b (X j))
    {t : Fin n → ℝ} (ht : IsFeasibleLipLP π_b μ_hat L X t) :
    psi2HatLip π_b π_e μ_hat L X ≤ lpObj π_b π_e X t :=
  lpObj_le_of_noOverlap hπe fun i _ ↦ lpPointwiseLower_le hov fun j hj ↦ by
    have h := (abs_sub_le_iff.mp (ht.1 j i)).1; rw [ht.2 j hj, dist_comm] at h; linarith

/-- Exact `sInf` characterization for the unbounded lower Lipschitz linear program. -/
theorem sInf_lpObj_eq_psi2HatLip (hL : 0 ≤ L) (hπe : ∀ x, 0 ≤ π_e x)
    (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X) (hov : ∃ j : Fin n, 0 < π_b (X j)) :
    sInf (lpObj π_b π_e X '' {t | IsFeasibleLipLP π_b μ_hat L X t}) =
      psi2HatLip π_b π_e μ_hat L X :=
  sInf_image_eq (lpPointwiseLower_isFeasible hL hLip hov) (fun _ ↦ psi2HatLip_le_lpObj hπe hov)

/-- Feasibility of `lpPointwiseUpper` for the unbounded Lipschitz linear program. -/
theorem lpPointwiseUpper_isFeasible (hL : 0 ≤ L) (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X)
    (hov : ∃ j : Fin n, 0 < π_b (X j)) :
    IsFeasibleLipLP π_b μ_hat L X (lpPointwiseUpper π_b μ_hat L X) := by
  rw [show lpPointwiseUpper π_b μ_hat L X = -lpPointwiseLower π_b (fun y ↦ -μ_hat y) L X from
    funext (lpPointwiseUpper_eq_neg π_b μ_hat L X), isFeasibleLipLP_neg_iff]
  exact lpPointwiseLower_isFeasible hL (satisfiesOverlapLipschitz_neg hLip) hov

/-- Objective value of `lpPointwiseUpper` equals `psi2HatLipUpper`. -/
theorem lpObj_lpPointwiseUpper :
    lpObj π_b π_e X (lpPointwiseUpper π_b μ_hat L X) = psi2HatLipUpper π_b π_e μ_hat L X := by rfl

/-- Optimality upper bound: every feasible vector for the unbounded Lipschitz LP has objective at
most `psi2HatLipUpper`. -/
theorem lpObj_le_psi2HatLipUpper (hπe : ∀ x, 0 ≤ π_e x) (hov : ∃ j : Fin n, 0 < π_b (X j))
    {t : Fin n → ℝ} (ht : IsFeasibleLipLP π_b μ_hat L X t) :
    lpObj π_b π_e X t ≤ psi2HatLipUpper π_b π_e μ_hat L X :=
  lpObj_le_of_noOverlap hπe fun i _ ↦ le_lpPointwiseUpper hov fun j hj ↦ by
    have h := (abs_sub_le_iff.mp (ht.1 i j)).1; rw [ht.2 j hj] at h; linarith

/-- Exact `sSup` characterization for the unbounded upper Lipschitz linear program. -/
theorem sSup_lpObj_eq_psi2HatLipUpper (hL : 0 ≤ L) (hπe : ∀ x, 0 ≤ π_e x)
    (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X) (hov : ∃ j : Fin n, 0 < π_b (X j)) :
    sSup (lpObj π_b π_e X '' {t | IsFeasibleLipLP π_b μ_hat L X t}) =
      psi2HatLipUpper π_b π_e μ_hat L X :=
  sSup_image_eq (lpPointwiseUpper_isFeasible hL hLip hov) fun _ ↦ lpObj_le_psi2HatLipUpper hπe hov

/-- Feasibility of `lpPointwiseBoundedLower` for the bounded Lipschitz linear program. -/
theorem lpPointwiseBoundedLower_isFeasible (hL : 0 ≤ L)
    (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X) (hov : ∃ j : Fin n, 0 < π_b (X j))
    (hbdd : ∀ j : Fin n, 0 < π_b (X j) → μ_hat (X j) ∈ Set.Icc l u) :
    IsFeasibleLipBoundedLP π_b μ_hat L l u X (lpPointwiseBoundedLower π_b μ_hat L l X) :=
  let ⟨j₀, hj₀⟩ := hov
  ⟨⟨fun i j ↦ (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    (by simpa using mul_nonneg hL dist_nonneg) (lpPointwiseLower_lip hL hov i j)), fun i hi ↦ by
      rw [lpPointwiseBoundedLower_def, lpPointwiseLower_eq_of_overlap hLip hi]
      exact max_eq_right (hbdd i hi).1⟩,
    fun i ↦ ⟨le_max_left _ _, max_le ((hbdd j₀ hj₀).1.trans (hbdd j₀ hj₀).2)
      (lpPointwiseLower_le hov fun j hj ↦
        (sub_le_self _ (mul_nonneg hL dist_nonneg)).trans (hbdd j hj).2)⟩⟩

/-- Objective value of `lpPointwiseBoundedLower` equals `psi2HatLipBounded`. -/
theorem lpObj_lpPointwiseBoundedLower : lpObj π_b π_e X (lpPointwiseBoundedLower π_b μ_hat L l X) =
    psi2HatLipBounded π_b π_e μ_hat L l X := by rfl

/-- Optimality lower bound: every feasible vector for the bounded Lipschitz LP has objective at
least `psi2HatLipBounded`. -/
theorem psi2HatLipBounded_le_lpObj (hπe : ∀ x, 0 ≤ π_e x) (hov : ∃ j : Fin n, 0 < π_b (X j))
    {t : Fin n → ℝ} (ht : IsFeasibleLipBoundedLP π_b μ_hat L l u X t) :
    psi2HatLipBounded π_b π_e μ_hat L l X ≤ lpObj π_b π_e X t :=
  lpObj_le_of_noOverlap hπe fun i _ ↦ max_le (ht.2 i).1 (lpPointwiseLower_le hov fun j hj ↦ by
    have h := (abs_sub_le_iff.mp (ht.1.1 j i)).1; rw [ht.1.2 j hj, dist_comm] at h; linarith)

/-- Exact `sInf` characterization for the bounded lower Lipschitz linear program. -/
theorem sInf_lpObj_eq_psi2HatLipBounded (hL : 0 ≤ L) (hπe : ∀ x, 0 ≤ π_e x)
    (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X) (hov : ∃ j : Fin n, 0 < π_b (X j))
    (hbdd : ∀ j : Fin n, 0 < π_b (X j) → μ_hat (X j) ∈ Set.Icc l u) :
    sInf (lpObj π_b π_e X '' {t | IsFeasibleLipBoundedLP π_b μ_hat L l u X t}) =
      psi2HatLipBounded π_b π_e μ_hat L l X :=
  sInf_image_eq (lpPointwiseBoundedLower_isFeasible hL hLip hov hbdd) fun _ ↦
    psi2HatLipBounded_le_lpObj hπe hov

/-- Feasibility of `lpPointwiseBoundedUpper` for the bounded Lipschitz linear program. -/
theorem lpPointwiseBoundedUpper_isFeasible (hL : 0 ≤ L)
    (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X) (hov : ∃ j : Fin n, 0 < π_b (X j))
    (hbdd : ∀ j : Fin n, 0 < π_b (X j) → μ_hat (X j) ∈ Set.Icc l u) :
    IsFeasibleLipBoundedLP π_b μ_hat L l u X (lpPointwiseBoundedUpper π_b μ_hat L u X) := by
  rw [show lpPointwiseBoundedUpper π_b μ_hat L u X =
      -lpPointwiseBoundedLower π_b (fun y ↦ -μ_hat y) L (-u) X from
    funext (lpPointwiseBoundedUpper_eq_neg π_b μ_hat L u X), isFeasibleLipBoundedLP_neg_iff]
  exact lpPointwiseBoundedLower_isFeasible hL (satisfiesOverlapLipschitz_neg hLip) hov
    fun j hj ↦ ⟨neg_le_neg (hbdd j hj).2, neg_le_neg (hbdd j hj).1⟩

/-- Objective value of `lpPointwiseBoundedUpper` equals `psi2HatLipBoundedUpper`. -/
theorem lpObj_lpPointwiseBoundedUpper : lpObj π_b π_e X (lpPointwiseBoundedUpper π_b μ_hat L u X) =
    psi2HatLipBoundedUpper π_b π_e μ_hat L u X := by rfl

/-- Optimality upper bound: every feasible vector for the bounded Lipschitz LP has objective at
most `psi2HatLipBoundedUpper`. -/
theorem lpObj_le_psi2HatLipBoundedUpper (hπe : ∀ x, 0 ≤ π_e x) (hov : ∃ j : Fin n, 0 < π_b (X j))
    {t : Fin n → ℝ} (ht : IsFeasibleLipBoundedLP π_b μ_hat L l u X t) :
    lpObj π_b π_e X t ≤ psi2HatLipBoundedUpper π_b π_e μ_hat L u X :=
  lpObj_le_of_noOverlap hπe fun i _ ↦ le_min (ht.2 i).2 (le_lpPointwiseUpper hov fun j hj ↦ by
    have h := (abs_sub_le_iff.mp (ht.1.1 i j)).1; rw [ht.1.2 j hj] at h; linarith)

/-- Exact `sSup` characterization for the bounded upper Lipschitz linear program. -/
theorem sSup_lpObj_eq_psi2HatLipBoundedUpper (hL : 0 ≤ L) (hπe : ∀ x, 0 ≤ π_e x)
    (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X) (hov : ∃ j : Fin n, 0 < π_b (X j))
    (hbdd : ∀ j : Fin n, 0 < π_b (X j) → μ_hat (X j) ∈ Set.Icc l u) :
    sSup (lpObj π_b π_e X '' {t | IsFeasibleLipBoundedLP π_b μ_hat L l u X t}) =
      psi2HatLipBoundedUpper π_b π_e μ_hat L u X :=
  sSup_image_eq (lpPointwiseBoundedUpper_isFeasible hL hLip hov hbdd) fun _ ↦
    lpObj_le_psi2HatLipBoundedUpper hπe hov

/-- Exact equality between the empirical infimum over all `L`-Lipschitz functions agreeing with
$\hat{\mu}$ on observed overlap points (Ben-Michael et al.) and the closed-form LP value
`psi2HatLip`. -/
theorem benMichael_empirical_iInf_eq_psi2HatLip (hL : 0 ≤ L) (hπe : ∀ x, 0 ≤ π_e x)
    (hLip : SatisfiesOverlapLipschitz π_b μ_hat L X) (hov : ∃ j : Fin n, 0 < π_b (X j)) :
    ⨅ (μ : {μ : 𝒳 → ℝ // LipschitzWith L.toNNReal μ ∧
        ∀ j : Fin n, 0 < π_b (X j) → μ (X j) = μ_hat (X j)}),
        lpObj π_b π_e X (fun i ↦ μ.1 (X i)) = psi2HatLip π_b π_e μ_hat L X := by
  let μ_ext : 𝒳 → ℝ := fun x ↦
    sSup ((fun j : Fin n ↦ μ_hat (X j) - L * dist x (X j)) '' {j | 0 < π_b (X j)})
  have hμ_lip : LipschitzWith L.toNNReal μ_ext := LipschitzWith.of_le_add_mul' L fun x y ↦
    let ⟨j₀, hj₀⟩ := hov; csSup_le ⟨_, ⟨j₀, hj₀, rfl⟩⟩ fun _ ⟨j, hj, h⟩ ↦ h ▸ by
      have := mul_le_mul_of_nonneg_left (dist_triangle_left y (X j) x) hL
      linarith [(le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨j, hj, rfl⟩ : _ ≤ μ_ext y)]
  let μ_star : {μ : 𝒳 → ℝ // LipschitzWith L.toNNReal μ ∧
      ∀ j : Fin n, 0 < π_b (X j) → μ (X j) = μ_hat (X j)} :=
    ⟨μ_ext, hμ_lip, fun j hj ↦ lpPointwiseLower_eq_of_overlap hLip hj⟩
  have hlower (μ : {μ : 𝒳 → ℝ // LipschitzWith L.toNNReal μ ∧
      ∀ j : Fin n, 0 < π_b (X j) → μ (X j) = μ_hat (X j)}) :
      psi2HatLip π_b π_e μ_hat L X ≤ lpObj π_b π_e X (fun i ↦ μ.1 (X i)) :=
    psi2HatLip_le_lpObj hπe hov ⟨fun i j ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using μ.2.1.dist_le_mul (X i) (X j), μ.2.2⟩
  have : Nonempty {μ : 𝒳 → ℝ // LipschitzWith L.toNNReal μ ∧
      ∀ j : Fin n, 0 < π_b (X j) → μ (X j) = μ_hat (X j)} := ⟨μ_star⟩
  exact le_antisymm ((ciInf_le ⟨psi2HatLip π_b π_e μ_hat L X,
    by rintro _ ⟨μ, rfl⟩; exact hlower μ⟩ μ_star).trans_eq rfl) (le_ciInf hlower)

end FiniteSampleBounds

end FiniteSampleLP

/-! ### Population McShane extensions and partial identification bounds -/

section PopulationMcShane

variable {𝒳 : Type*}

section McShaneDefs

variable [PseudoMetricSpace 𝒳]

/-- Lower McShane-Whitney extension $\sup_{y : \pi_b(y) > 0} (\mu_0(y) - L d(x, y))$. -/
noncomputable def mcShaneLower (π_b μ₀ : 𝒳 → ℝ) (L : ℝ) (x : 𝒳) : ℝ :=
  sSup ((fun y ↦ μ₀ y - L * dist x y) '' overlapSet π_b)

/-- Definitional unfolding of `mcShaneLower`. -/
theorem mcShaneLower_def (π_b μ₀ : 𝒳 → ℝ) (L : ℝ) (x : 𝒳) :
    mcShaneLower π_b μ₀ L x = sSup ((fun y ↦ μ₀ y - L * dist x y) '' overlapSet π_b) := by rfl

/-- Bounded lower McShane-Whitney extension $\ell \vee \sup_{y : \pi_b(y) > 0}
(\mu_0(y) - L d(x, y))$. -/
noncomputable def mcShaneBoundedLower (π_b μ₀ : 𝒳 → ℝ) (L l : ℝ) (x : 𝒳) : ℝ :=
  max l (mcShaneLower π_b μ₀ L x)

/-- Definitional unfolding of `mcShaneBoundedLower`. -/
theorem mcShaneBoundedLower_def (π_b μ₀ : 𝒳 → ℝ) (L l : ℝ) (x : 𝒳) :
    mcShaneBoundedLower π_b μ₀ L l x = max l (mcShaneLower π_b μ₀ L x) := by rfl

/-- Upper McShane-Whitney extension $\inf_{y : \pi_b(y) > 0} (\mu_0(y) + L d(x, y))$. -/
noncomputable def mcShaneUpper (π_b μ₀ : 𝒳 → ℝ) (L : ℝ) (x : 𝒳) : ℝ :=
  sInf ((fun y ↦ μ₀ y + L * dist x y) '' overlapSet π_b)

/-- Definitional unfolding of `mcShaneUpper`. -/
theorem mcShaneUpper_def (π_b μ₀ : 𝒳 → ℝ) (L : ℝ) (x : 𝒳) :
    mcShaneUpper π_b μ₀ L x = sInf ((fun y ↦ μ₀ y + L * dist x y) '' overlapSet π_b) := by rfl

/-- Bounded upper McShane-Whitney extension $u \wedge \inf_{y : \pi_b(y) > 0}
(\mu_0(y) + L d(x, y))$. -/
noncomputable def mcShaneBoundedUpper (π_b μ₀ : 𝒳 → ℝ) (L u : ℝ) (x : 𝒳) : ℝ :=
  min u (mcShaneUpper π_b μ₀ L x)

/-- Definitional unfolding of `mcShaneBoundedUpper`. -/
theorem mcShaneBoundedUpper_def (π_b μ₀ : 𝒳 → ℝ) (L u : ℝ) (x : 𝒳) :
    mcShaneBoundedUpper π_b μ₀ L u x = min u (mcShaneUpper π_b μ₀ L x) := by rfl

end McShaneDefs

section McShaneProps

variable [PseudoMetricSpace 𝒳] {π_b μ₀ : 𝒳 → ℝ} {L l u : ℝ}

/-- Negation duality between `mcShaneUpper` and `mcShaneLower`. -/
theorem mcShaneUpper_eq_neg_mcShaneLower (π_b μ₀ : 𝒳 → ℝ) (L : ℝ) (x : 𝒳) :
    mcShaneUpper π_b μ₀ L x = -mcShaneLower π_b (fun y ↦ -μ₀ y) L x :=
  sInf_eq_neg_sSup_neg fun _ ↦ by dsimp; ring

/-- Negation duality between `mcShaneBoundedUpper` and `mcShaneBoundedLower`. -/
theorem mcShaneBoundedUpper_eq_neg_mcShaneBoundedLower (π_b μ₀ : 𝒳 → ℝ) (L u : ℝ) (x : 𝒳) :
    mcShaneBoundedUpper π_b μ₀ L u x = -mcShaneBoundedLower π_b (fun y ↦ -μ₀ y) L (-u) x := by
  rw [mcShaneBoundedUpper_def, mcShaneBoundedLower_def, mcShaneUpper_eq_neg_mcShaneLower,
    ← min_neg_neg, neg_neg]

/-- Boundedness from above for `mcShaneLower` without assuming compactness. -/
theorem bddAbove_mcShaneLower (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) (x : 𝒳) :
    BddAbove ((fun y ↦ μ₀ y - L * dist x y) '' overlapSet π_b) :=
  let ⟨y₀, hy₀⟩ := hov
  ⟨μ₀ y₀ + L * dist x y₀, fun _ ⟨y, hy, h⟩ ↦ h ▸ by
    have := (abs_sub_le_iff.mp (hLip y hy y₀ hy₀)).1
    have := mul_le_mul_of_nonneg_left (dist_triangle_left y y₀ x) hL; linarith⟩

/-- Pointwise lower bound on `mcShaneLower` from any point in `overlapSet π_b`. -/
theorem le_mcShaneLower (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    {x y : 𝒳} (hy : y ∈ overlapSet π_b) : μ₀ y - L * dist x y ≤ mcShaneLower π_b μ₀ L x :=
  le_csSup (bddAbove_mcShaneLower hov hL hLip x) ⟨y, hy, rfl⟩

/-- Upper bound for `mcShaneLower` from a uniform upper bound on `overlapSet π_b`. -/
theorem mcShaneLower_le (hov : (overlapSet π_b).Nonempty) {x : 𝒳} {c : ℝ}
    (hc : ∀ y ∈ overlapSet π_b, μ₀ y - L * dist x y ≤ c) : mcShaneLower π_b μ₀ L x ≤ c :=
  let ⟨y₀, hy₀⟩ := hov; csSup_le ⟨_, ⟨y₀, hy₀, rfl⟩⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ hc y hy

/-- `mcShaneLower` agrees with `μ₀` everywhere on `overlapSet π_b`. -/
theorem mcShaneLower_eqOn (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    Set.EqOn (mcShaneLower π_b μ₀ L) μ₀ (overlapSet π_b) := fun x hx ↦
  le_antisymm (mcShaneLower_le ⟨x, hx⟩ fun y hy ↦ by
    have h := (abs_sub_le_iff.mp (hLip y hy x hx)).1; rw [dist_comm] at h; linarith)
    (by simpa using le_mcShaneLower ⟨x, hx⟩ hL hLip (x := x) (y := x) hx)

/-- `mcShaneLower` is globally `L`-Lipschitz without assuming compactness or attainment. -/
theorem lipschitzWith_mcShaneLower (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    LipschitzWith L.toNNReal (mcShaneLower π_b μ₀ L) :=
  LipschitzWith.of_le_add_mul' L fun x₁ x₂ ↦ mcShaneLower_le hov fun y hy ↦ by
    have := mul_le_mul_of_nonneg_left (by simpa [add_comm] using dist_triangle_left x₂ y x₁) hL
    linarith [le_mcShaneLower hov hL hLip (x := x₂) hy]

/-- Measurability of `mcShaneLower`. -/
theorem measurable_mcShaneLower [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳]
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    Measurable (mcShaneLower π_b μ₀ L) :=
  (lipschitzWith_mcShaneLower hov hL hLip).continuous.measurable

/-- `mcShaneBoundedLower` agrees with `μ₀` on `overlapSet π_b` when `μ₀ ≥ l` there. -/
theorem mcShaneBoundedLower_eqOn (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    (hl : ∀ y ∈ overlapSet π_b, l ≤ μ₀ y) :
    Set.EqOn (mcShaneBoundedLower π_b μ₀ L l) μ₀ (overlapSet π_b) := fun x hx ↦ by
  rw [mcShaneBoundedLower_def, mcShaneLower_eqOn hL hLip hx]; exact max_eq_right (hl x hx)

/-- `mcShaneBoundedLower` is globally `L`-Lipschitz. -/
theorem lipschitzWith_mcShaneBoundedLower (l : ℝ) (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    LipschitzWith L.toNNReal (mcShaneBoundedLower π_b μ₀ L l) :=
  (lipschitzWith_mcShaneLower hov hL hLip).const_max l

/-- `mcShaneBoundedLower` takes values in `[l, u]` everywhere on `𝒳`. -/
theorem mcShaneBoundedLower_mem_Icc (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hlu : l ≤ u) (hu : ∀ y ∈ overlapSet π_b, μ₀ y ≤ u) (x : 𝒳) :
    mcShaneBoundedLower π_b μ₀ L l x ∈ Set.Icc l u :=
  ⟨le_max_left _ _, max_le hlu (mcShaneLower_le hov fun y hy ↦
    (sub_le_self _ (mul_nonneg hL dist_nonneg)).trans (hu y hy))⟩

/-- Measurability of `mcShaneBoundedLower`. -/
theorem measurable_mcShaneBoundedLower [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] (l : ℝ)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    Measurable (mcShaneBoundedLower π_b μ₀ L l) :=
  (lipschitzWith_mcShaneBoundedLower l hov hL hLip).continuous.measurable

private lemma lipOn_neg (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b,
    |μ₀ x - μ₀ y| ≤ L * dist x y) :
    ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |(-μ₀ x) - (-μ₀ y)| ≤ L * dist x y :=
  fun _ hx _ hy ↦ by rw [neg_sub_neg, dist_comm]; exact hLip _ hy _ hx

/-- Boundedness from below for the `sInf` defining `mcShaneUpper`. -/
theorem bddBelow_mcShaneUpper (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) (x : 𝒳) :
    BddBelow ((fun y ↦ μ₀ y + L * dist x y) '' overlapSet π_b) :=
  let ⟨M, hM⟩ := bddAbove_mcShaneLower hov hL (lipOn_neg hLip) x
  ⟨-M, fun _ ⟨y, hy, h⟩ ↦ h ▸ by linarith [hM ⟨y, hy, rfl⟩]⟩

/-- Pointwise upper bound on `mcShaneUpper` from any point in `overlapSet π_b`. -/
theorem mcShaneUpper_le (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    {x y : 𝒳} (hy : y ∈ overlapSet π_b) : mcShaneUpper π_b μ₀ L x ≤ μ₀ y + L * dist x y := by
  rw [mcShaneUpper_eq_neg_mcShaneLower]
  linarith [le_mcShaneLower hov hL (lipOn_neg hLip) (x := x) hy]

/-- Lower bound for `mcShaneUpper` from a uniform lower bound on `overlapSet π_b`. -/
theorem le_mcShaneUpper (hov : (overlapSet π_b).Nonempty) {x : 𝒳} {c : ℝ}
    (hc : ∀ y ∈ overlapSet π_b, c ≤ μ₀ y + L * dist x y) : c ≤ mcShaneUpper π_b μ₀ L x := by
  rw [mcShaneUpper_eq_neg_mcShaneLower]
  linarith [mcShaneLower_le (μ₀ := fun y ↦ -μ₀ y) (L := L) hov (x := x) (c := -c)
    fun y hy ↦ by linarith [hc y hy]]

/-- `mcShaneUpper` agrees with `μ₀` everywhere on `overlapSet π_b`. -/
theorem mcShaneUpper_eqOn (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    Set.EqOn (mcShaneUpper π_b μ₀ L) μ₀ (overlapSet π_b) := fun x hx ↦ by
  rw [mcShaneUpper_eq_neg_mcShaneLower, mcShaneLower_eqOn hL (lipOn_neg hLip) hx, neg_neg]

/-- `mcShaneUpper` is globally `L`-Lipschitz without assuming compactness or attainment. -/
theorem lipschitzWith_mcShaneUpper (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    LipschitzWith L.toNNReal (mcShaneUpper π_b μ₀ L) :=
  (show mcShaneUpper π_b μ₀ L = -mcShaneLower π_b (fun y ↦ -μ₀ y) L from
    funext (mcShaneUpper_eq_neg_mcShaneLower π_b μ₀ L)) ▸
    (lipschitzWith_mcShaneLower hov hL (lipOn_neg hLip)).neg

/-- Measurability of `mcShaneUpper`. -/
theorem measurable_mcShaneUpper [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳]
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    Measurable (mcShaneUpper π_b μ₀ L) :=
  (lipschitzWith_mcShaneUpper hov hL hLip).continuous.measurable

/-- `mcShaneBoundedUpper` agrees with `μ₀` on `overlapSet π_b` when `μ₀ ≤ u` there. -/
theorem mcShaneBoundedUpper_eqOn (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y)
    (hu : ∀ y ∈ overlapSet π_b, μ₀ y ≤ u) :
    Set.EqOn (mcShaneBoundedUpper π_b μ₀ L u) μ₀ (overlapSet π_b) := fun x hx ↦ by
  rw [mcShaneBoundedUpper_def, mcShaneUpper_eqOn hL hLip hx]; exact min_eq_right (hu x hx)

/-- `mcShaneBoundedUpper` is globally `L`-Lipschitz. -/
theorem lipschitzWith_mcShaneBoundedUpper (u : ℝ) (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    LipschitzWith L.toNNReal (mcShaneBoundedUpper π_b μ₀ L u) :=
  (lipschitzWith_mcShaneUpper hov hL hLip).const_min u

/-- `mcShaneBoundedUpper` takes values in `[l, u]` everywhere on `𝒳`. -/
theorem mcShaneBoundedUpper_mem_Icc (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hlu : l ≤ u) (hl : ∀ y ∈ overlapSet π_b, l ≤ μ₀ y) (x : 𝒳) :
    mcShaneBoundedUpper π_b μ₀ L u x ∈ Set.Icc l u :=
  ⟨le_min hlu (le_mcShaneUpper hov fun y hy ↦
    (hl y hy).trans (le_add_of_nonneg_right (mul_nonneg hL dist_nonneg))), min_le_left _ _⟩

/-- Measurability of `mcShaneBoundedUpper`. -/
theorem measurable_mcShaneBoundedUpper [MeasurableSpace 𝒳] [OpensMeasurableSpace 𝒳] (u : ℝ)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ₀ x - μ₀ y| ≤ L * dist x y) :
    Measurable (mcShaneBoundedUpper π_b μ₀ L u) :=
  (lipschitzWith_mcShaneBoundedUpper u hov hL hLip).continuous.measurable

end McShaneProps

section MeasureHelpers

variable [MeasurableSpace 𝒳]

private lemma hasCondMean_intro {P : Measure (𝒳 × ℝ)} {μ : 𝒳 → ℝ} (hm : Measurable μ)
    (hi : Integrable Prod.snd P) (hce : P[Prod.snd | covarSigma 𝒳] =ᵐ[P] fun z ↦ μ z.1) :
    HasCondMean P μ := (hasCondMean_def P μ).symm ▸ ⟨hm, hi, hce⟩

private lemma abs_le_max_abs_of_mem_Icc {x l u : ℝ} (h : x ∈ Set.Icc l u) :
    |x| ≤ max |l| |u| :=
  abs_le.mpr ⟨by linarith [neg_abs_le l, le_max_left |l| |u|, h.1],
    h.2.trans (le_trans (le_abs_self u) (le_max_right |l| |u|))⟩

private lemma condExp_mem_Icc_ae {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] {μ : 𝒳 → ℝ}
    {l u : ℝ} (hμ : HasCondMean P μ) (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc l u) :
    ∀ᵐ z ∂P, μ z.1 ∈ Set.Icc l u := by
  rcases (hasCondMean_def P μ) ▸ hμ with ⟨_, h_snd, h_ce⟩
  have hl := condExp_mono (m := covarSigma 𝒳) (integrable_const l) h_snd (hY.mono fun _ h ↦ h.1)
  have hu := condExp_mono (m := covarSigma 𝒳) h_snd (integrable_const u) (hY.mono fun _ h ↦ h.2)
  rw [condExp_const covarSigma_le l] at hl; rw [condExp_const covarSigma_le u] at hu
  filter_upwards [hl, hu, h_ce] with z hzl hzu hzeq; exact ⟨hzeq ▸ hzl, hzeq ▸ hzu⟩

private noncomputable def spliceMeasure (π_b : 𝒳 → ℝ) (P₀ : Measure (𝒳 × ℝ))
    (μ_star : 𝒳 → ℝ) : Measure (𝒳 × ℝ) :=
  P₀.restrict (overlapSet π_b ×ˢ Set.univ) +
    ((P₀.map Prod.fst).restrict (noOverlapSet π_b)).map (fun x ↦ (x, μ_star x))

private lemma isProbabilityMeasure_spliceMeasure {π_b μ_star : 𝒳 → ℝ} (P₀ : Measure (𝒳 × ℝ))
    [IsProbabilityMeasure P₀] (hπb : Measurable π_b) (hπb_nonneg : ∀ x, 0 ≤ π_b x)
    (hμ : Measurable μ_star) : IsProbabilityMeasure (spliceMeasure π_b P₀ μ_star) := ⟨by
  have hov_m := measurableSet_overlapSet hπb
  have hφ : Measurable (fun x : 𝒳 ↦ (x, μ_star x)) := measurable_id.prodMk hμ
  rw [spliceMeasure, add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    show overlapSet π_b ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' overlapSet π_b by ext z; simp,
    ← Measure.map_apply measurable_fst hov_m, ← compl_overlapSet_eq_noOverlapSet hπb_nonneg,
    measure_add_measure_compl hov_m, measure_univ]⟩

private lemma isConsistentWith_spliceMeasure {π_b μ_star : 𝒳 → ℝ} (P₀ : Measure (𝒳 × ℝ))
    (hπb : Measurable π_b) (hμ : Measurable μ_star) :
    IsConsistentWith π_b (spliceMeasure π_b P₀ μ_star) P₀ := by
  have hov_m := measurableSet_overlapSet hπb; have hno_m := measurableSet_noOverlapSet hπb
  have hφ : Measurable (fun x : 𝒳 ↦ (x, μ_star x)) := measurable_id.prodMk hμ
  have hdisj : Disjoint (overlapSet π_b) (noOverlapSet π_b) := Set.disjoint_left.mpr fun _ hx hno ↦
    (mem_overlapSet_iff.mp hx).ne' (mem_noOverlapSet_iff.mp hno)
  refine isConsistentWith_iff.mpr ⟨?_, ?_⟩
  · rw [spliceMeasure, Measure.restrict_add, Measure.restrict_restrict_of_subset Set.Subset.rfl]
    refine (congrArg (_ + ·) (Measure.restrict_eq_zero.mpr ?_)).trans (add_zero _)
    rw [Measure.map_apply hφ (hov_m.prod MeasurableSet.univ),
      Measure.restrict_apply ((hov_m.prod MeasurableSet.univ).preimage hφ),
      show (fun x ↦ (x, μ_star x)) ⁻¹' (overlapSet π_b ×ˢ Set.univ) ∩ noOverlapSet π_b = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hx, hno⟩ ↦ hdisj.le_bot ⟨hx.1, hno⟩,
      measure_empty]
  · rw [spliceMeasure, Measure.map_add _ _ measurable_fst, Measure.restrict_add,
      Measure.map_map measurable_fst hφ,
      show Prod.fst ∘ (fun x : 𝒳 ↦ (x, μ_star x)) = id from rfl,
      Measure.map_id, Measure.restrict_restrict_of_subset Set.Subset.rfl]
    refine (congrArg (· + _) (Measure.restrict_eq_zero.mpr ?_)).trans (zero_add _)
    rw [Measure.map_apply measurable_fst hno_m,
      Measure.restrict_apply (hno_m.preimage measurable_fst),
      show Prod.fst ⁻¹' noOverlapSet π_b ∩ (overlapSet π_b ×ˢ Set.univ) = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hno, hov⟩ ↦ hdisj.le_bot ⟨hov.1, hno⟩,
      measure_empty]

private lemma integrable_fst_transfer {P Q : Measure (𝒳 × ℝ)} {g : 𝒳 → ℝ} (hg : Measurable g)
    (hmap : P.map Prod.fst = Q.map Prod.fst) (hint : Integrable (fun z : 𝒳 × ℝ ↦ g z.1) Q) :
    Integrable (fun z : 𝒳 × ℝ ↦ g z.1) P :=
  (integrable_map_measure hg.stronglyMeasurable.aestronglyMeasurable
    measurable_fst.aemeasurable).mp (hmap ▸ (integrable_map_measure
      hg.stronglyMeasurable.aestronglyMeasurable measurable_fst.aemeasurable).mpr hint)

private lemma hasCondMean_spliceMeasure {π_b μ₀ μ_star : 𝒳 → ℝ} {P₀ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₀] (hπb : Measurable π_b) (hπb_nonneg : ∀ x, 0 ≤ π_b x)
    (hμ₀ : HasCondMean P₀ μ₀) (hμ_meas : Measurable μ_star)
    (heq_ov : Set.EqOn μ_star μ₀ (overlapSet π_b))
    (hint_star : Integrable (fun z : 𝒳 × ℝ ↦ μ_star z.1) P₀) :
    HasCondMean (spliceMeasure π_b P₀ μ_star) μ_star := by
  let P_star := spliceMeasure π_b P₀ μ_star
  let P₁ := P₀.restrict (overlapSet π_b ×ˢ Set.univ)
  let P₂ := ((P₀.map Prod.fst).restrict (noOverlapSet π_b)).map (fun x ↦ (x, μ_star x))
  have hprob := isProbabilityMeasure_spliceMeasure P₀ hπb hπb_nonneg hμ_meas
  have hφ : Measurable (fun x : 𝒳 ↦ (x, μ_star x)) := measurable_id.prodMk hμ_meas
  rcases (hasCondMean_def P₀ μ₀) ▸ hμ₀ with ⟨_, hμ₀_snd, hμ₀_ce⟩
  have hint_Pstar := integrable_fst_transfer hμ_meas
    ((isConsistentWith_spliceMeasure P₀ hπb hμ_meas).map_fst_eq hπb hπb_nonneg) hint_star
  have hint_snd : Integrable Prod.snd P_star := Integrable.add_measure hμ₀_snd.integrableOn
    ((integrable_map_measure measurable_snd.stronglyMeasurable.aestronglyMeasurable
      hφ.aemeasurable).mpr ((integrable_map_measure hμ_meas.stronglyMeasurable.aestronglyMeasurable
      measurable_fst.aemeasurable).mpr hint_star).integrableOn)
  have hsm_cov : StronglyMeasurable[covarSigma 𝒳] (fun z : 𝒳 × ℝ ↦ μ_star z.1) :=
    (hμ_meas.comp (covarSigma_def 𝒳 ▸ comap_measurable Prod.fst)).stronglyMeasurable
  refine hasCondMean_intro hμ_meas hint_snd (ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le
    hint_snd (fun _ _ _ ↦ hint_Pstar.integrableOn) (fun s hs _ ↦ ?_)
    hsm_cov.aestronglyMeasurable).symm
  rw [covarSigma_def] at hs; rcases hs with ⟨T, hT, rfl⟩
  have hov_m := measurableSet_overlapSet hπb
  have hT_prod : MeasurableSet (Prod.fst ⁻¹' T : Set (𝒳 × ℝ)) := hT.preimage measurable_fst
  have hsplit (f : 𝒳 × ℝ → ℝ) (hf : Integrable f P_star) : ∫ z in Prod.fst ⁻¹' T, f z ∂P_star =
      ∫ z in Prod.fst ⁻¹' T, f z ∂P₁ + ∫ z in Prod.fst ⁻¹' T, f z ∂P₂ :=
    Measure.restrict_add P₁ P₂ _ ▸ integral_add_measure
      (hf.mono_measure (Measure.le_add_right le_rfl)).integrableOn
      (hf.mono_measure (Measure.le_add_left le_rfl)).integrableOn
  rw [hsplit _ hint_Pstar, hsplit _ hint_snd]; congr 1
  · rw [show P₁.restrict (Prod.fst ⁻¹' T) = P₀.restrict ((T ∩ overlapSet π_b) ×ˢ Set.univ) from by
        dsimp [P₁]; rw [Measure.restrict_restrict hT_prod, show Prod.fst ⁻¹' T =
          T ×ˢ (Set.univ : Set ℝ) by ext z; simp, Set.prod_inter_prod, Set.univ_inter],
      integral_congr_ae (ae_restrict_of_forall_mem ((hT.inter hov_m).prod MeasurableSet.univ)
        fun z hz ↦ heq_ov hz.1.2)]
    exact (setIntegral_congr_ae ((hT.inter hov_m).prod MeasurableSet.univ)
      (hμ₀_ce.mono fun z hz _ ↦ hz)).symm.trans (setIntegral_condExp covarSigma_le hμ₀_snd
        (covarSigma_def 𝒳 ▸ ⟨T ∩ overlapSet π_b, hT.inter hov_m, by ext z; simp⟩))
  · have hμ_fst : Measurable (fun z : 𝒳 × ℝ ↦ μ_star z.1) := hμ_meas.comp measurable_fst
    dsimp only [P₂]; rw [← integral_indicator hT_prod, ← integral_indicator hT_prod,
      integral_map hφ.aemeasurable
        (hμ_fst.stronglyMeasurable.indicator hT_prod).aestronglyMeasurable,
      integral_map hφ.aemeasurable
        (measurable_snd.stronglyMeasurable.indicator hT_prod).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ T <;> simp [hx])

private lemma psi2_eq_integral_condMean {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {π_b π_e μ : 𝒳 → ℝ} (hπb : Measurable π_b) (hπe : Measurable π_e) (hμ : HasCondMean P μ)
    (hint : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * π_e z.1 * noOverlapInd π_b z.1) P) :
    psi2 P π_b π_e = ∫ z, π_e z.1 * μ z.1 * noOverlapInd π_b z.1 ∂P := by
  have hint' : Integrable (fun z : 𝒳 × ℝ ↦ z.2 * (π_e z.1 * noOverlapInd π_b z.1)) P :=
    hint.congr (Eventually.of_forall fun _ ↦ by ring)
  rw [psi2_def]
  calc ∫ z, z.2 * π_e z.1 * noOverlapInd π_b z.1 ∂P
      = ∫ z, z.2 * (π_e z.1 * noOverlapInd π_b z.1) ∂P :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    _ = ∫ z, μ z.1 * (π_e z.1 * noOverlapInd π_b z.1) ∂P :=
        hμ.integral_mul_eq (hπe.mul (measurable_noOverlapInd hπb)) hint'
    _ = ∫ z, π_e z.1 * μ z.1 * noOverlapInd π_b z.1 ∂P :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma integrable_mul_noOverlap_of_norm_le {P : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ}
    {f g : 𝒳 × ℝ → ℝ} (hπb : Measurable π_b) (hπe : Measurable π_e) (hf : Measurable f)
    (hg : Integrable g P) (hle : ∀ᵐ z ∂P, |f z * π_e z.1| ≤ g z) :
    Integrable (fun z : 𝒳 × ℝ ↦ f z * π_e z.1 * noOverlapInd π_b z.1) P :=
  hg.mono (((hf.mul (hπe.comp measurable_fst)).mul
    ((measurable_noOverlapInd hπb).comp measurable_fst)).stronglyMeasurable).aestronglyMeasurable
    (hle.mono fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul hz ((abs_of_nonneg (noOverlapInd_nonneg π_b z.1)).symm ▸
        noOverlapInd_le_one π_b z.1) (abs_nonneg _) (le_trans (abs_nonneg _) hz)).trans
        (by rw [mul_one]; exact le_abs_self _))

private lemma integrable_mul_pi_noOverlap {P : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ}
    {f : 𝒳 × ℝ → ℝ} {l u : ℝ} (hπb : Measurable π_b) (hπe : Measurable π_e) (hf : Measurable f)
    (hint_πe : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1) P) (hf_bdd : ∀ᵐ z ∂P, f z ∈ Set.Icc l u) :
    Integrable (fun z : 𝒳 × ℝ ↦ f z * π_e z.1 * noOverlapInd π_b z.1) P :=
  integrable_mul_noOverlap_of_norm_le hπb hπe hf (hint_πe.norm.const_mul (max |l| |u|))
    (hf_bdd.mono fun _ hz ↦ by rw [abs_mul, Real.norm_eq_abs]; exact
      mul_le_mul_of_nonneg_right (abs_le_max_abs_of_mem_Icc hz) (abs_nonneg _))

private lemma integrable_psi2_of_bdd_policy {P : Measure (𝒳 × ℝ)} {π_b π_e : 𝒳 → ℝ}
    {f : 𝒳 × ℝ → ℝ} {C : ℝ} (hπb : Measurable π_b) (hπe : Measurable π_e) (hf_meas : Measurable f)
    (hπe_nonneg : ∀ x, 0 ≤ π_e x) (hπe_bdd : ∀ x, π_e x ≤ C) (hf_int : Integrable f P) :
    Integrable (fun z : 𝒳 × ℝ ↦ f z * π_e z.1 * noOverlapInd π_b z.1) P :=
  integrable_mul_noOverlap_of_norm_le hπb hπe hf_meas (hf_int.norm.const_mul C)
    (Eventually.of_forall fun z ↦ by
      rw [abs_mul, mul_comm C, Real.norm_eq_abs, abs_of_nonneg (hπe_nonneg z.1)]
      exact mul_le_mul_of_nonneg_left (hπe_bdd z.1) (abs_nonneg _))

private lemma integral_pi_fst_eq {P P₀ : Measure (𝒳 × ℝ)} {π_b π_e f : 𝒳 → ℝ}
    (hπb : Measurable π_b) (hπe : Measurable π_e) (hf : Measurable f)
    (hfst : P.map Prod.fst = P₀.map Prod.fst) :
    ∫ z, π_e z.1 * f z.1 * noOverlapInd π_b z.1 ∂P₀ =
      ∫ z, π_e z.1 * f z.1 * noOverlapInd π_b z.1 ∂P := by
  have hm : Measurable (fun x ↦ π_e x * f x * noOverlapInd π_b x) :=
    (hπe.mul hf).mul (measurable_noOverlapInd hπb)
  rw [integral_comp_fst_eq hm, ← hfst, ← integral_comp_fst_eq hm]

end MeasureHelpers

section PopulationBounds

variable [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
private lemma abs_sub_le_of_lip {μ : 𝒳 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : LipschitzWith L.toNNReal μ) (x y : 𝒳) : |μ x - μ y| ≤ L * dist x y := by
  simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip.dist_le_mul x y

omit [MeasurableSpace 𝒳] in
private lemma lipOn_of_lip {μ : 𝒳 → ℝ} {L : ℝ} (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal μ)
    (π_b : 𝒳 → ℝ) : ∀ x ∈ overlapSet π_b, ∀ y ∈ overlapSet π_b, |μ x - μ y| ≤ L * dist x y :=
  fun x _ y _ ↦ abs_sub_le_of_lip hL hLip x y

omit [MeasurableSpace 𝒳] in
private lemma mcShaneLower_le_lip {π_b μ₀ μ_P : 𝒳 → ℝ} {L : ℝ}
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal μ_P)
    (hov_eq : Set.EqOn μ_P μ₀ (overlapSet π_b)) (x : 𝒳) :
    mcShaneLower π_b μ₀ L x ≤ μ_P x :=
  mcShaneLower_le hov fun y hy ↦ by
    have := (abs_sub_le_iff.mp (abs_sub_le_of_lip hL hLip y x)).1
    rw [hov_eq hy, dist_comm] at this; linarith

omit [MeasurableSpace 𝒳] in
private lemma le_mcShaneUpper_lip {π_b μ₀ μ_P : 𝒳 → ℝ} {L : ℝ}
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L) (hLip : LipschitzWith L.toNNReal μ_P)
    (hov_eq : Set.EqOn μ_P μ₀ (overlapSet π_b)) (x : 𝒳) :
    μ_P x ≤ mcShaneUpper π_b μ₀ L x :=
  le_mcShaneUpper hov fun y hy ↦ by
    have := (abs_sub_le_iff.mp (abs_sub_le_of_lip hL hLip x y)).1; rw [hov_eq hy] at this; linarith

/-- Under `SatisfiesOverlapDensity`, a continuous conditional mean of a bounded-outcome
distribution takes values in `[l, u]` at every point of `overlapSet π_b`. -/
theorem eqOn_Icc_overlap_of_boundedFamily [BorelSpace 𝒳] {π_b μ₀ : 𝒳 → ℝ}
    {P₀ : Measure (𝒳 × ℝ)} {l u : ℝ} [IsProbabilityMeasure P₀] (hπb : Measurable π_b)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b) (hμ₀ : HasCondMean P₀ μ₀)
    (hcont : ContinuousOn μ₀ (overlapSet π_b)) (hY : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u) :
    ∀ x ∈ overlapSet π_b, μ₀ x ∈ Set.Icc l u := by
  let ⟨z₀, hz₀⟩ := hY.exists
  rcases (hasCondMean_def P₀ μ₀) ▸ hμ₀ with ⟨hμ₀_meas, hμ₀_snd, hμ₀_ce⟩
  have heq := eqOn_overlap_of_isConsistentWith hπb (isConsistentWith_refl π_b P₀) hdens hμ₀
    (hasCondMean_intro (measurable_const.max (measurable_const.min hμ₀_meas)) hμ₀_snd
      (hμ₀_ce.trans ((condExp_mem_Icc_ae hμ₀ hY).mono fun z hz ↦ by
        dsimp only; rw [min_eq_right hz.2, max_eq_right hz.1])))
    hcont (continuousOn_const.sup (continuousOn_const.inf hcont))
  intro x hx; rw [heq hx]; exact ⟨le_max_left _ _, max_le (hz₀.1.trans hz₀.2) (min_le_left _ _)⟩

private lemma splice_bounded_witness {π_b π_e μ₀ μ_star : 𝒳 → ℝ} {P₀ : Measure (𝒳 × ℝ)}
    {L l u : ℝ} [IsProbabilityMeasure P₀] (hμ₀ : HasCondMean P₀ μ₀)
    (hY₀ : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u) (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπb_nonneg : ∀ x, 0 ≤ π_b x) (hint_πe : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1) P₀)
    (hstar_meas : Measurable μ_star) (hstar_lip : LipschitzWith L.toNNReal μ_star)
    (hstar_ov : Set.EqOn μ_star μ₀ (overlapSet π_b)) (hstar_Icc : ∀ x, μ_star x ∈ Set.Icc l u) :
    spliceMeasure π_b P₀ μ_star ∈ lipBoundedFamily π_b P₀ L l u ∧
      psi2 (spliceMeasure π_b P₀ μ_star) π_b π_e =
        ∫ z, π_e z.1 * μ_star z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  have hint_star : Integrable (fun z : 𝒳 × ℝ ↦ μ_star z.1) P₀ :=
    (integrable_const (max |l| |u|)).mono
      ((hstar_meas.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_trans (abs_nonneg l) (le_max_left _ _))]
        exact abs_le_max_abs_of_mem_Icc (hstar_Icc z.1))
  have hprob := isProbabilityMeasure_spliceMeasure P₀ hπb hπb_nonneg hstar_meas
  have hcons := isConsistentWith_spliceMeasure P₀ hπb hstar_meas
  have hcm := hasCondMean_spliceMeasure hπb hπb_nonneg hμ₀ hstar_meas hstar_ov hint_star
  have hbdd : ∀ᵐ z ∂spliceMeasure π_b P₀ μ_star, z.2 ∈ Set.Icc l u := ae_add_measure_iff.mpr
    ⟨ae_restrict_of_ae hY₀, (ae_map_iff (measurable_id.prodMk hstar_meas).aemeasurable
      (measurableSet_Icc.preimage measurable_snd)).mpr (Eventually.of_forall hstar_Icc)⟩
  refine ⟨mem_lipBoundedFamily_iff.mpr ⟨mem_lipschitzFamily_iff.mpr
    ⟨hprob, hcons, ⟨μ_star, hstar_lip, hcm⟩⟩, mem_boundedFamily_iff.mpr ⟨hprob, hcons, hbdd⟩⟩, ?_⟩
  rw [psi2_eq_integral_condMean hπb hπe hcm (integrable_mul_pi_noOverlap hπb hπe measurable_snd
    (integrable_fst_transfer hπe (hcons.map_fst_eq hπb hπb_nonneg) hint_πe) hbdd)]
  exact (integral_pi_fst_eq hπb hπe hstar_meas (hcons.map_fst_eq hπb hπb_nonneg)).symm

private lemma lipBounded_eval_mono [BorelSpace 𝒳] {π_b π_e μ₀ μ_star : 𝒳 → ℝ}
    {P₀ P : Measure (𝒳 × ℝ)} {L l u : ℝ} [IsProbabilityMeasure P₀]
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hπb : Measurable π_b) (hπe : Measurable π_e) (hπb_nonneg : ∀ x, 0 ≤ π_b x)
    (hπe_nonneg : ∀ x, 0 ≤ π_e x) (hint_πe : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1) P₀)
    (hstar_meas : Measurable μ_star) (hstar_Icc : ∀ x, μ_star x ∈ Set.Icc l u)
    (hP : P ∈ lipBoundedFamily π_b P₀ L l u) :
    (∀ _ : ∀ μ_P : 𝒳 → ℝ, LipschitzWith L.toNNReal μ_P →
        Set.EqOn μ_P μ₀ (overlapSet π_b) → ∀ x, μ_P x ∈ Set.Icc l u → μ_star x ≤ μ_P x,
      ∫ z, π_e z.1 * μ_star z.1 * noOverlapInd π_b z.1 ∂P₀ ≤ psi2 P π_b π_e) ∧
    (∀ _ : ∀ μ_P : 𝒳 → ℝ, LipschitzWith L.toNNReal μ_P →
        Set.EqOn μ_P μ₀ (overlapSet π_b) → ∀ x, μ_P x ∈ Set.Icc l u → μ_P x ≤ μ_star x,
      psi2 P π_b π_e ≤ ∫ z, π_e z.1 * μ_star z.1 * noOverlapInd π_b z.1 ∂P₀) := by
  rcases mem_lipBoundedFamily_iff.mp hP with ⟨hP_lip, hP_bdd_fam⟩
  rcases mem_lipschitzFamily_iff.mp hP_lip with ⟨_, hP_cons, μ_P, hμP_lip, hμP_cm⟩
  rcases mem_boundedFamily_iff.mp hP_bdd_fam with ⟨_, _, hP_bdd⟩
  have hfst := hP_cons.map_fst_eq hπb hπb_nonneg
  have hint_πe_P := integrable_fst_transfer hπe hfst hint_πe
  have hμP_Icc := condExp_mem_Icc_ae hμP_cm hP_bdd
  have hov_eq := eqOn_overlap_of_isConsistentWith hπb hP_cons hdens hμP_cm hμ₀
    hμP_lip.continuous.continuousOn hLip₀.continuous.continuousOn
  have hI {f : 𝒳 → ℝ} (hf : Measurable f) (hb : ∀ᵐ z ∂P, f z.1 ∈ Set.Icc l u) :
      Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * f z.1 * noOverlapInd π_b z.1) P :=
    (integrable_mul_pi_noOverlap hπb hπe (hf.comp measurable_fst) hint_πe_P hb).congr
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply]; ring)
  have hint_s := hI hstar_meas (Eventually.of_forall fun z ↦ hstar_Icc z.1)
  have hint_μP := hI ((hasCondMean_def P μ_P) ▸ hμP_cm).1 hμP_Icc
  rw [psi2_eq_integral_condMean hπb hπe hμP_cm
      (integrable_mul_pi_noOverlap hπb hπe measurable_snd hint_πe_P hP_bdd),
    integral_pi_fst_eq hπb hπe hstar_meas hfst]
  refine ⟨fun hcmp ↦ integral_mono_ae hint_s hint_μP (hμP_Icc.mono fun z hz ↦ ?_),
    fun hcmp ↦ integral_mono_ae hint_μP hint_s (hμP_Icc.mono fun z hz ↦ ?_)⟩ <;>
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hcmp μ_P hμP_lip hov_eq z.1 hz) (hπe_nonneg z.1)) (noOverlapInd_nonneg π_b z.1)

/-- Sharp population lower bound for `lipBoundedFamily` without compactness assumptions. -/
theorem psi2Inf_lipBoundedFamily_eq [BorelSpace 𝒳] {π_b π_e μ₀ : 𝒳 → ℝ}
    {P₀ : Measure (𝒳 × ℝ)} {L l u : ℝ} [IsProbabilityMeasure P₀]
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hY₀ : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L) (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπb_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint_πe : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1) P₀) :
    psi2Inf (lipBoundedFamily π_b P₀ L l u) π_b π_e =
      ∫ z, π_e z.1 * mcShaneBoundedLower π_b μ₀ L l z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  have hIcc := eqOn_Icc_overlap_of_boundedFamily hπb hdens hμ₀ hLip₀.continuous.continuousOn hY₀
  let ⟨y₀, hy₀⟩ := hov; have hLipOn₀ := lipOn_of_lip hL hLip₀ π_b
  have hsm := measurable_mcShaneBoundedLower l hov hL hLipOn₀
  have hsI := mcShaneBoundedLower_mem_Icc hov hL
    ((hIcc y₀ hy₀).1.trans (hIcc y₀ hy₀).2) fun y hy ↦ (hIcc y hy).2
  rcases splice_bounded_witness hμ₀ hY₀ hπb hπe hπb_nonneg hint_πe hsm
    (lipschitzWith_mcShaneBoundedLower l hov hL hLipOn₀)
    (mcShaneBoundedLower_eqOn hL hLipOn₀ fun y hy ↦ (hIcc y hy).1) hsI with ⟨hmem, hpsi⟩
  rw [psi2Inf_def, ← hpsi]; refine sInf_image_eq hmem fun P hP ↦ ?_; rw [hpsi]
  exact (lipBounded_eval_mono hLip₀ hμ₀ hdens hπb hπe hπb_nonneg hπe_nonneg hint_πe
    hsm hsI hP).1 fun _ hμP_lip hov_eq x hx ↦
      max_le hx.1 (mcShaneLower_le_lip hov hL hμP_lip hov_eq x)

/-- Sharp population upper bound for `lipBoundedFamily` without compactness assumptions. -/
theorem psi2Sup_lipBoundedFamily_eq [BorelSpace 𝒳] {π_b π_e μ₀ : 𝒳 → ℝ}
    {P₀ : Measure (𝒳 × ℝ)} {L l u : ℝ} [IsProbabilityMeasure P₀]
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hY₀ : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc l u)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L) (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπb_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hint_πe : Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1) P₀) :
    psi2Sup (lipBoundedFamily π_b P₀ L l u) π_b π_e =
      ∫ z, π_e z.1 * mcShaneBoundedUpper π_b μ₀ L u z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  have hIcc := eqOn_Icc_overlap_of_boundedFamily hπb hdens hμ₀ hLip₀.continuous.continuousOn hY₀
  let ⟨y₀, hy₀⟩ := hov; have hLipOn₀ := lipOn_of_lip hL hLip₀ π_b
  have hsm := measurable_mcShaneBoundedUpper u hov hL hLipOn₀
  have hsI := mcShaneBoundedUpper_mem_Icc hov hL
    ((hIcc y₀ hy₀).1.trans (hIcc y₀ hy₀).2) fun y hy ↦ (hIcc y hy).1
  rcases splice_bounded_witness hμ₀ hY₀ hπb hπe hπb_nonneg hint_πe hsm
    (lipschitzWith_mcShaneBoundedUpper u hov hL hLipOn₀)
    (mcShaneBoundedUpper_eqOn hL hLipOn₀ fun y hy ↦ (hIcc y hy).2) hsI with ⟨hmem, hpsi⟩
  rw [psi2Sup_def, ← hpsi]; refine sSup_image_eq hmem fun P hP ↦ ?_; rw [hpsi]
  exact (lipBounded_eval_mono hLip₀ hμ₀ hdens hπb hπe hπb_nonneg hπe_nonneg hint_πe
    hsm hsI hP).2 fun _ hμP_lip hov_eq x hx ↦
      le_min hx.2 (le_mcShaneUpper_lip hov hL hμP_lip hov_eq x)

private lemma integrable_of_lip_growth {μ_star : 𝒳 → ℝ}
    {P₀ : Measure (𝒳 × ℝ)} {L : ℝ} [IsProbabilityMeasure P₀] (hL : 0 ≤ L)
    (hLip_star : LipschitzWith L.toNNReal μ_star) (hstar_meas : Measurable μ_star) (y₀ : 𝒳)
    (hdist : ∃ y₁ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₁) P₀) :
    Integrable (fun z : 𝒳 × ℝ ↦ μ_star z.1) P₀ := by
  let ⟨y₁, hy₁⟩ := hdist
  refine ((integrable_const (|μ_star y₀| + L * dist y₁ y₀)).add (hy₁.const_mul L)).mono
    ((hstar_meas.comp measurable_fst).stronglyMeasurable).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  have h1 := abs_sub_le_of_lip hL hLip_star z.1 y₀
  have h2 := mul_le_mul_of_nonneg_left (dist_triangle z.1 y₁ y₀) hL
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg hL dist_nonneg)) (mul_nonneg hL dist_nonneg))]
  linarith [(abs_sub_abs_le_abs_sub (μ_star z.1) (μ_star y₀)).trans h1]

private lemma splice_lipschitz_witness {π_b π_e μ₀ μ_star : 𝒳 → ℝ} {P₀ : Measure (𝒳 × ℝ)}
    {L C : ℝ} [IsProbabilityMeasure P₀] (hμ₀ : HasCondMean P₀ μ₀) (hπb : Measurable π_b)
    (hπe : Measurable π_e) (hπb_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hC_bdd : ∀ x, π_e x ≤ C) (hstar_meas : Measurable μ_star)
    (hstar_lip : LipschitzWith L.toNNReal μ_star) (hstar_ov : Set.EqOn μ_star μ₀ (overlapSet π_b))
    (hint_star : Integrable (fun z : 𝒳 × ℝ ↦ μ_star z.1) P₀) :
    spliceMeasure π_b P₀ μ_star ∈ lipschitzFamily π_b P₀ L ∧
      psi2 (spliceMeasure π_b P₀ μ_star) π_b π_e =
        ∫ z, π_e z.1 * μ_star z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  have hprob := isProbabilityMeasure_spliceMeasure P₀ hπb hπb_nonneg hstar_meas
  have hcons := isConsistentWith_spliceMeasure P₀ hπb hstar_meas
  have hcm := hasCondMean_spliceMeasure hπb hπb_nonneg hμ₀ hstar_meas hstar_ov hint_star
  refine ⟨mem_lipschitzFamily_iff.mpr ⟨hprob, hcons, ⟨μ_star, hstar_lip, hcm⟩⟩, ?_⟩
  rw [psi2_eq_integral_condMean hπb hπe hcm (integrable_psi2_of_bdd_policy hπb hπe measurable_snd
    hπe_nonneg hC_bdd ((hasCondMean_def _ μ_star ▸ hcm).2.1))]
  exact (integral_pi_fst_eq hπb hπe hstar_meas (hcons.map_fst_eq hπb hπb_nonneg)).symm

private lemma lipschitz_eval_mono [BorelSpace 𝒳] {π_b π_e μ₀ μ_star : 𝒳 → ℝ}
    {P₀ P : Measure (𝒳 × ℝ)} {L C : ℝ} [IsProbabilityMeasure P₀]
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hπb : Measurable π_b) (hπe : Measurable π_e) (hπb_nonneg : ∀ x, 0 ≤ π_b x)
    (hπe_nonneg : ∀ x, 0 ≤ π_e x) (hC_bdd : ∀ x, π_e x ≤ C) (hstar_meas : Measurable μ_star)
    (hint_star : Integrable (fun z : 𝒳 × ℝ ↦ μ_star z.1) P₀)
    (hP : P ∈ lipschitzFamily π_b P₀ L) :
    (∀ _ : ∀ μ_P : 𝒳 → ℝ, LipschitzWith L.toNNReal μ_P →
        Set.EqOn μ_P μ₀ (overlapSet π_b) → ∀ x, μ_star x ≤ μ_P x,
      ∫ z, π_e z.1 * μ_star z.1 * noOverlapInd π_b z.1 ∂P₀ ≤ psi2 P π_b π_e) ∧
    (∀ _ : ∀ μ_P : 𝒳 → ℝ, LipschitzWith L.toNNReal μ_P →
        Set.EqOn μ_P μ₀ (overlapSet π_b) → ∀ x, μ_P x ≤ μ_star x,
      psi2 P π_b π_e ≤ ∫ z, π_e z.1 * μ_star z.1 * noOverlapInd π_b z.1 ∂P₀) := by
  rcases mem_lipschitzFamily_iff.mp hP with ⟨_, hP_cons, μ_P, hμP_lip, hμP_cm⟩
  rcases (hasCondMean_def P μ_P) ▸ hμP_cm with ⟨hμP_meas, hμP_snd, hμP_ce⟩
  have hfst := hP_cons.map_fst_eq hπb hπb_nonneg
  have hov_eq := eqOn_overlap_of_isConsistentWith hπb hP_cons hdens hμP_cm hμ₀
    hμP_lip.continuous.continuousOn hLip₀.continuous.continuousOn
  have hI {μ : 𝒳 → ℝ} (hm : Measurable μ) (hi : Integrable (fun z : 𝒳 × ℝ ↦ μ z.1) P) :
      Integrable (fun z : 𝒳 × ℝ ↦ π_e z.1 * μ z.1 * noOverlapInd π_b z.1) P :=
    (integrable_psi2_of_bdd_policy hπb hπe (hm.comp measurable_fst) hπe_nonneg hC_bdd hi).congr
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply]; ring)
  have hint_sP := hI hstar_meas (integrable_fst_transfer hstar_meas hfst hint_star)
  have hint_μP := hI hμP_meas (integrable_condExp.congr hμP_ce)
  rw [psi2_eq_integral_condMean hπb hπe hμP_cm
      (integrable_psi2_of_bdd_policy hπb hπe measurable_snd hπe_nonneg hC_bdd hμP_snd),
    integral_pi_fst_eq hπb hπe hstar_meas hfst]
  refine ⟨fun hcmp ↦ integral_mono_ae hint_sP hint_μP (Eventually.of_forall fun z ↦ ?_),
    fun hcmp ↦ integral_mono_ae hint_μP hint_sP (Eventually.of_forall fun z ↦ ?_)⟩ <;>
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hcmp μ_P hμP_lip hov_eq z.1) (hπe_nonneg z.1)) (noOverlapInd_nonneg π_b z.1)

/-- Sharp population lower bound for `lipschitzFamily` without compactness assumptions. -/
theorem psi2Inf_lipschitzFamily_eq [BorelSpace 𝒳] {π_b π_e μ₀ : 𝒳 → ℝ}
    {P₀ : Measure (𝒳 × ℝ)} {L : ℝ} [IsProbabilityMeasure P₀]
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L) (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπb_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hdist : ∃ y₀ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₀) P₀) :
    psi2Inf (lipschitzFamily π_b P₀ L) π_b π_e =
      ∫ z, π_e z.1 * mcShaneLower π_b μ₀ L z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  let ⟨C, hC_bdd⟩ := hπe_bdd; let ⟨y₀, _⟩ := hov; have hLipOn₀ := lipOn_of_lip hL hLip₀ π_b
  have hsm := measurable_mcShaneLower hov hL hLipOn₀
  have hsl := lipschitzWith_mcShaneLower hov hL hLipOn₀
  have hint_s := integrable_of_lip_growth hL hsl hsm y₀ hdist
  rcases splice_lipschitz_witness hμ₀ hπb hπe hπb_nonneg hπe_nonneg hC_bdd hsm hsl
    (mcShaneLower_eqOn hL hLipOn₀) hint_s with ⟨hmem, hpsi⟩
  rw [psi2Inf_def, ← hpsi]; refine sInf_image_eq hmem fun P hP ↦ ?_; rw [hpsi]
  exact (lipschitz_eval_mono hLip₀ hμ₀ hdens hπb hπe hπb_nonneg hπe_nonneg hC_bdd hsm hint_s hP).1
    (fun _ ↦ mcShaneLower_le_lip hov hL)

/-- Sharp population upper bound for `lipschitzFamily` without compactness assumptions. -/
theorem psi2Sup_lipschitzFamily_eq [BorelSpace 𝒳] {π_b π_e μ₀ : 𝒳 → ℝ}
    {P₀ : Measure (𝒳 × ℝ)} {L : ℝ} [IsProbabilityMeasure P₀]
    (hLip₀ : LipschitzWith L.toNNReal μ₀) (hμ₀ : HasCondMean P₀ μ₀)
    (hdens : SatisfiesOverlapDensity (P₀.map Prod.fst) π_b)
    (hov : (overlapSet π_b).Nonempty) (hL : 0 ≤ L) (hπb : Measurable π_b) (hπe : Measurable π_e)
    (hπb_nonneg : ∀ x, 0 ≤ π_b x) (hπe_nonneg : ∀ x, 0 ≤ π_e x)
    (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C)
    (hdist : ∃ y₀ : 𝒳, Integrable (fun z : 𝒳 × ℝ ↦ dist z.1 y₀) P₀) :
    psi2Sup (lipschitzFamily π_b P₀ L) π_b π_e =
      ∫ z, π_e z.1 * mcShaneUpper π_b μ₀ L z.1 * noOverlapInd π_b z.1 ∂P₀ := by
  let ⟨C, hC_bdd⟩ := hπe_bdd; let ⟨y₀, _⟩ := hov; have hLipOn₀ := lipOn_of_lip hL hLip₀ π_b
  have hsm := measurable_mcShaneUpper hov hL hLipOn₀
  have hsl := lipschitzWith_mcShaneUpper hov hL hLipOn₀
  have hint_s := integrable_of_lip_growth hL hsl hsm y₀ hdist
  rcases splice_lipschitz_witness hμ₀ hπb hπe hπb_nonneg hπe_nonneg hC_bdd hsm hsl
    (mcShaneUpper_eqOn hL hLipOn₀) hint_s with ⟨hmem, hpsi⟩
  rw [psi2Sup_def, ← hpsi]; refine sSup_image_eq hmem fun P hP ↦ ?_; rw [hpsi]
  exact (lipschitz_eval_mono hLip₀ hμ₀ hdens hπb hπe hπb_nonneg hπe_nonneg hC_bdd hsm hint_s hP).2
    (fun _ ↦ le_mcShaneUpper_lip hov hL)

end PopulationBounds

end PopulationMcShane

/-! ### Nearest-neighbor conservative approximations and omitted-`L` counterexample -/

section NearestNeighbor

variable {𝒳 : Type*} [PseudoMetricSpace 𝒳]

/-- Nearest observed overlap neighbor $\arg\min_{j : \pi_b(X_j) > 0} d(X_i, X_j)$, returning `i`
when no observed point lies in the overlap region. -/
noncomputable def nnIndex (π_b : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) (i : Fin n) : Fin n := by
  classical
  let S := Finset.univ.filter fun j : Fin n ↦ 0 < π_b (X j)
  exact if hS : S.Nonempty then
    (Finset.exists_min_image S (fun j ↦ dist (X i) (X j)) hS).choose else i

/-- When at least one sample point lies in the overlap region, `nnIndex` selects an overlap
index. -/
theorem nnIndex_mem_overlap {π_b : 𝒳 → ℝ} {n : ℕ} {X : Fin n → 𝒳} (hov : ∃ j, 0 < π_b (X j))
    (i : Fin n) : 0 < π_b (X (nnIndex π_b X i)) := by
  classical
  let ⟨j₀, hj₀⟩ := hov; let S := Finset.univ.filter fun j : Fin n ↦ 0 < π_b (X j)
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  simpa [nnIndex, S, hS] using (Finset.mem_filter.mp
    (Finset.exists_min_image S (fun j ↦ dist (X i) (X j)) hS).choose_spec.1).2

/-- `nnIndex` minimizes distance to `X i` among all observed overlap points. -/
theorem nnIndex_dist_le {π_b : 𝒳 → ℝ} {n : ℕ} {X : Fin n → 𝒳} {i j : Fin n}
    (hj : 0 < π_b (X j)) : dist (X i) (X (nnIndex π_b X i)) ≤ dist (X i) (X j) := by
  classical
  let S := Finset.univ.filter fun k : Fin n ↦ 0 < π_b (X k)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  simpa [nnIndex, S, hS] using (Finset.exists_min_image S (fun k ↦ dist (X i) (X k))
    hS).choose_spec.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Literal nearest-neighbor formula missing the Lipschitz constant $L$ from the source display. -/
noncomputable def nnLitEst (π_b π_e μ_hat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) *
    (μ_hat (X (nnIndex π_b X i)) - dist (X i) (X (nnIndex π_b X i))) * noOverlapInd π_b (X i)

/-- Definitional unfolding of `nnLitEst`. -/
theorem nnLitEst_def (π_b π_e μ_hat : 𝒳 → ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    nnLitEst π_b π_e μ_hat X = (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) *
      (μ_hat (X (nnIndex π_b X i)) - dist (X i) (X (nnIndex π_b X i))) *
        noOverlapInd π_b (X i) := by rfl

/-- Counterexample showing that the literal missing-`L` formula `nnLitEst` is not conservative
for `psi2HatLip` when `L = 2`. -/
theorem nnLitEst_not_conservative :
    let X : Fin 2 → ℝ := ![0, 1]
    let π_b : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else 0
    let π_e : ℝ → ℝ := fun _ ↦ 1
    let μ_hat : ℝ → ℝ := fun _ ↦ 0
    let L : ℝ := 2
    0 ≤ L ∧ (∀ x, 0 ≤ π_e x) ∧ SatisfiesOverlapLipschitz π_b μ_hat L X ∧
      (∃ j, 0 < π_b (X j)) ∧ psi2HatLip π_b π_e μ_hat L X < nnLitEst π_b π_e μ_hat X := by
  intro X π_b π_e μ_hat L
  have hπ0 : 0 < π_b (X 0) := by simp [X, π_b]
  have hπ1 : π_b (X 1) = 0 := by simp [X, π_b]
  have hov : ∃ j, 0 < π_b (X j) := ⟨0, hπ0⟩
  have hnn1 : nnIndex π_b X 1 = 0 := by
    have hm := nnIndex_mem_overlap hov 1; by_contra hne
    rw [show nnIndex π_b X 1 = 1 by omega, hπ1] at hm; exact lt_irrefl 0 hm
  have hlow1 : lpPointwiseLower π_b μ_hat L X 1 = -2 := le_antisymm
    (lpPointwiseLower_le hov fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp [X, μ_hat, L]
      · exact absurd hj (by rw [hπ1]; exact lt_irrefl 0))
    (by simpa [X, μ_hat, L, Real.dist_eq] using
      le_lpPointwiseLower (μ_hat := μ_hat) (L := L) (i := (1 : Fin 2)) (j := (0 : Fin 2)) hπ0)
  refine ⟨by norm_num, fun _ ↦ by norm_num, satisfiesOverlapLipschitz_iff.mpr fun _ _ _ _ ↦ by
    simp only [μ_hat, sub_self, abs_zero]; exact mul_nonneg (by norm_num) dist_nonneg, hov, ?_⟩
  rw [psi2HatLip_def, nnLitEst_def, Fin.sum_univ_two, Fin.sum_univ_two,
    noOverlapInd_of_ne_zero hπ0.ne', noOverlapInd_of_eq_zero hπ1, hlow1, hnn1]
  norm_num [X, π_e, μ_hat, Real.dist_eq]

/-- Repaired conservative approximation using any overlap index selector `j_sel : Fin n → Fin n`
(including approximate nearest-neighbor algorithms). -/
noncomputable def nnApproxConsEst (π_b π_e μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (j_sel : Fin n → Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    π_e (X i) * (μ_hat (X (j_sel i)) - L * dist (X i) (X (j_sel i))) * noOverlapInd π_b (X i)

/-- Definitional unfolding of `nnApproxConsEst`. -/
theorem nnApproxConsEst_def (π_b π_e μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (j_sel : Fin n → Fin n) : nnApproxConsEst π_b π_e μ_hat L X j_sel = (n : ℝ)⁻¹ * ∑ i : Fin n,
      π_e (X i) * (μ_hat (X (j_sel i)) - L * dist (X i) (X (j_sel i))) *
        noOverlapInd π_b (X i) := by rfl

/-- Repaired exact nearest-neighbor conservative approximation `nnConsEst` including `L`. -/
noncomputable def nnConsEst (π_b π_e μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) : ℝ :=
  nnApproxConsEst π_b π_e μ_hat L X (nnIndex π_b X)

/-- Definitional unfolding of `nnConsEst`. -/
theorem nnConsEst_def (π_b π_e μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    nnConsEst π_b π_e μ_hat L X = nnApproxConsEst π_b π_e μ_hat L X (nnIndex π_b X) := by rfl

/-- Bounded conservative approximation using any overlap index selector `j_sel`. -/
noncomputable def nnApproxConsEstBounded (π_b π_e μ_hat : 𝒳 → ℝ) (L l : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (j_sel : Fin n → Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) *
    max l (μ_hat (X (j_sel i)) - L * dist (X i) (X (j_sel i))) * noOverlapInd π_b (X i)

/-- Definitional unfolding of `nnApproxConsEstBounded`. -/
theorem nnApproxConsEstBounded_def (π_b π_e μ_hat : 𝒳 → ℝ) (L l : ℝ) {n : ℕ} (X : Fin n → 𝒳)
    (j_sel : Fin n → Fin n) : nnApproxConsEstBounded π_b π_e μ_hat L l X j_sel =
      (n : ℝ)⁻¹ * ∑ i : Fin n, π_e (X i) *
        max l (μ_hat (X (j_sel i)) - L * dist (X i) (X (j_sel i))) *
          noOverlapInd π_b (X i) := by rfl

/-- Bounded exact nearest-neighbor conservative approximation. -/
noncomputable def nnConsEstBounded (π_b π_e μ_hat : 𝒳 → ℝ) (L l : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) : ℝ := nnApproxConsEstBounded π_b π_e μ_hat L l X (nnIndex π_b X)

/-- Definitional unfolding of `nnConsEstBounded`. -/
theorem nnConsEstBounded_def (π_b π_e μ_hat : 𝒳 → ℝ) (L l : ℝ) {n : ℕ} (X : Fin n → 𝒳) :
    nnConsEstBounded π_b π_e μ_hat L l X =
      nnApproxConsEstBounded π_b π_e μ_hat L l X (nnIndex π_b X) := by rfl

/-- Conservativeness for any (exact or approximate) nearest-neighbor overlap selector:
`nnApproxConsEst ≤ psi2HatLip`. -/
theorem nnApproxConsEst_le_psi2HatLip {π_b π_e μ_hat : 𝒳 → ℝ} {L : ℝ} {n : ℕ}
    {X : Fin n → 𝒳} {j_sel : Fin n → Fin n} (hπe : ∀ x, 0 ≤ π_e x)
    (hsel : ∀ i : Fin n, π_b (X i) = 0 → 0 < π_b (X (j_sel i))) :
    nnApproxConsEst π_b π_e μ_hat L X j_sel ≤ psi2HatLip π_b π_e μ_hat L X :=
  lpObj_le_of_noOverlap hπe fun i hz ↦ le_lpPointwiseLower (hsel i hz)

/-- Conservativeness of the exact nearest-neighbor estimator: `nnConsEst ≤ psi2HatLip`. -/
theorem nnConsEst_le_psi2HatLip {π_b π_e μ_hat : 𝒳 → ℝ} {L : ℝ} {n : ℕ} {X : Fin n → 𝒳}
    (hπe : ∀ x, 0 ≤ π_e x) (hov : ∃ j, 0 < π_b (X j)) :
    nnConsEst π_b π_e μ_hat L X ≤ psi2HatLip π_b π_e μ_hat L X :=
  nnApproxConsEst_le_psi2HatLip hπe fun i _ ↦ nnIndex_mem_overlap hov i

/-- Bounded conservativeness for any overlap selector:
`nnApproxConsEstBounded ≤ psi2HatLipBounded`. -/
theorem nnApproxConsEstBounded_le_psi2HatLipBounded {π_b π_e μ_hat : 𝒳 → ℝ} {L l : ℝ} {n : ℕ}
    {X : Fin n → 𝒳} {j_sel : Fin n → Fin n} (hπe : ∀ x, 0 ≤ π_e x)
    (hsel : ∀ i : Fin n, π_b (X i) = 0 → 0 < π_b (X (j_sel i))) :
    nnApproxConsEstBounded π_b π_e μ_hat L l X j_sel ≤ psi2HatLipBounded π_b π_e μ_hat L l X :=
  lpObj_le_of_noOverlap hπe fun i hz ↦ max_le_max_left l (le_lpPointwiseLower (hsel i hz))

/-- Bounded conservativeness of the exact nearest-neighbor estimator. -/
theorem nnConsEstBounded_le_psi2HatLipBounded {π_b π_e μ_hat : 𝒳 → ℝ} {L l : ℝ} {n : ℕ}
    {X : Fin n → 𝒳} (hπe : ∀ x, 0 ≤ π_e x) (hov : ∃ j, 0 < π_b (X j)) :
    nnConsEstBounded π_b π_e μ_hat L l X ≤ psi2HatLipBounded π_b π_e μ_hat L l X :=
  nnApproxConsEstBounded_le_psi2HatLipBounded hπe fun i _ ↦ nnIndex_mem_overlap hov i

end NearestNeighbor

/-! ### Counterexample for combined Lipschitz smoothness and monotonicity -/

section LipMonoCounterexample

/-- Componentwise order on $\mathbb{R}^2$: $(x_1, y_1) \prec (x_2, y_2)$ iff
$x_1 \le x_2 \land y_1 \le y_2$. -/
def compOrder (x y : EuclideanSpace ℝ (Fin 2)) : Prop := x 0 ≤ y 0 ∧ x 1 ≤ y 1

/-- Definitional unfolding of `compOrder`. -/
theorem compOrder_def (x y : EuclideanSpace ℝ (Fin 2)) :
    compOrder x y = (x 0 ≤ y 0 ∧ x 1 ≤ y 1) := by rfl

/-- Equivalence characterization for `compOrder`. -/
@[simp] theorem compOrder_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    compOrder x y ↔ x 0 ≤ y 0 ∧ x 1 ≤ y 1 := by rfl

/-- Feasibility predicate for the combined Lipschitz and monotonicity linear program. -/
def IsFeasibleLipMonoLP {𝒳 : Type*} [PseudoMetricSpace 𝒳] (r : 𝒳 → 𝒳 → Prop)
    (π_b μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) (t : Fin n → ℝ) : Prop :=
  IsFeasibleLipLP π_b μ_hat L X t ∧ ∀ i j : Fin n, r (X i) (X j) → t i ≤ t j

/-- Definitional unfolding of `IsFeasibleLipMonoLP`. -/
theorem isFeasibleLipMonoLP_def {𝒳 : Type*} [PseudoMetricSpace 𝒳] (r : 𝒳 → 𝒳 → Prop)
    (π_b μ_hat : 𝒳 → ℝ) (L : ℝ) {n : ℕ} (X : Fin n → 𝒳) (t : Fin n → ℝ) :
    IsFeasibleLipMonoLP r π_b μ_hat L X t =
      (IsFeasibleLipLP π_b μ_hat L X t ∧ ∀ i j : Fin n, r (X i) (X j) → t i ≤ t j) := by rfl

/-- Equivalence characterization for `IsFeasibleLipMonoLP`. -/
@[simp] theorem isFeasibleLipMonoLP_iff {𝒳 : Type*} [PseudoMetricSpace 𝒳] {r : 𝒳 → 𝒳 → Prop}
    {π_b μ_hat : 𝒳 → ℝ} {L : ℝ} {n : ℕ} {X : Fin n → 𝒳} {t : Fin n → ℝ} :
    IsFeasibleLipMonoLP r π_b μ_hat L X t ↔
      IsFeasibleLipLP π_b μ_hat L X t ∧ ∀ i j : Fin n, r (X i) (X j) → t i ≤ t j := by rfl

/-- Three-point counterexample in $\mathbb{R}^2$ demonstrating failure of the no-interaction
property under combined Lipschitz smoothness and componentwise monotonicity: the overlap-only
closed-form solution `lpPointwiseLower` is infeasible for `IsFeasibleLipMonoLP`, and every
feasible vector has strictly larger objective than `psi2HatLip`. -/
theorem lipMono_noInteraction_fails :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    let X : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁, x₂]
    let π_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x = x₀ then 1 else 0
    let π_e : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let μ_hat : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let L : ℝ := 1
    SatisfiesOverlapLipschitz π_b μ_hat L X ∧ (∃ j, 0 < π_b (X j)) ∧
      compOrder (X 0) (X 1) ∧
      ¬ IsFeasibleLipMonoLP compOrder π_b μ_hat L X (lpPointwiseLower π_b μ_hat L X) ∧
      (∃ t : Fin 3 → ℝ, IsFeasibleLipMonoLP compOrder π_b μ_hat L X t) ∧
      (∀ t : Fin 3 → ℝ, IsFeasibleLipMonoLP compOrder π_b μ_hat L X t →
        psi2HatLip π_b π_e μ_hat L X < lpObj π_b π_e X t) := by
  intro x₀ x₁ x₂ X π_b π_e μ_hat L
  have hπ0 : 0 < π_b (X 0) := by simp [X, π_b]
  have hπ1 : π_b (X 1) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd (congrArg (· 0) h) (by norm_num [X, x₀, x₁])
  have hπ2 : π_b (X 2) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd (congrArg (· 0) h) (by norm_num [X, x₀, x₂])
  have hov_eq (j : Fin 3) (hj : 0 < π_b (X j)) : j = 0 := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> first | rfl | linarith
  have hd01 : dist (X 0) (X 1) = √5 := by
    rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]; norm_num [X, x₀, x₁, Real.dist_eq]
  have hd02 : dist (X 0) (X 2) = √5 := by
    rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]; norm_num [X, x₀, x₂, Real.dist_eq]
  have hd12 : dist (X 1) (X 2) = 2 := by
    have h4 : dist ((X 1) 0) ((X 2) 0) ^ 2 + dist ((X 1) 1) ((X 2) 1) ^ 2 = 2 ^ 2 := by
      norm_num [X, x₁, x₂, Real.dist_eq]
    rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two, h4, Real.sqrt_sq (by norm_num)]
  have hcomp01 : compOrder (X 0) (X 1) := by rw [compOrder_iff]; norm_num [X, x₀, x₁]
  have hlow (i : Fin 3) : lpPointwiseLower π_b μ_hat L X i = -dist (X i) (X 0) := le_antisymm
    (lpPointwiseLower_le ⟨0, hπ0⟩ fun j hj ↦ by rw [hov_eq j hj]; simp [μ_hat, L])
    (by simpa [μ_hat, L] using
      le_lpPointwiseLower (μ_hat := μ_hat) (L := L) (i := i) (j := (0 : Fin 3)) hπ0)
  refine ⟨satisfiesOverlapLipschitz_iff.mpr fun _ _ _ _ ↦ by
      simp only [μ_hat, sub_self, abs_zero, L, one_mul, dist_nonneg], ⟨0, hπ0⟩, hcomp01, ?_, ?_, ?_⟩
  · intro hfeas; have hle := (isFeasibleLipMonoLP_iff.mp hfeas).2 0 1 hcomp01
    rw [hlow 0, hlow 1, dist_self, dist_comm, hd01] at hle
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  · refine ⟨![0, 0, -2], isFeasibleLipMonoLP_iff.mpr ⟨isFeasibleLipLP_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · intro i j; have h2le : (2 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
      fin_cases i <;> fin_cases j <;> simp [L, hd01, hd02, hd12, dist_comm] <;> linarith
    · intro i hi; rw [hov_eq i hi]; simp [μ_hat]
    · intro i j hij; rw [compOrder_iff] at hij
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        first | (norm_num; done) | (have h := hij.2; dsimp [X, x₀, x₁, x₂] at h; norm_num at h)
  · intro t ht; rw [isFeasibleLipMonoLP_iff, isFeasibleLipLP_iff] at ht
    have ht1 : 0 ≤ t 1 := by
      have h0 := ht.1.2 0 hπ0; simp [μ_hat] at h0; linarith [ht.2 0 1 hcomp01]
    have hlip12 := (abs_sub_le_iff.mp (ht.1.1 1 2)).1; rw [hd12, one_mul] at hlip12
    have h2lt : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [psi2HatLip_def, lpObj_def, Fin.sum_univ_three, Fin.sum_univ_three,
      noOverlapInd_of_ne_zero hπ0.ne', noOverlapInd_of_eq_zero hπ1, noOverlapInd_of_eq_zero hπ2,
      hlow 1, hlow 2, dist_comm (X 1) (X 0), dist_comm (X 2) (X 0), hd01, hd02]
    norm_num [π_e]; linarith

end LipMonoCounterexample

/-! ### Intended-domain non-vacuity witness -/

section NonVacuity

private noncomputable def dirac4 {α : Type*} [MeasurableSpace α] (a b c d : α) : Measure α :=
  ENNReal.ofReal (1 / 4) • Measure.dirac a + ENNReal.ofReal (1 / 4) • Measure.dirac b +
    ENNReal.ofReal (1 / 4) • Measure.dirac c + ENNReal.ofReal (1 / 4) • Measure.dirac d

private lemma isProbabilityMeasure_dirac4 {α : Type*} [MeasurableSpace α] (a b c d : α) :
    IsProbabilityMeasure (dirac4 a b c d) := ⟨by
  simp only [dirac4, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
  repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private lemma integrable_dirac4 {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b c d : α) (f : α → ℝ) : Integrable f (dirac4 a b c d) :=
  let hd (x : α) : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  (((hd a).add_measure (hd b)).add_measure (hd c)).add_measure (hd d)

private lemma integral_dirac4 {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b c d : α) (f : α → ℝ) : ∫ x, f x ∂dirac4 a b c d = (f a + f b + f c + f d) / 4 := by
  have hd (x : α) : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  simp only [dirac4]
  rw [integral_add_measure (((hd a).add_measure (hd b)).add_measure (hd c)) (hd d),
    integral_add_measure ((hd a).add_measure (hd b)) (hd c), integral_add_measure (hd a) (hd b)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
    smul_eq_mul, integral_dirac]; ring

/-- Non-degenerate intended-domain witness inhabiting `lipBoundedFamily` and `lipschitzFamily`
simultaneously, together with positive overlap atom masses and sample-level overlap conditions. -/
theorem nonvacuity_witness :
    let π_b : ℝ → ℝ := fun x ↦ if x = 0 ∨ x = 1 then (1 / 2 : ℝ) else 0
    let π_e : ℝ → ℝ := fun x ↦ if x ≤ 1 then (1 / 2 : ℝ) else 1
    let μ₀ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * max 0 (1 - |x - 1|)
    let P₀ : Measure (ℝ × ℝ) :=
      ENNReal.ofReal (1 / 4) • Measure.dirac (0, 0) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (0, 1) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (1, 1) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (2, 1 / 2)
    let X : Fin 3 → ℝ := ![0, 1, 2]
    IsProbabilityMeasure P₀ ∧ P₀ ∈ lipBoundedFamily π_b P₀ 1 0 1 ∧
      P₀ ∈ lipschitzFamily π_b P₀ 1 ∧ (∀ x ∈ overlapSet π_b, 0 < (P₀.map Prod.fst) {x}) ∧
      (overlapSet π_b).Nonempty ∧ (noOverlapSet π_b).Nonempty ∧
      (∀ x, 0 ≤ π_b x) ∧ (∀ x, 0 ≤ π_e x) ∧ (∀ x, π_e x ≤ 1) ∧
      Integrable (fun z : ℝ × ℝ ↦ π_e z.1) P₀ ∧ Integrable (fun z : ℝ × ℝ ↦ dist z.1 0) P₀ ∧
      SatisfiesOverlapLipschitz π_b μ₀ 1 X ∧ (∃ j : Fin 3, 0 < π_b (X j)) ∧
      (∀ j : Fin 3, 0 < π_b (X j) → μ₀ (X j) ∈ Set.Icc 0 1) := by
  intro π_b π_e μ₀ P₀ X
  have hP₀_eq : P₀ = dirac4 (0, 0) (0, 1) (1, 1) (2, 1 / 2) := rfl
  have hprob : IsProbabilityMeasure P₀ := hP₀_eq ▸ isProbabilityMeasure_dirac4 _ _ _ _
  have hμ₀_lip : LipschitzWith (1 : ℝ).toNNReal μ₀ := LipschitzWith.of_le_add_mul' 1 fun x y ↦ by
    have hdiff : |y - 1| - |x - 1| ≤ |x - y| := by
      simpa [sub_sub_sub_cancel_right, abs_sub_comm] using abs_sub_abs_le_abs_sub (y - 1) (x - 1)
    have h1 : 1 - |x - 1| ≤ max 0 (1 - |y - 1|) + |x - y| := by
      linarith [le_max_right (0 : ℝ) (1 - |y - 1|)]
    dsimp [μ₀]; rw [Real.dist_eq]
    linarith [max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) h1, abs_nonneg (x - y)]
  have hμ₀_meas : Measurable μ₀ := hμ₀_lip.continuous.measurable
  have hP₀_snd : Integrable Prod.snd P₀ := hP₀_eq ▸ integrable_dirac4 _ _ _ _ Prod.snd
  have hcm₀ : HasCondMean P₀ μ₀ := hasCondMean_intro hμ₀_meas hP₀_snd
    (ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le hP₀_snd
      (fun _ _ _ ↦ (hP₀_eq ▸ integrable_dirac4 _ _ _ _ _).integrableOn) (fun s hs _ ↦ by
        rw [covarSigma_def] at hs; rcases hs with ⟨T, hT, rfl⟩
        have hpre : MeasurableSet (Prod.fst ⁻¹' T : Set (ℝ × ℝ)) := hT.preimage measurable_fst
        rw [← integral_indicator hpre, ← integral_indicator hpre, hP₀_eq, integral_dirac4,
          integral_dirac4]
        by_cases h0 : (0 : ℝ) ∈ T <;> by_cases h1 : (1 : ℝ) ∈ T <;> by_cases h2 : (2 : ℝ) ∈ T <;>
          simp [μ₀, h0, h1, h2] <;> norm_num)
      ((hμ₀_meas.comp (covarSigma_def ℝ ▸ comap_measurable Prod.fst)).stronglyMeasurable
        |>.aestronglyMeasurable)).symm
  have hY₀ : ∀ᵐ z ∂P₀, z.2 ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [P₀, ae_add_measure_iff,
      Measure.ae_ennreal_smul_measure_iff (by norm_num : ENNReal.ofReal (1 / 4) ≠ 0),
      ae_dirac_iff (measurableSet_Icc.preimage measurable_snd)]; norm_num
  have hlip_mem : P₀ ∈ lipschitzFamily π_b P₀ 1 :=
    mem_lipschitzFamily_iff.mpr ⟨hprob, isConsistentWith_refl π_b P₀, ⟨μ₀, hμ₀_lip, hcm₀⟩⟩
  refine ⟨hprob, mem_lipBoundedFamily_iff.mpr ⟨hlip_mem,
      mem_boundedFamily_iff.mpr ⟨hprob, isConsistentWith_refl π_b P₀, hY₀⟩⟩,
    hlip_mem, fun x hx ↦ by
      have hx01 : x = 0 ∨ x = 1 := by
        by_contra h; rw [mem_overlapSet_iff] at hx; dsimp [π_b] at hx
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hx; exact lt_irrefl 0 hx
      rw [Measure.map_apply measurable_fst (measurableSet_singleton x), hP₀_eq]
      rcases hx01 with rfl | rfl <;> simp [dirac4, add_apply, smul_apply],
    ⟨0, by simp [π_b]⟩, ⟨2, by simp [π_b]⟩,
    fun _ ↦ by dsimp [π_b]; split_ifs <;> norm_num,
    fun _ ↦ by dsimp [π_e]; split_ifs <;> norm_num,
    fun _ ↦ by dsimp [π_e]; split_ifs <;> norm_num,
    hP₀_eq ▸ integrable_dirac4 _ _ _ _ _, hP₀_eq ▸ integrable_dirac4 _ _ _ _ _,
    satisfiesOverlapLipschitz_iff.mpr fun i j _ _ ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal] using hμ₀_lip.dist_le_mul (X i) (X j),
    ⟨0, by simp [X, π_b]⟩, fun j _ ↦ by fin_cases j <;> norm_num [X, μ₀]⟩

end NonVacuity

end

end Papers.arxiv_2305_11812
