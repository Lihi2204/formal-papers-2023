module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v1),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2305_09318.LikelihoodEncoderDefs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section IV Total Variation Identities and Codebook-Averaged Product Law

Exact total variation identities (Equations (6)–(7), `\label{eq:tv-barpq}` and `\label{eq:tv-pq}`),
asymptotic vanishing bounds via soft covering, strong perception triangle bound, and the
codebook-averaged product identity $\mathbb{E}_{\mathcal{C}^{(n)}}[\mathbf{Q}_{X^n Y^n}] =
\bar{P}_{XY}^{\otimes n}$ from Niu–Gündüz–Bai–Han (`arXiv:2305.09318v1`, Section IV,
lines 440–520).

## Main declarations

- `Papers.arxiv_2305_09318.codeJointPMF_apply`,
  `Papers.arxiv_2305_09318.auxiliarySystemPMF_apply`,
  `Papers.arxiv_2305_09318.codeJointPMF_likelihoodCode_eq_mul`.
- `Papers.arxiv_2305_09318.pmfTVDist_codeJointPMF_auxiliarySystemPMF`,
  `Papers.arxiv_2305_09318.expect_pmfTVDist_codeSourceOutputPMF_auxiliary_le`,
  `Papers.arxiv_2305_09318.tendsto_expect_pmfTVDist_codeSourceOutputPMF_auxiliary_zero`.
- `Papers.arxiv_2305_09318.pmfTVDist_targetOutputSideInfoPMF_auxiliary`,
  `Papers.arxiv_2305_09318.expect_pmfTVDist_targetOutputSideInfoPMF_auxiliary`,
  `Papers.arxiv_2305_09318.tendsto_expect_pmfTVDist_targetOutputSideInfoPMF_auxiliary_zero`,
  `Papers.arxiv_2305_09318.codeStrongPerception_likelihoodCode_le`.
- `Papers.arxiv_2305_09318.codebookEnsemble_bind_auxiliarySourceOutputPMF`,
  `Papers.arxiv_2305_09318.pmfTVDist_codebookEnsemble_bind_codeSourceOutputPMF_le`.

## Source correspondence

In `main.tex` (Section IV,
lines 440–520):
- Equation (6) (`\label{eq:tv-barpq}`, lines 453–460):
  `pmfTVDist_targetOutputSideInfoPMF_auxiliary` through
  `tendsto_expect_pmfTVDist_targetOutputSideInfoPMF_auxiliary_zero`.
- Equation (7) (`\label{eq:tv-pq}`, lines 464–481):
  `pmfTVDist_codeJointPMF_auxiliarySystemPMF` through
  `tendsto_expect_pmfTVDist_codeSourceOutputPMF_auxiliary_zero`.
- Strong perception triangle bound & Equation (8) (`\label{eq:tv-prod-xy}`, lines 494–519):
  `codeStrongPerception_likelihoodCode_le`, `codebookEnsemble_bind_auxiliarySourceOutputPMF`,
  `pmfTVDist_codebookEnsemble_bind_codeSourceOutputPMF_le`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

section LikelihoodEncoderTVBounds
variable {X Z U Y : Type*}
private lemma map_equiv_apply' {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    p.map e b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha ((e.symm_apply_eq.mpr h).symm)
    simp [hne]

private lemma sum_mul_const_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (a : ℝ) (g : α → β → ℝ) :
    (∑ x : α, f x * (a * ∑ y : β, g x y)) = a * ∑ y : β, ∑ x : α, f x * g x y := by
  calc ∑ x : α, f x * (a * ∑ y : β, g x y)
      = ∑ x : α, ∑ y : β, a * (f x * g x y) := Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : β, ∑ x : α, a * (f x * g x y) := Finset.sum_comm
    _ = a * ∑ y : β, ∑ x : α, f x * g x y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_mul_sum_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : α → β → ℝ) :
    (∑ x : α, f x * ∑ y : β, g x y) = ∑ y : β, ∑ x : α, f x * g x y := by
  simpa using sum_mul_const_sum f 1 g

private lemma piSplit_toReal_general' {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (μ : ∀ j, PMF (α j)) (i : ι) (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1) :
    (PMF.pi μ ((Equiv.piSplitAt i α).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul_general' {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (μ : ∀ j, PMF (α j)) (i : ι) (g : α i → ℝ) :
    (∑ z : ∀ j, α j, (PMF.pi μ z).toReal * g (z i)) = ∑ a : α i, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal_general' μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]


/-- Pointwise evaluation of `codeJointPMF P_XZ C` at `(x, z, k, m, y)`. -/
@[simp, grind =]
theorem codeJointPMF_apply {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) (x : Fin n → X) (z : Fin n → Z)
    (k : Fin M₀) (m : Fin M) (y : Fin n → X) :
    codeJointPMF P_XZ C (x, z, k, m, y) =
      PMF.pi (fun _ : Fin n ↦ P_XZ) (fun i ↦ (x i, z i)) *
        PMF.uniformFintype (Fin M₀) k * C.enc x z k m * C.dec m z k y := by
  classical
  rw [codeJointPMF_def, PMF.bind_apply, tsum_eq_single (fun i ↦ (x i, z i))]
  · dsimp only
    rw [PMF.bind_apply, tsum_eq_single k]
    · rw [PMF.bind_apply, tsum_eq_single m]
      · rw [PMF.map_apply, tsum_eq_single y]
        · simp [mul_assoc]
        · intro y' hy'; simp [hy'.symm]
      · intro m' hm'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hm'.symm], mul_zero]
    · intro k' hk'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun m' ↦ ?_, mul_zero]
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hk'.symm], mul_zero]
  · intro xz hxz
    have hne : ¬ ((fun i ↦ (xz i).1) = x ∧ (fun i ↦ (xz i).2) = z) := fun ⟨h1, h2⟩ ↦
      hxz (funext fun i ↦ Prod.ext (congrFun h1 i) (congrFun h2 i))
    dsimp only
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun k' ↦ ?_, mul_zero]
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun m' ↦ ?_, mul_zero]
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ ?_, mul_zero]
    simp only [Prod.mk.injEq, ite_eq_right_iff]
    rintro ⟨h1, h2, _⟩; exact False.elim (hne ⟨h1.symm, h2.symm⟩)

/-- Pointwise evaluation of `auxiliarySystemPMF P_XZ W_U W_Y cb` at `(x, z, k, m, y)`. -/
@[simp, grind =]
theorem auxiliarySystemPMF_apply [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀)
    (x : Fin n → X) (z : Fin n → Z) (k : Fin M₀) (m : Fin M) (y : Fin n → X) :
    auxiliarySystemPMF P_XZ W_U W_Y cb (x, z, k, m, y) =
      PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z *
        PMF.uniformFintype (Fin M₀) k * PMF.uniformFintype (Fin M) m *
        localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x *
        localBlockChannel (forwardOutputChannel W_Y) z (cb z k m) y := by
  classical
  rw [auxiliarySystemPMF_def, PMF.bind_apply, tsum_eq_single z]
  · rw [PMF.bind_apply, tsum_eq_single k]
    · rw [PMF.bind_apply, tsum_eq_single m]
      · rw [PMF.bind_apply, tsum_eq_single x]
        · rw [PMF.map_apply, tsum_eq_single y]
          · simp [mul_assoc]
          · intro y' hy'; simp [hy'.symm]
        · intro x' hx'
          rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hx'.symm], mul_zero]
      · intro m' hm'
        rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ ?_, mul_zero]
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hm'.symm], mul_zero]
    · intro k' hk'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun m' ↦ ?_, mul_zero]
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ ?_, mul_zero]
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hk'.symm], mul_zero]
  · intro z' hz'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun k' ↦ ?_, mul_zero]
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun m' ↦ ?_, mul_zero]
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ ?_, mul_zero]
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hz'.symm], mul_zero]

/-- Matching-conditional factorization of `auxiliarySystemPMF` (Section IV, lines 442–446):
$\mathbf{Q}_{X^n, Z^n, K, M, Y^n} =
  P_{Z^n} Q_K \mathbf{Q}_{X^n \mid Z^n K} \mathbf{F}_{M \mid X^n Z^n K}
  \mathbf{G}_{Y^n \mid Z^n M K}$. -/
theorem auxiliarySystemPMF_eq_mul_likelihoodCode
    [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀)
    (x : Fin n → X) (z : Fin n → Z) (k : Fin M₀) (m : Fin M) (y : Fin n → X) :
    auxiliarySystemPMF P_XZ W_U W_Y cb (x, z, k, m, y) =
      PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z *
        localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z (cb z k) x *
        PMF.uniformFintype (Fin M₀) k *
        likelihoodEncoder P_XZ W_U cb x z k m *
        likelihoodDecoder W_Y cb m z k y := by
  rw [auxiliarySystemPMF_apply, ← likelihoodDecoder_def,
    show PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z *
        PMF.uniformFintype (Fin M₀) k * PMF.uniformFintype (Fin M) m *
        localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x =
      PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z * PMF.uniformFintype (Fin M₀) k *
        (PMF.uniformFintype (Fin M) m *
          localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x) by ring,
    ← localSynthesizedOutputPMF_mul_likelihoodEncoder]
  ring

/-- Factorization of `codeJointPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb)` matching
`auxiliarySystemPMF_eq_mul_likelihoodCode`. -/
theorem codeJointPMF_likelihoodCode_eq_mul
    [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀)
    (x : Fin n → X) (z : Fin n → Z) (k : Fin M₀) (m : Fin M) (y : Fin n → X) :
    codeJointPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb) (x, z, k, m, y) =
      PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z *
        localBlockTargetPMF (condAuxPrior P_XZ W_U) (backwardSourceChannel P_XZ W_U) z x *
        PMF.uniformFintype (Fin M₀) k *
        likelihoodEncoder P_XZ W_U cb x z k m *
        likelihoodDecoder W_Y cb m z k y := by
  rw [codeJointPMF_apply, likelihoodCode_def]
  congr 3
  rw [PMF.pi_apply, PMF.pi_apply, localBlockTargetPMF_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [localTargetMarginal_def, channelOutputPMF_condAuxPrior_backwardSourceChannel,
    map_snd_mul_condSourceGivenZ_apply]

/-- **Exact total variation identity for the likelihood encoder (Section IV, Eq. (7), lines
478–480)**:
$d_{\mathrm{TV}}(\mathbf{P}_{X^n Z^n K M Y^n}, \mathbf{Q}_{X^n Z^n K M Y^n}) =
  \sum_{z^n} P_{Z^n}(z^n) \frac{1}{M_0} \sum_{k}
    d_{\mathrm{TV}}(\bar{P}_{X^n \mid Z^n = z^n}, \mathbf{Q}_{X^n \mid Z^n = z^n, K = k})$. -/
theorem pmfTVDist_codeJointPMF_auxiliarySystemPMF
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    pmfTVDist (codeJointPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
      (auxiliarySystemPMF P_XZ W_U W_Y cb) =
    ∑ z : Fin n → Z, (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
      ((M₀ : ℝ)⁻¹ * ∑ k : Fin M₀,
        pmfTVDist
          (localBlockTargetPMF (condAuxPrior P_XZ W_U) (backwardSourceChannel P_XZ W_U) z)
          (localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z (cb z k))) := by
  rw [pmfTVDist_eq_half_sum_abs]
  simp only [Fintype.sum_prod_type]
  have hpt : ∀ (x : Fin n → X) (z : Fin n → Z) (k : Fin M₀) (m : Fin M) (y : Fin n → X),
      |(codeJointPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb) (x, z, k, m, y)).toReal -
          (auxiliarySystemPMF P_XZ W_U W_Y cb (x, z, k, m, y)).toReal| =
        (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal * (M₀ : ℝ)⁻¹ *
          |(localBlockTargetPMF (condAuxPrior P_XZ W_U)
              (backwardSourceChannel P_XZ W_U) z x).toReal -
            (localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z (cb z k) x).toReal| *
          (likelihoodEncoder P_XZ W_U cb x z k m).toReal *
          (likelihoodDecoder W_Y cb m z k y).toReal := fun x z k m y ↦ by
    rw [codeJointPMF_likelihoodCode_eq_mul, auxiliarySystemPMF_eq_mul_likelihoodCode]
    simp only [ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hfac :
        (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
          (localBlockTargetPMF (condAuxPrior P_XZ W_U)
            (backwardSourceChannel P_XZ W_U) z x).toReal *
          (M₀ : ℝ)⁻¹ * (likelihoodEncoder P_XZ W_U cb x z k m).toReal *
          (likelihoodDecoder W_Y cb m z k y).toReal -
        (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
          (localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z (cb z k) x).toReal *
          (M₀ : ℝ)⁻¹ * (likelihoodEncoder P_XZ W_U cb x z k m).toReal *
          (likelihoodDecoder W_Y cb m z k y).toReal =
        ((PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal * (M₀ : ℝ)⁻¹ *
          (likelihoodEncoder P_XZ W_U cb x z k m).toReal *
          (likelihoodDecoder W_Y cb m z k y).toReal) *
        ((localBlockTargetPMF (condAuxPrior P_XZ W_U)
            (backwardSourceChannel P_XZ W_U) z x).toReal -
          (localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z (cb z k) x).toReal) := by
      ring
    rw [hfac, abs_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (inv_nonneg.mpr (Nat.cast_nonneg M₀))) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)]
    ring
  simp_rw [hpt, ← Finset.mul_sum, (likelihoodDecoder W_Y cb _ _ _).sum_toReal_eq_one, mul_one,
    ← Finset.mul_sum, (likelihoodEncoder P_XZ W_U cb _ _ _).sum_toReal_eq_one, mul_one]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pmfTVDist_eq_half_sum_abs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Marginal total variation bound $d_{\mathrm{TV}}(\mathbf{P}_{X^n Y^n}, \mathbf{Q}_{X^n Y^n}) \le
d_{\mathrm{TV}}(\mathbf{P}_{X^n Z^n K M Y^n}, \mathbf{Q}_{X^n Z^n K M Y^n})$ (Section IV, Eq. (7),
lines 477–478). -/
theorem pmfTVDist_codeSourceOutputPMF_auxiliary_le
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
      (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) ≤
    pmfTVDist (codeJointPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
      (auxiliarySystemPMF P_XZ W_U W_Y cb) := by
  rw [codeSourceOutputPMF_def, auxiliarySourceOutputPMF_def]
  exact pmfTVDist_map_le _ _ _

/-- Codebook-averaged identity for
$\mathbb{E}_{\mathcal{C}^{(n)}}[d_{\mathrm{TV}}(\mathbf{P}_{X^n Z^n K M Y^n},
  \mathbf{Q}_{X^n Z^n K M Y^n})]$ in terms of `localSynthesisExpectedTV`. -/
theorem expect_pmfTVDist_codeJointPMF_auxiliarySystemPMF
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
      (fun cb ↦ pmfTVDist (codeJointPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
        (auxiliarySystemPMF P_XZ W_U W_Y cb)) =
      ∑ z : Fin n → Z, (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
        localSynthesisExpectedTV (M := M) (condAuxPrior P_XZ W_U)
          (backwardSourceChannel P_XZ W_U) z := by
  have hM₀_ne : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₀)
  simp_rw [pmfTVDist_codeJointPMF_auxiliarySystemPMF]
  rw [expectCodebookEnsemble_sum_z (n := n) (M := M) (M₀ := M₀)
    (Φ := fun z c ↦ (M₀ : ℝ)⁻¹ * ∑ k : Fin M₀,
      pmfTVDist
        (localBlockTargetPMF (condAuxPrior P_XZ W_U) (backwardSourceChannel P_XZ W_U) z)
        (localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z (c k)))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  have hk : ∀ k : Fin M₀,
      (∑ c : LocalCodebook U n M M₀,
        (biLocalCodebookEnsemble (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) z c).toReal *
          pmfTVDist
            (localBlockTargetPMF (condAuxPrior P_XZ W_U) (backwardSourceChannel P_XZ W_U) z)
            (localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z (c k))) =
        localSynthesisExpectedTV (M := M) (condAuxPrior P_XZ W_U)
          (backwardSourceChannel P_XZ W_U) z := fun k ↦ by
    rw [biLocalCodebookEnsemble_def,
      sum_pi_eval_mul_general'
        (fun _ : Fin M₀ ↦ localCodebookEnsemble (M := M) (condAuxPrior P_XZ W_U) z) k
        (fun c₀ : Fin M → (Fin n → U) ↦
          pmfTVDist
            (localBlockTargetPMF (condAuxPrior P_XZ W_U) (backwardSourceChannel P_XZ W_U) z)
            (localSynthesizedOutputPMF (backwardSourceChannel P_XZ W_U) z c₀)),
      localSynthesisExpectedTV_def]
  rw [sum_mul_const_sum, Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hM₀_ne]

/-- **Codebook-averaged upper bound on $\mathbb{E}_{\mathcal{C}^{(n)}}
[d_{\mathrm{TV}}(\mathbf{P}_{X^n Y^n}, \mathbf{Q}_{X^n Y^n})]$ (Section IV, Eq. (7))**: bounded
by the side-information averaged local channel synthesis TV distance
for `backwardSourceChannel P_XZ W_U`. -/
theorem expect_pmfTVDist_codeSourceOutputPMF_auxiliary_le
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
      (fun cb ↦ pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
        (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) ≤
      ∑ z : Fin n → Z, (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
        localSynthesisExpectedTV (M := M) (condAuxPrior P_XZ W_U)
          (backwardSourceChannel P_XZ W_U) z :=
  (expectCodebookEnsemble_mono _ fun cb ↦
    pmfTVDist_codeSourceOutputPMF_auxiliary_le P_XZ W_U W_Y cb).trans_eq
    (expect_pmfTVDist_codeJointPMF_auxiliarySystemPMF P_XZ W_U W_Y)

/-- **Asymptotic vanishing of $\mathbb{E}_{\mathcal{C}^{(n+1)}}
[d_{\mathrm{TV}}(\mathbf{P}_{X^{n+1} Y^{n+1}}, \mathbf{Q}_{X^{n+1} Y^{n+1}})]$ (Section IV,
Eq. (7), lines 465–481)** whenever $I(X; U \mid Z) + \gamma \le R$. -/
theorem tendsto_expect_pmfTVDist_codeSourceOutputPMF_auxiliary_zero
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X)
    {R γ : ℝ} (hγ : 0 < γ) (hR : singleLetterCondMutualInfo P_XZ W_U + γ ≤ R)
    (M M₀ : ℕ → ℕ) (hM : ∀ n, NeZero (M n)) (hM₀ : ∀ n, NeZero (M₀ n))
    (hM_ge : ∀ᶠ n in Filter.atTop, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) / 2 ≤ (M n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        let _ : NeZero (M n) := hM n
        let _ : NeZero (M₀ n) := hM₀ n
        expectCodebookEnsemble (n := n + 1) (M := M n) (M₀ := M₀ n) (condAuxPrior P_XZ W_U)
          (fun cb ↦ pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
            (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)))
      Filter.atTop (nhds 0) := by
  rw [← avgCondMutualInfo_backwardSourceChannel P_XZ W_U] at hR
  refine squeeze_zero
    (fun n ↦ by
      let _ : NeZero (M n) := hM n; let _ : NeZero (M₀ n) := hM₀ n
      exact expectCodebookEnsemble_nonneg _ fun _ ↦ pmfTVDist_nonneg _ _)
    (fun n ↦ by
      let _ : NeZero (M n) := hM n; let _ : NeZero (M₀ n) := hM₀ n
      exact expect_pmfTVDist_codeSourceOutputPMF_auxiliary_le P_XZ W_U W_Y)
    (tendsto_expect_localSynthesisExpectedTV_zero (P_XZ.map Prod.snd)
      (condAuxPrior P_XZ W_U) (backwardSourceChannel P_XZ W_U) hγ hR M hM hM_ge)

/-- Pointwise evaluation of `targetOutputSideInfoPMF P_XZ W_U W_Y` at `(y, z)`. -/
@[simp, grind =]
theorem targetOutputSideInfoPMF_apply [Fintype X] [Fintype U] [Nonempty U]
    {n : ℕ} (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X)
    (y : Fin n → X) (z : Fin n → Z) :
    targetOutputSideInfoPMF P_XZ W_U W_Y (y, z) =
      PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z *
        localBlockTargetPMF (condAuxPrior P_XZ W_U) (forwardOutputChannel W_Y) z y := by
  classical
  rw [targetOutputSideInfoPMF_def, PMF.bind_apply, tsum_eq_single z]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'; simp [hy'.symm]
  · intro z' hz'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hz'.symm], mul_zero]

/-- Pointwise evaluation of `(auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb (y, z)).toReal`. -/
theorem toReal_auxiliaryOutputSideInfoPMF_apply
    [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀)
    (y : Fin n → X) (z : Fin n → Z) :
    (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb (y, z)).toReal =
      (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
        (localSynthesizedOutputPMF (forwardOutputChannel W_Y) z
          (flattenLocalCodebookEquiv U n M M₀ (cb z)) y).toReal := by
  let e_yz : ((Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X)) ≃
      (((Fin n → X) × (Fin n → Z)) × ((Fin n → X) × Fin M₀ × Fin M)) :=
    { toFun := fun w ↦ ((w.2.2.2.2, w.2.1), (w.1, w.2.2.1, w.2.2.2.1))
      invFun := fun w ↦ (w.2.1, w.1.2, w.2.2.1, w.2.2.2, w.1.1)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  have hcomp : auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb =
      ((auxiliarySystemPMF P_XZ W_U W_Y cb).map e_yz).map Prod.fst := by
    rw [auxiliaryOutputSideInfoPMF_def, PMF.map_comp]; rfl
  have happly : auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb (y, z) =
      ∑ xkm : (Fin n → X) × Fin M₀ × Fin M,
        auxiliarySystemPMF P_XZ W_U W_Y cb (xkm.1, z, xkm.2.1, xkm.2.2, y) := by
    rw [hcomp, PMF.map_fst_apply_fintype]
    exact Finset.sum_congr rfl fun xkm _ ↦ map_equiv_apply' e_yz _ _
  rw [happly, ENNReal.toReal_sum fun xkm _ ↦ (auxiliarySystemPMF _ _ _ _).apply_ne_top _,
    Fintype.sum_prod_type]
  have hsplit_km :
      (∑ x : Fin n → X, ∑ km : Fin M₀ × Fin M,
        (auxiliarySystemPMF P_XZ W_U W_Y cb (x, z, km.1, km.2, y)).toReal) =
      ∑ x : Fin n → X, ∑ k : Fin M₀, ∑ m : Fin M,
        (auxiliarySystemPMF P_XZ W_U W_Y cb (x, z, k, m, y)).toReal :=
    Finset.sum_congr rfl fun x _ ↦
      Fintype.sum_prod_type (f := fun km : Fin M₀ × Fin M ↦
        (auxiliarySystemPMF P_XZ W_U W_Y cb (x, z, km.1, km.2, y)).toReal)
  rw [hsplit_km, toReal_localSynthesizedOutputPMF_flattenLocalCodebookEquiv]
  simp_rw [auxiliarySystemPMF_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsum_x :
      (∑ x : Fin n → X, ∑ k : Fin M₀, ∑ m : Fin M,
        (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ *
          (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x).toReal *
          (localBlockChannel (forwardOutputChannel W_Y) z (cb z k m) y).toReal) =
      ∑ k : Fin M₀, ∑ m : Fin M,
        (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ *
          (localBlockChannel (forwardOutputChannel W_Y) z (cb z k m) y).toReal *
          ∑ x : Fin n → X,
            (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x).toReal := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum_x]
  simp_rw [(localBlockChannel (backwardSourceChannel P_XZ W_U) z _).sum_toReal_eq_one, mul_one,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Exact total variation decomposition for $\mathbf{Q}_{Y^n Z^n}$ (Section IV, Eq. (6), lines
455–460)**:
$d_{\mathrm{TV}}(\bar{P}_{Y^n Z^n}, \mathbf{Q}_{Y^n Z^n}) =
  \sum_{z^n} P_{Z^n}(z^n) d_{\mathrm{TV}}(\bar{P}_{Y^n \mid Z^n = z^n},
    \mathbf{Q}_{Y^n \mid Z^n = z^n})$. -/
theorem pmfTVDist_targetOutputSideInfoPMF_auxiliary
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    pmfTVDist (targetOutputSideInfoPMF P_XZ W_U W_Y)
      (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb) =
    ∑ z : Fin n → Z, (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
      pmfTVDist
        (localBlockTargetPMF (condAuxPrior P_XZ W_U) (forwardOutputChannel W_Y) z)
        (localSynthesizedOutputPMF (forwardOutputChannel W_Y) z
          (flattenLocalCodebookEquiv U n M M₀ (cb z))) := by
  rw [pmfTVDist_eq_half_sum_abs, Fintype.sum_prod_type_right]
  simp_rw [targetOutputSideInfoPMF_apply, ENNReal.toReal_mul,
    toReal_auxiliaryOutputSideInfoPMF_apply, ← mul_sub, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg, ← Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [pmfTVDist_eq_half_sum_abs, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Codebook-averaged identity for $\mathbb{E}_{\mathcal{C}^{(n)}}
[d_{\mathrm{TV}}(\bar{P}_{Y^n Z^n}, \mathbf{Q}_{Y^n Z^n})]$ (Section IV, Eq. (6))**. -/
theorem expect_pmfTVDist_targetOutputSideInfoPMF_auxiliary
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
      (fun cb ↦ pmfTVDist (targetOutputSideInfoPMF P_XZ W_U W_Y)
        (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb)) =
      ∑ z : Fin n → Z, (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
        localSynthesisExpectedTV (M := M * M₀) (condAuxPrior P_XZ W_U)
          (forwardOutputChannel W_Y) z := by
  simp_rw [pmfTVDist_targetOutputSideInfoPMF_auxiliary]
  rw [expectCodebookEnsemble_sum_z (n := n) (M := M) (M₀ := M₀)
    (Φ := fun z c ↦ pmfTVDist
      (localBlockTargetPMF (condAuxPrior P_XZ W_U) (forwardOutputChannel W_Y) z)
      (localSynthesizedOutputPMF (forwardOutputChannel W_Y) z
        (flattenLocalCodebookEquiv U n M M₀ c)))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  simp_rw [← localCodebookEnsemble_flattenLocalCodebookEquiv (condAuxPrior P_XZ W_U) z]
  rw [Equiv.sum_comp (flattenLocalCodebookEquiv U n M M₀)
    (fun c₀ : Fin (M * M₀) → (Fin n → U) ↦
      ((localCodebookEnsemble (condAuxPrior P_XZ W_U) z) c₀).toReal *
        pmfTVDist
          (localBlockTargetPMF (condAuxPrior P_XZ W_U) (forwardOutputChannel W_Y) z)
          (localSynthesizedOutputPMF (forwardOutputChannel W_Y) z c₀)),
    localSynthesisExpectedTV_def]

/-- **Asymptotic vanishing of $\mathbb{E}_{\mathcal{C}^{(n+1)}}
[d_{\mathrm{TV}}(\bar{P}_{Y^{n+1} Z^{n+1}}, \mathbf{Q}_{Y^{n+1} Z^{n+1}})]$ (Section IV, Eq.
(6), line 459)** whenever $I(Y; U \mid Z) + \gamma \le R + R_0$. -/
theorem tendsto_expect_pmfTVDist_targetOutputSideInfoPMF_auxiliary_zero
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X)
    {R R₀ γ : ℝ} (hγ : 0 < γ) (hRR₀ : auxOutputCondMutualInfo P_XZ W_U W_Y + γ ≤ R + R₀)
    (M M₀ : ℕ → ℕ) (hM : ∀ n, NeZero (M n)) (hM₀ : ∀ n, NeZero (M₀ n))
    (hMM₀_ge : ∀ᶠ n in Filter.atTop,
      (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R + R₀)) / 2 ≤ ((M n * M₀ n : ℕ) : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        let _ : NeZero (M n) := hM n
        let _ : NeZero (M₀ n) := hM₀ n
        expectCodebookEnsemble (n := n + 1) (M := M n) (M₀ := M₀ n) (condAuxPrior P_XZ W_U)
          (fun cb ↦ pmfTVDist (targetOutputSideInfoPMF P_XZ W_U W_Y)
            (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb)))
      Filter.atTop (nhds 0) := by
  rw [← avgCondMutualInfo_forwardOutputChannel P_XZ W_U W_Y] at hRR₀
  have hprod : ∀ n, NeZero (M n * M₀ n) := fun n ↦ by
    let _ : NeZero (M n) := hM n; let _ : NeZero (M₀ n) := hM₀ n; exact NeZero.mul
  have ht := tendsto_expect_localSynthesisExpectedTV_zero (P_XZ.map Prod.snd)
    (condAuxPrior P_XZ W_U) (forwardOutputChannel W_Y) hγ hRR₀
    (fun n ↦ M n * M₀ n) hprod hMM₀_ge
  refine ht.congr fun n ↦ ?_
  let _ : NeZero (M n) := hM n
  let _ : NeZero (M₀ n) := hM₀ n
  exact (expect_pmfTVDist_targetOutputSideInfoPMF_auxiliary P_XZ W_U W_Y).symm

/-- First marginal of `targetOutputSideInfoPMF P_XZ W_U W_Y` is the i.i.d.\ output product
distribution $\bar{P}_Y^{\otimes n}$. -/
@[simp, grind =]
theorem map_fst_targetOutputSideInfoPMF [Fintype X] [Finite Z] [Fintype U] [Nonempty U]
    {n : ℕ} (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) :
    (targetOutputSideInfoPMF P_XZ W_U W_Y).map Prod.fst =
      PMF.pi fun _ : Fin n ↦ singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y) := by
  let _ := Fintype.ofFinite Z
  ext y
  rw [PMF.map_fst_apply_fintype, PMF.pi_apply]
  simp_rw [targetOutputSideInfoPMF_apply, PMF.pi_apply, localBlockTargetPMF_apply,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (z₀ : Z) ↦
    P_XZ.map Prod.snd z₀ *
      localTargetMarginal (condAuxPrior P_XZ W_U) (forwardOutputChannel W_Y) z₀ (y i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [singleLetterOutputPMF_def, channelOutputPMF_apply_fintype, Fintype.sum_prod_type_right]
  simp_rw [localTargetMarginal_def, channelOutputPMF_apply_fintype, Finset.mul_sum, ← mul_assoc,
    map_snd_mul_condAuxPrior_apply, forwardOutputChannel_def, auxInducedChannel_def,
    PMF.bind_apply, tsum_fintype, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

/-- Exact product representation of `codeSourcePMF n P_XZ` as $(P_X)^{\otimes n}$. -/
@[simp, grind =]
theorem codeSourcePMF_eq_pi [Finite Z] {n : ℕ} (P_XZ : PMF (X × Z)) :
    codeSourcePMF n P_XZ = PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.fst := by
  let _ : Fintype Z := Fintype.ofFinite Z
  let e : ((Fin n → X) × (Fin n → Z)) ≃ (Fin n → X × Z) :=
    { toFun := fun xz i ↦ (xz.1 i, xz.2 i)
      invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcomp : codeSourcePMF n P_XZ =
      ((PMF.pi fun _ : Fin n ↦ P_XZ).map e.symm).map Prod.fst := by
    rw [codeSourcePMF_def, PMF.map_comp]; rfl
  ext x
  rw [hcomp, PMF.map_fst_apply_fintype, PMF.pi_apply]
  have hterm : ∀ z : Fin n → Z,
      ((PMF.pi fun _ : Fin n ↦ P_XZ).map e.symm) (x, z) = ∏ i : Fin n, P_XZ (x i, z i) :=
    fun z ↦ by rw [map_equiv_apply' e.symm, PMF.pi_apply]; rfl
  simp_rw [hterm, ← Fintype.prod_sum (fun (i : Fin n) (z₀ : Z) ↦ P_XZ (x i, z₀)),
    ← P_XZ.map_fst_apply_fintype]

/-- **Strong perception triangle decomposition (Section IV, lines 496–510)**: for every codebook
`cb`,
$d_{\mathrm{TV}}(P_{X^n}, \mathbf{P}_{Y^n}) \le
  d_{\mathrm{TV}}(P_X^{\otimes n}, \bar{P}_Y^{\otimes n}) +
  d_{\mathrm{TV}}(\mathbf{P}_{X^n Y^n}, \mathbf{Q}_{X^n Y^n}) +
  d_{\mathrm{TV}}(\bar{P}_{Y^n Z^n}, \mathbf{Q}_{Y^n Z^n})$. -/
theorem codeStrongPerception_likelihoodCode_le
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀) :
    codeStrongPerception P_XZ (likelihoodCode P_XZ W_U W_Y cb) ≤
      pmfTVDist (PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.fst)
        (PMF.pi fun _ : Fin n ↦ singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) +
      pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
        (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) +
      pmfTVDist (targetOutputSideInfoPMF P_XZ W_U W_Y)
        (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb) := by
  have hQ_eq : (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb).map Prod.fst =
      (auxiliarySourceOutputPMF P_XZ W_U W_Y cb).map Prod.snd := by
    rw [auxiliaryOutputSideInfoPMF_def, auxiliarySourceOutputPMF_def, PMF.map_comp, PMF.map_comp]
    rfl
  rw [codeStrongPerception_def, codeSourcePMF_eq_pi]
  have htri1 := pmfTVDist_triangle
    (PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.fst)
    (PMF.pi fun _ : Fin n ↦ singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y))
    (codeOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
  have htri2 := pmfTVDist_triangle
    (PMF.pi fun _ : Fin n ↦ singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y))
    ((auxiliarySourceOutputPMF P_XZ W_U W_Y cb).map Prod.snd)
    (codeOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
  have hm1 : pmfTVDist ((auxiliarySourceOutputPMF P_XZ W_U W_Y cb).map Prod.snd)
      (codeOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb)) ≤
      pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
        (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) := by
    rw [pmfTVDist_comm _ (codeOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb)),
      ← map_snd_codeSourceOutputPMF]
    exact pmfTVDist_snd_le _ _
  have hm2 : pmfTVDist
      (PMF.pi fun _ : Fin n ↦ singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y))
      ((auxiliarySourceOutputPMF P_XZ W_U W_Y cb).map Prod.snd) ≤
      pmfTVDist (targetOutputSideInfoPMF P_XZ W_U W_Y)
        (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb) := by
    rw [← map_fst_targetOutputSideInfoPMF P_XZ W_U W_Y, ← hQ_eq]
    exact pmfTVDist_fst_le _ _
  linarith

/-- Pointwise evaluation of `(auxiliarySourceOutputPMF P_XZ W_U W_Y cb (x, y)).toReal`. -/
theorem toReal_auxiliarySourceOutputPMF_apply
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (cb : CondCodebook Z U n M M₀)
    (x y : Fin n → X) :
    (auxiliarySourceOutputPMF P_XZ W_U W_Y cb (x, y)).toReal =
      ∑ z : Fin n → Z, (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
        ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M,
          (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x).toReal *
            (localBlockChannel (forwardOutputChannel W_Y) z (cb z k m) y).toReal) := by
  let e_xy : ((Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X)) ≃
      (((Fin n → X) × (Fin n → X)) × ((Fin n → Z) × Fin M₀ × Fin M)) :=
    { toFun := fun w ↦ ((w.1, w.2.2.2.2), (w.2.1, w.2.2.1, w.2.2.2.1))
      invFun := fun w ↦ (w.1.1, w.2.1, w.2.2.1, w.2.2.2, w.1.2)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  have hcomp : auxiliarySourceOutputPMF P_XZ W_U W_Y cb =
      ((auxiliarySystemPMF P_XZ W_U W_Y cb).map e_xy).map Prod.fst := by
    rw [auxiliarySourceOutputPMF_def, PMF.map_comp]; rfl
  have happly : auxiliarySourceOutputPMF P_XZ W_U W_Y cb (x, y) =
      ∑ zkm : (Fin n → Z) × Fin M₀ × Fin M,
        auxiliarySystemPMF P_XZ W_U W_Y cb (x, zkm.1, zkm.2.1, zkm.2.2, y) := by
    rw [hcomp, PMF.map_fst_apply_fintype]
    exact Finset.sum_congr rfl fun zkm _ ↦ map_equiv_apply' e_xy _ _
  rw [happly, ENNReal.toReal_sum fun zkm _ ↦ (auxiliarySystemPMF _ _ _ _).apply_ne_top _,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [auxiliarySystemPMF_apply, ENNReal.toReal_mul, PMF.uniformFintype_apply,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Exact codebook-averaged expectation of $\mathbf{Q}_{X^n Y^n}$**: averaging
`auxiliarySourceOutputPMF P_XZ W_U W_Y cb` over `cb ~ codebookEnsemble (condAuxPrior P_XZ W_U)`
yields the i.i.d.\ product distribution $\bar{P}_{XY}^{\otimes n}$. -/
theorem codebookEnsemble_bind_auxiliarySourceOutputPMF
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) :
    (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)).bind
      (fun cb ↦ auxiliarySourceOutputPMF P_XZ W_U W_Y cb) =
    (PMF.pi fun _ : Fin n ↦ singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
      (fun xy ↦ (fun i ↦ (xy i).1, fun i ↦ (xy i).2)) := by
  classical
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM₀_ne : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₀)
  let e : (Fin n → X × X) ≃ ((Fin n → X) × (Fin n → X)) :=
    { toFun := fun xy ↦ (fun i ↦ (xy i).1, fun i ↦ (xy i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  ext ⟨x, y⟩
  refine (ENNReal.toReal_eq_toReal_iff'
    (((codebookEnsemble (n := n) (condAuxPrior P_XZ W_U)).bind _).apply_ne_top _)
    (((PMF.pi _).map _).apply_ne_top _)).mp ?_
  have hlhs_toReal :
      (((codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)).bind
        (fun cb ↦ auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) (x, y)).toReal =
      expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
        (fun cb ↦ (auxiliarySourceOutputPMF P_XZ W_U W_Y cb (x, y)).toReal) := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun cb _ ↦
      ENNReal.mul_ne_top ((codebookEnsemble (n := n) _).apply_ne_top cb)
        ((auxiliarySourceOutputPMF _ _ _ _).apply_ne_top _), expectCodebookEnsemble_def]
    exact Finset.sum_congr rfl fun cb _ ↦ ENNReal.toReal_mul
  rw [hlhs_toReal]
  simp_rw [toReal_auxiliarySourceOutputPMF_apply]
  rw [expectCodebookEnsemble_sum_z (n := n) (M := M) (M₀ := M₀)
    (Φ := fun z c ↦ (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M,
      (localBlockChannel (backwardSourceChannel P_XZ W_U) z (c k m) x).toReal *
        (localBlockChannel (forwardOutputChannel W_Y) z (c k m) y).toReal)]
  have hz_term : ∀ z : Fin n → Z,
      (PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) z).toReal *
        (∑ c : LocalCodebook U n M M₀,
          (biLocalCodebookEnsemble (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) z c).toReal *
            ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M,
              (localBlockChannel (backwardSourceChannel P_XZ W_U) z (c k m) x).toReal *
                (localBlockChannel (forwardOutputChannel W_Y) z (c k m) y).toReal)) =
      ∏ i : Fin n,
        ∑ u₀ : U, (P_XZ (x i, z i)).toReal * (W_U (x i, z i) u₀).toReal *
          (W_Y (u₀, z i) (y i)).toReal := fun z ↦ by
    have hkm : ∀ k : Fin M₀,
        (∑ c : LocalCodebook U n M M₀,
          (biLocalCodebookEnsemble (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) z c).toReal *
            ∑ m : Fin M,
              (localBlockChannel (backwardSourceChannel P_XZ W_U) z (c k m) x).toReal *
                (localBlockChannel (forwardOutputChannel W_Y) z (c k m) y).toReal) =
        (M : ℝ) * ∑ u : Fin n → U,
          (localBlockInputPMF (condAuxPrior P_XZ W_U) z u).toReal *
            ((localBlockChannel (backwardSourceChannel P_XZ W_U) z u x).toReal *
              (localBlockChannel (forwardOutputChannel W_Y) z u y).toReal) := fun k ↦ by
      have hm : ∀ m : Fin M,
          (∑ c : LocalCodebook U n M M₀,
            (biLocalCodebookEnsemble (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) z c).toReal *
              ((localBlockChannel (backwardSourceChannel P_XZ W_U) z (c k m) x).toReal *
                (localBlockChannel (forwardOutputChannel W_Y) z (c k m) y).toReal)) =
          ∑ u : Fin n → U,
            (localBlockInputPMF (condAuxPrior P_XZ W_U) z u).toReal *
              ((localBlockChannel (backwardSourceChannel P_XZ W_U) z u x).toReal *
                (localBlockChannel (forwardOutputChannel W_Y) z u y).toReal) := fun m ↦ by
        rw [biLocalCodebookEnsemble_def,
          sum_pi_eval_mul_general'
            (fun _ : Fin M₀ ↦ localCodebookEnsemble (M := M) (condAuxPrior P_XZ W_U) z) k
            (fun c₀ : Fin M → (Fin n → U) ↦
              (localBlockChannel (backwardSourceChannel P_XZ W_U) z (c₀ m) x).toReal *
                (localBlockChannel (forwardOutputChannel W_Y) z (c₀ m) y).toReal),
          localCodebookEnsemble_def,
          sum_pi_eval_mul_general'
            (fun _ : Fin M ↦ localBlockInputPMF (condAuxPrior P_XZ W_U) z) m
            (fun u : Fin n → U ↦
              (localBlockChannel (backwardSourceChannel P_XZ W_U) z u x).toReal *
                (localBlockChannel (forwardOutputChannel W_Y) z u y).toReal)]
      rw [sum_mul_sum_comm, Finset.sum_congr rfl fun m _ ↦ hm m, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_mul_const_sum, Finset.sum_congr rfl fun k _ ↦ hkm k, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel : (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ *
        ((M₀ : ℝ) * ((M : ℝ) * ∑ u : Fin n → U,
          (localBlockInputPMF (condAuxPrior P_XZ W_U) z u).toReal *
            ((localBlockChannel (backwardSourceChannel P_XZ W_U) z u x).toReal *
              (localBlockChannel (forwardOutputChannel W_Y) z u y).toReal))) =
        ∑ u : Fin n → U,
          (localBlockInputPMF (condAuxPrior P_XZ W_U) z u).toReal *
            ((localBlockChannel (backwardSourceChannel P_XZ W_U) z u x).toReal *
              (localBlockChannel (forwardOutputChannel W_Y) z u y).toReal) := by
      field_simp [hM_ne, hM₀_ne]
    rw [hcancel, PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [localBlockInputPMF_apply, localBlockChannel_apply, ENNReal.toReal_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin n) (u₀ : U) ↦
      (condAuxPrior P_XZ W_U (z i) u₀).toReal *
        ((backwardSourceChannel P_XZ W_U (z i) u₀ (x i)).toReal *
          (forwardOutputChannel W_Y (z i) u₀ (y i)).toReal)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    rw [forwardOutputChannel_def, ← mul_assoc, ← mul_assoc, toReal_bayes_backwardSourceChannel]
  simp_rw [hz_term]
  rw [← Fintype.prod_sum (fun (i : Fin n) (z₀ : Z) ↦
    ∑ u₀ : U, (P_XZ (x i, z₀)).toReal * (W_U (x i, z₀) u₀).toReal * (W_Y (u₀, z₀) (y i)).toReal)]
  change (∏ i : Fin n, ∑ z₀ : Z, ∑ u₀ : U,
      (P_XZ (x i, z₀)).toReal * (W_U (x i, z₀) u₀).toReal * (W_Y (u₀, z₀) (y i)).toReal) =
    (((PMF.pi fun _ : Fin n ↦ singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map e)
      (x, y)).toReal
  rw [map_equiv_apply' e, show e.symm (x, y) = fun i ↦ (x i, y i) from rfl,
    PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hxy : singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y) (x i, y i) =
      ∑ z₀ : Z, ∑ u₀ : U, P_XZ (x i, z₀) * W_U (x i, z₀) u₀ * W_Y (u₀, z₀) (y i) := by
    let e2 : (X × Z) × X ≃ Z × (X × X) :=
      { toFun := fun xzy ↦ (xzy.1.2, (xzy.1.1, xzy.2))
        invFun := fun w ↦ ((w.2.1, w.1), w.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hcomp : singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y) =
        ((channelJointPMF P_XZ (auxInducedChannel W_U W_Y)).map e2).map Prod.snd := by
      rw [singleLetterSourceOutputPMF_def, PMF.map_comp]; rfl
    rw [hcomp, PMF.map_snd_apply_fintype]
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
    rw [map_equiv_apply' e2, show e2.symm (z₀, (x i, y i)) = ((x i, z₀), y i) from rfl,
      channelJointPMF_apply, auxInducedChannel_def, PMF.bind_apply, tsum_fintype,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun u₀ _ ↦ by rw [mul_assoc]
  rw [hxy, ENNReal.toReal_sum fun z₀ _ ↦ ENNReal.sum_ne_top.mpr fun u₀ _ ↦
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (P_XZ.apply_ne_top _) ((W_U _).apply_ne_top _))
      ((W_Y _).apply_ne_top _)]
  refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
  rw [ENNReal.toReal_sum fun u₀ _ ↦
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (P_XZ.apply_ne_top _) ((W_U _).apply_ne_top _))
      ((W_Y _).apply_ne_top _)]
  exact Finset.sum_congr rfl fun u₀ _ ↦ by simp [ENNReal.toReal_mul]

/-- **Equation (8) (`\label{eq:tv-prod-xy}`, line 518, codebook-averaged form)**: the total
variation distance between the codebook-averaged source-output distribution
$\mathbb{E}_{\mathcal{C}^{(n)}}[\mathbf{P}_{X^n Y^n}]$ and the i.i.d.\ product law
$\bar{P}_{XY}^{\otimes n}$ is bounded by
$\mathbb{E}_{\mathcal{C}^{(n)}}[d_{\mathrm{TV}}(\mathbf{P}_{X^n Y^n}, \mathbf{Q}_{X^n Y^n})]$. -/
theorem pmfTVDist_codebookEnsemble_bind_codeSourceOutputPMF_le
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) :
    pmfTVDist
      ((codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)).bind
        (fun cb ↦ codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb)))
      ((PMF.pi fun _ : Fin n ↦ singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
        (fun xy ↦ (fun i ↦ (xy i).1, fun i ↦ (xy i).2))) ≤
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
      (fun cb ↦ pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
        (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) := by
  classical
  rw [← codebookEnsemble_bind_auxiliarySourceOutputPMF (n := n) (M := M) (M₀ := M₀) P_XZ W_U W_Y,
    expectCodebookEnsemble_def]
  exact pmfTVDist_bind_le _ _ _


end LikelihoodEncoderTVBounds

end Papers.arxiv_2305_09318
end
