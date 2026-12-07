module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Konstantin Mishchenko,
   "Learning-Rate-Free Learning by D-Adaptation", arXiv:2301.07733 (v5),
   https://arxiv.org/abs/2301.07733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07733.AsymptoticConvergence
public import Papers.arxiv_2301_07733.CoordinateAdaGrad
public import Papers.arxiv_2301_07733.CoreTheory
public import Papers.arxiv_2301_07733.GradientDescent
public import Papers.arxiv_2301_07733.NonAsymptotic

/-!
# Machine Learning Variants, Adam EMA Derivation, and Joint Non-Vacuity Witnesses

Formalization of the stochastic/momentum SGD and Adam variants with D-Adaptation (`alg:dlb-sgd`,
`alg:dlb-adam`), the exponential moving average equivalence lemma (`lem:ema-1`) and full 1D/
coordinate-wise Adam EMA weight derivation (`sec:adam-derivation`), the 1D absolute-value toy
problem verification (`fig:abs`), and a joint 2D nonsmooth convex Lipschitz intended-domain witness
simultaneously instantiating all main convergence theorems in
`opt2022.tex` (`arXiv:2301.07733v5`). All results in this module are
proved under standard Lean axioms.

## Main declarations

- **SGD with D-Adaptation and primal-averaging momentum**:
  `Papers.arxiv_2301_07733.dlbSgdIterate`, `Papers.arxiv_2301_07733.dlbSgdZ`,
  `Papers.arxiv_2301_07733.dlbSgdDir`, `Papers.arxiv_2301_07733.dlbSgdWeight`,
  `Papers.arxiv_2301_07733.dlbSgdDistCand`, `Papers.arxiv_2301_07733.dlbSgdDistBound`,
  `Papers.arxiv_2301_07733.dlbSgdZ_eq_sub_dlbSgdDir`,
  `Papers.arxiv_2301_07733.dlbSgd_two_mul_sum_inner_eq`,
  `Papers.arxiv_2301_07733.dlbSgdDistCand_eq_two_mul_distCand`.
- **Adam with D-Adaptation**:
  `Papers.arxiv_2301_07733.dlbAdamIterate`, `Papers.arxiv_2301_07733.dlbAdamFirstMoment`,
  `Papers.arxiv_2301_07733.dlbAdamSecondMoment`, `Papers.arxiv_2301_07733.dlbAdamScale`,
  `Papers.arxiv_2301_07733.dlbAdamDiagMatrix`, `Papers.arxiv_2301_07733.dlbAdamDir`,
  `Papers.arxiv_2301_07733.dlbAdamAccum`, `Papers.arxiv_2301_07733.dlbAdamDistCand`,
  `Papers.arxiv_2301_07733.dlbAdamDistBound`,
  `Papers.arxiv_2301_07733.dlbAdamDiagMatrix_posDef`.
- **Exponential moving average lemma & Adam EMA derivation**:
  `Papers.arxiv_2301_07733.ema_eq_pow_mul_iff`,
  `Papers.arxiv_2301_07733.ema_eq_pow_mul_of_zero_init`,
  `Papers.arxiv_2301_07733.exists_counterexample_ema_init`,
  `Papers.arxiv_2301_07733.adamRawWeight`, `Papers.arxiv_2301_07733.adamRawDir`,
  `Papers.arxiv_2301_07733.adamRawSecondMoment`, `Papers.arxiv_2301_07733.adamRawStep`,
  `Papers.arxiv_2301_07733.adamRawAccum`, `Papers.arxiv_2301_07733.adamRawDistCand`,
  `Papers.arxiv_2301_07733.adamEmaDir`, `Papers.arxiv_2301_07733.adamEmaSecondMoment`,
  `Papers.arxiv_2301_07733.adamEmaAccum`,
  `Papers.arxiv_2301_07733.adamEmaSecondMoment_succ_eq`,
  `Papers.arxiv_2301_07733.adamRawStep_succ_eq`,
  `Papers.arxiv_2301_07733.adamRawStep_mul_weight_eq`,
  `Papers.arxiv_2301_07733.adamEmaDir_succ_eq`,
  `Papers.arxiv_2301_07733.adamEmaAccum_succ_eq`,
  `Papers.arxiv_2301_07733.adamRawDistCand_eq`,
  `Papers.arxiv_2301_07733.exists_counterexample_adamRawDistCand_unscaled`.
- **Intended-domain joint 2D witness & 1D absolute-value verification**:
  `Papers.arxiv_2301_07733.euclidNormObj`, `Papers.arxiv_2301_07733.euclidNormSubgrad`,
  `Papers.arxiv_2301_07733.witnessInit2D`,
  `Papers.arxiv_2301_07733.joint_dadaptation_intended_domain_witness`,
  `Papers.arxiv_2301_07733.absSubgrad`,
  `Papers.arxiv_2301_07733.abs_toy_dadaptation_verification`.

## Source correspondence

- `alg:dlb-sgd` (`opt2022.tex:374-402, 439, 449`): `dlbSgdIterate`, `dlbSgdZ`, `dlbSgdDir`,
  `dlbSgdWeight`, `dlbSgdDistCand`, `dlbSgdDistBound`, `dlbSgdZ_eq_sub_dlbSgdDir`,
  `dlbSgd_two_mul_sum_inner_eq`, `dlbSgdDistCand_eq_two_mul_distCand`.
- `alg:dlb-adam` (`opt2022.tex:406-435`): `dlbAdamIterate`, `dlbAdamFirstMoment`,
  `dlbAdamSecondMoment`, `dlbAdamScale`, `dlbAdamDiagMatrix`, `dlbAdamDir`, `dlbAdamAccum`,
  `dlbAdamDistCand`, `dlbAdamDistBound`, `dlbAdamDiagMatrix_posDef`.
- `lem:ema-1` (`opt2022.tex:1764-1778`): `ema_eq_pow_mul_iff`, `ema_eq_pow_mul_of_zero_init`,
  `exists_counterexample_ema_init`.
- `sec:adam-derivation` (`opt2022.tex:1780-1853`): `adamRawWeight`, `adamRawDir`,
  `adamRawSecondMoment`, `adamRawStep`, `adamRawAccum`, `adamRawDistCand`, `adamEmaDir`,
  `adamEmaSecondMoment`, `adamEmaAccum`, `adamEmaSecondMoment_succ_eq`, `adamRawStep_succ_eq`,
  `adamRawStep_mul_weight_eq`, `adamEmaDir_succ_eq`, `adamEmaAccum_succ_eq`,
  `adamRawDistCand_eq`, `exists_counterexample_adamRawDistCand_unscaled`.
- `fig:abs` (`opt2022.tex:274-278`): `absSubgrad`, `abs_toy_dadaptation_verification`.
- Joint intended-domain witness across `thm:firstthm`, `thm:main_nonasymp`, `thm:gd-asym`,
  non-asymptotic gradient descent, and `thm:thm-adagrad`:
  `joint_dadaptation_intended_domain_witness`.

## Formalization Notes

- In `lem:ema-1` (`opt2022.tex:1777`, `arXiv:2301.07733v5`), the initial condition for the exact
  identity `uHat (k + 1) = c ^ k * (1 - c) * u (k + 1)` is stated as `uHat 0 = (1 - c) * u 0`
  rather than `c * uHat 0 = (1 - c) * u 0`. For `u 0 ≠ 0` and `c ≠ 1`, `uHat 0 = (1 - c) * u 0`
  gives `uHat 1 = c * (1 - c) * u 0 + (1 - c) * g 0` rather than `(1 - c) * (u 0 + g 0)`
  (`exists_counterexample_ema_init`). `ema_eq_pow_mul_iff` proves the exact equivalence with
  `c • uHat 0 = (1 - c) • u 0`, and `ema_eq_pow_mul_of_zero_init` confirms that zero initialization
  `u 0 = 0, uHat 0 = 0` (used in `alg:dlb-adam` and `sec:adam-derivation`) satisfies the identity
  without change.
- In `sec:adam-derivation` (`opt2022.tex:1830, 1846, 1852`, `arXiv:2301.07733v5`), substituting
  `s_k` via `uHat_{k+1} = β₂ ^ (k / 2) * (1 - √β₂) * s_{k+1}` at index `k` instead of `k + 1`
  omits one factor of `√β₂` (since `√β₂ * sHat_k = √β₂ ^ k * (1 - √β₂) * s_k`). Consequently,
  `√β₂ * rHat_{k+1} = √β₂ ^ k * (1 - √β₂) ^ 2 * r_{k+1}` (`adamEmaAccum_succ_eq`) and
  `r_{n+1} / |s_{n+1}| = √β₂ * rHat_{n+1} / ((1 - √β₂) * |sHat_{n+1}|)` (`adamRawDistCand_eq`),
  differing from the unscaled expression in `opt2022.tex:1852` by the constant factor `√β₂`
  (`exists_counterexample_adamRawDistCand_unscaled`).
-/

public section

open Finset Filter Asymptotics
open scoped InnerProductSpace NNReal Matrix

namespace Papers.arxiv_2301_07733

/-! ### SGD with D-Adaptation and primal-averaging momentum -/

section DAdaptedSGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Internal state tuple `(x, z, s, d, sumInner)` at iteration `k` of SGD with D-Adaptation,
where `sumInner = ∑ i < k, λ_i * ⟪g_i, s_i⟫_ℝ`. -/
private structure DlbSgdState (E : Type*) where
  x : E
  z : E
  s : E
  d : ℝ
  sumInner : ℝ

private noncomputable def dlbSgdRec (gSeq : ℕ → E) (γ : ℕ → ℝ) (β G : ℝ) (x₀ : E) (d₀ : ℝ) :
    ℕ → DlbSgdState E
  | 0 => ⟨x₀, x₀, 0, d₀, 0⟩
  | k + 1 =>
    let st := dlbSgdRec gSeq γ β G x₀ d₀ k
    let lam := st.d * γ k / G
    let sNext := st.s + lam • gSeq k
    let zNext := st.z - lam • gSeq k
    let xNext := β • st.x + (1 - β) • zNext
    let sumInnerNext := st.sumInner + lam * ⟪gSeq k, st.s⟫_ℝ
    ⟨xNext, zNext, sNext, max st.d ((2 * sumInnerNext) / ‖sNext‖), sumInnerNext⟩

section SgdDefsAndAPI

variable (gSeq : ℕ → E) (γ : ℕ → ℝ) (β G : ℝ) (x₀ : E) (d₀ : ℝ)

/-- Primal iterate `x_k` of SGD with D-Adaptation and primal-averaging momentum `β`. -/
noncomputable def dlbSgdIterate (k : ℕ) : E := (dlbSgdRec gSeq γ β G x₀ d₀ k).x

/-- Auxiliary anchor sequence `z_k` of SGD with D-Adaptation. -/
noncomputable def dlbSgdZ (k : ℕ) : E := (dlbSgdRec gSeq γ β G x₀ d₀ k).z

/-- Accumulated weighted gradient direction `s_k` of SGD with D-Adaptation. -/
noncomputable def dlbSgdDir (k : ℕ) : E := (dlbSgdRec gSeq γ β G x₀ d₀ k).s

/-- Distance lower-bound estimate `d_k` of SGD with D-Adaptation. -/
noncomputable def dlbSgdDistBound (k : ℕ) : ℝ := (dlbSgdRec gSeq γ β G x₀ d₀ k).d

/-- Step weight `λ_k = d_k * γ_k / G` of SGD with D-Adaptation. -/
noncomputable def dlbSgdWeight (k : ℕ) : ℝ := dlbSgdDistBound gSeq γ β G x₀ d₀ k * γ k / G

/-- Candidate distance estimate `dHat_{k+1} = 2 * (∑ i ≤ k, λ_i * ⟪g_i, s_i⟫) / ‖s_{k+1}‖` of
SGD with D-Adaptation. -/
noncomputable def dlbSgdDistCand (k : ℕ) : ℝ :=
  (2 * ∑ i ∈ range (k + 1),
      dlbSgdWeight gSeq γ β G x₀ d₀ i * ⟪gSeq i, dlbSgdDir gSeq γ β G x₀ d₀ i⟫_ℝ) /
    ‖dlbSgdDir gSeq γ β G x₀ d₀ (k + 1)‖

/-- Definitional unfolding of `dlbSgdWeight`. -/
theorem dlbSgdWeight_def (k : ℕ) :
    dlbSgdWeight gSeq γ β G x₀ d₀ k = dlbSgdDistBound gSeq γ β G x₀ d₀ k * γ k / G := by rfl

/-- Definitional unfolding of `dlbSgdDistCand`. -/
theorem dlbSgdDistCand_def (k : ℕ) :
    dlbSgdDistCand gSeq γ β G x₀ d₀ k =
      (2 * ∑ i ∈ range (k + 1),
          dlbSgdWeight gSeq γ β G x₀ d₀ i * ⟪gSeq i, dlbSgdDir gSeq γ β G x₀ d₀ i⟫_ℝ) /
        ‖dlbSgdDir gSeq γ β G x₀ d₀ (k + 1)‖ := by rfl

private lemma dlbSgdRec_sumInner (k : ℕ) :
    (dlbSgdRec gSeq γ β G x₀ d₀ k).sumInner =
      ∑ i ∈ range k,
        dlbSgdWeight gSeq γ β G x₀ d₀ i * ⟪gSeq i, dlbSgdDir gSeq γ β G x₀ d₀ i⟫_ℝ := by
  induction k with
  | zero => simp [dlbSgdRec]
  | succ m ih =>
    change (dlbSgdRec gSeq γ β G x₀ d₀ m).sumInner +
      ((dlbSgdRec gSeq γ β G x₀ d₀ m).d * γ m / G) *
        ⟪gSeq m, (dlbSgdRec gSeq γ β G x₀ d₀ m).s⟫_ℝ = _
    rw [ih, sum_range_succ]; rfl

/-- Initial iterate `dlbSgdIterate ... 0 = x₀`. -/
@[simp] theorem dlbSgdIterate_zero : dlbSgdIterate gSeq γ β G x₀ d₀ 0 = x₀ := by rfl

/-- Initial anchor point `dlbSgdZ ... 0 = x₀`. -/
@[simp] theorem dlbSgdZ_zero : dlbSgdZ gSeq γ β G x₀ d₀ 0 = x₀ := by rfl

/-- Initial direction `dlbSgdDir ... 0 = 0`. -/
@[simp] theorem dlbSgdDir_zero : dlbSgdDir gSeq γ β G x₀ d₀ 0 = 0 := by rfl

/-- Initial distance lower bound `dlbSgdDistBound ... 0 = d₀`. -/
@[simp] theorem dlbSgdDistBound_zero : dlbSgdDistBound gSeq γ β G x₀ d₀ 0 = d₀ := by rfl

/-- Direction update `s_{k+1} = s_k + λ_k • g_k` of SGD with D-Adaptation. -/
@[simp] theorem dlbSgdDir_succ (k : ℕ) :
    dlbSgdDir gSeq γ β G x₀ d₀ (k + 1) =
      dlbSgdDir gSeq γ β G x₀ d₀ k + dlbSgdWeight gSeq γ β G x₀ d₀ k • gSeq k := by
  rw [dlbSgdDir, dlbSgdRec]; rfl

/-- Anchor sequence update `z_{k+1} = z_k - λ_k • g_k` of SGD with D-Adaptation. -/
@[simp] theorem dlbSgdZ_succ (k : ℕ) :
    dlbSgdZ gSeq γ β G x₀ d₀ (k + 1) =
      dlbSgdZ gSeq γ β G x₀ d₀ k - dlbSgdWeight gSeq γ β G x₀ d₀ k • gSeq k := by
  rw [dlbSgdZ, dlbSgdRec]; rfl

/-- Primal-averaging momentum update `x_{k+1} = β • x_k + (1 - β) • z_{k+1}`. -/
@[simp] theorem dlbSgdIterate_succ (k : ℕ) :
    dlbSgdIterate gSeq γ β G x₀ d₀ (k + 1) =
      β • dlbSgdIterate gSeq γ β G x₀ d₀ k + (1 - β) • dlbSgdZ gSeq γ β G x₀ d₀ (k + 1) := by
  rw [dlbSgdIterate, dlbSgdZ, dlbSgdRec]; rfl

/-- Distance estimate update `d_{k+1} = max d_k dHat_{k+1}` of SGD with D-Adaptation. -/
@[simp] theorem dlbSgdDistBound_succ (k : ℕ) :
    dlbSgdDistBound gSeq γ β G x₀ d₀ (k + 1) =
      max (dlbSgdDistBound gSeq γ β G x₀ d₀ k) (dlbSgdDistCand gSeq γ β G x₀ d₀ k) := by
  rw [dlbSgdDistBound, dlbSgdRec, dlbSgdDistCand_def, dlbSgdDir_succ]
  have hsum :
      (dlbSgdRec gSeq γ β G x₀ d₀ k).sumInner +
          ((dlbSgdRec gSeq γ β G x₀ d₀ k).d * γ k / G) *
            ⟪gSeq k, (dlbSgdRec gSeq γ β G x₀ d₀ k).s⟫_ℝ =
        ∑ i ∈ range (k + 1),
          dlbSgdWeight gSeq γ β G x₀ d₀ i * ⟪gSeq i, dlbSgdDir gSeq γ β G x₀ d₀ i⟫_ℝ := by
    rw [dlbSgdRec_sumInner, sum_range_succ]; rfl
  dsimp only; rw [hsum]; rfl

/-- Stepwise monotonicity of `dlbSgdDistBound`: `d_k ≤ d_{k+1}`. -/
theorem dlbSgdDistBound_le_succ (k : ℕ) :
    dlbSgdDistBound gSeq γ β G x₀ d₀ k ≤ dlbSgdDistBound gSeq γ β G x₀ d₀ (k + 1) := by
  rw [dlbSgdDistBound_succ]; exact le_max_left _ _

/-- Global monotonicity of `dlbSgdDistBound`. -/
theorem dlbSgdDistBound_mono : Monotone (dlbSgdDistBound gSeq γ β G x₀ d₀) :=
  monotone_nat_of_le_succ (dlbSgdDistBound_le_succ gSeq γ β G x₀ d₀)

/-- Exact anchor-direction relation `z_k = x₀ - s_k` for SGD with D-Adaptation. -/
theorem dlbSgdZ_eq_sub_dlbSgdDir (k : ℕ) :
    dlbSgdZ gSeq γ β G x₀ d₀ k = x₀ - dlbSgdDir gSeq γ β G x₀ d₀ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [dlbSgdZ_succ, dlbSgdDir_succ, ih]; abel

/-- **Hyper-gradient numerator equivalence for SGD with D-Adaptation**: for any schedule `γ`,
`2 * ∑ i ≤ k, λ_i * ⟪g_i, s_i⟫ = ‖s_{k+1}‖ ^ 2 - ∑ i ≤ k, λ_i ^ 2 * ‖g_i‖ ^ 2`. -/
theorem dlbSgd_two_mul_sum_inner_eq (k : ℕ) :
    2 * ∑ i ∈ range (k + 1),
        dlbSgdWeight gSeq γ β G x₀ d₀ i * ⟪gSeq i, dlbSgdDir gSeq γ β G x₀ d₀ i⟫_ℝ =
      ‖dlbSgdDir gSeq γ β G x₀ d₀ (k + 1)‖ ^ 2 -
        ∑ i ∈ range (k + 1), dlbSgdWeight gSeq γ β G x₀ d₀ i ^ 2 * ‖gSeq i‖ ^ 2 := by
  have h := inner_sum_eq_of_const_step (γc := 1)
    (dlbSgdDir_zero gSeq γ β G x₀ d₀) (dlbSgdDir_succ gSeq γ β G x₀ d₀) k
  linarith

/-- **Candidate equivalence for SGD with D-Adaptation**: the hyper-gradient candidate
`dlbSgdDistCand` equals twice the norm-difference candidate `distCand` at unit scale
(in particular for the default constant schedule `γ = fun _ ↦ 1`). -/
theorem dlbSgdDistCand_eq_two_mul_distCand (k : ℕ) :
    dlbSgdDistCand gSeq γ β G x₀ d₀ k =
      2 * distCand (dlbSgdDir gSeq γ β G x₀ d₀) gSeq (fun _ ↦ 1)
        (dlbSgdWeight gSeq γ β G x₀ d₀) k := by
  rw [dlbSgdDistCand_def, dlbSgd_two_mul_sum_inner_eq, distCand_def]
  simp only [one_mul]
  by_cases hs : ‖dlbSgdDir gSeq γ β G x₀ d₀ (k + 1)‖ = 0
  · rw [hs]; simp
  · field_simp [hs]

end SgdDefsAndAPI

end DAdaptedSGD

/-! ### Adam with D-Adaptation -/

section DAdaptedAdam

/-- Internal state tuple `(x, m, v, s, r, d)` at iteration `k` of Adam with D-Adaptation on
`EuclideanSpace ℝ (Fin p)`. -/
private structure DlbAdamState (p : ℕ) where
  x : EuclideanSpace ℝ (Fin p)
  m : EuclideanSpace ℝ (Fin p)
  v : Fin p → ℝ
  s : EuclideanSpace ℝ (Fin p)
  r : ℝ
  d : ℝ

private noncomputable def dlbAdamRec {p : ℕ} (gSeq : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (β₁ β₂ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) : ℕ → DlbAdamState p
  | 0 => ⟨x₀, 0, fun _ ↦ 0, 0, 0, d₀⟩
  | k + 1 =>
    let st := dlbAdamRec gSeq γ β₁ β₂ ε x₀ d₀ k
    let gₖ := gSeq k
    let mNext := β₁ • st.m + ((1 - β₁) * st.d * γ k) • gₖ
    let vNext : Fin p → ℝ := fun i ↦ β₂ * st.v i + (1 - β₂) * (gₖ.ofLp i) ^ 2
    let aNext : Fin p → ℝ := fun i ↦ Real.sqrt (vNext i) + ε
    let xNext := st.x - diagInvApply aNext mNext
    let sNext := Real.sqrt β₂ • st.s + ((1 - Real.sqrt β₂) * st.d * γ k) • gₖ
    let rNext := Real.sqrt β₂ * st.r +
      (1 - Real.sqrt β₂) * st.d * γ k * ⟪gₖ, diagInvApply aNext st.s⟫_ℝ
    let dHat := rNext / ((1 - Real.sqrt β₂) * vecL1Norm sNext)
    ⟨xNext, mNext, vNext, sNext, rNext, max st.d dHat⟩

section AdamDefsAndAPI

variable {p : ℕ} (gSeq : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
  (β₁ β₂ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ)

/-- Iterate sequence `x_k` of Adam with D-Adaptation. -/
noncomputable def dlbAdamIterate (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (dlbAdamRec gSeq γ β₁ β₂ ε x₀ d₀ k).x

/-- First-moment exponential moving average `m_k` of Adam with D-Adaptation. -/
noncomputable def dlbAdamFirstMoment (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (dlbAdamRec gSeq γ β₁ β₂ ε x₀ d₀ k).m

/-- Coordinatewise second-moment exponential moving average `v_k : Fin p → ℝ` of Adam with
D-Adaptation. -/
noncomputable def dlbAdamSecondMoment (k : ℕ) : Fin p → ℝ :=
  (dlbAdamRec gSeq γ β₁ β₂ ε x₀ d₀ k).v

/-- Coordinatewise denominator `a_k i = √(v_k i) + ε` of Adam with D-Adaptation. -/
noncomputable def dlbAdamScale (k : ℕ) (i : Fin p) : ℝ :=
  Real.sqrt (dlbAdamSecondMoment gSeq γ β₁ β₂ ε x₀ d₀ k i) + ε

/-- Diagonal preconditioner matrix `A_k = \mathrm{diag}(\sqrt{v_k} + ε)` of Adam with
D-Adaptation. -/
noncomputable def dlbAdamDiagMatrix (k : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (dlbAdamScale gSeq γ β₁ β₂ ε x₀ d₀ k)

/-- Exponential moving average direction `s_k` of Adam with D-Adaptation. -/
noncomputable def dlbAdamDir (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (dlbAdamRec gSeq γ β₁ β₂ ε x₀ d₀ k).s

/-- Exponential moving average weighted inner-product accumulator `r_k` of Adam with
D-Adaptation. -/
noncomputable def dlbAdamAccum (k : ℕ) : ℝ :=
  (dlbAdamRec gSeq γ β₁ β₂ ε x₀ d₀ k).r

/-- Distance lower-bound estimate `d_k` of Adam with D-Adaptation. -/
noncomputable def dlbAdamDistBound (k : ℕ) : ℝ :=
  (dlbAdamRec gSeq γ β₁ β₂ ε x₀ d₀ k).d

/-- Candidate distance estimate `dHat_{k+1} = r_{k+1} / ((1 - √β₂) * ‖s_{k+1}‖₁)` of Adam with
D-Adaptation. -/
noncomputable def dlbAdamDistCand (k : ℕ) : ℝ :=
  dlbAdamAccum gSeq γ β₁ β₂ ε x₀ d₀ (k + 1) /
    ((1 - Real.sqrt β₂) * vecL1Norm (dlbAdamDir gSeq γ β₁ β₂ ε x₀ d₀ (k + 1)))

/-- Coordinate evaluation of `dlbAdamScale`. -/
@[simp] theorem dlbAdamScale_apply (k : ℕ) (i : Fin p) :
    dlbAdamScale gSeq γ β₁ β₂ ε x₀ d₀ k i =
      Real.sqrt (dlbAdamSecondMoment gSeq γ β₁ β₂ ε x₀ d₀ k i) + ε := by rfl

/-- Definitional unfolding of `dlbAdamDiagMatrix`. -/
theorem dlbAdamDiagMatrix_def (k : ℕ) :
    dlbAdamDiagMatrix gSeq γ β₁ β₂ ε x₀ d₀ k =
      Matrix.diagonal (dlbAdamScale gSeq γ β₁ β₂ ε x₀ d₀ k) := by rfl

/-- Definitional unfolding of `dlbAdamDistCand`. -/
theorem dlbAdamDistCand_def (k : ℕ) :
    dlbAdamDistCand gSeq γ β₁ β₂ ε x₀ d₀ k =
      dlbAdamAccum gSeq γ β₁ β₂ ε x₀ d₀ (k + 1) /
        ((1 - Real.sqrt β₂) * vecL1Norm (dlbAdamDir gSeq γ β₁ β₂ ε x₀ d₀ (k + 1))) := by rfl

/-- Initial iterate `dlbAdamIterate ... 0 = x₀`. -/
@[simp] theorem dlbAdamIterate_zero : dlbAdamIterate gSeq γ β₁ β₂ ε x₀ d₀ 0 = x₀ := by rfl

/-- Initial first moment `dlbAdamFirstMoment ... 0 = 0`. -/
@[simp] theorem dlbAdamFirstMoment_zero : dlbAdamFirstMoment gSeq γ β₁ β₂ ε x₀ d₀ 0 = 0 := by rfl

/-- Initial second moment `dlbAdamSecondMoment ... 0 i = 0`. -/
@[simp] theorem dlbAdamSecondMoment_zero (i : Fin p) :
    dlbAdamSecondMoment gSeq γ β₁ β₂ ε x₀ d₀ 0 i = 0 := by rfl

/-- Initial direction `dlbAdamDir ... 0 = 0`. -/
@[simp] theorem dlbAdamDir_zero : dlbAdamDir gSeq γ β₁ β₂ ε x₀ d₀ 0 = 0 := by rfl

/-- Initial accumulator `dlbAdamAccum ... 0 = 0`. -/
@[simp] theorem dlbAdamAccum_zero : dlbAdamAccum gSeq γ β₁ β₂ ε x₀ d₀ 0 = 0 := by rfl

/-- Initial distance lower bound `dlbAdamDistBound ... 0 = d₀`. -/
@[simp] theorem dlbAdamDistBound_zero : dlbAdamDistBound gSeq γ β₁ β₂ ε x₀ d₀ 0 = d₀ := by rfl

/-- First-moment recurrence `m_{k+1} = β₁ • m_k + ((1 - β₁) * d_k * γ_k) • g_k`. -/
@[simp] theorem dlbAdamFirstMoment_succ (k : ℕ) :
    dlbAdamFirstMoment gSeq γ β₁ β₂ ε x₀ d₀ (k + 1) =
      β₁ • dlbAdamFirstMoment gSeq γ β₁ β₂ ε x₀ d₀ k +
        ((1 - β₁) * dlbAdamDistBound gSeq γ β₁ β₂ ε x₀ d₀ k * γ k) • gSeq k := by
  rw [dlbAdamFirstMoment, dlbAdamRec]; rfl

/-- Coordinatewise second-moment recurrence `v_{k+1} i = β₂ * v_k i + (1 - β₂) * (g_k i) ^ 2`. -/
@[simp] theorem dlbAdamSecondMoment_succ (k : ℕ) (i : Fin p) :
    dlbAdamSecondMoment gSeq γ β₁ β₂ ε x₀ d₀ (k + 1) i =
      β₂ * dlbAdamSecondMoment gSeq γ β₁ β₂ ε x₀ d₀ k i + (1 - β₂) * ((gSeq k).ofLp i) ^ 2 := by
  rw [dlbAdamSecondMoment, dlbAdamRec]; rfl

/-- Iterate recurrence `x_{k+1} = x_k - A_{k+1}⁻¹ m_{k+1}` of Adam with D-Adaptation. -/
@[simp] theorem dlbAdamIterate_succ (k : ℕ) :
    dlbAdamIterate gSeq γ β₁ β₂ ε x₀ d₀ (k + 1) =
      dlbAdamIterate gSeq γ β₁ β₂ ε x₀ d₀ k -
        diagInvApply (dlbAdamScale gSeq γ β₁ β₂ ε x₀ d₀ (k + 1))
          (dlbAdamFirstMoment gSeq γ β₁ β₂ ε x₀ d₀ (k + 1)) := by
  rw [dlbAdamIterate, dlbAdamRec]; rfl

/-- Direction recurrence `s_{k+1} = √β₂ • s_k + ((1 - √β₂) * d_k * γ_k) • g_k` of Adam with
D-Adaptation. -/
@[simp] theorem dlbAdamDir_succ (k : ℕ) :
    dlbAdamDir gSeq γ β₁ β₂ ε x₀ d₀ (k + 1) =
      Real.sqrt β₂ • dlbAdamDir gSeq γ β₁ β₂ ε x₀ d₀ k +
        ((1 - Real.sqrt β₂) * dlbAdamDistBound gSeq γ β₁ β₂ ε x₀ d₀ k * γ k) • gSeq k := by
  rw [dlbAdamDir, dlbAdamRec]; rfl

/-- Weighted inner-product accumulator recurrence
`r_{k+1} = √β₂ * r_k + (1 - √β₂) * d_k * γ_k * ⟪g_k, A_{k+1}⁻¹ s_k⟫`. -/
@[simp] theorem dlbAdamAccum_succ (k : ℕ) :
    dlbAdamAccum gSeq γ β₁ β₂ ε x₀ d₀ (k + 1) =
      Real.sqrt β₂ * dlbAdamAccum gSeq γ β₁ β₂ ε x₀ d₀ k +
        (1 - Real.sqrt β₂) * dlbAdamDistBound gSeq γ β₁ β₂ ε x₀ d₀ k * γ k *
          ⟪gSeq k, diagInvApply (dlbAdamScale gSeq γ β₁ β₂ ε x₀ d₀ (k + 1))
            (dlbAdamDir gSeq γ β₁ β₂ ε x₀ d₀ k)⟫_ℝ := by
  rw [dlbAdamAccum, dlbAdamRec]; rfl

/-- Distance estimate update `d_{k+1} = max d_k dHat_{k+1}` of Adam with D-Adaptation. -/
@[simp] theorem dlbAdamDistBound_succ (k : ℕ) :
    dlbAdamDistBound gSeq γ β₁ β₂ ε x₀ d₀ (k + 1) =
      max (dlbAdamDistBound gSeq γ β₁ β₂ ε x₀ d₀ k)
        (dlbAdamDistCand gSeq γ β₁ β₂ ε x₀ d₀ k) := by
  rw [dlbAdamDistBound, dlbAdamDistCand_def, dlbAdamAccum, dlbAdamDir, dlbAdamRec]; rfl

/-- Stepwise monotonicity of `dlbAdamDistBound`: `d_k ≤ d_{k+1}`. -/
theorem dlbAdamDistBound_le_succ (k : ℕ) :
    dlbAdamDistBound gSeq γ β₁ β₂ ε x₀ d₀ k ≤
      dlbAdamDistBound gSeq γ β₁ β₂ ε x₀ d₀ (k + 1) := by
  rw [dlbAdamDistBound_succ]; exact le_max_left _ _

/-- Global monotonicity of `dlbAdamDistBound`. -/
theorem dlbAdamDistBound_mono : Monotone (dlbAdamDistBound gSeq γ β₁ β₂ ε x₀ d₀) :=
  monotone_nat_of_le_succ (dlbAdamDistBound_le_succ gSeq γ β₁ β₂ ε x₀ d₀)

end AdamDefsAndAPI

/-- Strict positivity of `dlbAdamScale` for any damping `ε > 0`. -/
theorem dlbAdamScale_pos {p : ℕ} (gSeq : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ)
    (i : Fin p) :
    0 < dlbAdamScale gSeq γ β₁ β₂ ε x₀ d₀ k i := by
  rw [dlbAdamScale_apply]
  positivity [Real.sqrt_nonneg (dlbAdamSecondMoment gSeq γ β₁ β₂ ε x₀ d₀ k i)]

/-- Positive definiteness of the diagonal preconditioner `dlbAdamDiagMatrix` for `ε > 0`, and
compatibility of its matrix inverse with `diagInvApply`. -/
theorem dlbAdamDiagMatrix_posDef {p : ℕ} (gSeq : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) (k : ℕ) :
    (dlbAdamDiagMatrix gSeq γ β₁ β₂ ε x₀ d₀ k).PosDef ∧
      ∀ v : EuclideanSpace ℝ (Fin p),
        (dlbAdamDiagMatrix gSeq γ β₁ β₂ ε x₀ d₀ k)⁻¹ *ᵥ WithLp.ofLp v =
          WithLp.ofLp (diagInvApply (dlbAdamScale gSeq γ β₁ β₂ ε x₀ d₀ k) v) := by
  rw [dlbAdamDiagMatrix_def, Matrix.posDef_diagonal_iff]
  have hpos := dlbAdamScale_pos gSeq γ β₁ β₂ hε x₀ d₀ k
  exact ⟨hpos, inv_diagonal_mulVec_eq_diagInvApply (fun i ↦ (hpos i).ne')⟩

end DAdaptedAdam

/-! ### Exponential moving average lemma and 1D Adam weight derivation -/

section AdamEMADerivation

section GeneralEMALemma

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Exact exponential moving average equivalence**: for `c > 0` and vector sequences `u, uHat`
satisfying `u (k + 1) = u k + (c ^ k)⁻¹ • g k` and `uHat (k + 1) = c • uHat k + (1 - c) • g k`,
the scaling identity `uHat (k + 1) = (c ^ k * (1 - c)) • u (k + 1)` holds for all `k` if and only
if the initial states satisfy `c • uHat 0 = (1 - c) • u 0`. -/
theorem ema_eq_pow_mul_iff {c : ℝ} (hc : 0 < c) {g u uHat : ℕ → E}
    (hu : ∀ k, u (k + 1) = u k + (c ^ k)⁻¹ • g k)
    (huHat : ∀ k, uHat (k + 1) = c • uHat k + (1 - c) • g k) :
    (∀ k, uHat (k + 1) = (c ^ k * (1 - c)) • u (k + 1)) ↔ c • uHat 0 = (1 - c) • u 0 := by
  constructor
  · intro h
    have h0 := h 0
    rw [huHat 0, hu 0, pow_zero, one_mul, inv_one, one_smul, smul_add] at h0
    exact add_right_cancel h0
  · intro hinit k
    induction k with
    | zero =>
      rw [huHat 0, hu 0, pow_zero, one_mul, inv_one, one_smul, smul_add, hinit]
    | succ m ih =>
      have hpow_ne : c ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hc.ne'
      rw [huHat (m + 1), ih, hu (m + 1), smul_add, smul_smul, smul_smul]
      have h1 : c * (c ^ m * (1 - c)) = c ^ (m + 1) * (1 - c) := by rw [pow_succ']; ring
      have h2 : c ^ (m + 1) * (1 - c) * (c ^ (m + 1))⁻¹ = 1 - c := by field_simp [hpow_ne]
      rw [h1, h2]

/-- **Zero-initialization exponential moving average identity**: when `u 0 = 0` and `uHat 0 = 0`,
`uHat (k + 1) = (c ^ k * (1 - c)) • u (k + 1)` holds for every `k`. -/
theorem ema_eq_pow_mul_of_zero_init {c : ℝ} (hc : 0 < c) {g u uHat : ℕ → E}
    (hu : ∀ k, u (k + 1) = u k + (c ^ k)⁻¹ • g k)
    (huHat : ∀ k, uHat (k + 1) = c • uHat k + (1 - c) • g k)
    (hu0 : u 0 = 0) (huHat0 : uHat 0 = 0) (k : ℕ) :
    uHat (k + 1) = (c ^ k * (1 - c)) • u (k + 1) :=
  (ema_eq_pow_mul_iff hc hu huHat).mpr (by simp [hu0, huHat0]) k

/-- **Counterexample to the unscaled nonzero initial condition**: for `c = 1 / 2 > 0`, `g ≡ 0`,
`u ≡ 1`, and `uHat k = (1 / 2) ^ (k + 1)`, both recurrences and `uHat 0 = (1 - c) * u 0` hold, yet
`uHat 1 = 1 / 4 ≠ 1 / 2 = c ^ 0 * (1 - c) * u 1`. -/
theorem exists_counterexample_ema_init :
    ∃ (c : ℝ) (g u uHat : ℕ → ℝ),
      0 < c ∧
      (∀ k, u (k + 1) = u k + (c ^ k)⁻¹ * g k) ∧
      (∀ k, uHat (k + 1) = c * uHat k + (1 - c) * g k) ∧
      uHat 0 = (1 - c) * u 0 ∧
      uHat 1 ≠ c ^ 0 * (1 - c) * u 1 := by
  refine ⟨1 / 2, fun _ ↦ 0, fun _ ↦ 1, fun k ↦ (1 / 2 : ℝ) ^ (k + 1), by norm_num,
    fun _ ↦ by simp, fun k ↦ ?_, by norm_num, by norm_num⟩
  dsimp only; ring

end GeneralEMALemma

/-- Unweighted geometric growth weight `λ_k = (√β₂ ^ k)⁻¹` for the 1D Adam derivation. -/
noncomputable def adamRawWeight (β₂ : ℝ) (k : ℕ) : ℝ := (Real.sqrt β₂ ^ k)⁻¹

/-- Definitional unfolding of `adamRawWeight`. -/
theorem adamRawWeight_def (β₂ : ℝ) (k : ℕ) : adamRawWeight β₂ k = (Real.sqrt β₂ ^ k)⁻¹ := by rfl

/-- Unweighted accumulated direction `s_k` with `s_0 = 0` and `s_{k+1} = s_k + λ_k * g_k`. -/
noncomputable def adamRawDir (β₂ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => adamRawDir β₂ g k + adamRawWeight β₂ k * g k

/-- Unweighted second-moment sum `v_k` with `v_0 = 0` and `v_{k+1} = v_k + λ_k ^ 2 * g_k ^ 2`. -/
noncomputable def adamRawSecondMoment (β₂ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => adamRawSecondMoment β₂ g k + adamRawWeight β₂ k ^ 2 * g k ^ 2

/-- Normalized step factor `γ_k = 1 / √((1 - β₂) * v_k)` for the unweighted Adam derivation. -/
noncomputable def adamRawStep (β₂ : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 / Real.sqrt ((1 - β₂) * adamRawSecondMoment β₂ g k)

/-- Definitional unfolding of `adamRawStep`. -/
theorem adamRawStep_def (β₂ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    adamRawStep β₂ g k = 1 / Real.sqrt ((1 - β₂) * adamRawSecondMoment β₂ g k) := by rfl

/-- Unweighted weighted-inner-product sum `r_k` with `r_0 = 0` and
`r_{k+1} = r_k + γ_{k+1} * λ_k * (g_k * s_k)`. -/
noncomputable def adamRawAccum (β₂ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      adamRawAccum β₂ g k +
        adamRawStep β₂ g (k + 1) * adamRawWeight β₂ k * (g k * adamRawDir β₂ g k)

/-- Unweighted candidate distance lower bound `dHat_{n+1} = r_{n+1} / |s_{n+1}|`. -/
noncomputable def adamRawDistCand (β₂ : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  adamRawAccum β₂ g (n + 1) / |adamRawDir β₂ g (n + 1)|

/-- Definitional unfolding of `adamRawDistCand`. -/
theorem adamRawDistCand_def (β₂ : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    adamRawDistCand β₂ g n = adamRawAccum β₂ g (n + 1) / |adamRawDir β₂ g (n + 1)| := by rfl

/-- Exponential moving average direction `sHat_k` with `sHat_0 = 0` and
`sHat_{k+1} = √β₂ * sHat_k + (1 - √β₂) * g_k`. -/
noncomputable def adamEmaDir (β₂ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Real.sqrt β₂ * adamEmaDir β₂ g k + (1 - Real.sqrt β₂) * g k

/-- Exponential moving average second moment `vHat_k` with `vHat_0 = 0` and
`vHat_{k+1} = β₂ * vHat_k + (1 - β₂) * g_k ^ 2`. -/
noncomputable def adamEmaSecondMoment (β₂ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => β₂ * adamEmaSecondMoment β₂ g k + (1 - β₂) * g k ^ 2

/-- Exponential moving average weighted inner-product accumulator `rHat_k` with `rHat_0 = 0` and
`rHat_{k+1} = √β₂ * rHat_k + (1 - √β₂) * (1 / √vHat_{k+1}) * (g_k * sHat_k)`. -/
noncomputable def adamEmaAccum (β₂ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      Real.sqrt β₂ * adamEmaAccum β₂ g k +
        (1 - Real.sqrt β₂) * (1 / Real.sqrt (adamEmaSecondMoment β₂ g (k + 1))) *
          (g k * adamEmaDir β₂ g k)

/-- Zero initialization of `adamRawDir`. -/
@[simp] theorem adamRawDir_zero (β₂ : ℝ) (g : ℕ → ℝ) : adamRawDir β₂ g 0 = 0 := by rfl

/-- Step recurrence of `adamRawDir`. -/
@[simp] theorem adamRawDir_succ (β₂ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    adamRawDir β₂ g (k + 1) = adamRawDir β₂ g k + adamRawWeight β₂ k * g k := by rfl

/-- Zero initialization of `adamRawSecondMoment`. -/
@[simp] theorem adamRawSecondMoment_zero (β₂ : ℝ) (g : ℕ → ℝ) :
    adamRawSecondMoment β₂ g 0 = 0 := by rfl

/-- Step recurrence of `adamRawSecondMoment`. -/
@[simp] theorem adamRawSecondMoment_succ (β₂ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    adamRawSecondMoment β₂ g (k + 1) =
      adamRawSecondMoment β₂ g k + adamRawWeight β₂ k ^ 2 * g k ^ 2 := by rfl

/-- Zero initialization of `adamRawAccum`. -/
@[simp] theorem adamRawAccum_zero (β₂ : ℝ) (g : ℕ → ℝ) : adamRawAccum β₂ g 0 = 0 := by rfl

/-- Step recurrence of `adamRawAccum`. -/
@[simp] theorem adamRawAccum_succ (β₂ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    adamRawAccum β₂ g (k + 1) =
      adamRawAccum β₂ g k +
        adamRawStep β₂ g (k + 1) * adamRawWeight β₂ k * (g k * adamRawDir β₂ g k) := by rfl

/-- Zero initialization of `adamEmaDir`. -/
@[simp] theorem adamEmaDir_zero (β₂ : ℝ) (g : ℕ → ℝ) : adamEmaDir β₂ g 0 = 0 := by rfl

/-- Step recurrence of `adamEmaDir`. -/
@[simp] theorem adamEmaDir_succ (β₂ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    adamEmaDir β₂ g (k + 1) =
      Real.sqrt β₂ * adamEmaDir β₂ g k + (1 - Real.sqrt β₂) * g k := by rfl

/-- Zero initialization of `adamEmaSecondMoment`. -/
@[simp] theorem adamEmaSecondMoment_zero (β₂ : ℝ) (g : ℕ → ℝ) :
    adamEmaSecondMoment β₂ g 0 = 0 := by rfl

/-- Step recurrence of `adamEmaSecondMoment`. -/
@[simp] theorem adamEmaSecondMoment_succ (β₂ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    adamEmaSecondMoment β₂ g (k + 1) =
      β₂ * adamEmaSecondMoment β₂ g k + (1 - β₂) * g k ^ 2 := by rfl

/-- Zero initialization of `adamEmaAccum`. -/
@[simp] theorem adamEmaAccum_zero (β₂ : ℝ) (g : ℕ → ℝ) : adamEmaAccum β₂ g 0 = 0 := by rfl

/-- Step recurrence of `adamEmaAccum`. -/
@[simp] theorem adamEmaAccum_succ (β₂ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    adamEmaAccum β₂ g (k + 1) =
      Real.sqrt β₂ * adamEmaAccum β₂ g k +
        (1 - Real.sqrt β₂) * (1 / Real.sqrt (adamEmaSecondMoment β₂ g (k + 1))) *
          (g k * adamEmaDir β₂ g k) := by rfl

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih, pow_succ]

private lemma adamRawWeight_sq {β₂ : ℝ} (hβ₂ : 0 ≤ β₂) (k : ℕ) :
    adamRawWeight β₂ k ^ 2 = (β₂ ^ k)⁻¹ := by
  rw [adamRawWeight_def, inv_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hβ₂]

/-- **Second-moment EMA scaling identity**: for `0 < β₂`,
`vHat_{k+1} = β₂ ^ k * (1 - β₂) * v_{k+1}`. -/
theorem adamEmaSecondMoment_succ_eq {β₂ : ℝ} (hβ₂ : 0 < β₂) (g : ℕ → ℝ) (k : ℕ) :
    adamEmaSecondMoment β₂ g (k + 1) = β₂ ^ k * (1 - β₂) * adamRawSecondMoment β₂ g (k + 1) := by
  have hu : ∀ m, adamRawSecondMoment β₂ g (m + 1) =
      adamRawSecondMoment β₂ g m + (β₂ ^ m)⁻¹ • (g m ^ 2) := fun m ↦ by
    rw [adamRawSecondMoment_succ, adamRawWeight_sq hβ₂.le m, smul_eq_mul]
  have huHat : ∀ m, adamEmaSecondMoment β₂ g (m + 1) =
      β₂ • adamEmaSecondMoment β₂ g m + (1 - β₂) • (g m ^ 2) := fun m ↦ by simp [smul_eq_mul]
  simpa [smul_eq_mul] using ema_eq_pow_mul_of_zero_init hβ₂ hu huHat rfl rfl k

private lemma adamRawStep_succ_eq_uncond {β₂ : ℝ} (hβ₂_pos : 0 < β₂) (g : ℕ → ℝ) (k : ℕ) :
    adamRawStep β₂ g (k + 1) =
      Real.sqrt β₂ ^ k / Real.sqrt (adamEmaSecondMoment β₂ g (k + 1)) := by
  have hpow_pos : 0 < Real.sqrt β₂ ^ k := pow_pos (Real.sqrt_pos.mpr hβ₂_pos) k
  calc adamRawStep β₂ g (k + 1)
      = 1 / Real.sqrt ((1 - β₂) * adamRawSecondMoment β₂ g (k + 1)) := adamRawStep_def _ _ _
    _ = (Real.sqrt β₂ ^ k * 1) /
          (Real.sqrt β₂ ^ k * Real.sqrt ((1 - β₂) * adamRawSecondMoment β₂ g (k + 1))) :=
        (mul_div_mul_left 1 _ hpow_pos.ne').symm
    _ = Real.sqrt β₂ ^ k / Real.sqrt (adamEmaSecondMoment β₂ g (k + 1)) := by
        rw [mul_one, ← sqrt_pow_eq hβ₂_pos.le k, ← Real.sqrt_mul (pow_nonneg hβ₂_pos.le k),
          show β₂ ^ k * ((1 - β₂) * adamRawSecondMoment β₂ g (k + 1)) =
            β₂ ^ k * (1 - β₂) * adamRawSecondMoment β₂ g (k + 1) by ring,
          ← adamEmaSecondMoment_succ_eq hβ₂_pos g k]

/-- **Normalized step identity**: when `0 < β₂ < 1` and `vHat_{k+1} > 0`, both `(1 - β₂) * v_{k+1}`
and `vHat_{k+1}` are strictly positive and `γ_{k+1} = √β₂ ^ k / √vHat_{k+1}`. -/
theorem adamRawStep_succ_eq {β₂ : ℝ} (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1) {g : ℕ → ℝ} {k : ℕ}
    (hv : 0 < adamEmaSecondMoment β₂ g (k + 1)) :
    adamRawStep β₂ g (k + 1) =
      Real.sqrt β₂ ^ k / Real.sqrt (adamEmaSecondMoment β₂ g (k + 1)) := by
  have h1 : 0 < 1 - β₂ := sub_pos.mpr hβ₂_lt
  have hpow_pos : 0 < β₂ ^ k := pow_pos hβ₂_pos k
  have hv_eq := adamEmaSecondMoment_succ_eq hβ₂_pos g k
  have hraw_pos : 0 < (1 - β₂) * adamRawSecondMoment β₂ g (k + 1) :=
    pos_of_mul_pos_right (by linarith) hpow_pos.le
  have hraw : (1 - β₂) * adamRawSecondMoment β₂ g (k + 1) =
      adamEmaSecondMoment β₂ g (k + 1) / β₂ ^ k := by field_simp [hpow_pos.ne']; linarith
  have hsqrt_raw_ne : Real.sqrt ((1 - β₂) * adamRawSecondMoment β₂ g (k + 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr hraw_pos).ne'
  rw [adamRawStep_def, one_div]
  apply mul_left_cancel₀ hsqrt_raw_ne
  rw [mul_inv_cancel₀ hsqrt_raw_ne, hraw, Real.sqrt_div hv.le, sqrt_pow_eq hβ₂_pos.le k]
  field_simp [(Real.sqrt_pos.mpr hv).ne', (pow_pos (Real.sqrt_pos.mpr hβ₂_pos) k).ne']

/-- **Normalized update cancellation**: when `0 < β₂ < 1` and `vHat_{k+1} > 0`, the product
`γ_{k+1} * λ_k * g_k` simplifies to `g_k / √vHat_{k+1}`. -/
theorem adamRawStep_mul_weight_eq {β₂ : ℝ} (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1) {g : ℕ → ℝ}
    {k : ℕ} (hv : 0 < adamEmaSecondMoment β₂ g (k + 1)) :
    adamRawStep β₂ g (k + 1) * adamRawWeight β₂ k * g k =
      g k / Real.sqrt (adamEmaSecondMoment β₂ g (k + 1)) := by
  rw [adamRawStep_succ_eq hβ₂_pos hβ₂_lt hv, adamRawWeight_def]
  field_simp [pow_ne_zero k (Real.sqrt_pos.mpr hβ₂_pos).ne', (Real.sqrt_pos.mpr hv).ne']

/-- **Direction EMA scaling identity**: for `0 < β₂`,
`sHat_{k+1} = √β₂ ^ k * (1 - √β₂) * s_{k+1}`. -/
theorem adamEmaDir_succ_eq {β₂ : ℝ} (hβ₂_pos : 0 < β₂) (g : ℕ → ℝ) (k : ℕ) :
    adamEmaDir β₂ g (k + 1) =
      Real.sqrt β₂ ^ k * (1 - Real.sqrt β₂) * adamRawDir β₂ g (k + 1) := by
  have hc : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂_pos
  have hu : ∀ m, adamRawDir β₂ g (m + 1) =
      adamRawDir β₂ g m + (Real.sqrt β₂ ^ m)⁻¹ • g m := fun m ↦ by
    simp [adamRawWeight_def, smul_eq_mul]
  have huHat : ∀ m, adamEmaDir β₂ g (m + 1) =
      Real.sqrt β₂ • adamEmaDir β₂ g m + (1 - Real.sqrt β₂) • g m := fun m ↦ by
    simp [smul_eq_mul]
  simpa [smul_eq_mul] using ema_eq_pow_mul_of_zero_init hc hu huHat rfl rfl k

private lemma sqrt_mul_adamEmaDir_eq {β₂ : ℝ} (hβ₂_pos : 0 < β₂) (g : ℕ → ℝ) (k : ℕ) :
    Real.sqrt β₂ * adamEmaDir β₂ g k =
      Real.sqrt β₂ ^ k * (1 - Real.sqrt β₂) * adamRawDir β₂ g k := by
  cases k with
  | zero => simp
  | succ m => rw [adamEmaDir_succ_eq hβ₂_pos g m, pow_succ']; ring

/-- **Weighted inner-product accumulator EMA scaling identity**: for `0 < β₂ < 1`,
`√β₂ * rHat_{k+1} = √β₂ ^ k * (1 - √β₂) ^ 2 * r_{k+1}`. -/
theorem adamEmaAccum_succ_eq {β₂ : ℝ} (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1) (g : ℕ → ℝ) (k : ℕ) :
    Real.sqrt β₂ * adamEmaAccum β₂ g (k + 1) =
      Real.sqrt β₂ ^ k * (1 - Real.sqrt β₂) ^ 2 * adamRawAccum β₂ g (k + 1) := by
  set c := Real.sqrt β₂
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hβ₂_pos
  have hc_lt : c < 1 := by simpa [c] using Real.sqrt_lt_sqrt hβ₂_pos.le hβ₂_lt
  have h1c_ne : 1 - c ≠ 0 := (sub_pos.mpr hc_lt).ne'
  let h : ℕ → ℝ := fun m ↦
    (1 / Real.sqrt (adamEmaSecondMoment β₂ g (m + 1))) * (g m * adamEmaDir β₂ g m)
  let rPrime : ℕ → ℝ := fun m ↦ c⁻¹ * (1 - c) * adamRawAccum β₂ g m
  have hu : ∀ m, rPrime (m + 1) = rPrime m + (c ^ m)⁻¹ • h m := by
    intro m
    simp only [smul_eq_mul]; dsimp [rPrime, h]
    rw [adamRawAccum_succ, mul_add]
    congr 1
    have hpow_ne : c ^ m ≠ 0 := pow_ne_zero m hc_pos.ne'
    have hs_raw : (1 - c) * adamRawDir β₂ g m = (c ^ m)⁻¹ * (c * adamEmaDir β₂ g m) := by
      have hs_eq := sqrt_mul_adamEmaDir_eq hβ₂_pos g m
      change c * adamEmaDir β₂ g m = c ^ m * (1 - c) * adamRawDir β₂ g m at hs_eq
      rw [hs_eq]; field_simp [hpow_ne]
    have hstep_wt : adamRawStep β₂ g (m + 1) * adamRawWeight β₂ m =
        1 / Real.sqrt (adamEmaSecondMoment β₂ g (m + 1)) := by
      have hstep := adamRawStep_succ_eq_uncond hβ₂_pos g m
      change adamRawStep β₂ g (m + 1) =
        c ^ m / Real.sqrt (adamEmaSecondMoment β₂ g (m + 1)) at hstep
      have hwt : adamRawWeight β₂ m = (c ^ m)⁻¹ := rfl
      rw [hstep, hwt]; field_simp [hpow_ne]
    calc c⁻¹ * (1 - c) *
            (adamRawStep β₂ g (m + 1) * adamRawWeight β₂ m * (g m * adamRawDir β₂ g m))
        = (adamRawStep β₂ g (m + 1) * adamRawWeight β₂ m) *
            (g m * (c⁻¹ * ((1 - c) * adamRawDir β₂ g m))) := by ring
      _ = (1 / Real.sqrt (adamEmaSecondMoment β₂ g (m + 1))) *
            (g m * (c⁻¹ * ((c ^ m)⁻¹ * (c * adamEmaDir β₂ g m)))) := by rw [hstep_wt, hs_raw]
      _ = (c ^ m)⁻¹ *
            (1 / Real.sqrt (adamEmaSecondMoment β₂ g (m + 1)) * (g m * adamEmaDir β₂ g m)) := by
            field_simp [hc_pos.ne', hpow_ne]
  have huHat : ∀ m, adamEmaAccum β₂ g (m + 1) =
      c • adamEmaAccum β₂ g m + (1 - c) • h m := fun m ↦ by
    simp only [smul_eq_mul]; dsimp [h]; rw [adamEmaAccum_succ]; ring
  have hema := ema_eq_pow_mul_of_zero_init hc_pos hu huHat (by simp [rPrime]) rfl k
  have hr_recover : adamRawAccum β₂ g (k + 1) = c / (1 - c) * rPrime (k + 1) := by
    dsimp [rPrime]; field_simp [hc_pos.ne', h1c_ne]
  simp only [smul_eq_mul] at hema
  rw [hema, hr_recover]; field_simp [hc_pos.ne', h1c_ne]

/-- **Candidate distance estimate EMA identity**: for `0 < β₂ < 1` and `s_{n+1} ≠ 0`,
`adamRawDistCand β₂ g n = √β₂ * rHat_{n+1} / ((1 - √β₂) * |sHat_{n+1}|)`. -/
theorem adamRawDistCand_eq {β₂ : ℝ} (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1) {g : ℕ → ℝ} {n : ℕ}
    (hs : adamRawDir β₂ g (n + 1) ≠ 0) :
    adamRawDistCand β₂ g n =
      Real.sqrt β₂ * adamEmaAccum β₂ g (n + 1) /
        ((1 - Real.sqrt β₂) * |adamEmaDir β₂ g (n + 1)|) := by
  have hc_pos : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂_pos
  have hc_lt : Real.sqrt β₂ < 1 := by simpa using Real.sqrt_lt_sqrt hβ₂_pos.le hβ₂_lt
  have h1c_pos : 0 < 1 - Real.sqrt β₂ := sub_pos.mpr hc_lt
  have hpow_pos : 0 < Real.sqrt β₂ ^ n := pow_pos hc_pos n
  have habs_ema :
      |adamEmaDir β₂ g (n + 1)| =
        Real.sqrt β₂ ^ n * (1 - Real.sqrt β₂) * |adamRawDir β₂ g (n + 1)| := by
    rw [adamEmaDir_succ_eq hβ₂_pos g n, abs_mul, abs_of_pos (mul_pos hpow_pos h1c_pos)]
  rw [adamRawDistCand_def, adamEmaAccum_succ_eq hβ₂_pos hβ₂_lt g n, habs_ema]
  field_simp [hpow_pos.ne', h1c_pos.ne', abs_ne_zero.mpr hs]

/-- **Counterexample to the unscaled Adam candidate expression**: at `β₂ = 1 / 4`, `g 0 = 1`,
`g 1 = 1`, and `n = 1` (with `vHat_1 > 0`, `vHat_2 > 0`, `s_2 ≠ 0`, and `sHat_2 ≠ 0`),
`rHat_2 / ((1 - √β₂) * |sHat_2|)` equals `2 * adamRawDistCand β₂ g 1` and strictly differs from
`adamRawDistCand β₂ g 1`. -/
theorem exists_counterexample_adamRawDistCand_unscaled :
    ∃ (β₂ : ℝ) (g : ℕ → ℝ) (n : ℕ),
      0 < β₂ ∧ β₂ < 1 ∧
      0 < adamEmaSecondMoment β₂ g 1 ∧
      0 < adamEmaSecondMoment β₂ g 2 ∧
      adamRawDir β₂ g (n + 1) ≠ 0 ∧
      adamEmaDir β₂ g (n + 1) ≠ 0 ∧
      adamRawDistCand β₂ g n ≠
        adamEmaAccum β₂ g (n + 1) / ((1 - Real.sqrt β₂) * |adamEmaDir β₂ g (n + 1)|) := by
  let β₂ : ℝ := 1 / 4
  let g : ℕ → ℝ := fun _ ↦ 1
  have hsqrt : Real.sqrt β₂ = 1 / 2 := by
    dsimp [β₂]; rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw0 : adamRawWeight β₂ 0 = 1 := by simp [adamRawWeight_def]
  have hw1 : adamRawWeight β₂ 1 = 2 := by rw [adamRawWeight_def, pow_one, hsqrt]; norm_num
  have hs1 : adamRawDir β₂ g 1 = 1 := by simp [g, hw0]
  have hs2 : adamRawDir β₂ g 2 = 3 := by rw [adamRawDir_succ β₂ g 1, hs1, hw1]; dsimp [g]; norm_num
  have hse1 : adamEmaDir β₂ g 1 = 1 / 2 := by simp [g, hsqrt]; norm_num
  have hse2 : adamEmaDir β₂ g 2 = 3 / 4 := by
    rw [adamEmaDir_succ β₂ g 1, hse1, hsqrt]; dsimp [g]; norm_num
  have hve1 : adamEmaSecondMoment β₂ g 1 = 3 / 4 := by simp [β₂, g]; norm_num
  have hve2 : adamEmaSecondMoment β₂ g 2 = 15 / 16 := by
    rw [adamEmaSecondMoment_succ β₂ g 1, hve1]; dsimp [β₂, g]; norm_num
  have hr2_pos : 0 < adamRawAccum β₂ g 2 := by
    rw [adamRawAccum_succ β₂ g 1, show adamRawAccum β₂ g 1 = 0 by simp, zero_add, hs1, hw1]
    have hstep2 : adamRawStep β₂ g 2 = (1 / 2 : ℝ) / Real.sqrt (15 / 16 : ℝ) := by
      have h := adamRawStep_succ_eq (by norm_num : (0 : ℝ) < β₂) (by norm_num : β₂ < 1)
        (k := 1) (by rw [hve2]; norm_num)
      rwa [pow_one, hsqrt, hve2] at h
    change 0 < adamRawStep β₂ g 2 * 2 * (g 1 * 1)
    rw [hstep2]; dsimp [g]; positivity
  have hcand_pos : 0 < adamRawDistCand β₂ g 1 := by
    rw [adamRawDistCand_def]; change 0 < adamRawAccum β₂ g 2 / |adamRawDir β₂ g 2|
    rw [hs2]; positivity
  refine ⟨β₂, g, 1, by norm_num, by norm_num, by rw [hve1]; norm_num, by rw [hve2]; norm_num,
    by change adamRawDir β₂ g 2 ≠ 0; rw [hs2]; norm_num,
    by change adamEmaDir β₂ g 2 ≠ 0; rw [hse2]; norm_num, ?_⟩
  have hrep := adamRawDistCand_eq (β₂ := β₂) (g := g) (n := 1)
    (by norm_num) (by norm_num) (by change adamRawDir β₂ g 2 ≠ 0; rw [hs2]; norm_num)
  rw [hsqrt] at hrep ⊢
  intro heq
  change adamRawDistCand β₂ g 1 =
    (1 / 2 : ℝ) * adamEmaAccum β₂ g 2 / ((1 - (1 / 2 : ℝ)) * |adamEmaDir β₂ g 2|) at hrep
  rw [mul_div_assoc] at hrep
  change adamRawDistCand β₂ g 1 =
    adamEmaAccum β₂ g 2 / ((1 - (1 / 2 : ℝ)) * |adamEmaDir β₂ g 2|) at heq
  linarith

end AdamEMADerivation

/-! ### Intended-domain joint 2D non-vacuity witness and 1D toy verification -/

section Witnesses

/-- Euclidean norm objective `f x = ‖x‖` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def euclidNormObj {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : ℝ := ‖x‖

/-- Canonical Hilbert subgradient selector `g x = 0` at `0` and `(‖x‖⁻¹) • x` for `x ≠ 0` of
`euclidNormObj`. -/
noncomputable def euclidNormSubgrad {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  by classical exact if x = 0 then 0 else (‖x‖⁻¹) • x

/-- Initial point `x₀ = (3, 4)` in `EuclideanSpace ℝ (Fin 2)` with Euclidean norm `5` and `ℓ_∞`
norm `4`. -/
noncomputable def witnessInit2D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]

/-- Definitional unfolding of `euclidNormObj`. -/
theorem euclidNormObj_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : euclidNormObj x = ‖x‖ := by rfl

/-- Definitional unfolding of `euclidNormSubgrad`. -/
theorem euclidNormSubgrad_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    euclidNormSubgrad x = by classical exact if x = 0 then 0 else (‖x‖⁻¹) • x := by rfl

/-- Definitional unfolding of `witnessInit2D`. -/
theorem witnessInit2D_def : witnessInit2D = WithLp.toLp 2 ![3, 4] := by rfl

private lemma convexOn_euclidNormObj (p : ℕ) :
    ConvexOn ℝ Set.univ (euclidNormObj (p := p)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [euclidNormObj_def, smul_eq_mul]
  calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma lipschitzWith_euclidNormObj (p : ℕ) :
    LipschitzWith 1 (euclidNormObj (p := p)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, euclidNormObj_def, dist_eq_norm]
  exact abs_norm_sub_norm_le x y

private lemma isMinOn_euclidNormObj_zero (p : ℕ) :
    IsMinOn (euclidNormObj (p := p)) Set.univ 0 := fun x _ ↦ by simp [euclidNormObj_def]

private lemma euclidNormSubgrad_mem_subdiff {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    euclidNormSubgrad x ∈ Optimization.hilbertSubdiff euclidNormObj x := by
  classical
  rw [Optimization.mem_hilbertSubdiff_iff, euclidNormSubgrad_def]
  intro y; simp only [euclidNormObj_def]
  split_ifs with hx
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hexp : ⟪(‖x‖⁻¹) • x, y - x⟫_ℝ = ‖x‖⁻¹ * ⟪x, y⟫_ℝ - ‖x‖ := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      field_simp [hx_pos.ne']
    rw [hexp]
    have hcs : ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖x‖⁻¹ * (‖x‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (inv_nonneg.mpr hx_pos.le)
    linarith [inv_mul_cancel_left₀ hx_pos.ne' ‖y‖]

private lemma norm_euclidNormSubgrad_eq_one {p : ℕ} {x : EuclideanSpace ℝ (Fin p)} (hx : x ≠ 0) :
    ‖euclidNormSubgrad x‖ = 1 := by
  classical
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [euclidNormSubgrad_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']

private lemma vecLInfNorm_euclidNormSubgrad_le_one {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    vecLInfNorm (euclidNormSubgrad x) ≤ 1 := by
  rw [vecLInfNorm_le_iff zero_le_one]; intro i
  have hcoord_le_norm : |(euclidNormSubgrad x).ofLp i| ≤ ‖euclidNormSubgrad x‖ := by
    have hsq : ((euclidNormSubgrad x).ofLp i) ^ 2 ≤ ‖euclidNormSubgrad x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [Real.norm_eq_abs, sq_abs] using
        single_le_sum (f := fun j : Fin p ↦ ((euclidNormSubgrad x).ofLp j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ i)
    calc |(euclidNormSubgrad x).ofLp i|
        = Real.sqrt (((euclidNormSubgrad x).ofLp i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (‖euclidNormSubgrad x‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖euclidNormSubgrad x‖ := Real.sqrt_sq (norm_nonneg _)
  refine hcoord_le_norm.trans ?_
  by_cases hx : x = 0
  · rw [euclidNormSubgrad_def]; simp [hx]
  · rw [norm_euclidNormSubgrad_eq_one hx]

private lemma norm_witnessInit2D : ‖witnessInit2D - 0‖ = 5 := by
  rw [sub_zero]
  have hsq : ‖witnessInit2D‖ ^ 2 = (5 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [witnessInit2D_def]; norm_num
  calc ‖witnessInit2D‖
      = Real.sqrt (‖witnessInit2D‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = 5 := by rw [hsq, Real.sqrt_sq (by norm_num)]

private lemma vecLInfNorm_witnessInit2D : vecLInfNorm (witnessInit2D - 0) = 4 := by
  rw [sub_zero]
  refine le_antisymm ?_ ?_
  · rw [vecLInfNorm_le_iff (by norm_num : (0 : ℝ) ≤ 4), Fin.forall_fin_two]
    simp [witnessInit2D_def]; norm_num
  · simpa [witnessInit2D_def] using abs_ofLp_le_vecLInfNorm witnessInit2D 1

/-- **Intended-domain joint non-vacuity witness across all D-Adaptation convergence theorems**:
on `EuclideanSpace ℝ (Fin 2)`, the nonsmooth convex `1`-Lipschitz Euclidean norm `f x = ‖x‖` with
subgradient selector `euclidNormSubgrad`, minimizer `xStar = 0`, initial point
`witnessInit2D = (3, 4)` (`‖x₀ - xStar‖ = 5`, `vecLInfNorm (x₀ - xStar) = 4`), and `d₀ = 1`
simultaneously satisfies all hypotheses (including multiple distinct subgradients at `0`,
`‖g x₀‖ = 1`, `d₀ < ‖x₀ - xStar‖`, `d₀ < vecLInfNorm (x₀ - xStar)`, and horizon `n = 6 ≥ 2 log₂ 5`)
and all asymptotic and non-asymptotic convergence conclusions of Dual Averaging, Regularized Dual
Averaging, Gradient Descent, and Coordinate-Wise AdaGrad with D-Adaptation. -/
theorem joint_dadaptation_intended_domain_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := euclidNormObj
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := euclidNormSubgrad
    let x₀ : EuclideanSpace ℝ (Fin 2) := witnessInit2D
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let d₀ : ℝ := 1
    let G : ℝ≥0 := 1
    ConvexOn ℝ Set.univ f ∧
      LipschitzWith G f ∧
      IsMinOn f Set.univ xStar ∧
      (∃ p₁ p₂, p₁ ≠ p₂ ∧
        p₁ ∈ Optimization.hilbertSubdiff f xStar ∧
        p₂ ∈ Optimization.hilbertSubdiff f xStar) ∧
      (∀ x, g x ∈ Optimization.hilbertSubdiff f x) ∧
      ‖g x₀‖ = 1 ∧
      (∀ x, vecLInfNorm (g x) ≤ 1) ∧
      ‖x₀ - xStar‖ = 5 ∧
      vecLInfNorm (x₀ - xStar) = 4 ∧
      0 < d₀ ∧ d₀ < ‖x₀ - xStar‖ ∧ d₀ < vecLInfNorm (x₀ - xStar) ∧
      ((fun n : ℕ ↦ f (daAvgIterate g x₀ d₀ n) - f xStar) =O[atTop]
        (fun n : ℕ ↦ ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 1))) ∧
      (let t := minRatioStep (daRegDistBound g (G : ℝ) x₀ d₀) 6;
        f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
          16 * ‖x₀ - xStar‖ * (G : ℝ) * log2Plus (‖x₀ - xStar‖ / d₀) /
            Real.sqrt ((6 : ℝ) + 1)) ∧
      ((fun n : ℕ ↦ f (gdAvgIterate g (G : ℝ) x₀ d₀ n) - f xStar) =O[atTop]
        (fun n : ℕ ↦
          ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))) ∧
      (let d := gdDistBound g (G : ℝ) x₀ d₀;
        let t := minRatioStep d 6;
        f (gdAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
          12 * ‖x₀ - xStar‖ * (G : ℝ) / Real.sqrt ((6 : ℝ) + 1) *
            Real.log ((6 : ℝ) + 2) * log2Plus (d 7 / d₀)) ∧
      ((fun n : ℕ ↦ f (adaGradAvgIterate g 1 x₀ d₀ n) - f xStar) =O[atTop]
        (fun n : ℕ ↦
          (∑ i : Fin 2, adaGradScale g 1 x₀ d₀ (n + 1) i) * vecLInfNorm (x₀ - xStar) /
            ((n : ℝ) + 1))) ∧
      ((fun n : ℕ ↦ f (adaGradAvgIterate g 1 x₀ d₀ n) - f xStar) =O[atTop]
        (fun n : ℕ ↦
          (2 : ℝ) * 1 * vecLInfNorm (x₀ - xStar) / Real.sqrt ((n : ℝ) + 1))) := by
  intro f g x₀ xStar d₀ G
  have hf : ConvexOn ℝ Set.univ f := convexOn_euclidNormObj 2
  have hlip : LipschitzWith G f := lipschitzWith_euclidNormObj 2
  have hmin : IsMinOn f Set.univ xStar := isMinOn_euclidNormObj_zero 2
  have hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x := euclidNormSubgrad_mem_subdiff
  have hdist : ‖x₀ - xStar‖ = 5 := norm_witnessInit2D
  have hlinf : vecLInfNorm (x₀ - xStar) = 4 := vecLInfNorm_witnessInit2D
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have : ‖x₀ - xStar‖ = 0 := by simp [xStar, h0]
    linarith
  have hgx₀ : ‖g x₀‖ = 1 := norm_euclidNormSubgrad_eq_one hx₀_ne
  have hg_linf : ∀ x, vecLInfNorm (g x) ≤ 1 := vecLInfNorm_euclidNormSubgrad_le_one
  have hd₀_pos : 0 < d₀ := zero_lt_one
  have hd₀_lt_D : d₀ < ‖x₀ - xStar‖ := by rw [hdist]; norm_num [d₀]
  have hd₀_lt_Dinf : d₀ < vecLInfNorm (x₀ - xStar) := by rw [hlinf]; norm_num [d₀]
  have hn6 : 2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ ((6 : ℕ) : ℝ) := by
    rw [hdist]
    have hlog5 : Real.logb 2 ((5 : ℝ) / 1) ≤ 3 := by
      calc Real.logb 2 ((5 : ℝ) / 1)
          ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
            Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
        _ = 3 * Real.logb 2 2 := Real.logb_pow 2 2 3
        _ = 3 := by rw [Real.logb_self_eq_one one_lt_two]; ring
    dsimp [d₀]; linarith
  have hnonsmooth :
      ∃ p₁ p₂, p₁ ≠ p₂ ∧
        p₁ ∈ Optimization.hilbertSubdiff f xStar ∧
        p₂ ∈ Optimization.hilbertSubdiff f xStar := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e₀]
      calc ‖e₀‖ = Real.sqrt (‖e₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = 1 := by rw [hsq, Real.sqrt_one]
    have hne : e₀ ≠ -e₀ := by
      intro h
      have h0 : (e₀.ofLp 0 : ℝ) = (-e₀).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) h
      simp [e₀] at h0; norm_num at h0
    have hmem : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
        u ∈ Optimization.hilbertSubdiff f xStar := fun u hu ↦ by
      rw [Optimization.mem_hilbertSubdiff_iff]; intro y
      simp only [f, xStar, euclidNormObj_def, norm_zero, zero_add, sub_zero]
      calc ⟪u, y⟫_ℝ ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
        _ = ‖y‖ := by rw [hu, one_mul]
    exact ⟨e₀, -e₀, hne, hmem e₀ he₀_norm, hmem (-e₀) (by rw [norm_neg, he₀_norm])⟩
  refine ⟨hf, hlip, hmin, hnonsmooth, hg, hgx₀, hg_linf, hdist, hlinf, hd₀_pos, hd₀_lt_D,
    hd₀_lt_Dinf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact daAvgIterate_suboptimality_isBigO hf hlip hmin hg hd₀_pos hd₀_lt_D.le
  · simpa using daRegAvgIterate_minRatioStep_suboptimality_le (n := 6)
      hf hlip hmin hg hd₀_pos hd₀_lt_D.le hn6
  · exact gdAvgIterate_suboptimality_isBigO hf hlip hmin hg hd₀_pos hd₀_lt_D.le
  · simpa using gdAvgIterate_minRatioStep_suboptimality_le (n := 6)
      hf hlip hmin hg hd₀_pos hd₀_lt_D.le hn6
  · exact adaGradAvgIterate_suboptimality_isBigO_scale (p := 2)
      hf hmin hg zero_lt_one hg_linf hd₀_pos hd₀_lt_Dinf.le
  · exact adaGradAvgIterate_suboptimality_isBigO (p := 2)
      hf hmin hg zero_lt_one hg_linf hd₀_pos hd₀_lt_Dinf.le

/-- Canonical sign subgradient selector `absSubgrad x ∈ ∂|x|` on `ℝ` (`1` for `x > 0`, `-1` for
`x < 0`, and `0` at `0`). -/
noncomputable def absSubgrad (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `absSubgrad`. -/
theorem absSubgrad_def (x : ℝ) :
    absSubgrad x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

/-- **1D absolute-value toy problem verification**: for `f x = |x|` on `ℝ` starting at `x₀ = 1`
with `d₀ = 1 / 10` below `D = |x₀ - 0| = 1`, `absSubgrad` satisfies all hypotheses of Dual
Averaging with D-Adaptation, every adapted bound `daDistBound absSubgrad 1 (1 / 10) k` lies in
`[1 / 10, 1]`, and `|daAvgIterate absSubgrad 1 (1 / 10) n| = O(1 / √(n + 1))`. -/
theorem abs_toy_dadaptation_verification :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) ∧
      LipschitzWith 1 (fun x : ℝ ↦ |x|) ∧
      IsMinOn (fun x : ℝ ↦ |x|) Set.univ (0 : ℝ) ∧
      (∀ x : ℝ, absSubgrad x ∈ Optimization.hilbertSubdiff (fun y : ℝ ↦ |y|) x) ∧
      absSubgrad 1 ≠ 0 ∧
      (∀ k : ℕ, daDistBound absSubgrad 1 (1 / 10) k ∈ Set.Icc (1 / 10 : ℝ) 1) ∧
      ((fun n : ℕ ↦ |daAvgIterate absSubgrad 1 (1 / 10) n|) =O[atTop]
        (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1))) := by
  have hf : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ |x|) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_abs_sub_abs_le_abs_sub x y
  have hmin : IsMinOn (fun x : ℝ ↦ |x|) Set.univ (0 : ℝ) := fun x _ ↦ by simp
  have hg : ∀ x : ℝ, absSubgrad x ∈ Optimization.hilbertSubdiff (fun y : ℝ ↦ |y|) x := by
    intro x; rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    rw [absSubgrad_def, RCLike.inner_apply, conj_trivial]
    split_ifs with hpos hneg
    · rw [abs_of_pos hpos]; linarith [le_abs_self y]
    · rw [abs_of_neg hneg]; linarith [neg_le_abs y]
    · have hx0 : x = 0 := by linarith
      simp [hx0]
  have hg0 : absSubgrad 1 ≠ 0 := by norm_num [absSubgrad_def]
  have hd0_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hD_eq : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
  have hd0_le : (1 / 10 : ℝ) ≤ ‖(1 : ℝ) - 0‖ := by rw [hD_eq]; norm_num
  have hIcc : ∀ k : ℕ, daDistBound absSubgrad 1 (1 / 10) k ∈ Set.Icc (1 / 10 : ℝ) 1 := fun k ↦
    ⟨by simpa using daDistBound_mono absSubgrad (1 : ℝ) (1 / 10) (Nat.zero_le k),
      by simpa [hD_eq] using daDistBound_le_dist hmin hg hg0 hd0_pos hd0_le k⟩
  have hrate := daAvgIterate_suboptimality_isBigO (G := 1) hf hlip hmin hg hd0_pos hd0_le
  simp only [abs_zero, sub_zero, norm_one, NNReal.coe_one, mul_one] at hrate
  exact ⟨hf, hlip, hmin, hg, hg0, hIcc, hrate⟩

end Witnesses

end Papers.arxiv_2301_07733
