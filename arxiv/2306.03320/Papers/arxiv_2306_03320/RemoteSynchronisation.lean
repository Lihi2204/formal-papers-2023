module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2306_03320.StuartLandauChain

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Remote Synchronisation and Stability in the Three-Oscillator Stuart–Landau Chain

Second-order conjugacy solve, combination-angle $\Phi = \phi_1 - \phi_3$ slow-time dynamics,
invariant $2$-tori, opposite stability via $\mathrm{sgn}(A)$, symmetric-dispersion tuning, and
concrete parameter regimes from Section 6 of `arXiv:2306.03320v1` under standard Lean axioms.

## Main declarations

* `chainCoupledField`, `chainE2`, `chainTruncatedEmbedding`, `chainTruncatedPhaseField`,
  `chain_linearizedConjugacyOp2`, `chain_conjugacyOp_truncated_isBigO`: full second-order
  parametrisation and $O(\varepsilon^3)$ conjugacy residual for the three-oscillator chain.
* `remoteSyncDrift`, `remoteSyncRealDrift`, `hasDerivAt_combinationAngle`,
  `hasDerivAt_combinationAngle_slowTime`, `combinationAngle_ode_isBigO`: slow-time evolution of
  the combination angle $\Phi = \phi_1 - \phi_3$.
* `synchronisedSubtorus`, `phaseLockedSubtorus`, `phaseLockShift`,
  `existsUnique_nonzero_equilibrium_remoteSyncDrift`, `synchronisedSubtorus_invariant_chainF2`,
  `phaseLockedSubtorus_invariant_chainF2`, `remoteSyncRealDrift_exponential_stability_zero`,
  `remoteSyncRealDrift_exponential_stability_phaseLock`, `remoteSyncRealDrift_tenfold_decay_time`:
  invariant $2$-tori $S$ and $P$, opposite local stability, and $O(\varepsilon^{-2})$ decay time.
* `chainA_eq_of_symmetric_dispersion`, `exists_chainA_pos_and_neg_by_tuning_b`,
  `convergentValues_remoteSync`, `phaseLockedValues_remoteSync`: symmetric-dispersion formula,
  sign-tuning, and analytical parameter regimes.

## Source correspondence
* `\eqref{3stuartlandau}`, `\eqref{fullconj}` ($N = 2$): `chainCoupledField`–`chainE2`,
  `chainECoeff`, `chainReducedFCoeff`, `chainTruncatedEmbedding`, `chainTruncatedPhaseField`,
  `isSmoothOnTorus_chainH2`, `isSmoothOnTorus_chainE2`, `chain_linearizedConjugacyOp2`,
  `chain_conjugacyOp_truncated_isBigO`.
* `\eqref{phi1minphi3}`, `\eqref{AB}`, `\eqref{f23}`, $\tau = \varepsilon^2 t$: `remoteSyncDrift`,
  `remoteSyncRealDrift`, `chainF2_first_sub_third`, `chainTruncatedPhaseField_first_sub_third`,
  `hasDerivAt_combinationAngle`, `hasDerivAt_combinationAngle_slowTime`,
  `combinationAngle_ode_isBigO`.
* Invariant $2$-tori $S, P$, stability via $\mathrm{sgn}(A)$, $T_{0.1} \sim \varepsilon^{-2}$
  (L951–958, L1036–1046): `synchronisedSubtorus`, `phaseLockedSubtorus`, `phaseLockedEmbedding`,
  `phaseLockRealAngle`, `phaseLockShift`, `remoteSyncDrift_eq_zero_iff`,
  `existsUnique_nonzero_equilibrium_remoteSyncDrift`, `synchronisedSubtorus_invariant_chainF2`,
  `phaseLockedSubtorus_invariant_chainF2`, `remoteSyncRealDrift_exponential_stability_zero`,
  `remoteSyncRealDrift_exponential_stability_phaseLock`, `remoteSyncRealDrift_instability_zero`,
  `remoteSyncRealDrift_instability_phaseLock`, `remoteSyncRealDrift_tenfold_decay_time`.
* Remark `\ref{remk:easyshapeA}`, `\eqref{convergentvalues}`, Figure 2b:
  `chainA_eq_of_symmetric_dispersion`, `exists_chainA_pos_and_neg_by_tuning_b`,
  `convergentValues_remoteSync`, `phaseLockedValues_remoteSync`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Asymptotics Filter Set Topology
open scoped Real Matrix

namespace Papers.arxiv_2306_03320

private theorem vec3_eval0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private theorem vec3_eval2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private theorem chainA_eq_raw (α β γ δ a b c d : ℝ) : chainA α β γ δ a b c d =
    let ω₁ := stuartLandauFreq α β γ δ; let ω₂ := stuartLandauFreq a b c d
    ((δ / γ) * (ω₂ - ω₁) + a * (1 + (d * δ) / (c * γ)) +
      2 * a ^ 2 * (d / c + δ / γ) / (ω₂ - ω₁)) / (4 * a ^ 2 + (ω₁ - ω₂) ^ 2) := rfl
private theorem chainB_eq_raw (α β γ δ a b c d : ℝ) : chainB α β γ δ a b c d =
    let ω₁ := stuartLandauFreq α β γ δ; let ω₂ := stuartLandauFreq a b c d
    ((ω₂ - ω₁) + a * (d / c - δ / γ) +
      2 * a ^ 2 * (1 - (d * δ) / (c * γ)) / (ω₂ - ω₁)) / (4 * a ^ 2 + (ω₁ - ω₂) ^ 2) := rfl
private theorem chainF2_eq_raw (α β γ δ a b c d : ℝ) (φ : Torus2Pi 3) :
    chainF2 α β γ δ a b c d φ = ![chainB α β γ δ a b c d + chainC α β γ δ a b c d,
      chainBTilde α β γ δ a b c d + chainCTilde α β γ δ a b c d,
      chainA α β γ δ a b c d * sinLift (φ 0 - φ 2) +
        chainB α β γ δ a b c d * cosLift (φ 0 - φ 2) + chainC α β γ δ a b c d] := rfl
private theorem iterInhomogeneity_congr_lt {m M : ℕ} (F_coeff : ℕ → Vec M → Vec M)
    {e₁ e₂ : ℕ → Torus2Pi m → Vec M} {f₁ f₂ : ℕ → Torus2Pi m → Vec m} {j : ℕ}
    (he : ∀ r < j, e₁ r = e₂ r) (hf : ∀ r < j, f₁ r = f₂ r) :
    iterInhomogeneity F_coeff e₁ f₁ j = iterInhomogeneity F_coeff e₂ f₂ j := funext fun φ ↦ by
  have hs {k} (g₁ g₂ : ℕ → Vec k) (h : ∀ r < j, g₁ r = g₂ r) (ε : ℝ) :
      ∑ r ∈ Finset.range j, ε ^ r • g₁ r = ∑ r ∈ Finset.range j, ε ^ r • g₂ r :=
    Finset.sum_congr rfl fun r hr ↦ by rw [h r (Finset.mem_range.1 hr)]
  simp only [iterInhomogeneity_def, hs (e₁ · _) (e₂ · _) fun r hr ↦ congrFun (he r hr) _,
    hs (f₁ · φ) (f₂ · φ) fun r hr ↦ congrFun (hf r hr) φ]

/-! ### 1. Full second-order conjugacy solve and $O(\varepsilon^3)$ asymptotic residual -/

section
variable (α β γ δ a b c d : ℝ)
/-- Weakly linearly coupled vector field ${\bf F}_0 + \varepsilon {\bf F}_1$ of the chain. -/
noncomputable def chainCoupledField (ε : ℝ) (x : Vec (∑ _ : Fin 3, 2)) : Vec (∑ _ : Fin 3, 2) :=
  chainF0 α β γ δ a b c d x + ε • chainF1 x
theorem chainCoupledField_def (ε) : chainCoupledField α β γ δ a b c d ε =
    fun x ↦ chainF0 α β γ δ a b c d x + ε • chainF1 x := by rfl
@[simp, grind =] theorem chainCoupledField_apply (ε x) :
    chainCoupledField α β γ δ a b c d ε x = chainF0 α β γ δ a b c d x + ε • chainF1 x := by rfl
/-- Second-order normal homological right-hand side $V_2(\phi)$ for the Stuart–Landau chain. -/
noncomputable def chainV2 : Torus2Pi 3 → Vec ((∑ _ : Fin 3, 2) - 3) :=
  normalHomologicalRHS (chainE0 α γ a c) (chainN γ δ c d)
    (iterInhomogeneity (chainFCoeff α β γ δ a b c d)
      (fun r ↦ match r with | 0 => chainE0 α γ a c | 1 => chainE1 α β γ δ a b c d | _ => 0)
      (fun r ↦ match r with | 0 => fun _ ↦ chainOmega α β γ δ a b c d | _ => 0) 2)
theorem chainV2_def : chainV2 α β γ δ a b c d = normalHomologicalRHS (chainE0 α γ a c)
    (chainN γ δ c d) (iterInhomogeneity (chainFCoeff α β γ δ a b c d)
      (fun r ↦ match r with | 0 => chainE0 α γ a c | 1 => chainE1 α β γ δ a b c d | _ => 0)
      (fun r ↦ match r with | 0 => fun _ ↦ chainOmega α β γ δ a b c d | _ => 0) 2) := by rfl
/-- Second-order normal correction ${\bf h}_2(\phi)$ solving $(\partial_\omega - L){\bf h}_2$. -/
noncomputable def chainH2 : Torus2Pi 3 → Vec ((∑ _ : Fin 3, 2) - 3) :=
  normalHomologicalSol (chainOmega α β γ δ a b c d) (chainL α a) (chainV2 α β γ δ a b c d)
theorem chainH2_def : chainH2 α β γ δ a b c d = normalHomologicalSol
    (chainOmega α β γ δ a b c d) (chainL α a) (chainV2 α β γ δ a b c d) := by rfl
/-- Second-order torus embedding correction $e_2(\phi)$. -/
noncomputable def chainE2 (φ : Torus2Pi 3) : Vec (∑ _ : Fin 3, 2) :=
  torusDeriv (chainE0 α γ a c) φ (chainG2 α β γ δ a b c d φ) +
    chainN γ δ c d φ (chainH2 α β γ δ a b c d φ)
theorem chainE2_def : chainE2 α β γ δ a b c d = fun φ ↦
    torusDeriv (chainE0 α γ a c) φ (chainG2 α β γ δ a b c d φ) +
      chainN γ δ c d φ (chainH2 α β γ δ a b c d φ) := by rfl
@[simp, grind =] theorem chainE2_apply (φ) : chainE2 α β γ δ a b c d φ =
    torusDeriv (chainE0 α γ a c) φ (chainG2 α β γ δ a b c d φ) +
      chainN γ δ c d φ (chainH2 α β γ δ a b c d φ) := by rfl
/-- Coefficient sequence $(e_0, e_1, e_2, 0, \dots)$ of the second-order torus embedding. -/
noncomputable def chainECoeff : ℕ → Torus2Pi 3 → Vec (∑ _ : Fin 3, 2)
  | 0 => chainE0 α γ a c | 1 => chainE1 α β γ δ a b c d
  | 2 => chainE2 α β γ δ a b c d | _ + 3 => 0
@[simp] theorem chainECoeff_zero : chainECoeff α β γ δ a b c d 0 = chainE0 α γ a c := by rfl
@[simp] theorem chainECoeff_one :
    chainECoeff α β γ δ a b c d 1 = chainE1 α β γ δ a b c d := by rfl
@[simp] theorem chainECoeff_two :
    chainECoeff α β γ δ a b c d 2 = chainE2 α β γ δ a b c d := by rfl
@[simp] theorem chainECoeff_add_three (n : ℕ) : chainECoeff α β γ δ a b c d (n + 3) = 0 := by rfl
/-- Coefficient sequence $(\omega, 0, {\bf f}_2, 0, \dots)$ of the reduced phase vector field. -/
noncomputable def chainReducedFCoeff : ℕ → Torus2Pi 3 → Vec 3
  | 0 => fun _ ↦ chainOmega α β γ δ a b c d | 1 => 0
  | 2 => chainF2 α β γ δ a b c d | _ + 3 => 0
@[simp] theorem chainReducedFCoeff_zero :
    chainReducedFCoeff α β γ δ a b c d 0 = fun _ ↦ chainOmega α β γ δ a b c d := by rfl
@[simp] theorem chainReducedFCoeff_one : chainReducedFCoeff α β γ δ a b c d 1 = 0 := by rfl
@[simp] theorem chainReducedFCoeff_two :
    chainReducedFCoeff α β γ δ a b c d 2 = chainF2 α β γ δ a b c d := by rfl
@[simp] theorem chainReducedFCoeff_add_three (n : ℕ) :
    chainReducedFCoeff α β γ δ a b c d (n + 3) = 0 := by rfl
/-- Second-order truncated torus embedding $e_0 + \varepsilon e_1 + \varepsilon^2 e_2$. -/
noncomputable def chainTruncatedEmbedding (ε : ℝ) (φ : Torus2Pi 3) : Vec (∑ _ : Fin 3, 2) :=
  chainE0 α γ a c φ + ε • chainE1 α β γ δ a b c d φ + ε ^ 2 • chainE2 α β γ δ a b c d φ
@[simp, grind =] theorem chainTruncatedEmbedding_apply (ε φ) :
    chainTruncatedEmbedding α β γ δ a b c d ε φ = chainE0 α γ a c φ +
      ε • chainE1 α β γ δ a b c d φ + ε ^ 2 • chainE2 α β γ δ a b c d φ := by rfl
/-- Second-order truncated reduced phase vector field $\omega + \varepsilon^2 {\bf f}_2(\phi)$. -/
noncomputable def chainTruncatedPhaseField (ε : ℝ) (φ : Torus2Pi 3) : Vec 3 :=
  chainOmega α β γ δ a b c d + ε ^ 2 • chainF2 α β γ δ a b c d φ
@[simp, grind =] theorem chainTruncatedPhaseField_apply (ε φ) :
    chainTruncatedPhaseField α β γ δ a b c d ε φ =
      chainOmega α β γ δ a b c d + ε ^ 2 • chainF2 α β γ δ a b c d φ := by rfl
end

section
variable {α β γ δ a b c d : ℝ}
private theorem isSmoothOnTorus_chainV2 (hαγ : α * γ < 0) (hac : a * c < 0)
    (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0) :
    IsSmoothOnTorus (chainV2 α β γ δ a b c d) := by
  obtain ⟨⟨hm, hemb, _, hN, htrans, _⟩, _⟩ := chain_isNormallyHyperbolicWith hαγ hac hω₁ hω₂
  rw [chainV2_def]; refine isSmoothOnTorus_normalHomologicalRHS hm hemb.1 hN htrans
    (isSmoothOnTorus_iterInhomogeneity (fun r _ ↦ chainFCoeff_contDiff α β γ δ a b c d r)
      (fun r hr ↦ ?_) (fun r hr ↦ ?_))
  · rcases r with _ | _ | r <;> [exact isSmoothOnTorus_chainE0 ..;
      exact isSmoothOnTorus_chainE1 ..; omega]
  · rcases r with _ | _ | r <;> [exact isSmoothOnTorus_const _; exact isSmoothOnTorus_const 0;
      omega]
theorem isSmoothOnTorus_chainH2 (hαγ : α * γ < 0) (hac : a * c < 0)
    (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0) :
    IsSmoothOnTorus (chainH2 α β γ δ a b c d) := by
  rw [chainH2_def]; exact isSmoothOnTorus_normalHomologicalSol _
    (chain_isNormallyHyperbolicWith hαγ hac hω₁ hω₂).2 (isSmoothOnTorus_chainV2 hαγ hac hω₁ hω₂)
theorem isSmoothOnTorus_chainE2 (hαγ : α * γ < 0) (hac : a * c < 0)
    (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0) :
    IsSmoothOnTorus (chainE2 α β γ δ a b c d) := by
  rw [chainE2_def]; exact ((isSmoothOnTorus_chainE0 α γ a c).torusDeriv.clm_apply
    (isSmoothOnTorus_chainG2 ..)).add ((isSmoothOnTorus_chainN ..).clm_apply
      (isSmoothOnTorus_chainH2 hαγ hac hω₁ hω₂))

/-- Second-order linearized conjugacy solve $\mathfrak{c}(e_2, {\bf f}_2) = {\bf G}_2$. -/
theorem chain_linearizedConjugacyOp2 (hαγ : α * γ < 0) (hac : a * c < 0)
    (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0)
    (hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d) :
    linearizedConjugacyOp (chainF0 α β γ δ a b c d) (chainE0 α γ a c)
      (chainOmega α β γ δ a b c d) (chainE2 α β γ δ a b c d) (chainF2 α β γ δ a b c d) =
      iterInhomogeneity (chainFCoeff α β γ δ a b c d)
        (chainECoeff α β γ δ a b c d) (chainReducedFCoeff α β γ δ a b c d) 2 := by
  obtain ⟨⟨hm, hemb, hconj, hN, htrans, hflow⟩, hL⟩ :=
    chain_isNormallyHyperbolicWith hαγ hac hω₁ hω₂
  have hF0 : Differentiable ℝ (chainF0 α β γ δ a b c d) :=
    (chainFCoeff_contDiff α β γ δ a b c d 0).differentiable (by simp)
  funext φ; rw [chainE2_def, linearizedConjugacyOp_eq_iff_homological hm (hemb.1.of_le (by simp))
    hF0 hconj (hN.differentiable (by simp)) htrans
    ((variationalparametrisation hemb.1 hconj hN).1 hflow)
    ((isSmoothOnTorus_chainG2 α β γ δ a b c d).differentiable (by simp))
    ((isSmoothOnTorus_chainH2 hαγ hac hω₁ hω₂).differentiable (by simp))
    (chainF2 α β γ δ a b c d) _ φ]
  refine ⟨by rw [congrFun (chain_tangentialRHS2 hαγ hac hω₁ hω₂ hΔω _ _ (chainECoeff_zero ..)
    (chainECoeff_one ..) (chainReducedFCoeff_one ..)) φ, Pi.add_apply]; exact
    torusDirDeriv_chainG2_add_chainF2 hΔω φ, ?_⟩
  have hV : normalHomologicalRHS (chainE0 α γ a c) (chainN γ δ c d)
      (iterInhomogeneity (chainFCoeff α β γ δ a b c d) (chainECoeff α β γ δ a b c d)
        (chainReducedFCoeff α β γ δ a b c d) 2) = chainV2 α β γ δ a b c d := by
    rw [chainV2_def]; exact congrArg (normalHomologicalRHS (chainE0 α γ a c) (chainN γ δ c d))
      (iterInhomogeneity_congr_lt _
        (fun r hr ↦ by rcases r with _ | _ | r <;> [simp; simp; omega])
        (fun r hr ↦ by rcases r with _ | _ | r <;> [simp; simp; omega]))
  rw [congrFun hV φ, chainH2_def]
  exact congrFun (normalHomologicalSol_spec _ hL (isSmoothOnTorus_chainV2 hαγ hac hω₁ hω₂)) φ

/-- Pointwise $O(\varepsilon^3)$ asymptotic bound on the truncated conjugacy residual. -/
theorem chain_conjugacyOp_truncated_isBigO (hαγ : α * γ < 0) (hac : a * c < 0)
    (hω₁ : β * γ - α * δ ≠ 0) (hω₂ : b * c - a * d ≠ 0)
    (hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d) (φ : Torus2Pi 3) :
    (fun ε : ℝ ↦ conjugacyOp (chainCoupledField α β γ δ a b c d ε)
      (chainTruncatedEmbedding α β γ δ a b c d ε)
      (chainTruncatedPhaseField α β γ δ a b c d ε) φ) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 := by
  obtain ⟨⟨_, hemb, hconj, _, _, _⟩, _⟩ := chain_isNormallyHyperbolicWith hαγ hac hω₁ hω₂
  have hF (ε : ℝ) : (fun x ↦ ∑ r ∈ Finset.range 3, ε ^ r • chainFCoeff α β γ δ a b c d r x) =
      chainCoupledField α β γ δ a b c d ε := funext fun _ ↦ by simp [Finset.sum_range_succ]
  have he (ε : ℝ) : (fun ψ ↦ ∑ r ∈ Finset.range 3, ε ^ r • chainECoeff α β γ δ a b c d r ψ) =
      chainTruncatedEmbedding α β γ δ a b c d ε := funext fun _ ↦ by
    simp [Finset.sum_range_succ, add_assoc]
  have hf (ε : ℝ) :
      (fun ψ ↦ ∑ r ∈ Finset.range 3, ε ^ r • chainReducedFCoeff α β γ δ a b c d r ψ) =
      chainTruncatedPhaseField α β γ δ a b c d ε := funext fun _ ↦ by simp [Finset.sum_range_succ]
  simpa only [hF, he, hf] using conjugacyOp_truncated_isBigO 2
    (chainFCoeff α β γ δ a b c d) (chainECoeff α β γ δ a b c d)
    (chainReducedFCoeff α β γ δ a b c d) (chainECoeff_zero ..) (chainReducedFCoeff_zero ..)
    ((isSemiConjugate_iff_conjugacyOp_eq_zero (hemb.1.differentiable (by simp))).1 hconj)
    (fun r _ ↦ (chainFCoeff_contDiff α β γ δ a b c d r).of_le (WithTop.coe_le_coe.2 le_top))
    (fun r hr ↦ by
      rcases r with _ | _ | _ | r <;> [simpa using (isSmoothOnTorus_chainE0 α γ a c).differentiable
        (by simp); simpa using (isSmoothOnTorus_chainE1 α β γ δ a b c d).differentiable (by simp);
        simpa using (isSmoothOnTorus_chainE2 hαγ hac hω₁ hω₂).differentiable (by simp); omega])
    (fun j _ _ ↦ by rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;>
      [exact chain_linearizedConjugacyOp1 hαγ hac hω₁ hω₂ hΔω _ _ (chainECoeff_zero ..);
       exact chain_linearizedConjugacyOp2 hαγ hac hω₁ hω₂ hΔω]) φ
end

/-! ### 2. Combination-angle $\Phi = \phi_1 - \phi_3$ dynamics and slow-time rescaling -/

/-- Effective combination-angle drift $-A \sin\Phi + B(1 - \cos\Phi)$ on `AddCircle (2 * π)`. -/
noncomputable def remoteSyncDrift (A B : ℝ) (Φ : AddCircle (2 * π)) : ℝ :=
  -A * sinLift Φ + B * (1 - cosLift Φ)
theorem remoteSyncDrift_def (A B Φ) :
    remoteSyncDrift A B Φ = -A * sinLift Φ + B * (1 - cosLift Φ) := by rfl
/-- Real-line lift $-A \sin\Phi + B(1 - \cos\Phi)$ of the combination-angle drift. -/
noncomputable def remoteSyncRealDrift (A B Φ : ℝ) : ℝ := -A * Real.sin Φ + B * (1 - Real.cos Φ)
theorem remoteSyncRealDrift_def (A B Φ) :
    remoteSyncRealDrift A B Φ = -A * Real.sin Φ + B * (1 - Real.cos Φ) := by rfl
@[simp, grind =] theorem remoteSyncDrift_coe (A B Φ : ℝ) :
    remoteSyncDrift A B (Φ : AddCircle (2 * π)) = remoteSyncRealDrift A B Φ := by
  rw [remoteSyncDrift_def, remoteSyncRealDrift_def, sinLift_coe, cosLift_coe]

section
variable (α β γ δ a b c d : ℝ)
theorem chainF2_first_sub_third (φ : Torus2Pi 3) : chainF2 α β γ δ a b c d φ 0 -
    chainF2 α β γ δ a b c d φ 2 =
      remoteSyncDrift (chainA α β γ δ a b c d) (chainB α β γ δ a b c d) (φ 0 - φ 2) := by
  rw [chainF2_eq_raw, remoteSyncDrift_def, vec3_eval0, vec3_eval2]; ring
theorem chainTruncatedPhaseField_first_sub_third (ε : ℝ) (φ : Torus2Pi 3) :
    chainTruncatedPhaseField α β γ δ a b c d ε φ 0 -
        chainTruncatedPhaseField α β γ δ a b c d ε φ 2 =
      ε ^ 2 * remoteSyncDrift (chainA α β γ δ a b c d) (chainB α β γ δ a b c d) (φ 0 - φ 2) := by
  simp only [chainTruncatedPhaseField_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    chainOmega_eq, vec3_eval0, vec3_eval2]
  linear_combination ε ^ 2 * chainF2_first_sub_third α β γ δ a b c d φ
/-- Evolution of $\Phi(t) = \phi_1(t) - \phi_3(t)$ along the perturbed phase ODE. -/
theorem hasDerivAt_combinationAngle (ε : ℝ) {φ rem : ℝ → Vec 3}
    (hφ : ∀ t, HasDerivAt φ
      (chainTruncatedPhaseField α β γ δ a b c d ε (torusCoe (φ t)) + rem t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ φ s 0 - φ s 2)
      (ε ^ 2 * remoteSyncRealDrift (chainA α β γ δ a b c d) (chainB α β γ δ a b c d)
        (φ t 0 - φ t 2) + (rem t 0 - rem t 2)) t := by
  refine (((hasDerivAt_pi.1 (hφ t)) 0).sub ((hasDerivAt_pi.1 (hφ t)) 2)).congr_deriv ?_
  have hs := chainTruncatedPhaseField_first_sub_third α β γ δ a b c d ε (torusCoe (φ t))
  rw [torusCoe_apply, torusCoe_apply, ← AddCircle.coe_sub, remoteSyncDrift_coe] at hs
  simp only [Pi.add_apply]; linarith
/-- Slow-time $\tau = \varepsilon^2 t$ evolution of $\Phi(\tau / \varepsilon^2)$. -/
theorem hasDerivAt_combinationAngle_slowTime {ε : ℝ} (hε : ε ≠ 0) {φ rem : ℝ → Vec 3}
    (hφ : ∀ t, HasDerivAt φ
      (chainTruncatedPhaseField α β γ δ a b c d ε (torusCoe (φ t)) + rem t) t) (τ : ℝ) :
    HasDerivAt (fun s ↦ φ (s / ε ^ 2) 0 - φ (s / ε ^ 2) 2)
      (remoteSyncRealDrift (chainA α β γ δ a b c d) (chainB α β γ δ a b c d)
        (φ (τ / ε ^ 2) 0 - φ (τ / ε ^ 2) 2) +
        (ε ^ 2)⁻¹ * (rem (τ / ε ^ 2) 0 - rem (τ / ε ^ 2) 2)) τ := by
  have hsc : HasDerivAt (fun s : ℝ ↦ s / ε ^ 2) (ε ^ 2)⁻¹ τ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const (ε ^ 2)⁻¹
  refine ((hasDerivAt_combinationAngle α β γ δ a b c d ε hφ
    (τ / ε ^ 2)).comp τ hsc).congr_deriv ?_; field_simp [pow_ne_zero 2 hε]
/-- Perturbed combination-angle ODE with $O(\varepsilon^3)$ fast and $O(\varepsilon)$ slow
remainders. -/
theorem combinationAngle_ode_isBigO {φ rem : ℝ → ℝ → Vec 3}
    (hφ : ∀ ε t, HasDerivAt (φ ε)
      (chainTruncatedPhaseField α β γ δ a b c d ε (torusCoe (φ ε t)) + rem ε t) t)
    (hrem : ∀ t, (fun ε : ℝ ↦ rem ε t) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3) (t : ℝ) :
    (∀ ε, HasDerivAt (fun s ↦ φ ε s 0 - φ ε s 2)
      (ε ^ 2 * remoteSyncRealDrift (chainA α β γ δ a b c d) (chainB α β γ δ a b c d)
        (φ ε t 0 - φ ε t 2) + (rem ε t 0 - rem ε t 2)) t) ∧
      ((fun ε : ℝ ↦ rem ε t 0 - rem ε t 2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3) ∧
      ((fun ε : ℝ ↦ (ε ^ 2)⁻¹ * (rem ε t 0 - rem ε t 2)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε) := by
  have hproj (i : Fin 3) := ((ContinuousLinearMap.proj (R := ℝ) i).isBigO_comp _ _).trans (hrem t)
  have hdiff := (hproj 0).sub (hproj 2)
  refine ⟨fun ε ↦ hasDerivAt_combinationAngle α β γ δ a b c d ε (hφ ε) t, hdiff,
    ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ (ε ^ 2)⁻¹) (𝓝 0)).mul hdiff).trans
      (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ε ↦ ?_))⟩
  rcases eq_or_ne ε 0 with rfl | hne; · simp
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      show (ε ^ 2)⁻¹ * ε ^ 3 = ε by field_simp [hne]]
end

/-! ### 3. Invariant 2-tori and opposite stability via $\mathrm{sgn}(A)$ -/

/-- Synchronised $2$-torus $S = \{\phi \in (\mathbb{R}/2\pi\mathbb{Z})^3 : \phi_1 = \phi_3\}$. -/
def synchronisedSubtorus : Set (Torus2Pi 3) := {φ | φ 0 = φ 2}
@[simp, grind =] theorem mem_synchronisedSubtorus {φ : Torus2Pi 3} :
    φ ∈ synchronisedSubtorus ↔ φ 0 = φ 2 := by rfl
/-- Phase-locked $2$-torus $P_c = \{\phi : \phi_1 = \phi_3 + c\}$. -/
def phaseLockedSubtorus (c : AddCircle (2 * π)) : Set (Torus2Pi 3) := {φ | φ 0 = φ 2 + c}
@[simp, grind =] theorem mem_phaseLockedSubtorus {c : AddCircle (2 * π)} {φ : Torus2Pi 3} :
    φ ∈ phaseLockedSubtorus c ↔ φ 0 = φ 2 + c := by rfl
@[simp] theorem phaseLockedSubtorus_zero : phaseLockedSubtorus 0 = synchronisedSubtorus := by
  ext; simp
/-- Canonical embedding $(\psi_1, \psi_2) \mapsto (\psi_1 + c, \psi_2, \psi_1)$ onto $P_c$. -/
def phaseLockedEmbedding (c : AddCircle (2 * π)) (ψ : Torus2Pi 2) : Torus2Pi 3 :=
  ![ψ 0 + c, ψ 1, ψ 0]
theorem phaseLockedEmbedding_def (c ψ) : phaseLockedEmbedding c ψ = ![ψ 0 + c, ψ 1, ψ 0] := by rfl
theorem isEmbedding_phaseLockedEmbedding (c : AddCircle (2 * π)) :
    Topology.IsEmbedding (phaseLockedEmbedding c) := by
  have hleft : Function.LeftInverse (fun φ : Torus2Pi 3 ↦ ![φ 2, φ 1]) (phaseLockedEmbedding c) :=
    fun ψ ↦ funext fun j ↦ by rw [phaseLockedEmbedding_def]; fin_cases j <;> rfl
  refine hleft.isEmbedding (continuous_pi fun j ↦ ?_) (continuous_pi fun i ↦ ?_)
  · fin_cases j <;> [exact continuous_apply 2; exact continuous_apply 1]
  · rw [show (fun ψ ↦ phaseLockedEmbedding c ψ i) = fun ψ ↦ (![ψ 0 + c, ψ 1, ψ 0] : Torus2Pi 3) i
      from funext fun ψ ↦ by rw [phaseLockedEmbedding_def]]
    fin_cases i <;> [exact (continuous_apply 0).add continuous_const; exact continuous_apply 1;
      exact continuous_apply 0]
@[simp] theorem range_phaseLockedEmbedding (c : AddCircle (2 * π)) :
    Set.range (phaseLockedEmbedding c) = phaseLockedSubtorus c := by
  ext φ; refine ⟨by rintro ⟨ψ, rfl⟩; simp [phaseLockedEmbedding_def], fun hφ ↦ ⟨![φ 2, φ 1], ?_⟩⟩
  rw [phaseLockedEmbedding_def]; ext i; fin_cases i <;> [exact hφ.symm; rfl; rfl]
theorem range_phaseLockedEmbedding_zero :
    Set.range (phaseLockedEmbedding 0) = synchronisedSubtorus := by simp
/-- Real representative $\pi - 2\arctan(B / A) \in (0, 2\pi)$ of the phase-locked equilibrium. -/
noncomputable def phaseLockRealAngle (A B : ℝ) : ℝ := π - 2 * Real.arctan (B / A)
theorem phaseLockRealAngle_def (A B) :
    phaseLockRealAngle A B = π - 2 * Real.arctan (B / A) := by rfl
/-- Nonzero phase-locked equilibrium shift in `AddCircle (2 * π)`. -/
noncomputable def phaseLockShift (A B : ℝ) : AddCircle (2 * π) := (phaseLockRealAngle A B : _)
theorem phaseLockShift_def (A B) :
    phaseLockShift A B = (phaseLockRealAngle A B : AddCircle (2 * π)) := by rfl

private theorem remoteSyncRealDrift_half_angle (A B x : ℝ) : remoteSyncRealDrift A B x =
    2 * Real.sin (x / 2) * (-A * Real.cos (x / 2) + B * Real.sin (x / 2)) := by
  rw [remoteSyncRealDrift_def, show Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.sin_two_mul],
    show Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 by
      conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]]
  linear_combination -2 * B * Real.cos_sq_add_sin_sq (x / 2)
private theorem sin_arctan_eq_mul_cos (r : ℝ) :
    Real.sin (Real.arctan r) = r * Real.cos (Real.arctan r) := by
  have ht := Real.tan_arctan r
  rwa [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos r).ne'] at ht
private theorem remoteSyncRealDrift_phaseLock {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    remoteSyncRealDrift A B (phaseLockRealAngle A B) = 0 := by
  rw [remoteSyncRealDrift_half_angle,
    show phaseLockRealAngle A B / 2 = π / 2 - Real.arctan (B / A) by
      rw [phaseLockRealAngle_def]; ring,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, sin_arctan_eq_mul_cos]
  field_simp [hA]; ring
private theorem hasDerivAt_remoteSyncRealDrift (A B x : ℝ) :
    HasDerivAt (remoteSyncRealDrift A B) (-A * Real.cos x + B * Real.sin x) x := by
  rw [show remoteSyncRealDrift A B = fun y ↦ -A * Real.sin y + B * (1 - Real.cos y) from
    funext (remoteSyncRealDrift_def A B)]
  exact (((Real.hasDerivAt_sin x).const_mul (-A)).add
    (((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).const_mul B)).congr_deriv
    (by ring)

theorem hasDerivAt_remoteSyncRealDrift_zero (A B : ℝ) :
    HasDerivAt (remoteSyncRealDrift A B) (-A) 0 :=
  (hasDerivAt_remoteSyncRealDrift A B 0).congr_deriv (by simp)
theorem hasDerivAt_remoteSyncRealDrift_phaseLock {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    HasDerivAt (remoteSyncRealDrift A B) A (phaseLockRealAngle A B) := by
  let θ := Real.arctan (B / A); have hs := sin_arctan_eq_mul_cos (B / A)
  have hsq : Real.cos θ ^ 2 * (A ^ 2 + B ^ 2) = A ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq θ; rw [hs] at h1; field_simp [hA] at h1; linarith
  refine (hasDerivAt_remoteSyncRealDrift A B _).congr_deriv (mul_left_cancel₀ hA ?_)
  rw [phaseLockRealAngle_def, show Real.arctan (B / A) = θ from rfl, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_two_mul, Real.sin_two_mul, hs]; field_simp [hA]
  linear_combination 2 * hsq
theorem phaseLockShift_ne_zero {A : ℝ} (hA : A ≠ 0) (B : ℝ) : phaseLockShift A B ≠ 0 := by
  intro h0; rw [phaseLockShift_def] at h0
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h0)
  rw [zsmul_eq_mul] at hk
  have hd : HasDerivAt (remoteSyncRealDrift A B) (-A) (phaseLockRealAngle A B) :=
    (hasDerivAt_remoteSyncRealDrift A B _).congr_deriv <| by
      rw [show Real.cos (phaseLockRealAngle A B) = 1 by simp [← hk],
        show Real.sin (phaseLockRealAngle A B) = 0 by
          rw [← hk]; simpa using Real.sin_periodic.int_mul k 0]; ring
  exact hA (by linarith [(hasDerivAt_remoteSyncRealDrift_phaseLock hA B).unique hd])

/-- Complete classification of equilibria of `remoteSyncDrift A B` on `AddCircle (2 * π)`. -/
theorem remoteSyncDrift_eq_zero_iff {A : ℝ} (hA : A ≠ 0) (B : ℝ) (Φ : AddCircle (2 * π)) :
    remoteSyncDrift A B Φ = 0 ↔ Φ = 0 ∨ Φ = phaseLockShift A B := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    let r : Ico (0 : ℝ) (0 + 2 * π) := AddCircle.equivIco (2 * π) 0 Φ
    have hr_coe : (r.1 : AddCircle (2 * π)) = Φ := AddCircle.coe_equivIco
    have hr2pi : r.1 < 2 * π := by linarith [r.2.2]
    rw [← hr_coe, remoteSyncDrift_coe, remoteSyncRealDrift_half_angle] at h
    rcases eq_or_lt_of_le r.2.1 with h0 | hp; · left; rw [← hr_coe, ← h0, AddCircle.coe_zero]
    have hsin : 0 < Real.sin (r.1 / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rcases mul_eq_zero.1 h with h1 | h2; · exact False.elim (hsin.ne' (by linarith [h1]))
    right; let y : ℝ := π / 2 - r.1 / 2
    have htan : Real.tan y = B / A := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff
        ((Real.cos_pi_div_two_sub (r.1 / 2)).symm ▸ hsin).ne' hA,
        Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; linear_combination -h2
    have hy : y = Real.arctan (B / A) := by
      rw [← htan, Real.arctan_tan (by dsimp [y]; linarith) (by dsimp [y]; linarith)]
    rw [← hr_coe, show r.1 = phaseLockRealAngle A B by
      rw [phaseLockRealAngle_def, ← hy]; dsimp [y]; ring, phaseLockShift_def]
  · rintro (rfl | rfl)
    · rw [← AddCircle.coe_zero, remoteSyncDrift_coe, remoteSyncRealDrift_def]; simp
    · rw [phaseLockShift_def, remoteSyncDrift_coe, remoteSyncRealDrift_phaseLock hA B]

/-- Existence and uniqueness of the nonzero equilibrium of `remoteSyncDrift A B`. -/
theorem existsUnique_nonzero_equilibrium_remoteSyncDrift {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    ∃! c : AddCircle (2 * π), c ≠ 0 ∧ remoteSyncDrift A B c = 0 :=
  ⟨phaseLockShift A B, ⟨phaseLockShift_ne_zero hA B,
    (remoteSyncDrift_eq_zero_iff hA B _).2 (.inr rfl)⟩,
    fun c ⟨hc, h0⟩ ↦ ((remoteSyncDrift_eq_zero_iff hA B c).1 h0).resolve_left hc⟩
theorem disjoint_synchronisedSubtorus_phaseLockedSubtorus {A : ℝ} (hA : A ≠ 0) (B : ℝ) :
    Disjoint synchronisedSubtorus (phaseLockedSubtorus (phaseLockShift A B)) :=
  Set.disjoint_left.2 fun _ hS hP ↦ phaseLockShift_ne_zero hA B <| by
    rw [mem_synchronisedSubtorus] at hS; rw [mem_phaseLockedSubtorus, hS] at hP
    exact add_eq_left.1 hP.symm

private theorem hasDerivAt_sq_mul_exp {u : ℝ → ℝ} {u' c t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun r ↦ u r ^ 2 * Real.exp (c * r))
      ((2 * u t * u' + c * u t ^ 2) * Real.exp (c * t)) t := by
  have hsq : HasDerivAt (fun r ↦ u r ^ 2) (2 * u t * u') t := by
    simpa only [sq] using (hu.fun_mul hu).congr_deriv (by ring)
  have hexp : HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * t)) t :=
    ((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  exact (hsq.fun_mul hexp).congr_deriv (by ring)
private theorem sq_mul_exp_le {u u' : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ τ ∈ Icc 0 T, HasDerivAt u (u' τ) τ)
    (hle : ∀ τ ∈ Ioo 0 T, 2 * u τ * u' τ + c * u τ ^ 2 ≤ 0) :
    u T ^ 2 * Real.exp (c * T) ≤ u 0 ^ 2 := by
  have hE {τ : ℝ} (hτ : τ ∈ Icc 0 T) := hasDerivAt_sq_mul_exp (c := c) (hd τ hτ)
  simpa using antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun _ hτ ↦ (hE hτ).continuousAt.continuousWithinAt)
    (fun _ hτ ↦ (hE (interior_subset hτ)).hasDerivWithinAt)
    (fun τ hτ ↦ mul_nonpos_of_nonpos_of_nonneg (hle τ (by simpa [interior_Icc] using hτ))
      (Real.exp_pos _).le) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
private theorem eq_zero_of_abs_deriv_le_nonneg {L : ℝ} {u u' : ℝ → ℝ} (hu0 : u 0 = 0)
    (hu_d : ∀ s ≥ 0, HasDerivAt u (u' s) s) (hu_le : ∀ s ≥ 0, |u' s| ≤ L * |u s|) {s : ℝ}
    (hs : 0 ≤ s) : u s = 0 := by
  have hle : u s ^ 2 * Real.exp (-(2 * L) * s) ≤ 0 := by
    simpa [hu0] using sq_mul_exp_le (c := -(2 * L)) hs (fun t ht ↦ hu_d t ht.1) fun t ht ↦ by
      have h1 := le_abs_self (u t * u' t); rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hu_le t ht.1.le) (by positivity : 0 ≤ 2 * |u t|)
      rw [show 2 * |u t| * (L * |u t|) = 2 * L * u t ^ 2 by rw [← sq_abs]; ring] at h2; linarith
  exact sq_eq_zero_iff.1 ((mul_eq_zero.1 (le_antisymm hle
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))).resolve_right (Real.exp_pos _).ne')
private theorem subtorus_invariant_chainF2 (α β γ δ a b c d : ℝ) {c₀ : AddCircle (2 * π)}
    (hc₀ : remoteSyncDrift (chainA α β γ δ a b c d) (chainB α β γ δ a b c d) c₀ = 0)
    {φ : ℝ → Vec 3} (hφ : ∀ τ, HasDerivAt φ (chainF2 α β γ δ a b c d (torusCoe (φ τ))) τ)
    (hinit : torusCoe (φ 0) ∈ phaseLockedSubtorus c₀) (τ : ℝ) :
    torusCoe (φ τ) ∈ phaseLockedSubtorus c₀ := by
  let A := chainA α β γ δ a b c d; let B := chainB α β γ δ a b c d
  let Φ : ℝ → ℝ := fun r ↦ φ r 0 - φ r 2
  have hΦ (s : ℝ) : HasDerivAt Φ (remoteSyncRealDrift A B (Φ s)) s :=
    (((hasDerivAt_pi.1 (hφ s)) 0).sub ((hasDerivAt_pi.1 (hφ s)) 2)).congr_deriv <| by
      have hsub := chainF2_first_sub_third α β γ δ a b c d (torusCoe (φ s))
      rwa [torusCoe_apply, torusCoe_apply, ← AddCircle.coe_sub, remoteSyncDrift_coe] at hsub
  have hc_eq : ((Φ 0 : ℝ) : AddCircle (2 * π)) = c₀ := by
    rw [mem_phaseLockedSubtorus, torusCoe_apply, torusCoe_apply] at hinit
    change ((φ 0 0 - φ 0 2 : ℝ) : AddCircle (2 * π)) = c₀
    rw [AddCircle.coe_sub, hinit, add_sub_cancel_left]
  have h0 : remoteSyncRealDrift A B (Φ 0) = 0 := by rw [← remoteSyncDrift_coe, hc_eq, hc₀]
  have hlip (x : ℝ) : |remoteSyncRealDrift A B x| ≤ (|A| + |B|) * |x - Φ 0| := by
    simpa only [h0, sub_zero, Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ ↦ (hasDerivAt_remoteSyncRealDrift A B z).hasDerivWithinAt) (fun z _ ↦ by
          rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by
            rw [abs_mul, abs_neg, abs_mul]
            exact add_le_add (mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one z))
              (mul_le_of_le_one_right (abs_nonneg B) (Real.abs_sin_le_one z))))
        convex_univ (mem_univ (Φ 0)) (mem_univ x)
  have hconst : Φ τ = Φ 0 := by
    rcases le_total 0 τ with hτ | hτ
    · linarith [eq_zero_of_abs_deriv_le_nonneg (sub_self (Φ 0))
        (fun s _ ↦ (hΦ s).sub_const (Φ 0)) (fun s _ ↦ hlip (Φ s)) hτ]
    · have hneg := eq_zero_of_abs_deriv_le_nonneg (u := fun s ↦ Φ (-s) - Φ 0)
        (u' := fun s ↦ -remoteSyncRealDrift A B (Φ (-s))) (by simp)
        (fun s _ ↦ (((hΦ (-s)).comp s (hasDerivAt_id s).neg).sub_const (Φ 0)).congr_deriv
          (by ring)) (fun s _ ↦ by rw [abs_neg]; exact hlip (Φ (-s))) (by linarith : 0 ≤ -τ)
      rw [neg_neg] at hneg; linarith
  rw [mem_phaseLockedSubtorus, torusCoe_apply, torusCoe_apply, ← hc_eq, ← AddCircle.coe_add,
    show φ τ 0 = φ τ 2 + Φ 0 by dsimp [Φ] at hconst; linarith]
theorem synchronisedSubtorus_invariant_chainF2 (α β γ δ a b c d : ℝ) {φ : ℝ → Vec 3}
    (hφ : ∀ τ, HasDerivAt φ (chainF2 α β γ δ a b c d (torusCoe (φ τ))) τ)
    (hinit : torusCoe (φ 0) ∈ synchronisedSubtorus) (τ : ℝ) :
    torusCoe (φ τ) ∈ synchronisedSubtorus := by
  rw [← phaseLockedSubtorus_zero] at hinit ⊢; exact subtorus_invariant_chainF2 α β γ δ a b c d
    (by rw [← AddCircle.coe_zero, remoteSyncDrift_coe, remoteSyncRealDrift_def]; simp) hφ hinit τ
theorem phaseLockedSubtorus_invariant_chainF2 {α β γ δ a b c d : ℝ}
    (hA : chainA α β γ δ a b c d ≠ 0) {φ : ℝ → Vec 3}
    (hφ : ∀ τ, HasDerivAt φ (chainF2 α β γ δ a b c d (torusCoe (φ τ))) τ)
    (hinit : torusCoe (φ 0) ∈
      phaseLockedSubtorus (phaseLockShift (chainA α β γ δ a b c d) (chainB α β γ δ a b c d)))
    (τ : ℝ) : torusCoe (φ τ) ∈
      phaseLockedSubtorus (phaseLockShift (chainA α β γ δ a b c d) (chainB α β γ δ a b c d)) :=
  subtorus_invariant_chainF2 α β γ δ a b c d
    ((remoteSyncDrift_eq_zero_iff hA _ _).2 (.inr rfl)) hφ hinit τ

private theorem exists_quad_approx_of_hasDerivAt {g : ℝ → ℝ} {x₀ c η : ℝ} (hη : 0 < η)
    (hg0 : g x₀ = 0) (hgd : HasDerivAt g c x₀) : ∃ δ > 0, ∀ {y : ℝ}, |y - x₀| ≤ 2 * δ →
      |(y - x₀) * (g y - (y - x₀) * c)| ≤ η * (y - x₀) ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hgd.hasFDerivAt.isLittleO hη)
  refine ⟨ε₀ / 3, by positivity, fun {y} hy ↦ ?_⟩
  have hb := hε₀ (show dist y x₀ < ε₀ by rw [Real.dist_eq]; linarith)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hg0, sub_zero,
    Real.norm_eq_abs] at hb
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq
    (by rw [← sq_abs]; ring)
private theorem local_exp_stability_of_neg_deriv {g : ℝ → ℝ} {x₀ μ : ℝ} (hμ : 0 < μ)
    (hg0 : g x₀ = 0) (hgd : HasDerivAt g (-μ) x₀) :
    ∃ δ > 0, ∀ Φ : ℝ → ℝ, (∀ τ ≥ 0, HasDerivAt Φ (g (Φ τ)) τ) → |Φ 0 - x₀| ≤ δ →
      (∀ τ ≥ 0, |Φ τ - x₀| ≤ |Φ 0 - x₀| * Real.exp (-(μ / 2) * τ)) ∧
        Tendsto Φ atTop (𝓝 x₀) := by
  obtain ⟨δ, hδ_pos, hq⟩ := exists_quad_approx_of_hasDerivAt (half_pos hμ) hg0 hgd
  have hquad {y : ℝ} (hy : |y - x₀| ≤ 2 * δ) : (y - x₀) * g y ≤ -(μ / 2) * (y - x₀) ^ 2 := by
    linarith [(abs_le.1 (hq hy)).2]
  refine ⟨δ, hδ_pos, fun Φ hΦ hinit ↦ ?_⟩
  have hstay (T : ℝ) (hT : 0 ≤ T) : |Φ T - x₀| ≤ 2 * δ := by
    by_contra hgt; push Not at hgt
    let S : Set ℝ := Icc 0 T ∩ (fun τ ↦ |Φ τ - x₀|) ⁻¹' Ici (2 * δ)
    have hΦc : ContinuousOn Φ (Icc 0 T) := fun τ hτ ↦ (hΦ τ hτ.1).continuousAt.continuousWithinAt
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    have ht₀ : sInf S ∈ S := ((continuous_abs.comp_continuousOn (hΦc.sub
      continuousOn_const)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨T, ⟨hT, le_rfl⟩, hgt.le⟩ hS_bdd
    have hE_le := sq_mul_exp_le (u := fun τ ↦ Φ τ - x₀) (c := μ) ht₀.1.1
      (fun τ hτ ↦ (hΦ τ hτ.1).sub_const x₀) fun τ hτ ↦ by
        have hlt : |Φ τ - x₀| < 2 * δ := by
          by_contra hle; push Not at hle
          exact notMem_of_lt_csInf hτ.2 hS_bdd ⟨⟨hτ.1.le, hτ.2.le.trans ht₀.1.2⟩, hle⟩
        linarith [hquad hlt.le]
    have h0 : (Φ 0 - x₀) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hinit 2
    have ht : 4 * δ ^ 2 ≤ (Φ (sInf S) - x₀) ^ 2 * Real.exp (μ * sInf S) := by
      rw [← sq_abs (Φ (sInf S) - x₀), show 4 * δ ^ 2 = (2 * δ) ^ 2 * 1 by ring]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) ht₀.2 2)
        (Real.one_le_exp (mul_nonneg hμ.le ht₀.1.1)) zero_le_one (by positivity)
    nlinarith [sq_pos_of_pos hδ_pos]
  have hbound (τ : ℝ) (hτ : 0 ≤ τ) : |Φ τ - x₀| ≤ |Φ 0 - x₀| * Real.exp (-(μ / 2) * τ) := by
    have hle := sq_mul_exp_le (u := fun s ↦ Φ s - x₀) (c := μ) hτ
      (fun s hs ↦ (hΦ s hs.1).sub_const x₀) fun s hs ↦ by linarith [hquad (hstay s hs.1.le)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(μ / 2) * τ) = -(μ * τ) by push_cast; ring,
      Real.exp_neg, sq_abs, sq_abs]; exact (le_mul_inv_iff₀ (Real.exp_pos _)).2 hle
  refine ⟨hbound, ?_⟩
  have htend : Tendsto (fun τ : ℝ ↦ |Φ 0 - x₀| * Real.exp (-(μ / 2) * τ)) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -(μ / 2) < 0))).const_mul |Φ 0 - x₀|
  simpa [tendsto_iff_norm_sub_tendsto_zero] using
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (Filter.eventually_atTop.2 ⟨0, hbound⟩)
private theorem local_instability_of_pos_deriv {g : ℝ → ℝ} {x₀ μ : ℝ} (hμ : 0 < μ)
    (hg0 : g x₀ = 0) (hgd : HasDerivAt g μ x₀) :
    ∃ δ > 0, ∀ Φ : ℝ → ℝ, (∀ τ ≥ 0, HasDerivAt Φ (g (Φ τ)) τ) →
      0 < |Φ 0 - x₀| → |Φ 0 - x₀| ≤ δ → ∃ τ ≥ 0, δ ≤ |Φ τ - x₀| := by
  obtain ⟨δ, hδ_pos, hq⟩ := exists_quad_approx_of_hasDerivAt (half_pos hμ) hg0 hgd
  refine ⟨δ, hδ_pos, fun Φ hΦ hpos _ ↦ ?_⟩; by_contra hall; push Not at hall
  let F : ℝ → ℝ := fun τ ↦ (Φ τ - x₀) ^ 2 * Real.exp (-μ * τ)
  have hF_d {τ : ℝ} (hτ : 0 ≤ τ) := hasDerivAt_sq_mul_exp (c := -μ) ((hΦ τ hτ).sub_const x₀)
  have hmono : MonotoneOn F (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun _ hτ ↦ (hF_d hτ).continuousAt.continuousWithinAt)
    (fun _ hτ ↦ (hF_d (interior_subset hτ)).hasDerivWithinAt) fun τ hτ ↦ mul_nonneg (by
      have hy : |Φ τ - x₀| ≤ 2 * δ := by linarith [(hall τ (interior_subset hτ)).le]
      linarith [(abs_le.1 (hq hy)).1]) (Real.exp_pos _).le
  let u₀ := (Φ 0 - x₀) ^ 2
  have hu₀ : 0 < u₀ := by dsimp [u₀]; rw [← sq_abs]; exact sq_pos_of_pos hpos
  let τ := δ ^ 2 / (μ * u₀); have hτ : 0 ≤ τ := by positivity
  have h1 : u₀ ≤ F τ := by simpa [F, u₀] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hτ hτ
  have hle : u₀ ≤ δ ^ 2 * Real.exp (-μ * τ) := h1.trans <| by
    dsimp [F]; rw [← sq_abs (Φ τ - x₀)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hall τ hτ).le 2)
      (Real.exp_pos _).le
  have hup : u₀ * Real.exp (μ * τ) ≤ δ ^ 2 :=
    (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; simp)
  have hlo : δ ^ 2 + u₀ ≤ u₀ * Real.exp (μ * τ) :=
    (show δ ^ 2 + u₀ = u₀ * (μ * τ + 1) by dsimp [τ]; field_simp [hμ.ne', hu₀.ne']).trans_le
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hu₀.le)
  linarith

/-- Local exponential stability of $\Phi = 0$ when $A > 0$. -/
theorem remoteSyncRealDrift_exponential_stability_zero {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ∃ δ > 0, ∀ Φ : ℝ → ℝ, (∀ τ ≥ 0, HasDerivAt Φ (remoteSyncRealDrift A B (Φ τ)) τ) →
      |Φ 0| ≤ δ → (∀ τ ≥ 0, |Φ τ| ≤ |Φ 0| * Real.exp (-(A / 2) * τ)) ∧ Tendsto Φ atTop (𝓝 0) := by
  simpa only [sub_zero] using local_exp_stability_of_neg_deriv hA
    (by rw [remoteSyncRealDrift_def]; simp) (hasDerivAt_remoteSyncRealDrift_zero A B)
/-- Local exponential stability of `phaseLockRealAngle A B` when $A < 0$. -/
theorem remoteSyncRealDrift_exponential_stability_phaseLock {A : ℝ} (hA : A < 0) (B : ℝ) :
    ∃ δ > 0, ∀ Φ : ℝ → ℝ, (∀ τ ≥ 0, HasDerivAt Φ (remoteSyncRealDrift A B (Φ τ)) τ) →
      |Φ 0 - phaseLockRealAngle A B| ≤ δ →
      (∀ τ ≥ 0, |Φ τ - phaseLockRealAngle A B| ≤
        |Φ 0 - phaseLockRealAngle A B| * Real.exp ((A / 2) * τ)) ∧
        Tendsto Φ atTop (𝓝 (phaseLockRealAngle A B)) := by
  simpa only [neg_div, neg_neg] using local_exp_stability_of_neg_deriv (neg_pos.2 hA)
    (remoteSyncRealDrift_phaseLock hA.ne B)
    (by simpa only [neg_neg] using hasDerivAt_remoteSyncRealDrift_phaseLock hA.ne B)
theorem remoteSyncRealDrift_instability_zero {A : ℝ} (hA : A < 0) (B : ℝ) :
    ∃ δ > 0, ∀ Φ : ℝ → ℝ, (∀ τ ≥ 0, HasDerivAt Φ (remoteSyncRealDrift A B (Φ τ)) τ) →
      0 < |Φ 0| → |Φ 0| ≤ δ → ∃ τ ≥ 0, δ ≤ |Φ τ| := by
  simpa only [sub_zero] using local_instability_of_pos_deriv (neg_pos.2 hA)
    (by rw [remoteSyncRealDrift_def]; simp) (hasDerivAt_remoteSyncRealDrift_zero A B)
theorem remoteSyncRealDrift_instability_phaseLock {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ∃ δ > 0, ∀ Φ : ℝ → ℝ, (∀ τ ≥ 0, HasDerivAt Φ (remoteSyncRealDrift A B (Φ τ)) τ) →
      0 < |Φ 0 - phaseLockRealAngle A B| → |Φ 0 - phaseLockRealAngle A B| ≤ δ →
      ∃ τ ≥ 0, δ ≤ |Φ τ - phaseLockRealAngle A B| :=
  local_instability_of_pos_deriv hA (remoteSyncRealDrift_phaseLock hA.ne' B)
    (hasDerivAt_remoteSyncRealDrift_phaseLock hA.ne' B)
/-- Explicit $O(\varepsilon^{-2})$ tenfold-decay bound on the fast-time combination angle. -/
theorem remoteSyncRealDrift_tenfold_decay_time {A ε : ℝ} (hA : 0 < A) (hε : ε ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∀ Φ : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivAt Φ (ε ^ 2 * remoteSyncRealDrift A B (Φ t)) t) → |Φ 0| ≤ δ →
      ∀ t ≥ (2 * Real.log 10 / A) * (ε ^ 2)⁻¹, |Φ t| ≤ (1 / 10) * |Φ 0| := by
  obtain ⟨δ, hδ_pos, hstab⟩ := remoteSyncRealDrift_exponential_stability_zero hA B
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  refine ⟨δ, hδ_pos, fun Φ hΦ hinit t ht ↦ ?_⟩
  let Ψ : ℝ → ℝ := fun τ ↦ Φ (τ / ε ^ 2)
  have hΨ (τ : ℝ) (hτ : 0 ≤ τ) : HasDerivAt Ψ (remoteSyncRealDrift A B (Ψ τ)) τ := by
    have hsc : HasDerivAt (fun s : ℝ ↦ s / ε ^ 2) (ε ^ 2)⁻¹ τ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const (ε ^ 2)⁻¹
    exact ((hΦ _ (div_nonneg hτ hε2.le)).comp τ hsc).congr_deriv
      (by dsimp [Ψ]; field_simp [hε2.ne'])
  have hbound := (hstab Ψ hΨ (by simpa [Ψ] using hinit)).1
  have hlog10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hτ_ge : 2 * Real.log 10 / A ≤ ε ^ 2 * t := by
    have hmul := mul_le_mul_of_nonneg_left ht hε2.le
    rwa [mul_comm (2 * Real.log 10 / A), ← mul_assoc, mul_inv_cancel₀ hε2.ne', one_mul] at hmul
  have harg : -(A / 2) * (ε ^ 2 * t) ≤ Real.log (1 / 10) := by
    rw [one_div, Real.log_inv]
    have hmul := mul_le_mul_of_nonneg_left hτ_ge (by positivity : 0 ≤ A / 2)
    linarith [show (A / 2) * (2 * Real.log 10 / A) = Real.log 10 by field_simp [hA.ne']]
  have hexp_le := (Real.exp_le_exp.2 harg).trans_eq (Real.exp_log (by norm_num))
  calc |Φ t| = |Ψ (ε ^ 2 * t)| := by dsimp [Ψ]; rw [mul_div_cancel_left₀ t hε2.ne']
    _ ≤ |Ψ 0| * Real.exp (-(A / 2) * (ε ^ 2 * t)) :=
        hbound _ (mul_nonneg hε2.le (le_trans (by positivity) ht))
    _ ≤ |Φ 0| * (1 / 10) := by simp only [Ψ, zero_div]; gcongr
    _ = (1 / 10) * |Φ 0| := mul_comm _ _

/-! ### 4. Symmetric-dispersion simplification, tuning of $A$, and concrete parameter regimes -/

/-- Under symmetric dispersion $c\delta + d\gamma = 0$, `chainA` simplifies to a quadratic in
$\delta/\gamma$ with linear dependence on $b - \beta$. -/
theorem chainA_eq_of_symmetric_dispersion {α β γ δ a b c d : ℝ} (hγ : γ ≠ 0) (hc : c ≠ 0)
    (hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d) (hsym : c * δ + d * γ = 0) :
    chainA α β γ δ a b c d = (a + (b - β) * (δ / γ) + α * (δ / γ) ^ 2) /
      (4 * a ^ 2 + (stuartLandauFreq α β γ δ - stuartLandauFreq a b c d) ^ 2) := by
  have hΔ2 : stuartLandauFreq a b c d - stuartLandauFreq α β γ δ ≠ 0 := sub_ne_zero.2 hΔω.symm
  have hd : d / c = -(δ / γ) := by rw [div_eq_iff hc]; field_simp [hγ]; linear_combination hsym
  have hfreq : stuartLandauFreq a b c d - stuartLandauFreq α β γ δ =
      (b - β) + (a + α) * (δ / γ) := by
    rw [stuartLandauFreq_def, stuartLandauFreq_def, mul_div_assoc, mul_div_assoc, hd]; ring
  rw [chainA_eq_raw]; dsimp only; congr 1; rw [(div_mul_div_comm d c δ γ).symm, hd]
  generalize stuartLandauFreq a b c d - stuartLandauFreq α β γ δ = Δ at hΔ2 hfreq ⊢
  field_simp [hΔ2]; rw [hfreq]; field_simp [hγ]; ring

/-- Tuning only the middle-oscillator linear frequency $b$ realizes both $A > 0$ and $A < 0$. -/
theorem exists_chainA_pos_and_neg_by_tuning_b {α β γ δ a c d : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hγ : γ < 0) (hc : c < 0)
    (hω₁ : β * γ - α * δ ≠ 0) (hδ : δ ≠ 0) (hsym : c * δ + d * γ = 0) :
    (∃ b : ℝ, b * c - a * d ≠ 0 ∧ stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d ∧
      IsNormallyHyperbolicWith (chainF0 α β γ δ a b c d) (chainE0 α γ a c)
        (chainOmega α β γ δ a b c d) (chainN γ δ c d) (chainL α a) ∧
      0 < chainA α β γ δ a b c d) ∧
    (∃ b : ℝ, b * c - a * d ≠ 0 ∧ stuartLandauFreq α β γ δ ≠ stuartLandauFreq a b c d ∧
      IsNormallyHyperbolicWith (chainF0 α β γ δ a b c d) (chainE0 α γ a c)
        (chainOmega α β γ δ a b c d) (chainN γ δ c d) (chainL α a) ∧
      chainA α β γ δ a b c d < 0) := by
  let r : ℝ := δ / γ; have hr : r ≠ 0 := div_ne_zero hδ hγ.ne
  let bOf : ℝ → ℝ := fun K ↦ β + (K - (a + α * r ^ 2)) / r
  let bad₁ : ℝ := a * d / c; let bad₂ : ℝ := stuartLandauFreq α β γ δ + a * d / c
  let C : ℝ := |a + α * r ^ 2| + |r| * (|bad₁ - β| + |bad₂ - β|) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hstep {K : ℝ} (hK : C ≤ |K|) : bOf K * c - a * d ≠ 0 ∧
      stuartLandauFreq α β γ δ ≠ stuartLandauFreq a (bOf K) c d ∧
      IsNormallyHyperbolicWith (chainF0 α β γ δ a (bOf K) c d) (chainE0 α γ a c)
        (chainOmega α β γ δ a (bOf K) c d) (chainN γ δ c d) (chainL α a) ∧
      chainA α β γ δ a (bOf K) c d =
        K / (4 * a ^ 2 + (stuartLandauFreq α β γ δ - stuartLandauFreq a (bOf K) c d) ^ 2) := by
    have hfar (x : ℝ) (hx : |x - β| ≤ |bad₁ - β| + |bad₂ - β|) : bOf K ≠ x := fun heq ↦ by
      have hmul : K - (a + α * r ^ 2) = (x - β) * r :=
        (div_eq_iff hr).1 (by dsimp [bOf] at heq; linarith)
      have h1 := abs_sub_abs_le_abs_sub K (a + α * r ^ 2)
      have h2 : |K - (a + α * r ^ 2)| ≤ |r| * (|bad₁ - β| + |bad₂ - β|) := by
        rw [hmul, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg r)
      dsimp [C] at hK; linarith
    have hω₂ : bOf K * c - a * d ≠ 0 := fun h ↦ hfar bad₁
      (by linarith [abs_nonneg (bad₂ - β)]) (by dsimp [bad₁]; rw [eq_div_iff hc.ne]; linarith)
    have hΔω : stuartLandauFreq α β γ δ ≠ stuartLandauFreq a (bOf K) c d := fun h ↦ hfar bad₂
      (by linarith [abs_nonneg (bad₁ - β)])
      (by dsimp [bad₂]; rw [stuartLandauFreq_def a] at h; linarith)
    refine ⟨hω₂, hΔω, chain_isNormallyHyperbolicWith (mul_neg_of_pos_of_neg hα hγ)
      (mul_neg_of_pos_of_neg ha hc) hω₁ hω₂, ?_⟩
    rw [chainA_eq_of_symmetric_dispersion hγ.ne hc.ne hΔω hsym]
    congr 1; dsimp [bOf, r]; field_simp [hγ.ne, hδ]; ring
  obtain ⟨hω₂_p, hΔω_p, hnh_p, hA_p⟩ := hstep (K := C) (by rw [abs_of_pos hC])
  obtain ⟨hω₂_n, hΔω_n, hnh_n, hA_n⟩ := hstep (K := -C) (by rw [abs_neg, abs_of_pos hC])
  exact ⟨⟨bOf C, hω₂_p, hΔω_p, hnh_p, hA_p ▸ div_pos hC (by positivity)⟩,
    ⟨bOf (-C), hω₂_n, hΔω_n, hnh_n,
      hA_n ▸ div_neg_of_neg_of_pos (neg_lt_zero.2 hC) (by positivity)⟩⟩

/-- Concrete parameter realization $(1, 1, -1, 1, 1, 2, -1, -1)$ with $A = 1/5 > 0, B = -3/5$. -/
theorem convergentValues_remoteSync :
    ((1 : ℝ) * (-1) < 0 ∧ (1 : ℝ) * (-1) < 0 ∧ (1 : ℝ) * (-1) - 1 * 1 ≠ 0 ∧
      (2 : ℝ) * (-1) - 1 * (-1) ≠ 0 ∧
      stuartLandauFreq 1 1 (-1) 1 ≠ stuartLandauFreq 1 2 (-1) (-1)) ∧
    ((-1 : ℝ) * 1 + (-1) * (-1) = 0) ∧
    chainA 1 1 (-1) 1 1 2 (-1) (-1) = 1 / 5 ∧ chainB 1 1 (-1) 1 1 2 (-1) (-1) = -3 / 5 ∧
    (∀ φ : Torus2Pi 3,
      (fun ε : ℝ ↦ conjugacyOp (chainCoupledField 1 1 (-1) 1 1 2 (-1) (-1) ε)
        (chainTruncatedEmbedding 1 1 (-1) 1 1 2 (-1) (-1) ε)
        (chainTruncatedPhaseField 1 1 (-1) 1 1 2 (-1) (-1) ε) φ) =O[𝓝 (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ 3) := by
  have h5 : stuartLandauFreq 1 1 (-1) 1 ≠ stuartLandauFreq 1 2 (-1) (-1) := by
    rw [stuartLandauFreq_def, stuartLandauFreq_def]; norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, h5⟩, by norm_num, ?_, ?_,
    chain_conjugacyOp_truncated_isBigO (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5⟩
  · rw [chainA_eq_raw, stuartLandauFreq_def, stuartLandauFreq_def]; norm_num
  · rw [chainB_eq_raw, stuartLandauFreq_def, stuartLandauFreq_def]; norm_num

/-- Concrete parameter realization $(1, 1/10, -1, 1, 1, 6, -1, -1)$ with $A < 0$ phase locking. -/
theorem phaseLockedValues_remoteSync :
    ((1 : ℝ) * (-1) < 0 ∧ (1 : ℝ) * (-1) < 0 ∧ (1 / 10 : ℝ) * (-1) - 1 * 1 ≠ 0 ∧
      (6 : ℝ) * (-1) - 1 * (-1) ≠ 0 ∧
      stuartLandauFreq 1 (1 / 10) (-1) 1 ≠ stuartLandauFreq 1 6 (-1) (-1)) ∧
    ((-1 : ℝ) * 1 + (-1) * (-1) = 0) ∧
    chainA 1 (1 / 10) (-1) 1 1 6 (-1) (-1) = (-39 / 10) / (4 + (39 / 10) ^ 2) ∧
    chainA 1 (1 / 10) (-1) 1 1 6 (-1) (-1) < 0 ∧
    (∃! c : AddCircle (2 * π), c ≠ 0 ∧
      remoteSyncDrift (chainA 1 (1 / 10) (-1) 1 1 6 (-1) (-1))
        (chainB 1 (1 / 10) (-1) 1 1 6 (-1) (-1)) c = 0) ∧
    (∀ φ : Torus2Pi 3,
      (fun ε : ℝ ↦ conjugacyOp (chainCoupledField 1 (1 / 10) (-1) 1 1 6 (-1) (-1) ε)
        (chainTruncatedEmbedding 1 (1 / 10) (-1) 1 1 6 (-1) (-1) ε)
        (chainTruncatedPhaseField 1 (1 / 10) (-1) 1 1 6 (-1) (-1) ε) φ) =O[𝓝 (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ 3) := by
  have h5 : stuartLandauFreq 1 (1 / 10) (-1) 1 ≠ stuartLandauFreq 1 6 (-1) (-1) := by
    rw [stuartLandauFreq_def, stuartLandauFreq_def]; norm_num
  have hA_eq : chainA 1 (1 / 10) (-1) 1 1 6 (-1) (-1) = (-39 / 10) / (4 + (39 / 10) ^ 2) := by
    rw [chainA_eq_raw, stuartLandauFreq_def, stuartLandauFreq_def]; norm_num
  have hA_lt : chainA 1 (1 / 10) (-1) 1 1 6 (-1) (-1) < 0 := by rw [hA_eq]; norm_num
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, h5⟩, by norm_num, hA_eq, hA_lt,
    existsUnique_nonzero_equilibrium_remoteSyncDrift hA_lt.ne _,
    chain_conjugacyOp_truncated_isBigO (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5⟩

end Papers.arxiv_2306_03320

end
