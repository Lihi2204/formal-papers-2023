module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.SystemALG2StepA

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Modified ALG2 Sequential Splitting Solver for System MFC (§3.2)

Standard and modified augmented Lagrangian (ALG2) iterations on `(SY-scalarh3)`, nodal
bar-values `(barX)`, exact Moreau–proximal reduction of multi-species Step B–C updates to
`(2 / r)`-strongly convex `M`-dimensional density minimization `(eqn-rho1)`–`(eqn-rho2)`,
positivity preservation, and full Algorithm 2 fixed-point equivalence with coupled Step A from
`SystemALG2StepA`, verified under standard Lean axioms. Concrete non-vacuity and compiled §3.2
discrepancy counterexamples are in `SystemALG2Errata`.

## Main declarations

* **ALG2 on `(SY-scalarh3)`**: `SystemAlg2State`, `systemAlg2Step`, `systemModifiedAlg2Step`,
  `systemAlg2StepC_fst_toFun`, `systemAlg2StepC_snd_toFun`, `systemModifiedAlg2_eq_alg2`,
  `systemModifiedAlg2Step_eq_systemAlg2Step`, `systemAlg2_fixed_iff_isSystemAugSaddle`,
  `systemModifiedAlg2_fixed_iff_isSystemAugSaddle`.
* **Nodal bar-values & Moreau–proximal reduction (Steps B, C)**: `systemAlg2BarU`,
  `systemAlg2BarRhoT`, `systemStepBProfile`, `systemTermStepBProfile`, `systemStepCPt`,
  `systemStepCDualPt`, `isMin_systemH_proximal_iff`, `eq_modifiedAlg2StepB_systemH_iff`,
  `isMin_systemTermG_proximal_iff`, `eq_modifiedAlg2StepB_systemTermG_iff`,
  `modifiedAlg2StepB_systemDiscretePhi`, `systemModifiedAlg2StepC_stepCPt_eq`,
  `systemModifiedAlg2StepC_fst_toFun`, `systemModifiedAlg2StepC_snd_toFun`.
* **Strong convexity, unique Step B solvability & full sweep**:
  `strongConvexOn_systemStepBProfile`, `existsUnique_isMinOn_systemStepBProfile`,
  `strongConvexOn_systemTermStepBProfile`, `existsUnique_isMinOn_systemTermStepBProfile`,
  `systemStepBMin`, `systemTermStepBMin`, `systemAlg2FullStep`, `systemAlg2FullStep_ρ_nonneg`,
  `systemAlg2FullStep_ρT_nonneg`, `systemAlg2FullStep_eq_gaussSeidel_modifiedAlg2`,
  `systemAlg2FullStep_eq_self_iff_isSystemAugSaddle`,
  `systemAlg2FullStep_eq_self_iff_isPrimalSaddle`.

## Source correspondence & errata

* `arXiv:2306.06287v1`, Section 3.2: `eqn-Phi`–`eqn-sigma1` (`ams.tex:1768-1832`),
  `eqn-rho1`–`eqn-rho2` and `barX` (`ams.tex:1834-1872`), `ustarX1`–`ustarX4`
  (`ams.tex:1876-1898`), and Algorithm 2 `alg:2` (`ams.tex:1902-1915`).
  In `barX` (`ams.tex:1867, 1870`), previous-iterate dual/primal variables carry index `ℓ - 1`.
* Compiled §3.2 display discrepancies in `(eqn-sigma1)` (`ams.tex:1828`) and `(ustarX4)`
  (`ams.tex:1893`) are analyzed with formal counterexamples in `SystemALG2Errata`.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature Set TauCeti AugmentedLagrangian
open scoped NNReal InnerProductSpace

/-! ### 1. Standard and Modified ALG2 on `(SY-scalarh3)` -/

/-- Primal-multiplier-dual iterate triple `(z, Φ_h, z^*)` for system discrete ALG2 schemes. -/
abbrev SystemAlg2State (T : ℝ) (M R d N_T N_s q k : ℕ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :=
  SystemDiscreteDual T M R d N_T N_s q hT hNT hNs ×
    SystemDiscreteH1 T M d N_T N_s k hT hNT hNs × SystemDiscreteDual T M R d N_T N_s q hT hNT hNs

section SystemAlg2StepVars
variable (β r T : ℝ) {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T)
  (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)

/-- One full iteration of standard ALG2 instantiated on the multi-species discrete scheme. -/
def systemAlg2Step (s : SystemAlg2State T M R d N_T N_s q k hT hNT hNs) :
    SystemAlg2State T M R d N_T N_s q k hT hNT hNs :=
  alg2Step (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) r s

/-- Unapplied definitional unfolding of `systemAlg2Step`. -/
theorem systemAlg2Step_def :
    systemAlg2Step (q := q) (k := k) β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 =
      alg2Step (systemDiscretePhi T hT hNT hNs (q := q) V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) (k := k))
        (systemInitCLM (q := q) (k := k) ρ0 T hT hNT hNs) r := by rfl

@[simp, grind =] theorem systemAlg2Step_apply
    (s : SystemAlg2State T M R d N_T N_s q k hT hNT hNs) :
    systemAlg2Step β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 s =
      alg2Step (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) r s := by
  rfl

/-- One full iteration of modified ALG2 instantiated on the multi-species discrete scheme. -/
def systemModifiedAlg2Step (s : SystemAlg2State T M R d N_T N_s q k hT hNT hNs) :
    SystemAlg2State T M R d N_T N_s q k hT hNT hNs :=
  modifiedAlg2Step (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) r s

/-- Unapplied definitional unfolding of `systemModifiedAlg2Step`. -/
theorem systemModifiedAlg2Step_def :
    systemModifiedAlg2Step (q := q) (k := k) β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 =
      modifiedAlg2Step (systemDiscretePhi T hT hNT hNs (q := q) V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs (q := q) (k := k))
        (systemInitCLM (q := q) (k := k) ρ0 T hT hNT hNs) r := by rfl

@[simp, grind =] theorem systemModifiedAlg2Step_apply
    (s : SystemAlg2State T M R d N_T N_s q k hT hNT hNs) :
    systemModifiedAlg2Step β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 s =
      modifiedAlg2Step (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) r s := by
  rfl

end SystemAlg2StepVars

/-- Space-time nodal Lagrange multiplier update
`u_h^ℓ = u_h^{ℓ-1} + r (𝒟(Φ_h^ℓ) - u_h^{*,ℓ})`. -/
theorem systemAlg2StepC_fst_toFun (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    (WithLp.fst (alg2StepC (systemDiscreteOpCLM β T Γ hT hNT hNs) r z Φ zStar)).toFun idx =
      (WithLp.fst z).toFun idx + r • (systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
        (spaceTimeGLNode T N_T N_s q idx) - (WithLp.fst zStar).toFun idx) := by
  rw [alg2StepC_def, WithLp.add_fst, WithLp.smul_fst, WithLp.sub_fst, WeightedPiL2.add_toFun,
    WeightedPiL2.smul_toFun, WeightedPiL2.sub_toFun, systemDiscreteOpCLM_fst_toFun]

/-- Spatial terminal Lagrange multiplier update
`ρ_{i,T,h}^ℓ = ρ_{i,T,h}^{ℓ-1} - r (φ_{i,h}^ℓ(T, ·) + ρ_{i,T,h}^{*,ℓ})`. -/
theorem systemAlg2StepC_snd_toFun (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (ix : SNodeIdx d N_s q) (i : Fin M) :
    (WithLp.snd (alg2StepC (systemDiscreteOpCLM β T Γ hT hNT hNs) r z Φ zStar)).toFun ix i =
      (WithLp.snd z).toFun ix i - r * ((Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)) +
        (WithLp.snd zStar).toFun ix i) := by
  rw [alg2StepC_def, WithLp.add_snd, WithLp.smul_snd, WithLp.sub_snd, WeightedPiL2.add_toFun,
    WeightedPiL2.smul_toFun, WeightedPiL2.sub_toFun, systemDiscreteOpCLM_snd_toFun]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

private lemma systemDiscretePhi_facts {T : ℝ} (hT : 0 < T) {M R d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₃ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    {F G : (Fin M → ℝ) → ℝ} (hV₁ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ i))
    (hV₃ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ i))
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
    (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
    (hV₁_0 : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃_0 : ∀ i : Fin M, 0 ≤ V₃ i 0)
    (hV₂_0 : ∀ p : Fin R, 0 ≤ V₂ p 0)
    (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G)
    (hV₁_c : ∀ i : Fin M, ContinuousOn (V₁ i) (Ici (0 : ℝ)))
    (hV₃_c : ∀ i : Fin M, ContinuousOn (V₃ i) (Ici (0 : ℝ)))
    (hV₂_c : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (hF_c : ContinuousOn F (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (hG_c : ContinuousOn G (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))) :
    let Φh := systemDiscretePhi (d := d) (q := q) T hT hNT hNs V₁ V₃ V₂ F G
    IsProper Φh ∧ Convex ℝ {p : _ × ℝ | Φh p.1 ≤ p.2} ∧ LowerSemicontinuous Φh :=
  ⟨isProper_systemDiscretePhi hT hNT hNs F G hV₁_0 hV₃_0 hV₂_0,
   convex_epigraph_systemDiscretePhi hT hNT hNs hV₁ hV₃ hV₂ hF hV₁_0 hV₃_0 hV₂_0 hG,
   lowerSemicontinuous_systemDiscretePhi hT hNT hNs hV₁_0 hV₃_0 hV₂_0
     hV₁_c hV₃_c hV₂_c hF_c hG_c⟩

section SystemAlg2Equiv
variable (β : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T) {M R d N_T N_s q k : ℕ}
  (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₃ : Fin M → ℝ → ℝ}
  {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F G : (Fin M → ℝ) → ℝ}
  (hV₁ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ i))
  (hV₃ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ i))
  (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
  (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
  (hV₁_0 : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃_0 : ∀ i : Fin M, 0 ≤ V₃ i 0)
  (hV₂_0 : ∀ p : Fin R, 0 ≤ V₂ p 0) (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G)
  (hV₁_c : ∀ i : Fin M, ContinuousOn (V₁ i) (Ici (0 : ℝ)))
  (hV₃_c : ∀ i : Fin M, ContinuousOn (V₃ i) (Ici (0 : ℝ)))
  (hV₂_c : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
  (hF_c : ContinuousOn F (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
  (hG_c : ContinuousOn G (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
include hr hV₁ hV₃ hV₂ hF hV₁_0 hV₃_0 hV₂_0 hG hV₁_c hV₃_c hV₂_c hF_c hG_c

/-- Moreau identity between modified and standard ALG2 Steps B–C on `(SY-scalarh3)`. -/
theorem systemModifiedAlg2_eq_alg2 (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    let Φh := systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G
    let Λ := systemDiscreteOpCLM β T Γ hT hNT hNs
    modifiedAlg2StepB Φh r (alg2Bar Λ r z Φ) =
      alg2StepC Λ r z Φ (alg2StepB Φh r (alg2Bar Λ r z Φ)) ∧
    modifiedAlg2StepC r (alg2Bar Λ r z Φ) (modifiedAlg2StepB Φh r (alg2Bar Λ r z Φ)) =
      alg2StepB Φh r (alg2Bar Λ r z Φ) :=
  let f := systemDiscretePhi_facts hT hNT hNs hV₁ hV₃ hV₂ hF hV₁_0 hV₃_0 hV₂_0 hG
    hV₁_c hV₃_c hV₂_c hF_c hG_c
  AugmentedLagrangian.modifiedAlg2_eq_alg2 f.1 f.2.1 f.2.2
    (systemDiscreteOpCLM β T Γ hT hNT hNs) hr z Φ

/-- Exact iterate-level identity between `systemModifiedAlg2Step` and `systemAlg2Step`. -/
theorem systemModifiedAlg2Step_eq_systemAlg2Step (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : SystemAlg2State T M R d N_T N_s q k hT hNT hNs) :
    systemModifiedAlg2Step β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 s =
      systemAlg2Step β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 s :=
  let f := systemDiscretePhi_facts hT hNT hNs hV₁ hV₃ hV₂ hF hV₁_0 hV₃_0 hV₂_0 hG
    hV₁_c hV₃_c hV₂_c hF_c hG_c
  AugmentedLagrangian.modifiedAlg2Step_eq_alg2Step f.1 f.2.1 f.2.2
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) hr s

/-- Standard ALG2 Steps A–C fixed-point characterization as augmented saddle points. -/
theorem systemAlg2_fixed_iff_isSystemAugSaddle (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    let Φh := systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G
    let Λ := systemDiscreteOpCLM β T Γ hT hNT hNs
    let ℓ := systemInitCLM (q := q) ρ0 T hT hNT hNs
    (IsAlg2StepA Λ ℓ r z zStar Φ ∧
      zStar = alg2StepB Φh r (alg2Bar Λ r z Φ) ∧ z = alg2StepC Λ r z Φ zStar) ↔
      IsAugSplitSaddle Φh Λ ℓ r z Φ zStar :=
  let f := systemDiscretePhi_facts hT hNT hNs hV₁ hV₃ hV₂ hF hV₁_0 hV₃_0 hV₂_0 hG
    hV₁_c hV₃_c hV₂_c hF_c hG_c
  AugmentedLagrangian.alg2_fixed_iff_isAugSplitSaddle f.1 f.2.1 f.2.2
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) hr z Φ zStar

/-- Modified ALG2 Steps A–C fixed-point characterization as augmented saddle points. -/
theorem systemModifiedAlg2_fixed_iff_isSystemAugSaddle (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)
    (zStar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    let Φh := systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G
    let Λ := systemDiscreteOpCLM β T Γ hT hNT hNs
    let ℓ := systemInitCLM (q := q) ρ0 T hT hNT hNs
    (IsAlg2StepA Λ ℓ r z zStar Φ ∧ z = modifiedAlg2StepB Φh r (alg2Bar Λ r z Φ) ∧
      zStar = modifiedAlg2StepC r (alg2Bar Λ r z Φ) z) ↔
      IsAugSplitSaddle Φh Λ ℓ r z Φ zStar :=
  let f := systemDiscretePhi_facts hT hNT hNs hV₁ hV₃ hV₂ hF hV₁_0 hV₃_0 hV₂_0 hG
    hV₁_c hV₃_c hV₂_c hF_c hG_c
  AugmentedLagrangian.modifiedAlg2_fixed_iff_isAugSplitSaddle f.1 f.2.1 f.2.2
    (systemDiscreteOpCLM β T Γ hT hNT hNs) (systemInitCLM (q := q) ρ0 T hT hNT hNs) hr z Φ zStar

end SystemAlg2Equiv

/-! ### 2. Nodal Bar-Values `(barX)`, Step B Profiles `(eqn-rho1)`–`(eqn-rho2)`, & Step C -/

section SystemAlg2BarUVars
variable (β r T : ℝ) {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T)
  (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
  (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)

/-- Nodal bar-value vector `ū_{ij}^ℓ = 𝒟Φ_{ij}^ℓ + u_{ij}^{ℓ-1} / r` at space-time node `idx`. -/
def systemAlg2BarU (idx : STNodeIdx d N_T N_s q) : SystemPointSpace M R d :=
  systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val) (spaceTimeGLNode T N_T N_s q idx) +
    r⁻¹ • (WithLp.fst z).toFun idx

/-- Unapplied definitional unfolding of `systemAlg2BarU`. -/
theorem systemAlg2BarU_def :
    systemAlg2BarU β r T Γ hT hNT hNs z Φ = fun idx ↦
      systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
        (spaceTimeGLNode T N_T N_s q idx) + r⁻¹ • (WithLp.fst z).toFun idx := by rfl

@[simp, grind =] theorem systemAlg2BarU_apply (idx : STNodeIdx d N_T N_s q) :
    systemAlg2BarU β r T Γ hT hNT hNs z Φ idx =
      systemDiffOp β Γ (fun i ↦ (Φ i).1.val, fun i ↦ (Φ i).2.val)
        (spaceTimeGLNode T N_T N_s q idx) + r⁻¹ • (WithLp.fst z).toFun idx := by rfl

/-- Identification of `systemAlg2BarU` with the first coordinate of `alg2Bar`. -/
theorem systemAlg2BarU_eq_alg2Bar_fst :
    (⟨systemAlg2BarU β r T Γ hT hNT hNs z Φ⟩ :
      WeightedPiL2 (spaceTimeGLWeight T N_T N_s q) (spaceTimeGLWeight_pos hT hNT hNs q)
        (SystemPointSpace M R d)) =
      (alg2Bar (systemDiscreteOpCLM β T Γ hT hNT hNs) r z Φ).ofLp.1 := by
  refine WeightedPiL2.ext fun idx ↦ ?_; dsimp only; rw [alg2Bar_def, systemAlg2BarU_apply]
  change _ = (WithLp.fst (systemDiscreteOpCLM β T Γ hT hNT hNs Φ + r⁻¹ • z)).toFun idx
  rw [WithLp.add_fst, WithLp.smul_fst, WeightedPiL2.add_toFun, WeightedPiL2.smul_toFun,
    systemDiscreteOpCLM_fst_toFun]

end SystemAlg2BarUVars

section SystemAlg2BarRhoVars
variable (r T : ℝ) {M R d N_T N_s q k : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
  (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
  (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs)

/-- Nodal terminal bar-density vector `ρ̄_{T,i}^ℓ = ρ_{T,i}^{ℓ-1} / r - φ_h^ℓ(T, ξ_i)`. -/
def systemAlg2BarRhoT (ix : SNodeIdx d N_s q) : EuclideanSpace ℝ (Fin M) :=
  r⁻¹ • (WithLp.snd z).toFun ix -
    WithLp.toLp 2 (fun i : Fin M ↦ (Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix)))

/-- Unapplied definitional unfolding of `systemAlg2BarRhoT`. -/
theorem systemAlg2BarRhoT_def :
    systemAlg2BarRhoT r T hT hNT hNs z Φ = fun ix ↦ r⁻¹ • (WithLp.snd z).toFun ix -
      WithLp.toLp 2 (fun i : Fin M ↦ (Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix))) := by
  rfl

@[simp, grind =] theorem systemAlg2BarRhoT_apply (ix : SNodeIdx d N_s q) :
    systemAlg2BarRhoT r T hT hNT hNs z Φ ix = r⁻¹ • (WithLp.snd z).toFun ix -
      WithLp.toLp 2 (fun i : Fin M ↦ (Φ i).1.val (spaceTimePair T (spatialGLNode N_s q ix))) := by
  rfl

end SystemAlg2BarRhoVars

/-- Identification of `systemAlg2BarRhoT` with the second coordinate of `alg2Bar`. -/
theorem systemAlg2BarRhoT_eq_alg2Bar_snd (β r T : ℝ) {M R d N_T N_s q k : ℕ}
    (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs)
    (Φ : SystemDiscreteH1 T M d N_T N_s k hT hNT hNs) :
    (⟨systemAlg2BarRhoT r T hT hNT hNs z Φ⟩ :
      WeightedPiL2 (spatialGLWeight N_s q) (spatialGLWeight_pos hNs q)
        (EuclideanSpace ℝ (Fin M))) =
      (alg2Bar (systemDiscreteOpCLM β T Γ hT hNT hNs) r z Φ).ofLp.2 := by
  refine WeightedPiL2.ext fun ix ↦ ?_; ext i; dsimp only
  rw [alg2Bar_def, systemAlg2BarRhoT_apply]
  change (r⁻¹ • (WithLp.snd z).toFun ix - _).ofLp i =
    ((WithLp.snd (systemDiscreteOpCLM β T Γ hT hNT hNs Φ + r⁻¹ • z)).toFun ix).ofLp i
  rw [WithLp.add_snd, WithLp.smul_snd, WeightedPiL2.add_toFun, WeightedPiL2.smul_toFun,
    systemDiscreteOpCLM_snd_toFun]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

section SystemStepBProfileVars
variable {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (F : (Fin M → ℝ) → ℝ) (r : ℝ) {d : ℕ} (uBar : SystemPointSpace M R d)

/-- `M`-dimensional Step B space-time nodal density objective `L_{ij}(bm\uprho)`. -/
def systemStepBProfile (ρ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (∑ m : Fin M, (r ^ 2 * ‖uBar.m m‖ ^ 2 / (r + V₁ m (ρ m)) +
      r ^ 2 * ‖uBar.n m‖ ^ 2 / (r + V₃ m (ρ m)) + (ρ m - r * uBar.ρ m) ^ 2 / r)) -
    2 * F (fun m ↦ ρ m) + ∑ p : Fin R, r ^ 2 * |uBar.s p| ^ 2 / (r + V₂ p (fun m ↦ ρ m))

/-- Unapplied definitional unfolding of `systemStepBProfile`. -/
theorem systemStepBProfile_def :
    systemStepBProfile V₁ V₃ V₂ F r uBar = fun ρ ↦
      (∑ m : Fin M, (r ^ 2 * ‖uBar.m m‖ ^ 2 / (r + V₁ m (ρ m)) +
          r ^ 2 * ‖uBar.n m‖ ^ 2 / (r + V₃ m (ρ m)) + (ρ m - r * uBar.ρ m) ^ 2 / r)) -
        2 * F (fun m ↦ ρ m) + ∑ p : Fin R, r ^ 2 * |uBar.s p| ^ 2 / (r + V₂ p (fun m ↦ ρ m)) := by
  rfl

@[simp, grind =] theorem systemStepBProfile_apply (ρ : EuclideanSpace ℝ (Fin M)) :
    systemStepBProfile V₁ V₃ V₂ F r uBar ρ =
      (∑ m : Fin M, (r ^ 2 * ‖uBar.m m‖ ^ 2 / (r + V₁ m (ρ m)) +
          r ^ 2 * ‖uBar.n m‖ ^ 2 / (r + V₃ m (ρ m)) + (ρ m - r * uBar.ρ m) ^ 2 / r)) -
        2 * F (fun m ↦ ρ m) + ∑ p : Fin R, r ^ 2 * |uBar.s p| ^ 2 / (r + V₂ p (fun m ↦ ρ m)) := by
  rfl

end SystemStepBProfileVars

section SystemTermStepBProfileVars
variable {M : ℕ} (G : (Fin M → ℝ) → ℝ) (r : ℝ) (ρTBar : EuclideanSpace ℝ (Fin M))

/-- `M`-dimensional Step B spatial terminal density objective `L_{T,i}(bm\uprho)`. -/
def systemTermStepBProfile (ρ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  2 * G (fun m ↦ ρ m) + ‖ρ - r • ρTBar‖ ^ 2 / r

/-- Unapplied definitional unfolding of `systemTermStepBProfile`. -/
theorem systemTermStepBProfile_def :
    systemTermStepBProfile G r ρTBar = fun ρ ↦ 2 * G (fun m ↦ ρ m) + ‖ρ - r • ρTBar‖ ^ 2 / r := by
  rfl

@[simp, grind =] theorem systemTermStepBProfile_apply (ρ : EuclideanSpace ℝ (Fin M)) :
    systemTermStepBProfile G r ρTBar ρ = 2 * G (fun m ↦ ρ m) + ‖ρ - r • ρTBar‖ ^ 2 / r := by rfl

end SystemTermStepBProfileVars

section SystemStepCPtVars
variable {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (r : ℝ) {d : ℕ}
  (uBar : SystemPointSpace M R d) (ρ : EuclideanSpace ℝ (Fin M))

/-- Closed-form Step C primal state update reconstructing `(ρ, m, s, n)` from `ρ` and `uBar`
(with repaired reaction-source LHS `s_{p,ij}^ℓ`). -/
def systemStepCPt : SystemPointSpace M R d :=
  mkSystemPt ρ
    (WithLp.toLp 2 fun m : Fin M ↦ (r * V₁ m (ρ m) / (r + V₁ m (ρ m))) • uBar.m m)
    (WithLp.toLp 2 fun p : Fin R ↦ (r * V₂ p (fun m ↦ ρ m) / (r + V₂ p (fun m ↦ ρ m))) * uBar.s p)
    (WithLp.toLp 2 fun m : Fin M ↦ (r * V₃ m (ρ m) / (r + V₃ m (ρ m))) • uBar.n m)

/-- Definitional unfolding of `systemStepCPt`. -/
theorem systemStepCPt_def :
    systemStepCPt V₁ V₃ V₂ r uBar ρ = mkSystemPt ρ
      (WithLp.toLp 2 fun m : Fin M ↦ (r * V₁ m (ρ m) / (r + V₁ m (ρ m))) • uBar.m m)
      (WithLp.toLp 2 fun p : Fin R ↦
        (r * V₂ p (fun m ↦ ρ m) / (r + V₂ p (fun m ↦ ρ m))) * uBar.s p)
      (WithLp.toLp 2 fun m : Fin M ↦ (r * V₃ m (ρ m) / (r + V₃ m (ρ m))) • uBar.n m) := by rfl

@[simp, grind =] theorem systemStepCPt_ρ :
    (systemStepCPt V₁ V₃ V₂ r uBar ρ).ρ = ρ := by rw [systemStepCPt_def, SystemPointSpace.ρ_mk]

@[simp, grind =] theorem systemStepCPt_m :
    (systemStepCPt V₁ V₃ V₂ r uBar ρ).m =
      WithLp.toLp 2 fun m : Fin M ↦ (r * V₁ m (ρ m) / (r + V₁ m (ρ m))) • uBar.m m := by
  rw [systemStepCPt_def, SystemPointSpace.m_mk]

@[simp, grind =] theorem systemStepCPt_s :
    (systemStepCPt V₁ V₃ V₂ r uBar ρ).s = WithLp.toLp 2 fun p : Fin R ↦
      (r * V₂ p (fun m ↦ ρ m) / (r + V₂ p (fun m ↦ ρ m))) * uBar.s p := by
  rw [systemStepCPt_def, SystemPointSpace.s_mk]

@[simp, grind =] theorem systemStepCPt_n :
    (systemStepCPt V₁ V₃ V₂ r uBar ρ).n =
      WithLp.toLp 2 fun m : Fin M ↦ (r * V₃ m (ρ m) / (r + V₃ m (ρ m))) • uBar.n m := by
  rw [systemStepCPt_def, SystemPointSpace.n_mk]

/-- Closed-form Step C dual state update `(ρ^*, m^*, s^*, n^*)` from `ρ` and `uBar`. -/
def systemStepCDualPt : SystemPointSpace M R d :=
  mkSystemPt (uBar.ρ - r⁻¹ • ρ)
    (WithLp.toLp 2 fun m : Fin M ↦ (r / (r + V₁ m (ρ m))) • uBar.m m)
    (WithLp.toLp 2 fun p : Fin R ↦ (r / (r + V₂ p (fun m ↦ ρ m))) * uBar.s p)
    (WithLp.toLp 2 fun m : Fin M ↦ (r / (r + V₃ m (ρ m))) • uBar.n m)

/-- Definitional unfolding of `systemStepCDualPt`. -/
theorem systemStepCDualPt_def :
    systemStepCDualPt V₁ V₃ V₂ r uBar ρ = mkSystemPt (uBar.ρ - r⁻¹ • ρ)
      (WithLp.toLp 2 fun m : Fin M ↦ (r / (r + V₁ m (ρ m))) • uBar.m m)
      (WithLp.toLp 2 fun p : Fin R ↦ (r / (r + V₂ p (fun m ↦ ρ m))) * uBar.s p)
      (WithLp.toLp 2 fun m : Fin M ↦ (r / (r + V₃ m (ρ m))) • uBar.n m) := by rfl

@[simp, grind =] theorem systemStepCDualPt_ρ :
    (systemStepCDualPt V₁ V₃ V₂ r uBar ρ).ρ = uBar.ρ - r⁻¹ • ρ := by
  rw [systemStepCDualPt_def, SystemPointSpace.ρ_mk]

@[simp, grind =] theorem systemStepCDualPt_m :
    (systemStepCDualPt V₁ V₃ V₂ r uBar ρ).m =
      WithLp.toLp 2 fun m : Fin M ↦ (r / (r + V₁ m (ρ m))) • uBar.m m := by
  rw [systemStepCDualPt_def, SystemPointSpace.m_mk]

@[simp, grind =] theorem systemStepCDualPt_s :
    (systemStepCDualPt V₁ V₃ V₂ r uBar ρ).s =
      WithLp.toLp 2 fun p : Fin R ↦ (r / (r + V₂ p (fun m ↦ ρ m))) * uBar.s p := by
  rw [systemStepCDualPt_def, SystemPointSpace.s_mk]

@[simp, grind =] theorem systemStepCDualPt_n :
    (systemStepCDualPt V₁ V₃ V₂ r uBar ρ).n =
      WithLp.toLp 2 fun m : Fin M ↦ (r / (r + V₃ m (ρ m))) • uBar.n m := by
  rw [systemStepCDualPt_def, SystemPointSpace.n_mk]

end SystemStepCPtVars

private lemma half_vp_ne_bot {E : Type*} [NormedAddCommGroup E] (v : E) (t : ℝ) :
    ((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective v t ≠ ⊥ := by
  have hnb := Convex.vectorPerspective_ne_bot v t
  induction h : Convex.vectorPerspective v t using EReal.rec with
  | bot => exact absurd h hnb
  | top => simp [EReal.coe_mul_top_of_pos (inv_pos.mpr zero_lt_two)]
  | coe x => simp [← EReal.coe_mul]

private lemma coe_sum_sys_alg2 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih => simp [Finset.sum_insert hat, EReal.coe_add, ih]

private lemma sum_ne_bot_sys {ι : Type*} [Fintype ι] {f : ι → EReal}
    (hf : ∀ i, f i ≠ ⊥) : (∑ i : ι, f i) ≠ ⊥ :=
  Finset.sum_induction _ (· ≠ ⊥) (fun _ _ h1 h2 ↦ EReal.add_ne_bot_iff.mpr ⟨h1, h2⟩) (by simp)
    fun i _ ↦ hf i

private def vpProxSum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (r : ℝ) (v : ι → ℝ) (b u : ι → E) : EReal :=
  ∑ i : ι, (((2⁻¹ : ℝ) : EReal) * Convex.vectorPerspective (u i) (v i) +
    (((2 * r)⁻¹ * ‖u i - r • b i‖ ^ 2 : ℝ) : EReal))

private lemma vpProxSum_ne_bot {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (r : ℝ) (v : ι → ℝ) (b u : ι → E) : vpProxSum r v b u ≠ ⊥ :=
  sum_ne_bot_sys fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨half_vp_ne_bot _ _, EReal.coe_ne_bot _⟩

private lemma coe_add_lt_add_of_lt_of_le {c d : ℝ} {x y : EReal}
    (hxb : x ≠ ⊥) (hyb : y ≠ ⊥) (hlt : (c : EReal) < x) (hle : (d : EReal) ≤ y) :
    ((c + d : ℝ) : EReal) < x + y := by
  induction x using EReal.rec <;> induction y using EReal.rec <;>
    simp_all [EReal.top_add_of_ne_bot, EReal.add_top_of_ne_bot, ← EReal.coe_add, EReal.coe_lt_top]
  linarith

private lemma finset_sum_ereal_lt_of_le_of_exists_lt {ι : Type*} [Fintype ι]
    {f : ι → ℝ} {g : ι → EReal} (hg : ∀ i, g i ≠ ⊥) (hle : ∀ i, (f i : EReal) ≤ g i)
    (i₀ : ι) (hlt : (f i₀ : EReal) < g i₀) : ((∑ i : ι, f i : ℝ) : EReal) < ∑ i : ι, g i := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀), EReal.coe_add, coe_sum_sys_alg2]
  have hrest_le : (∑ i ∈ Finset.univ.erase i₀, (f i : EReal)) ≤ ∑ i ∈ Finset.univ.erase i₀, g i :=
    Finset.sum_le_sum fun i _ ↦ hle i
  have hrest_nb : (∑ i ∈ Finset.univ.erase i₀, g i) ≠ ⊥ := Finset.sum_induction _ (· ≠ ⊥)
    (fun _ _ h1 h2 ↦ EReal.add_ne_bot_iff.mpr ⟨h1, h2⟩) (by simp) fun i _ ↦ hg i
  rw [← coe_sum_sys_alg2] at hrest_le ⊢
  exact coe_add_lt_add_of_lt_of_le (hg i₀) hrest_nb hlt hrest_le

private lemma ereal_rearr_three {a b c : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (x₁ x₂ x₃ y₁ y₂ : ℝ) : (a + b + c + (y₁ : EReal)) + ((x₁ + x₂ + x₃ + y₂ : ℝ) : EReal) =
      (a + (x₁ : EReal)) + (b + (x₂ : EReal)) + (c + (x₃ : EReal)) + ((y₁ + y₂ : ℝ) : EReal) := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> induction c using EReal.rec <;>
    simp_all [EReal.top_add_of_ne_bot, EReal.add_top_of_ne_bot, ← EReal.coe_add]; ring

private lemma systemH_proximal_decomp {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) {r : ℝ} {d : ℕ}
    (uBar z : SystemPointSpace M R d) (hz : ∀ m : Fin M, 0 ≤ z.ρ m) :
    systemH V₁ V₃ V₂ F z + ((‖z - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) =
      vpProxSum r (fun m ↦ V₁ m (z.ρ m)) uBar.m z.m +
      vpProxSum r (fun m ↦ V₃ m (z.ρ m)) uBar.n z.n +
      vpProxSum r (fun p ↦ V₂ p (fun m ↦ z.ρ m)) uBar.s z.s +
      (((-F (fun m ↦ z.ρ m)) +
        ∑ m : Fin M, (z.ρ m - r * uBar.ρ m) ^ 2 / (2 * r) : ℝ) : EReal) := by
  have hnorm : ‖z - r • uBar‖ ^ 2 / (2 * r) =
      (∑ m : Fin M, (2 * r)⁻¹ * ‖z.m m - r • uBar.m m‖ ^ 2) +
      (∑ m : Fin M, (2 * r)⁻¹ * ‖z.n m - r • uBar.n m‖ ^ 2) +
      (∑ p : Fin R, (2 * r)⁻¹ * ‖z.s p - r • uBar.s p‖ ^ 2) +
      ∑ m : Fin M, (z.ρ m - r * uBar.ρ m) ^ 2 / (2 * r) := by
    rw [SystemPointSpace.norm_sq_eq]
    simp only [SystemPointSpace.ρ_sub, SystemPointSpace.ρ_smul, SystemPointSpace.m_sub,
      SystemPointSpace.m_smul, SystemPointSpace.s_sub, SystemPointSpace.s_smul,
      SystemPointSpace.n_sub, SystemPointSpace.n_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs, add_div, Finset.sum_div]
    simp_rw [div_eq_inv_mul]; ring
  rw [systemH_of_nonneg _ _ _ _ hz, Finset.sum_add_distrib, hnorm, ereal_rearr_three
    (sum_ne_bot_sys fun m ↦ half_vp_ne_bot (z.m m) (V₁ m (z.ρ m)))
    (sum_ne_bot_sys fun m ↦ half_vp_ne_bot (z.n m) (V₃ m (z.ρ m)))
    (sum_ne_bot_sys fun p ↦ half_vp_ne_bot (z.s p) (V₂ p (fun m ↦ z.ρ m))) _ _ _ _ _]
  simp only [vpProxSum, coe_sum_sys_alg2, Finset.sum_add_distrib]

private lemma sum_half_vp_proximal_at_opt {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (b : ι → E) :
    vpProxSum r v b (fun i ↦ (r * v i / (r + v i)) • b i) =
      ((∑ i : ι, (r ^ 2 / (2 * (r + v i))) * ‖b i‖ ^ 2 : ℝ) : EReal) := by
  rw [vpProxSum, coe_sum_sys_alg2]
  exact Finset.sum_congr rfl fun i _ ↦
    Convex.half_vectorPerspective_add_proximal_eq_at_opt hr (hv i) (b i)

private lemma sum_half_vp_proximal_le {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (b u : ι → E) :
    ((∑ i : ι, (r ^ 2 / (2 * (r + v i))) * ‖b i‖ ^ 2 : ℝ) : EReal) ≤ vpProxSum r v b u := by
  rw [vpProxSum, coe_sum_sys_alg2]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Convex.half_vectorPerspective_add_proximal_eq_at_opt hr (hv i) (b i)]
  exact Convex.half_vectorPerspective_add_proximal_le hr (hv i) (b i) (u i)

private lemma sum_half_vp_proximal_lt {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {b u : ι → E}
    (hne : u ≠ fun i ↦ (r * v i / (r + v i)) • b i) :
    ((∑ i : ι, (r ^ 2 / (2 * (r + v i))) * ‖b i‖ ^ 2 : ℝ) : EReal) < vpProxSum r v b u := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, u i₀ ≠ (r * v i₀ / (r + v i₀)) • b i₀ := by
    by_contra h; push Not at h; exact hne (funext h)
  rw [vpProxSum]; refine finset_sum_ereal_lt_of_le_of_exists_lt
    (fun i ↦ EReal.add_ne_bot_iff.mpr ⟨half_vp_ne_bot _ _, EReal.coe_ne_bot _⟩) (fun i ↦ ?_) i₀ ?_
  · rw [← Convex.half_vectorPerspective_add_proximal_eq_at_opt hr (hv i) (b i)]
    exact Convex.half_vectorPerspective_add_proximal_le hr (hv i) (b i) (u i)
  · have hlt := Convex.half_vectorPerspective_add_proximal_lt hr (hv i₀) (b i₀) hi₀
    rwa [Convex.half_vectorPerspective_add_proximal_eq_at_opt hr (hv i₀) (b i₀)] at hlt

private lemma vpProxSum_opt_le {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (b u : ι → E) :
    vpProxSum r v b (fun i ↦ (r * v i / (r + v i)) • b i) ≤ vpProxSum r v b u := by
  rw [sum_half_vp_proximal_at_opt hr v hv b]; exact sum_half_vp_proximal_le hr v hv b u

private lemma half_systemStepBProfile_eq {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) {d : ℕ}
    (uBar : SystemPointSpace M R d) {ρ : EuclideanSpace ℝ (Fin M)}
    (hV₁ : ∀ m : Fin M, 0 ≤ V₁ m (ρ m)) (hV₃ : ∀ m : Fin M, 0 ≤ V₃ m (ρ m))
    (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p (fun m ↦ ρ m)) :
    ((∑ m : Fin M, (r ^ 2 / (2 * (r + V₁ m (ρ m)))) * ‖uBar.m m‖ ^ 2) +
      (∑ m : Fin M, (r ^ 2 / (2 * (r + V₃ m (ρ m)))) * ‖uBar.n m‖ ^ 2) +
      (∑ p : Fin R, (r ^ 2 / (2 * (r + V₂ p (fun m ↦ ρ m)))) * |uBar.s p| ^ 2) +
      ((-F (fun m ↦ ρ m)) + ∑ m : Fin M, (ρ m - r * uBar.ρ m) ^ 2 / (2 * r))) =
      2⁻¹ * systemStepBProfile V₁ V₃ V₂ F r uBar ρ := by
  rw [systemStepBProfile_apply]
  have hs1 : 2⁻¹ * (∑ m : Fin M, (r ^ 2 * ‖uBar.m m‖ ^ 2 / (r + V₁ m (ρ m)) +
      r ^ 2 * ‖uBar.n m‖ ^ 2 / (r + V₃ m (ρ m)) + (ρ m - r * uBar.ρ m) ^ 2 / r)) =
      (∑ m : Fin M, (r ^ 2 / (2 * (r + V₁ m (ρ m)))) * ‖uBar.m m‖ ^ 2) +
      (∑ m : Fin M, (r ^ 2 / (2 * (r + V₃ m (ρ m)))) * ‖uBar.n m‖ ^ 2) +
      ∑ m : Fin M, (ρ m - r * uBar.ρ m) ^ 2 / (2 * r) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1p := (add_pos_of_pos_of_nonneg hr (hV₁ m)).ne'
    have h3p := (add_pos_of_pos_of_nonneg hr (hV₃ m)).ne'; field_simp [hr.ne', h1p, h3p]
  have hs2 : 2⁻¹ * (∑ p : Fin R, r ^ 2 * |uBar.s p| ^ 2 / (r + V₂ p (fun m ↦ ρ m))) =
      ∑ p : Fin R, (r ^ 2 / (2 * (r + V₂ p (fun m ↦ ρ m)))) * |uBar.s p| ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h2p := (add_pos_of_pos_of_nonneg hr (hV₂ p)).ne'; field_simp [h2p]
  rw [mul_add, mul_sub, hs1, hs2]; ring

private lemma systemH_proximal_at_stepCPt {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) {d : ℕ}
    (uBar : SystemPointSpace M R d) {ρ : EuclideanSpace ℝ (Fin M)} (hρ : ∀ m : Fin M, 0 ≤ ρ m)
    (hV₁ : ∀ m : Fin M, 0 ≤ V₁ m (ρ m)) (hV₃ : ∀ m : Fin M, 0 ≤ V₃ m (ρ m))
    (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p (fun m ↦ ρ m)) :
    systemH V₁ V₃ V₂ F (systemStepCPt V₁ V₃ V₂ r uBar ρ) +
      ((‖systemStepCPt V₁ V₃ V₂ r uBar ρ - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) =
      ((2⁻¹ * systemStepBProfile V₁ V₃ V₂ F r uBar ρ : ℝ) : EReal) := by
  rw [systemH_proximal_decomp V₁ V₃ V₂ F uBar _ (by rw [systemStepCPt_ρ]; exact hρ)]
  simp only [systemStepCPt_ρ, systemStepCPt_m, systemStepCPt_s, systemStepCPt_n]
  have h2 := sum_half_vp_proximal_at_opt hr (fun p ↦ V₂ p (fun m ↦ ρ m)) hV₂ uBar.s
  simp only [smul_eq_mul, Real.norm_eq_abs] at h2
  rw [sum_half_vp_proximal_at_opt hr _ hV₁, sum_half_vp_proximal_at_opt hr _ hV₃, h2,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  exact half_systemStepBProfile_eq V₁ V₃ V₂ F hr uBar hV₁ hV₃ hV₂

private lemma coe_add3_lt_add3 {a₁ a₂ a₃ : ℝ} {b₁ b₂ b₃ : EReal}
    (hb₁ : b₁ ≠ ⊥) (hb₂ : b₂ ≠ ⊥) (hb₃ : b₃ ≠ ⊥)
    (h₁ : (a₁ : EReal) ≤ b₁) (h₂ : (a₂ : EReal) ≤ b₂) (h₃ : (a₃ : EReal) ≤ b₃)
    (h : (a₁ : EReal) < b₁ ∨ (a₂ : EReal) < b₂ ∨ (a₃ : EReal) < b₃) :
    ((a₁ + a₂ + a₃ : ℝ) : EReal) < b₁ + b₂ + b₃ := by
  rcases h with hlt | hlt | hlt
  · exact coe_add_lt_add_of_lt_of_le (EReal.add_ne_bot_iff.mpr ⟨hb₁, hb₂⟩) hb₃
      (coe_add_lt_add_of_lt_of_le hb₁ hb₂ hlt h₂) h₃
  · rw [add_comm a₁ a₂, add_comm b₁ b₂]
    exact coe_add_lt_add_of_lt_of_le (EReal.add_ne_bot_iff.mpr ⟨hb₂, hb₁⟩) hb₃
      (coe_add_lt_add_of_lt_of_le hb₂ hb₁ hlt h₁) h₃
  · rw [add_comm (a₁ + a₂) a₃, add_comm (b₁ + b₂) b₃]
    exact coe_add_lt_add_of_lt_of_le hb₃ (EReal.add_ne_bot_iff.mpr ⟨hb₁, hb₂⟩) hlt
      (EReal.coe_add _ _ ▸ add_le_add h₁ h₂)

private lemma systemH_proximal_strict_lt_of_ne {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) {d : ℕ}
    (uBar u : SystemPointSpace M R d) (hρ : ∀ m : Fin M, 0 ≤ u.ρ m)
    (hV₁ : ∀ m : Fin M, 0 ≤ V₁ m (u.ρ m)) (hV₃ : ∀ m : Fin M, 0 ≤ V₃ m (u.ρ m))
    (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p (fun m ↦ u.ρ m))
    (hne : u ≠ systemStepCPt V₁ V₃ V₂ r uBar u.ρ) :
    ((2⁻¹ * systemStepBProfile V₁ V₃ V₂ F r uBar u.ρ : ℝ) : EReal) <
      systemH V₁ V₃ V₂ F u + ((‖u - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) := by
  let L₁ := ∑ m : Fin M, (r ^ 2 / (2 * (r + V₁ m (u.ρ m)))) * ‖uBar.m m‖ ^ 2
  let L₃ := ∑ m : Fin M, (r ^ 2 / (2 * (r + V₃ m (u.ρ m)))) * ‖uBar.n m‖ ^ 2
  let L₂ := ∑ p : Fin R, (r ^ 2 / (2 * (r + V₂ p (fun m ↦ u.ρ m)))) * |uBar.s p| ^ 2
  let R₁ := vpProxSum r (fun m ↦ V₁ m (u.ρ m)) uBar.m u.m
  let R₃ := vpProxSum r (fun m ↦ V₃ m (u.ρ m)) uBar.n u.n
  let R₂ := vpProxSum r (fun p ↦ V₂ p (fun m ↦ u.ρ m)) uBar.s u.s
  have hS1_le : (L₁ : EReal) ≤ R₁ := sum_half_vp_proximal_le hr _ hV₁ uBar.m u.m
  have hS3_le : (L₃ : EReal) ≤ R₃ := sum_half_vp_proximal_le hr _ hV₃ uBar.n u.n
  have hS2_le : (L₂ : EReal) ≤ R₂ := by
    simpa [L₂, R₂, Real.norm_eq_abs] using sum_half_vp_proximal_le hr _ hV₂ uBar.s u.s
  have hdisj : (L₁ : EReal) < R₁ ∨ (L₃ : EReal) < R₃ ∨ (L₂ : EReal) < R₂ := by
    by_cases hm : u.m = WithLp.toLp 2 fun m : Fin M ↦
        (r * V₁ m (u.ρ m) / (r + V₁ m (u.ρ m))) • uBar.m m
    · by_cases hn : u.n = WithLp.toLp 2 fun m : Fin M ↦
          (r * V₃ m (u.ρ m) / (r + V₃ m (u.ρ m))) • uBar.n m
      · have hs : (fun p ↦ u.s p) ≠ fun p ↦
            (r * V₂ p (fun m ↦ u.ρ m) / (r + V₂ p (fun m ↦ u.ρ m))) • uBar.s p := fun hs_eq ↦
          hne (SystemPointSpace.ext (systemStepCPt_ρ _ _ _ _ _ _).symm
            (hm.trans (systemStepCPt_m _ _ _ _ _ _).symm)
            ((WithLp.ofLp_injective (p := 2) (by simpa [smul_eq_mul] using hs_eq)).trans
              (systemStepCPt_s _ _ _ _ _ _).symm) (hn.trans (systemStepCPt_n _ _ _ _ _ _).symm))
        exact Or.inr (Or.inr (by
          simpa [L₂, R₂, Real.norm_eq_abs] using sum_half_vp_proximal_lt hr hV₂ hs))
      · exact Or.inr (Or.inl (sum_half_vp_proximal_lt hr hV₃
          fun hn_eq ↦ hn (WithLp.ofLp_injective (p := 2) hn_eq)))
    · exact Or.inl (sum_half_vp_proximal_lt hr hV₁
        fun hm_eq ↦ hm (WithLp.ofLp_injective (p := 2) hm_eq))
  have h123 := coe_add3_lt_add3 (vpProxSum_ne_bot _ _ _ _) (vpProxSum_ne_bot _ _ _ _)
    (vpProxSum_ne_bot _ _ _ _) hS1_le hS3_le hS2_le hdisj
  have hfull := coe_add_lt_add_of_lt_of_le (EReal.add_ne_bot_iff.mpr
    ⟨EReal.add_ne_bot_iff.mpr ⟨vpProxSum_ne_bot _ _ _ _, vpProxSum_ne_bot _ _ _ _⟩,
      vpProxSum_ne_bot _ _ _ _⟩) (EReal.coe_ne_bot _) h123 (le_rfl : (((-F (fun m ↦ u.ρ m)) +
      ∑ m : Fin M, (u.ρ m - r * uBar.ρ m) ^ 2 / (2 * r) : ℝ) : EReal) ≤ _)
  dsimp only [L₁, L₃, L₂, R₁, R₃, R₂] at hfull
  rw [half_systemStepBProfile_eq V₁ V₃ V₂ F hr uBar hV₁ hV₃ hV₂,
    ← systemH_proximal_decomp V₁ V₃ V₂ F uBar u hρ] at hfull; exact hfull

/-- Exact reduction of pointwise Moreau–proximal minimization for `systemH` to the
`M`-dimensional Step B density problem and closed-form Step C reconstruction. -/
theorem isMin_systemH_proximal_iff {M R : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} (F : (Fin M → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (hV₁ : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₁ m ρ) (hV₃ : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₃ m ρ)
    (hV₂ : ∀ p : Fin R, ∀ ρ ∈ systemNonnegOrthant M, 0 ≤ V₂ p (fun m ↦ ρ m))
    {d : ℕ} (uBar u : SystemPointSpace M R d) :
    (∀ z : SystemPointSpace M R d,
        systemH V₁ V₃ V₂ F u + ((‖u - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) ≤
          systemH V₁ V₃ V₂ F z + ((‖z - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal)) ↔
      u.ρ ∈ systemNonnegOrthant M ∧
        IsMinOn (systemStepBProfile V₁ V₃ V₂ F r uBar) (systemNonnegOrthant M) u.ρ ∧
        u = systemStepCPt V₁ V₃ V₂ r uBar u.ρ := by
  constructor
  · intro hmin
    have h0_val := systemH_proximal_at_stepCPt V₁ V₃ V₂ F hr uBar (fun _ ↦ le_rfl)
      (fun m ↦ hV₁ m 0 le_rfl) (fun m ↦ hV₃ m 0 le_rfl)
      (fun p ↦ hV₂ p 0 (zero_mem_systemNonnegOrthant M))
    have hu_nt : systemH V₁ V₃ V₂ F u + ((‖u - r • uBar‖ ^ 2 / (2 * r) : ℝ) : EReal) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [h0_val]; exact EReal.coe_ne_top _)
        (hmin (systemStepCPt V₁ V₃ V₂ r uBar 0))
    have hρ : u.ρ ∈ systemNonnegOrthant M := by_contra fun hn ↦ hu_nt (by
      rw [systemH_of_not_nonneg _ _ _ _ ((mem_systemNonnegOrthant_iff u.ρ).not.mp hn),
        EReal.top_add_coe])
    have hρ_nn := (mem_systemNonnegOrthant_iff u.ρ).mp hρ
    have h1u : ∀ m, 0 ≤ V₁ m (u.ρ m) := fun m ↦ hV₁ m (u.ρ m) (hρ_nn m)
    have h3u : ∀ m, 0 ≤ V₃ m (u.ρ m) := fun m ↦ hV₃ m (u.ρ m) (hρ_nn m)
    have h2u : ∀ p, 0 ≤ V₂ p (fun m ↦ u.ρ m) := fun p ↦ hV₂ p u.ρ hρ
    have hu_eq : u = systemStepCPt V₁ V₃ V₂ r uBar u.ρ := by_contra fun hne ↦
      not_lt_of_ge (by
        have hle := hmin (systemStepCPt V₁ V₃ V₂ r uBar u.ρ)
        rwa [systemH_proximal_at_stepCPt V₁ V₃ V₂ F hr uBar hρ_nn h1u h3u h2u] at hle)
        (systemH_proximal_strict_lt_of_ne V₁ V₃ V₂ F hr uBar u hρ_nn h1u h3u h2u hne)
    refine ⟨hρ, fun ρ hρ' ↦ ?_, hu_eq⟩
    have hρ'_nn := (mem_systemNonnegOrthant_iff ρ).mp hρ'
    have hle := hmin (systemStepCPt V₁ V₃ V₂ r uBar ρ)
    rw [hu_eq, systemH_proximal_at_stepCPt V₁ V₃ V₂ F hr uBar hρ_nn h1u h3u h2u,
      systemH_proximal_at_stepCPt V₁ V₃ V₂ F hr uBar hρ'_nn (fun m ↦ hV₁ m (ρ m) (hρ'_nn m))
        (fun m ↦ hV₃ m (ρ m) (hρ'_nn m)) (fun p ↦ hV₂ p ρ hρ'), EReal.coe_le_coe_iff] at hle
    exact le_of_mul_le_mul_left hle (by norm_num)
  · rintro ⟨hρ, hmin_ρ, hu_eq⟩ z; have hρ_nn := (mem_systemNonnegOrthant_iff u.ρ).mp hρ
    rw [hu_eq, systemH_proximal_at_stepCPt V₁ V₃ V₂ F hr uBar hρ_nn
      (fun m ↦ hV₁ m (u.ρ m) (hρ_nn m)) (fun m ↦ hV₃ m (u.ρ m) (hρ_nn m)) (fun p ↦ hV₂ p u.ρ hρ)]
    by_cases hz : z.ρ ∈ systemNonnegOrthant M
    · have hz_nn := (mem_systemNonnegOrthant_iff z.ρ).mp hz
      refine (EReal.coe_le_coe_iff.mpr
        (mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin_ρ z.ρ hz) (by norm_num))).trans ?_
      rw [← systemH_proximal_at_stepCPt V₁ V₃ V₂ F hr uBar hz_nn (fun m ↦ hV₁ m (z.ρ m) (hz_nn m))
          (fun m ↦ hV₃ m (z.ρ m) (hz_nn m)) (fun p ↦ hV₂ p z.ρ hz),
        systemH_proximal_decomp V₁ V₃ V₂ F uBar (systemStepCPt V₁ V₃ V₂ r uBar z.ρ)
          (by rw [systemStepCPt_ρ]; exact hz_nn),
        systemH_proximal_decomp V₁ V₃ V₂ F uBar z hz_nn]
      simp only [systemStepCPt_ρ, systemStepCPt_m, systemStepCPt_s, systemStepCPt_n]
      exact add_le_add (add_le_add (add_le_add
        (vpProxSum_opt_le hr _ (fun m ↦ hV₁ m (z.ρ m) (hz_nn m)) uBar.m z.m)
        (vpProxSum_opt_le hr _ (fun m ↦ hV₃ m (z.ρ m) (hz_nn m)) uBar.n z.n))
        (by simpa [smul_eq_mul] using
          vpProxSum_opt_le hr (fun p ↦ V₂ p (fun m ↦ z.ρ m)) (fun p ↦ hV₂ p z.ρ hz) uBar.s z.s))
        le_rfl
    · rw [systemH_of_not_nonneg _ _ _ _ ((mem_systemNonnegOrthant_iff z.ρ).not.mp hz),
        EReal.top_add_coe]; exact le_top

/-- Equivalence between `u = modifiedAlg2StepB (systemH V₁ V₃ V₂ F) r uBar` and Step B–C. -/
theorem eq_modifiedAlg2StepB_systemH_iff {M R : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F : (Fin M → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hV₁_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₁ m ρ) (hV₃_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₃ m ρ)
    (hV₂_nn : ∀ p : Fin R, ∀ ρ ∈ systemNonnegOrthant M, 0 ≤ V₂ p (fun m ↦ ρ m))
    (hV₁ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ m))
    (hV₃ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ m))
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
    (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
    (hV₁_c : ∀ m : Fin M, ContinuousOn (V₁ m) (Ici (0 : ℝ)))
    (hV₃_c : ∀ m : Fin M, ContinuousOn (V₃ m) (Ici (0 : ℝ)))
    (hV₂_c : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (hF_c : ContinuousOn F (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    {d : ℕ} (uBar u : SystemPointSpace M R d) :
    u = modifiedAlg2StepB (systemH V₁ V₃ V₂ F) r uBar ↔
      u.ρ ∈ systemNonnegOrthant M ∧
        IsMinOn (systemStepBProfile V₁ V₃ V₂ F r uBar) (systemNonnegOrthant M) u.ρ ∧
        u = systemStepCPt V₁ V₃ V₂ r uBar u.ρ := by
  rw [eq_modifiedAlg2StepB_iff_isMin (isProper_systemH F d (fun m ↦ hV₁_nn m 0 le_rfl)
    (fun m ↦ hV₃_nn m 0 le_rfl) (fun p ↦ hV₂_nn p 0 (zero_mem_systemNonnegOrthant M)))
    (convex_epigraph_systemH hV₁ hV₃ hV₂ hF)
    (lowerSemicontinuous_systemH hV₁_c hV₃_c hV₂_c hF_c) hr uBar u,
    isMin_systemH_proximal_iff F hr hV₁_nn hV₃_nn hV₂_nn uBar u]

/-- Exact reduction of pointwise terminal Moreau–proximal minimization for `systemTermG` to the
`M`-dimensional Step B terminal density problem `systemTermStepBProfile`. -/
theorem isMin_systemTermG_proximal_iff {M : ℕ} (G : (Fin M → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (ρTBar ρT : EuclideanSpace ℝ (Fin M)) :
    (∀ z : EuclideanSpace ℝ (Fin M),
        systemTermG G ρT + ((‖ρT - r • ρTBar‖ ^ 2 / (2 * r) : ℝ) : EReal) ≤
          systemTermG G z + ((‖z - r • ρTBar‖ ^ 2 / (2 * r) : ℝ) : EReal)) ↔
      ρT ∈ systemNonnegOrthant M ∧
        IsMinOn (systemTermStepBProfile G r ρTBar) (systemNonnegOrthant M) ρT := by
  have hval {z : EuclideanSpace ℝ (Fin M)} (hz : z ∈ systemNonnegOrthant M) :
      systemTermG G z + ((‖z - r • ρTBar‖ ^ 2 / (2 * r) : ℝ) : EReal) =
        ((2⁻¹ * systemTermStepBProfile G r ρTBar z : ℝ) : EReal) := by
    rw [systemTermG_of_nonneg G ((mem_systemNonnegOrthant_iff z).mp hz), ← EReal.coe_add,
      EReal.coe_eq_coe_iff, systemTermStepBProfile_apply]; field_simp [hr.ne']
  constructor
  · intro hmin
    have hnt : systemTermG G ρT + ((‖ρT - r • ρTBar‖ ^ 2 / (2 * r) : ℝ) : EReal) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hval (zero_mem_systemNonnegOrthant M)]; exact EReal.coe_ne_top _)
        (hmin 0)
    have hρ : ρT ∈ systemNonnegOrthant M := by_contra fun hn ↦ hnt (by
      rw [systemTermG_of_not_nonneg G ((mem_systemNonnegOrthant_iff ρT).not.mp hn),
        EReal.top_add_coe])
    refine ⟨hρ, fun z hz ↦ ?_⟩
    have hle := hmin z; rw [hval hρ, hval hz, EReal.coe_le_coe_iff] at hle
    exact le_of_mul_le_mul_left hle (by norm_num)
  · rintro ⟨hρ, hmin⟩ z; rw [hval hρ]
    by_cases hz : z ∈ systemNonnegOrthant M
    · rw [hval hz, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin z hz) (by norm_num)
    · rw [systemTermG_of_not_nonneg G ((mem_systemNonnegOrthant_iff z).not.mp hz),
        EReal.top_add_coe]; exact le_top

/-- Equivalence between `ρT = modifiedAlg2StepB (systemTermG G) r ρTBar` and terminal Step B. -/
theorem eq_modifiedAlg2StepB_systemTermG_iff {M : ℕ} {G : (Fin M → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G)
    (hG_c : ContinuousOn G (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (ρTBar ρT : EuclideanSpace ℝ (Fin M)) :
    ρT = modifiedAlg2StepB (systemTermG G) r ρTBar ↔
      ρT ∈ systemNonnegOrthant M ∧
        IsMinOn (systemTermStepBProfile G r ρTBar) (systemNonnegOrthant M) ρT := by
  rw [eq_modifiedAlg2StepB_iff_isMin (isProper_systemTermG G) (convex_epigraph_systemTermG hG)
    (lowerSemicontinuous_systemTermG hG_c) hr ρTBar ρT,
    isMin_systemTermG_proximal_iff G hr ρTBar ρT]

/-- Global-to-nodal decoupling of `modifiedAlg2StepB` on `systemDiscretePhi`. -/
theorem modifiedAlg2StepB_systemDiscretePhi {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    {M R d N_T N_s q : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F G : (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ i))
    (hV₃ : ∀ i : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ i))
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
    (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
    (hV₁_0 : ∀ i : Fin M, 0 ≤ V₁ i 0) (hV₃_0 : ∀ i : Fin M, 0 ≤ V₃ i 0)
    (hV₂_0 : ∀ p : Fin R, 0 ≤ V₂ p 0)
    (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G)
    (hV₁_c : ∀ i : Fin M, ContinuousOn (V₁ i) (Ici (0 : ℝ)))
    (hV₃_c : ∀ i : Fin M, ContinuousOn (V₃ i) (Ici (0 : ℝ)))
    (hV₂_c : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (hF_c : ContinuousOn F (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (hG_c : ContinuousOn G (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (zBar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) :
    modifiedAlg2StepB (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G) r zBar = WithLp.toLp 2
      (⟨fun idx ↦ modifiedAlg2StepB (systemH V₁ V₃ V₂ F) r ((WithLp.fst zBar).toFun idx)⟩,
       ⟨fun ix ↦ modifiedAlg2StepB (systemTermG G) r ((WithLp.snd zBar).toFun ix)⟩) := by
  have hH_p := isProper_systemH F d hV₁_0 hV₃_0 hV₂_0
  have hH_c := convex_epigraph_systemH (d := d) hV₁ hV₃ hV₂ hF
  have hH_l := lowerSemicontinuous_systemH (d := d) hV₁_c hV₃_c hV₂_c hF_c
  have hG_p := isProper_systemTermG G; have hG_c' := convex_epigraph_systemTermG hG
  have hG_l := lowerSemicontinuous_systemTermG hG_c
  have hτ : 0 < Real.toNNReal r := Real.toNNReal_pos.mpr hr
  have hcoe : ((Real.toNNReal r : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.le
  have hL : proximalMap (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G) (Real.toNNReal r)
      (r • zBar) = proximalMap (fun z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs ↦
        weightedSumEReal _ _ (fun _ ↦ systemH V₁ V₃ V₂ F) z.ofLp.1 +
        weightedSumEReal _ _ (fun _ ↦ systemTermG G) z.ofLp.2) (Real.toNNReal r)
        (((Real.toNNReal r : ℝ≥0) : ℝ) • zBar) := by rw [hcoe, systemDiscretePhi_def]; rfl
  rw [modifiedAlg2StepB_def, hL,
    proximalMap_withLp_prod_add (isProper_weightedSumEReal fun _ ↦ hH_p)
    (isProper_weightedSumEReal fun _ ↦ hG_p) (convex_epigraph_weightedSumEReal (fun _ ↦ hH_p)
    fun _ ↦ hH_c) (convex_epigraph_weightedSumEReal (fun _ ↦ hG_p) fun _ ↦ hG_c')
    (lowerSemicontinuous_weightedSumEReal (fun _ ↦ hH_p) fun _ ↦ hH_l)
    (lowerSemicontinuous_weightedSumEReal (fun _ ↦ hG_p) fun _ ↦ hG_l) hτ zBar,
    proximalMap_weightedSumEReal (fun _ ↦ hH_p) (fun _ ↦ hH_c) (fun _ ↦ hH_l) hτ,
    proximalMap_weightedSumEReal (fun _ ↦ hG_p) (fun _ ↦ hG_c') (fun _ ↦ hG_l) hτ]
  simp only [hcoe, modifiedAlg2StepB_def]; rfl

/-- Pointwise nodal identity of `modifiedAlg2StepC` on `SystemPointSpace` together with the
closed-form dual flux, source, and density-gradient formulas `(r / (r + V_i ρ)) • bar`. -/
theorem systemModifiedAlg2StepC_stepCPt_eq {M R : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {r : ℝ} (hr : 0 < r) {d : ℕ}
    (uBar : SystemPointSpace M R d) {ρ : EuclideanSpace ℝ (Fin M)}
    (hV₁ : ∀ m : Fin M, 0 ≤ V₁ m (ρ m)) (hV₃ : ∀ m : Fin M, 0 ≤ V₃ m (ρ m))
    (hV₂ : ∀ p : Fin R, 0 ≤ V₂ p (fun m ↦ ρ m)) :
    modifiedAlg2StepC r uBar (systemStepCPt V₁ V₃ V₂ r uBar ρ) =
      systemStepCDualPt V₁ V₃ V₂ r uBar ρ := by
  rw [modifiedAlg2StepC_def]; apply SystemPointSpace.ext
  · rw [SystemPointSpace.ρ_sub, SystemPointSpace.ρ_smul, systemStepCPt_ρ, systemStepCDualPt_ρ]
  · ext m i; simpa [systemStepCPt_m, systemStepCDualPt_m] using congrArg
      (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (Convex.sub_inv_smul_opt_eq hr (hV₁ m) (uBar.m m))
  · ext p; simpa [systemStepCPt_s, systemStepCDualPt_s, smul_eq_mul] using
      Convex.sub_inv_smul_opt_eq hr (hV₂ p) (uBar.s p)
  · ext m i; simpa [systemStepCPt_n, systemStepCDualPt_n] using congrArg
      (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (Convex.sub_inv_smul_opt_eq hr (hV₃ m) (uBar.n m))

/-- Space-time nodal dual update `u_h^* = ū_h - u_h / r` in modified ALG2 Step C. -/
theorem systemModifiedAlg2StepC_fst_toFun (r T : ℝ) {M R d N_T N_s q : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (zBar z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (idx : STNodeIdx d N_T N_s q) :
    (WithLp.fst (modifiedAlg2StepC r zBar z)).toFun idx =
      (WithLp.fst zBar).toFun idx - r⁻¹ • (WithLp.fst z).toFun idx := by
  rw [modifiedAlg2StepC_def]; rfl

/-- Spatial terminal dual update `ρ_{T,h}^* = ρ̄_{T,h} - ρ_{T,h} / r` in modified ALG2 Step C. -/
theorem systemModifiedAlg2StepC_snd_toFun (r T : ℝ) {M R d N_T N_s q : ℕ} (hT : 0 < T)
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (zBar z : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) (ix : SNodeIdx d N_s q) :
    (WithLp.snd (modifiedAlg2StepC r zBar z)).toFun ix =
      (WithLp.snd zBar).toFun ix - r⁻¹ • (WithLp.snd z).toFun ix := by
  rw [modifiedAlg2StepC_def]; rfl

/-! ### 3. Strong Convexity, Unique Step B Solvability, Full Sweep & Non-Vacuity -/

private lemma existsUnique_isMinOn_nonnegOrthant_add_sq_div {M : ℕ}
    {f : EuclideanSpace ℝ (Fin M) → ℝ} (hf_conv : ConvexOn ℝ (systemNonnegOrthant M) f)
    (hf_cont : ContinuousOn f (systemNonnegOrthant M)) {r : ℝ} (hr : 0 < r)
    (b : EuclideanSpace ℝ (Fin M)) :
    ∃! ρStar : EuclideanSpace ℝ (Fin M), ρStar ∈ systemNonnegOrthant M ∧
      IsMinOn (fun ρ ↦ f ρ + ‖ρ - b‖ ^ 2 / r) (systemNonnegOrthant M) ρStar := by
  let g : EuclideanSpace ℝ (Fin M) → ℝ := fun ρ ↦ f ρ + ‖ρ - b‖ ^ 2 / r
  let K₁ := systemNonnegOrthant M ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) 1
  have hK₁_cp : IsCompact K₁ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin M)) 1).inter_left
    (isClosed_systemNonnegOrthant M)
  have h0_K₁ : (0 : EuclideanSpace ℝ (Fin M)) ∈ K₁ :=
    ⟨zero_mem_systemNonnegOrthant M, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨u₀, _, hu₀_min⟩ := hK₁_cp.exists_isMinOn ⟨0, h0_K₁⟩ (hf_cont.mono Set.inter_subset_left)
  let L : ℝ := f 0 - f u₀; have hL_nn : 0 ≤ L := sub_nonneg.mpr (hu₀_min h0_K₁)
  let R : ℝ := max 1 (2 * ‖b‖ + r * L); have hR1 : 1 ≤ R := le_max_left _ _
  let K := systemNonnegOrthant M ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) R
  have h0_K : (0 : EuclideanSpace ℝ (Fin M)) ∈ K :=
    ⟨zero_mem_systemNonnegOrthant M, Metric.mem_closedBall_self (zero_le_one.trans hR1)⟩
  have hK_cp : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin M)) R).inter_left
    (isClosed_systemNonnegOrthant M)
  obtain ⟨ρStar, hρStar_mem, hρStar_min⟩ := hK_cp.exists_isMinOn ⟨0, h0_K⟩
    ((hf_cont.mono Set.inter_subset_left).add
      (((continuous_id.sub continuous_const).norm.pow 2).div_const r).continuousOn)
  have hmin : IsMinOn g (systemNonnegOrthant M) ρStar := fun ρ hρ ↦ by
    rcases le_or_gt ‖ρ‖ R with hle | hgt
    · exact hρStar_min ⟨hρ, mem_closedBall_zero_iff.mpr hle⟩
    · have hn_pos : 0 < ‖ρ‖ := zero_lt_one.trans (hR1.trans_lt hgt)
      let t : ℝ := ‖ρ‖⁻¹; have ht_pos : 0 < t := inv_pos.mpr hn_pos
      have hu_K₁ : t • ρ ∈ K₁ := ⟨(mem_systemNonnegOrthant_iff (t • ρ)).mpr fun m ↦
        mul_nonneg ht_pos.le ((mem_systemNonnegOrthant_iff ρ).mp hρ m),
        mem_closedBall_zero_iff.mpr
          (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, inv_mul_cancel₀ hn_pos.ne'])⟩
      have hconv := hf_conv.2 (zero_mem_systemNonnegOrthant M) hρ
        (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (hR1.trans_lt hgt)).le) ht_pos.le (by ring)
      rw [smul_zero, zero_add] at hconv
      have hf_lb : 0 ≤ f ρ - f 0 + L * ‖ρ‖ := by
        have hmul := mul_le_mul_of_nonneg_left ((hu₀_min hu_K₁).trans hconv) hn_pos.le
        have hlin : ‖ρ‖ * ((1 - t) • f 0 + t • f ρ) = (‖ρ‖ - 1) * f 0 + f ρ := by
          simp only [t, smul_eq_mul]; field_simp [hn_pos.ne']
        rw [hlin] at hmul; dsimp [L]; linarith
      have hR2 : 2 * ‖b‖ + r * L < ‖ρ‖ := (le_max_right _ _).trans_lt hgt
      have hsq : (‖ρ‖ - ‖b‖) ^ 2 ≤ ‖ρ - b‖ ^ 2 := pow_le_pow_left₀
        (by linarith [norm_nonneg b, mul_nonneg hr.le hL_nn, hR2]) (norm_sub_norm_le ρ b) 2
      have hid : r * (g ρ - g 0) = r * (f ρ - f 0) + (‖ρ - b‖ ^ 2 - ‖b‖ ^ 2) := by
        simp only [g, zero_sub, norm_neg]; field_simp [hr.ne']; ring
      have hrg : 0 ≤ r * (g ρ - g 0) := by
        nlinarith [mul_le_mul_of_nonneg_left hf_lb hr.le, mul_nonneg hn_pos.le (sub_pos.mpr hR2).le]
      have h0_le : g ρStar ≤ g 0 := hρStar_min h0_K
      exact h0_le.trans (by linarith [nonneg_of_mul_nonneg_right hrg hr])
  exact ⟨ρStar, ⟨hρStar_mem.1, hmin⟩, fun ρ ⟨hρ, hρ_min⟩ ↦ Convex.eq_of_isMinOn_of_strongConvexOn
    (div_pos zero_lt_two hr) (Convex.strongConvexOn_add_norm_sub_sq_div hf_conv r b)
    hρ hρStar_mem.1 hρ_min hmin⟩

private lemma convexOn_finset_sum_sys {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ C (f i)) : ConvexOn ℝ C (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using convexOn_const 0 hC
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ofLp_smul_add {M : ℕ} (a b : ℝ) (ρ₁ ρ₂ : EuclideanSpace ℝ (Fin M)) :
    (fun m ↦ (a • ρ₁ + b • ρ₂) m) = a • (fun m ↦ ρ₁ m) + b • (fun m ↦ ρ₂ m) :=
  funext fun m ↦ by simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma concaveOn_comp_ofLp {M : ℕ} {g : (Fin M → ℝ) → ℝ}
    (hg : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) g) :
    ConcaveOn ℝ (systemNonnegOrthant M) (fun ρ : EuclideanSpace ℝ (Fin M) ↦ g (fun m ↦ ρ m)) :=
  ⟨convex_systemNonnegOrthant M, fun ρ₁ h₁ ρ₂ h₂ a b ha hb hab ↦ by
    dsimp only; rw [ofLp_smul_add]
    exact hg.2 (fun m _ ↦ (mem_systemNonnegOrthant_iff ρ₁).mp h₁ m)
      (fun m _ ↦ (mem_systemNonnegOrthant_iff ρ₂).mp h₂ m) ha hb hab⟩

private lemma convexOn_comp_ofLp {M : ℕ} {g : (Fin M → ℝ) → ℝ}
    (hg : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) g) :
    ConvexOn ℝ (systemNonnegOrthant M) (fun ρ : EuclideanSpace ℝ (Fin M) ↦ g (fun m ↦ ρ m)) :=
  ⟨convex_systemNonnegOrthant M, fun ρ₁ h₁ ρ₂ h₂ a b ha hb hab ↦ by
    dsimp only; rw [ofLp_smul_add]
    exact hg.2 (fun m _ ↦ (mem_systemNonnegOrthant_iff ρ₁).mp h₁ m)
      (fun m _ ↦ (mem_systemNonnegOrthant_iff ρ₂).mp h₂ m) ha hb hab⟩

private def systemStepBCore {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
    (F : (Fin M → ℝ) → ℝ) (r : ℝ) {d : ℕ} (uBar : SystemPointSpace M R d)
    (ρ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (∑ m : Fin M, (r ^ 2 * ‖uBar.m m‖ ^ 2 / (r + V₁ m (ρ m)) +
      r ^ 2 * ‖uBar.n m‖ ^ 2 / (r + V₃ m (ρ m)))) -
    2 * F (fun m ↦ ρ m) + ∑ p : Fin R, r ^ 2 * |uBar.s p| ^ 2 / (r + V₂ p (fun m ↦ ρ m))

private lemma systemStepBProfile_eq_core_add {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ)
    (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ) (r : ℝ) {d : ℕ}
    (uBar : SystemPointSpace M R d) (ρ : EuclideanSpace ℝ (Fin M)) :
    systemStepBProfile V₁ V₃ V₂ F r uBar ρ =
      systemStepBCore V₁ V₃ V₂ F r uBar ρ + ‖ρ - r • uBar.ρ‖ ^ 2 / r := by
  have hnorm : ‖ρ - r • uBar.ρ‖ ^ 2 / r = ∑ m : Fin M, (ρ m - r * uBar.ρ m) ^ 2 / r := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [systemStepBProfile_apply, systemStepBCore, hnorm]
  simp only [Finset.sum_add_distrib]; ring

private lemma convexOn_coord_mob {M : ℕ} {V : Fin M → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hV_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V m ρ) (hV : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V m))
    {E : Type*} [NormedAddCommGroup E] (w : Fin M → E) (m : Fin M) :
    ConvexOn ℝ (systemNonnegOrthant M) (fun ρ ↦ r ^ 2 * ‖w m‖ ^ 2 / (r + V m (ρ m))) :=
  ⟨convex_systemNonnegOrthant M, fun ρ₁ h₁ ρ₂ h₂ a b ha hb hab ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (Convex.convexOn_shiftedMobilityEnergy hr (hV m) (fun x hx ↦ hV_nn m x hx)
        (w m)).2 ((mem_systemNonnegOrthant_iff ρ₁).mp h₁ m)
          ((mem_systemNonnegOrthant_iff ρ₂).mp h₂ m) ha hb hab⟩

private lemma convexOn_systemStepBCore {M R : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F : (Fin M → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hV₁_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₁ m ρ) (hV₃_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₃ m ρ)
    (hV₂_nn : ∀ p : Fin R, ∀ ρ ∈ systemNonnegOrthant M, 0 ≤ V₂ p (fun m ↦ ρ m))
    (hV₁ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ m))
    (hV₃ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ m))
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
    (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
    {d : ℕ} (uBar : SystemPointSpace M R d) :
    ConvexOn ℝ (systemNonnegOrthant M) (systemStepBCore V₁ V₃ V₂ F r uBar) := by
  have hc2 : ∀ p : Fin R, ConvexOn ℝ (systemNonnegOrthant M)
      (fun ρ ↦ r ^ 2 * |uBar.s p| ^ 2 / (r + V₂ p (fun m ↦ ρ m))) := fun p ↦ by
    simpa [Real.norm_eq_abs] using
      Convex.convexOn_shiftedMobilityEnergy hr (concaveOn_comp_ofLp (hV₂ p)) (hV₂_nn p) (uBar.s p)
  have hcF : ConvexOn ℝ (systemNonnegOrthant M) (fun ρ ↦ -(2 * F (fun m ↦ ρ m))) :=
    ((concaveOn_comp_ofLp hF).smul (zero_le_two : (0 : ℝ) ≤ 2)).neg.congr
      fun _ _ ↦ by simp [smul_eq_mul]
  have hsum1 := convexOn_finset_sum_sys (convex_systemNonnegOrthant M) Finset.univ fun m _ ↦
    (convexOn_coord_mob hr hV₁_nn hV₁ uBar.m m).add (convexOn_coord_mob hr hV₃_nn hV₃ uBar.n m)
  have hsum2 := convexOn_finset_sum_sys (convex_systemNonnegOrthant M) Finset.univ fun p _ ↦ hc2 p
  exact ((hsum1.add hcF).add hsum2).congr fun _ _ ↦ by dsimp [systemStepBCore]; ring

/-- `(2 / r)`-strong convexity of `systemStepBProfile` on `systemNonnegOrthant M` for `0 < r`,
nonnegative concave mobilities `V₁, V₃, V₂`, and concave `F`. -/
theorem strongConvexOn_systemStepBProfile {M R : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F : (Fin M → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hV₁_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₁ m ρ) (hV₃_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₃ m ρ)
    (hV₂_nn : ∀ p : Fin R, ∀ ρ ∈ systemNonnegOrthant M, 0 ≤ V₂ p (fun m ↦ ρ m))
    (hV₁ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ m))
    (hV₃ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ m))
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
    (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
    {d : ℕ} (uBar : SystemPointSpace M R d) :
    StrongConvexOn (systemNonnegOrthant M) (2 / r) (systemStepBProfile V₁ V₃ V₂ F r uBar) := by
  have hsc := Convex.strongConvexOn_add_norm_sub_sq_div
    (convexOn_systemStepBCore hr hV₁_nn hV₃_nn hV₂_nn hV₁ hV₃ hV₂ hF uBar) r (r • uBar.ρ)
  rw [strongConvexOn_iff_convex] at hsc ⊢
  exact hsc.congr fun ρ _ ↦ by dsimp only; rw [systemStepBProfile_eq_core_add]

/-- Existence and uniqueness of the nonnegative `M`-dimensional Step B density minimizer
`systemStepBProfile` on `systemNonnegOrthant M`. -/
theorem existsUnique_isMinOn_systemStepBProfile {M R : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F : (Fin M → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hV₁_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₁ m ρ) (hV₃_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₃ m ρ)
    (hV₂_nn : ∀ p : Fin R, ∀ ρ ∈ systemNonnegOrthant M, 0 ≤ V₂ p (fun m ↦ ρ m))
    (hV₁ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ m))
    (hV₃ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ m))
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
    (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
    (hV₁_c : ∀ m : Fin M, ContinuousOn (V₁ m) (Ici (0 : ℝ)))
    (hV₃_c : ∀ m : Fin M, ContinuousOn (V₃ m) (Ici (0 : ℝ)))
    (hV₂_c : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (hF_c : ContinuousOn F (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    {d : ℕ} (uBar : SystemPointSpace M R d) :
    ∃! ρ : EuclideanSpace ℝ (Fin M), ρ ∈ systemNonnegOrthant M ∧
      IsMinOn (systemStepBProfile V₁ V₃ V₂ F r uBar) (systemNonnegOrthant M) ρ := by
  have hnn : ∀ ρ ∈ systemNonnegOrthant M, ∀ m : Fin M, 0 ≤ ρ m :=
    fun ρ hρ m ↦ (mem_systemNonnegOrthant_iff ρ).mp hρ m
  have hc_m : ∀ m : Fin M, Continuous (fun ρ : EuclideanSpace ℝ (Fin M) ↦ ρ m) :=
    fun m ↦ PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) m
  have hpi : ContinuousOn (fun ρ : EuclideanSpace ℝ (Fin M) ↦ fun m ↦ ρ m)
      (systemNonnegOrthant M) := (continuous_pi hc_m).continuousOn
  have hcore_cont : ContinuousOn (systemStepBCore V₁ V₃ V₂ F r uBar) (systemNonnegOrthant M) :=
    ((continuousOn_finsetSum Finset.univ fun m _ ↦ (continuousOn_const.div (continuousOn_const.add
      ((hV₁_c m).comp (hc_m m).continuousOn (fun ρ hρ ↦ hnn ρ hρ m))) fun ρ hρ ↦
      (add_pos_of_pos_of_nonneg hr (hV₁_nn m (ρ m) (hnn ρ hρ m))).ne').add
      (continuousOn_const.div (continuousOn_const.add ((hV₃_c m).comp (hc_m m).continuousOn
        (fun ρ hρ ↦ hnn ρ hρ m))) fun ρ hρ ↦
        (add_pos_of_pos_of_nonneg hr (hV₃_nn m (ρ m) (hnn ρ hρ m))).ne')).sub
      (continuousOn_const.mul (hF_c.comp hpi fun ρ hρ m _ ↦ hnn ρ hρ m))).add
      (continuousOn_finsetSum Finset.univ fun p _ ↦ continuousOn_const.div
        (continuousOn_const.add ((hV₂_c p).comp hpi fun ρ hρ m _ ↦ hnn ρ hρ m))
        fun ρ hρ ↦ (add_pos_of_pos_of_nonneg hr (hV₂_nn p ρ hρ)).ne')
  rw [show systemStepBProfile V₁ V₃ V₂ F r uBar =
      fun ρ ↦ systemStepBCore V₁ V₃ V₂ F r uBar ρ + ‖ρ - r • uBar.ρ‖ ^ 2 / r from
    funext fun ρ ↦ systemStepBProfile_eq_core_add V₁ V₃ V₂ F r uBar ρ]
  exact existsUnique_isMinOn_nonnegOrthant_add_sq_div
    (convexOn_systemStepBCore hr hV₁_nn hV₃_nn hV₂_nn hV₁ hV₃ hV₂ hF uBar)
    hcore_cont hr (r • uBar.ρ)

/-- `(2 / r)`-strong convexity of `systemTermStepBProfile` on `systemNonnegOrthant M` for convex
`G`. -/
theorem strongConvexOn_systemTermStepBProfile {M : ℕ} {G : (Fin M → ℝ) → ℝ}
    (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G) (r : ℝ)
    (ρTBar : EuclideanSpace ℝ (Fin M)) :
    StrongConvexOn (systemNonnegOrthant M) (2 / r) (systemTermStepBProfile G r ρTBar) := by
  have hsc := Convex.strongConvexOn_add_norm_sub_sq_div
    ((convexOn_comp_ofLp hG).smul (zero_le_two : (0 : ℝ) ≤ 2)) r (r • ρTBar)
  rw [strongConvexOn_iff_convex] at hsc ⊢
  exact hsc.congr fun ρ _ ↦ by simp [systemTermStepBProfile_apply, smul_eq_mul]

/-- Existence and uniqueness of the nonnegative `M`-dimensional terminal Step B density
minimizer `systemTermStepBProfile` on `systemNonnegOrthant M`. -/
theorem existsUnique_isMinOn_systemTermStepBProfile {M : ℕ} {G : (Fin M → ℝ) → ℝ} {r : ℝ}
    (hr : 0 < r) (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G)
    (hG_c : ContinuousOn G (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
    (ρTBar : EuclideanSpace ℝ (Fin M)) :
    ∃! ρ : EuclideanSpace ℝ (Fin M), ρ ∈ systemNonnegOrthant M ∧
      IsMinOn (systemTermStepBProfile G r ρTBar) (systemNonnegOrthant M) ρ := by
  have hconv : ConvexOn ℝ (systemNonnegOrthant M)
      (fun ρ : EuclideanSpace ℝ (Fin M) ↦ 2 * G (fun m ↦ ρ m)) :=
    ((convexOn_comp_ofLp hG).smul (zero_le_two : (0 : ℝ) ≤ 2)).congr fun _ _ ↦ smul_eq_mul 2 _
  have hcont : ContinuousOn (fun ρ : EuclideanSpace ℝ (Fin M) ↦ 2 * G (fun m ↦ ρ m))
      (systemNonnegOrthant M) := continuousOn_const.mul (hG_c.comp (continuous_pi fun m ↦
    PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) m).continuousOn
      fun ρ hρ m _ ↦ (mem_systemNonnegOrthant_iff ρ).mp hρ m)
  exact existsUnique_isMinOn_nonnegOrthant_add_sq_div hconv hcont hr (r • ρTBar)

section SystemStepBMinVars
variable {M R : ℕ} (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ) (F : (Fin M → ℝ) → ℝ)
  (r : ℝ) {d : ℕ} (uBar : SystemPointSpace M R d)

/-- Unique Step B space-time density minimizer (`0` outside unique-solvability locus). -/
def systemStepBMin : EuclideanSpace ℝ (Fin M) :=
  @dite _ (∃! ρ : EuclideanSpace ℝ (Fin M), ρ ∈ systemNonnegOrthant M ∧
      IsMinOn (systemStepBProfile V₁ V₃ V₂ F r uBar) (systemNonnegOrthant M) ρ)
    (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `systemStepBMin`. -/
theorem systemStepBMin_def :
    systemStepBMin V₁ V₃ V₂ F r uBar =
      @dite _ (∃! ρ : EuclideanSpace ℝ (Fin M), ρ ∈ systemNonnegOrthant M ∧
          IsMinOn (systemStepBProfile V₁ V₃ V₂ F r uBar) (systemNonnegOrthant M) ρ)
        (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by rfl

/-- Coordinatewise nonnegativity of `systemStepBMin`. -/
theorem systemStepBMin_nonneg : systemStepBMin V₁ V₃ V₂ F r uBar ∈ systemNonnegOrthant M := by
  rw [systemStepBMin_def]; split_ifs with h
  exacts [h.exists.choose_spec.1, zero_mem_systemNonnegOrthant M]

end SystemStepBMinVars

private lemma systemStepBMin_spec {M R : ℕ} {V₁ V₃ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F : (Fin M → ℝ) → ℝ} {r : ℝ} {d : ℕ}
    {uBar : SystemPointSpace M R d} (hex : ∃! ρ : EuclideanSpace ℝ (Fin M),
      ρ ∈ systemNonnegOrthant M ∧
        IsMinOn (systemStepBProfile V₁ V₃ V₂ F r uBar) (systemNonnegOrthant M) ρ) :
    systemStepBMin V₁ V₃ V₂ F r uBar ∈ systemNonnegOrthant M ∧
      IsMinOn (systemStepBProfile V₁ V₃ V₂ F r uBar) (systemNonnegOrthant M)
        (systemStepBMin V₁ V₃ V₂ F r uBar) := by
  rw [systemStepBMin_def]; simp only [hex, ↓reduceDIte]; exact hex.exists.choose_spec

section SystemTermStepBMinVars
variable {M : ℕ} (G : (Fin M → ℝ) → ℝ) (r : ℝ) (ρTBar : EuclideanSpace ℝ (Fin M))

/-- Unique Step B terminal density minimizer (`0` outside unique-solvability locus). -/
def systemTermStepBMin : EuclideanSpace ℝ (Fin M) :=
  @dite _ (∃! ρ : EuclideanSpace ℝ (Fin M), ρ ∈ systemNonnegOrthant M ∧
      IsMinOn (systemTermStepBProfile G r ρTBar) (systemNonnegOrthant M) ρ)
    (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `systemTermStepBMin`. -/
theorem systemTermStepBMin_def :
    systemTermStepBMin G r ρTBar =
      @dite _ (∃! ρ : EuclideanSpace ℝ (Fin M), ρ ∈ systemNonnegOrthant M ∧
          IsMinOn (systemTermStepBProfile G r ρTBar) (systemNonnegOrthant M) ρ)
        (Classical.propDecidable _) (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by rfl

/-- Coordinatewise nonnegativity of `systemTermStepBMin`. -/
theorem systemTermStepBMin_nonneg : systemTermStepBMin G r ρTBar ∈ systemNonnegOrthant M := by
  rw [systemTermStepBMin_def]; split_ifs with h
  exacts [h.exists.choose_spec.1, zero_mem_systemNonnegOrthant M]

end SystemTermStepBMinVars

private lemma systemTermStepBMin_spec {M : ℕ} {G : (Fin M → ℝ) → ℝ} {r : ℝ}
    {ρTBar : EuclideanSpace ℝ (Fin M)} (hex : ∃! ρ : EuclideanSpace ℝ (Fin M),
      ρ ∈ systemNonnegOrthant M ∧
        IsMinOn (systemTermStepBProfile G r ρTBar) (systemNonnegOrthant M) ρ) :
    systemTermStepBMin G r ρTBar ∈ systemNonnegOrthant M ∧
      IsMinOn (systemTermStepBProfile G r ρTBar) (systemNonnegOrthant M)
        (systemTermStepBMin G r ρTBar) := by
  rw [systemTermStepBMin_def]; simp only [hex, ↓reduceDIte]; exact hex.exists.choose_spec

section SystemAlg2FullStepVars
variable (β r T : ℝ) {M R d N_T N_s q k : ℕ} (Γ : Matrix (Fin M) (Fin R) ℝ) (hT : 0 < T)
  (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (V₁ V₃ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (F G : (Fin M → ℝ) → ℝ) (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
  (s : SystemAlg2State T M R d N_T N_s q k hT hNT hNs)

/-- Full Algorithm 2 sweep (`systemCompStepA` + Step B density minimizers + closed-form Step C
updates) on `(SY-scalarh3)`. -/
def systemAlg2FullStep : SystemAlg2State T M R d N_T N_s q k hT hNT hNs :=
  let ΦNext := systemCompStepA β r T Γ hT hNT hNs ρ0 s.1 s.2.2 s.2.1
  let uBar := systemAlg2BarU β r T Γ hT hNT hNs s.1 ΦNext
  let ρTBar := systemAlg2BarRhoT r T hT hNT hNs s.1 ΦNext
  let zBar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs := WithLp.toLp 2 (⟨uBar⟩, ⟨ρTBar⟩)
  let zNext : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs := WithLp.toLp 2
    (⟨fun idx ↦ systemStepCPt V₁ V₃ V₂ r (uBar idx) (systemStepBMin V₁ V₃ V₂ F r (uBar idx))⟩,
     ⟨fun ix ↦ systemTermStepBMin G r (ρTBar ix)⟩)
  (zNext, ΦNext, modifiedAlg2StepC r zBar zNext)

/-- Definitional unfolding of `systemAlg2FullStep`. -/
theorem systemAlg2FullStep_def :
    systemAlg2FullStep β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 s =
      let ΦNext := systemCompStepA β r T Γ hT hNT hNs ρ0 s.1 s.2.2 s.2.1
      let uBar := systemAlg2BarU β r T Γ hT hNT hNs s.1 ΦNext
      let ρTBar := systemAlg2BarRhoT r T hT hNT hNs s.1 ΦNext
      let zBar : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs :=
        WithLp.toLp 2 (⟨uBar⟩, ⟨ρTBar⟩)
      let zNext : SystemDiscreteDual T M R d N_T N_s q hT hNT hNs := WithLp.toLp 2
        (⟨fun idx ↦ systemStepCPt V₁ V₃ V₂ r (uBar idx) (systemStepBMin V₁ V₃ V₂ F r (uBar idx))⟩,
         ⟨fun ix ↦ systemTermStepBMin G r (ρTBar ix)⟩)
      (zNext, ΦNext, modifiedAlg2StepC r zBar zNext) := by rfl

/-- Nonnegativity preservation of the space-time species densities `ρ_h^ℓ` at every node. -/
theorem systemAlg2FullStep_ρ_nonneg (idx : STNodeIdx d N_T N_s q) :
    ((WithLp.fst (systemAlg2FullStep β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 s).1).toFun idx).ρ ∈
      systemNonnegOrthant M := by
  rw [systemAlg2FullStep_def]
  change (systemStepCPt _ _ _ _ _ _).ρ ∈ _; rw [systemStepCPt_ρ]
  exact systemStepBMin_nonneg _ _ _ _ _ _

/-- Nonnegativity preservation of the terminal species densities `ρ_{T,h}^ℓ` at every node. -/
theorem systemAlg2FullStep_ρT_nonneg (ix : SNodeIdx d N_s q) :
    (WithLp.snd (systemAlg2FullStep β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 s).1).toFun ix ∈
      systemNonnegOrthant M := by
  rw [systemAlg2FullStep_def]; exact systemTermStepBMin_nonneg _ _ _

end SystemAlg2FullStepVars

section SystemAlg2FullFixedPoint
variable (β : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T) {M R d N_T N_s k : ℕ}
  (Γ : Matrix (Fin M) (Fin R) ℝ) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {V₁ V₃ : Fin M → ℝ → ℝ}
  {V₂ : Fin R → (Fin M → ℝ) → ℝ} {F G : (Fin M → ℝ) → ℝ}
  (hV₁_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₁ m ρ) (hV₃_nn : ∀ m : Fin M, ∀ ρ ≥ 0, 0 ≤ V₃ m ρ)
  (hV₂_nn : ∀ p : Fin R, ∀ ρ ∈ systemNonnegOrthant M, 0 ≤ V₂ p (fun m ↦ ρ m))
  (hV₁ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₁ m))
  (hV₃ : ∀ m : Fin M, ConcaveOn ℝ (Ici (0 : ℝ)) (V₃ m))
  (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) (V₂ p))
  (hF : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) F)
  (hG : ConvexOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)) G)
  (hV₁_c : ∀ m : Fin M, ContinuousOn (V₁ m) (Ici (0 : ℝ)))
  (hV₃_c : ∀ m : Fin M, ContinuousOn (V₃ m) (Ici (0 : ℝ)))
  (hV₂_c : ∀ p : Fin R, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
  (hF_c : ContinuousOn F (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
  (hG_c : ContinuousOn G (Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
include hr hV₁_nn hV₃_nn hV₂_nn hV₁ hV₃ hV₂ hF hG hV₁_c hV₃_c hV₂_c hF_c hG_c

/-- Identification of Steps B–C in `systemAlg2FullStep` with `modifiedAlg2StepB` and
`modifiedAlg2StepC` on `systemDiscretePhi`. -/
theorem systemAlg2FullStep_eq_gaussSeidel_modifiedAlg2 {q : ℕ}
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : SystemAlg2State T M R d N_T N_s q k hT hNT hNs) :
    let ΦNext := systemCompStepA β r T Γ hT hNT hNs ρ0 s.1 s.2.2 s.2.1
    let zBar := alg2Bar (systemDiscreteOpCLM β T Γ hT hNT hNs) r s.1 ΦNext
    let zNext := modifiedAlg2StepB (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G) r zBar
    systemAlg2FullStep β r T Γ hT hNT hNs V₁ V₃ V₂ F G ρ0 s =
      (zNext, ΦNext, modifiedAlg2StepC r zBar zNext) := by
  dsimp only; set ΦNext := systemCompStepA β r T Γ hT hNT hNs ρ0 s.1 s.2.2 s.2.1
  set uBar := systemAlg2BarU β r T Γ hT hNT hNs s.1 ΦNext
  set ρTBar := systemAlg2BarRhoT r T hT hNT hNs s.1 ΦNext
  have hzBar : (WithLp.toLp 2 (⟨uBar⟩, ⟨ρTBar⟩) :
      SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) =
      alg2Bar (systemDiscreteOpCLM β T Γ hT hNT hNs) r s.1 ΦNext :=
    WithLp.ofLp_injective (p := 2) (Prod.ext
      (systemAlg2BarU_eq_alg2Bar_fst β r T Γ hT hNT hNs s.1 ΦNext)
      (systemAlg2BarRhoT_eq_alg2Bar_snd β r T Γ hT hNT hNs s.1 ΦNext))
  have hzNext : (WithLp.toLp 2 (⟨fun idx ↦ systemStepCPt V₁ V₃ V₂ r (uBar idx)
          (systemStepBMin V₁ V₃ V₂ F r (uBar idx))⟩,
        ⟨fun ix ↦ systemTermStepBMin G r (ρTBar ix)⟩) :
      SystemDiscreteDual T M R d N_T N_s q hT hNT hNs) =
      modifiedAlg2StepB (systemDiscretePhi T hT hNT hNs V₁ V₃ V₂ F G) r
        (alg2Bar (systemDiscreteOpCLM β T Γ hT hNT hNs) r s.1 ΦNext) := by
    rw [modifiedAlg2StepB_systemDiscretePhi hT hr hNT hNs hV₁ hV₃ hV₂ hF
      (fun m ↦ hV₁_nn m 0 le_rfl) (fun m ↦ hV₃_nn m 0 le_rfl)
      (fun p ↦ hV₂_nn p 0 (zero_mem_systemNonnegOrthant M)) hG hV₁_c hV₃_c hV₂_c hF_c hG_c,
      ← hzBar]
    refine WithLp.ofLp_injective (p := 2)
      (Prod.ext (WeightedPiL2.ext fun idx ↦ ?_) (WeightedPiL2.ext fun ix ↦ ?_))
    · have hs := systemStepBMin_spec (existsUnique_isMinOn_systemStepBProfile hr hV₁_nn hV₃_nn
        hV₂_nn hV₁ hV₃ hV₂ hF hV₁_c hV₃_c hV₂_c hF_c (uBar idx))
      exact (eq_modifiedAlg2StepB_systemH_iff hr hV₁_nn hV₃_nn hV₂_nn hV₁ hV₃ hV₂ hF hV₁_c hV₃_c
        hV₂_c hF_c (uBar idx) _).mpr ⟨by simp [hs.1], by simp [hs.2], by rw [systemStepCPt_ρ]⟩
    · have hs := systemTermStepBMin_spec
        (existsUnique_isMinOn_systemTermStepBProfile hr hG hG_c (ρTBar ix))
      exact (eq_modifiedAlg2StepB_systemTermG_iff hr hG hG_c (ρTBar ix) _).mpr ⟨hs.1, hs.2⟩
  rw [systemAlg2FullStep_def]; dsimp only; rw [hzBar, hzNext]

/-- Fixed points of `systemAlg2FullStep` at `q = k + 1` equal augmented saddle points. -/
theorem systemAlg2FullStep_eq_self_iff_isSystemAugSaddle
    (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : SystemAlg2State T M R d N_T N_s (k + 1) k hT hNT hNs) :
    systemAlg2FullStep β r T Γ hT hNT hNs (q := k + 1) V₁ V₃ V₂ F G ρ0 s = s ↔
      IsAugSplitSaddle (systemDiscretePhi T hT hNT hNs (q := k + 1) V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs (q := k + 1))
        (systemInitCLM (q := k + 1) ρ0 T hT hNT hNs) r s.1 s.2.1 s.2.2 := by
  have hfix := systemModifiedAlg2_fixed_iff_isSystemAugSaddle β hr hT Γ hNT hNs hV₁ hV₃ hV₂ hF
    (fun m ↦ hV₁_nn m 0 le_rfl) (fun m ↦ hV₃_nn m 0 le_rfl)
    (fun p ↦ hV₂_nn p 0 (zero_mem_systemNonnegOrthant M)) hG hV₁_c hV₃_c hV₂_c hF_c hG_c
    ρ0 s.1 s.2.1 s.2.2
  dsimp only at hfix
  rw [systemAlg2FullStep_eq_gaussSeidel_modifiedAlg2 β hr hT Γ hNT hNs hV₁_nn hV₃_nn hV₂_nn
    hV₁ hV₃ hV₂ hF hG hV₁_c hV₃_c hV₂_c hF_c hG_c ρ0 s, ← hfix]
  have hGS := (systemCompStepA_eq_self_iff_isSystemCoupledStepA β hr hT Γ hNT hNs ρ0 s.1 s.2.2
    s.2.1).trans (isSystemCoupledStepA_iff_isAlg2StepA β hr hT Γ hNT hNs ρ0 s.1 s.2.2 s.2.1)
  rw [Prod.ext_iff, Prod.ext_iff]
  exact ⟨fun ⟨hz, hΦ, hzStar⟩ ↦ by
      dsimp only at hz hΦ hzStar; rw [hΦ] at hz hzStar; rw [hz] at hzStar
      exact ⟨hGS.mp hΦ, hz.symm, hzStar.symm⟩,
    fun ⟨hA, hz, hzStar⟩ ↦ by
      have hΦ := hGS.mpr hA; dsimp only; rw [hΦ, ← hz, ← hzStar]; exact ⟨rfl, rfl, rfl⟩⟩

/-- Fixed points of `systemAlg2FullStep` at `q = k + 1` equal primal saddle points. -/
theorem systemAlg2FullStep_eq_self_iff_isPrimalSaddle (ρ0 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : SystemAlg2State T M R d N_T N_s (k + 1) k hT hNT hNs) :
    systemAlg2FullStep β r T Γ hT hNT hNs (q := k + 1) V₁ V₃ V₂ F G ρ0 s = s ↔
      IsPrimalSaddle (systemDiscretePhi T hT hNT hNs (q := k + 1) V₁ V₃ V₂ F G)
        (systemDiscreteOpCLM β T Γ hT hNT hNs (q := k + 1))
        (systemInitCLM (q := k + 1) ρ0 T hT hNT hNs) s.1 s.2.1 ∧
        s.2.2 = systemDiscreteOpCLM β T Γ hT hNT hNs (q := k + 1) s.2.1 := by
  rw [systemAlg2FullStep_eq_self_iff_isSystemAugSaddle β hr hT Γ hNT hNs hV₁_nn hV₃_nn hV₂_nn
    hV₁ hV₃ hV₂ hF hG hV₁_c hV₃_c hV₂_c hF_c hG_c ρ0 s,
    ← isSystemPrimalSaddle_and_eq_iff_isSystemAugSaddle β hr.le hT Γ hNT hNs hV₁ hV₃ hV₂ hF
      (fun m ↦ hV₁_nn m 0 le_rfl) (fun m ↦ hV₃_nn m 0 le_rfl)
      (fun p ↦ hV₂_nn p 0 (zero_mem_systemNonnegOrthant M)) hV₁_c hV₃_c hV₂_c hF_c hG hG_c
      ρ0 s.1 s.2.1 s.2.2]

end SystemAlg2FullFixedPoint

end Papers.arxiv_2306_06287

end
end
