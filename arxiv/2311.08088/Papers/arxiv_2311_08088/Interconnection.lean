module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Ahmed Aboudonia, John
   Lygeros, "Interconnection of (Q,S,R)-Dissipative Systems in Discrete Time", arXiv:2311.08088
   (v3), https://arxiv.org/abs/2311.08088. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2311_08088.Dissipativity
public import Papers.arxiv_2311_08088.MatrixGraph

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Network Interconnection and Decentralized LMIs (`arXiv:2311.08088v3`)

Formalization in Lean 4 under standard Lean axioms of the network interconnection model,
discrete-time zero-state detectability and LaSalle stability engine, linear virtual-output
passivity, and Theorem 1 (Section IV-A–B) of *Interconnection of (Q,S,R)-Dissipative Systems in
Discrete Time* (`arXiv:2311.08088v3`). Decentralized primal/dual LMIs (Theorem 2, Proposition 2,
Corollary 2) and microgrid witnesses live in `Papers/arxiv_2311_08088/DecentralizedLMIs.lean`.

## Main declarations & source correspondence

* **Section IV (`(12)–(15)`)**: `stackedOutput`, `coupledNetworkDynamics`,
  `laplacianCouplingMatrix`, `laplacianCoupling_apply`, `coupledLinearMatrix`,
  `coupledNetworkDynamics_linear_eq`, `isAdmissible_coupledNetworkDynamics`,
  `sum_qsrSupply_eq_quad`, `coupledNetwork_power_balance`.
* **Section IV-A (Lemmas 4–5, Eqs. `(16)–(17)`, Proposition 1)**:
  `lemma4_linear_virtual_strict_passivity`,
  `lemma5_linear_virtual_output_strict_passivity`, `posDef_inv_blockDiagProd_sub_kronLap`,
  `prop1_decentralized_virtual_output_lmi` (without unused diagonal/upper bounds on `Qhat`).
* **Section IV-B (Theorem 1, Def. 2, Cor. 1, Remarks 2–4)**:
  `IsZeroStateDetectable`, `isZeroStateDetectable_linear_of_isDetectable`, `IsRadiallyUnbounded`,
  `isDiscreteLyapunovStable_of_lyapunov`, `isDiscreteLocallyAsymptoticallyStable_of_lyapunov`,
  `isDiscreteGloballyAsymptoticallyStableIn_univ_of_lyapunov`,
  `isDiscreteGloballyAsymptoticallyStableIn_univ_and_isSchurStable_of_locallyAS_mulVec`,
  `thm1_network_lyapunov_stable`, `thm1_network_asymptotically_stable`,
  `cor1_network_globally_asymptotically_stable`, `thm1_network_conical_combination`,
  `remark4_sublevel_roa_attraction`, `remark4_without_invariance_counterexample`,
  `not_neg_posDef_qsrBlock_of_posSemidef_R`,
  `qmi_necessary_cond_of_posDef_R`, `lmi_global_zero_coupling_iff`, `lmi_global_two_feedback_iff`,
  `literalPassivityKYP_fin2_nondegenerate_counterexample`,
  `qmi_literal_transpose_counterexample`, `dualization_swapped_inertia_counterexample`.

## Formalization notes

* Section II-A (Eq. `(4)`, line 240): non-degenerate `Fin 2` Schur-stable, stabilizable, detectable
  counterexample `literalPassivityKYP_fin2_nondegenerate_counterexample` for the feedthrough sign.
* Section IV-B, Remark 4 (line 666): discrete-time compactness of a sublevel set
  `Θ = {x ∈ Π 𝒳ᵢ | ∑ᵢ Vᵢ(xᵢ) ≤ γ}` does not imply forward invariance;
  `remark4_sublevel_roa_attraction` adds the necessary invariance hypothesis `hΘ_inv`, justified by
  `remark4_without_invariance_counterexample`.
* Section IV-C (line 770): text writes `Sᵀ R† S - Q ≻ 0`, which is dimensionally ill-typed when
  `m ≠ p` and reverses `S`; the exact condition for `R ≻ 0` is `(S * R⁻¹ * Sᵀ - Q).PosDef`
  (`qmi_necessary_cond_of_posDef_R`, counterexample `qmi_literal_transpose_counterexample`).
* Appendix A, Fact 3 (line 1093): swapped inertia tuple `(p, 0, n)` vs `(n, 0, p)` refuted on
  `(Fin 1, Fin 2)` by `dualization_swapped_inertia_counterexample`.
-/

public section

open Matrix Set Filter
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2311_08088

/-! ### 1. Network Interconnection, Laplacian Coupling, and Power Balance -/

section NetworkInterconnection
section StackedAndCoupled
variable {V : Type*} {n : V → Type*} {m p : Type*}

/-- Stacked output vector `y = [y₁ᵀ ... y_Nᵀ]ᵀ` formed from node outputs `h i (x i)`. -/
@[expose, nolint defsWithUnderscore]
def stackedOutput (h : ∀ i : V, (n i → ℝ) → (p → ℝ)) (x : ∀ i : V, n i → ℝ) : V × p → ℝ :=
  Function.uncurry fun i ↦ h i (x i)

theorem stackedOutput_def (h : ∀ i : V, (n i → ℝ) → (p → ℝ)) (x : ∀ i : V, n i → ℝ) :
    stackedOutput h x = Function.uncurry fun i ↦ h i (x i) := rfl

@[simp, grind =]
theorem stackedOutput_apply (h : ∀ i : V, (n i → ℝ) → (p → ℝ)) (x : ∀ i : V, n i → ℝ) (i : V)
    (a : p) : stackedOutput h x (i, a) = h i (x i) a := rfl

theorem stackedOutput_zero {h : ∀ i : V, (n i → ℝ) → (p → ℝ)} (hh0 : ∀ i, h i 0 = 0) :
    stackedOutput h 0 = 0 := by ext ⟨i, a⟩; simp [hh0 i]

theorem continuous_stackedOutput {h : ∀ i : V, (n i → ℝ) → (p → ℝ)}
    (hh : ∀ i, Continuous (h i)) : Continuous (stackedOutput h) :=
  continuous_pi fun ⟨i, a⟩ ↦ (continuous_apply a).comp ((hh i).comp (continuous_apply i))

theorem locallyLipschitz_stackedOutput [Fintype V] [∀ i, Fintype (n i)] [Fintype p]
    {h : ∀ i : V, (n i → ℝ) → (p → ℝ)} (hh : ∀ i, LocallyLipschitz (h i)) :
    LocallyLipschitz (stackedOutput h) := by
  intro x; choose K t ht hLip using fun i ↦ hh i (x i)
  refine ⟨Finset.univ.sup K, Set.pi Set.univ t,
    set_pi_mem_nhds Set.finite_univ fun i _ ↦ ht i, fun y hy z hz ↦ ?_⟩
  rw [edist_pi_le_iff]; rintro ⟨i, a⟩
  calc edist (stackedOutput h y (i, a)) (stackedOutput h z (i, a))
      ≤ edist (h i (y i)) (h i (z i)) := edist_le_pi_edist (h i (y i)) (h i (z i)) a
    _ ≤ K i * edist (y i) (z i) := hLip i (hy i (mem_univ i)) (hz i (mem_univ i))
    _ ≤ Finset.univ.sup K * edist (y i) (z i) := by gcongr; exact Finset.le_sup (Finset.mem_univ i)
    _ ≤ Finset.univ.sup K * edist y z := by gcongr; exact edist_le_pi_edist y z i

/-- Coupled closed-loop network dynamics `x⁺ = f(x, H y)`. -/
@[expose, nolint defsWithUnderscore]
def coupledNetworkDynamics [Fintype V] [Fintype p]
    (f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)) (h : ∀ i : V, (n i → ℝ) → (p → ℝ))
    (H : Matrix (V × m) (V × p) ℝ) (x : ∀ i : V, n i → ℝ) : ∀ i : V, n i → ℝ :=
  fun i ↦ f i (x i) (fun a ↦ (H *ᵥ stackedOutput h x) (i, a))

theorem coupledNetworkDynamics_def [Fintype V] [Fintype p]
    (f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)) (h : ∀ i : V, (n i → ℝ) → (p → ℝ))
    (H : Matrix (V × m) (V × p) ℝ) (x : ∀ i : V, n i → ℝ) : coupledNetworkDynamics f h H x =
      fun i ↦ f i (x i) (fun a ↦ (H *ᵥ stackedOutput h x) (i, a)) := rfl

@[simp, grind =]
theorem coupledNetworkDynamics_apply [Fintype V] [Fintype p]
    (f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)) (h : ∀ i : V, (n i → ℝ) → (p → ℝ))
    (H : Matrix (V × m) (V × p) ℝ) (x : ∀ i : V, n i → ℝ) (i : V) :
    coupledNetworkDynamics f h H x i = f i (x i) (fun a ↦ (H *ᵥ stackedOutput h x) (i, a)) := rfl

theorem coupledNetworkDynamics_zero [Fintype V] [Fintype p]
    {f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)} {h : ∀ i : V, (n i → ℝ) → (p → ℝ)}
    (H : Matrix (V × m) (V × p) ℝ) (hf0 : ∀ i, f i 0 0 = 0) (hh0 : ∀ i, h i 0 = 0) :
    coupledNetworkDynamics f h H 0 = 0 := by
  ext i c; rw [coupledNetworkDynamics_apply, stackedOutput_zero hh0, mulVec_zero]
  change f i 0 0 c = 0; rw [hf0 i]; rfl

private lemma continuous_mulVec_prod {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    Continuous (fun v : κ → ℝ ↦ M *ᵥ v) :=
  continuous_pi fun _ ↦ continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- Continuity of `coupledNetworkDynamics` for admissible subsystems. -/
theorem continuous_coupledNetworkDynamics [Fintype V] [∀ i, Fintype (n i)] [Fintype m]
    [Fintype p] {f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)}
    {h : ∀ i : V, (n i → ℝ) → (p → ℝ)} (H : Matrix (V × m) (V × p) ℝ)
    (hSys : ∀ i, IsAdmissibleDTSys (f i) (h i)) : Continuous (coupledNetworkDynamics f h H) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x ↦ Function.uncurry (f i) (x i, fun a ↦ (H *ᵥ stackedOutput h x) (i, a))
  exact (hSys i).1.continuous.comp (.prodMk (continuous_apply i) (continuous_pi fun a ↦
    (continuous_apply (i, a)).comp
      ((continuous_mulVec_prod H).comp (continuous_stackedOutput fun j ↦ (hSys j).2.1))))

/-- Local Lipschitz continuity of `coupledNetworkDynamics` when output maps are locally
Lipschitz. -/
theorem locallyLipschitz_coupledNetworkDynamics [Fintype V] [∀ i, Fintype (n i)] [Fintype m]
    [Fintype p] {f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)}
    {h : ∀ i : V, (n i → ℝ) → (p → ℝ)} (H : Matrix (V × m) (V × p) ℝ)
    (hSys : ∀ i, IsAdmissibleDTSys (f i) (h i)) (hhLip : ∀ i, LocallyLipschitz (h i)) :
    LocallyLipschitz (coupledNetworkDynamics f h H) := by
  let K_H : ℝ≥0 := Finset.univ.sup fun r : V × m ↦ ∑ c : V × p, ‖H r c‖₊
  have hH_ed : ∀ v₁ v₂ : V × p → ℝ, ∀ r : V × m,
      edist ((H *ᵥ v₁) r) ((H *ᵥ v₂) r) ≤ K_H * edist v₁ v₂ := fun v₁ v₂ r ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, ← Pi.sub_apply, ← mulVec_sub]
    have hnorm : ‖(H *ᵥ (v₁ - v₂)) r‖ ≤ (K_H : ℝ) * dist v₁ v₂ := calc
      ‖∑ c : V × p, H r c * (v₁ c - v₂ c)‖ ≤ ∑ c : V × p, ‖H r c‖ * dist (v₁ c) (v₂ c) :=
        (norm_sum_le _ _).trans_eq (by simp only [norm_mul, Real.dist_eq, Real.norm_eq_abs])
      _ ≤ ∑ c : V × p, ‖H r c‖ * dist v₁ v₂ := by gcongr; exact dist_le_pi_dist v₁ v₂ _
      _ = (∑ c : V × p, (‖H r c‖₊ : ℝ)) * dist v₁ v₂ := by simp [Finset.sum_mul]
      _ ≤ (K_H : ℝ) * dist v₁ v₂ := by
          gcongr
          simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun r : V × m ↦ ∑ c : V × p, ‖H r c‖₊) (Finset.mem_univ r))
    exact (ENNReal.ofReal_le_ofReal hnorm).trans_eq
      (by rw [ENNReal.ofReal_mul K_H.coe_nonneg, ENNReal.ofReal_coe_nnreal])
  intro x; obtain ⟨K_s, U_s, hU_s, hLip_s⟩ := locallyLipschitz_stackedOutput hhLip x
  let u : (∀ j : V, n j → ℝ) → V × m → ℝ := fun y ↦ H *ᵥ stackedOutput h y
  have hu_cont : Continuous u :=
    (continuous_mulVec_prod H).comp (continuous_stackedOutput fun j ↦ (hSys j).2.1)
  choose K_f t ht hLip_f using fun i : V ↦ (hSys i).1 (x i, fun a : m ↦ u x (i, a))
  let s : V → Set (∀ j : V, n j → ℝ) := fun i ↦ (fun y ↦ (y i, fun a ↦ u y (i, a))) ⁻¹' t i
  have hs : ∀ i, s i ∈ 𝓝 x := fun i ↦ ContinuousAt.preimage_mem_nhds
    ((continuous_apply i).continuousAt.prodMk (continuous_pi fun a ↦
      (continuous_apply (i, a)).comp hu_cont).continuousAt) (ht i)
  let K_u : ℝ≥0 := max 1 (K_H * K_s)
  refine ⟨Finset.univ.sup (fun i ↦ K_f i * K_u), U_s ∩ ⋂ i : V, s i,
    Filter.inter_mem hU_s (Filter.iInter_mem.mpr hs), fun y hy z hz ↦ ?_⟩
  rw [edist_pi_le_iff]; intro i
  have hyz_u : edist (y i, fun a : m ↦ u y (i, a)) (z i, fun a : m ↦ u z (i, a)) ≤
      K_u * edist y z := by
    rw [Prod.edist_eq, ENNReal.coe_mono.map_max, max_mul]
    refine max_le ((edist_le_pi_edist y z i).trans (by simp)) (le_trans ?_ (le_max_right _ _))
    rw [edist_pi_le_iff]; intro a
    calc edist (u y (i, a)) (u z (i, a)) ≤ K_H * edist (stackedOutput h y) (stackedOutput h z) :=
          hH_ed _ _ (i, a)
      _ ≤ K_H * (K_s * edist y z) := by gcongr; exact hLip_s hy.1 hz.1
      _ = ((K_H * K_s : ℝ≥0) : ℝ≥0∞) * edist y z := by rw [ENNReal.coe_mul, mul_assoc]
  calc edist (coupledNetworkDynamics f h H y i) (coupledNetworkDynamics f h H z i)
      ≤ K_f i * edist (y i, fun a : m ↦ u y (i, a)) (z i, fun a : m ↦ u z (i, a)) :=
        hLip_f i (mem_iInter.mp hy.2 i) (mem_iInter.mp hz.2 i)
    _ ≤ K_f i * (K_u * edist y z) := by gcongr
    _ = ((K_f i * K_u : ℝ≥0) : ℝ≥0∞) * edist y z := by rw [ENNReal.coe_mul, mul_assoc]
    _ ≤ Finset.univ.sup (fun i ↦ K_f i * K_u) * edist y z := by
        gcongr; exact Finset.le_sup (f := fun i ↦ K_f i * K_u) (Finset.mem_univ i)

/-- Standing admissibility properties of the coupled network dynamics `x⁺ = f(x, H h(x))`. -/
theorem isAdmissible_coupledNetworkDynamics [Fintype V] [∀ i, Fintype (n i)] [Fintype m]
    [Fintype p] {f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)}
    {h : ∀ i : V, (n i → ℝ) → (p → ℝ)} (H : Matrix (V × m) (V × p) ℝ)
    (hSys : ∀ i, IsAdmissibleDTSys (f i) (h i)) : Continuous (coupledNetworkDynamics f h H) ∧
      coupledNetworkDynamics f h H 0 = 0 ∧
      ((∀ i, LocallyLipschitz (h i)) → LocallyLipschitz (coupledNetworkDynamics f h H)) :=
  ⟨continuous_coupledNetworkDynamics H hSys,
    coupledNetworkDynamics_zero H (fun i ↦ (hSys i).f_zero) (fun i ↦ (hSys i).h_zero),
    locallyLipschitz_coupledNetworkDynamics H hSys⟩

/-- Global power balance for the sum of subsystem storage functions along `coupledNetworkDynamics`
in terms of subsystem supply rates and `dissipationRate`. -/
theorem coupledNetwork_power_balance [Fintype V] [Fintype p]
    (f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)) (h : ∀ i : V, (n i → ℝ) → (p → ℝ))
    (H : Matrix (V × m) (V × p) ℝ) (s : V → (p → ℝ) → (m → ℝ) → ℝ)
    (V_store : ∀ i : V, (n i → ℝ) → ℝ) (x : ∀ i : V, n i → ℝ) :
    (∑ i : V, V_store i (coupledNetworkDynamics f h H x i)) - ∑ i : V, V_store i (x i) =
      (∑ i : V, s i (h i (x i)) (fun a ↦ (H *ᵥ stackedOutput h x) (i, a))) - ∑ i : V,
        dissipationRate (f i) (h i) (s i) (V_store i) (x i)
          (fun a ↦ (H *ᵥ stackedOutput h x) (i, a)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coupledNetworkDynamics_apply, dissipationRate_apply]; ring
end StackedAndCoupled

variable {V : Type*} [Fintype V] {m p : Type*} [Fintype m] [Fintype p]

/-- Laplacian coupling matrix `H = -(A.outLaplacian ⊗ₖ I_m)` on `V × m`. -/
@[expose, nolint defsWithUnderscore]
def laplacianCouplingMatrix [DecidableEq V] (A : Matrix V V ℝ) (m : Type*) [DecidableEq m] :
    Matrix (V × m) (V × m) ℝ := -(A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ))

theorem laplacianCouplingMatrix_def [DecidableEq V] (A : Matrix V V ℝ) (m : Type*)
    [DecidableEq m] : laplacianCouplingMatrix A m = -(A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) := rfl

/-- Coordinate action of `laplacianCouplingMatrix A m`. -/
theorem laplacianCoupling_apply [DecidableEq V] [DecidableEq m] (A : Matrix V V ℝ)
    (y : V → m → ℝ) (i : V) (a : m) : (laplacianCouplingMatrix A m *ᵥ Function.uncurry y) (i, a) =
      ∑ j : V, A i j * (y j a - y i a) := by
  rw [laplacianCouplingMatrix_def, neg_mulVec, Pi.neg_apply]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Function.uncurry_apply_pair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, outLaplacian_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    outWeight_def, Finset.sum_mul, mul_sub]; ring

/-- Closed-loop state matrix `blockDiagProd A + blockDiagProd B * H * blockDiagProd C`. -/
@[expose, nolint defsWithUnderscore]
def coupledLinearMatrix {n₀ : Type*} [DecidableEq V] (A : V → Matrix n₀ n₀ ℝ)
    (B : V → Matrix n₀ m ℝ) (C : V → Matrix p n₀ ℝ) (H : Matrix (V × m) (V × p) ℝ) :
    Matrix (V × n₀) (V × n₀) ℝ := blockDiagProd A + blockDiagProd B * H * blockDiagProd C

theorem coupledLinearMatrix_def {n₀ : Type*} [DecidableEq V]
    (A : V → Matrix n₀ n₀ ℝ) (B : V → Matrix n₀ m ℝ) (C : V → Matrix p n₀ ℝ)
    (H : Matrix (V × m) (V × p) ℝ) :
    coupledLinearMatrix A B C H = blockDiagProd A + blockDiagProd B * H * blockDiagProd C := rfl

private lemma blockDiagProd_mulVec_apply' {n₁ n₂ : Type*} [Fintype n₂] [DecidableEq V]
    (M : V → Matrix n₁ n₂ ℝ) (w : V × n₂ → ℝ) (i : V) (a : n₁) :
    (blockDiagProd M *ᵥ w) (i, a) = (M i *ᵥ fun b ↦ w (i, b)) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagProd_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj.symm])
    (by simp)]; simp

private lemma blockDiagProd_mulVec_uncurry {n₁ n₂ : Type*} [Fintype n₂] [DecidableEq V]
    (M : V → Matrix n₁ n₂ ℝ) (x : V → n₂ → ℝ) :
    blockDiagProd M *ᵥ Function.uncurry x = Function.uncurry (fun i ↦ M i *ᵥ x i) := by
  ext ⟨i, a⟩; exact blockDiagProd_mulVec_apply' M (Function.uncurry x) i a

/-- Identification of linear coupled network dynamics with multiplication by
`coupledLinearMatrix`. -/
theorem coupledNetworkDynamics_linear_eq {n₀ : Type*} [Fintype n₀] [DecidableEq V]
    (A : V → Matrix n₀ n₀ ℝ) (B : V → Matrix n₀ m ℝ) (C : V → Matrix p n₀ ℝ)
    (H : Matrix (V × m) (V × p) ℝ) (x : V → n₀ → ℝ) :
    Function.uncurry (coupledNetworkDynamics (fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui)
      (fun i xi ↦ C i *ᵥ xi) H x) = coupledLinearMatrix A B C H *ᵥ Function.uncurry x := by
  have hst : stackedOutput (fun i xi ↦ C i *ᵥ xi) x = blockDiagProd C *ᵥ Function.uncurry x := by
    rw [stackedOutput_def, blockDiagProd_mulVec_uncurry]
  ext ⟨i, a⟩; simp only [Function.uncurry_apply_pair, coupledNetworkDynamics_apply, Pi.add_apply,
    coupledLinearMatrix_def, add_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, hst]
  rw [blockDiagProd_mulVec_apply', blockDiagProd_mulVec_apply']; rfl

/-- Dot product against `blockDiagProd M *ᵥ u` decomposes as a sum of per-node dot products. -/
theorem dotProduct_blockDiagProd_mulVec [DecidableEq V] {α β : Type*} [Fintype α] [Fintype β]
    (M : V → Matrix α β ℝ) (y : V × α → ℝ) (u : V × β → ℝ) :
    y ⬝ᵥ (blockDiagProd M *ᵥ u) = ∑ i : V, (fun a ↦ y (i, a)) ⬝ᵥ (M i *ᵥ fun b ↦ u (i, b)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagProd_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj.symm])
    (by simp)]; simp

/-- Action of `fromRows 1 H` on a vector `y` as `Sum.elim y (H *ᵥ y)`. -/
theorem fromRows_one_mulVec {α β : Type*} [Fintype α] [DecidableEq α] (H : Matrix β α ℝ)
    (y : α → ℝ) : fromRows (1 : Matrix α α ℝ) H *ᵥ y = Sum.elim y (H *ᵥ y) := by
  ext (i | j) <;> simp [fromRows_apply_inl, fromRows_apply_inr, mulVec, dotProduct,
    Matrix.one_apply]

private lemma dotProduct_fromRows_one_mul_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (Q : Matrix α α ℝ) (S : Matrix α β ℝ) (R : Matrix β β ℝ) (H : Matrix β α ℝ)
    (y : α → ℝ) : y ⬝ᵥ (((fromRows (1 : Matrix α α ℝ) H)ᵀ * fromBlocks Q S Sᵀ R *
        fromRows (1 : Matrix α α ℝ) H) *ᵥ y) =
      Sum.elim y (H *ᵥ y) ⬝ᵥ (fromBlocks Q S Sᵀ R *ᵥ Sum.elim y (H *ᵥ y)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    fromRows_one_mulVec]

/-- Exact quadratic identity equating the sum of node `(Qᵢ, Sᵢ, Rᵢ)` supply rates under
interconnection `u = H y` to the network block quadratic form in `y = stackedOutput h x`. -/
theorem sum_qsrSupply_eq_quad [DecidableEq V] [DecidableEq p] {n : V → Type*}
    (h : ∀ i : V, (n i → ℝ) → (p → ℝ)) (Q : V → Matrix p p ℝ) (S : V → Matrix p m ℝ)
    (R : V → Matrix m m ℝ) (H : Matrix (V × m) (V × p) ℝ) (x : ∀ i : V, n i → ℝ) :
    (∑ i : V, qsrSupply (Q i) (S i) (R i) (h i (x i))
        (fun a ↦ (H *ᵥ stackedOutput h x) (i, a))) =
      stackedOutput h x ⬝ᵥ (((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
          fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
          fromRows (1 : Matrix (V × p) (V × p) ℝ) H) *ᵥ stackedOutput h x) := by
  let y := stackedOutput h x; let u := H *ᵥ y
  rw [dotProduct_fromRows_one_mul_fromBlocks, dotProduct_fromBlocks_qsrSupply, qsrSupply_apply,
    dotProduct_blockDiagProd_mulVec Q y y, dotProduct_blockDiagProd_mulVec S y u,
    dotProduct_blockDiagProd_mulVec R u u, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [qsrSupply_apply, y, u, stackedOutput_apply]

/-- Exact dissipation inequality for the sum of local `(Qᵢ, Sᵢ, Rᵢ)` storage functions on `𝒳`. -/
theorem coupledNetwork_qsr_dissipation_ineq [DecidableEq V] [DecidableEq p] {n : V → Type*}
    {f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)} {h : ∀ i : V, (n i → ℝ) → (p → ℝ)}
    {H : Matrix (V × m) (V × p) ℝ} {𝒳 : ∀ i : V, Set (n i → ℝ)} {Q : V → Matrix p p ℝ}
    {S : V → Matrix p m ℝ} {R : V → Matrix m m ℝ} {V_store : ∀ i : V, (n i → ℝ) → ℝ}
    (hDiss : ∀ i, ∀ xi ∈ 𝒳 i, ∀ ui,
      V_store i (f i xi ui) - V_store i xi ≤ qsrSupply (Q i) (S i) (R i) (h i xi) ui)
    {x : ∀ i : V, n i → ℝ} (hx : x ∈ Set.pi Set.univ 𝒳) :
    (∑ i : V, V_store i (coupledNetworkDynamics f h H x i)) - ∑ i : V, V_store i (x i) ≤
      -(stackedOutput h x ⬝ᵥ ((-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
        fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
        fromRows (1 : Matrix (V × p) (V × p) ℝ) H)) *ᵥ stackedOutput h x)) := by
  rw [neg_mulVec, dotProduct_neg, neg_neg, ← sum_qsrSupply_eq_quad, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hDiss i (x i) (hx i (mem_univ i)) _
end NetworkInterconnection

/-! ### 2. Zero-State Detectability and Discrete LaSalle Stability Engine -/

section ZeroStateDetectableAndLaSalle

/-- A discrete-time system `x⁺ = f(x, u)`, `y = h(x)` is zero-state detectable if every
unforced trajectory remaining in `{x | h x = 0}` converges to `0`. -/
@[expose, nolint defsWithUnderscore]
def IsZeroStateDetectable {E : Type*} [TopologicalSpace E] [Zero E] {m p : Type*}
    (f : E → (m → ℝ) → E) (h : E → (p → ℝ)) : Prop :=
  ∀ x : ℕ → E, (∀ k, x (k + 1) = f (x k) 0) → (∀ k, h (x k) = 0) → Tendsto x atTop (𝓝 0)

theorem isZeroStateDetectable_def {E : Type*} [TopologicalSpace E] [Zero E] {m p : Type*}
    (f : E → (m → ℝ) → E) (h : E → (p → ℝ)) : IsZeroStateDetectable f h = (∀ x : ℕ → E,
      (∀ k, x (k + 1) = f (x k) 0) → (∀ k, h (x k) = 0) → Tendsto x atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isZeroStateDetectable_iff {E : Type*} [TopologicalSpace E] [Zero E] {m p : Type*}
    {f : E → (m → ℝ) → E} {h : E → (p → ℝ)} : IsZeroStateDetectable f h ↔ ∀ x : ℕ → E,
      (∀ k, x (k + 1) = f (x k) 0) → (∀ k, h (x k) = 0) → Tendsto x atTop (𝓝 0) := Iff.rfl

theorem isZeroStateDetectable_iff_iterate {E : Type*} [TopologicalSpace E] [Zero E] {m p : Type*}
    {f : E → (m → ℝ) → E} {h : E → (p → ℝ)} : IsZeroStateDetectable f h ↔ ∀ x₀ : E,
      (∀ k : ℕ, h ((fun z ↦ f z 0)^[k] x₀) = 0) →
        Tendsto (fun k : ℕ ↦ (fun z ↦ f z 0)^[k] x₀) atTop (𝓝 0) := by
  refine ⟨fun hZ x₀ hk ↦ hZ _ (fun k ↦ Function.iterate_succ_apply' (fun z ↦ f z 0) k x₀) hk,
    fun hIt x hx hh ↦ ?_⟩
  have hxeq : ∀ k, x k = (fun z ↦ f z 0)^[k] (x 0) := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [hx k, ih, Function.iterate_succ_apply']
  exact (hIt (x 0) fun k ↦ by rw [← hxeq k]; exact hh k).congr fun k ↦ (hxeq k).symm

/-- Linear detectable pairs `(A, C)` define zero-state detectable systems. -/
theorem isZeroStateDetectable_linear_of_isDetectable {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (B : Matrix n m ℝ) {C : Matrix p n ℝ}
    (hdet : Matrix.IsDetectable A C) :
    IsZeroStateDetectable (fun x u ↦ A *ᵥ x + B *ᵥ u) (fun x ↦ C *ᵥ x) := by
  obtain ⟨L, hL⟩ := Matrix.isDetectable_iff.mp hdet; intro x hx hCx; dsimp only at hx hCx
  have hpow : ∀ k : ℕ, ((A - L * C) ^ k) *ᵥ x 0 = x k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, sub_mulVec, ← mulVec_mulVec, hCx k, mulVec_zero,
        sub_zero, hx k, mulVec_zero, add_zero]
  have hlim : Tendsto (fun k : ℕ ↦ ((A - L * C) ^ k) *ᵥ x 0) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have hcont : Continuous (fun M : n → n → ℝ ↦ ∑ j : n, M i j * x 0 j) := by fun_prop
    have hlim0 : Tendsto (fun k : ℕ ↦ ∑ j : n, ((A - L * C) ^ k) i j * x 0 j) atTop
        (𝓝 (∑ j : n, (0 : n → n → ℝ) i j * x 0 j)) :=
      (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hL)
    simpa [mulVec, dotProduct] using hlim0
  exact hlim.congr hpow

/-- Unforced-output-zero trajectories of a network of zero-state detectable subsystems converge
to `0`. -/
theorem isZeroStateDetectable_coupled_zero_input {V : Type*} [Fintype V] {n : V → Type*}
    {m p : Type*} [Fintype p] {f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)}
    {h : ∀ i : V, (n i → ℝ) → (p → ℝ)} (H : Matrix (V × m) (V × p) ℝ)
    (hZSD : ∀ i, IsZeroStateDetectable (f i) (h i)) (z : ℕ → ∀ i : V, n i → ℝ)
    (hz : ∀ k, z (k + 1) = coupledNetworkDynamics f h H (z k))
    (hy : ∀ k, stackedOutput h (z k) = 0) : Tendsto z atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro i
  exact hZSD i (fun k ↦ z k i) (fun k ↦ by
    rw [hz k, coupledNetworkDynamics_apply, hy k, mulVec_zero]; rfl)
    (fun k ↦ by ext a; exact congrFun (hy k) (i, a))

/-- Radial unboundedness of `V : E → ℝ`: `‖x‖ → ∞` implies `V x → ∞`. -/
@[expose, nolint defsWithUnderscore]
def IsRadiallyUnbounded {E : Type*} [Norm E] (V : E → ℝ) : Prop :=
  ∀ C : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → C ≤ V x

theorem isRadiallyUnbounded_def {E : Type*} [Norm E] (V : E → ℝ) :
    IsRadiallyUnbounded V = (∀ C : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → C ≤ V x) := rfl

@[simp, grind =]
theorem isRadiallyUnbounded_iff {E : Type*} [Norm E] {V : E → ℝ} :
    IsRadiallyUnbounded V ↔ ∀ C : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → C ≤ V x := Iff.rfl

/-- Finite sum of nonnegative radially unbounded functions on a product space is radially
unbounded. -/
theorem isRadiallyUnbounded_pi_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {V : ∀ i, E i → ℝ} (hnn : ∀ i x, 0 ≤ V i x)
    (hRad : ∀ i, IsRadiallyUnbounded (V i)) :
    IsRadiallyUnbounded (fun x : ∀ i, E i ↦ ∑ i, V i (x i)) := by
  intro C; by_cases hne : Nonempty ι
  · choose R hR using fun i ↦ hRad i C
    refine ⟨Finset.univ.sup' Finset.univ_nonempty R, fun x hx ↦ ?_⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ‖x i‖
    have hnorm : ‖x‖ ≤ ‖x i₀‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      hi₀ ▸ Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_univ i)
    exact (hR i₀ (x i₀) ((Finset.le_sup' R (Finset.mem_univ i₀)).trans (hx.trans hnorm))).trans
      (Finset.single_le_sum (fun i _ ↦ hnn i (x i)) (Finset.mem_univ i₀))
  · have : IsEmpty ι := not_nonempty_iff.mp hne; refine ⟨1, fun x hx ↦ ?_⟩
    have hx0 : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
    linarith

/-- Every positive definite quadratic form `x ↦ x ⬝ᵥ (P *ᵥ x)` is radially unbounded. -/
theorem isRadiallyUnbounded_quad_posDef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : IsRadiallyUnbounded (fun x : ι → ℝ ↦ x ⬝ᵥ (P *ᵥ x)) := by
  by_cases hne : Nonempty ι
  · classical
    have hmin_pos : 0 < minEigenvalue hP.isHermitian := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
      let klast : Fin (Fintype.card ι) :=
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
      have h0 := (hP.isHermitian.posDef_iff_eigenvalues_pos.mp hP) (e klast)
      rwa [IsHermitian.eigenvalues, Equiv.symm_apply_apply,
        show klast = Fin.rev 0 by ext; simp [klast, Fin.val_rev]] at h0
    obtain ⟨hPmin, -⟩ := smul_one_le_and_le_smul_one_of_isHermitian hP.isHermitian
    intro C; refine ⟨√(max C 0 / minEigenvalue hP.isHermitian) + 1, fun x hx ↦ ?_⟩
    have hquad_ge : minEigenvalue hP.isHermitian * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) := by
      have hsub := hPmin.dotProduct_mulVec_nonneg x
      rwa [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, sub_nonneg] at hsub
    have hnorm_le_dot : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
      have hrt : ‖x‖ ≤ √(x ⬝ᵥ x) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
        have hi : x i ^ 2 ≤ x ⬝ᵥ x := by
          simpa [dotProduct, sq] using
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hi
      calc ‖x‖ ^ 2 ≤ (√(x ⬝ᵥ x)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hrt
        _ = x ⬝ᵥ x := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hsq : max C 0 / minEigenvalue hP.isHermitian ≤ ‖x‖ ^ 2 :=
      (Real.sq_sqrt (div_nonneg (le_max_right C 0) hmin_pos.le)).symm.trans_le (sq_le_sq'
        (by linarith [Real.sqrt_nonneg (max C 0 / minEigenvalue hP.isHermitian)]) (by linarith))
    calc C ≤ max C 0 := le_max_left C 0
      _ = minEigenvalue hP.isHermitian * (max C 0 / minEigenvalue hP.isHermitian) := by
          field_simp [hmin_pos.ne']
      _ ≤ minEigenvalue hP.isHermitian * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hmin_pos.le
      _ ≤ minEigenvalue hP.isHermitian * (x ⬝ᵥ x) :=
          mul_le_mul_of_nonneg_left hnorm_le_dot hmin_pos.le
      _ ≤ x ⬝ᵥ (P *ᵥ x) := hquad_ge
  · have : IsEmpty ι := not_nonempty_iff.mp hne; refine fun C ↦ ⟨1, fun x hx ↦ ?_⟩
    have hx0 : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
    linarith

section LaSalleEngine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Construction of an arbitrarily small compact forward-invariant sublevel neighborhood of `0`
for a Lyapunov-decreasing map. -/
theorem exists_isCompact_invariant_nhds_of_lyapunov {F : E → E} {𝒳 : Set E} {V : E → ℝ} {r : ℝ}
    (hr : 0 < r) (hr_sub : Metric.closedBall (0 : E) r ⊆ 𝒳) (hF_cont : ContinuousAt F 0)
    (hF0 : F 0 = 0) (hV_pd : IsPosDefFun 𝒳 V) (hV_cont : ContinuousOn V 𝒳)
    (hV_dec : ∀ x ∈ 𝒳, V (F x) ≤ V x) : ∃ Θ : Set E, Θ ∈ 𝓝 (0 : E) ∧ IsCompact Θ ∧
      Θ ⊆ Metric.closedBall 0 r ∧ ∀ x ∈ Θ, F x ∈ Θ := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    ((by simpa [hF0] using hF_cont.tendsto : Tendsto F (𝓝 0) (𝓝 0)) (Metric.ball_mem_nhds 0 hr))
  let r₀ : ℝ := min (r / 2) (r₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr) (half_pos hr₁_pos)
  have hr₀_le_r : r₀ ≤ r := (min_le_left _ _).trans (by linarith)
  have hF_map : ∀ x ∈ Metric.closedBall (0 : E) r₀, F x ∈ Metric.closedBall (0 : E) r :=
    fun x hx ↦ Metric.ball_subset_closedBall (hr₁ (by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [dist_zero_right]
      exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁_pos))))
  let K : Set E := Metric.closedBall 0 r \ Metric.ball 0 r₀
  by_cases hK : K.Nonempty
  · obtain ⟨z, hzK, hz_min⟩ := ((isCompact_closedBall 0 r).diff Metric.isOpen_ball).exists_isMinOn
      hK (hV_cont.mono fun _ hx ↦ hr_sub hx.1)
    have hz_pos : 0 < V z := hV_pd.pos (hr_sub hzK.1) fun h0 ↦
      hzK.2 (h0 ▸ Metric.mem_ball_self hr₀_pos)
    let γ : ℝ := V z / 2; let Θ : Set E := Metric.closedBall 0 r₀ ∩ {x : E | V x ≤ γ}
    have hΘ_nhds : Θ ∈ 𝓝 (0 : E) := Filter.inter_mem (Metric.closedBall_mem_nhds 0 hr₀_pos)
      ((hV_cont.continuousAt (mem_of_superset (Metric.closedBall_mem_nhds 0 hr) hr_sub)).tendsto
        (by simpa [hV_pd.map_zero] using Iic_mem_nhds (half_pos hz_pos)))
    have hΘ_closed : IsClosed Θ := (hV_cont.mono ((Metric.closedBall_subset_closedBall
      hr₀_le_r).trans hr_sub)).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
    refine ⟨Θ, hΘ_nhds, (isCompact_closedBall 0 r₀).of_isClosed_subset hΘ_closed inter_subset_left,
      inter_subset_left.trans (Metric.closedBall_subset_closedBall hr₀_le_r), fun x hx ↦ ?_⟩
    have hV_Fx : V (F x) ≤ γ :=
      (hV_dec x (hr_sub ((Metric.closedBall_subset_closedBall hr₀_le_r) hx.1))).trans hx.2
    refine ⟨Metric.ball_subset_closedBall ?_, hV_Fx⟩
    by_contra hnot; dsimp only [γ] at hV_Fx
    have hle : V z ≤ V (F x) := hz_min ⟨hF_map x hx.1, hnot⟩; linarith
  · refine ⟨Metric.closedBall 0 r₀, Metric.closedBall_mem_nhds 0 hr₀_pos,
      isCompact_closedBall 0 r₀, Metric.closedBall_subset_closedBall hr₀_le_r, fun x hx ↦ ?_⟩
    by_contra hnot
    exact hK ⟨F x, hF_map x hx, fun hmem ↦ hnot (Metric.ball_subset_closedBall hmem)⟩

/-- Lyapunov stability from a continuous positive definite Lyapunov function on a neighborhood of
`0`. -/
theorem isDiscreteLyapunovStable_of_lyapunov {F : E → E} {𝒳 : Set E} {V : E → ℝ}
    (h𝒳 : 𝒳 ∈ 𝓝 (0 : E)) (hF_cont : ContinuousAt F 0) (hF0 : F 0 = 0)
    (hV_pd : IsPosDefFun 𝒳 V) (hV_cont : ContinuousOn V 𝒳)
    (hV_dec : ∀ x ∈ 𝒳, V (F x) ≤ V x) : Dynamics.IsDiscreteLyapunovStable F 0 := by
  intro U hU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem hU h𝒳)
  obtain ⟨Θ, hΘ_nhds, -, hΘ_sub, hΘ_inv⟩ := exists_isCompact_invariant_nhds_of_lyapunov hr_pos
    (hr_sub.trans inter_subset_right) hF_cont hF0 hV_pd hV_cont hV_dec
  refine ⟨Θ, hΘ_nhds, fun x _ hxΘ n ↦ ?_⟩
  have hiter : ∀ k : ℕ, F^[k] x ∈ Θ := fun k ↦ by
    induction k with | zero => simpa using hxΘ | succ k ih =>
      rw [Function.iterate_succ_apply']; exact hΘ_inv _ ih
  exact (hr_sub.trans inter_subset_left) (hΘ_sub (hiter n))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Discrete-time LaSalle convergence on any compact forward-invariant subset `Θ ⊆ 𝒳`. -/
theorem tendsto_zero_of_isCompact_invariant_lyapunov {F : E → E} {𝒳 Θ : Set E} {V W : E → ℝ}
    (hF_cont : Continuous F) (h𝒳 : 𝒳 ∈ 𝓝 (0 : E)) (hΘ_sub : Θ ⊆ 𝒳) (hΘ_cpt : IsCompact Θ)
    (hΘ_inv : ∀ x ∈ Θ, F x ∈ Θ) (hV_pd : IsPosDefFun 𝒳 V) (hV_cont : ContinuousOn V 𝒳)
    (hW_nn : ∀ x ∈ 𝒳, 0 ≤ W x) (hV_dec : ∀ x ∈ 𝒳, V (F x) - V x ≤ -W x)
    (hZSD : ∀ z ∈ Θ, (∀ k : ℕ, W (F^[k] z) = 0) → Tendsto (fun k : ℕ ↦ F^[k] z) atTop (𝓝 0))
    {x₀ : E} (hx₀ : x₀ ∈ Θ) : Tendsto (fun k : ℕ ↦ F^[k] x₀) atTop (𝓝 0) := by
  let u : ℕ → E := fun k ↦ F^[k] x₀
  have hu_mem : ∀ k, u k ∈ Θ := fun k ↦ by
    induction k with | zero => simpa [u] using hx₀ | succ k ih =>
      simpa [u, Function.iterate_succ_apply'] using hΘ_inv _ ih
  have hu_V_anti : Antitone (fun k ↦ V (u k)) := antitone_nat_of_succ_le fun k ↦ by
    have hk := hV_dec (u k) (hΘ_sub (hu_mem k)); have hWk := hW_nn (u k) (hΘ_sub (hu_mem k))
    dsimp only [u]; rw [Function.iterate_succ_apply']; linarith
  let c : ℝ := ⨅ k, V (u k)
  have hV_lim : Tendsto (fun k ↦ V (u k)) atTop (𝓝 c) := tendsto_atTop_ciInf hu_V_anti
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hV_pd.isPosSemidefFun.nonneg (hΘ_sub (hu_mem k))⟩
  obtain ⟨z, hzΘ, φ, hφ_mono, hφ_lim⟩ := hΘ_cpt.tendsto_subseq hu_mem
  have hz_mem : ∀ k : ℕ, F^[k] z ∈ Θ := fun k ↦ by
    induction k with | zero => simpa using hzΘ | succ k ih =>
      rw [Function.iterate_succ_apply']; exact hΘ_inv _ ih
  have hV_z_eq : ∀ k : ℕ, V (F^[k] z) = c := fun k ↦ by
    have hFk_lim : Tendsto (fun j ↦ u (φ j + k)) atTop (𝓝 (F^[k] z)) :=
      (((hF_cont.iterate k).tendsto z).comp hφ_lim).congr fun j ↦ by
        simp [u, Function.iterate_add_apply, add_comm]
    exact tendsto_nhds_unique ((hV_cont (F^[k] z) (hΘ_sub (hz_mem k))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hFk_lim
        (Eventually.of_forall fun j ↦ hΘ_sub (hu_mem (φ j + k)))))
      (hV_lim.comp (tendsto_atTop_mono (fun j ↦ Nat.le_add_right (φ j) k) hφ_mono.tendsto_atTop))
  have hz_W0 : ∀ k : ℕ, W (F^[k] z) = 0 := fun k ↦ by
    have h1 := hV_dec (F^[k] z) (hΘ_sub (hz_mem k)); have h2 := hW_nn (F^[k] z) (hΘ_sub (hz_mem k))
    rw [show V (F (F^[k] z)) = V (F^[k + 1] z) by rw [Function.iterate_succ_apply'],
      hV_z_eq (k + 1), hV_z_eq k] at h1; linarith
  have hc_zero : c = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hV_z_eq k).symm)
    (by simpa [Function.comp_def, hV_pd.map_zero] using
      (hV_cont.continuousAt h𝒳).tendsto.comp (hZSD z hzΘ hz_W0))
  rw [hc_zero] at hV_lim; rw [tendsto_nhds]; intro U hU_open h0U
  let K : Set E := Θ \ U
  by_cases hK : K.Nonempty
  · obtain ⟨w, hwK, hw_min⟩ :=
      (hΘ_cpt.diff hU_open).exists_isMinOn hK (hV_cont.mono (Set.sdiff_subset.trans hΘ_sub))
    filter_upwards [hV_lim (Iio_mem_nhds (hV_pd.pos (hΘ_sub hwK.1) fun h0 ↦
      hwK.2 (h0 ▸ h0U)))] with k hk; by_contra hnot; exact (hw_min ⟨hu_mem k, hnot⟩).not_gt hk
  · refine Eventually.of_forall fun k ↦ ?_; by_contra hnot; exact hK ⟨u k, hu_mem k, hnot⟩

/-- Local asymptotic stability via discrete-time LaSalle invariance. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_lyapunov {F : E → E} {𝒳 : Set E} {V W : E → ℝ}
    (hF_cont : Continuous F) (hF0 : F 0 = 0) (h𝒳 : 𝒳 ∈ 𝓝 (0 : E))
    (hV_pd : IsPosDefFun 𝒳 V) (hV_cont : ContinuousOn V 𝒳) (hW_nn : ∀ x ∈ 𝒳, 0 ≤ W x)
    (hV_dec : ∀ x ∈ 𝒳, V (F x) - V x ≤ -W x) (hZSD : ∀ z ∈ 𝒳, (∀ k : ℕ, W (F^[k] z) = 0) →
      Tendsto (fun k : ℕ ↦ F^[k] z) atTop (𝓝 0)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable F 0 := by
  have hV_le : ∀ x ∈ 𝒳, V (F x) ≤ V x := fun x hx ↦ by linarith [hV_dec x hx, hW_nn x hx]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h𝒳
  obtain ⟨Θ, hΘ_nhds, hΘ_cpt, hΘ_ball, hΘ_inv⟩ := exists_isCompact_invariant_nhds_of_lyapunov
    hr_pos hr_sub hF_cont.continuousAt hF0 hV_pd hV_cont hV_le
  exact ⟨isDiscreteLyapunovStable_of_lyapunov h𝒳 hF_cont.continuousAt hF0 hV_pd hV_cont hV_le,
    Θ, hΘ_nhds, fun x _ hxΘ ↦ tendsto_zero_of_isCompact_invariant_lyapunov hF_cont h𝒳
      (hΘ_ball.trans hr_sub) hΘ_cpt hΘ_inv hV_pd hV_cont hW_nn hV_dec
      (fun z hz ↦ hZSD z ((hΘ_ball.trans hr_sub) hz)) hxΘ⟩

/-- Global asymptotic stability in `Set.univ` for a continuous, radially unbounded, globally
positive definite Lyapunov function under discrete-time LaSalle invariance. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_univ_of_lyapunov {F : E → E} {V W : E → ℝ}
    (hF_cont : Continuous F) (hF0 : F 0 = 0) (hV_pd : IsPosDefFun Set.univ V)
    (hV_cont : Continuous V) (hV_rad : IsRadiallyUnbounded V) (hW_nn : ∀ x : E, 0 ≤ W x)
    (hV_dec : ∀ x : E, V (F x) - V x ≤ -W x) (hZSD : ∀ z : E, (∀ k : ℕ, W (F^[k] z) = 0) →
      Tendsto (fun k : ℕ ↦ F^[k] z) atTop (𝓝 0)) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn F Set.univ 0 := by
  have hV_le : ∀ x ∈ (Set.univ : Set E), V (F x) ≤ V x := fun x _ ↦ by
    linarith [hV_dec x, hW_nn x]
  refine ⟨isDiscreteLyapunovStable_of_lyapunov Filter.univ_mem hF_cont.continuousAt hF0 hV_pd
    hV_cont.continuousOn hV_le, fun x₀ _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hV_rad (V x₀ + 1); let R' : ℝ := max R (‖x₀‖ + 1)
  let Θ : Set E := Metric.closedBall 0 R' ∩ {x : E | V x ≤ V x₀}
  have hΘ_cpt : IsCompact Θ := (isCompact_closedBall 0 R').of_isClosed_subset
    (Metric.isClosed_closedBall.inter (isClosed_Iic.preimage hV_cont)) inter_subset_left
  have hx₀_Θ : x₀ ∈ Θ := ⟨Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]; exact (lt_add_one ‖x₀‖).le.trans (le_max_right R _)),
    (le_rfl : V x₀ ≤ V x₀)⟩
  have hΘ_inv : ∀ x ∈ Θ, F x ∈ Θ := fun x hx ↦ by
    have hnorm : ‖F x‖ < R' := by
      by_contra! hge
      linarith [hR (F x) ((le_max_left R _).trans hge), (hV_le x (mem_univ x)).trans hx.2]
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hnorm.le),
      (hV_le x (mem_univ x)).trans hx.2⟩
  exact tendsto_zero_of_isCompact_invariant_lyapunov hF_cont Filter.univ_mem (subset_univ Θ)
    hΘ_cpt hΘ_inv hV_pd hV_cont.continuousOn (fun x _ ↦ hW_nn x) (fun x _ ↦ hV_dec x)
    (fun z _ ↦ hZSD z) hx₀_Θ

/-- For any linear map `x ↦ M *ᵥ x`, local asymptotic stability at `0` automatically upgrades to
global asymptotic stability on `Set.univ` and `M.IsSchurStable`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_univ_and_isSchurStable_of_locallyAS_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hLAS : Dynamics.IsDiscreteLocallyAsymptoticallyStable (fun x : ι → ℝ ↦ M *ᵥ x) 0) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (fun x : ι → ℝ ↦ M *ᵥ x) Set.univ 0 ∧
      M.IsSchurStable := by
  have hiter : ∀ (k : ℕ) (x : ι → ℝ), (fun z ↦ M *ᵥ z)^[k] x = (M ^ k) *ᵥ x := fun k x ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', mulVec_mulVec]
  obtain ⟨hLyap, W, hW, hattr⟩ := hLAS; obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hW
  have hconv : ∀ x : ι → ℝ, Tendsto (fun k : ℕ ↦ (fun z ↦ M *ᵥ z)^[k] x) atTop (𝓝 0) := by
    intro x; let c : ℝ := r / (2 * (‖x‖ + 1)); have hc_pos : 0 < c := div_pos hr_pos (by positivity)
    have hcx_mem : c • x ∈ W := hr_ball (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le]
      have h1 : c * ‖x‖ < r / 2 := by
        have hx1 : ‖x‖ / (‖x‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        calc c * ‖x‖ = (r / 2) * (‖x‖ / (‖x‖ + 1)) := by dsimp only [c]; field_simp
          _ < (r / 2) * 1 := mul_lt_mul_of_pos_left hx1 (half_pos hr_pos)
          _ = r / 2 := mul_one _
      linarith)
    have hlim_cx : Tendsto (fun k : ℕ ↦ c • (M ^ k *ᵥ x)) atTop (𝓝 0) :=
      (hattr (c • x) (mem_univ _) hcx_mem).congr fun k ↦ by rw [hiter, mulVec_smul]
    exact (by simpa [hc_pos.ne'] using hlim_cx.const_smul c⁻¹ :
      Tendsto (fun k : ℕ ↦ M ^ k *ᵥ x) atTop (𝓝 0)).congr fun k ↦ (hiter k x).symm
  refine ⟨⟨hLyap, fun x _ ↦ hconv x⟩, ?_⟩; rw [Matrix.isSchurStable_iff]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  exact (tendsto_pi_nhds.mp (hconv (Pi.single j 1)) i).congr fun k ↦ by
    simp [hiter k (Pi.single j 1)]
end LaSalleEngine
end ZeroStateDetectableAndLaSalle

/-! ### 3. Linear Virtual-Output Passivity and Decentralized Dominance -/

section LinearVirtualPassivity
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {n₀ m : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype m] [DecidableEq m]

private noncomputable def homeomorphUncurry (V α : Type*) : (V → α → ℝ) ≃ₜ (V × α → ℝ) where
  toFun := Function.uncurry; invFun := Function.curry
  left_inv := Function.curry_uncurry; right_inv := Function.uncurry_curry
  continuous_toFun := continuous_pi fun ⟨_, _⟩ ↦ (continuous_apply _).comp (continuous_apply _)
  continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _

private lemma linear_coupled_stable_of_lyapunov (Adj : Matrix V V ℝ) (A : V → Matrix n₀ n₀ ℝ)
    (B : V → Matrix n₀ m ℝ) (C : V → Matrix m n₀ ℝ) (V_store : V → (n₀ → ℝ) → ℝ)
    (W : (V → n₀ → ℝ) → ℝ) (hV_pd : ∀ i, IsPosDefFun Set.univ (V_store i))
    (hV_cont : ∀ i, Continuous (V_store i)) (hW_nn : ∀ x : V → n₀ → ℝ, 0 ≤ W x)
    (hV_dec : ∀ x : V → n₀ → ℝ, (∑ i : V, V_store i (coupledNetworkDynamics
        (fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui) (fun i xi ↦ C i *ᵥ xi)
        (laplacianCouplingMatrix Adj m) x i)) - ∑ i : V, V_store i (x i) ≤ -W x)
    (hZSD : ∀ z : V → n₀ → ℝ, (∀ k : ℕ, W ((coupledNetworkDynamics
        (fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui) (fun i xi ↦ C i *ᵥ xi)
        (laplacianCouplingMatrix Adj m))^[k] z) = 0) →
      Tendsto (fun k : ℕ ↦ (coupledNetworkDynamics (fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui)
        (fun i xi ↦ C i *ᵥ xi) (laplacianCouplingMatrix Adj m))^[k] z) atTop (𝓝 0)) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (coupledNetworkDynamics
        (fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui) (fun i xi ↦ C i *ᵥ xi)
        (laplacianCouplingMatrix Adj m)) Set.univ 0 ∧
      (coupledLinearMatrix A B C (laplacianCouplingMatrix Adj m)).IsSchurStable := by
  let f : ∀ _ : V, (n₀ → ℝ) → (m → ℝ) → (n₀ → ℝ) := fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui
  let h : ∀ _ : V, (n₀ → ℝ) → (m → ℝ) := fun i xi ↦ C i *ᵥ xi
  let H := laplacianCouplingMatrix Adj m; let F := coupledNetworkDynamics f h H
  have hSys : ∀ i, IsAdmissibleDTSys (f i) (h i) := fun i ↦ isAdmissibleDTSys_linear _ _ _
  have hpi : Set.pi Set.univ (fun _ : V ↦ (Set.univ : Set (n₀ → ℝ))) = Set.univ := by ext; simp
  have hLAS : Dynamics.IsDiscreteLocallyAsymptoticallyStable F 0 :=
    isDiscreteLocallyAsymptoticallyStable_of_lyapunov (V := fun x ↦ ∑ i, V_store i (x i)) (W := W)
      (continuous_coupledNetworkDynamics H hSys)
      (coupledNetworkDynamics_zero H (fun i ↦ (hSys i).f_zero) (fun i ↦ (hSys i).h_zero))
      Filter.univ_mem (hpi ▸ isPosDefFun_pi_sum hV_pd)
      (continuous_finsetSum _ fun i _ ↦ (hV_cont i).comp (continuous_apply i)).continuousOn
      (fun x _ ↦ hW_nn x) (fun x _ ↦ hV_dec x) (fun z _ ↦ hZSD z)
  let e := homeomorphUncurry V n₀
  have hconj : Function.Semiconj e F (fun z ↦ coupledLinearMatrix A B C H *ᵥ z) := fun x ↦ by
    simpa [e, homeomorphUncurry, F, f, h] using coupledNetworkDynamics_linear_eq A B C H x
  have he0 : e 0 = 0 := by ext ⟨i, a⟩; rfl
  have hLAS_mat : Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (fun z ↦ coupledLinearMatrix A B C H *ᵥ z) 0 := by
    rw [← he0]
    exact (Dynamics.isDiscreteLocallyAsymptoticallyStable_homeomorph_iff e hconj).mpr hLAS
  obtain ⟨hGAS_mat, hSchur⟩ :=
    isDiscreteGloballyAsymptoticallyStableIn_univ_and_isSchurStable_of_locallyAS_mulVec
      (coupledLinearMatrix A B C H) hLAS_mat
  exact ⟨(Dynamics.isDiscreteGloballyAsymptoticallyStableIn_homeomorph_iff e hconj).mp
    (by simpa [Set.image_univ, e.surjective.range_eq, he0] using hGAS_mat), hSchur⟩

private lemma dotProduct_conj_mulVec {α β : Type*} [Fintype α] [Fintype β] (C : Matrix β α ℝ)
    (M : Matrix β β ℝ) (z : α → ℝ) :
    (C *ᵥ z) ⬝ᵥ (M *ᵥ (C *ᵥ z)) = z ⬝ᵥ ((Cᵀ * M * C) *ᵥ z) := by
  symm; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma sum_virtual_passivity_base (Adj : Matrix V V ℝ) (Rhat : V → Matrix m m ℝ)
    (y : V × m → ℝ) : let L := Adj.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)
    let u := laplacianCouplingMatrix Adj m *ᵥ y
    (∑ i : V, ((fun a ↦ y (i, a)) + Rhat i *ᵥ (fun a ↦ u (i, a))) ⬝ᵥ (fun a ↦ u (i, a))) =
      -(y ⬝ᵥ (L *ᵥ y)) + y ⬝ᵥ ((Lᵀ * blockDiagProd Rhat * L) *ᵥ y) := by
  intro L u
  have hu_eq : u = -(L *ᵥ y) := by
    dsimp only [u, L]; rw [laplacianCouplingMatrix_def, neg_mulVec]
  have h1 : (∑ i : V, (fun a ↦ y (i, a)) ⬝ᵥ (fun a ↦ u (i, a))) = y ⬝ᵥ u := by
    simp [dotProduct, Fintype.sum_prod_type]
  have h2 : (∑ i : V, (Rhat i *ᵥ (fun a ↦ u (i, a))) ⬝ᵥ (fun a ↦ u (i, a))) =
      u ⬝ᵥ (blockDiagProd Rhat *ᵥ u) := by
    rw [dotProduct_blockDiagProd_mulVec Rhat u u]
    exact Finset.sum_congr rfl fun _ _ ↦ dotProduct_comm _ _
  simp_rw [add_dotProduct, Finset.sum_add_distrib, h1, h2]
  rw [hu_eq, dotProduct_neg, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg]
  congr 1; exact dotProduct_conj_mulVec L (blockDiagProd Rhat) y

/-- Coupled Laplacian network of linear subsystems strictly passive with respect to virtual outputs
`zᵢ = yᵢ + R̂ᵢ uᵢ` is globally asymptotically stable and has Schur-stable closed-loop matrix. -/
theorem lemma4_linear_virtual_strict_passivity (Adj : Matrix V V ℝ) (A : V → Matrix n₀ n₀ ℝ)
    (B : V → Matrix n₀ m ℝ) (C : V → Matrix m n₀ ℝ) (Qhat : V → Matrix n₀ n₀ ℝ)
    (Rhat : V → Matrix m m ℝ) (V_store : V → (n₀ → ℝ) → ℝ)
    (hV_pd : ∀ i, IsPosDefFun Set.univ (V_store i)) (hV_cont : ∀ i, Continuous (V_store i))
    (hSP : ∀ i x u, V_store i (A i *ᵥ x + B i *ᵥ u) - V_store i x ≤
      (C i *ᵥ x + Rhat i *ᵥ u) ⬝ᵥ u - x ⬝ᵥ (Qhat i *ᵥ x))
    (hLMI : ((blockDiagProd C)ᵀ * (Adj.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) * blockDiagProd C -
      (blockDiagProd C)ᵀ * (Adj.outLaplacian ⊗ₖ (1 : Matrix m m ℝ))ᵀ * blockDiagProd Rhat *
      (Adj.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) * blockDiagProd C +
      blockDiagProd Qhat).PosDef) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (coupledNetworkDynamics
        (fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui) (fun i xi ↦ C i *ᵥ xi)
        (laplacianCouplingMatrix Adj m)) Set.univ 0 ∧
      (coupledLinearMatrix A B C (laplacianCouplingMatrix Adj m)).IsSchurStable := by
  let f : ∀ _ : V, (n₀ → ℝ) → (m → ℝ) → (n₀ → ℝ) := fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui
  let h : ∀ _ : V, (n₀ → ℝ) → (m → ℝ) := fun i xi ↦ C i *ᵥ xi
  let H := laplacianCouplingMatrix Adj m; let L := Adj.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)
  let M := (blockDiagProd C)ᵀ * L * blockDiagProd C -
    (blockDiagProd C)ᵀ * Lᵀ * blockDiagProd Rhat * L * blockDiagProd C + blockDiagProd Qhat
  let W : (V → n₀ → ℝ) → ℝ := fun x ↦ Function.uncurry x ⬝ᵥ (M *ᵥ Function.uncurry x)
  refine linear_coupled_stable_of_lyapunov Adj A B C V_store W hV_pd hV_cont
    (fun x ↦ by have h0 := hLMI.posSemidef.dotProduct_mulVec_nonneg (Function.uncurry x)
                rwa [star_trivial] at h0) (fun x ↦ ?_) (fun z hWk ↦ ?_)
  · let y : V × m → ℝ := stackedOutput h x
    have hy_eq : y = blockDiagProd C *ᵥ Function.uncurry x := by
      rw [show y = stackedOutput h x from rfl, stackedOutput_def, blockDiagProd_mulVec_uncurry]
    have hsum_le : (∑ i : V, V_store i (coupledNetworkDynamics f h H x i)) -
        ∑ i : V, V_store i (x i) ≤ ∑ i : V, (((fun a ↦ y (i, a)) +
          Rhat i *ᵥ (fun a ↦ (H *ᵥ y) (i, a))) ⬝ᵥ (fun a ↦ (H *ᵥ y) (i, a)) -
          x i ⬝ᵥ (Qhat i *ᵥ x i)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ ↦ hSP i (x i) _
    refine hsum_le.trans_eq ?_
    rw [Finset.sum_sub_distrib, sum_virtual_passivity_base Adj Rhat y, hy_eq,
      show (∑ i : V, x i ⬝ᵥ (Qhat i *ᵥ x i)) = Function.uncurry x ⬝ᵥ
        (blockDiagProd Qhat *ᵥ Function.uncurry x) by simpa [Function.uncurry_apply_pair] using
          (dotProduct_blockDiagProd_mulVec Qhat (Function.uncurry x) (Function.uncurry x)).symm,
      dotProduct_conj_mulVec (blockDiagProd C) L (Function.uncurry x),
      dotProduct_conj_mulVec (blockDiagProd C) (Lᵀ * blockDiagProd Rhat * L) (Function.uncurry x)]
    simp only [W, M, L, Matrix.mul_assoc, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub]
    ring
  · have hz0 : z = 0 := by
      by_contra hne; have h0 := hWk 0; dsimp only [W] at h0
      exact (hLMI.dotProduct_mulVec_pos fun h0' ↦ hne (funext fun i ↦ funext fun a ↦
        congrFun h0' (i, a))).ne' h0
    have hF0 : coupledNetworkDynamics f h H 0 = 0 := coupledNetworkDynamics_zero H
      (fun i ↦ (isAdmissibleDTSys_linear (A i) (B i) (C i)).f_zero)
      (fun i ↦ (isAdmissibleDTSys_linear (A i) (B i) (C i)).h_zero)
    have hfix : ∀ k, (coupledNetworkDynamics f h H)^[k] 0 = 0 := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hF0]
    rw [hz0]; exact tendsto_const_nhds.congr fun k ↦ (hfix k).symm

/-- Coupled Laplacian network of detectable linear subsystems that are output strictly passive with
respect to virtual outputs `zᵢ = yᵢ + R̂ᵢ uᵢ` is globally asymptotically stable and has Schur-stable
closed-loop matrix. -/
theorem lemma5_linear_virtual_output_strict_passivity (Adj : Matrix V V ℝ)
    (A : V → Matrix n₀ n₀ ℝ) (B : V → Matrix n₀ m ℝ) (C : V → Matrix m n₀ ℝ)
    (Qhat Rhat : V → Matrix m m ℝ) (V_store : V → (n₀ → ℝ) → ℝ)
    (hDet : ∀ i, Matrix.IsDetectable (A i) (C i))
    (hV_pd : ∀ i, IsPosDefFun Set.univ (V_store i)) (hV_cont : ∀ i, Continuous (V_store i))
    (hOSP : ∀ i x u, V_store i (A i *ᵥ x + B i *ᵥ u) - V_store i x ≤
      (C i *ᵥ x + Rhat i *ᵥ u) ⬝ᵥ u - (C i *ᵥ x) ⬝ᵥ (Qhat i *ᵥ (C i *ᵥ x)))
    (hLMI : ((Adj.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) -
      (Adj.outLaplacian ⊗ₖ (1 : Matrix m m ℝ))ᵀ * blockDiagProd Rhat *
      (Adj.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) + blockDiagProd Qhat).PosDef) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (coupledNetworkDynamics
        (fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui) (fun i xi ↦ C i *ᵥ xi)
        (laplacianCouplingMatrix Adj m)) Set.univ 0 ∧
      (coupledLinearMatrix A B C (laplacianCouplingMatrix Adj m)).IsSchurStable := by
  let f : ∀ _ : V, (n₀ → ℝ) → (m → ℝ) → (n₀ → ℝ) := fun i xi ui ↦ A i *ᵥ xi + B i *ᵥ ui
  let h : ∀ _ : V, (n₀ → ℝ) → (m → ℝ) := fun i xi ↦ C i *ᵥ xi
  let H := laplacianCouplingMatrix Adj m; let L := Adj.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)
  let M := L - Lᵀ * blockDiagProd Rhat * L + blockDiagProd Qhat
  let W : (V → n₀ → ℝ) → ℝ := fun x ↦ stackedOutput h x ⬝ᵥ (M *ᵥ stackedOutput h x)
  refine linear_coupled_stable_of_lyapunov Adj A B C V_store W hV_pd hV_cont
    (fun x ↦ by have h0 := hLMI.posSemidef.dotProduct_mulVec_nonneg (stackedOutput h x)
                rwa [star_trivial] at h0) (fun x ↦ ?_) (fun z hWk ↦ ?_)
  · let y : V × m → ℝ := stackedOutput h x
    have hsum_le : (∑ i : V, V_store i (coupledNetworkDynamics f h H x i)) -
        ∑ i : V, V_store i (x i) ≤ ∑ i : V, (((fun a ↦ y (i, a)) +
          Rhat i *ᵥ (fun a ↦ (H *ᵥ y) (i, a))) ⬝ᵥ (fun a ↦ (H *ᵥ y) (i, a)) -
          (fun a ↦ y (i, a)) ⬝ᵥ (Qhat i *ᵥ (fun a ↦ y (i, a)))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ ↦ hOSP i (x i) _
    refine hsum_le.trans_eq ?_
    rw [Finset.sum_sub_distrib, sum_virtual_passivity_base Adj Rhat y,
      (dotProduct_blockDiagProd_mulVec Qhat y y).symm]
    dsimp only [W, M, L, y]
    simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub]; ring
  · have hy0 : ∀ k : ℕ, stackedOutput h ((coupledNetworkDynamics f h H)^[k] z) = 0 := fun k ↦ by
      by_contra hne; have h0 := hWk k; dsimp only [W] at h0
      exact (hLMI.dotProduct_mulVec_pos hne).ne' h0
    exact isZeroStateDetectable_coupled_zero_input H
      (fun i ↦ isZeroStateDetectable_linear_of_isDetectable (B i) (hDet i))
      _ (fun k ↦ Function.iterate_succ_apply' _ k z) hy0

omit [Fintype m] in
/-- Scalar multiple of `degreeMatrix A ⊗ₖ 1` as a block-diagonal matrix. -/
theorem smul_degree_kron_eq_blockDiagProd (A : Matrix V V ℝ) (c : ℝ) :
    c • (degreeMatrix A ⊗ₖ (1 : Matrix m m ℝ)) =
      blockDiagProd (fun i ↦ (c * A.outWeight i) • (1 : Matrix m m ℝ)) := by
  rw [degreeMatrix_def, diagonal_kronecker_one_eq_blockDiagProd, ← blockDiagProd_smul]
  congr 1; ext i a b; simp [mul_assoc]

/-- Reusable Loewner inverse bound: on an undirected strongly connected nonnegative graph,
`0 ≺ R̂ᵢ ≺ (2 dᵢ)⁻¹ I` implies `R̂⁻¹ - L ≻ 0`. -/
theorem posDef_inv_blockDiagProd_sub_kronLap [Nontrivial V] {A : Matrix V V ℝ}
    (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm) (hconn : A.IsStronglyConnected)
    {Rhat : V → Matrix m m ℝ} (hR_pos : ∀ i, (Rhat i).PosDef)
    (hR_ub : ∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - Rhat i).PosDef) :
    ((blockDiagProd Rhat)⁻¹ - (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ))).PosDef := by
  have hd_pos := outWeight_pos_of_isStronglyConnected hnn hconn
  have hR_inv_gt : ∀ i, ((Rhat i)⁻¹ - (2 * A.outWeight i) • (1 : Matrix m m ℝ)).PosDef := fun i ↦ by
    have hinv_eq : ((2 * A.outWeight i) • (1 : Matrix m m ℝ))⁻¹ =
        (2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) := inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (mul_pos zero_lt_two (hd_pos i)).ne', one_smul, Matrix.mul_one])
    exact (posDef_inv_sub_iff_sub_inv (PosDef.one.smul (mul_pos zero_lt_two (hd_pos i)))
      (hR_pos i)).mp (hinv_eq ▸ hR_ub i)
  have hdiff_pd : ((blockDiagProd Rhat)⁻¹ -
      (2 : ℝ) • (degreeMatrix A ⊗ₖ (1 : Matrix m m ℝ))).PosDef := by
    rw [blockDiagProd_inv_of_isUnit fun i ↦ (hR_pos i).isUnit,
      smul_degree_kron_eq_blockDiagProd, ← blockDiagProd_sub]
    exact posDef_blockDiagProd_iff.mpr hR_inv_gt
  simpa only [sub_add_sub_cancel] using
    hdiff_pd.add_posSemidef (kronLap_le_two_mul_kronDeg (m := m) hnn hsym)

/-- Generalized decentralized LMI condition for virtual-output strict passivity on undirected
strongly connected nonnegative graphs. -/
theorem prop1_decentralized_virtual_output_lmi [Nontrivial V] {A : Matrix V V ℝ}
    (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm) (hconn : A.IsStronglyConnected)
    {Qhat Rhat : V → Matrix m m ℝ} (hQ_pos : ∀ i, (Qhat i).PosDef)
    (hR_pos : ∀ i, (Rhat i).PosDef)
    (hR_ub : ∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - Rhat i).PosDef) :
    let L := A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)
    (L - Lᵀ * blockDiagProd Rhat * L + blockDiagProd Qhat).PosDef := by
  intro L; have hL_psd : L.PosSemidef := posSemidef_kronecker_one (laplacian_posSemidef hnn hsym)
  have hL_sym : L.IsSymm := isSymm_kronecker (laplacian_isSymm hsym) isSymm_one
  have hRblk_pos : (blockDiagProd Rhat).PosDef := posDef_blockDiagProd_iff.mpr hR_pos
  let _ : Invertible (blockDiagProd Rhat) := hRblk_pos.isUnit.invertible
  have hblk_psd : (fromBlocks L L Lᵀ (blockDiagProd Rhat)⁻¹).PosSemidef := by
    rw [hL_sym.eq]; exact posSemidef_fromBlocks_of_ge (by simpa using PosSemidef.zero)
      (posDef_inv_blockDiagProd_sub_kronLap hnn hsym hconn hR_pos hR_ub).posSemidef hL_psd
  have hschur : (L - Lᵀ * blockDiagProd Rhat * L).PosSemidef := by
    have hs := (posSemidef_fromBlocks₂₂_iff (A := L) (B := L) hRblk_pos.inv).mp hblk_psd
    rw [inv_inv_of_invertible, hL_sym.eq] at hs; simpa [hL_sym.eq] using hs
  rw [add_comm]; exact (posDef_blockDiagProd_iff.mpr hQ_pos).add_posSemidef hschur
end LinearVirtualPassivity

/-! ### 4. Nonlinear Dissipative Network Stability and Structural Remarks -/

section NonlinearNetworkStability
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {n : V → Type*} [∀ i, Fintype (n i)]
variable {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]

omit [(i : V) → Fintype (n i)] in
private lemma coupled_qsr_zsd {f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)}
    {h : ∀ i : V, (n i → ℝ) → (p → ℝ)} {H : Matrix (V × m) (V × p) ℝ}
    {Q : V → Matrix p p ℝ} {S : V → Matrix p m ℝ} {R : V → Matrix m m ℝ}
    (hLMI : (-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × p) (V × p) ℝ) H)).PosDef)
    (hZSD : ∀ i, IsZeroStateDetectable (f i) (h i)) (z : ∀ i : V, n i → ℝ)
    (hWk : ∀ k : ℕ, stackedOutput h ((coupledNetworkDynamics f h H)^[k] z) ⬝ᵥ
      ((-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
        fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
        fromRows (1 : Matrix (V × p) (V × p) ℝ) H)) *ᵥ
          stackedOutput h ((coupledNetworkDynamics f h H)^[k] z)) = 0) :
    Tendsto (fun k : ℕ ↦ (coupledNetworkDynamics f h H)^[k] z) atTop (𝓝 0) :=
  isZeroStateDetectable_coupled_zero_input H hZSD _
    (fun k ↦ Function.iterate_succ_apply' _ k z) fun k ↦ by
      by_contra hne; exact (hLMI.dotProduct_mulVec_pos hne).ne' (hWk k)

omit [(i : V) → Fintype (n i)] in
private lemma coupled_qsr_W_nonneg (h : ∀ i : V, (n i → ℝ) → (p → ℝ))
    {H : Matrix (V × m) (V × p) ℝ} {Q : V → Matrix p p ℝ} {S : V → Matrix p m ℝ}
    {R : V → Matrix m m ℝ} (hLMI : (-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × p) (V × p) ℝ) H)).PosDef) (x : ∀ i : V, n i → ℝ) :
    0 ≤ stackedOutput h x ⬝ᵥ ((-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × p) (V × p) ℝ) H)) *ᵥ stackedOutput h x) := by
  have h0 := hLMI.posSemidef.dotProduct_mulVec_nonneg (stackedOutput h x)
  rwa [star_trivial] at h0

/-- Network Lyapunov stability under local `(Qᵢ, Sᵢ, Rᵢ)`-dissipativity with continuous positive
definite storage functions and the global interconnection LMI. -/
theorem thm1_network_lyapunov_stable (f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ))
    (h : ∀ i : V, (n i → ℝ) → (p → ℝ)) (H : Matrix (V × m) (V × p) ℝ)
    (𝒳 : ∀ i : V, Set (n i → ℝ)) (Q : V → Matrix p p ℝ) (S : V → Matrix p m ℝ)
    (R : V → Matrix m m ℝ) (V_store : ∀ i : V, (n i → ℝ) → ℝ)
    (hSys : ∀ i, IsAdmissibleDTSys (f i) (h i)) (h𝒳 : ∀ i, 𝒳 i ∈ 𝓝 (0 : n i → ℝ))
    (hV_pd : ∀ i, IsPosDefFun (𝒳 i) (V_store i)) (hV_cont : ∀ i, ContinuousOn (V_store i) (𝒳 i))
    (hDiss : ∀ i, ∀ xi ∈ 𝒳 i, ∀ ui,
      V_store i (f i xi ui) - V_store i xi ≤ qsrSupply (Q i) (S i) (R i) (h i xi) ui)
    (hLMI : (-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × p) (V × p) ℝ) H)).PosDef) :
    Dynamics.IsDiscreteLyapunovStable (coupledNetworkDynamics f h H) 0 := by
  have hV_dec : ∀ x ∈ Set.pi Set.univ 𝒳,
      (∑ i, V_store i (coupledNetworkDynamics f h H x i)) ≤ ∑ i, V_store i (x i) := fun x hx ↦ by
    have hq := coupledNetwork_qsr_dissipation_ineq (H := H) hDiss hx
    have hnn := coupled_qsr_W_nonneg h hLMI x; linarith
  exact isDiscreteLyapunovStable_of_lyapunov (set_pi_mem_nhds Set.finite_univ fun i _ ↦ h𝒳 i)
    (continuous_coupledNetworkDynamics H hSys).continuousAt
    (coupledNetworkDynamics_zero H (fun i ↦ (hSys i).f_zero) (fun i ↦ (hSys i).h_zero))
    (isPosDefFun_pi_sum hV_pd) (continuousOn_finsetSum _ fun i _ ↦
      (hV_cont i).comp (continuous_apply i).continuousOn fun x hx ↦ hx i (mem_univ i)) hV_dec

/-- Network local asymptotic stability under local `(Qᵢ, Sᵢ, Rᵢ)`-dissipativity, zero-state
detectability of all subsystems, and the global interconnection LMI. -/
theorem thm1_network_asymptotically_stable (f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ))
    (h : ∀ i : V, (n i → ℝ) → (p → ℝ)) (H : Matrix (V × m) (V × p) ℝ)
    (𝒳 : ∀ i : V, Set (n i → ℝ)) (Q : V → Matrix p p ℝ) (S : V → Matrix p m ℝ)
    (R : V → Matrix m m ℝ) (V_store : ∀ i : V, (n i → ℝ) → ℝ)
    (hSys : ∀ i, IsAdmissibleDTSys (f i) (h i)) (h𝒳 : ∀ i, 𝒳 i ∈ 𝓝 (0 : n i → ℝ))
    (hV_pd : ∀ i, IsPosDefFun (𝒳 i) (V_store i)) (hV_cont : ∀ i, ContinuousOn (V_store i) (𝒳 i))
    (hDiss : ∀ i, ∀ xi ∈ 𝒳 i, ∀ ui,
      V_store i (f i xi ui) - V_store i xi ≤ qsrSupply (Q i) (S i) (R i) (h i xi) ui)
    (hLMI : (-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × p) (V × p) ℝ) H)).PosDef)
    (hZSD : ∀ i, IsZeroStateDetectable (f i) (h i)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (coupledNetworkDynamics f h H) 0 := by
  let Vtot : (∀ i : V, n i → ℝ) → ℝ := fun x ↦ ∑ i, V_store i (x i)
  have hV_cont_tot : ContinuousOn Vtot (Set.pi Set.univ 𝒳) := continuousOn_finsetSum _ fun i _ ↦
    (hV_cont i).comp (continuous_apply i).continuousOn fun x hx ↦ hx i (mem_univ i)
  exact isDiscreteLocallyAsymptoticallyStable_of_lyapunov (V := Vtot)
    (continuous_coupledNetworkDynamics H hSys)
    (coupledNetworkDynamics_zero H (fun i ↦ (hSys i).f_zero) (fun i ↦ (hSys i).h_zero))
    (set_pi_mem_nhds Set.finite_univ fun i _ ↦ h𝒳 i) (isPosDefFun_pi_sum hV_pd) hV_cont_tot
    (fun x _ ↦ coupled_qsr_W_nonneg h hLMI x)
    (fun x hx ↦ coupledNetwork_qsr_dissipation_ineq (H := H) hDiss hx)
    (fun z _ hWk ↦ coupled_qsr_zsd hLMI hZSD z hWk)

/-- Global asymptotic stability for globally `(Qᵢ, Sᵢ, Rᵢ)`-dissipative zero-state detectable
subsystems with radially unbounded continuous positive definite storage functions. -/
theorem cor1_network_globally_asymptotically_stable
    (f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ)) (h : ∀ i : V, (n i → ℝ) → (p → ℝ))
    (H : Matrix (V × m) (V × p) ℝ) (Q : V → Matrix p p ℝ) (S : V → Matrix p m ℝ)
    (R : V → Matrix m m ℝ) (V_store : ∀ i : V, (n i → ℝ) → ℝ)
    (hSys : ∀ i, IsAdmissibleDTSys (f i) (h i)) (hV_pd : ∀ i, IsPosDefFun Set.univ (V_store i))
    (hV_cont : ∀ i, Continuous (V_store i)) (hV_rad : ∀ i, IsRadiallyUnbounded (V_store i))
    (hDiss : ∀ i, ∀ xi : n i → ℝ, ∀ ui,
      V_store i (f i xi ui) - V_store i xi ≤ qsrSupply (Q i) (S i) (R i) (h i xi) ui)
    (hLMI : (-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × p) (V × p) ℝ) H)).PosDef)
    (hZSD : ∀ i, IsZeroStateDetectable (f i) (h i)) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (coupledNetworkDynamics f h H) Set.univ 0 := by
  let Vtot : (∀ i : V, n i → ℝ) → ℝ := fun x ↦ ∑ i, V_store i (x i)
  have hpi : Set.pi Set.univ (fun i : V ↦ (Set.univ : Set (n i → ℝ))) = Set.univ := by ext; simp
  have hV_cont_tot : Continuous Vtot :=
    continuous_finsetSum _ fun i _ ↦ (hV_cont i).comp (continuous_apply i)
  exact isDiscreteGloballyAsymptoticallyStableIn_univ_of_lyapunov (V := Vtot)
    (continuous_coupledNetworkDynamics H hSys)
    (coupledNetworkDynamics_zero H (fun i ↦ (hSys i).f_zero) (fun i ↦ (hSys i).h_zero))
    (hpi ▸ isPosDefFun_pi_sum hV_pd) hV_cont_tot
    (isRadiallyUnbounded_pi_sum (fun i x ↦ (hV_pd i).isPosSemidefFun.nonneg (mem_univ x)) hV_rad)
    (fun x ↦ coupled_qsr_W_nonneg h hLMI x)
    (fun x ↦ coupledNetwork_qsr_dissipation_ineq (H := H) (𝒳 := fun _ ↦ Set.univ)
      (fun i xi _ ui ↦ hDiss i xi ui) (fun _ _ ↦ mem_univ _))
    (fun z hWk ↦ coupled_qsr_zsd hLMI hZSD z hWk)

/-- Conical combination storage `Ṽ(x) = ∑ᵢ σᵢ Vᵢ(xᵢ)` (`σᵢ > 0`) scales the `(Qᵢ, Sᵢ, Rᵢ)`
matrices and yields local asymptotic stability under the scaled global LMI. -/
theorem thm1_network_conical_combination (f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ))
    (h : ∀ i : V, (n i → ℝ) → (p → ℝ)) (H : Matrix (V × m) (V × p) ℝ)
    (𝒳 : ∀ i : V, Set (n i → ℝ)) (Q : V → Matrix p p ℝ) (S : V → Matrix p m ℝ)
    (R : V → Matrix m m ℝ) (V_store : ∀ i : V, (n i → ℝ) → ℝ) (σ : V → ℝ)
    (hσ : ∀ i, 0 < σ i) (hSys : ∀ i, IsAdmissibleDTSys (f i) (h i))
    (h𝒳 : ∀ i, 𝒳 i ∈ 𝓝 (0 : n i → ℝ)) (hV_pd : ∀ i, IsPosDefFun (𝒳 i) (V_store i))
    (hV_cont : ∀ i, ContinuousOn (V_store i) (𝒳 i))
    (hDiss : ∀ i, ∀ xi ∈ 𝒳 i, ∀ ui,
      V_store i (f i xi ui) - V_store i xi ≤ qsrSupply (Q i) (S i) (R i) (h i xi) ui)
    (hLMI : (-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd (fun i ↦ σ i • Q i)) (blockDiagProd (fun i ↦ σ i • S i))
        (blockDiagProd (fun i ↦ σ i • S i))ᵀ (blockDiagProd (fun i ↦ σ i • R i)) *
      fromRows (1 : Matrix (V × p) (V × p) ℝ) H)).PosDef)
    (hZSD : ∀ i, IsZeroStateDetectable (f i) (h i)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (coupledNetworkDynamics f h H) 0 := by
  refine thm1_network_asymptotically_stable f h H 𝒳 (fun i ↦ σ i • Q i)
    (fun i ↦ σ i • S i) (fun i ↦ σ i • R i) (fun i x ↦ σ i * V_store i x) hSys h𝒳
    (fun i ↦ ⟨(hV_pd i).zero_mem, by simp [(hV_pd i).map_zero],
      fun x hx hne ↦ mul_pos (hσ i) ((hV_pd i).pos hx hne)⟩)
    (fun i ↦ continuousOn_const.mul (hV_cont i)) (fun i xi hxi ui ↦ ?_) hLMI hZSD
  have hmul := mul_le_mul_of_nonneg_left (hDiss i xi hxi ui) (hσ i).le
  rw [mul_sub] at hmul; refine hmul.trans_eq ?_
  simp only [qsrSupply_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- Any compact forward-invariant sublevel set `Θ = {x ∈ Π 𝒳ᵢ | ∑ᵢ Vᵢ(xᵢ) ≤ γ}` is contained in
the region of attraction of the origin under the hypotheses of network asymptotic stability. -/
theorem remark4_sublevel_roa_attraction (f : ∀ i : V, (n i → ℝ) → (m → ℝ) → (n i → ℝ))
    (h : ∀ i : V, (n i → ℝ) → (p → ℝ)) (H : Matrix (V × m) (V × p) ℝ)
    (𝒳 : ∀ i : V, Set (n i → ℝ)) (Q : V → Matrix p p ℝ) (S : V → Matrix p m ℝ)
    (R : V → Matrix m m ℝ) (V_store : ∀ i : V, (n i → ℝ) → ℝ) (γ : ℝ)
    (hSys : ∀ i, IsAdmissibleDTSys (f i) (h i)) (h𝒳 : ∀ i, 𝒳 i ∈ 𝓝 (0 : n i → ℝ))
    (hV_pd : ∀ i, IsPosDefFun (𝒳 i) (V_store i)) (hV_cont : ∀ i, ContinuousOn (V_store i) (𝒳 i))
    (hDiss : ∀ i, ∀ xi ∈ 𝒳 i, ∀ ui,
      V_store i (f i xi ui) - V_store i xi ≤ qsrSupply (Q i) (S i) (R i) (h i xi) ui)
    (hLMI : (-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × p) (V × p) ℝ) H)).PosDef)
    (hZSD : ∀ i, IsZeroStateDetectable (f i) (h i))
    (hΘ_cpt : IsCompact {x ∈ Set.pi Set.univ 𝒳 | ∑ i, V_store i (x i) ≤ γ})
    (hΘ_inv : ∀ x ∈ {x ∈ Set.pi Set.univ 𝒳 | ∑ i, V_store i (x i) ≤ γ},
      coupledNetworkDynamics f h H x ∈ {x ∈ Set.pi Set.univ 𝒳 | ∑ i, V_store i (x i) ≤ γ}) :
    ∀ x₀ ∈ {x ∈ Set.pi Set.univ 𝒳 | ∑ i, V_store i (x i) ≤ γ},
      Tendsto (fun k : ℕ ↦ (coupledNetworkDynamics f h H)^[k] x₀) atTop (𝓝 0) := by
  let Vtot : (∀ i : V, n i → ℝ) → ℝ := fun x ↦ ∑ i, V_store i (x i)
  have hV_cont_tot : ContinuousOn Vtot (Set.pi Set.univ 𝒳) := continuousOn_finsetSum _ fun i _ ↦
    (hV_cont i).comp (continuous_apply i).continuousOn fun x hx ↦ hx i (mem_univ i)
  exact fun x₀ hx₀ ↦ tendsto_zero_of_isCompact_invariant_lyapunov (V := Vtot)
    (continuous_coupledNetworkDynamics H hSys) (set_pi_mem_nhds Set.finite_univ fun i _ ↦ h𝒳 i)
    (sep_subset _ _) hΘ_cpt hΘ_inv (isPosDefFun_pi_sum hV_pd) hV_cont_tot
    (fun x _ ↦ coupled_qsr_W_nonneg h hLMI x)
    (fun x hx ↦ coupledNetwork_qsr_dissipation_ineq (H := H) hDiss hx)
    (fun z _ hWk ↦ coupled_qsr_zsd hLMI hZSD z hWk) hx₀

/-- Trivial decomposition obstruction: when `Rᵢ ⪰ 0`, the full block matrix
`fromBlocks Q S Sᵀ R` cannot be negative definite. -/
theorem not_neg_posDef_qsrBlock_of_posSemidef_R {V' m' p' : Type*}
    [DecidableEq V'] [Nonempty V'] [Nonempty m']
    (Q : V' → Matrix p' p' ℝ) (S : V' → Matrix p' m' ℝ) {R : V' → Matrix m' m' ℝ}
    (hR : ∀ i, (R i).PosSemidef) : ¬ (-(fromBlocks (blockDiagProd Q) (blockDiagProd S)
      (blockDiagProd S)ᵀ (blockDiagProd R))).PosDef := by
  intro hneg; obtain ⟨i₀⟩ := ‹Nonempty V'›; obtain ⟨a₀⟩ := ‹Nonempty m'›
  have hdiag := hneg.diag_pos (i := Sum.inr (i₀, a₀)); have hnn := (hR i₀).diag_nonneg (i := a₀)
  simp only [Matrix.neg_apply, fromBlocks_apply₂₂, blockDiagProd_apply, ↓reduceIte] at hdiag
  linarith

/-- Necessary QMI condition for the interconnection inequality when `R ≻ 0`. -/
theorem qmi_necessary_cond_of_posDef_R {pN mN : Type*} [Fintype pN] [Fintype mN] [DecidableEq pN]
    [DecidableEq mN] {Q : Matrix pN pN ℝ} {S : Matrix pN mN ℝ} {R : Matrix mN mN ℝ}
    (H : Matrix mN pN ℝ) (hR : R.PosDef) (hLMI : (-((fromRows (1 : Matrix pN pN ℝ) H)ᵀ *
      fromBlocks Q S Sᵀ R * fromRows (1 : Matrix pN pN ℝ) H)).PosDef) :
    (S * R⁻¹ * Sᵀ - Q).PosDef := by
  have hcomp : -((fromRows (1 : Matrix pN pN ℝ) H)ᵀ * fromBlocks Q S Sᵀ R *
      fromRows (1 : Matrix pN pN ℝ) H) =
      (S * R⁻¹ * Sᵀ - Q) - (H + R⁻¹ * Sᵀ)ᵀ * R * (H + R⁻¹ * Sᵀ) := by
    have hRinv_sym : (R⁻¹).IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.inv.isHermitian
    have hRR : R * R⁻¹ = 1 := mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
    have hRinvR : R⁻¹ * R = 1 := nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
    have hRHS : (H + R⁻¹ * Sᵀ)ᵀ * R * (H + R⁻¹ * Sᵀ) =
        Hᵀ * R * H + S * H + Hᵀ * Sᵀ + S * R⁻¹ * Sᵀ := by
      rw [transpose_add, transpose_mul, transpose_transpose, hRinv_sym.eq, Matrix.add_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc S R⁻¹ R, hRinvR,
        Matrix.mul_one, Matrix.mul_assoc Hᵀ R (R⁻¹ * Sᵀ), ← Matrix.mul_assoc R R⁻¹ Sᵀ, hRR,
        Matrix.one_mul]; simp only [Matrix.mul_assoc]; abel
    rw [fromRows_one_transpose_mul_fromBlocks, hRHS]; abel
  rw [hcomp] at hLMI; simpa only [sub_add_cancel] using
    hLMI.add_posSemidef (posSemidef_transpose_mul_mul hR.posSemidef (H + R⁻¹ * Sᵀ))

/-- Under zero interconnection (`H = 0`), the global LMI reduces to `(-Q).PosDef`. -/
theorem lmi_global_zero_coupling_iff {pN mN : Type*} [Fintype pN] [Fintype mN] [DecidableEq pN]
    (Q : Matrix pN pN ℝ) (S : Matrix pN mN ℝ) (R : Matrix mN mN ℝ) :
    (-((fromRows (1 : Matrix pN pN ℝ) (0 : Matrix mN pN ℝ))ᵀ * fromBlocks Q S Sᵀ R *
      fromRows (1 : Matrix pN pN ℝ) (0 : Matrix mN pN ℝ))).PosDef ↔ (-Q).PosDef := by
  rw [fromRows_one_transpose_mul_fromBlocks]; simp

/-- Under symmetric two-system feedback `H = fromBlocks 0 1 1 0`, the global LMI reduces to
`(-fromBlocks (Q₁ + R₂) (S₁ + S₂ᵀ) (S₁ᵀ + S₂) (R₁ + Q₂)).PosDef`. -/
theorem lmi_global_two_feedback_iff {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₁]
    [DecidableEq m₂] (Q₁ : Matrix m₁ m₁ ℝ) (S₁ : Matrix m₁ m₂ ℝ) (R₁ : Matrix m₂ m₂ ℝ)
    (Q₂ : Matrix m₂ m₂ ℝ) (S₂ : Matrix m₂ m₁ ℝ) (R₂ : Matrix m₁ m₁ ℝ) :
    let H : Matrix (m₂ ⊕ m₁) (m₁ ⊕ m₂) ℝ := fromBlocks 0 1 1 0
    (-((fromRows (1 : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) H)ᵀ *
      fromBlocks (fromBlocks Q₁ 0 0 Q₂) (fromBlocks S₁ 0 0 S₂)
        (fromBlocks S₁ 0 0 S₂)ᵀ (fromBlocks R₁ 0 0 R₂) *
      fromRows (1 : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ) H)).PosDef ↔
      (-(fromBlocks (Q₁ + R₂) (S₁ + S₂ᵀ) (S₁ᵀ + S₂) (R₁ + Q₂))).PosDef := by
  intro H; rw [fromRows_one_transpose_mul_fromBlocks]
  rw [show fromBlocks Q₁ 0 0 Q₂ + fromBlocks S₁ 0 0 S₂ * H + Hᵀ * (fromBlocks S₁ 0 0 S₂)ᵀ +
      Hᵀ * fromBlocks R₁ 0 0 R₂ * H =
      fromBlocks (Q₁ + R₂) (S₁ + S₂ᵀ) (S₁ᵀ + S₂) (R₁ + Q₂) by
    simp only [H, fromBlocks_transpose, transpose_zero, transpose_one, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
    rw [fromBlocks_add, fromBlocks_add, fromBlocks_add]; congr 1 <;> abel]
end NonlinearNetworkStability

/-! ### 5. Non-Degenerate Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Non-degenerate `Fin 2` counterexample (Schur-stable, stabilizable, and detectable linear plant
`A = G = C = (1/2) I_2`) separating `linearPassivityKYP` and `literalPassivityKYP` in both
directions (`D₁ = 2 I_2` passive yet literal LMI infeasible for every `P ⪰ 0`; `D₂ = -2 I_2`
strictly feasible for `literalPassivityKYP` at `P = I_2` yet not passive for any storage `V`). -/
theorem literalPassivityKYP_fin2_nondegenerate_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • 1
    A.IsSchurStable ∧ Matrix.IsStabilizable A G ∧ Matrix.IsDetectable A C ∧
      (-linearPassivityKYP A G C D₁ 1).PosDef ∧
      IsPassiveWithFeedthrough (fun x u ↦ A *ᵥ x + G *ᵥ u) (fun x u ↦ C *ᵥ x + D₁ *ᵥ u) ∧
      (∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosSemidef →
        ¬ (-literalPassivityKYP A G C D₁ P).PosSemidef) ∧
      (-literalPassivityKYP A G C D₂ 1).PosDef ∧
      ¬ IsPassiveWithFeedthrough (fun x u ↦ A *ᵥ x + G *ᵥ u) (fun x u ↦ C *ᵥ x + D₂ *ᵥ u) := by
  intro A G C D₁ D₂
  have hSchur : A.IsSchurStable := isSchurStable_smul_one (by norm_num)
  have hkyp₁ : (-linearPassivityKYP A G C D₁ 1).PosDef := by
    have heq : -linearPassivityKYP A G C D₁ 1 =
        fromBlocks ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ((7 / 4 : ℝ) • 1) := by
      rw [linearPassivityKYP_def, fromBlocks_neg]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        norm_num [A, G, C, D₁, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    exact posDef_fromBlocks₁₁_iff.mpr ⟨PosDef.one.smul (by norm_num),
      by simpa using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul (by norm_num)⟩
  have hpass₁ : IsPassiveWithFeedthrough (fun x u ↦ A *ᵥ x + G *ᵥ u)
      (fun x u ↦ C *ᵥ x + D₁ *ᵥ u) := by
    have hle := (quadratic_passivity_iff_posSemidef_neg_linearPassivityKYP A G C D₁ isSymm_one).mpr
      hkyp₁.posSemidef
    rw [isPassiveWithFeedthrough_iff]
    exact ⟨fun x ↦ x ⬝ᵥ x,
      by simpa only [one_mulVec] using (posDef_isPosDefFun_quad PosDef.one).isPosSemidefFun,
      fun x u ↦ by simpa only [one_mulVec] using hle x u⟩
  have hnot_lit₁ : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosSemidef →
      ¬ (-literalPassivityKYP A G C D₁ P).PosSemidef := fun P hP hlit ↦ by
    have hdiag := hlit.diag_nonneg (i := Sum.inr 0)
    have hGPG : 0 ≤ (Gᵀ * P * G) 0 0 := (hP.conjTranspose_mul_mul_same G).diag_nonneg (i := 0)
    rw [literalPassivityKYP_def] at hdiag
    simp only [D₁, Matrix.neg_apply, fromBlocks_apply₂₂, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
    linarith
  have hlit₂ : (-literalPassivityKYP A G C D₂ 1).PosDef := by
    have heq : -literalPassivityKYP A G C D₂ 1 =
        fromBlocks ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ((7 / 4 : ℝ) • 1) := by
      rw [literalPassivityKYP_def, fromBlocks_neg]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        norm_num [A, G, C, D₂, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]
    exact posDef_fromBlocks₁₁_iff.mpr ⟨PosDef.one.smul (by norm_num),
      by simpa using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul (by norm_num)⟩
  have hnot_pass₂ : ¬ IsPassiveWithFeedthrough (fun x u ↦ A *ᵥ x + G *ᵥ u)
      (fun x u ↦ C *ᵥ x + D₂ *ᵥ u) := by
    rw [isPassiveWithFeedthrough_iff]
    rintro ⟨V, hVpsd, hle⟩
    have h01 := hle 0 ![1, 0]
    have hnn : 0 ≤ V ((A *ᵥ 0 + G *ᵥ ![1, 0])) := hVpsd.nonneg (mem_univ _)
    rw [hVpsd.map_zero, sub_zero] at h01
    have hdot : (C *ᵥ (0 : Fin 2 → ℝ) + D₂ *ᵥ ![1, 0]) ⬝ᵥ ![1, 0] = -2 := by
      norm_num [C, D₂, dotProduct, mulVec, Fin.sum_univ_two]
    rw [hdot] at h01; linarith
  exact ⟨hSchur, hSchur.isStabilizable G, hSchur.isDetectable C, hkyp₁, hpass₁, hnot_lit₁,
    hlit₂, hnot_pass₂⟩

/-- Non-degenerate `Fin 2` counterexample for the QMI necessary condition (`Sᵀ R† S - Q ≻ 0` vs
`S R⁻¹ Sᵀ - Q ≻ 0`): `(A, G, C) = (0, 0, I_2)` admits PD quadratic `(Q, S, R)` storage and `H = -Sᵀ`
satisfies the strict global interconnection LMI with `(S * R⁻¹ * Sᵀ - Q).PosDef`, whereas neither
`Sᵀ * R.pinv * S - Q` nor `Sᵀ * R⁻¹ * S - Q` is positive definite. -/
theorem qmi_literal_transpose_counterexample :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, 1 / 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2, 0]]
    let H : Matrix (Fin 2) (Fin 2) ℝ := -Sᵀ
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let G : Matrix (Fin 2) (Fin 2) ℝ := 0
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    R.PosDef ∧ HasPDQuadraticQSRStorage A G C Q S R ∧
      (-((fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) H)ᵀ * fromBlocks Q S Sᵀ R *
        fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) H)).PosDef ∧
      (S * R⁻¹ * Sᵀ - Q).PosDef ∧
      ¬ (Sᵀ * R.pinv * S - Q).PosDef ∧ ¬ (Sᵀ * R⁻¹ * S - Q).PosDef := by
  intro R Q S H A G C
  have hQs : Q.IsSymm := isSymm_diagonal _
  have hRs : R.IsSymm := isSymm_one
  have hQSR : HasPDQuadraticQSRStorage A G C Q S R := by
    refine ⟨hQs, hRs, (5 : ℝ) • 1, PosDef.one.smul (by norm_num), ?_⟩
    rw [← quadratic_qsr_iff_posSemidef_neg_linearQSRKYP A G C S
      (isSymm_one.smul 5) hQs hRs]
    intro x u
    simp only [A, G, C, R, Q, S, zero_mulVec, add_zero, one_mulVec, qsrSupply_apply, dotProduct,
      mulVec, Fin.sum_univ_two, diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    nlinarith [sq_nonneg (u 0 + 2 * x 1), sq_nonneg (u 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hLMI : (-((fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) H)ᵀ * fromBlocks Q S Sᵀ R *
      fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) H)).PosDef := by
    have heq : -((fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) H)ᵀ * fromBlocks Q S Sᵀ R *
        fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) H) = Matrix.diagonal ![2, 7 / 2] := by
      rw [fromRows_one_transpose_mul_fromBlocks]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Q, S, R, H, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Function.swap, Matrix.vecHead, Matrix.vecTail]
    rw [heq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSRS : (S * R⁻¹ * Sᵀ - Q).PosDef := qmi_necessary_cond_of_posDef_R H PosDef.one hLMI
  have hnot_inv : ¬ (Sᵀ * R⁻¹ * S - Q).PosDef := fun hpd ↦ by
    have hd := hpd.diag_pos (i := 1)
    simp [S, R, Q, Matrix.mul_apply, Fin.sum_univ_two] at hd
    norm_num at hd
  have hnot_pinv : ¬ (Sᵀ * R.pinv * S - Q).PosDef := by
    simpa only [R, pinv_one, inv_one] using hnot_inv
  exact ⟨PosDef.one, hQSR, hLMI, hSRS, hnot_pinv, hnot_inv⟩

/-- Non-degenerate `(Fin 1, Fin 2)` counterexample for the swapped inertia tuple
`(p, 0, n) = (2, 0, 1)` in the non-strict Dualization Lemma: `fromBlocks 1 0 0 (-I_2)` is symmetric
and invertible with inertia `(2, 0, 1)`, and no symmetric invertible `fromBlocks A B Bᵀ C` on
`(Fin 1, Fin 2)` with inertia `(2, 0, 1)` can satisfy the primal non-strict dualization
hypotheses. -/
theorem dualization_swapped_inertia_counterexample :
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₀ : Matrix (Fin 1) (Fin 2) ℝ := 0
    let C₀ : Matrix (Fin 2) (Fin 2) ℝ := -1
    (fromBlocks A₀ B₀ B₀ᵀ C₀).IsSymm ∧ IsUnit (fromBlocks A₀ B₀ B₀ᵀ C₀) ∧
      matrixInertia (fromBlocks A₀ B₀ B₀ᵀ C₀) = (2, 0, 1) ∧
      ∀ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
        (C : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 1) ℝ),
        A.IsSymm → C.IsSymm → IsUnit (fromBlocks A B Bᵀ C) →
        matrixInertia (fromBlocks A B Bᵀ C) = (2, 0, 1) →
        ¬ ((-((fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) M)ᵀ * fromBlocks A B Bᵀ C *
          fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) M)).PosSemidef ∧ C.PosSemidef) := by
  intro A₀ B₀ C₀
  have hsym : (fromBlocks A₀ B₀ B₀ᵀ C₀).IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_transpose, isSymm_one.eq]
    simp [A₀, C₀]
  have hunit : IsUnit (fromBlocks A₀ B₀ B₀ᵀ C₀) := by
    rw [isUnit_iff_isUnit_det]
    have hdet : (fromBlocks A₀ B₀ B₀ᵀ C₀).det = 1 := by
      rw [show B₀ = 0 from rfl, det_fromBlocks_zero₁₂, det_one, one_mul]
      simp [C₀, det_fin_two]
    rw [hdet]; exact isUnit_one
  have hin : matrixInertia (fromBlocks A₀ B₀ B₀ᵀ C₀) = (2, 0, 1) := by
    have hC0_neg : (-C₀).PosDef := by
      simpa [C₀] using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
    rw [haynsworth_inertia₁₁ B₀ C₀ isSymm_one isUnit_one,
      (posDef_iff_matrixInertia.mp (PosDef.one : A₀.PosDef)).2,
      show C₀ - B₀ᵀ * A₀⁻¹ * B₀ = C₀ by simp [B₀],
      (neg_posDef_iff_matrixInertia.mp hC0_neg).2]
    simp
  refine ⟨hsym, hunit, hin, fun A B C M hA hC hP hinP hL ↦ ?_⟩
  have h12 := matrixInertia_eq_of_dualization_lhs hA hC hP M hL
  rw [hinP] at h12
  simp at h12

/-- Counterexample showing that compactness of a sublevel set `Θ = {x ∈ Π 𝒳ᵢ | ∑ᵢ Vᵢ(xᵢ) ≤ γ}`
in Remark 4 (line 666) does not imply forward invariance or convergence to `0` in discrete time
without an explicit invariance hypothesis `hΘ_inv`: with `N = 1`, `H = 0`, `Q = -1`, `S = 0`,
`R = 0`, `𝒳 = closedBall 0 1`, `γ = 100`, all hypotheses of `remark4_sublevel_roa_attraction`
except `hΘ_inv` hold, yet `x₀ = 1 ∈ Θ` jumps to `-2` in one step and remains at `-2` forever. -/
theorem remark4_without_invariance_counterexample :
    let ϕ : ℝ → ℝ := fun t ↦ max (-2) (min 0 (min (2 * t + 2) (2 - 4 * t)))
    let f : ∀ _ : Fin 1, (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun _ x _ _ ↦ ϕ (x 0)
    let h : ∀ _ : Fin 1, (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x ↦ x
    let H : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
    let 𝒳 : ∀ _ : Fin 1, Set (Fin 1 → ℝ) := fun _ ↦ Metric.closedBall 0 1
    let Q : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let S : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let R : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let V_store : ∀ _ : Fin 1, (Fin 1 → ℝ) → ℝ := fun _ x ↦
      if 0 ≤ x 0 then 100 * (x 0) ^ 2
      else if -1 ≤ x 0 then (x 0) ^ 2
      else if -2 ≤ x 0 then (x 0 + 2) ^ 2
      else 0
    let Θ := {x ∈ Set.pi Set.univ 𝒳 | ∑ i, V_store i (x i) ≤ (100 : ℝ)}
    (∀ i, IsAdmissibleDTSys (f i) (h i)) ∧
      (∀ i, 𝒳 i ∈ 𝓝 (0 : Fin 1 → ℝ)) ∧
      (∀ i, IsPosDefFun (𝒳 i) (V_store i)) ∧
      (∀ i, ContinuousOn (V_store i) (𝒳 i)) ∧
      (∀ i, ∀ xi ∈ 𝒳 i, ∀ ui,
        V_store i (f i xi ui) - V_store i xi ≤ qsrSupply (Q i) (S i) (R i) (h i xi) ui) ∧
      (-((fromRows (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) H)ᵀ *
        fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
        fromRows (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) H)).PosDef ∧
      (∀ i, IsZeroStateDetectable (f i) (h i)) ∧
      IsCompact Θ ∧
      (∃ x₀ ∈ Θ, ¬ Tendsto (fun k : ℕ ↦ (coupledNetworkDynamics f h H)^[k] x₀) atTop (𝓝 0)) := by
  intro ϕ f h H 𝒳 Q S R V_store Θ
  have hϕ_lip : LipschitzWith 4 ϕ := by
    have h1 : LipschitzWith 4 (fun t : ℝ ↦ 2 * t + 2) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        have h2 : |2 * a + 2 - (2 * b + 2)| = 2 * |a - b| := by
          rw [show 2 * a + 2 - (2 * b + 2) = 2 * (a - b) by ring, abs_mul, abs_of_pos (by norm_num)]
        rw [h2]; norm_num; linarith [abs_nonneg (a - b)]
    have h2 : LipschitzWith 4 (fun t : ℝ ↦ 2 - 4 * t) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        rw [show 2 - 4 * a - (2 - 4 * b) = (-4) * (a - b) by ring, abs_mul]
        norm_num
    have h3 : LipschitzWith 4 (fun t : ℝ ↦ min (2 * t + 2) (2 - 4 * t)) := by
      simpa using h1.min h2
    have h4 : LipschitzWith 4 (fun t : ℝ ↦ min 0 (min (2 * t + 2) (2 - 4 * t))) := by
      simpa using (LipschitzWith.const 0).min h3
    simpa [ϕ] using (LipschitzWith.const (-2)).max h4
  have hSys : ∀ i, IsAdmissibleDTSys (f i) (h i) := fun _ ↦ by
    rw [isAdmissibleDTSys_iff]
    refine ⟨(LipschitzWith.of_dist_le_mul (K := 4) fun x y ↦ ?_).locallyLipschitz,
      by dsimp [h]; exact continuous_id, ?_, rfl⟩
    · rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
      intro _
      have hdx := hϕ_lip.dist_le_mul (x.1 0) (y.1 0)
      have h0 : dist (x.1 0) (y.1 0) ≤ dist x y := by
        have h1 : dist (x.1 0) (y.1 0) ≤ dist x.1 y.1 := by
          simpa [dist_eq_norm] using norm_le_pi_norm (x.1 - y.1) 0
        exact h1.trans (by rw [Prod.dist_eq]; exact le_max_left _ _)
      exact hdx.trans (mul_le_mul_of_nonneg_left h0 (by norm_num))
    · ext k; simp [f, ϕ]
  have h𝒳 : ∀ i, 𝒳 i ∈ 𝓝 (0 : Fin 1 → ℝ) := fun _ ↦ Metric.closedBall_mem_nhds 0 zero_lt_one
  have hV_pd : ∀ i, IsPosDefFun (𝒳 i) (V_store i) := fun _ ↦ by
    refine ⟨Metric.mem_closedBall_self zero_le_one, by simp [V_store], fun x hx hne ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hne (funext fun k ↦ by fin_cases k; exact h0)
    have hle : |x 0| ≤ 1 := by
      simpa [𝒳, Metric.mem_closedBall, dist_zero_right, Pi.norm_def] using hx
    rcases le_or_gt 0 (x 0) with hpos | hneg
    · simp only [V_store, hpos, ↓reduceIte]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx0)
    · have hge : -1 ≤ x 0 := (abs_le.mp hle).1
      simp only [V_store, not_le.mpr hneg, ↓reduceIte, hge]
      exact sq_pos_of_ne_zero hx0
  have hV_cont : ∀ i, ContinuousOn (V_store i) (𝒳 i) := fun _ ↦ by
    have hcont : Continuous (fun x : Fin 1 → ℝ ↦
        if 0 ≤ x 0 then 100 * (x 0) ^ 2 else (x 0) ^ 2) :=
      Continuous.if_le ((continuous_const.mul ((continuous_apply 0).pow 2)))
        ((continuous_apply 0).pow 2) continuous_const (continuous_apply 0)
        (fun x hx ↦ by simp [← hx])
    refine hcont.continuousOn.congr fun x hx ↦ ?_
    have hle : |x 0| ≤ 1 := by
      simpa [𝒳, Metric.mem_closedBall, dist_zero_right, Pi.norm_def] using hx
    by_cases h0 : 0 ≤ x 0
    · simp [V_store, h0]
    · simp [V_store, h0, (abs_le.mp hle).1]
  have hDiss : ∀ i, ∀ xi ∈ 𝒳 i, ∀ ui,
      V_store i (f i xi ui) - V_store i xi ≤ qsrSupply (Q i) (S i) (R i) (h i xi) ui := by
    intro _ xi hxi ui
    have hle : |xi 0| ≤ 1 := by
      simpa [𝒳, Metric.mem_closedBall, dist_zero_right, Pi.norm_def] using hxi
    have ⟨hlo, hhi⟩ := abs_le.mp hle
    have hqsr : qsrSupply (Q 0) (S 0) (R 0) (h 0 xi) ui = -(xi 0) ^ 2 := by
      simp [Q, S, R, h, qsrSupply_apply, dotProduct, mulVec, sq]
    rw [hqsr]
    simp only [f]
    rcases le_total (xi 0) (1 / 2) with hhalf | hhalf
    · have hϕ0 : ϕ (xi 0) = 0 := by
        dsimp [ϕ]
        have : 0 ≤ min (2 * xi 0 + 2) (2 - 4 * xi 0) := le_min (by linarith) (by linarith)
        rw [min_eq_left this]; norm_num
      rw [hϕ0]
      simp only [V_store, le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_sub]
      by_cases h0 : 0 ≤ xi 0
      · simp only [h0, ↓reduceIte]; nlinarith [sq_nonneg (xi 0)]
      · simp only [h0, ↓reduceIte, hlo]; nlinarith
    · have hϕ_eq : ϕ (xi 0) = 2 - 4 * xi 0 := by
        dsimp [ϕ]
        have h1 : 2 - 4 * xi 0 ≤ 2 * xi 0 + 2 := by linarith
        have h2 : 2 - 4 * xi 0 ≤ 0 := by linarith
        have h3 : -2 ≤ 2 - 4 * xi 0 := by linarith
        rw [min_eq_right h1, min_eq_right h2, max_eq_right h3]
      have hϕ_lo : -2 ≤ ϕ (xi 0) := by linarith
      have hϕ_hi : ϕ (xi 0) ≤ 0 := by linarith
      have hV_post : V_store 0 (fun _ ↦ ϕ (xi 0)) ≤ 1 := by
        simp only [V_store]
        by_cases h0 : 0 ≤ ϕ (xi 0)
        · have : ϕ (xi 0) = 0 := le_antisymm hϕ_hi h0
          simp [this]
        · by_cases h1 : -1 ≤ ϕ (xi 0)
          · simp only [h0, ↓reduceIte, h1]; nlinarith
          · simp only [h0, ↓reduceIte, h1, hϕ_lo]; nlinarith
      have h0 : 0 ≤ xi 0 := by linarith
      simp only [V_store, h0, ↓reduceIte] at hV_post ⊢
      nlinarith
  have hLMI : (-((fromRows (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) H)).PosDef := by
    rw [fromRows_one_transpose_mul_fromBlocks]
    have heq : -(blockDiagProd Q + blockDiagProd S * H + Hᵀ * (blockDiagProd S)ᵀ +
        Hᵀ * blockDiagProd R * H) = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i; fin_cases j; fin_cases a; fin_cases b
      simp [Q, S, R, H]
    rw [heq]; exact PosDef.one
  have hZSD : ∀ i, IsZeroStateDetectable (f i) (h i) := fun _ x _ hh ↦ by
    have : x = 0 := funext fun k ↦ hh k
    rw [this]; exact tendsto_const_nhds
  have hΘ_eq : Θ = Set.pi Set.univ 𝒳 := by
    ext x
    simp only [Θ, Set.mem_sep_iff, and_iff_left_iff_imp, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    intro hx
    have hle : |x 0 0| ≤ 1 := by
      have := hx 0 (mem_univ 0)
      simpa [𝒳, Metric.mem_closedBall, dist_zero_right, Pi.norm_def] using this
    have ⟨hlo, hhi⟩ := abs_le.mp hle
    by_cases h0 : 0 ≤ x 0 0
    · simp only [V_store, h0, ↓reduceIte]; nlinarith
    · simp only [V_store, h0, ↓reduceIte, hlo]; nlinarith
  have hΘ_cpt : IsCompact Θ := by
    rw [hΘ_eq]; exact isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  refine ⟨hSys, h𝒳, hV_pd, hV_cont, hDiss, hLMI, hZSD, hΘ_cpt, ?_⟩
  let x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hx₀ : x₀ ∈ Θ := by
    rw [hΘ_eq]; intro _ _; simp [𝒳, Metric.mem_closedBall, dist_zero_right, Pi.norm_def, x₀]
  refine ⟨x₀, hx₀, fun htend ↦ ?_⟩
  have hstep1 : coupledNetworkDynamics f h H x₀ = fun _ _ ↦ -2 := by
    ext i a; fin_cases i; fin_cases a
    simp [coupledNetworkDynamics_apply, f, ϕ, x₀]; norm_num
  have hfix : coupledNetworkDynamics f h H (fun _ _ ↦ -2) = fun _ _ ↦ -2 := by
    ext i a; fin_cases i; fin_cases a
    simp [coupledNetworkDynamics_apply, f, ϕ]; norm_num
  have hiter : ∀ k : ℕ, (coupledNetworkDynamics f h H)^[k + 1] x₀ = fun _ _ ↦ -2 := by
    intro k; induction k with
    | zero => simpa using hstep1
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hlim : Tendsto (fun k : ℕ ↦ (coupledNetworkDynamics f h H)^[k + 1] x₀) atTop (𝓝 0) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hconst : Tendsto (fun _ : ℕ ↦ (fun _ _ : Fin 1 ↦ (-2 : ℝ))) atTop (𝓝 0) := by
    simpa [hiter] using hlim
  have h0eq : (0 : Fin 1 → Fin 1 → ℝ) = fun _ _ ↦ -2 :=
    tendsto_nhds_unique hconst (tendsto_const_nhds (x := fun _ _ : Fin 1 ↦ (-2 : ℝ)))
  have hval := congrFun (congrFun h0eq 0) 0
  norm_num at hval

end ErrataCounterexamples

end Papers.arxiv_2311_08088
