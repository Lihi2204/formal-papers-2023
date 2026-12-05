module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.VanishingDiscount
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Team vs. Measure-Valued MDP Equivalence and Product Policy Kernels

Formalizes two bridges in Bayraktar and Kara (`arXiv:2309.11744`, SICON 2024):
1. **Product & symmetric kernels** (Sec. 4.3): `kernelFinPi`,
   `symTeamKernel`, `symEmpPolicyKernel`, permutation invariance, and admissibility.
2. **Team vs. measure-valued MDP equivalence** (Sec. 2 Remark):
   `teamPolicyOfMDPPolicy`, `mdpPolicyOfTeamPolicy`, trajectory pushforwards, and equalities of
   `optFiniteHorizonCost`, `optDiscountedCost`, and `optAverageCost`.
- Source discrepancies: None for the constructions and equivalences in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private abbrev EmpS (N : ℕ) [NeZero N] (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] := ↥(empiricalSimplex N 1 X)
private abbrev EmpJ (N : ℕ) [NeZero N] (X U : Type*) [MetricSpace X] [MeasurableSpace X]
    [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace (U × X)] :=
  ↥(empiricalSimplex N 1 (U × X))

/-! ### 1. Team Stage Cost, Empirical Projections, and One-Step Equivalence -/

section EmpiricalProjections
variable (N : ℕ) [NeZero N] {X U : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Team stage-wise cost `(1 / N) * ∑ i, c (x i) (u i) (emp x)`. -/
def teamStageCost (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ) (x : Fin N → X)
    (u : Fin N → U) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, c (x i) (u i) (empiricalMeasureToWassersteinSpace 1 x)
/-- Definitional formula for `teamStageCost`. -/
theorem teamStageCost_def (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ) : teamStageCost N c =
    fun x u ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, c (x i) (u i) (empiricalMeasureToWassersteinSpace 1 x) :=
  by rfl
/-- Evaluation formula for `teamStageCost`. -/
@[simp, grind =] theorem teamStageCost_apply (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (x : Fin N → X) (u : Fin N → U) : teamStageCost N c x u =
      (N : ℝ)⁻¹ * ∑ i : Fin N, c (x i) (u i) (empiricalMeasureToWassersteinSpace 1 x) := by rfl
/-- Uniform bound `|teamStageCost N c x u| ≤ Ck` when `|c| ≤ Ck`. -/
theorem abs_teamStageCost_le {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Ck : ℝ}
    (hc : ∀ x u μ, |c x u μ| ≤ Ck) (x : Fin N → X) (u : Fin N → U) :
    |teamStageCost N c x u| ≤ Ck := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [teamStageCost_apply, abs_mul, abs_of_nonneg (inv_nonneg.2 hN.le)]
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ ↦ hc (x i) (u i) _)) (inv_nonneg.2 hN.le)).trans_eq (by simp [hN.ne'])
/-- Projection sending `x : Fin N → X` to `↥(empiricalSimplex N 1 X)`. -/
def empStateMap (x : Fin N → X) : ↥(empiricalSimplex N 1 X) :=
  ⟨_, empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x⟩
/-- Definitional formula for `empStateMap`. -/
theorem empStateMap_def : empStateMap (X := X) N = fun x ↦ ⟨empiricalMeasureToWassersteinSpace 1 x,
    empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x⟩ := by rfl
/-- Underlying `WassersteinSpace` value of `empStateMap`. -/
@[simp, grind =] theorem coe_empStateMap (x : Fin N → X) : (empStateMap N x :
    TauCeti.WassersteinSpace 1 X) = empiricalMeasureToWassersteinSpace 1 x := by rfl
/-- Borel measurability of `empStateMap`. -/
@[fun_prop] theorem measurable_empStateMap : Measurable (empStateMap (X := X) N) :=
  (measurable_empiricalMeasureToWassersteinSpace 1).subtype_mk

section JointMaps
variable [SecondCountableTopology X] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
/-- Projection sending `(x, u)` to `↥(empiricalSimplex N 1 (U × X))`. -/
def empJointMap (x : Fin N → X) (u : Fin N → U) : ↥(empiricalSimplex N 1 (U × X)) :=
  ⟨_, empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 fun i ↦ (u i, x i)⟩
/-- Definitional formula for `empJointMap`. -/
theorem empJointMap_def : empJointMap (X := X) (U := U) N = fun x u ↦
    ⟨empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x i)),
      empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩ := by rfl
/-- Underlying `WassersteinSpace` value of `empJointMap`. -/
@[simp, grind =] theorem coe_empJointMap (x : Fin N → X) (u : Fin N → U) :
    (empJointMap N x u : TauCeti.WassersteinSpace 1 (U × X)) =
      empiricalMeasureToWassersteinSpace 1 fun i ↦ (u i, x i) := by rfl
/-- Joint Borel measurability of `(x, u) ↦ empJointMap N x u`. -/
@[fun_prop] theorem measurable_empJointMap_uncurry :
    Measurable (Function.uncurry (empJointMap (X := X) (U := U) N)) :=
  ((measurable_empiricalMeasureToWassersteinSpace 1).comp (measurable_pi_iff.2 fun i ↦
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_fst))).subtype_mk
/-- Borel measurability of `u ↦ empJointMap N x u` for fixed `x`. -/
@[fun_prop] theorem measurable_empJointMap (x : Fin N → X) :
    Measurable (empJointMap (X := X) (U := U) N x) :=
  (measurable_empJointMap_uncurry N).comp (measurable_const.prodMk measurable_id)
/-- Every `empJointMap N x u` belongs to `finiteAdmissibleActions N (empStateMap N x)`. -/
theorem empJointMap_mem_finiteAdmissibleActions (x : Fin N → X) (u : Fin N → U) :
    empJointMap N x u ∈ finiteAdmissibleActions N (empStateMap N x) :=
  mem_finiteAdmissibleActions_iff.2 (by simp [coe_empJointMap, coe_empStateMap])
/-- Identification of `teamStageCost` with `finiteStageCost` via empirical projections. -/
theorem teamStageCost_eq_finiteStageCost (c : X → U → TauCeti.WassersteinSpace 1 X → ℝ)
    (x : Fin N → X) (u : Fin N → U) : teamStageCost N c x u =
      finiteStageCost N c (empStateMap N x) (empJointMap N x u) := by
  rw [finiteStageCost_apply, coe_empStateMap, coe_empJointMap, stageCost_empiricalMeasure,
    teamStageCost_apply]
private abbrev empProjPair (p : (Fin N → X) × (Fin N → U)) :=
  (empStateMap N p.1, empJointMap N p.1 p.2)
private lemma measurable_empProjPair : Measurable (empProjPair (X := X) (U := U) N) :=
  ((measurable_empStateMap N).comp measurable_fst).prodMk (measurable_empJointMap_uncurry N)
private abbrev empTrajMap (ω : ℕ → (Fin N → X) × (Fin N → U)) (t : ℕ) := empProjPair N (ω t)
private lemma measurable_empTrajMap : Measurable (empTrajMap (X := X) (U := U) N) :=
  measurable_pi_iff.2 fun t ↦ (measurable_empProjPair N).comp (measurable_pi_apply t)
private abbrev empProjLe (k : ℕ) (h : Finset.Iic k → (Fin N → X) × (Fin N → U))
    (t : Finset.Iic k) := empProjPair N (h t)
private lemma measurable_empProjLe (k : ℕ) : Measurable (empProjLe (X := X) (U := U) N k) :=
  measurable_pi_iff.2 fun t ↦ (measurable_empProjPair N).comp (measurable_pi_apply t)
private lemma map_empTrajMap_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (ℕ → (Fin N → X) × (Fin N → U))) {g : (ℕ → EmpS N X × EmpJ N X U) → α}
    {h : (ℕ → (Fin N → X) × (Fin N → U)) → β} {φ : β → α} (hg : Measurable g) (hh : Measurable h)
    (hφ : Measurable φ) (heq : g ∘ empTrajMap N = φ ∘ h) :
    (μ.map (empTrajMap N)).map g = (μ.map h).map φ := by
  rw [Measure.map_map hg (measurable_empTrajMap N), heq, Measure.map_map hφ hh]
private lemma map_empTrajMap_frestrictLe (μ : Measure (ℕ → (Fin N → X) × (Fin N → U))) (k : ℕ) :
    (μ.map (empTrajMap N)).map (Preorder.frestrictLe k) =
      (μ.map (Preorder.frestrictLe k)).map (empProjLe N k) :=
  map_empTrajMap_pair N μ (Preorder.measurable_frestrictLe k) (Preorder.measurable_frestrictLe k)
    (measurable_empProjLe N k) rfl
end JointMaps
end EmpiricalProjections

/-- Every policy `γ : HistoryPolicy Z A` is admissible for `fun _ ↦ Set.univ`. -/
theorem isAdmissiblePolicy_univ {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (γ : HistoryPolicy Z A) : IsAdmissiblePolicy (fun _ ↦ Set.univ) γ :=
  isAdmissiblePolicy_iff.2 ⟨fun _ ↦ Eventually.of_forall fun _ ↦ Set.mem_univ _,
    fun _ _ _ ↦ Eventually.of_forall fun _ ↦ Set.mem_univ _⟩
/-- Pushing `vectorKernel` forward along `empStateMap` recovers `finiteTransitionKernel`. -/
theorem finiteTransitionKernel_map_eq {N : ℕ} [NeZero N] {X U W W₀ : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [PolishSpace U]
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace W] [MeasurableSpace W₀]
    (Pw : Measure W) [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)) (x : Fin N → X) (u : Fin N → U) :
    (vectorKernel Pw P0 f hf (x, u)).map (empStateMap N) =
      finiteTransitionKernel Pw P0 f hf (empStateMap N x, empJointMap N x u) := by
  rw [finiteTransitionKernel_apply_eq Pw P0 f hf (empStateMap N x) (empJointMap N x u)
    (coe_empJointMap N x u).symm, finiteKernelFromVec_apply]; rfl

private lemma eq_of_map_frestrictLe_eq {Y : Type*} [MeasurableSpace Y] {μ ν : Measure (ℕ → Y)}
    [IsProbabilityMeasure ν] (h : ∀ n, μ.map (Preorder.frestrictLe n) =
      ν.map (Preorder.frestrictLe n)) : μ = ν :=
  ((isProjectiveLimit_nat_iff (fun _ _ hJI ↦ (Measure.map_map (Finset.measurable_restrict₂ hJI)
    (Finset.measurable_restrict _)).symm) μ).2 h).unique fun _ ↦ rfl
private def consLe {Y : Type*} (n : ℕ) (p : (Finset.Iic n → Y) × Y) : Finset.Iic (n + 1) → Y :=
  fun i ↦ if hi : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.2 hi⟩ else p.2
private lemma measurable_consLe {Y : Type*} [MeasurableSpace Y] (n : ℕ) :
    Measurable (consLe (Y := Y) n) := measurable_pi_iff.2 fun i ↦ by
  dsimp only [consLe]; split_ifs
  exacts [(measurable_pi_apply _).comp measurable_fst, measurable_snd]
private lemma map_frestrictLe_zero {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℕ → Y)) :
    μ.map (Preorder.frestrictLe (π := fun _ ↦ Y) 0) =
      (μ.map (fun ω ↦ ω 0)).map (fun (y : Y) (_ : Finset.Iic 0) ↦ y) := by
  have he : Measurable (fun (y : Y) (_ : Finset.Iic 0) ↦ y) :=
    measurable_pi_iff.2 fun _ ↦ measurable_id
  symm; rw [Measure.map_map he (measurable_pi_apply 0)]; congr 1; funext ω ⟨i, hi⟩
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hi); rfl
private lemma map_frestrictLe_succ {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℕ → Y)) (k : ℕ) :
    μ.map (Preorder.frestrictLe (π := fun _ ↦ Y) (k + 1)) =
      (μ.map (fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1)))).map (consLe k) := by
  rw [Measure.map_map (measurable_consLe k) ((Preorder.measurable_frestrictLe k).prodMk
    (measurable_pi_apply (k + 1)))]; congr 1; funext ω ⟨i, hi⟩
  simp only [Function.comp_apply, Preorder.frestrictLe_apply, consLe]; split_ifs with h
  exacts [rfl, by obtain rfl : i = k + 1 := Nat.le_antisymm (Finset.mem_Iic.1 hi) (by omega); rfl]
private lemma map_frestrictLe_policyTrajMeasure {Z A : Type*} [MeasurableSpace Z]
    [MeasurableSpace A] (η : Kernel (Z × A) Z) [IsMarkovKernel η] (π : HistoryPolicy Z A)
    (z₀ : Z) (k : ℕ) : (policyTrajMeasure η π z₀).map (Preorder.frestrictLe k) ⊗ₘ
      policyStepKernel η π k = (policyTrajMeasure η π z₀).map (fun ω ↦
        (Preorder.frestrictLe k ω, ω (k + 1))) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ ↦ Z × A)
    (μ₀ := policyInitMeasure π z₀) (κ := policyStepKernel η π) (a := k)
  rwa [← policyTrajMeasure_def] at h
private lemma map_compProd_eq_compProd {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁]
    [SFinite μ₂] (κ₁ : Kernel α γ) (κ₂ : Kernel β δ) [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]
    {φ : α → β} {ψ : γ → δ} (hφ : Measurable φ) (hψ : Measurable ψ) (hμ : μ₁.map φ = μ₂)
    (hκ : ∀ a, (κ₁ a).map ψ = κ₂ (φ a)) : (μ₁ ⊗ₘ κ₁).map (Prod.map φ ψ) = μ₂ ⊗ₘ κ₂ := by
  ext T hT; rw [Measure.map_apply (hφ.prodMap hψ) hT, Measure.compProd_apply ((hφ.prodMap hψ) hT),
    Measure.compProd_apply hT, ← hμ, lintegral_map (Kernel.measurable_kernel_prodMk_left hT) hφ]
  exact lintegral_congr fun a ↦ by rw [show Prod.mk a ⁻¹' (Prod.map φ ψ ⁻¹' T) = ψ ⁻¹'
    (Prod.mk (φ a) ⁻¹' T) from rfl, ← Measure.map_apply hψ (measurable_prodMk_left hT), hκ a]
private lemma kernel_id_prod_comap_map_apply {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (κ : Kernel β γ)
    [IsMarkovKernel κ] {φ : α → β} (hφ : Measurable φ) {ψ : α × γ → δ} (hψ : Measurable ψ)
    (a : α) : ((Kernel.id ×ₖ κ.comap φ hφ).map ψ) a = (κ (φ a)).map (fun c ↦ ψ (a, c)) := by
  rw [Kernel.map_apply _ hψ, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply,
    Measure.dirac_prod, Measure.map_map hψ measurable_prodMk_left]; rfl

/-! ### 2. Finite-Product and Symmetric Agent-Level Markov Kernels -/

section ProductKernels
/-- Finite product of Markov kernels `κ : Fin N → Kernel α U` from `α` to `Fin N → U`. -/
def kernelFinPi (N : ℕ) {α U : Type*} [MeasurableSpace α] [MeasurableSpace U]
    (κ : Fin N → ProbabilityTheory.Kernel α U) : ProbabilityTheory.Kernel α (Fin N → U) :=
  match N with
  | 0 => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | n + 1 => ((κ 0) ×ₖ kernelFinPi n (fun i ↦ κ i.succ)).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ U) 0).symm
/-- `kernelFinPi N κ` is a Markov kernel whenever each factor `κ i` is a Markov kernel. -/
instance isMarkovKernel_kernelFinPi (N : ℕ) {α U : Type*} [MeasurableSpace α] [MeasurableSpace U]
    (κ : Fin N → ProbabilityTheory.Kernel α U) [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)] :
    ProbabilityTheory.IsMarkovKernel (kernelFinPi N κ) := by
  induction N with
  | zero => dsimp only [kernelFinPi]; infer_instance
  | succ n ih =>
      have := ih fun i ↦ κ i.succ; exact Kernel.IsMarkovKernel.map _
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ U) 0).symm.measurable
/-- Evaluation formula for `kernelFinPi`: `kernelFinPi N κ a = Measure.pi fun i ↦ κ i a`. -/
@[simp, grind =] theorem kernelFinPi_apply (N : ℕ) {α U : Type*} [MeasurableSpace α]
    [MeasurableSpace U] (κ : Fin N → ProbabilityTheory.Kernel α U)
    [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)] (a : α) :
    kernelFinPi N κ a = Measure.pi fun i ↦ κ i a := by
  induction N with
  | zero => dsimp only [kernelFinPi]
            rw [Kernel.deterministic_apply measurable_const a, Measure.pi_of_empty _ Fin.elim0]
  | succ n ih =>
      have := isMarkovKernel_kernelFinPi n fun i ↦ κ i.succ; dsimp only [kernelFinPi]
      rw [Kernel.map_apply _ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ U)
          0).symm.measurable, Kernel.prod_apply, ih (fun i ↦ κ i.succ)]
      exact (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ κ i a) 0).symm.map_eq

section SymmetricKernels
variable (N : ℕ) [NeZero N] {X U : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace U] (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
/-- Agent-level symmetric randomized team kernel from `Fin N → X` to `Fin N → U`. -/
def symTeamKernel : ProbabilityTheory.Kernel (Fin N → X) (Fin N → U) :=
  kernelFinPi N fun i ↦ γ.comap (fun x ↦ (empiricalMeasureToWassersteinSpace 1 x, x i))
    ((measurable_empiricalMeasureToWassersteinSpace 1).prodMk (measurable_pi_apply i))
/-- Definitional formula for `symTeamKernel`. -/
theorem symTeamKernel_def : symTeamKernel N γ = kernelFinPi N fun i : Fin N ↦
    γ.comap (fun x : Fin N → X ↦ (empiricalMeasureToWassersteinSpace 1 x, x i))
      ((measurable_empiricalMeasureToWassersteinSpace 1).prodMk (measurable_pi_apply i)) :=
  by rfl
/-- `symTeamKernel N γ` is a Markov kernel whenever `γ` is a Markov kernel. -/
instance isMarkovKernel_symTeamKernel [ProbabilityTheory.IsMarkovKernel γ] :
    ProbabilityTheory.IsMarkovKernel (symTeamKernel N γ) := by
  rw [symTeamKernel_def]; infer_instance
/-- Evaluation formula for `symTeamKernel`. -/
@[simp, grind =] theorem symTeamKernel_apply [ProbabilityTheory.IsMarkovKernel γ] (x : Fin N → X) :
    symTeamKernel N γ x = Measure.pi fun i ↦ γ (empiricalMeasureToWassersteinSpace 1 x, x i) := by
  rw [symTeamKernel_def, kernelFinPi_apply]; rfl

section EmpiricalPolicyKernel
variable [PolishSpace X] [MetricSpace U] [BorelSpace U]
/-- Measure-valued symmetric Markov policy kernel on `↥(empiricalSimplex N 1 X)` pushing
`symTeamKernel N γ (empiricalRep N μN)` forward to `↥(empiricalSimplex N 1 (U × X))`. -/
def symEmpPolicyKernel :
    ProbabilityTheory.Kernel ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)) :=
  (Kernel.id ×ₖ ((symTeamKernel N γ).comap (empiricalRep N) (measurable_empiricalRep N))).map
    (fun p : ↥(empiricalSimplex N 1 X) × (Fin N → U) ↦ empJointMap N (empiricalRep N p.1) p.2)
/-- Definitional formula for `symEmpPolicyKernel`. -/
theorem symEmpPolicyKernel_def : symEmpPolicyKernel N γ =
    (Kernel.id ×ₖ ((symTeamKernel N γ).comap (empiricalRep N) (measurable_empiricalRep N))).map
      (fun p : ↥(empiricalSimplex N 1 X) × (Fin N → U) ↦
        empJointMap N (empiricalRep N p.1) p.2) := by rfl
private lemma measurable_symEmpJointPair :
    Measurable (fun p : EmpS N X × (Fin N → U) ↦ empJointMap (U := U) N (empiricalRep N p.1) p.2) :=
  (measurable_empJointMap_uncurry N).comp
    (((measurable_empiricalRep N).comp measurable_fst).prodMk measurable_snd)
/-- `symEmpPolicyKernel N γ` is a Markov kernel whenever `γ` is a Markov kernel. -/
instance isMarkovKernel_symEmpPolicyKernel [ProbabilityTheory.IsMarkovKernel γ] :
    ProbabilityTheory.IsMarkovKernel (symEmpPolicyKernel N γ) :=
  symEmpPolicyKernel_def N γ ▸ Kernel.IsMarkovKernel.map _ (measurable_symEmpJointPair N)
/-- Evaluation formula for `symEmpPolicyKernel` at `μN : ↥(empiricalSimplex N 1 X)`. -/
@[simp, grind =] theorem symEmpPolicyKernel_apply [ProbabilityTheory.IsMarkovKernel γ]
    (μN : ↥(empiricalSimplex N 1 X)) : symEmpPolicyKernel N γ μN =
      (symTeamKernel N γ (empiricalRep N μN)).map (fun u ↦
        ⟨empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, empiricalRep N μN i)),
          empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩) :=
  kernel_id_prod_comap_map_apply (symTeamKernel N γ) (measurable_empiricalRep N)
    (measurable_symEmpJointPair N) μN
/-- Permutation invariance of `symEmpPolicyKernel` for any `x` realizing `μN`. -/
theorem symEmpPolicyKernel_apply_eq_of_realizes [ProbabilityTheory.IsMarkovKernel γ]
    {μN : ↥(empiricalSimplex N 1 X)} {x : Fin N → X}
    (hx : empiricalMeasureToWassersteinSpace 1 x = μN.1) :
    (symTeamKernel N γ x).map (empJointMap N x) = symEmpPolicyKernel N γ μN := by
  have : StandardBorelSpace X := standardBorel_of_polish; let y := empiricalRep N μN
  obtain ⟨σ, hσ⟩ := (empiricalMeasureToWassersteinSpace_eq_iff_exists_perm y x).1
    ((empiricalMeasureToWassersteinSpace_empiricalRep N μN).trans hx.symm)
  let Φ : (Fin N → U) ≃ᵐ (Fin N → U) := MeasurableEquiv.piCongrLeft (fun _ ↦ U) σ
  have hcomp : empJointMap N y ∘ Φ = empJointMap N x := by
    funext u; refine Subtype.ext (TauCeti.WassersteinSpace.ext ?_)
    rw [Function.comp_apply, coe_empJointMap, coe_empJointMap,
      coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace,
      ← TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ (fun j ↦ (Φ u j, y j))]
    congr 1; funext i; simp only [Φ, Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, hσ i]
  rw [symEmpPolicyKernel_apply]; change _ = (symTeamKernel N γ y).map (empJointMap N y)
  rw [show symTeamKernel N γ y = Measure.pi fun j ↦ γ (μN.1, y j) by
      rw [symTeamKernel_apply, empiricalMeasureToWassersteinSpace_empiricalRep N μN],
    ← (measurePreserving_piCongrLeft (fun j ↦ γ (μN.1, y j)) σ).map_eq,
    ← show symTeamKernel N γ x = Measure.pi fun i ↦ γ (μN.1, y (σ i)) by
      rw [symTeamKernel_apply]; exact congrArg Measure.pi (funext fun i ↦ by rw [hx, hσ i]),
    Measure.map_map (measurable_empJointMap N y) Φ.measurable, hcomp]
/-- `HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)` is `finiteAdmissibleActions`-admissible. -/
theorem isAdmissiblePolicy_ofKernel_symEmpPolicyKernel [ProbabilityTheory.IsMarkovKernel γ] :
    IsAdmissiblePolicy (finiteAdmissibleActions (U := U) (X := X) N)
      (HistoryPolicy.ofKernel (symEmpPolicyKernel N γ)) := by
  refine isAdmissiblePolicy_ofKernel fun μN ↦ ?_
  have : StandardBorelSpace X := standardBorel_of_polish
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : T2Space (TauCeti.WassersteinSpace 1 X) := T2Space.of_injective_continuous
    TauCeti.WassersteinSpace.toProbabilityMeasure_injective
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  have hm : MeasurableSet {Θ | Θ ∈ finiteAdmissibleActions (U := U) (X := X) N μN} :=
    (finiteAdmissibleActions_def (U := U) (X := X) N μN).symm ▸
      (measurable_sndMarginal.comp measurable_subtype_coe) (measurableSet_singleton μN.1)
  have hs : empStateMap N (empiricalRep N μN) = μN :=
    Subtype.ext (empiricalMeasureToWassersteinSpace_empiricalRep N μN)
  rw [symEmpPolicyKernel_apply]
  change ∀ᵐ Θ ∂((symTeamKernel N γ _).map (empJointMap N _)), Θ ∈ finiteAdmissibleActions N μN
  rw [ae_map_iff (measurable_empJointMap N _).aemeasurable hm]
  exact Eventually.of_forall fun u ↦ by
    have h := empJointMap_mem_finiteAdmissibleActions N (empiricalRep N μN) u; rwa [hs] at h
end EmpiricalPolicyKernel
end SymmetricKernels
end ProductKernels

/-! ### 3. MDP-to-Team Policy Realization -/

section EquivalenceResults
section LiftAndPolicy
variable (N : ℕ) [NeZero N] {X U : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
/-- Measurable action-profile lift realizing `Θ` at `x` via optimal $W_1$ matching. -/
def liftActionOfEmp (x : Fin N → X) (Θ : ↥(empiricalSimplex N 1 (U × X))) : Fin N → U :=
  fun i ↦ (empiricalRep N Θ (optimalW1EmpiricalPerm x (fun j ↦ (empiricalRep N Θ j).2) i)).1
/-- Definitional formula for `liftActionOfEmp`. -/
theorem liftActionOfEmp_def : liftActionOfEmp (X := X) (U := U) N = fun x Θ i ↦
    (empiricalRep N Θ (optimalW1EmpiricalPerm x (fun j ↦ (empiricalRep N Θ j).2) i)).1 := by rfl
/-- Joint Borel measurability of `(x, Θ) ↦ liftActionOfEmp N x Θ`. -/
@[fun_prop] theorem measurable_liftActionOfEmp_uncurry :
    Measurable (Function.uncurry (liftActionOfEmp (X := X) (U := U) N)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  let rep2 := fun p : (Fin N → X) × EmpJ N X U ↦ empiricalRep N p.2
  have hrep2 : Measurable rep2 := (measurable_empiricalRep (Y := U × X) N).comp measurable_snd
  have hσ : Measurable (fun p ↦ optimalW1EmpiricalPerm p.1 (fun j ↦ (rep2 p j).2)) :=
    (measurable_optimalW1EmpiricalPerm (N := N) (X := X) measurable_edist).comp
      (measurable_fst.prodMk (measurable_pi_iff.2 fun j ↦
        measurable_snd.comp ((measurable_pi_apply j).comp hrep2)))
  refine measurable_pi_iff.2 fun i s hs ↦ ?_
  rw [show (fun p : (Fin N → X) × EmpJ N X U ↦ (Function.uncurry (liftActionOfEmp (X := X)
        (U := U) N) p) i) ⁻¹' s = ⋃ τ : Equiv.Perm (Fin N), ((fun p ↦ optimalW1EmpiricalPerm p.1
        (fun j ↦ (rep2 p j).2)) ⁻¹' {τ}) ∩ ((fun p ↦ (rep2 p (τ i)).1) ⁻¹' s) by
    ext p; simp [Function.uncurry_def, liftActionOfEmp_def, rep2]]
  exact MeasurableSet.iUnion fun τ ↦ (hσ (trivial : MeasurableSet ({τ} : Set _))).inter
    ((measurable_fst.comp ((measurable_pi_apply (τ i)).comp hrep2)) hs)
/-- Borel measurability of `Θ ↦ liftActionOfEmp N x Θ` for fixed `x`. -/
@[fun_prop] theorem measurable_liftActionOfEmp (x : Fin N → X) :
    Measurable (liftActionOfEmp (X := X) (U := U) N x) :=
  (measurable_liftActionOfEmp_uncurry N).comp (measurable_const.prodMk measurable_id)
/-- When `Θ ∈ finiteAdmissibleActions N (empStateMap N x)`, `empJointMap` recovers `Θ`. -/
theorem empJointMap_liftActionOfEmp_eq {x : Fin N → X} {Θ : ↥(empiricalSimplex N 1 (U × X))}
    (hΘ : Θ ∈ finiteAdmissibleActions N (empStateMap N x)) :
    empJointMap N x (liftActionOfEmp N x Θ) = Θ := by
  have : StandardBorelSpace X := standardBorel_of_polish
  let z := empiricalRep N Θ; let σ := optimalW1EmpiricalPerm x (fun j ↦ (z j).2)
  have hsum0 : (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (z (σ i)).2 = 0 := by
    rw [optimalW1EmpiricalPerm_dist_eq x (fun j ↦ (z j).2),
      (sndMarginal_empiricalMeasureToWassersteinSpace (fun j ↦ (z j).1) (fun j ↦
        (z j).2)).symm.trans (by rw [empiricalMeasureToWassersteinSpace_empiricalRep N Θ,
          mem_finiteAdmissibleActions_iff.1 hΘ, coe_empStateMap]), dist_self]
  have hx_eq : ∀ i : Fin N, (z (σ i)).2 = x i := fun i ↦ (dist_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ dist_nonneg).1 ((mul_eq_zero.1 hsum0).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N)))) i (Finset.mem_univ i))).symm
  refine Subtype.ext (TauCeti.WassersteinSpace.ext ?_)
  rw [coe_empJointMap, ← empiricalMeasureToWassersteinSpace_empiricalRep N Θ,
    coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace,
    ← TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ z]
  exact congrArg _ (funext fun i ↦ Prod.ext rfl (hx_eq i).symm)
private lemma measurable_teamStepLift (n : ℕ) : Measurable (fun r : ((Finset.Iic n →
    (Fin N → X) × (Fin N → U)) × (Fin N → X)) × EmpJ N X U ↦ liftActionOfEmp N r.1.2 r.2) :=
  (measurable_liftActionOfEmp_uncurry N).comp ((measurable_snd.comp measurable_fst).prodMk
    measurable_snd)
/-- Team history policy on `(Fin N → X, Fin N → U)` realizing a measure-valued MDP policy `π`. -/
def teamPolicyOfMDPPolicy
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))) :
    HistoryPolicy (Fin N → X) (Fin N → U) where
  init := (Kernel.id ×ₖ (π.init.comap (empStateMap N) (measurable_empStateMap N))).map
    (Function.uncurry (liftActionOfEmp N))
  instInit := Kernel.IsMarkovKernel.map _ (measurable_liftActionOfEmp_uncurry N)
  step n := (Kernel.id ×ₖ ((π.step n).comap (fun q : (Finset.Iic n → (Fin N → X) × (Fin N → U)) ×
      (Fin N → X) ↦ (empProjLe N n q.1, empStateMap N q.2)) (((measurable_empProjLe N n).comp
        measurable_fst).prodMk ((measurable_empStateMap N).comp measurable_snd)))).map
    (fun r ↦ liftActionOfEmp N r.1.2 r.2)
  instStep n := Kernel.IsMarkovKernel.map _ (measurable_teamStepLift N n)
/-- Initial kernel evaluation of `teamPolicyOfMDPPolicy`. -/
@[simp, grind =] theorem teamPolicyOfMDPPolicy_init_apply
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))) (x : Fin N → X) :
    (teamPolicyOfMDPPolicy N π).init x = (π.init (empStateMap N x)).map (liftActionOfEmp N x) :=
  kernel_id_prod_comap_map_apply π.init (measurable_empStateMap N)
    (measurable_liftActionOfEmp_uncurry N) x
/-- Step kernel evaluation of `teamPolicyOfMDPPolicy`. -/
@[simp, grind =] theorem teamPolicyOfMDPPolicy_step_apply
    (π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)))
    (n : ℕ) (h : Finset.Iic n → (Fin N → X) × (Fin N → U)) (x : Fin N → X) :
    (teamPolicyOfMDPPolicy N π).step n (h, x) = (π.step n (fun t ↦ (empStateMap N (h t).1,
        empJointMap N (h t).1 (h t).2), empStateMap N x)).map (liftActionOfEmp N x) :=
  kernel_id_prod_comap_map_apply (π.step n) (((measurable_empProjLe N n).comp
    measurable_fst).prodMk ((measurable_empStateMap N).comp measurable_snd))
    (measurable_teamStepLift N n) (h, x)
end LiftAndPolicy

section Patching
variable (N : ℕ) [NeZero N] {X U Γ : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace Γ]
private lemma measurableSet_graph_projState (proj : Γ → ↥(empiricalSimplex N 1 X))
    (hproj : Measurable proj) : MeasurableSet {p : Γ × ↥(empiricalSimplex N 1 (U × X)) |
      p.2 ∈ finiteAdmissibleActions N (proj p.1)} :=
  (hproj.prodMap measurable_id) (measurableSet_graph_finiteAdmissibleActions N)
private lemma measurableSet_admissibleNullSet (proj : Γ → ↥(empiricalSimplex N 1 X))
    (hproj : Measurable proj) (κ : Kernel Γ ↥(empiricalSimplex N 1 (U × X))) [IsSFiniteKernel κ] :
    MeasurableSet {γ : Γ | κ γ (finiteAdmissibleActions N (proj γ))ᶜ = 0} := by
  have hG := measurableSet_graph_projState (U := U) N proj hproj
  rw [show {γ : Γ | κ γ (finiteAdmissibleActions N (proj γ))ᶜ = 0} = (fun γ ↦ (Kernel.id ×ₖ κ) γ
      {p : Γ × ↥(empiricalSimplex N 1 (U × X)) | p.2 ∈ finiteAdmissibleActions N (proj p.1)}ᶜ)
      ⁻¹' {0} by ext γ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Kernel.id_prod_apply' κ γ hG.compl]; rfl]
  exact (Kernel.measurable_coe (Kernel.id ×ₖ κ) hG.compl) (measurableSet_singleton 0)
section PatchHelpers
variable (proj : Γ → ↥(empiricalSimplex N 1 X)) (hproj : Measurable proj) (u₀ : U)
  (κ : Kernel Γ ↥(empiricalSimplex N 1 (U × X))) [IsMarkovKernel κ]
private def patchAdmissibleKernel : Kernel Γ ↥(empiricalSimplex N 1 (U × X)) :=
  @Kernel.piecewise _ _ _ _ _ (Classical.decPred _) (measurableSet_admissibleNullSet (U := U) N
    proj hproj κ) κ ((Kernel.deterministic (finiteConstActionLift N u₀)
      (measurable_finiteConstActionLift N u₀)).comap proj hproj)
private lemma isMarkovKernel_patchAdmissibleKernel :
    IsMarkovKernel (patchAdmissibleKernel N proj hproj u₀ κ) :=
  @Kernel.IsMarkovKernel.piecewise _ _ _ _ _ _ _ _ (Classical.decPred _) _ _
private lemma patchAdmissibleKernel_eq_self {γ : Γ}
    (hγ : κ γ (finiteAdmissibleActions N (proj γ))ᶜ = 0) :
    patchAdmissibleKernel N proj hproj u₀ κ γ = κ γ := by
  have hmem : γ ∈ {γ' : Γ | κ γ' (finiteAdmissibleActions N (proj γ'))ᶜ = 0} := hγ
  rw [patchAdmissibleKernel, @Kernel.piecewise_apply _ _ _ _ _ _ _ _ (Classical.decPred _)]
  simp [hmem]
private lemma ae_mem_patchAdmissibleKernel (γ : Γ) :
    ∀ᵐ Θ ∂(patchAdmissibleKernel N proj hproj u₀ κ γ),
      Θ ∈ finiteAdmissibleActions N (proj γ) := by
  by_cases hγ : κ γ (finiteAdmissibleActions N (proj γ))ᶜ = 0
  · rw [patchAdmissibleKernel_eq_self N proj hproj u₀ κ hγ]; exact ae_iff.2 hγ
  · rw [patchAdmissibleKernel, @Kernel.piecewise_apply _ _ _ _ _ _ _ _ (Classical.decPred _)]
    simp only [Set.mem_ofPred_eq, hγ, ↓reduceIte, Kernel.comap_apply,
      Kernel.deterministic_apply (measurable_finiteConstActionLift N u₀)]
    exact (ae_dirac_iff (measurable_prodMk_left (measurableSet_graph_projState (U := U) N
      proj hproj))).2 (finiteConstActionLift_mem_finiteAdmissibleActions N u₀ (proj γ))
private lemma compProd_patchAdmissibleKernel_eq
    {ρ : Measure (Γ × ↥(empiricalSimplex N 1 (U × X)))} [IsFiniteMeasure ρ]
    (hκ : ρ.fst ⊗ₘ κ = ρ) (hnull : ρ {p | p.2 ∈ finiteAdmissibleActions N (proj p.1)}ᶜ = 0) :
    ρ.fst ⊗ₘ patchAdmissibleKernel N proj hproj u₀ κ = ρ := by
  have := isMarkovKernel_patchAdmissibleKernel N proj hproj u₀ κ
  have hG := measurableSet_graph_projState (U := U) N proj hproj
  have h0 : (ρ.fst ⊗ₘ κ) {p | p.2 ∈ finiteAdmissibleActions N (proj p.1)}ᶜ = 0 := by rwa [hκ]
  rw [Measure.compProd_apply hG.compl, lintegral_eq_zero_iff
    (Kernel.measurable_kernel_prodMk_left hG.compl)] at h0
  refine (Measure.compProd_congr ?_).trans hκ; filter_upwards [h0] with γ hγ
  rw [Pi.zero_apply] at hγ; exact patchAdmissibleKernel_eq_self N proj hproj u₀ κ hγ
end PatchHelpers
end Patching

private def teamDefaultU (N : ℕ) [NeZero N] {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (γ : HistoryPolicy (Fin N → X) (Fin N → U)) (x₀ : Fin N → X) : U :=
  have : Nonempty (Fin N → U) := nonempty_of_isProbabilityMeasure (γ.init x₀)
  Classical.arbitrary (Fin N → U) ⟨0, NeZero.pos N⟩

section EquivAndOpt
variable {N : ℕ} [NeZero N] {X U W W₀ : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X]
  [BorelSpace X] [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace W] [MeasurableSpace W₀] (Pw : Measure W) [IsProbabilityMeasure Pw]
  (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))

private lemma integral_stageCost_eq {μ : Measure (ℕ → (Fin N → X) × (Fin N → U))}
    {ν : Measure (ℕ → EmpS N X × EmpJ N X U)} (hmap : μ.map (empTrajMap N) = ν)
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    (t : ℕ) : ∫ ω, teamStageCost N c (ω t).1 (ω t).2 ∂μ =
      ∫ ω, finiteStageCost N c (ω t).1 (ω t).2 ∂ν := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have hcost : Measurable (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) := by
    rw [show Function.uncurry (finiteStageCost (U := U) (X := X) N c) = fun p ↦ (N : ℝ)⁻¹ *
        ∑ i : Fin N, c (empiricalRep N p.2 i).2 (empiricalRep N p.2 i).1 p.1.1 by
      funext ⟨μ', Θ⟩; rw [Function.uncurry_apply_pair, finiteStageCost_apply,
        ← empiricalMeasureToWassersteinSpace_empiricalRep N Θ]
      exact stageCost_empiricalMeasure c μ'.1 (fun i ↦ (empiricalRep N Θ i).1) _]
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
    have hi : Measurable (fun p : EmpS N X × EmpJ N X U ↦ empiricalRep N p.2 i) :=
      (measurable_pi_apply i).comp ((measurable_empiricalRep (Y := U × X) N).comp measurable_snd)
    exact hc.comp ((measurable_snd.comp hi).prodMk ((measurable_fst.comp hi).prodMk
      (measurable_subtype_coe.comp measurable_fst)))
  have hcost_t : Measurable (fun ω : ℕ → EmpS N X × EmpJ N X U ↦
      finiteStageCost N c (ω t).1 (ω t).2) := hcost.comp (measurable_pi_apply t)
  rw [← hmap, integral_map (measurable_empTrajMap N).aemeasurable hcost_t.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    teamStageCost_eq_finiteStageCost N c (ω t).1 (ω t).2)

private lemma map_empTrajMap_eq_policyTrajMeasure (P : Measure (ℕ → (Fin N → X) × (Fin N → U)))
    (π : HistoryPolicy (EmpS N X) (EmpJ N X U)) (x₀ : Fin N → X)
    (h0 : (P.map (empTrajMap N)).map (fun ω ↦ ω 0) = policyInitMeasure π (empStateMap N x₀))
    (hs : ∀ k, (P.map (empTrajMap N)).map (Preorder.frestrictLe k) = (policyTrajMeasure
          (finiteTransitionKernel Pw P0 f hf) π (empStateMap N x₀)).map (Preorder.frestrictLe k) →
        (P.map (empTrajMap N)).map (fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) =
          ((policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π (empStateMap N x₀)).map
            (Preorder.frestrictLe k)) ⊗ₘ
              policyStepKernel (finiteTransitionKernel Pw P0 f hf) π k) :
    P.map (empTrajMap N) =
      policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π (empStateMap N x₀) := by
  let P_mdp := policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π (empStateMap N x₀)
  refine eq_of_map_frestrictLe_eq (Nat.rec ?_ fun k ih ↦ ?_)
  · rw [map_frestrictLe_zero, map_frestrictLe_zero P_mdp, h0, map_eval_zero_policyTrajMeasure]
  · rw [map_frestrictLe_succ, map_frestrictLe_succ P_mdp k, hs k ih,
      map_frestrictLe_policyTrajMeasure]
/-- Empirical trajectory pushforward of `teamPolicyOfMDPPolicy N π` equals `policyTrajMeasure π`. -/
theorem map_policyTrajMeasure_teamPolicyOfMDPPolicy
    {π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))}
    (hπ : IsAdmissiblePolicy (finiteAdmissibleActions N) π) (x₀ : Fin N → X) :
    (policyTrajMeasure (vectorKernel Pw P0 f hf) (teamPolicyOfMDPPolicy N π) x₀).map
        (fun ω t ↦ (empStateMap N (ω t).1, empJointMap N (ω t).1 (ω t).2)) =
      policyTrajMeasure (finiteTransitionKernel Pw P0 f hf) π (empStateMap N x₀) := by
  refine map_empTrajMap_eq_policyTrajMeasure Pw P0 f hf _ π x₀ ?_ fun k ih ↦ ?_
  · rw [map_empTrajMap_pair N _ (measurable_pi_apply 0) (measurable_pi_apply 0)
        (measurable_empProjPair N) rfl, map_eval_zero_policyTrajMeasure, policyInitMeasure_def,
      policyInitMeasure_def, teamPolicyOfMDPPolicy_init_apply, Measure.dirac_prod,
      Measure.dirac_prod, Measure.map_map (measurable_empProjPair N) measurable_prodMk_left,
      Measure.map_map ((measurable_empProjPair N).comp measurable_prodMk_left)
        (measurable_liftActionOfEmp N x₀)]
    refine Measure.map_congr ?_; filter_upwards [(isAdmissiblePolicy_iff.1 hπ).1
      (empStateMap N x₀)] with Θ hΘ; exact Prod.ext rfl (empJointMap_liftActionOfEmp_eq N hΘ)
  · rw [map_empTrajMap_pair N _ ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply
        (k + 1))) ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1)))
      ((measurable_empProjLe N k).prodMap (measurable_empProjPair N)) rfl,
      ← map_frestrictLe_policyTrajMeasure]
    refine map_compProd_eq_compProd _ _ (measurable_empProjLe N k) (measurable_empProjPair N)
      (by rw [← ih, map_empTrajMap_frestrictLe]) fun h ↦ ?_
    ext S hS; rw [Measure.map_apply (measurable_empProjPair N) hS, policyStepKernel_def,
      policyStepKernel_def, Kernel.compProd_apply ((measurable_empProjPair N) hS),
      Kernel.compProd_apply hS, Kernel.comap_apply, Kernel.comap_apply]
    have hker (x' : Fin N → X) : ((teamPolicyOfMDPPolicy N π).step k (h, x'))
        (Prod.mk x' ⁻¹' (empProjPair N ⁻¹' S)) = (π.step k (empProjLe N k h, empStateMap N x'))
          (Prod.mk (empStateMap N x') ⁻¹' S) := by
      rw [teamPolicyOfMDPPolicy_step_apply, Measure.map_apply (measurable_liftActionOfEmp N x')
        (measurable_prodMk_left ((measurable_empProjPair N) hS))]
      refine measure_congr ?_; filter_upwards [(isAdmissiblePolicy_iff.1 hπ).2 k
        (empProjLe N k h) _] with Θ hΘ
      simp only [Set.mem_preimage, empProjPair, empJointMap_liftActionOfEmp_eq N hΘ]
    let last := h ⟨k, Finset.mem_Iic.2 le_rfl⟩; simp_rw [hker]
    rw [show empProjLe N k h ⟨k, Finset.mem_Iic.2 le_rfl⟩ = (empStateMap N last.1, empJointMap N
      last.1 last.2) from rfl, ← finiteTransitionKernel_map_eq Pw P0 f hf last.1 last.2]
    exact (lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := (π.step k).comap (Prod.mk
      (empProjLe N k h)) (measurable_const.prodMk measurable_id)) hS)
      (measurable_empStateMap N)).symm
/-- Exact equality of `finiteHorizonCost` under `teamPolicyOfMDPPolicy N π` and `π`. -/
theorem finiteHorizonCost_teamPolicyOfMDPPolicy {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))}
    (hπ : IsAdmissiblePolicy (finiteAdmissibleActions N) π) (T : ℕ) (x₀ : Fin N → X) :
    finiteHorizonCost (vectorKernel Pw P0 f hf) (teamStageCost N c) (teamPolicyOfMDPPolicy N π) T
        x₀ = finiteHorizonCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) π T
          (empStateMap N x₀) := by
  rw [finiteHorizonCost_def, finiteHorizonCost_def]; exact Finset.sum_congr rfl fun t _ ↦
    integral_stageCost_eq (map_policyTrajMeasure_teamPolicyOfMDPPolicy Pw P0 f hf hπ x₀) hc t
/-- Exact equality of `discountedCost` under `teamPolicyOfMDPPolicy N π` and `π`. -/
theorem discountedCost_teamPolicyOfMDPPolicy {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))}
    (hπ : IsAdmissiblePolicy (finiteAdmissibleActions N) π) (β : ℝ) (x₀ : Fin N → X) :
    discountedCost (vectorKernel Pw P0 f hf) (teamStageCost N c) (teamPolicyOfMDPPolicy N π) β
        x₀ = discountedCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) π β
          (empStateMap N x₀) := by
  rw [discountedCost_def, discountedCost_def]; exact tsum_congr fun t ↦ congrArg (β ^ t * ·)
    (integral_stageCost_eq (map_policyTrajMeasure_teamPolicyOfMDPPolicy Pw P0 f hf hπ x₀) hc t)
/-- Exact equality of `averageCost` under `teamPolicyOfMDPPolicy N π` and `π`. -/
theorem averageCost_teamPolicyOfMDPPolicy {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {π : HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X))}
    (hπ : IsAdmissiblePolicy (finiteAdmissibleActions N) π) (x₀ : Fin N → X) :
    averageCost (vectorKernel Pw P0 f hf) (teamStageCost N c) (teamPolicyOfMDPPolicy N π) x₀ =
      averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c) π
        (empStateMap N x₀) := by
  simp only [averageCost_def, finiteHorizonCost_teamPolicyOfMDPPolicy Pw P0 f hf hc hπ]

/-! ### 4. Team-to-MDP Policy Realization via Disintegration -/

private lemma map_empTrajMap_compl_graph_eq_zero {Y : Type*} [MeasurableSpace Y]
    {μ : Measure (ℕ → (Fin N → X) × (Fin N → U))} (φ : (ℕ → EmpS N X × EmpJ N X U) →
      Y × EmpJ N X U) (proj : Y → EmpS N X) (hφ : Measurable φ) (hproj : Measurable proj)
    (hpt : ∀ ω, (φ (empTrajMap N ω)).2 ∈ finiteAdmissibleActions N (proj (φ (empTrajMap N ω)).1)) :
    (μ.map (empTrajMap N)).map φ {p | p.2 ∈ finiteAdmissibleActions N (proj p.1)}ᶜ = 0 := by
  have hG := measurableSet_graph_projState (U := U) N proj hproj
  rw [Measure.map_apply hφ hG.compl, Measure.map_apply (measurable_empTrajMap N) (hφ hG.compl),
    show empTrajMap N ⁻¹' (φ ⁻¹' {p | p.2 ∈ finiteAdmissibleActions N (proj p.1)}ᶜ) = ∅ by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, hpt ω,
        not_true_eq_false, Set.mem_empty_iff_false], measure_empty]
/-- Measure-valued MDP history policy realizing `γ` from `x₀`, built via disintegration. -/
def mdpPolicyOfTeamPolicy (γ : HistoryPolicy (Fin N → X) (Fin N → U)) (x₀ : Fin N → X) :
    HistoryPolicy ↥(empiricalSimplex N 1 X) ↥(empiricalSimplex N 1 (U × X)) :=
  let u₀ := teamDefaultU N γ x₀; have : Nonempty U := ⟨u₀⟩
  have : Nonempty (EmpJ N X U) := ⟨finiteConstActionLift N u₀ (empStateMap N x₀)⟩
  let _ : StandardBorelSpace (EmpJ N X U) := standardBorelSpace_empiricalSimplex_one N
  let P_emp := (policyTrajMeasure (vectorKernel Pw P0 f hf) γ x₀).map (empTrajMap N)
  have : IsProbabilityMeasure P_emp :=
    (Measure.isProbabilityMeasure_map_iff (measurable_empTrajMap N).aemeasurable).2 inferInstance
  let ρ₀ := P_emp.map (fun ω ↦ ω 0)
  let ρ (n : ℕ) : Measure (((Finset.Iic n → EmpS N X × EmpJ N X U) × EmpS N X) ×
      EmpJ N X U) := P_emp.map fun ω ↦
    ((Preorder.frestrictLe n ω, (ω (n + 1)).1), (ω (n + 1)).2)
  { init := patchAdmissibleKernel N id measurable_id u₀ ρ₀.condKernel
    instInit := isMarkovKernel_patchAdmissibleKernel N id measurable_id u₀ _
    step n := patchAdmissibleKernel N Prod.snd measurable_snd u₀ (ρ n).condKernel
    instStep _ := isMarkovKernel_patchAdmissibleKernel N Prod.snd measurable_snd u₀ _ }
/-- `mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀` is strictly admissible for `finiteAdmissibleActions`. -/
theorem isAdmissiblePolicy_mdpPolicyOfTeamPolicy
    (γ : HistoryPolicy (Fin N → X) (Fin N → U)) (x₀ : Fin N → X) :
    IsAdmissiblePolicy (finiteAdmissibleActions N) (mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀) :=
  isAdmissiblePolicy_iff.2 ⟨fun μ ↦ ae_mem_patchAdmissibleKernel N id measurable_id _ _ μ,
    fun _ h μ ↦ ae_mem_patchAdmissibleKernel N Prod.snd measurable_snd _ _ (h, μ)⟩
/-- Trajectory law equivalence: `mdpPolicyOfTeamPolicy` induces the empirical pushforward of the
team trajectory measure under `γ` from `x₀`. -/
theorem policyTrajMeasure_mdpPolicyOfTeamPolicy (γ : HistoryPolicy (Fin N → X) (Fin N → U))
    (x₀ : Fin N → X) : policyTrajMeasure (finiteTransitionKernel Pw P0 f hf)
        (mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀) (empStateMap N x₀) =
      (policyTrajMeasure (vectorKernel Pw P0 f hf) γ x₀).map
        (fun ω t ↦ (empStateMap N (ω t).1, empJointMap N (ω t).1 (ω t).2)) := by
  let u₀ := teamDefaultU N γ x₀; have : Nonempty U := ⟨u₀⟩
  have : Nonempty (EmpJ N X U) := ⟨finiteConstActionLift N u₀ (empStateMap N x₀)⟩
  have : StandardBorelSpace (EmpJ N X U) := standardBorelSpace_empiricalSimplex_one N
  let P_team := policyTrajMeasure (vectorKernel Pw P0 f hf) γ x₀
  let P_emp := P_team.map (empTrajMap N); let π := mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀
  have : IsProbabilityMeasure P_emp :=
    (Measure.isProbabilityMeasure_map_iff (measurable_empTrajMap N).aemeasurable).2 inferInstance
  symm; refine map_empTrajMap_eq_policyTrajMeasure Pw P0 f hf P_team π x₀ ?_ fun k ih ↦ ?_
  · let ρ₀ := P_emp.map (fun ω ↦ ω 0)
    have hρ₀_fst : ρ₀.fst = Measure.dirac (empStateMap N x₀) := by
      have hm : Measurable (fun ω : ℕ → (Fin N → X) × (Fin N → U) ↦ (ω 0).1) :=
        measurable_fst.comp (measurable_pi_apply 0)
      dsimp only [ρ₀, P_emp]; rw [Measure.fst, Measure.map_map measurable_fst
        (measurable_pi_apply 0), map_empTrajMap_pair N _ (measurable_fst.comp
        (measurable_pi_apply 0)) hm (measurable_empStateMap N) rfl,
        map_eval_zero_fst_policyTrajMeasure, Measure.map_dirac' (measurable_empStateMap N)]
    have hdis : (Measure.dirac (empStateMap N x₀)) ⊗ₘ π.init = ρ₀ := hρ₀_fst ▸
      compProd_patchAdmissibleKernel_eq N id measurable_id u₀ ρ₀.condKernel (Measure.disintegrate ρ₀
        ρ₀.condKernel) (map_empTrajMap_compl_graph_eq_zero (fun ω ↦ ω 0) id (measurable_pi_apply 0)
          measurable_id fun ω ↦ empJointMap_mem_finiteAdmissibleActions N (ω 0).1 (ω 0).2)
    change ρ₀ = policyInitMeasure π (empStateMap N x₀); rw [← hdis, policyInitMeasure_def]
    ext s hs; rw [Measure.prod_apply hs, Measure.compProd_apply hs,
      lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
      lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  · let ρ_k : Measure (((Finset.Iic k → EmpS N X × EmpJ N X U) × EmpS N X) × EmpJ N X U) :=
      P_emp.map fun ω ↦ ((Preorder.frestrictLe k ω, (ω (k + 1)).1), (ω (k + 1)).2)
    have hρm : Measurable (fun ω : ℕ → EmpS N X × EmpJ N X U ↦
        ((Preorder.frestrictLe k ω, (ω (k + 1)).1), (ω (k + 1)).2)) :=
      ((Preorder.measurable_frestrictLe k).prodMk (measurable_fst.comp
        (measurable_pi_apply (k + 1)))).prodMk (measurable_snd.comp (measurable_pi_apply (k + 1)))
    have hfst : ρ_k.fst = (P_emp.map (Preorder.frestrictLe k)) ⊗ₘ ((finiteTransitionKernel Pw P0
        f hf).comap (fun h ↦ h ⟨k, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) := by
      rw [show ρ_k.fst = ((P_team.map (Preorder.frestrictLe k)) ⊗ₘ policyStepKernel
          (vectorKernel Pw P0 f hf) γ k).map (Prod.map (empProjLe N k)
            (empStateMap N ∘ Prod.fst)) by
        dsimp only [ρ_k, P_emp]; rw [Measure.fst, Measure.map_map measurable_fst hρm,
          map_empTrajMap_pair N _ (measurable_fst.comp hρm)
            ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1)))
            ((measurable_empProjLe N k).prodMap ((measurable_empStateMap N).comp
              measurable_fst)) rfl, ← map_frestrictLe_policyTrajMeasure]]
      refine map_compProd_eq_compProd _ _ (measurable_empProjLe N k) ((measurable_empStateMap
        N).comp measurable_fst) (by dsimp only [P_emp]; rw [← map_empTrajMap_frestrictLe]) ?_
      intro h; rw [← Measure.map_map (measurable_empStateMap N) measurable_fst,
        policyStepKernel_map_fst, finiteTransitionKernel_map_eq, Kernel.comap_apply]
    have hdis : ρ_k.fst ⊗ₘ π.step k = ρ_k := compProd_patchAdmissibleKernel_eq N Prod.snd
      measurable_snd u₀ ρ_k.condKernel (Measure.disintegrate ρ_k ρ_k.condKernel)
      (map_empTrajMap_compl_graph_eq_zero _ Prod.snd hρm measurable_snd fun ω ↦
        empJointMap_mem_finiteAdmissibleActions N (ω (k + 1)).1 (ω (k + 1)).2)
    rw [← ih, policyStepKernel_def, ← Measure.compProd_assoc', ← hfst, hdis,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable hρm]; rfl
/-- Exact equality of `finiteHorizonCost` under `mdpPolicyOfTeamPolicy` and `γ`. -/
theorem finiteHorizonCost_mdpPolicyOfTeamPolicy {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    (γ : HistoryPolicy (Fin N → X) (Fin N → U)) (T : ℕ) (x₀ : Fin N → X) :
    finiteHorizonCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀) T (empStateMap N x₀) =
      finiteHorizonCost (vectorKernel Pw P0 f hf) (teamStageCost N c) γ T x₀ := by
  rw [finiteHorizonCost_def, finiteHorizonCost_def]; exact Finset.sum_congr rfl fun t _ ↦
    (integral_stageCost_eq (policyTrajMeasure_mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀).symm hc t).symm
/-- Exact equality of `discountedCost` under `mdpPolicyOfTeamPolicy` and `γ`. -/
theorem discountedCost_mdpPolicyOfTeamPolicy {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    (γ : HistoryPolicy (Fin N → X) (Fin N → U)) (β : ℝ) (x₀ : Fin N → X) :
    discountedCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀) β (empStateMap N x₀) =
      discountedCost (vectorKernel Pw P0 f hf) (teamStageCost N c) γ β x₀ := by
  rw [discountedCost_def, discountedCost_def]; exact tsum_congr fun t ↦ congrArg (β ^ t * ·)
    (integral_stageCost_eq (policyTrajMeasure_mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀).symm hc t).symm
/-- Exact equality of `averageCost` under `mdpPolicyOfTeamPolicy` and `γ`. -/
theorem averageCost_mdpPolicyOfTeamPolicy {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    (γ : HistoryPolicy (Fin N → X) (Fin N → U)) (x₀ : Fin N → X) :
    averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost N c)
        (mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀) (empStateMap N x₀) =
      averageCost (vectorKernel Pw P0 f hf) (teamStageCost N c) γ x₀ := by
  simp only [averageCost_def, finiteHorizonCost_mdpPolicyOfTeamPolicy Pw P0 f hf hc γ]

/-! ### 5. Optimal Value Equivalence (Section 2 Remark) -/

private lemma optCost_eq_of_realizations (x₀ : Fin N → X)
    (J_team : HistoryPolicy (Fin N → X) (Fin N → U) → ℝ)
    (J_mdp : HistoryPolicy (EmpS N X) (EmpJ N X U) → ℝ)
    (h1 : ∀ π, IsAdmissiblePolicy (finiteAdmissibleActions N) π →
      J_team (teamPolicyOfMDPPolicy N π) = J_mdp π)
    (h2 : ∀ γ, ∃ π, IsAdmissiblePolicy (finiteAdmissibleActions N) π ∧ J_mdp π = J_team γ)
    (hb1 : BddBelow (Set.range fun γ : {γ // IsAdmissiblePolicy (fun _ ↦ Set.univ) γ} ↦
      J_team γ.1)) (hb2 : BddBelow (Set.range fun π :
        {π // IsAdmissiblePolicy (finiteAdmissibleActions N) π} ↦ J_mdp π.1)) :
    (⨅ γ' : {γ // IsAdmissiblePolicy (fun _ ↦ Set.univ) γ}, J_team γ'.1) =
      ⨅ π' : {π // IsAdmissiblePolicy (finiteAdmissibleActions N) π}, J_mdp π'.1 := by
  rcases isEmpty_or_nonempty U with hU | hU
  · rw [@Real.iInf_of_isEmpty _ ⟨fun γ ↦ (nonempty_of_isProbabilityMeasure (γ.1.init x₀)).elim
        fun u ↦ isEmptyElim (u ⟨0, NeZero.pos N⟩)⟩,
      @Real.iInf_of_isEmpty _ ⟨fun π ↦ (nonempty_of_isProbabilityMeasure
        (π.1.init (empStateMap N x₀))).elim fun Θ ↦ (nonempty_of_isProbabilityMeasure
          ((Θ.1 : ProbabilityMeasure (U × X)) : Measure (U × X))).elim fun z ↦ isEmptyElim z.1⟩]
  · let u₀ : U := Classical.arbitrary U
    have : Nonempty {γ : HistoryPolicy (Fin N → X) (Fin N → U) //
        IsAdmissiblePolicy (fun _ ↦ Set.univ) γ} :=
      ⟨HistoryPolicy.ofMarkov (fun _ _ ↦ u₀) measurable_const, isAdmissiblePolicy_univ _⟩
    have : Nonempty {π : HistoryPolicy (EmpS N X) (EmpJ N X U) //
        IsAdmissiblePolicy (finiteAdmissibleActions N) π} := ⟨_,
      isAdmissiblePolicy_ofKernel_symEmpPolicyKernel (N := N)
        (γ := Kernel.const _ (Measure.dirac u₀))⟩
    exact le_antisymm (le_ciInf fun π ↦ (ciInf_le hb1 ⟨_, isAdmissiblePolicy_univ _⟩).trans_eq
      (h1 π.1 π.2)) (le_ciInf fun γ ↦ by
        obtain ⟨π, hπ, hJ⟩ := h2 γ.1; exact (ciInf_le hb2 ⟨π, hπ⟩).trans_eq hJ)

/-- Optimal `T`-horizon value equivalence (Section 2 Remark). -/
theorem optFiniteHorizonCost_team_eq_finite {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck) (T : ℕ) (x₀ : Fin N → X) :
    optFiniteHorizonCost (fun _ ↦ Set.univ) (vectorKernel Pw P0 f hf) (teamStageCost N c) T x₀ =
      optFiniteHorizonCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) T (empStateMap N x₀) := by
  rw [optFiniteHorizonCost_def, optFiniteHorizonCost_def]; exact optCost_eq_of_realizations x₀
    (fun γ ↦ finiteHorizonCost _ _ γ T x₀) (fun π ↦ finiteHorizonCost _ _ π T (empStateMap N x₀))
    (fun _ hπ ↦ finiteHorizonCost_teamPolicyOfMDPPolicy Pw P0 f hf hc hπ T x₀)
    (fun γ ↦ ⟨_, isAdmissiblePolicy_mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀,
      finiteHorizonCost_mdpPolicyOfTeamPolicy Pw P0 f hf hc γ T x₀⟩)
    (bddBelow_range_finiteHorizonCost _ _ (abs_teamStageCost_le N hc_bdd) T x₀)
    (bddBelow_range_finiteHorizonCost _ _ (abs_finiteStageCost_le hc_bdd) T (empStateMap N x₀))
/-- Optimal `β`-discounted value equivalence (`0 ≤ β < 1`, Section 2 Remark). -/
theorem optDiscountedCost_team_eq_finite {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (x₀ : Fin N → X) :
    optDiscountedCost (fun _ ↦ Set.univ) (vectorKernel Pw P0 f hf) (teamStageCost N c) β x₀ =
      optDiscountedCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) β (empStateMap N x₀) := by
  rw [optDiscountedCost_def, optDiscountedCost_def]; exact optCost_eq_of_realizations x₀
    (fun γ ↦ discountedCost _ _ γ β x₀) (fun π ↦ discountedCost _ _ π β (empStateMap N x₀))
    (fun _ hπ ↦ discountedCost_teamPolicyOfMDPPolicy Pw P0 f hf hc hπ β x₀)
    (fun γ ↦ ⟨_, isAdmissiblePolicy_mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀,
      discountedCost_mdpPolicyOfTeamPolicy Pw P0 f hf hc γ β x₀⟩)
    (bddBelow_range_discountedCost _ _ (abs_teamStageCost_le N hc_bdd) hβ₀ hβ₁ x₀)
    (bddBelow_range_discountedCost _ _ (abs_finiteStageCost_le hc_bdd) hβ₀ hβ₁ (empStateMap N x₀))
/-- Optimal average-cost equivalence (Section 2 Remark, Eq. `opt_cost` vs. `opt_cost2`). -/
theorem optAverageCost_team_eq_finite {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ}
    (hc : Measurable (fun q : X × U × TauCeti.WassersteinSpace 1 X ↦ c q.1 q.2.1 q.2.2))
    {Ck : ℝ} (hc_bdd : ∀ x u μ, |c x u μ| ≤ Ck) (x₀ : Fin N → X) :
    optAverageCost (fun _ ↦ Set.univ) (vectorKernel Pw P0 f hf) (teamStageCost N c) x₀ =
      optAverageCost (finiteAdmissibleActions N) (finiteTransitionKernel Pw P0 f hf)
        (finiteStageCost N c) (empStateMap N x₀) := by
  rw [optAverageCost_def, optAverageCost_def]; exact optCost_eq_of_realizations x₀
    (fun γ ↦ averageCost _ _ γ x₀) (fun π ↦ averageCost _ _ π (empStateMap N x₀))
    (fun _ hπ ↦ averageCost_teamPolicyOfMDPPolicy Pw P0 f hf hc hπ x₀)
    (fun γ ↦ ⟨_, isAdmissiblePolicy_mdpPolicyOfTeamPolicy Pw P0 f hf γ x₀,
      averageCost_mdpPolicyOfTeamPolicy Pw P0 f hf hc γ x₀⟩)
    (bddBelow_range_averageCost _ _ (abs_teamStageCost_le N hc_bdd) x₀)
    (bddBelow_range_averageCost _ _ (abs_finiteStageCost_le hc_bdd) (empStateMap N x₀))
end EquivAndOpt
end EquivalenceResults
end Papers.arxiv_2309_11744
