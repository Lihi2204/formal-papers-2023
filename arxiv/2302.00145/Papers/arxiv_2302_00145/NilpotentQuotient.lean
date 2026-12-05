module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00145.NilpotentExp
public import Papers.arxiv_2302_00145.Solvable
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.Lie.Covering
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.RegularValue.Section
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Relative Compactness on `G ⧸ G⁰` (`Lemma relativelycompact`)

Formalizes `Lemma relativelycompact` (`main.tex:1002-1056`) of Cavalheiro, Santana, Cossich, and
Ayala (`arXiv:2302.00145v6`) without assuming normality of `centerSubgroup I sys.f₀`, plus its
specialization to nilpotent Lie groups with `G⁺ = ⊥` and `G⁻ ≤ Subgroup.center G`
(`main.tex:1067`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Bundle Filter Module.End
open scoped Bundle ContDiff Manifold Pointwise Topology

universe u

section RelativelyCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
  {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}

private lemma mem_centerSubgroup_f₀ (sys : LinearControlSystem I G U) {n : G}
    (hn : n ∈ centerSubgroup I sys.f₀) : sys.f₀ n ∈ centerSubgroup I sys.f₀ := by
  rw [← map_centerSubgroup_self I sys.f₀]; exact Subgroup.mem_map_of_mem _ hn

private lemma mem_centerSubgroup_f₀_symm (sys : LinearControlSystem I G U) {n : G}
    (hn : n ∈ centerSubgroup I sys.f₀) : sys.f₀.symm n ∈ centerSubgroup I sys.f₀ := by
  rw [← map_centerSubgroup_self I sys.f₀] at hn
  obtain ⟨m, hm, rfl⟩ := hn
  change sys.f₀.symm (sys.f₀ m) ∈ _; rwa [sys.f₀.symm_apply_apply]

/-- The homogeneous-space quotient homeomorphism `f̄₀ : (G ⧸ G⁰) ≃ₜ (G ⧸ G⁰)` induced by
`sys.f₀` without requiring `G⁰` to be normal. -/
noncomputable def centerQuotientAut (sys : LinearControlSystem I G U) :
    (G ⧸ centerSubgroup I sys.f₀) ≃ₜ (G ⧸ centerSubgroup I sys.f₀) where
  toFun := Quotient.lift (fun g ↦ (QuotientGroup.mk (sys.f₀ g) : G ⧸ centerSubgroup I sys.f₀))
    fun a b hab ↦ QuotientGroup.eq.mpr <| by
      rw [← map_inv, ← map_mul]
      exact mem_centerSubgroup_f₀ sys (QuotientGroup.leftRel_apply.mp hab)
  invFun := Quotient.lift
    (fun g ↦ (QuotientGroup.mk (sys.f₀.symm g) : G ⧸ centerSubgroup I sys.f₀))
    fun a b hab ↦ QuotientGroup.eq.mpr <| by
      rw [← map_inv, ← map_mul]
      exact mem_centerSubgroup_f₀_symm sys (QuotientGroup.leftRel_apply.mp hab)
  left_inv q := QuotientGroup.induction_on q fun g ↦
    congrArg QuotientGroup.mk (sys.f₀.symm_apply_apply g)
  right_inv q := QuotientGroup.induction_on q fun g ↦
    congrArg QuotientGroup.mk (sys.f₀.apply_symm_apply g)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp sys.f₀.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp sys.f₀.symm.continuous)

@[simp]
theorem centerQuotientAut_mk (sys : LinearControlSystem I G U) (g : G) :
    centerQuotientAut sys (QuotientGroup.mk g) = QuotientGroup.mk (sys.f₀ g) := by
  simp only [centerQuotientAut]; rfl

@[simp]
theorem centerQuotientAut_symm_mk (sys : LinearControlSystem I G U) (g : G) :
    (centerQuotientAut sys).symm (QuotientGroup.mk g) = QuotientGroup.mk (sys.f₀.symm g) := by
  simp only [centerQuotientAut]; rfl

theorem centerQuotientAut_smul (sys : LinearControlSystem I G U) (g : G)
    (q : G ⧸ centerSubgroup I sys.f₀) :
    centerQuotientAut sys (g • q) = (sys.f₀ g) • centerQuotientAut sys q :=
  QuotientGroup.induction_on q fun _ ↦ by
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul, centerQuotientAut_mk, map_mul]

theorem centerQuotientAut_iterate_mk (sys : LinearControlSystem I G U) (k : ℕ) (g : G) :
    ((centerQuotientAut sys)^[k]) (QuotientGroup.mk g) =
      QuotientGroup.mk (sys.autNatPow k g) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, centerQuotientAut_mk, ← sys.autNatPow_succ]

theorem centerQuotientAut_iterate_smul (sys : LinearControlSystem I G U) (k : ℕ) (g : G)
    (q : G ⧸ centerSubgroup I sys.f₀) :
    ((centerQuotientAut sys)^[k]) (g • q) =
      (sys.autNatPow k g) • (((centerQuotientAut sys)^[k]) q) :=
  QuotientGroup.induction_on q fun _ ↦ by
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul, centerQuotientAut_iterate_mk, map_mul]

/-- Homogeneous cocycle identity on `G ⧸ G⁰` (`main.tex:1028-1030`). -/
theorem LinearControlSystem.quotient_mk_traj_add (sys : LinearControlSystem I G U)
    (k l : ℕ) (u : ControlSeq U) :
    (QuotientGroup.mk (sys.traj (k + l) 1 u) : G ⧸ centerSubgroup I sys.f₀) =
      sys.traj k 1 (shift l u) •
        ((centerQuotientAut sys)^[k] (QuotientGroup.mk (sys.traj l 1 u))) := by
  have htraj_add : sys.traj (k + l) 1 u =
      sys.traj k 1 (shift l u) * sys.autNatPow k (sys.traj l 1 u) := by
    rw [sys.traj_def, DiscreteControlSystem.traj_add, ← sys.traj_def, ← sys.traj_def,
      sys.traj_eq_traj_one_mul_autNatPow]
  rw [htraj_add, centerQuotientAut_iterate_mk, MulAction.Quotient.smul_mk, smul_eq_mul]

private lemma tangent_norm_eq {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M]
    [∀ x : M, NormedAddCommGroup (TangentSpace I x)] {p q : M} (hpq : p = q)
    (u : TangentSpace I p) (w : TangentSpace I q) (huw : (u : EM) = (w : EM)) : ‖u‖ = ‖w‖ := by
  subst hpq; exact congrArg norm huw

private lemma mfderiv_apply_congr {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M]
    (φ : M → M) {p q : M} (hpq : p = q) (u : TangentSpace I p) (w : TangentSpace I q)
    (huw : (u : EM) = (w : EM)) : (mfderiv I I φ p u : EM) = (mfderiv I I φ q w : EM) := by
  subst hpq; exact congrArg (fun t : TangentSpace I p ↦ (mfderiv I I φ p t : EM)) huw

/-- Riemannian contraction estimate (`main.tex:1015-1026`) on the homogeneous space
`M := G ⧸ centerSubgroup I sys.f₀`, without assuming normality of `G⁰`. -/
theorem LinearControlSystem.quotient_autNatPow_dist_le_of_riemannian
    (sys : LinearControlSystem I G U)
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    [ChartedSpace HM (G ⧸ centerSubgroup I sys.f₀)]
    [RiemannianBundle (fun x : G ⧸ centerSubgroup I sys.f₀ ↦ TangentSpace IM x)]
    (ms : MetricSpace (G ⧸ centerSubgroup I sys.f₀))
    (hms_top : ms.toUniformSpace.toTopologicalSpace =
      QuotientGroup.instTopologicalSpace (centerSubgroup I sys.f₀))
    (hms_riem : let _ := ms.replaceTopology hms_top.symm
      IsRiemannianManifold IM (G ⧸ centerSubgroup I sys.f₀))
    (hmk_smooth : ContMDiff I IM ∞ (QuotientGroup.mk : G → G ⧸ centerSubgroup I sys.f₀))
    (hfbar_smooth : ContMDiff IM IM ∞ (centerQuotientAut sys))
    (hsmul_smooth : ∀ g : G,
      ContMDiff IM IM ∞ (fun y : G ⧸ centerSubgroup I sys.f₀ ↦ g • y))
    (hsmul_norm : ∀ (g : G) (x : G ⧸ centerSubgroup I sys.f₀) (v : TangentSpace IM x),
      ‖mfderiv IM IM (fun y : G ⧸ centerSubgroup I sys.f₀ ↦ g • y) x v‖ = ‖v‖)
    {K : ℝ} (hK : 0 < K)
    (hlift : ∀ v : TangentSpace IM
      (QuotientGroup.mk (1 : G) : G ⧸ centerSubgroup I sys.f₀),
      ∃ X ∈ (_root_.Papers.arxiv_2302_00145.lieAut I sys.f₀).stableSubalgebra,
        mfderiv I IM (QuotientGroup.mk : G → G ⧸ centerSubgroup I sys.f₀) 1
          (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G) X) = v ∧
        ‖X‖ ≤ K * ‖v‖) :
    let _ := ms.replaceTopology hms_top.symm
    ∃ C > 0, ∃ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x y : G ⧸ centerSubgroup I sys.f₀),
      dist (((centerQuotientAut sys)^[k]) x) (((centerQuotientAut sys)^[k]) y) ≤
        C * σ ^ k * dist x y := by
  let _ := ms.replaceTopology hms_top.symm
  have : IsRiemannianManifold IM (G ⧸ centerSubgroup I sys.f₀) := hms_riem
  let M := G ⧸ centerSubgroup I sys.f₀; let fbar := centerQuotientAut sys
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  obtain ⟨C₀, hC₀, σ, hσ, hstab⟩ :=
    LieEquiv.exists_norm_pow_le_of_stable ξ (normSeminorm ℝ (LeftInvariantDerivation I G))
      (fun x hx ↦ norm_eq_zero.mp (by simpa using hx))
  let dπ : E →L[ℝ] TangentSpace IM (QuotientGroup.mk (1 : G) : M) :=
    mfderiv I IM (QuotientGroup.mk : G → M) 1
  let Mπ : ℝ := ‖dπ‖ + 1
  have hMπ : 0 < Mπ := by dsimp only [Mπ]; linarith [norm_nonneg dπ]
  let C : ℝ := Mπ * C₀ * K
  have hC : 0 < C := mul_pos (mul_pos hMπ hC₀) hK
  refine ⟨C, hC, σ, hσ, fun k x y ↦ ?_⟩
  have hf₀_sm : ContMDiff I I ∞ (sys.f₀ : G → G) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I) (I' := I) sys.f₀ sys.f₀.continuous
  have hp_sm : ∀ m : ℕ, ContMDiff I I ∞ (sys.autNatPow m : G → G) := fun m ↦ by
    induction m with
    | zero =>
      rw [show (sys.autNatPow 0 : G → G) = id from funext fun g ↦ by simp]; exact contMDiff_id
    | succ m ihm =>
      rw [show (sys.autNatPow (m + 1) : G → G) = sys.f₀ ∘ sys.autNatPow m from
        funext (sys.autNatPow_succ m)]
      exact hf₀_sm.comp ihm
  have hderiv_one : ∀ v : TangentSpace IM (QuotientGroup.mk (1 : G) : M),
      ‖mfderiv IM IM (fbar^[k]) (QuotientGroup.mk (1 : G)) v‖ ≤ C * σ ^ k * ‖v‖ := by
    intro v
    obtain ⟨X, hX_mem, hX_map, hX_norm⟩ := hlift v
    let eG := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
    let x₀ : TangentSpace I (1 : G) := eG X
    have hlie_step : ∀ Y : LeftInvariantDerivation I G,
        (mfderiv I I (sys.f₀ : G → G) 1 (eG Y : TangentSpace I (1 : G)) : E) = eG (ξ Y) := by
      intro Y
      let φm := (continuousMulEquivToHom sys.f₀).toContMDiffMonoidMorphism I I
      have hcoe : (φm : G → G) = sys.f₀ :=
        (ContinuousMonoidHom.coe_toContMDiffMonoidMorphism
          (I := I) (I' := I) (continuousMulEquivToHom sys.f₀)).trans (funext fun _ ↦ by simp)
      have hlie := (_root_.leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap
        φm Y).symm
      rw [lieAut_apply, ContinuousMonoidHom.lieMap_def]
      change (mfderiv I I (sys.f₀ : G → G) 1 (eG Y) : E) = eG (lieMap φm Y)
      rw [← hcoe]; exact hlie
    have hpow_lie_all : ∀ m : ℕ, (mfderiv I I (sys.autNatPow m) 1 x₀ : E) =
        eG ((((ξ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I G) :
          Module.End ℝ (LeftInvariantDerivation I G)) ^ m) X) := by
      intro m; induction m with
      | zero =>
        rw [show (sys.autNatPow 0 : G → G) = id from funext fun _ ↦ by simp,
          mfderiv_id, ContinuousLinearMap.id_apply]; rfl
      | succ m ihm =>
        have hc := mfderiv_comp (1 : G) (hf₀_sm.mdifferentiableAt (by simp))
          ((hp_sm m).mdifferentiableAt (by simp))
        have hstep : (sys.autNatPow (m + 1) : G → G) = sys.f₀ ∘ sys.autNatPow m :=
          funext (sys.autNatPow_succ m)
        rw [hstep, hc, ContinuousLinearMap.comp_apply,
          mfderiv_apply_congr I (sys.f₀ : G → G) (map_one (sys.autNatPow m)) _ _ ihm,
          hlie_step, pow_succ', mul_apply_eq_comp]; rfl
    have hc1 := mfderiv_comp (1 : G) ((hfbar_smooth.iterate k).mdifferentiableAt (by simp))
      (hmk_smooth.mdifferentiableAt (by simp))
    have hc2 := mfderiv_comp (1 : G) (hmk_smooth.mdifferentiableAt (by simp))
      ((hp_sm k).mdifferentiableAt (by simp))
    have hfbar1 : (fbar^[k]) (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G) := by
      rw [centerQuotientAut_iterate_mk, map_one]
    let yk : E := mfderiv I I (sys.autNatPow k) 1 x₀
    let rhs : TangentSpace IM (QuotientGroup.mk (1 : G) : M) := dπ yk
    have heq_f : (mfderiv IM IM (fbar^[k]) (QuotientGroup.mk (1 : G)) v : EM) = (rhs : EM) := by
      rw [← (hX_map : mfderiv I IM (QuotientGroup.mk : G → M) 1 x₀ = v)]
      have ha : mfderiv IM IM (fbar^[k]) (QuotientGroup.mk (1 : G))
          (mfderiv I IM (QuotientGroup.mk : G → M) 1 x₀) =
          mfderiv I IM ((fbar^[k]) ∘ (QuotientGroup.mk : G → M)) 1 x₀ := by
        rw [hc1, ContinuousLinearMap.comp_apply]
      have hb : mfderiv I IM ((QuotientGroup.mk : G → M) ∘ sys.autNatPow k) 1 x₀ =
          mfderiv I IM (QuotientGroup.mk : G → M) ((sys.autNatPow k) 1)
            (mfderiv I I (sys.autNatPow k) 1 x₀) := by
        rw [hc2, ContinuousLinearMap.comp_apply]
      have hcomm : (fbar^[k]) ∘ (QuotientGroup.mk : G → M) =
          (QuotientGroup.mk : G → M) ∘ sys.autNatPow k :=
        funext (centerQuotientAut_iterate_mk sys k)
      have h1 : (mfderiv I IM (QuotientGroup.mk : G → M) ((sys.autNatPow k) 1)
          (mfderiv I I (sys.autNatPow k) 1 x₀) : EM) = (rhs : EM) := by
        rw [map_one]; rfl
      rw [ha, hcomm, hb, h1]
    rw [tangent_norm_eq IM hfbar1 _ rhs heq_f]
    calc ‖rhs‖ ≤ ‖dπ‖ * ‖yk‖ := dπ.le_opNorm yk
      _ ≤ Mπ * ‖((((ξ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I G) :
            Module.End ℝ (LeftInvariantDerivation I G)) ^ k) X)‖ := by
          dsimp only [yk]; rw [hpow_lie_all k, eG.norm_map]
          exact mul_le_mul_of_nonneg_right (by dsimp [Mπ]; linarith) (norm_nonneg _)
      _ ≤ Mπ * (C₀ * σ ^ k * ‖X‖) := mul_le_mul_of_nonneg_left (hstab k X hX_mem) hMπ.le
      _ ≤ Mπ * (C₀ * σ ^ k * (K * ‖v‖)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hX_norm (mul_nonneg hC₀.le (pow_nonneg hσ.1.le k))) hMπ.le
      _ = C * σ ^ k * ‖v‖ := by dsimp [C]; ring
  have hderiv_all : ∀ (z : M) (w : TangentSpace IM z),
      ‖mfderiv IM IM (fbar^[k]) z w‖ ≤ C * σ ^ k * ‖w‖ := by
    intro z w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    let Lg : M → M := fun y ↦ g • y; let Lginv : M → M := fun y ↦ g⁻¹ • y
    let Lfg : M → M := fun y ↦ (sys.autNatPow k g) • y
    have hginv1 : Lginv (QuotientGroup.mk g) = QuotientGroup.mk (1 : G) := by
      dsimp [Lginv]; rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
    have hLg1 : Lg (QuotientGroup.mk (1 : G)) = QuotientGroup.mk g := by
      dsimp [Lg]; rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    let v : TangentSpace IM (QuotientGroup.mk (1 : G) : M) :=
      mfderiv IM IM Lginv (QuotientGroup.mk g) w
    have hw_eq : (mfderiv IM IM Lg (QuotientGroup.mk (1 : G)) v : EM) = (w : EM) := by
      have hc := mfderiv_comp (QuotientGroup.mk g)
        ((hsmul_smooth g).mdifferentiableAt (x := Lginv (QuotientGroup.mk g)) (by simp))
        ((hsmul_smooth g⁻¹).mdifferentiableAt (x := QuotientGroup.mk g) (by simp))
      have hcomp : Lg ∘ Lginv = id := by
        ext y; dsimp [Lg, Lginv]; rw [smul_smul, mul_inv_cancel, one_smul]
      have ha : (mfderiv IM IM Lg (QuotientGroup.mk (1 : G)) v : EM) =
          (mfderiv IM IM Lg (Lginv (QuotientGroup.mk g))
            (mfderiv IM IM Lginv (QuotientGroup.mk g) w) : EM) :=
        mfderiv_apply_congr IM Lg hginv1.symm v _ rfl
      have hb : (mfderiv IM IM Lg (Lginv (QuotientGroup.mk g))
            (mfderiv IM IM Lginv (QuotientGroup.mk g) w) : EM) =
          (mfderiv IM IM (Lg ∘ Lginv) (QuotientGroup.mk g) w : EM) := by
        rw [← ContinuousLinearMap.comp_apply, ← hc]
      rw [ha, hb, hcomp, mfderiv_id, ContinuousLinearMap.id_apply]
    have hconj : (fbar^[k]) ∘ Lg = Lfg ∘ (fbar^[k]) :=
      funext (centerQuotientAut_iterate_smul sys k g)
    have hfbar1 : (fbar^[k]) (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G) := by
      rw [centerQuotientAut_iterate_mk, map_one]
    have hbase : (fbar^[k]) (QuotientGroup.mk g) = Lfg (QuotientGroup.mk (1 : G)) := by
      rw [centerQuotientAut_iterate_mk]
      dsimp [Lfg]; rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    have hc1 := mfderiv_comp (QuotientGroup.mk (1 : G) : M)
      ((hfbar_smooth.iterate k).mdifferentiableAt (x := Lg (QuotientGroup.mk (1 : G))) (by simp))
      ((hsmul_smooth g).mdifferentiableAt (x := QuotientGroup.mk (1 : G)) (by simp))
    have hc2 := mfderiv_comp (QuotientGroup.mk (1 : G) : M)
      ((hsmul_smooth (sys.autNatPow k g)).mdifferentiableAt
        (x := (fbar^[k]) (QuotientGroup.mk (1 : G))) (by simp))
      ((hfbar_smooth.iterate k).mdifferentiableAt (x := QuotientGroup.mk (1 : G)) (by simp))
    let u : TangentSpace IM (QuotientGroup.mk (1 : G) : M) :=
      (mfderiv IM IM (fbar^[k]) (QuotientGroup.mk (1 : G)) v : EM)
    have hstep_eq : (mfderiv IM IM (fbar^[k]) (QuotientGroup.mk g) w : EM) =
        (mfderiv IM IM Lfg (QuotientGroup.mk (1 : G)) u : EM) := by
      have ha : (mfderiv IM IM (fbar^[k]) (QuotientGroup.mk g) w : EM) =
          (mfderiv IM IM ((fbar^[k]) ∘ Lg) (QuotientGroup.mk (1 : G)) v : EM) := by
        rw [hc1, ContinuousLinearMap.comp_apply]
        exact mfderiv_apply_congr IM (fbar^[k]) hLg1.symm w _ hw_eq.symm
      have hb : (mfderiv IM IM (Lfg ∘ (fbar^[k])) (QuotientGroup.mk (1 : G)) v : EM) =
          (mfderiv IM IM Lfg (QuotientGroup.mk (1 : G)) u : EM) := by
        rw [hc2, ContinuousLinearMap.comp_apply]
        exact mfderiv_apply_congr IM Lfg hfbar1 _ u rfl
      rw [ha, hconj, hb]
    rw [tangent_norm_eq IM hbase _ _ hstep_eq,
      hsmul_norm (sys.autNatPow k g) (QuotientGroup.mk (1 : G)) u,
      tangent_norm_eq IM hfbar1.symm u _ rfl]
    calc ‖mfderiv IM IM (fbar^[k]) (QuotientGroup.mk (1 : G)) v‖ ≤ C * σ ^ k * ‖v‖ := hderiv_one v
      _ = C * σ ^ k * ‖w‖ := by
          congr 1; rw [← hsmul_norm g (QuotientGroup.mk (1 : G)) v]
          exact tangent_norm_eq IM hLg1 _ w hw_eq
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hCk_pos : 0 < C * σ ^ k := mul_pos hC (pow_pos hσ.1 k)
  let δ : ℝ := ε / (C * σ ^ k)
  have hδ : 0 < δ := div_pos hε hCk_pos
  obtain ⟨γ, hγ0, hγ1, hγ_diff, hγ_len⟩ :=
    TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := IM)
      (lt_add_of_pos_right (dist x y) hδ)
  let γ' : ℝ → M := (fbar^[k]) ∘ γ
  have hγ'_diff : CMDiff[Set.Icc 0 1] 1 γ' :=
    ((hfbar_smooth.iterate k).of_le (by simp)).comp_contMDiffOn hγ_diff
  have hlen_le : Manifold.pathELength IM γ' 0 1 ≤
      ENNReal.ofReal (C * σ ^ k) * Manifold.pathELength IM γ 0 1 := by
    simp only [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) IM γ t :=
      ((hγ_diff t (Set.Ioo_subset_Icc_self ht)).mdifferentiableWithinAt
        (by simp)).mdifferentiableAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Set.Ioo_subset_Icc_self)
    have hc := mfderiv_comp t ((hfbar_smooth.iterate k).mdifferentiableAt (x := γ t) (by simp))
      hγ_at
    have hvel : mfderiv 𝓘(ℝ, ℝ) IM γ' t 1 =
        mfderiv IM IM (fbar^[k]) (γ t) (mfderiv 𝓘(ℝ, ℝ) IM γ t 1) := by
      change mfderiv 𝓘(ℝ, ℝ) IM ((fbar^[k]) ∘ γ) t 1 = _; rw [hc, ContinuousLinearMap.comp_apply]
    rw [hvel, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCk_pos.le]
    exact ENNReal.ofReal_le_ofReal (hderiv_all (γ t) (mfderiv 𝓘(ℝ, ℝ) IM γ t 1))
  have hlen_lt : Manifold.pathELength IM γ' 0 1 <
      ENNReal.ofReal (C * σ ^ k * (dist x y + δ)) := by
    rw [ENNReal.ofReal_mul hCk_pos.le]
    exact hlen_le.trans_lt (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hCk_pos).ne'
      ENNReal.ofReal_ne_top hγ_len)
  have hdist_le := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength (I := IM) hγ'_diff
    (show γ' 0 = (fbar^[k]) x by simp [γ', hγ0])
    (show γ' 1 = (fbar^[k]) y by simp [γ', hγ1]) zero_le_one hlen_lt.ne_top
  exact hdist_le.trans <| by
    rw [← show C * σ ^ k * (dist x y + δ) = C * σ ^ k * dist x y + ε from by
        dsimp [δ]; rw [mul_add, mul_div_cancel₀ _ hCk_pos.ne'],
      ← ENNReal.toReal_ofReal (mul_nonneg hCk_pos.le (add_nonneg dist_nonneg hδ.le))]
    exact (ENNReal.toReal_le_toReal hlen_lt.ne_top ENNReal.ofReal_ne_top).mpr hlen_lt.le

/-- `Lemma relativelycompact` (`main.tex:1002-1055`), metric boundedness on `M := G ⧸ G⁰` without
assuming normality of `G⁰`: under a `G`-invariant metric and exponential contraction of `f̄₀` on
`M`, the projection `π(ℛ(1))` is bounded in `M`. -/
theorem LinearControlSystem.isBounded_quotient_reachable_one_of_unstable_eq_bot
    (sys : LinearControlSystem I G U)
    (ms : MetricSpace (G ⧸ centerSubgroup I sys.f₀))
    (hms_top : ms.toUniformSpace.toTopologicalSpace =
      QuotientGroup.instTopologicalSpace (centerSubgroup I sys.f₀))
    (hiso : ∀ g : G, @Isometry (G ⧸ centerSubgroup I sys.f₀) (G ⧸ centerSubgroup I sys.f₀)
      ms.toPseudoEMetricSpace ms.toPseudoEMetricSpace (fun x ↦ g • x))
    {C σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hcontr : let _ := ms.replaceTopology hms_top.symm
      ∀ (k : ℕ) (x y : G ⧸ centerSubgroup I sys.f₀),
        dist (((centerQuotientAut sys)^[k]) x) (((centerQuotientAut sys)^[k]) y) ≤
          C * σ ^ k * dist x y) :
    let _ := ms.replaceTopology hms_top.symm
    Bornology.IsBounded
      ((QuotientGroup.mk : G → G ⧸ centerSubgroup I sys.f₀) '' sys.reachable 1) := by
  let ms' : MetricSpace (G ⧸ centerSubgroup I sys.f₀) := ms.replaceTopology hms_top.symm
  have hms'_eq : ms' = ms := MetricSpace.replaceTopology_eq ms hms_top.symm
  let _ := ms'
  have hiso' : ∀ g : G, Isometry (fun x : G ⧸ centerSubgroup I sys.f₀ ↦ g • x) := by
    change ∀ g : G, @Isometry (G ⧸ centerSubgroup I sys.f₀) (G ⧸ centerSubgroup I sys.f₀)
      ms'.toPseudoEMetricSpace ms'.toPseudoEMetricSpace (fun x ↦ g • x)
    rw [hms'_eq]; exact hiso
  let M := G ⧸ centerSubgroup I sys.f₀
  let fbar := centerQuotientAut sys
  let q₀ : M := QuotientGroup.mk (1 : G)
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp sys.isCompact_U
  have hneU : Nonempty U := sys.nonempty_U.to_subtype
  let φU : U → ℝ := fun u ↦ dist (QuotientGroup.mk (sys.f 1 u.1) : M) q₀
  have hφU_cont : Continuous φU := Continuous.dist
    (continuous_quot_mk.comp (continuousOn_iff_continuous_domRestrict.mp sys.continuousOn_f_one))
    continuous_const
  let a : ℝ := sSup (φU '' Set.univ)
  have ha_mem : ∀ u : U, dist (QuotientGroup.mk (sys.f 1 u.1) : M) q₀ ≤ a :=
    fun u ↦ le_csSup (isCompact_univ.image hφU_cont).bddAbove ⟨u, trivial, rfl⟩
  have ha_nonneg : 0 ≤ a := by obtain ⟨u₀⟩ := hneU; exact dist_nonneg.trans (ha_mem u₀)
  let C' : ℝ := max C 1
  have hfbar1 : ∀ k : ℕ, (fbar^[k]) q₀ = q₀ := fun k ↦ by
    dsimp [fbar, q₀]; rw [centerQuotientAut_iterate_mk, map_one]
  have hbound : ∀ (k : ℕ) (u : ControlSeq U),
      dist (QuotientGroup.mk (sys.traj k 1 u) : M) q₀ ≤
        C' * a * ∑ i ∈ Finset.range k, σ ^ i := by
    intro k; induction k with
    | zero => intro u; simp [q₀]
    | succ k ih =>
      intro u
      have htraj1 : sys.traj 1 1 u = sys.f 1 (u 0).1 := by rw [sys.traj_succ, sys.traj_zero]
      rw [LinearControlSystem.quotient_mk_traj_add sys k 1 u, htraj1]
      let gk : G := sys.traj k 1 (shift 1 u)
      let y1 : M := QuotientGroup.mk (sys.f 1 (u 0).1)
      have hiso_eq : dist (gk • (fbar^[k]) y1) (QuotientGroup.mk gk) =
          dist ((fbar^[k]) y1) q₀ := by
        simpa [q₀, MulAction.Quotient.smul_mk] using (hiso' gk).dist_eq ((fbar^[k]) y1) q₀
      have hc_step : dist ((fbar^[k]) y1) q₀ ≤ C * σ ^ k * dist y1 q₀ := by
        simpa [fbar, hfbar1 k] using hcontr k y1 q₀
      have h1_le : C * σ ^ k * dist y1 q₀ ≤ C' * a * σ ^ k := by
        calc C * σ ^ k * dist y1 q₀ ≤ C' * σ ^ k * a := mul_le_mul
              (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hσ0 k))
              (ha_mem (u 0)) dist_nonneg
              (mul_nonneg (zero_le_one.trans (le_max_right C 1)) (pow_nonneg hσ0 k))
          _ = C' * a * σ ^ k := by ring
      calc dist (gk • (fbar^[k]) y1) q₀
          ≤ dist (gk • (fbar^[k]) y1) (QuotientGroup.mk gk) +
              dist (QuotientGroup.mk gk : M) q₀ := dist_triangle _ _ _
        _ = dist ((fbar^[k]) y1) q₀ + dist (QuotientGroup.mk gk : M) q₀ := by rw [hiso_eq]
        _ ≤ C' * a * σ ^ k + C' * a * ∑ i ∈ Finset.range k, σ ^ i :=
            add_le_add (hc_step.trans h1_le) (ih (shift 1 u))
        _ = C' * a * ∑ i ∈ Finset.range (k + 1), σ ^ i := by
            rw [Finset.sum_range_succ]; ring
  refine Metric.isBounded_closedBall (x := q₀) (r := C' * a / (1 - σ)) |>.subset ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hy
  obtain ⟨k, _, hyk⟩ := hy
  rw [DiscreteControlSystem.mem_reachableAt_iff] at hyk
  obtain ⟨u, rfl⟩ := hyk
  rw [Metric.mem_closedBall, ← sys.traj_def]
  have hgeom : ∑ i ∈ Finset.range k, σ ^ i ≤ (1 - σ)⁻¹ := by
    rw [geom_sum_eq hσ1.ne, div_eq_mul_inv, show (σ ^ k - 1) * (σ - 1)⁻¹ = (1 - σ ^ k) * (1 - σ)⁻¹
      from by rw [show σ - 1 = -(1 - σ) by ring, inv_neg, mul_neg, ← neg_mul]; congr 1; ring]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hσ1).le)
      (by linarith [pow_nonneg hσ0 k])
  exact (hbound k u).trans ((mul_le_mul_of_nonneg_left hgeom
    (mul_nonneg (zero_le_one.trans (le_max_right C 1)) ha_nonneg)).trans_eq
    (div_eq_mul_inv _ _).symm)

private theorem isCompact_closure_reachable_one_inter_stableSubgroup_aux
    (sys : LinearControlSystem I G U)
    (ms : MetricSpace (G ⧸ centerSubgroup I sys.f₀))
    (hms_top : ms.toUniformSpace.toTopologicalSpace =
      QuotientGroup.instTopologicalSpace (centerSubgroup I sys.f₀))
    (hproper : @ProperSpace (G ⧸ centerSubgroup I sys.f₀) ms.toPseudoMetricSpace)
    (hiso : ∀ g : G, @Isometry (G ⧸ centerSubgroup I sys.f₀) (G ⧸ centerSubgroup I sys.f₀)
      ms.toPseudoEMetricSpace ms.toPseudoEMetricSpace (fun x ↦ g • x))
    {C σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hcontr : let _ := ms.replaceTopology hms_top.symm
      ∀ (k : ℕ) (x y : G ⧸ centerSubgroup I sys.f₀),
        dist (((centerQuotientAut sys)^[k]) x) (((centerQuotientAut sys)^[k]) y) ≤
          C * σ ^ k * dist x y)
    (e : stableSubgroup I sys.f₀ ≃ₜ (G ⧸ centerSubgroup I sys.f₀))
    (he : ∀ x : stableSubgroup I sys.f₀, e x = QuotientGroup.mk x.1) :
    IsCompact (closure (sys.reachable 1 ∩ (stableSubgroup I sys.f₀ : Set G))) := by
  let ms' : MetricSpace (G ⧸ centerSubgroup I sys.f₀) := ms.replaceTopology hms_top.symm
  have hms'_eq : ms' = ms := MetricSpace.replaceTopology_eq ms hms_top.symm
  have hcomp_M : IsCompact
      (closure ((QuotientGroup.mk : G → G ⧸ centerSubgroup I sys.f₀) '' sys.reachable 1)) := by
    let _ := ms'
    have _ : ProperSpace (G ⧸ centerSubgroup I sys.f₀) := by
      change @ProperSpace (G ⧸ centerSubgroup I sys.f₀) ms'.toPseudoMetricSpace
      rw [hms'_eq]; exact hproper
    exact (sys.isBounded_quotient_reachable_one_of_unstable_eq_bot ms hms_top
      hiso hσ0 hσ1 hcontr).isCompact_closure
  let S_sub : Set (stableSubgroup I sys.f₀) := Subtype.val ⁻¹' sys.reachable 1
  have hcomp_img : IsCompact (closure (e '' S_sub)) := hcomp_M.of_isClosed_subset isClosed_closure
    (isClosed_closure.closure_subset_iff.mpr fun _ ⟨x, hx, h⟩ ↦
      h ▸ subset_closure ⟨x.1, hx, (he x).symm⟩)
  rw [← e.image_closure S_sub] at hcomp_img
  have hcomp_S : IsCompact (closure S_sub) :=
    (e.isClosedEmbedding.isCompact_preimage hcomp_img).of_isClosed_subset
      isClosed_closure fun x hx ↦ ⟨x, hx, rfl⟩
  have hsub_cl : closure ((Subtype.val : stableSubgroup I sys.f₀ → G) '' S_sub) ⊆
      (Subtype.val : stableSubgroup I sys.f₀ → G) '' closure S_sub :=
    closure_minimal (Set.image_mono subset_closure) (hcomp_S.image continuous_subtype_val).isClosed
  have hset_eq : (Subtype.val : stableSubgroup I sys.f₀ → G) '' S_sub =
      sys.reachable 1 ∩ (stableSubgroup I sys.f₀ : Set G) := by
    ext g; simp only [S_sub, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ ⟨hx, x.2⟩, fun ⟨hg1, hg2⟩ ↦ ⟨⟨g, hg2⟩, hg1, rfl⟩⟩
  rw [← hset_eq]
  exact (hcomp_S.image continuous_subtype_val).of_isClosed_subset isClosed_closure hsub_cl

end RelativelyCompact

section NilpotentSpecialization

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Specialization of `Lemma relativelycompact` (`main.tex:1067`): on a connected, simply
connected nilpotent real Lie group `G` with `G⁺ = ⊥` and `G⁻ ≤ Z(G)`, the intersection
`ℛ(1) ∩ G⁻` is relatively compact in `G`. -/
theorem LinearControlSystem.isCompact_closure_reachable_one_inter_stableSubgroup_of_nilpotent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [SimplyConnectedSpace G]
    [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    (hunst : unstableSubgroup I sys.f₀ = ⊥)
    (hstab_Z : stableSubgroup I sys.f₀ ≤ Subgroup.center G) :
    IsCompact (closure (sys.reachable 1 ∩ (stableSubgroup I sys.f₀ : Set G))) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := I.locallyCompactSpace; let _ := ChartedSpace.locallyCompactSpace H G
  let _ : SigmaCompactSpace G := sigmaCompactSpace_of_connected_locallyCompact
  let _ := I.toHomeomorph.secondCountableTopology
  let _ := ChartedSpace.secondCountable_of_sigmaCompact H G
  let _ := LieAlgebra.isSolvable_of_isNilpotent (LeftInvariantDerivation I G)
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  have hunst_alg : ξ.unstableSubalgebra = ⊥ := eq_bot_iff.mpr fun X hX ↦ by
    have hmem : lieExp (I := I) X ∈ unstableSubgroup I sys.f₀ := by
      rw [unstableSubgroup_def]; exact Subgroup.subset_closure ⟨X, hX, rfl⟩
    rw [hunst, Subgroup.mem_bot, ← lieExp_zero (I := I) (G := G)] at hmem
    exact (lieExp_bijective_of_nilpotent I (G := G)).injective hmem
  have hG0_closed : IsClosed (centerSubgroup I sys.f₀ : Set G) := by
    rw [centerSubgroup_def]; exact isClosed_subgroup_closure_lieExp I _
  have hG0_conn : IsConnected (centerSubgroup I sys.f₀ : Set G) := by
    rw [centerSubgroup_def]; exact isConnected_closure_image_lieExp I _
  have hGm_closed : IsClosed (stableSubgroup I sys.f₀ : Set G) := by
    rw [stableSubgroup_def]; exact isClosed_subgroup_closure_lieExp I _
  have hGm_conn : IsConnected (stableSubgroup I sys.f₀ : Set G) := by
    rw [stableSubgroup_def]; exact isConnected_closure_image_lieExp I _
  have hprod_G : (Set.univ : Set G) =
      (centerSubgroup I sys.f₀ : Set G) * (stableSubgroup I sys.f₀ : Set G) := by
    have h := decomposable_centerUnstable_mul_stable I sys.f₀
    rwa [centerUnstableSubgroup_def, hunst, bot_sup_eq] at h
  have hG0_normal : (centerSubgroup I sys.f₀).Normal := ⟨fun n hn g ↦ by
    obtain ⟨c, hc, b, hb, rfl⟩ := Set.mem_mul.mp (by rw [← hprod_G]; exact Set.mem_univ g)
    have hcb : (c * b) * n * (c * b)⁻¹ = c * n * c⁻¹ := by
      calc (c * b) * n * (c * b)⁻¹ = c * (b * n) * (b⁻¹ * c⁻¹) := by group
        _ = c * (n * b) * (b⁻¹ * c⁻¹) := by rw [Subgroup.mem_center_iff.mp (hstab_Z hb) n]
        _ = c * n * c⁻¹ := by group
    rw [hcb]; exact (centerSubgroup I sys.f₀).mul_mem
      ((centerSubgroup I sys.f₀).mul_mem hc hn) ((centerSubgroup I sys.f₀).inv_mem hc)⟩
  obtain ⟨Q, hQ1, hQ2, hQ3, csQ, hLieQ, hT2Q, _⟩ :=
    exists_quotient_lieGroup_data I (centerSubgroup I sys.f₀) hG0_closed
  let _ := hQ1; let _ := hQ2; let _ := hQ3; let _ := csQ; let _ := hLieQ; let _ := hT2Q
  let M := G ⧸ centerSubgroup I sys.f₀
  have _ : IsTopologicalGroup M := topologicalGroup_of_lieGroup 𝓘(ℝ, Q) ∞
  have _ : ConnectedSpace M := QuotientGroup.mk_surjective.connectedSpace continuous_quot_mk
  let B := Module.finBasis ℝ Q
  let b0 : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        { toFun := fun w ↦ ∑ i, B.equivFun v i * B.equivFun w i
          map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r w ↦ by
            simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun v₁ v₂ ↦ by ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext w
        change (∑ i, B.equivFun (r • v) i * B.equivFun w i) =
          r * (∑ i, B.equivFun v i * B.equivFun w i)
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  let bQ : Q →L[ℝ] Q →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (b0 v).toContinuousLinearMap
      map_add' := fun v₁ v₂ ↦ by ext w; simp [map_add]
      map_smul' := fun r v ↦ by ext w; simp [map_smul] }
  let b : TangentSpace 𝓘(ℝ, Q) (1 : M) →L[ℝ] TangentSpace 𝓘(ℝ, Q) (1 : M) →L[ℝ] ℝ := bQ
  have hsymm : ∀ v w : TangentSpace 𝓘(ℝ, Q) (1 : M), b v w = b w v := fun v w ↦ by
    change ∑ i, B.equivFun v i * B.equivFun w i = ∑ i, B.equivFun w i * B.equivFun v i
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hpos : ∀ v : TangentSpace 𝓘(ℝ, Q) (1 : M), v ≠ 0 → 0 < b v v := fun v hv ↦ by
    have ⟨i₀, hi₀⟩ : ∃ i, B.equivFun v i ≠ 0 := by
      by_contra h; push Not at h
      exact (hv : (v : Q) ≠ 0) (B.equivFun.injective
        (funext fun i ↦ (h i).trans (show (0 : ℝ) = B.equivFun (0 : Q) i by simp)))
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  let gM := TauCeti.leftInvariantMetric (I := 𝓘(ℝ, Q)) (G := M) (m := ∞) (n := ∞)
    (by simp) b hsymm hpos
  let _ : Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Q) x) := ⟨gM.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Q) ∞ Q (fun x : M ↦ TangentSpace 𝓘(ℝ, Q) x) :=
    Bundle.instIsContMDiffRiemannianBundle gM
  have _ : IsContinuousRiemannianBundle Q (fun x : M ↦ TangentSpace 𝓘(ℝ, Q) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, Q)) (n := ∞)
  let ms : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, Q) M
  have hms_top : ms.toUniformSpace.toTopologicalSpace =
      QuotientGroup.instTopologicalSpace (centerSubgroup I sys.f₀) := rfl
  let ms' : MetricSpace M := ms.replaceTopology hms_top.symm
  have hms'_eq : ms' = ms := MetricSpace.replaceTopology_eq ms hms_top.symm
  have hms_riem : let _ := ms'; IsRiemannianManifold 𝓘(ℝ, Q) M := by
    let _ := ms; exact hms'_eq.symm ▸ (inferInstance : IsRiemannianManifold 𝓘(ℝ, Q) M)
  have hproper : @ProperSpace M ms.toPseudoMetricSpace := by
    let _ := ms; have _ : CompleteSpace M := TauCeti.completeSpace_leftInvariantMetric
      (I := 𝓘(ℝ, Q)) (G := M) (by simp) b hsymm hpos
    exact TauCeti.Manifold.properSpace_of_completeSpace 𝓘(ℝ, Q)
  let Φg (g : G) := TauCeti.mulLeftIsom (I := 𝓘(ℝ, Q)) (G := M)
    (TauCeti.inner_mulInvariantVectorField_leftInvariantMetric (by simp) b hsymm hpos)
    (QuotientGroup.mk g)
  have hΦ_eq (g : G) : (fun y : M ↦ g • y) = Φg g := funext fun y ↦
    QuotientGroup.induction_on y fun _ ↦ by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul, TauCeti.mulLeftIsom_apply]
  have hsmul_smooth (g : G) : ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, Q) ∞ (fun y : M ↦ g • y) := by
    rw [hΦ_eq g]; exact (Φg g).toDiffeomorph.contMDiff
  have hsmul_norm (g : G) (x : M) (v : TangentSpace 𝓘(ℝ, Q) x) :
      ‖mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) (fun y : M ↦ g • y) x v‖ = ‖v‖ := by
    have hdv : ∀ φ : M → M, φ = Φg g → (mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) φ x v : Q) =
        (mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) (Φg g) x v : Q) := by rintro _ rfl; rfl
    rw [tangent_norm_eq 𝓘(ℝ, Q) (congrFun (hΦ_eq g) x) _ _ (hdv _ (hΦ_eq g)),
      (Φg g).norm_mfderiv x v]
  have hiso (g : G) : @Isometry M M ms.toPseudoEMetricSpace ms.toPseudoEMetricSpace
      (fun y : M ↦ g • y) := by
    let _ := ms; rw [hΦ_eq g]; refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_edist, dist_edist, IsRiemannianManifold.out (I := 𝓘(ℝ, Q)),
      IsRiemannianManifold.out (I := 𝓘(ℝ, Q)), (Φg g).riemannianEDist_eq x y]
  let piMap : G →ₜ* M :=
    { toMonoidHom := QuotientGroup.mk' (centerSubgroup I sys.f₀)
      continuous_toFun := continuous_quot_mk }
  have hmk_smooth : ContMDiff I 𝓘(ℝ, Q) ∞ (QuotientGroup.mk : G → M) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I) (I' := 𝓘(ℝ, Q)) piMap continuous_quot_mk
  let fbarHom : M →ₜ* M :=
    { toFun := centerQuotientAut sys
      map_one' := by
        change centerQuotientAut sys (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G)
        rw [centerQuotientAut_mk, map_one]
      map_mul' := fun x y ↦ QuotientGroup.induction_on x fun _ ↦
        QuotientGroup.induction_on y fun _ ↦ by
          rw [← QuotientGroup.mk_mul, centerQuotientAut_mk, centerQuotientAut_mk,
            centerQuotientAut_mk, map_mul, QuotientGroup.mk_mul]
      continuous_toFun := (centerQuotientAut sys).continuous }
  have hfbar_smooth : ContMDiff 𝓘(ℝ, Q) 𝓘(ℝ, Q) ∞ (centerQuotientAut sys) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := 𝓘(ℝ, Q)) (I' := 𝓘(ℝ, Q))
      fbarHom (centerQuotientAut sys).continuous
  have hker_cent : ∀ Z ∈ ξ.centerSubalgebra, piMap.lieMap (I := I) (I' := 𝓘(ℝ, Q)) Z = 0 :=
    fun Z hZ ↦ oneParameterSubgroupEquiv.injective <| by
      ext t : 1
      simp only [oneParameterSubgroupEquiv_apply]
      rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, smul_zero,
        lieExp_zero, ← map_smul, ← piMap.map_lieExp (I := I) (I' := 𝓘(ℝ, Q))]
      exact (QuotientGroup.eq_one_iff _).mpr <| by
        rw [centerSubgroup_def]
        exact Subgroup.subset_closure ⟨_, ξ.centerSubalgebra.smul_mem _ hZ, rfl⟩
  let T : ξ.stableSubalgebra.toSubmodule →ₗ[ℝ] LeftInvariantDerivation 𝓘(ℝ, Q) M :=
    (piMap.lieMap (I := I) (I' := 𝓘(ℝ, Q))).toLinearMap.domRestrict _
  have hT_surj : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr fun W ↦ by
    obtain ⟨X, rfl⟩ := surjective_lieMap_of_surjective I 𝓘(ℝ, Q) piMap
      QuotientGroup.mk_surjective W
    have hsup : ξ.centerSubalgebra.toSubmodule ⊔ ξ.stableSubalgebra.toSubmodule = ⊤ := by
      have h := ξ.iSup_unstable_center_stable
      rwa [show ξ.unstableSubalgebra.toSubmodule = ⊥ from by rw [hunst_alg]; rfl, bot_sup_eq] at h
    obtain ⟨C, hC, S, hS, rfl⟩ := Submodule.mem_sup.mp
      (hsup ▸ trivial : X ∈ ξ.centerSubalgebra.toSubmodule ⊔ ξ.stableSubalgebra.toSubmodule)
    refine ⟨⟨S, hS⟩, ?_⟩
    change piMap.lieMap (I := I) (I' := 𝓘(ℝ, Q)) S = piMap.lieMap (I := I) (I' := 𝓘(ℝ, Q)) (C + S)
    rw [map_add, hker_cent C hC, zero_add]
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective T hT_surj
  let eM := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, Q)) (G := M)
  let eG := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  let L : TangentSpace 𝓘(ℝ, Q) (QuotientGroup.mk (1 : G) : M) →ₗ[ℝ]
      LeftInvariantDerivation I G :=
    ξ.stableSubalgebra.toSubmodule.subtype.comp (R.comp eM.symm.toLinearEquiv.toLinearMap)
  have _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Q) (QuotientGroup.mk (1 : G) : M)) := hQ3
  let Lc := L.toContinuousLinearMap
  let K : ℝ := ‖Lc‖ + 1
  have hK : 0 < K := by dsimp [K]; linarith [norm_nonneg Lc]
  have hlift : ∀ v : TangentSpace 𝓘(ℝ, Q) (QuotientGroup.mk (1 : G) : M),
      ∃ X ∈ ξ.stableSubalgebra, mfderiv I 𝓘(ℝ, Q) (QuotientGroup.mk : G → M) 1 (eG X) = v ∧
        ‖X‖ ≤ K * ‖v‖ := fun v ↦ by
    refine ⟨L v, (R (eM.symm v)).2, ?_,
      (Lc.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg v))⟩
    have hlie : (mfderiv I 𝓘(ℝ, Q) (piMap.toContMDiffMonoidMorphism I 𝓘(ℝ, Q)) 1 (eG (L v)) : Q) =
        eM (lieMap (piMap.toContMDiffMonoidMorphism I 𝓘(ℝ, Q)) (L v)) :=
      (_root_.leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap
        (piMap.toContMDiffMonoidMorphism I 𝓘(ℝ, Q)) (L v)).symm
    have hcoe : (piMap.toContMDiffMonoidMorphism I 𝓘(ℝ, Q) : G → M) = QuotientGroup.mk :=
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism piMap
    have hmf : ∀ φ : G → M, φ = (piMap.toContMDiffMonoidMorphism I 𝓘(ℝ, Q) : G → M) →
        (mfderiv I 𝓘(ℝ, Q) φ 1 (eG (L v)) : Q) =
        (mfderiv I 𝓘(ℝ, Q) (piMap.toContMDiffMonoidMorphism I 𝓘(ℝ, Q)) 1 (eG (L v)) : Q) := by
      rintro _ rfl; rfl
    have hmap : lieMap (piMap.toContMDiffMonoidMorphism I 𝓘(ℝ, Q)) (L v) = eM.symm v := by
      rw [← ContinuousMonoidHom.lieMap_def]; exact congrArg (fun f ↦ f (eM.symm v)) hR
    change (mfderiv I 𝓘(ℝ, Q) (QuotientGroup.mk : G → M) 1 (eG (L v)) : Q) = (v : Q)
    rw [hmf _ hcoe.symm, hlie, hmap]; exact eM.apply_symm_apply (v : Q)
  obtain ⟨C, _, σ, hσ, hcontr⟩ := sys.quotient_autNatPow_dist_le_of_riemannian 𝓘(ℝ, Q)
    ms hms_top hms_riem hmk_smooth hfbar_smooth hsmul_smooth hsmul_norm hK hlift
  let Ksub := stableSubgroup I sys.f₀
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hGm_closed
  let _ := d.chartedSpace; let _ := d.lieGroup
  have _ : ConnectedSpace Ksub := isConnected_iff_connectedSpace.mp hGm_conn
  have _ : SecondCountableTopology Ksub :=
    TopologicalSpace.secondCountableTopology_induced Ksub G Subtype.val
  let ψ : Ksub →ₜ* M :=
    { toFun := fun x ↦ QuotientGroup.mk x.1
      map_one' := rfl
      map_mul' := fun x y ↦ QuotientGroup.mk_mul (centerSubgroup I sys.f₀) x.1 y.1
      continuous_toFun := continuous_quot_mk.comp continuous_subtype_val }
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨c, hc, b, hb, rfl⟩ := Set.mem_mul.mp (by rw [← hprod_G]; exact Set.mem_univ g)
    refine ⟨⟨b, hb⟩, ?_⟩
    change QuotientGroup.mk b = QuotientGroup.mk (c * b)
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, one_mul]
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ Subtype.ext <| by
    have hmem0 : x.1⁻¹ * y.1 ∈ (centerSubgroup I sys.f₀ : Set G) := QuotientGroup.eq.mp hxy
    have hmemm : x.1⁻¹ * y.1 ∈ (stableSubgroup I sys.f₀ : Set G) :=
      Ksub.mul_mem (Ksub.inv_mem x.2) y.2
    rw [centerSubgroup_def, subgroup_closure_lieExp_eq_image] at hmem0
    rw [stableSubgroup_def, subgroup_closure_lieExp_eq_image] at hmemm
    obtain ⟨X0, hX0, h0⟩ := hmem0; obtain ⟨X1, hX1, h1⟩ := hmemm
    have hzero : X1 = 0 := (Submodule.disjoint_def.mp ξ.centerStableSubalgebra_eq_sup.2) X1 hX1
      ((lieExp_bijective_of_nilpotent I (G := G)).injective (h0.trans h1.symm) ▸ hX0)
    exact inv_mul_eq_one.mp (by rw [← h1, hzero, lieExp_zero])
  let IK := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) Ksub).toSubmodule)
  have hψ_lie_bij : Function.Bijective (ψ.lieMap (I := IK) (I' := 𝓘(ℝ, Q))) := by
    refine ⟨fun X Y hXY ↦ ?_, surjective_lieMap_of_surjective IK 𝓘(ℝ, Q) ψ hψ_surj⟩
    rw [← sub_eq_zero]; apply oneParameterSubgroupEquiv.injective; ext t : 1; apply hψ_inj
    have hZ : ψ.lieMap (I := IK) (I' := 𝓘(ℝ, Q)) (X - Y) = 0 := by rw [map_sub, hXY, sub_self]
    simp only [oneParameterSubgroupEquiv_apply]
    rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, smul_zero,
      lieExp_zero, map_one, ψ.map_lieExp (I := IK) (I' := 𝓘(ℝ, Q)), map_smul, hZ, smul_zero,
      lieExp_zero]
  have hψ_open : IsOpenMap ψ := by
    have hloc := ((ContMDiffMonoidMorphism.isLocalHomeomorph_iff_lieMap_bijective
      (ψ.toContMDiffMonoidMorphism IK 𝓘(ℝ, Q))).mpr
      (by rw [← ContinuousMonoidHom.lieMap_def]; exact hψ_lie_bij)).isOpenMap
    rwa [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism] at hloc
  let eψ : Ksub ≃ M := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let e : Ksub ≃ₜ M :=
    { toEquiv := eψ, continuous_toFun := ψ.continuous
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        rw [show eψ.invFun ⁻¹' U = ψ '' U from Set.ext fun y ↦
          ⟨fun hy ↦ ⟨eψ.symm y, hy, eψ.apply_symm_apply y⟩, fun ⟨x, hx, h⟩ ↦ by
            rw [← h]; change eψ.symm (eψ x) ∈ U; rwa [eψ.symm_apply_apply]⟩]
        exact hψ_open U hU }
  exact isCompact_closure_reachable_one_inter_stableSubgroup_aux sys ms hms_top hproper
    hiso hσ.1.le hσ.2 hcontr e (fun _ ↦ rfl)

end NilpotentSpecialization

section LemmaRelativelyCompact

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- `Lemma relativelycompact` (`main.tex:1002-1056`): on a connected, simply connected nilpotent
real Lie group `G`, if `df₀` has no eigenvalue with absolute value greater than `1` (`G⁺ = ⊥`) and
`M := G ⧸ G⁰` admits a `G`-invariant Riemannian metric, then `ℛ(1) ∩ G⁻` is relatively compact
in `G`. -/
theorem LinearControlSystem.isCompact_closure_reachable_one_inter_stableSubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [SimplyConnectedSpace G]
    [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (sys : LinearControlSystem I G U)
    (hunst : unstableSubgroup I sys.f₀ = ⊥)
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    [ChartedSpace HM (G ⧸ centerSubgroup I sys.f₀)]
    [IsManifold IM ∞ (G ⧸ centerSubgroup I sys.f₀)]
    [RiemannianBundle (fun x : G ⧸ centerSubgroup I sys.f₀ ↦ TangentSpace IM x)]
    [IsContMDiffRiemannianBundle IM ∞ EM
      (fun x : G ⧸ centerSubgroup I sys.f₀ ↦ TangentSpace IM x)]
    (ms : MetricSpace (G ⧸ centerSubgroup I sys.f₀))
    (hms_top : ms.toUniformSpace.toTopologicalSpace =
      QuotientGroup.instTopologicalSpace (centerSubgroup I sys.f₀))
    (hms_riem : let _ := ms.replaceTopology hms_top.symm
      IsRiemannianManifold IM (G ⧸ centerSubgroup I sys.f₀))
    (hmk_smooth : ContMDiff I IM ∞ (QuotientGroup.mk : G → G ⧸ centerSubgroup I sys.f₀))
    (hfbar_smooth : ContMDiff IM IM ∞ (centerQuotientAut sys))
    (hsmul_smooth : ∀ g : G,
      ContMDiff IM IM ∞ (fun y : G ⧸ centerSubgroup I sys.f₀ ↦ g • y))
    (hsmul_inner : ∀ (g : G) (x : G ⧸ centerSubgroup I sys.f₀) (v w : TangentSpace IM x),
      inner ℝ (mfderiv IM IM (fun y : G ⧸ centerSubgroup I sys.f₀ ↦ g • y) x v)
        (mfderiv IM IM (fun y : G ⧸ centerSubgroup I sys.f₀ ↦ g • y) x w) = inner ℝ v w) :
    IsCompact (closure (sys.reachable 1 ∩ (stableSubgroup I sys.f₀ : Set G))) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ := I.locallyCompactSpace; let _ := ChartedSpace.locallyCompactSpace H G
  let _ : SigmaCompactSpace G := sigmaCompactSpace_of_connected_locallyCompact
  let _ := I.toHomeomorph.secondCountableTopology
  let _ := ChartedSpace.secondCountable_of_sigmaCompact H G
  let _ := LieAlgebra.isSolvable_of_isNilpotent (LeftInvariantDerivation I G)
  let M := G ⧸ centerSubgroup I sys.f₀
  let ms' : MetricSpace M := ms.replaceTopology hms_top.symm
  have hms'_eq : ms' = ms := MetricSpace.replaceTopology_eq ms hms_top.symm
  have hsmul_norm : ∀ (g : G) (x : M) (v : TangentSpace IM x),
      ‖mfderiv IM IM (fun y : M ↦ g • y) x v‖ = ‖v‖ := fun g x v ↦ by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hsmul_inner g x v v]
  have hiso : ∀ g : G, @Isometry M M ms.toPseudoEMetricSpace ms.toPseudoEMetricSpace
      (fun x ↦ g • x) := by
    let _ := ms'
    intro g
    let Φg : TauCeti.Isom IM M :=
      { toFun := fun y : M ↦ g • y
        invFun := fun y : M ↦ g⁻¹ • y
        left_inv := fun y ↦ by simp [smul_smul]
        right_inv := fun y ↦ by simp [smul_smul]
        contMDiff_toFun := hsmul_smooth g
        contMDiff_invFun := hsmul_smooth g⁻¹
        inner_mfderiv' := hsmul_inner g }
    change @Isometry M M ms.toPseudoEMetricSpace ms.toPseudoEMetricSpace Φg
    rw [← hms'_eq]
    exact IsometryClass.isometry Φg
  have hproper : @ProperSpace M ms.toPseudoMetricSpace := by
    let _ := ms'
    let Φ : G → TauCeti.Isom IM M := fun g ↦
      { toFun := fun y : M ↦ g • y
        invFun := fun y : M ↦ g⁻¹ • y
        left_inv := fun y ↦ by simp [smul_smul]
        right_inv := fun y ↦ by simp [smul_smul]
        contMDiff_toFun := hsmul_smooth g
        contMDiff_invFun := hsmul_smooth g⁻¹
        inner_mfderiv' := hsmul_inner g }
    have _ : MulAction.IsPretransitive (TauCeti.Isom IM M) M := ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      refine ⟨Φ (b * a⁻¹), ?_⟩
      change (b * a⁻¹) • (QuotientGroup.mk a : M) = (QuotientGroup.mk b : M)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]⟩
    have _ : CompleteSpace M :=
      TauCeti.completeSpace_of_isPretransitive_isom_of_finiteDimensional (I := IM) M
    have hprop' : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace IM
    change @ProperSpace M ms'.toPseudoMetricSpace at hprop'
    rwa [hms'_eq] at hprop'
  let ξ := _root_.Papers.arxiv_2302_00145.lieAut I sys.f₀
  let Ksub := stableSubgroup I sys.f₀
  have hGm_closed : IsClosed (Ksub : Set G) := by
    change IsClosed (stableSubgroup I sys.f₀ : Set G)
    rw [stableSubgroup_def]; exact isClosed_subgroup_closure_lieExp I _
  have hGm_conn : IsConnected (Ksub : Set G) := by
    change IsConnected (stableSubgroup I sys.f₀ : Set G)
    rw [stableSubgroup_def]; exact isConnected_closure_image_lieExp I _
  have hprod_G : (Set.univ : Set G) =
      (centerSubgroup I sys.f₀ : Set G) * (Ksub : Set G) := by
    have h := decomposable_centerUnstable_mul_stable I sys.f₀
    rwa [centerUnstableSubgroup_def, hunst, bot_sup_eq] at h
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hGm_closed
  let EK := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) Ksub).toSubmodule
  let _ := d.chartedSpace; let _ := d.lieGroup
  have _ : ConnectedSpace Ksub := isConnected_iff_connectedSpace.mp hGm_conn
  let ψ : Ksub → M := fun x ↦ QuotientGroup.mk x.1
  have hψ_smooth : ContMDiff 𝓘(ℝ, EK) IM ∞ ψ := hmk_smooth.comp d.contMDiff_subtypeVal
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨c, hc, b, hb, hcb⟩ := Set.mem_mul.mp (by rw [← hprod_G]; exact Set.mem_univ g⁻¹)
    refine ⟨⟨b⁻¹, Ksub.inv_mem hb⟩, ?_⟩
    have hg_eq : g = b⁻¹ * c⁻¹ := by rw [← inv_inv g, ← hcb, mul_inv_rev]
    rw [hg_eq]
    change Quotient.mk'' b⁻¹ = Quotient.mk'' (b⁻¹ * c⁻¹)
    exact Quotient.eq''.mpr (QuotientGroup.leftRel_apply.mpr (by
      rw [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      exact (centerSubgroup I sys.f₀).inv_mem hc))
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ Subtype.ext <| by
    have hmem0 : x.1⁻¹ * y.1 ∈ (centerSubgroup I sys.f₀ : Set G) :=
      QuotientGroup.leftRel_apply.mp (Quotient.eq''.mp hxy)
    have hmemm : x.1⁻¹ * y.1 ∈ (Ksub : Set G) := Ksub.mul_mem (Ksub.inv_mem x.2) y.2
    rw [centerSubgroup_def, subgroup_closure_lieExp_eq_image] at hmem0
    change x.1⁻¹ * y.1 ∈ (stableSubgroup I sys.f₀ : Set G) at hmemm
    rw [stableSubgroup_def, subgroup_closure_lieExp_eq_image] at hmemm
    obtain ⟨X0, hX0, h0⟩ := hmem0; obtain ⟨X1, hX1, h1⟩ := hmemm
    have hzero : X1 = 0 := (Submodule.disjoint_def.mp ξ.centerStableSubalgebra_eq_sup.2) X1 hX1
      ((lieExp_bijective_of_nilpotent I (G := G)).injective (h0.trans h1.symm) ▸ hX0)
    exact inv_mul_eq_one.mp (by rw [← h1, hzero, lieExp_zero])
  have hT2M : T2Space M := by let _ := ms'; infer_instance
  have hLocM : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IM
  have hBaireM : BaireSpace M := BaireSpace.of_t2Space_locallyCompactSpace
  have hex_reg : ∃ x₀ : Ksub, TauCeti.IsRegularPoint 𝓘(ℝ, EK) IM ψ x₀ := by
    by_contra hno; push Not at hno
    borelize EM
    have hnull : TauCeti.IsNullSet IM (ψ '' Set.univ) :=
      TauCeti.isNullSet_image_of_not_isRegularPoint_of_contMDiffAt
        (WithTop.coe_le_coe.mpr le_top)
        (fun x _ ↦ (hψ_smooth x).of_le (by simp)) (fun x _ ↦ hno x)
    rw [Set.image_univ_of_surjective hψ_surj] at hnull
    have hint := hnull.interior_eq_empty
    rw [interior_univ] at hint
    exact Set.univ_nonempty.ne_empty hint
  have hreg_all : ∀ x : Ksub, TauCeti.IsRegularPoint 𝓘(ℝ, EK) IM ψ x := by
    let hL_diff : ∀ b : Ksub, Ksub ≃ₘ^∞⟮𝓘(ℝ, EK), 𝓘(ℝ, EK)⟯ Ksub := fun b ↦
      { toFun := fun y ↦ b * y
        invFun := fun y ↦ b⁻¹ * y
        left_inv := fun y ↦ inv_mul_cancel_left b y
        right_inv := fun y ↦ mul_inv_cancel_left b y
        contMDiff_toFun := contMDiff_const.mul contMDiff_id
        contMDiff_invFun := contMDiff_const.mul contMDiff_id }
    let hS_diff : ∀ b : Ksub, M ≃ₘ^∞⟮IM, IM⟯ M := fun b ↦
      { toFun := fun z : M ↦ b.1 • z
        invFun := fun z : M ↦ b.1⁻¹ • z
        left_inv := fun z ↦ by simp [smul_smul]
        right_inv := fun z ↦ by simp [smul_smul]
        contMDiff_toFun := hsmul_smooth b.1
        contMDiff_invFun := hsmul_smooth b.1⁻¹ }
    have hcomm_b : ∀ (b y : Ksub), ψ (hL_diff b y) = hS_diff b (ψ y) := fun b y ↦ by
      change (QuotientGroup.mk (b.1 * y.1) : M) = b.1 • (QuotientGroup.mk y.1 : M)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    have hcast_eq : ∀ (y₁ y₂ : M), y₁ = y₂ → ∀ w : TangentSpace IM y₁,
        (tangentSpaceCast IM y₁ y₂ w : EM) = (w : EM) := by
      rintro y₁ _ rfl w
      exact congrArg (fun z : TangentSpace IM y₁ ↦ (z : EM))
        (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl w))
    have hreg_mul : ∀ b x : Ksub,
        TauCeti.IsRegularPoint 𝓘(ℝ, EK) IM ψ x →
        TauCeti.IsRegularPoint 𝓘(ℝ, EK) IM ψ (b * x) := by
      intro b x hx
      rw [TauCeti.isRegularPoint_iff] at hx ⊢
      let TL := ((hL_diff b).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)
      let TS := ((hS_diff b).isLocalDiffeomorph (ψ x)).mfderivToContinuousLinearEquiv (by simp)
      let cS := tangentSpaceCast IM (hS_diff b (ψ x)) (ψ (hL_diff b x))
      have hcomp_eq : ∀ v : TangentSpace 𝓘(ℝ, EK) x,
          mfderiv 𝓘(ℝ, EK) IM ψ (b * x) (TL v) =
            cS (TS (mfderiv 𝓘(ℝ, EK) IM ψ x v)) := fun v ↦ by
        have hc1 := mfderiv_comp x
          (hψ_smooth.mdifferentiableAt (x := hL_diff b x) (by simp))
          (((hL_diff b).mdifferentiable (by simp)) x)
        have hc2 := mfderiv_comp x
          (((hS_diff b).mdifferentiable (by simp)) (ψ x))
          (hψ_smooth.mdifferentiableAt (x := x) (by simp))
        have hfun : ψ ∘ (hL_diff b : Ksub → Ksub) = (hS_diff b : M → M) ∘ ψ :=
          funext (hcomm_b b)
        have ha : (mfderiv 𝓘(ℝ, EK) IM ψ (b * x) (TL v) : EM) =
            (mfderiv 𝓘(ℝ, EK) IM (ψ ∘ (hL_diff b : Ksub → Ksub)) x v : EM) := by
          rw [hc1, ContinuousLinearMap.comp_apply]; rfl
        have hb : (cS (TS (mfderiv 𝓘(ℝ, EK) IM ψ x v)) : EM) =
            (mfderiv 𝓘(ℝ, EK) IM ((hS_diff b : M → M) ∘ ψ) x v : EM) := by
          rw [hcast_eq _ _ (hcomm_b b x).symm, hc2, ContinuousLinearMap.comp_apply]; rfl
        rw [hfun] at ha
        exact ha.trans hb.symm
      intro w
      obtain ⟨u, hu⟩ := hx (TS.symm (cS.symm w))
      refine ⟨TL u, ?_⟩
      rw [hcomp_eq u, hu, TS.apply_symm_apply, cS.apply_symm_apply]
    obtain ⟨x₀, hx₀⟩ := hex_reg
    intro x
    simpa only [inv_mul_cancel_right] using hreg_mul (x * x₀⁻¹) x₀ hx₀
  have hψ_open : IsOpenMap ψ := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hxU, rfl⟩
    obtain ⟨t, ht_open, hxt, s, hs_eq, hs_md, hfs⟩ :=
      (hreg_all x).exists_contMDiffOn_section hψ_smooth.contMDiffOn isOpen_univ trivial (by simp)
    refine ⟨t ∩ s ⁻¹' U, fun z hz ↦ ⟨s z, hz.2, hfs z hz.1⟩,
      hs_md.continuousOn.isOpen_inter_preimage ht_open hU, ⟨hxt, ?_⟩⟩
    rw [Set.mem_preimage, hs_eq]; exact hxU
  let eψ : Ksub ≃ M := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let e : Ksub ≃ₜ M :=
    { toEquiv := eψ, continuous_toFun := hψ_smooth.continuous
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        rw [show eψ.invFun ⁻¹' U = ψ '' U from Set.ext fun y ↦
          ⟨fun hy ↦ ⟨eψ.symm y, hy, eψ.apply_symm_apply y⟩, fun ⟨x, hx, h⟩ ↦ by
            rw [← h]; change eψ.symm (eψ x) ∈ U; rwa [eψ.symm_apply_apply]⟩]
        exact hψ_open U hU }
  let ι : ContMDiffMonoidMorphism 𝓘(ℝ, EK) I ∞ Ksub G :=
    ⟨Ksub.subtype, d.contMDiff_subtypeVal⟩
  let eK := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, EK)) (G := Ksub)
  let eG := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  let T : EK →L[ℝ] TangentSpace IM (QuotientGroup.mk (1 : G) : M) := mfderiv 𝓘(ℝ, EK) IM ψ 1
  have hT_surj : LinearMap.range T.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (TauCeti.isRegularPoint_iff.mp (hreg_all 1))
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective T.toLinearMap hT_surj
  let Rc := R.toContinuousLinearMap
  let Dι : EK →L[ℝ] E := mfderiv 𝓘(ℝ, EK) I (ι : Ksub → G) 1
  let K : ℝ := ‖Dι‖ * ‖Rc‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hlift : ∀ v : TangentSpace IM (QuotientGroup.mk (1 : G) : M),
      ∃ X ∈ ξ.stableSubalgebra,
        mfderiv I IM (QuotientGroup.mk : G → M) 1 (eG X) = v ∧ ‖X‖ ≤ K * ‖v‖ := fun v ↦ by
    let u₀ : EK := R v
    let YK : LeftInvariantDerivation 𝓘(ℝ, EK) Ksub := eK.symm u₀
    let X : LeftInvariantDerivation I G := lieMap ι YK
    have heG_X : (eG X : E) = (Dι u₀ : E) := by
      change (eG (lieMap ι YK) : E) = (mfderiv 𝓘(ℝ, EK) I (ι : Ksub → G) 1 u₀ : E)
      rw [_root_.leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap ι YK,
        eK.apply_symm_apply]
    have hX_mem : X ∈ ξ.stableSubalgebra := by
      have hX_sub : X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) Ksub := by
        rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hGm_closed]
        intro t
        change lieExp (I := I) (t • lieMap ι YK) ∈ (Ksub : Set G)
        rw [← map_smul, ← _root_.map_lieExp ι (t • YK)]
        exact (lieExp (I := 𝓘(ℝ, EK)) (t • YK)).2
      have hexp_mem : lieExp (I := I) X ∈ (Ksub : Set G) :=
        TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hGm_closed hX_sub
      change lieExp (I := I) X ∈ (stableSubgroup I sys.f₀ : Set G) at hexp_mem
      rw [stableSubgroup_def, subgroup_closure_lieExp_eq_image] at hexp_mem
      obtain ⟨Z, hZ, hZX⟩ := hexp_mem
      rwa [← (lieExp_bijective_of_nilpotent I (G := G)).injective hZX]
    have hmap_v : mfderiv I IM (QuotientGroup.mk : G → M) 1 (eG X) = v := by
      have hc := mfderiv_comp (1 : Ksub) (hmk_smooth.mdifferentiableAt (x := (1 : G)) (by simp))
        (d.contMDiff_subtypeVal.mdifferentiableAt (x := (1 : Ksub)) (by simp))
      rw [heG_X]
      exact (congrArg (fun L : TangentSpace 𝓘(ℝ, EK) 1 →L[ℝ]
          TangentSpace IM (QuotientGroup.mk (1 : G) : M) ↦ L u₀) hc).symm.trans
        (congrArg (fun f ↦ f v) hR)
    have hnorm_X : ‖X‖ ≤ K * ‖v‖ := by
      have h1 : ‖X‖ = ‖Dι (Rc v)‖ := by
        rw [← eG.norm_map, heG_X]; rfl
      rw [h1]
      calc ‖Dι (Rc v)‖ ≤ ‖Dι‖ * ‖Rc v‖ := Dι.le_opNorm (Rc v)
        _ ≤ ‖Dι‖ * (‖Rc‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (Rc.le_opNorm v) (norm_nonneg Dι)
        _ = (‖Dι‖ * ‖Rc‖) * ‖v‖ := by ring
        _ ≤ K * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg v)
    exact ⟨X, hX_mem, hmap_v, hnorm_X⟩
  obtain ⟨C, _, σ, hσ, hcontr⟩ := sys.quotient_autNatPow_dist_le_of_riemannian IM
    ms hms_top hms_riem hmk_smooth hfbar_smooth hsmul_smooth hsmul_norm hK hlift
  exact isCompact_closure_reachable_one_inter_stableSubgroup_aux sys ms hms_top hproper
    hiso hσ.1.le hσ.2 hcontr e (fun _ ↦ rfl)

end LemmaRelativelyCompact

end Papers.arxiv_2302_00145
