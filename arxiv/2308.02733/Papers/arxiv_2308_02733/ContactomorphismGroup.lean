module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.PhaseSpacePoissonAlgebra
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-!
# Contactomorphism Group $G$ and Unique Factorization $U_G \simeq B \times S$

This module formalizes the contactomorphism group geometry and Theorem 1 of Section 2 of
J. W. Burby, *Variable-moment fluid closures with Hamiltonian structure* (`arXiv:2308.02733v1`),
covering the strict contactomorphism group $G$ built on `Mathlib` smooth diffeomorphisms
(`Diffeomorph`), preservation of the canonical symplectic form $\Phi^*\omega = \omega$, the
abelian fiber-translation subgroup $B \simeq* C(Q)$, the isostatic subgroup $S$, and Theorem 1
(unique factorization $g = bs$ on the Lagrangian graph neighborhood $U_G \subset G$ and
smooth-family diffeomorphism equivalence). All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».ConfigDiffeo`, `Papers.«arxiv-2308.02733».PhaseDiffeo`:
  smooth diffeomorphisms (`Diffeomorph`) of configuration space $Q$ and phase space $P$.
* `Papers.«arxiv-2308.02733».Contactomorphism`,
  `Papers.«arxiv-2308.02733».Contactomorphism.preserves_symplecticForm`: the strict
  contactomorphism group $G$ and symplectic invariance $\Phi^*\omega = \omega$.
* `Papers.«arxiv-2308.02733».tauShift`, `Papers.«arxiv-2308.02733».fiberTranslation`,
  `Papers.«arxiv-2308.02733».fiberTranslationSubgroup`, `Papers.«arxiv-2308.02733».I_B`,
  `Papers.«arxiv-2308.02733».isostaticSubgroup`: the abelian fiber-translation subgroup
  $B \simeq* C(Q)$ and the isostatic contactomorphism subgroup $S$.
* `Papers.«arxiv-2308.02733».IsGraphOverZeroSection`,
  `Papers.«arxiv-2308.02733».image_zeroSection_eq_lagrangian_graph`,
  `Papers.«arxiv-2308.02733».theorem1_contactomorphism_unique_factorization`,
  `Papers.«arxiv-2308.02733».contactomorphismFactorizationEquiv`,
  `Papers.«arxiv-2308.02733».smooth_family_factorization_iff`: Theorem 1 unique factorization
  $g = bs$ on $U_G \subset G$ and smooth-family diffeomorphism equivalence.

## Source correspondence

* Section 2 (`\label{sec:lie}`, lines 132–204): strict contactomorphism group $G$, subgroups $B$
  and $S$, Lagrangian zero-section graph $\Phi(Z)$, and Theorem 1 (`\label{G_decomp_thm}`).
-/

@[expose] public section

namespace Papers.arxiv_2308_02733

open Finset Function
open scoped ContDiff Manifold Topology

/-! ### Canonical Smooth Diffeomorphisms and the Strict Contactomorphism Group $G$ -/

/-- Smooth diffeomorphisms of configuration space $Q = \mathbb{R}^N$, represented by Mathlib's
canonical `Diffeomorph`. -/
abbrev ConfigDiffeo (N : ℕ) :=
  Diffeomorph 𝓘(ℝ, ConfigSpace N) 𝓘(ℝ, ConfigSpace N) (ConfigSpace N) (ConfigSpace N) ∞

/-- Smooth diffeomorphisms of momentum phase space $P = Q \times Q^*$, represented by Mathlib's
canonical `Diffeomorph`. -/
abbrev PhaseDiffeo (N : ℕ) :=
  Diffeomorph 𝓘(ℝ, PhaseSpace N) 𝓘(ℝ, PhaseSpace N) (PhaseSpace N) (PhaseSpace N) ∞

/-- Construct a configuration-space diffeomorphism from smooth forward and inverse maps. -/
def ConfigDiffeo.ofContDiff {N : ℕ} (toFun invFun : ConfigSpace N → ConfigSpace N)
    (left_inv : LeftInverse invFun toFun) (right_inv : RightInverse invFun toFun)
    (h_to : ContDiff ℝ ∞ toFun) (h_inv : ContDiff ℝ ∞ invFun) : ConfigDiffeo N where
  toFun := toFun
  invFun := invFun
  left_inv := left_inv
  right_inv := right_inv
  contMDiff_toFun := contMDiff_iff_contDiff.mpr h_to
  contMDiff_invFun := contMDiff_iff_contDiff.mpr h_inv

/-- Construct a phase-space diffeomorphism from smooth forward and inverse maps. -/
def PhaseDiffeo.ofContDiff {N : ℕ} (toFun invFun : PhaseSpace N → PhaseSpace N)
    (left_inv : LeftInverse invFun toFun) (right_inv : RightInverse invFun toFun)
    (h_to : ContDiff ℝ ∞ toFun) (h_inv : ContDiff ℝ ∞ invFun) : PhaseDiffeo N where
  toFun := toFun
  invFun := invFun
  left_inv := left_inv
  right_inv := right_inv
  contMDiff_toFun := contMDiff_iff_contDiff.mpr h_to
  contMDiff_invFun := contMDiff_iff_contDiff.mpr h_inv

theorem ConfigDiffeo.differentiable {N : ℕ} (η : ConfigDiffeo N) :
    Differentiable ℝ η :=
  η.contDiff.differentiable (by simp)

theorem PhaseDiffeo.differentiable {N : ℕ} (Φ : PhaseDiffeo N) :
    Differentiable ℝ Φ :=
  Φ.contDiff.differentiable (by simp)

theorem ConfigDiffeo.fderiv_comp_symm {N : ℕ} (η : ConfigDiffeo N) (q v : ConfigSpace N) :
    fderiv ℝ η (η.symm q) (fderiv ℝ η.symm q v) = v := by
  have hcomp : (η : ConfigSpace N → ConfigSpace N) ∘ (η.symm : ConfigSpace N → ConfigSpace N) =
      fun x ↦ x := funext η.apply_symm_apply
  have hd : fderiv ℝ ((η : ConfigSpace N → ConfigSpace N) ∘ η.symm) q v = v := by
    rw [hcomp, fderiv_fun_id]; rfl
  rw [fderiv_comp q (ConfigDiffeo.differentiable η (η.symm q))
    (ConfigDiffeo.differentiable η.symm q)] at hd
  exact hd

theorem PhaseDiffeo.fderiv_comp_symm {N : ℕ} (Φ : PhaseDiffeo N) (z δz : PhaseSpace N) :
    fderiv ℝ Φ (Φ.symm z) (fderiv ℝ Φ.symm z δz) = δz := by
  have hcomp : (Φ : PhaseSpace N → PhaseSpace N) ∘ (Φ.symm : PhaseSpace N → PhaseSpace N) =
      fun x ↦ x := funext Φ.apply_symm_apply
  have hd : fderiv ℝ ((Φ : PhaseSpace N → PhaseSpace N) ∘ Φ.symm) z δz = δz := by
    rw [hcomp, fderiv_fun_id]; rfl
  rw [fderiv_comp z (PhaseDiffeo.differentiable Φ (Φ.symm z))
    (PhaseDiffeo.differentiable Φ.symm z)] at hd
  exact hd

/-- Pullback $\Phi^* \varphi = \varphi \circ \Phi \in C(P)$ of a phase-space function
$\varphi \in C(P)$ along a phase-space diffeomorphism $\Phi$. -/
noncomputable def PhaseSpaceFunc.compDiffeo {N : ℕ} (φ : PhaseSpaceFunc N) (Φ : PhaseDiffeo N) :
    PhaseSpaceFunc N :=
  ⟨φ.toContMDiffMap.comp
    (Φ : C^∞⟮𝓘(ℝ, PhaseSpace N), PhaseSpace N; 𝓘(ℝ, PhaseSpace N), PhaseSpace N⟯)⟩

@[simp] theorem PhaseSpaceFunc.compDiffeo_apply {N : ℕ} (φ : PhaseSpaceFunc N)
    (Φ : PhaseDiffeo N) (z : PhaseSpace N) :
    φ.compDiffeo Φ z = φ (Φ z) := rfl

theorem PhaseSpaceFunc.fderiv_compDiffeo {N : ℕ} (φ : PhaseSpaceFunc N)
    (Φ : PhaseDiffeo N) (z δz : PhaseSpace N) :
    fderiv ℝ (φ.compDiffeo Φ) z δz = fderiv ℝ φ (Φ z) (fderiv ℝ Φ z δz) := by
  change fderiv ℝ ((φ : PhaseSpace N → ℝ) ∘ (Φ : PhaseSpace N → PhaseSpace N)) z δz = _
  rw [fderiv_comp z (φ.differentiable (Φ z)) (PhaseDiffeo.differentiable Φ z)]
  rfl

/-- A strict contactomorphism $g = (\Phi, \varphi) \in G$ on phase space $P$ (lines 132–135),
consisting of a smooth diffeomorphism $\Phi : P \simeqₘ[ℝ] P$ and a smooth function
$\varphi \in C(P)$ satisfying $d\varphi + \Phi^*\vartheta = \vartheta$. -/
structure Contactomorphism (N : ℕ) where
  /-- The phase-space diffeomorphism $\Phi : P \simeqₘ[ℝ] P$. -/
  Φ : PhaseDiffeo N
  /-- The phase-space scalar potential $\varphi \in C(P)$. -/
  φ : PhaseSpaceFunc N
  /-- The strict contactomorphism identity $d\varphi + \Phi^*\vartheta = \vartheta$. -/
  contact_eq' : ∀ z δz : PhaseSpace N,
    fderiv ℝ φ z δz + canonicalOneForm (Φ z) (fderiv ℝ Φ z δz) = canonicalOneForm z δz

@[ext] theorem Contactomorphism.ext {N : ℕ} {g₁ g₂ : Contactomorphism N}
    (hΦ : g₁.Φ = g₂.Φ) (hφ : g₁.φ = g₂.φ) : g₁ = g₂ := by
  cases g₁; cases g₂; congr

theorem Contactomorphism.contact_eq {N : ℕ} (g : Contactomorphism N) (z δz : PhaseSpace N) :
    fderiv ℝ g.φ z δz + canonicalOneForm (g.Φ z) (fderiv ℝ g.Φ z δz) =
      canonicalOneForm z δz :=
  g.contact_eq' z δz

/-- Identity contactomorphism $e = (\mathrm{id}_P, 0) \in G$. -/
noncomputable def Contactomorphism.id (N : ℕ) : Contactomorphism N where
  Φ := Diffeomorph.refl 𝓘(ℝ, PhaseSpace N) (PhaseSpace N) ∞
  φ := 0
  contact_eq' z δz := by
    simp [Diffeomorph.coe_refl]

/-- Product $g_1 g_2 = (\Phi_1 \circ \Phi_2, \Phi_2^*\varphi_1 + \varphi_2)$ of two strict
contactomorphisms (line 138). -/
noncomputable def Contactomorphism.comp {N : ℕ} (g₁ g₂ : Contactomorphism N) :
    Contactomorphism N where
  Φ := g₂.Φ.trans g₁.Φ
  φ := g₁.φ.compDiffeo g₂.Φ + g₂.φ
  contact_eq' z δz := by
    have hd₁ : DifferentiableAt ℝ (g₁.φ.compDiffeo g₂.Φ) z :=
      (g₁.φ.compDiffeo g₂.Φ).differentiable z
    have hd₂ : DifferentiableAt ℝ g₂.φ z := g₂.φ.differentiable z
    change fderiv ℝ ((g₁.φ.compDiffeo g₂.Φ : PhaseSpace N → ℝ) +
      (g₂.φ : PhaseSpace N → ℝ)) z δz +
      canonicalOneForm ((g₂.Φ.trans g₁.Φ) z)
        (fderiv ℝ (g₂.Φ.trans g₁.Φ : PhaseSpace N → PhaseSpace N) z δz) = _
    have htrans : fderiv ℝ (g₂.Φ.trans g₁.Φ : PhaseSpace N → PhaseSpace N) z δz =
        fderiv ℝ g₁.Φ (g₂.Φ z) (fderiv ℝ g₂.Φ z δz) := by
      rw [Diffeomorph.coe_trans,
        fderiv_comp z (PhaseDiffeo.differentiable g₁.Φ (g₂.Φ z))
          (PhaseDiffeo.differentiable g₂.Φ z)]
      rfl
    rw [fderiv_add hd₁ hd₂, add_apply,
      PhaseSpaceFunc.fderiv_compDiffeo, htrans, Diffeomorph.coe_trans, Function.comp_apply]
    have h1 := g₁.contact_eq (g₂.Φ z) (fderiv ℝ g₂.Φ z δz)
    have h2 := g₂.contact_eq z δz
    linarith

/-- Inverse $g^{-1} = (\Phi^{-1}, -(\Phi^{-1})^*\varphi)$ of a strict contactomorphism. -/
noncomputable def Contactomorphism.symm {N : ℕ} (g : Contactomorphism N) :
    Contactomorphism N where
  Φ := g.Φ.symm
  φ := -(g.φ.compDiffeo g.Φ.symm)
  contact_eq' z δz := by
    change fderiv ℝ (-(g.φ.compDiffeo g.Φ.symm : PhaseSpace N → ℝ)) z δz +
      canonicalOneForm (g.Φ.symm z) (fderiv ℝ (g.Φ.symm : PhaseSpace N → PhaseSpace N) z δz) = _
    rw [fderiv_neg, neg_apply, PhaseSpaceFunc.fderiv_compDiffeo]
    have hg := g.contact_eq (g.Φ.symm z) (fderiv ℝ g.Φ.symm z δz)
    rw [g.Φ.apply_symm_apply z, PhaseDiffeo.fderiv_comp_symm g.Φ z δz] at hg
    linarith

noncomputable instance {N : ℕ} : One (Contactomorphism N) := ⟨Contactomorphism.id N⟩
noncomputable instance {N : ℕ} : Mul (Contactomorphism N) := ⟨Contactomorphism.comp⟩
noncomputable instance {N : ℕ} : Inv (Contactomorphism N) := ⟨Contactomorphism.symm⟩

@[simp] theorem Contactomorphism.one_Φ {N : ℕ} :
    (1 : Contactomorphism N).Φ = Diffeomorph.refl 𝓘(ℝ, PhaseSpace N) (PhaseSpace N) ∞ := rfl
@[simp] theorem Contactomorphism.one_φ {N : ℕ} : (1 : Contactomorphism N).φ = 0 := rfl
@[simp] theorem Contactomorphism.mul_Φ {N : ℕ} (g₁ g₂ : Contactomorphism N) :
    (g₁ * g₂).Φ = g₂.Φ.trans g₁.Φ := rfl
@[simp] theorem Contactomorphism.mul_Φ_apply {N : ℕ} (g₁ g₂ : Contactomorphism N)
    (z : PhaseSpace N) :
    (g₁ * g₂).Φ z = g₁.Φ (g₂.Φ z) := rfl
@[simp] theorem Contactomorphism.mul_φ {N : ℕ} (g₁ g₂ : Contactomorphism N) :
    (g₁ * g₂).φ = g₁.φ.compDiffeo g₂.Φ + g₂.φ := rfl
@[simp] theorem Contactomorphism.inv_Φ {N : ℕ} (g : Contactomorphism N) :
    g⁻¹.Φ = g.Φ.symm := rfl
@[simp] theorem Contactomorphism.inv_φ {N : ℕ} (g : Contactomorphism N) :
    g⁻¹.φ = -(g.φ.compDiffeo g.Φ.symm) := rfl

noncomputable instance {N : ℕ} : Group (Contactomorphism N) where
  mul_assoc g₁ g₂ g₃ := by
    refine Contactomorphism.ext (Diffeomorph.ext fun _ ↦ rfl) (PhaseSpaceFunc.ext fun z ↦ ?_)
    simp [add_assoc]
  one_mul g := by
    refine Contactomorphism.ext (Diffeomorph.ext fun _ ↦ rfl) (PhaseSpaceFunc.ext fun z ↦ ?_)
    simp
  mul_one g := by
    refine Contactomorphism.ext (Diffeomorph.ext fun _ ↦ rfl) (PhaseSpaceFunc.ext fun z ↦ ?_)
    simp
  inv_mul_cancel g := by
    refine Contactomorphism.ext (Diffeomorph.ext fun z ↦ g.Φ.symm_apply_apply z)
      (PhaseSpaceFunc.ext fun z ↦ ?_)
    simp

/-- Every strict contactomorphism preserves the canonical symplectic $2$-form $\omega$:
$\Phi^*\omega = \omega$. -/
theorem Contactomorphism.preserves_symplecticForm {N : ℕ} (g : Contactomorphism N)
    (z δz₁ δz₂ : PhaseSpace N) :
    canonicalSymplecticForm (fderiv ℝ g.Φ z δz₁) (fderiv ℝ g.Φ z δz₂) =
      canonicalSymplecticForm δz₁ δz₂ := by
  have hφ_symm :
      fderiv ℝ (fun w ↦ fderiv ℝ g.φ w δz₂) z δz₁ =
        fderiv ℝ (fun w ↦ fderiv ℝ g.φ w δz₁) z δz₂ :=
    fderiv_fderiv_comm g.φ.smooth z δz₂ δz₁
  have hΦ_diff : DifferentiableAt ℝ (fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N)) z :=
    (g.Φ.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have hΦ_fderiv (δz δw : PhaseSpace N) :
      fderiv ℝ (fun w ↦ fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N) w δz) z δw =
        fderiv ℝ (fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N)) z δw δz := by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ (PhaseSpace N) δz) ∘
      fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N)) z δw = _
    rw [fderiv_comp z (ContinuousLinearMap.differentiableAt _) hΦ_diff,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
  have hΦ_symm :
      fderiv ℝ (fun w ↦ fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N) w δz₂) z δz₁ =
        fderiv ℝ (fun w ↦ fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N) w δz₁) z δz₂ := by
    rw [hΦ_fderiv δz₂ δz₁, hΦ_fderiv δz₁ δz₂]
    exact (g.Φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq δz₁ δz₂
  have hpull_deriv (δa δb : PhaseSpace N) :
      fderiv ℝ (fun w ↦ canonicalOneForm (g.Φ w) (fderiv ℝ g.Φ w δa)) z δb =
        pairing (fderiv ℝ g.Φ z δb).2 (fderiv ℝ g.Φ z δa).1 +
          pairing (g.Φ z).2
            (fderiv ℝ (fun w ↦ fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N) w δa) z δb).1 := by
    have hp2 : ∀ i, DifferentiableAt ℝ (fun w : PhaseSpace N ↦ (g.Φ w).2 i) z := fun i ↦
      ((differentiableAt_pi.mp differentiableAt_snd i).comp z (PhaseDiffeo.differentiable g.Φ z))
    have hq1 : ∀ i, DifferentiableAt ℝ
        (fun w : PhaseSpace N ↦ (fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N) w δa).1 i) z :=
      fun i ↦ ((differentiableAt_pi.mp differentiableAt_fst i).comp z
        (((g.Φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
          (by simp) z))
    change fderiv ℝ (fun w ↦ ∑ i : Fin N, (g.Φ w).2 i * (fderiv ℝ g.Φ w δa).1 i) z δb = _
    rw [fderiv_fun_sum fun i _ ↦ (hp2 i).fun_mul (hq1 i), sum_apply]
    have hterm : ∀ i : Fin N,
        fderiv ℝ (fun w ↦ (g.Φ w).2 i * (fderiv ℝ g.Φ w δa).1 i) z δb =
          (fderiv ℝ g.Φ z δb).2 i * (fderiv ℝ g.Φ z δa).1 i +
            (g.Φ z).2 i *
              (fderiv ℝ (fun w ↦ fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N) w δa) z δb).1 i := by
      intro i
      rw [fderiv_fun_mul (hp2 i) (hq1 i)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hd_p : fderiv ℝ (fun w : PhaseSpace N ↦ (g.Φ w).2 i) z δb =
          (fderiv ℝ g.Φ z δb).2 i := by
        let L : PhaseSpace N →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
        change fderiv ℝ (L ∘ (g.Φ : PhaseSpace N → PhaseSpace N)) z δb = _
        rw [fderiv_comp z L.differentiableAt (PhaseDiffeo.differentiable g.Φ z), L.fderiv]
        rfl
      have hd_q : fderiv ℝ (fun w : PhaseSpace N ↦ (fderiv ℝ g.Φ w δa).1 i) z δb =
          (fderiv ℝ (fun w ↦ fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N) w δa) z δb).1 i := by
        let L : PhaseSpace N →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
        change fderiv ℝ (L ∘ fun w ↦ fderiv ℝ (g.Φ : PhaseSpace N → PhaseSpace N) w δa) z δb = _
        rw [fderiv_comp z L.differentiableAt
          (((g.Φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply
            contDiff_const).differentiable (by simp) z), L.fderiv]
        rfl
      rw [hd_p, hd_q]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rfl
  have hc₁ : fderiv ℝ (fun w ↦ fderiv ℝ g.φ w δz₂ +
      canonicalOneForm (g.Φ w) (fderiv ℝ g.Φ w δz₂)) z δz₁ =
      fderiv ℝ (fun w ↦ canonicalOneForm w δz₂) z δz₁ := by
    have hfn : (fun w ↦ fderiv ℝ g.φ w δz₂ + canonicalOneForm (g.Φ w) (fderiv ℝ g.Φ w δz₂)) =
        fun w ↦ canonicalOneForm w δz₂ := funext fun w ↦ g.contact_eq w δz₂
    rw [hfn]
  have hc₂ : fderiv ℝ (fun w ↦ fderiv ℝ g.φ w δz₁ +
      canonicalOneForm (g.Φ w) (fderiv ℝ g.Φ w δz₁)) z δz₂ =
      fderiv ℝ (fun w ↦ canonicalOneForm w δz₁) z δz₂ := by
    have hfn : (fun w ↦ fderiv ℝ g.φ w δz₁ + canonicalOneForm (g.Φ w) (fderiv ℝ g.Φ w δz₁)) =
        fun w ↦ canonicalOneForm w δz₁ := funext fun w ↦ g.contact_eq w δz₁
    rw [hfn]
  have hd_φ (δa : PhaseSpace N) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ g.φ w δa) z :=
    (contDiff_fderiv_const g.φ.smooth δa).differentiable (by simp) z
  have hd_θ (δa : PhaseSpace N) :
      DifferentiableAt ℝ (fun w ↦ canonicalOneForm (g.Φ w) (fderiv ℝ g.Φ w δa)) z := by
    have h_eq : (fun w ↦ canonicalOneForm (g.Φ w) (fderiv ℝ g.Φ w δa)) =
        fun w ↦ canonicalOneForm w δa - fderiv ℝ g.φ w δa := by
      ext w; linarith [g.contact_eq w δa]
    rw [h_eq]
    have hθ_lin : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ canonicalOneForm w δa) z := by
      change DifferentiableAt ℝ (fun w : PhaseSpace N ↦ ∑ i : Fin N, w.2 i * δa.1 i) z
      exact DifferentiableAt.fun_sum fun i _ ↦
        ((differentiableAt_pi.mp differentiableAt_snd i).fun_mul (differentiableAt_const _))
    exact hθ_lin.fun_sub (hd_φ δa)
  rw [fderiv_fun_add (hd_φ δz₂) (hd_θ δz₂), add_apply,
    hpull_deriv δz₂ δz₁] at hc₁
  rw [fderiv_fun_add (hd_φ δz₁) (hd_θ δz₁), add_apply,
    hpull_deriv δz₁ δz₂] at hc₂
  have hrhs := canonicalSymplecticForm_eq_neg_extDeriv_oneForm z δz₁ δz₂
  rw [hφ_symm, hΦ_symm] at hc₁
  simp only [canonicalSymplecticForm_apply] at hrhs ⊢
  linarith

/-! ### Fiber Translations $B$, Isostatic Subgroup $S$, and Theorem 1 -/

/-- The fiber-translation diffeomorphism $\tau_\psi : P \simeqₘ[ℝ] P$ sending
$(q, p) \mapsto (q, p - \delta\psi/\delta q)$ (line 154). -/
noncomputable def tauShift {N : ℕ} (ψ : ConfigSpaceFunc N) : PhaseDiffeo N :=
  PhaseDiffeo.ofContDiff
    (fun z ↦ (z.1, z.2 - configGrad ψ z.1))
    (fun z ↦ (z.1, z.2 + configGrad ψ z.1))
    (fun z ↦ by ext i <;> simp)
    (fun z ↦ by ext i <;> simp)
    (contDiff_fst.prodMk (contDiff_snd.sub (ψ.contDiff_configGrad.comp contDiff_fst)))
    (contDiff_fst.prodMk (contDiff_snd.add (ψ.contDiff_configGrad.comp contDiff_fst)))

@[simp] theorem tauShift_apply {N : ℕ} (ψ : ConfigSpaceFunc N) (z : PhaseSpace N) :
    tauShift ψ z = (z.1, z.2 - configGrad ψ z.1) := rfl

@[simp] theorem tauShift_symm_apply {N : ℕ} (ψ : ConfigSpaceFunc N) (z : PhaseSpace N) :
    (tauShift ψ).symm z = (z.1, z.2 + configGrad ψ z.1) := rfl

@[simp] theorem tauShift_zero {N : ℕ} :
    tauShift (0 : ConfigSpaceFunc N) = Diffeomorph.refl 𝓘(ℝ, PhaseSpace N) (PhaseSpace N) ∞ := by
  refine Diffeomorph.ext fun z ↦ Prod.ext rfl ?_
  simp

@[simp] theorem tauShift_add {N : ℕ} (ψ₁ ψ₂ : ConfigSpaceFunc N) :
    tauShift (ψ₁ + ψ₂) = (tauShift ψ₂).trans (tauShift ψ₁) := by
  refine Diffeomorph.ext fun z ↦ Prod.ext rfl ?_
  simp [tauShift_apply, configGrad_add, sub_sub, add_comm]

@[simp] theorem tauShift_neg {N : ℕ} (ψ : ConfigSpaceFunc N) :
    tauShift (-ψ) = (tauShift ψ).symm := by
  refine Diffeomorph.ext fun z ↦ Prod.ext rfl ?_
  simp [tauShift_apply, tauShift_symm_apply, configGrad_neg]

private theorem fst_fderiv_of_fst_eq {N : ℕ} (Φ : PhaseDiffeo N)
    (h : ∀ z : PhaseSpace N, (Φ z).1 = z.1) (z δz : PhaseSpace N) :
    (fderiv ℝ Φ z δz).1 = δz.1 := by
  have hcomp : Prod.fst ∘ (Φ : PhaseSpace N → PhaseSpace N) = Prod.fst := funext h
  have hd : (fderiv ℝ (Prod.fst ∘ (Φ : PhaseSpace N → PhaseSpace N)) z δz) = δz.1 := by
    rw [hcomp, fderiv_fst]; rfl
  rw [fderiv_comp z differentiableAt_fst (PhaseDiffeo.differentiable Φ z), fderiv_fst] at hd
  exact hd

/-- The fiber-translation contactomorphism $b_\psi = (\tau_\psi, \pi^*\psi) \in G$ associated
with $\psi \in C(Q)$ (lines 154–156). -/
noncomputable def fiberTranslation {N : ℕ} (ψ : ConfigSpaceFunc N) : Contactomorphism N where
  Φ := tauShift ψ
  φ := pullbackConfig ψ
  contact_eq' z δz := by
    have hfst : (fderiv ℝ (tauShift ψ) z δz).1 = δz.1 :=
      fst_fderiv_of_fst_eq (tauShift ψ) (fun _ ↦ rfl) z δz
    rw [fderiv_pullbackConfig, fderiv_config_eq_pairing, canonicalOneForm_apply,
      hfst, canonicalOneForm_apply]
    simp

@[simp] theorem fiberTranslation_Φ {N : ℕ} (ψ : ConfigSpaceFunc N) :
    (fiberTranslation ψ).Φ = tauShift ψ := rfl

@[simp] theorem fiberTranslation_φ {N : ℕ} (ψ : ConfigSpaceFunc N) :
    (fiberTranslation ψ).φ = pullbackConfig ψ := rfl

@[simp] theorem fiberTranslation_zero {N : ℕ} :
    fiberTranslation (0 : ConfigSpaceFunc N) = 1 := by
  refine Contactomorphism.ext tauShift_zero ?_
  ext z; rfl

@[simp] theorem fiberTranslation_add {N : ℕ} (ψ₁ ψ₂ : ConfigSpaceFunc N) :
    fiberTranslation (ψ₁ + ψ₂) = fiberTranslation ψ₁ * fiberTranslation ψ₂ := by
  refine Contactomorphism.ext (tauShift_add ψ₁ ψ₂) ?_
  ext z; rfl

@[simp] theorem fiberTranslation_neg {N : ℕ} (ψ : ConfigSpaceFunc N) :
    fiberTranslation (-ψ) = (fiberTranslation ψ)⁻¹ := by
  refine Contactomorphism.ext (tauShift_neg ψ) ?_
  ext z; rfl

theorem fiberTranslation_injective {N : ℕ} :
    Injective (fiberTranslation : ConfigSpaceFunc N → Contactomorphism N) := by
  intro ψ₁ ψ₂ h
  ext q
  have hφ : (fiberTranslation ψ₁).φ (q, 0) = (fiberTranslation ψ₂).φ (q, 0) := by rw [h]
  simpa using hφ

/-- Group homomorphism from the additive group $C(Q)$ (via `Multiplicative`) to the
contactomorphism group $G$. -/
noncomputable def fiberTranslationHom (N : ℕ) :
    Multiplicative (ConfigSpaceFunc N) →* Contactomorphism N where
  toFun ψ := fiberTranslation (Multiplicative.toAdd ψ)
  map_one' := by simp
  map_mul' ψ₁ ψ₂ := by simp

@[simp] theorem fiberTranslationHom_ofAdd {N : ℕ} (ψ : ConfigSpaceFunc N) :
    fiberTranslationHom N (Multiplicative.ofAdd ψ) = fiberTranslation ψ := by
  simp [fiberTranslationHom]

@[simp] theorem fiberTranslationHom_apply {N : ℕ} (ψ : Multiplicative (ConfigSpaceFunc N)) :
    fiberTranslationHom N ψ = fiberTranslation (Multiplicative.toAdd ψ) := rfl

/-- The subgroup $B \subset G$ of fiber translations (line 156). -/
noncomputable def fiberTranslationSubgroup (N : ℕ) : Subgroup (Contactomorphism N) :=
  (fiberTranslationHom N).range

theorem mem_fiberTranslationSubgroup_iff_exists {N : ℕ} (g : Contactomorphism N) :
    g ∈ fiberTranslationSubgroup N ↔ ∃ ψ : ConfigSpaceFunc N, fiberTranslation ψ = g := by
  change (∃ y : Multiplicative (ConfigSpaceFunc N), fiberTranslationHom N y = g) ↔ _
  exact Multiplicative.ofAdd.surjective.exists

theorem fiberTranslation_mem_fiberTranslationSubgroup {N : ℕ} (ψ : ConfigSpaceFunc N) :
    fiberTranslation ψ ∈ fiberTranslationSubgroup N :=
  ⟨Multiplicative.ofAdd ψ, by simp⟩

/-- Group isomorphism $I_B^{-1} : C(Q) \simeq* B$ between the abelian group of smooth functions
on configuration space and the fiber-translation subgroup $B$. -/
noncomputable def fiberTranslationEquiv (N : ℕ) :
    Multiplicative (ConfigSpaceFunc N) ≃* fiberTranslationSubgroup N :=
  MonoidHom.ofInjective (f := fiberTranslationHom N) (by
    intro a b hab
    exact Multiplicative.toAdd.injective (fiberTranslation_injective hab))

/-- The group isomorphism $I_B : B \simeq* C(Q)$ sending $(\tau_\psi, \pi^*\psi) \mapsto \psi$
(line 156). -/
noncomputable def I_B (N : ℕ) :
    fiberTranslationSubgroup N ≃* Multiplicative (ConfigSpaceFunc N) :=
  (fiberTranslationEquiv N).symm

@[simp] theorem I_B_fiberTranslation {N : ℕ} (ψ : ConfigSpaceFunc N) :
    Multiplicative.toAdd
      (I_B N ⟨fiberTranslation ψ, fiberTranslation_mem_fiberTranslationSubgroup ψ⟩) = ψ := by
  have h := (fiberTranslationEquiv N).symm_apply_apply (Multiplicative.ofAdd ψ)
  have hsub : (⟨fiberTranslation ψ, fiberTranslation_mem_fiberTranslationSubgroup ψ⟩ :
      fiberTranslationSubgroup N) = fiberTranslationEquiv N (Multiplicative.ofAdd ψ) := by
    ext1; rfl
  rw [I_B, hsub, h]
  simp

/-- The subgroup $B$ of fiber translations is abelian. -/
theorem fiberTranslationSubgroup_mul_comm {N : ℕ}
    (b₁ b₂ : Contactomorphism N)
    (hb₁ : b₁ ∈ fiberTranslationSubgroup N) (hb₂ : b₂ ∈ fiberTranslationSubgroup N) :
    b₁ * b₂ = b₂ * b₁ := by
  rcases (mem_fiberTranslationSubgroup_iff_exists b₁).mp hb₁ with ⟨ψ₁, rfl⟩
  rcases (mem_fiberTranslationSubgroup_iff_exists b₂).mp hb₂ with ⟨ψ₂, rfl⟩
  rw [← fiberTranslation_add, ← fiberTranslation_add, add_comm]

noncomputable instance {N : ℕ} : CommGroup (fiberTranslationSubgroup N) where
  mul_comm a b := Subtype.ext (fiberTranslationSubgroup_mul_comm a.1 b.1 a.2 b.2)

/-- Geometric characterization of the fiber-translation subgroup $B$: a contactomorphism
$g = (\Phi, \varphi) \in G$ belongs to $B$ if and only if $\Phi$ preserves the configuration
coordinate $q$ everywhere on $P$. -/
theorem mem_fiberTranslationSubgroup_iff {N : ℕ} (g : Contactomorphism N) :
    g ∈ fiberTranslationSubgroup N ↔ ∀ z : PhaseSpace N, (g.Φ z).1 = z.1 := by
  rw [mem_fiberTranslationSubgroup_iff_exists]
  constructor
  · rintro ⟨ψ, rfl⟩ z
    rfl
  · intro hfst
    let ψ : ConfigSpaceFunc N :=
      ConfigSpaceFunc.ofContDiff (fun q ↦ g.φ (q, 0))
        (g.φ.smooth.comp (contDiff_id.prodMk contDiff_const))
    have hdfst : ∀ z δz : PhaseSpace N, (fderiv ℝ g.Φ z δz).1 = δz.1 :=
      fst_fderiv_of_fst_eq g.Φ hfst
    have hcontact : ∀ z : PhaseSpace N,
        partialQ g.φ z + (g.Φ z).2 = z.2 ∧ partialP g.φ z = 0 := by
      intro z
      refine eq_of_pairing_phase_eq fun δz ↦ ?_
      have hc := g.contact_eq z δz
      rw [fderiv_phase_eq_pairing, canonicalOneForm_apply, hdfst, canonicalOneForm_apply] at hc
      calc pairing (partialQ g.φ z + (g.Φ z).2) δz.1 + pairing δz.2 (partialP g.φ z)
          = pairing (partialQ g.φ z) δz.1 + pairing δz.2 (partialP g.φ z) +
              pairing (g.Φ z).2 δz.1 := by rw [pairing_add_left]; ring
        _ = pairing z.2 δz.1 + pairing δz.2 0 := by rw [hc, pairing_zero_right, add_zero]
    have hφ_mem : g.φ ∈ fiberPhaseSubalgebra N := fun z ↦ (hcontact z).2
    have hφ_pull : g.φ = pullbackConfig ψ := by
      ext ⟨q, p⟩
      exact apply_eq_zero_p_of_mem_fiberPhaseSubalgebra hφ_mem q p
    refine ⟨ψ, ?_⟩
    refine Contactomorphism.ext ?_ hφ_pull.symm
    refine Diffeomorph.ext fun z ↦ Prod.ext (hfst z).symm ?_
    have hq : partialQ g.φ z = configGrad ψ z.1 := by
      rw [hφ_pull, partialQ_pullbackConfig]
    have hp : partialQ g.φ z + (g.Φ z).2 = z.2 := (hcontact z).1
    ext i
    have hi := congrFun hp i
    have hqi := congrFun hq i
    simp only [Pi.add_apply] at hi
    simp only [fiberTranslation_Φ, tauShift_apply, Pi.sub_apply]
    linarith

/-- The subgroup $S \subset G$ of isostatic contactomorphisms (line 178): contactomorphisms
$s = (\Phi, \varphi)$ satisfying $\Phi(Z) = Z$ and $\varphi(Z) = 0$ on the zero section
$Z = \{p = 0\}$. -/
noncomputable def isostaticSubgroup (N : ℕ) : Subgroup (Contactomorphism N) where
  carrier := {s | (∀ q, (s.Φ (q, 0)).2 = 0) ∧
    (∀ q, (s.Φ.symm (q, 0)).2 = 0) ∧ (∀ q, s.φ (q, 0) = 0)}
  one_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  mul_mem' := by
    rintro s₁ s₂ ⟨h₁, h₁s, h₁φ⟩ ⟨h₂, h₂s, h₂φ⟩
    refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
    · change (s₁.Φ (s₂.Φ (q, 0))).2 = 0
      rw [Prod.mk.eta (p := s₂.Φ (q, 0)) |>.symm, h₂ q]
      exact h₁ (s₂.Φ (q, 0)).1
    · change (s₂.Φ.symm (s₁.Φ.symm (q, 0))).2 = 0
      rw [Prod.mk.eta (p := s₁.Φ.symm (q, 0)) |>.symm, h₁s q]
      exact h₂s (s₁.Φ.symm (q, 0)).1
    · change s₁.φ (s₂.Φ (q, 0)) + s₂.φ (q, 0) = 0
      rw [Prod.mk.eta (p := s₂.Φ (q, 0)) |>.symm, h₂ q, h₁φ (s₂.Φ (q, 0)).1,
        h₂φ q, add_zero]
  inv_mem' := by
    rintro s ⟨h, hs, hφ⟩
    refine ⟨fun q ↦ hs q, fun q ↦ h q, fun q ↦ ?_⟩
    change -(s.φ (s.Φ.symm (q, 0))) = 0
    rw [Prod.mk.eta (p := s.Φ.symm (q, 0)) |>.symm, hs q,
      hφ (s.Φ.symm (q, 0)).1, neg_zero]

@[simp] theorem mem_isostaticSubgroup_iff {N : ℕ} (s : Contactomorphism N) :
    s ∈ isostaticSubgroup N ↔
      (∀ q, (s.Φ (q, 0)).2 = 0) ∧ (∀ q, (s.Φ.symm (q, 0)).2 = 0) ∧ (∀ q, s.φ (q, 0) = 0) :=
  Iff.rfl

/-- An isostatic contactomorphism maps the zero section $Z$ onto $Z$ and vanishes on $Z$:
$\Phi(Z) = Z$ and $\varphi|_Z = 0$. -/
theorem isostatic_image_zeroSection {N : ℕ} (s : Contactomorphism N) :
    s ∈ isostaticSubgroup N ↔
      s.Φ '' zeroSection N = zeroSection N ∧ s.φ ∈ isostaticPhaseSubalgebra N := by
  rw [mem_isostaticSubgroup_iff]
  constructor
  · rintro ⟨h, hs, hφ⟩
    refine ⟨?_, hφ⟩
    ext z
    simp only [Set.mem_image, mem_zeroSection_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Prod.mk.eta (p := w) |>.symm, hw]
      exact h w.1
    · intro hz
      refine ⟨s.Φ.symm z, ?_, s.Φ.apply_symm_apply z⟩
      rw [Prod.mk.eta (p := z) |>.symm, hz]
      exact hs z.1
  · rintro ⟨him, hφ⟩
    refine ⟨fun q ↦ ?_, fun q ↦ ?_, hφ⟩
    · have hmem : s.Φ (q, 0) ∈ s.Φ '' zeroSection N := ⟨(q, 0), rfl, rfl⟩
      rw [him, mem_zeroSection_iff] at hmem
      exact hmem
    · have hmem : (q, (0 : ConfigSpace N)) ∈ s.Φ '' zeroSection N := by rw [him]; rfl
      rcases hmem with ⟨w, hw, hw_eq⟩
      have hsymm : s.Φ.symm (q, 0) = w := by rw [← hw_eq, s.Φ.symm_apply_apply]
      rw [hsymm]
      exact hw

/-- The fiber-translation subgroup $B$ and the isostatic subgroup $S$ intersect trivially:
$B \cap S = \{e\}$. -/
theorem fiberTranslationSubgroup_inf_isostaticSubgroup {N : ℕ} :
    fiberTranslationSubgroup N ⊓ isostaticSubgroup N = ⊥ := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_bot, mem_fiberTranslationSubgroup_iff_exists,
    mem_isostaticSubgroup_iff]
  constructor
  · rintro ⟨⟨ψ, rfl⟩, ⟨_, _, hφ⟩⟩
    have hψ : ψ = 0 := by ext q; exact hφ q
    rw [hψ, fiberTranslation_zero]
  · rintro rfl
    exact ⟨⟨0, fiberTranslation_zero⟩, by simp, by simp, by simp⟩

/-- The neighborhood $U_G \subset G$ of contactomorphisms $g = (\Phi, \varphi)$ for which
$\Phi(Z)$ is a smooth graph over configuration space $Q$, i.e., $q \mapsto (\Phi(q, 0)).1$ is a
smooth diffeomorphism $\eta : Q \simeqₘ[ℝ] Q$ (line 192). -/
def IsGraphOverZeroSection {N : ℕ} (g : Contactomorphism N) : Prop :=
  ∃ η : ConfigDiffeo N, ∀ q : ConfigSpace N, (g.Φ (q, 0)).1 = η q

theorem isGraphOverZeroSection_one {N : ℕ} :
    IsGraphOverZeroSection (1 : Contactomorphism N) :=
  ⟨Diffeomorph.refl 𝓘(ℝ, ConfigSpace N) (ConfigSpace N) ∞, fun _ ↦ rfl⟩

/-- Every isostatic contactomorphism $s \in S$ induces a configuration-space diffeomorphism
$\eta_s : Q \simeqₘ[ℝ] Q$ such that $\Phi_s \circ \iota_Q = \iota_Q \circ \eta_s$ (line 198). -/
noncomputable def isostaticConfigDiffeo {N : ℕ} (s : Contactomorphism N)
    (hs : s ∈ isostaticSubgroup N) : ConfigDiffeo N :=
  ConfigDiffeo.ofContDiff
    (fun q ↦ (s.Φ (q, 0)).1)
    (fun q ↦ (s.Φ.symm (q, 0)).1)
    (fun q ↦ by
      rw [mem_isostaticSubgroup_iff] at hs
      have h1 : s.Φ (q, 0) = ((s.Φ (q, 0)).1, 0) := Prod.ext rfl (hs.1 q)
      have h2 : s.Φ.symm ((s.Φ (q, 0)).1, 0) = (q, 0) := by
        rw [← h1, s.Φ.symm_apply_apply]
      exact congrArg Prod.fst h2)
    (fun q ↦ by
      rw [mem_isostaticSubgroup_iff] at hs
      have h1 : s.Φ.symm (q, 0) = ((s.Φ.symm (q, 0)).1, 0) := Prod.ext rfl (hs.2.1 q)
      have h2 : s.Φ ((s.Φ.symm (q, 0)).1, 0) = (q, 0) := by
        rw [← h1, s.Φ.apply_symm_apply]
      exact congrArg Prod.fst h2)
    (contDiff_fst.comp (s.Φ.contDiff.comp (contDiff_id.prodMk contDiff_const)))
    (contDiff_fst.comp (s.Φ.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)))

theorem isGraphOverZeroSection_mul_of_mem {N : ℕ} {b s : Contactomorphism N}
    (hb : b ∈ fiberTranslationSubgroup N) (hs : s ∈ isostaticSubgroup N) :
    IsGraphOverZeroSection (b * s) := by
  refine ⟨isostaticConfigDiffeo s hs, fun q ↦ ?_⟩
  rw [Contactomorphism.mul_Φ_apply]
  exact (mem_fiberTranslationSubgroup_iff b).mp hb (s.Φ (q, 0))

/-- Generating function $\psi_g(\tilde{q}) = \varphi(\eta^{-1}(\tilde{q}), 0) \in C(Q)$ for the
Lagrangian submanifold $\Phi(Z)$ of a contactomorphism $g \in U_G$ (lines 198–202). -/
noncomputable def generatingFunc {N : ℕ} (g : Contactomorphism N) (η : ConfigDiffeo N) :
    ConfigSpaceFunc N :=
  ConfigSpaceFunc.ofContDiff (fun q ↦ g.φ (η.symm q, 0))
    (g.φ.smooth.comp (η.symm.contDiff.prodMk contDiff_const))

@[simp] theorem generatingFunc_apply {N : ℕ} (g : Contactomorphism N)
    (η : ConfigDiffeo N) (q : ConfigSpace N) :
    generatingFunc g η q = g.φ (η.symm q, 0) := rfl

theorem generatingFunc_eta {N : ℕ} (g : Contactomorphism N)
    (η : ConfigDiffeo N) (q : ConfigSpace N) :
    generatingFunc g η (η q) = g.φ (q, 0) := by
  simp [generatingFunc]

/-- For $g = (\Phi, \varphi) \in U_G$ with configuration diffeomorphism $\eta$, the image
$\Phi(Z)$ of the zero section is the Lagrangian graph $p = -\delta\psi_g/\delta q$ (line 194). -/
theorem lagrangian_graph_zeroSection {N : ℕ} (g : Contactomorphism N) (η : ConfigDiffeo N)
    (hη : ∀ q : ConfigSpace N, (g.Φ (q, 0)).1 = η q) (q : ConfigSpace N) :
    (g.Φ (q, 0)).2 = -configGrad (generatingFunc g η) ((g.Φ (q, 0)).1) := by
  rw [hη q]
  apply ext_of_pairing_eq
  intro v
  let δq := fderiv ℝ η.symm (η q) v
  have hη_δq : fderiv ℝ η q δq = v := by
    have h0 := ConfigDiffeo.fderiv_comp_symm η (η q) v
    rw [η.symm_apply_apply] at h0
    exact h0
  have h_embed_hasFDeriv : HasFDerivAt (zeroSectionEmbed : ConfigSpace N → PhaseSpace N)
      (ContinuousLinearMap.inl ℝ (ConfigSpace N) (ConfigSpace N)) q :=
    hasFDerivAt_prodMk_left q (0 : ConfigSpace N)
  have h_embed_diff : DifferentiableAt ℝ (zeroSectionEmbed : ConfigSpace N → PhaseSpace N) q :=
    h_embed_hasFDeriv.differentiableAt
  have h_embed_fderiv :
      fderiv ℝ (zeroSectionEmbed : ConfigSpace N → PhaseSpace N) q δq = (δq, 0) := by
    rw [h_embed_hasFDeriv.fderiv, ContinuousLinearMap.inl_apply]
  have h_fst_fderiv : (fderiv ℝ g.Φ (q, 0) (δq, 0)).1 = v := by
    have hcomp : Prod.fst ∘ (g.Φ : PhaseSpace N → PhaseSpace N) ∘ zeroSectionEmbed = η :=
      funext hη
    have hd : fderiv ℝ (Prod.fst ∘ (g.Φ : PhaseSpace N → PhaseSpace N) ∘ zeroSectionEmbed) q δq =
        v := by
      rw [hcomp, hη_δq]
    rw [fderiv_comp q differentiableAt_fst
      ((PhaseDiffeo.differentiable g.Φ (q, 0)).comp q h_embed_diff),
      fderiv_comp q (PhaseDiffeo.differentiable g.Φ (q, 0)) h_embed_diff,
      fderiv_fst, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      h_embed_fderiv] at hd
    exact hd
  have h_φ_fderiv :
      fderiv ℝ g.φ (q, 0) (δq, 0) = pairing (configGrad (generatingFunc g η) (η q)) v := by
    have hcomp : (g.φ : PhaseSpace N → ℝ) ∘ zeroSectionEmbed =
        (generatingFunc g η : ConfigSpace N → ℝ) ∘ η := by
      ext q'; simp [zeroSectionEmbed_apply]
    have hd₁ : fderiv ℝ ((g.φ : PhaseSpace N → ℝ) ∘ zeroSectionEmbed) q δq =
        fderiv ℝ g.φ (q, 0) (δq, 0) := by
      rw [fderiv_comp q (g.φ.differentiable (zeroSectionEmbed q)) h_embed_diff,
        ContinuousLinearMap.comp_apply, h_embed_fderiv, zeroSectionEmbed_apply]
    have hd₂ : fderiv ℝ ((generatingFunc g η : ConfigSpace N → ℝ) ∘ η) q δq =
        pairing (configGrad (generatingFunc g η) (η q)) v := by
      rw [fderiv_comp q ((generatingFunc g η).differentiable (η q))
        (ConfigDiffeo.differentiable η q),
        ContinuousLinearMap.comp_apply, hη_δq, fderiv_config_eq_pairing]
    rw [← hd₁, hcomp, hd₂]
  have hc := g.contact_eq (q, 0) (δq, 0)
  rw [h_φ_fderiv, canonicalOneForm_apply, h_fst_fderiv, canonicalOneForm_apply,
    pairing_zero_left] at hc
  rw [pairing_neg_left]
  linarith

/-- As a set in phase space $P$, the image $\Phi(Z)$ of the zero section under $g \in U_G$ is
exactly the Lagrangian graph $\{(q, p) \in P \mid p = -\delta\psi_g/\delta q\}$ (line 194). -/
theorem image_zeroSection_eq_lagrangian_graph {N : ℕ} (g : Contactomorphism N)
    (η : ConfigDiffeo N) (hη : ∀ q : ConfigSpace N, (g.Φ (q, 0)).1 = η q) :
    g.Φ '' zeroSection N =
      {z : PhaseSpace N | z.2 = -configGrad (generatingFunc g η) z.1} := by
  ext ⟨q, p⟩
  simp only [Set.mem_image, mem_zeroSection_iff, Set.mem_ofPred]
  constructor
  · rintro ⟨⟨q₀, p₀⟩, hp₀, hEq⟩
    subst hp₀
    have hlag := lagrangian_graph_zeroSection g η hη q₀
    rw [hEq] at hlag
    exact hlag
  · intro hp
    refine ⟨(η.symm q, 0), rfl, ?_⟩
    apply Prod.ext
    · rw [hη (η.symm q), η.apply_symm_apply]
    · rw [lagrangian_graph_zeroSection g η hη (η.symm q), hη (η.symm q), η.apply_symm_apply, hp]

/-- If $g \in U_G$ has configuration diffeomorphism $\eta$, then
$s(g) = b(g)^{-1} g \in S$ where $b(g) = (\tau_{\psi_g}, \pi^*\psi_g) \in B$ (lines 198–202). -/
theorem inv_fiberTranslation_generatingFunc_mul_mem_isostatic {N : ℕ}
    (g : Contactomorphism N) (η : ConfigDiffeo N)
    (hη : ∀ q : ConfigSpace N, (g.Φ (q, 0)).1 = η q) :
    (fiberTranslation (generatingFunc g η))⁻¹ * g ∈ isostaticSubgroup N := by
  let ψ := generatingFunc g η
  have hlag := lagrangian_graph_zeroSection g η hη
  have hs_zero : ∀ q : ConfigSpace N,
      (((fiberTranslation ψ)⁻¹ * g).Φ (q, 0)) = (η q, 0) := by
    intro q
    rw [Contactomorphism.mul_Φ_apply, Contactomorphism.inv_Φ, fiberTranslation_Φ,
      tauShift_symm_apply]
    apply Prod.ext
    · exact hη q
    · simp only [ψ, hlag q, neg_add_cancel]
  rw [mem_isostaticSubgroup_iff]
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [hs_zero q]
  · have hsymm : (((fiberTranslation ψ)⁻¹ * g).Φ).symm (q, 0) = (η.symm q, 0) := by
      have h1 := hs_zero (η.symm q)
      rw [η.apply_symm_apply] at h1
      have h2 := congrArg (((fiberTranslation ψ)⁻¹ * g).Φ).symm h1
      rw [Diffeomorph.symm_apply_apply] at h2
      exact h2.symm
    rw [hsymm]
  · simp only [Contactomorphism.mul_φ, Contactomorphism.inv_φ, fiberTranslation_Φ,
      fiberTranslation_φ, PhaseSpaceFunc.add_apply, PhaseSpaceFunc.neg_apply,
      PhaseSpaceFunc.compDiffeo_apply, tauShift_symm_apply, pullbackConfig_apply]
    rw [hη q, generatingFunc_eta, neg_add_cancel]

/-- **Theorem 1** (`\label{G_decomp_thm}`): A contactomorphism $g \in G$ belongs to the graph
neighborhood $U_G$ (`IsGraphOverZeroSection g`) if and only if there exist a unique fiber
translation $b \in B$ and a unique isostatic contactomorphism $s \in S$ such that $g = bs$. -/
theorem theorem1_contactomorphism_unique_factorization {N : ℕ} (g : Contactomorphism N) :
    IsGraphOverZeroSection g ↔
      ∃! bs : fiberTranslationSubgroup N × isostaticSubgroup N,
        (bs.1 : Contactomorphism N) * (bs.2 : Contactomorphism N) = g := by
  constructor
  · rintro ⟨η, hη⟩
    let b : fiberTranslationSubgroup N :=
      ⟨fiberTranslation (generatingFunc g η),
        fiberTranslation_mem_fiberTranslationSubgroup (generatingFunc g η)⟩
    let s : isostaticSubgroup N :=
      ⟨(fiberTranslation (generatingFunc g η))⁻¹ * g,
        inv_fiberTranslation_generatingFunc_mul_mem_isostatic g η hη⟩
    have hbs : (b : Contactomorphism N) * (s : Contactomorphism N) = g :=
      mul_inv_cancel_left (fiberTranslation (generatingFunc g η)) g
    refine ⟨(b, s), hbs, ?_⟩
    rintro ⟨b', s'⟩ hbs'
    have h_inter : (b' : Contactomorphism N)⁻¹ * (b : Contactomorphism N) ∈
        fiberTranslationSubgroup N ⊓ isostaticSubgroup N := by
      refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ b'.2) b.2, ?_⟩
      have hmul : (b : Contactomorphism N) * (s : Contactomorphism N) =
          (b' : Contactomorphism N) * (s' : Contactomorphism N) := hbs.trans hbs'.symm
      have heq : (b' : Contactomorphism N)⁻¹ * (b : Contactomorphism N) =
          (s' : Contactomorphism N) * (s : Contactomorphism N)⁻¹ := by
        calc (b' : Contactomorphism N)⁻¹ * (b : Contactomorphism N)
            = (b' : Contactomorphism N)⁻¹ * ((b : Contactomorphism N) *
                (s : Contactomorphism N)) * (s : Contactomorphism N)⁻¹ := by
              rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
          _ = (b' : Contactomorphism N)⁻¹ * ((b' : Contactomorphism N) *
                (s' : Contactomorphism N)) * (s : Contactomorphism N)⁻¹ := by rw [hmul]
          _ = (s' : Contactomorphism N) * (s : Contactomorphism N)⁻¹ := by
              rw [← mul_assoc (b' : Contactomorphism N)⁻¹, inv_mul_cancel, one_mul]
      rw [heq]
      exact Subgroup.mul_mem _ s'.2 (Subgroup.inv_mem _ s.2)
    rw [fiberTranslationSubgroup_inf_isostaticSubgroup, Subgroup.mem_bot] at h_inter
    have h_b'_eq : (b' : Contactomorphism N) = (b : Contactomorphism N) :=
      inv_mul_eq_one.mp h_inter
    have hs_eq : (s' : Contactomorphism N) = (s : Contactomorphism N) := by
      have hmul : (b : Contactomorphism N) * (s' : Contactomorphism N) =
          (b : Contactomorphism N) * (s : Contactomorphism N) := by
        calc (b : Contactomorphism N) * (s' : Contactomorphism N)
            = (b' : Contactomorphism N) * (s' : Contactomorphism N) := by rw [← h_b'_eq]
          _ = g := hbs'
          _ = (b : Contactomorphism N) * (s : Contactomorphism N) := hbs.symm
      exact mul_left_cancel hmul
    exact Prod.ext (Subtype.ext h_b'_eq) (Subtype.ext hs_eq)
  · rintro ⟨⟨b, s⟩, hbs, _⟩
    rw [← hbs]
    exact isGraphOverZeroSection_mul_of_mem b.2 s.2

/-- Explicit equivalence $m : B \times S \simeq U_G$ between $B \times S$ and the neighborhood
$U_G \subset G$ of contactomorphisms whose zero-section image $\Phi(Z)$ is a smooth graph over
$Q$ (Theorem 1). -/
noncomputable def contactomorphismFactorizationEquiv (N : ℕ) :
    (fiberTranslationSubgroup N × isostaticSubgroup N) ≃
      {g : Contactomorphism N // IsGraphOverZeroSection g} where
  toFun bs := ⟨(bs.1 : Contactomorphism N) * (bs.2 : Contactomorphism N),
    isGraphOverZeroSection_mul_of_mem bs.1.2 bs.2.2⟩
  invFun g :=
    let η := Classical.choose g.2
    let hη := Classical.choose_spec g.2
    (⟨fiberTranslation (generatingFunc g.1 η),
      fiberTranslation_mem_fiberTranslationSubgroup (generatingFunc g.1 η)⟩,
     ⟨(fiberTranslation (generatingFunc g.1 η))⁻¹ * g.1,
      inv_fiberTranslation_generatingFunc_mul_mem_isostatic g.1 η hη⟩)
  left_inv bs := by
    have hex := (theorem1_contactomorphism_unique_factorization
      ((bs.1 : Contactomorphism N) * (bs.2 : Contactomorphism N))).mp
      (isGraphOverZeroSection_mul_of_mem bs.1.2 bs.2.2)
    obtain ⟨bs₀, _, huniq⟩ := hex
    let η := Classical.choose (isGraphOverZeroSection_mul_of_mem bs.1.2 bs.2.2)
    let hη := Classical.choose_spec (isGraphOverZeroSection_mul_of_mem bs.1.2 bs.2.2)
    let lhs : fiberTranslationSubgroup N × isostaticSubgroup N :=
      (⟨fiberTranslation (generatingFunc ((bs.1 : Contactomorphism N) *
          (bs.2 : Contactomorphism N)) η),
        fiberTranslation_mem_fiberTranslationSubgroup _⟩,
       ⟨(fiberTranslation (generatingFunc ((bs.1 : Contactomorphism N) *
          (bs.2 : Contactomorphism N)) η))⁻¹ *
          ((bs.1 : Contactomorphism N) * (bs.2 : Contactomorphism N)),
        inv_fiberTranslation_generatingFunc_mul_mem_isostatic _ η hη⟩)
    have hlhs : (lhs.1 : Contactomorphism N) * (lhs.2 : Contactomorphism N) =
        (bs.1 : Contactomorphism N) * (bs.2 : Contactomorphism N) :=
      mul_inv_cancel_left _ _
    exact (huniq lhs hlhs).trans (huniq bs rfl).symm
  right_inv g := by
    apply Subtype.ext
    exact mul_inv_cancel_left (fiberTranslation (generatingFunc g.1 (Classical.choose g.2))) g.1

private theorem contDiff_configDiffeo_family_symm {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (η : E → ConfigDiffeo N)
    (hη_sm : ContDiff ℝ ∞ (fun p : E × ConfigSpace N ↦ η p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : E × ConfigSpace N ↦ (η p.1).symm p.2) := by
  let F : E × ConfigSpace N → E × ConfigSpace N := fun p ↦ (p.1, η p.1 p.2)
  let Finv : E × ConfigSpace N → E × ConfigSpace N := fun p ↦ (p.1, (η p.1).symm p.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hη_sm
  have hF_left : ∀ p, Finv (F p) = p := fun ⟨t, q⟩ ↦ Prod.ext rfl ((η t).symm_apply_apply q)
  have hF_right : ∀ p, F (Finv p) = p := fun ⟨t, q⟩ ↦ Prod.ext rfl ((η t).apply_symm_apply q)
  suffices hFinv : ContDiff ℝ ∞ Finv from contDiff_snd.comp hFinv
  rw [contDiff_iff_contDiffAt]
  intro p₀
  let a : E × ConfigSpace N := Finv p₀
  have hFa : F a = p₀ := hF_right p₀
  have hF_diff : DifferentiableAt ℝ F a := hF.differentiable (by simp) a
  have hF_has : HasFDerivAt F (fderiv ℝ F a) a := hF_diff.hasFDerivAt
  have hfst_L : ∀ v : E × ConfigSpace N, (fderiv ℝ F a v).1 = v.1 := by
    intro v
    have hcomp : Prod.fst ∘ F = (Prod.fst : E × ConfigSpace N → E) := rfl
    have h1 := congrArg (fun M : (E × ConfigSpace N) →L[ℝ] E ↦ M v)
      (fderiv_comp a differentiableAt_fst hF_diff)
    rw [hcomp, fderiv_fst, ContinuousLinearMap.comp_apply, fderiv_fst] at h1
    exact h1.symm
  have hsnd_inr : ∀ δq : ConfigSpace N,
      (fderiv ℝ F a (0, δq)).2 = fderiv ℝ (η a.1) a.2 δq := by
    intro δq
    have hemb : HasFDerivAt (Prod.mk a.1 : ConfigSpace N → E × ConfigSpace N)
        (ContinuousLinearMap.inr ℝ E (ConfigSpace N)) a.2 := hasFDerivAt_prodMk_right a.1 a.2
    have hcomp : Prod.snd ∘ F ∘ Prod.mk a.1 = (η a.1 : ConfigSpace N → ConfigSpace N) := rfl
    have hfd : HasFDerivAt (Prod.snd ∘ F ∘ Prod.mk a.1)
        ((ContinuousLinearMap.snd ℝ E (ConfigSpace N)).comp
          ((fderiv ℝ F a).comp (ContinuousLinearMap.inr ℝ E (ConfigSpace N)))) a.2 := by
      have ha_eq : (a.1, a.2) = a := rfl
      exact (hasFDerivAt_snd.comp a.2 (ha_eq.symm ▸ hF_has |>.comp a.2 hemb))
    have h1 := congrArg (fun M : ConfigSpace N →L[ℝ] ConfigSpace N ↦ M δq) hfd.fderiv
    rw [hcomp] at h1
    exact h1.symm
  let A : E →L[ℝ] ConfigSpace N :=
    (ContinuousLinearMap.snd ℝ E (ConfigSpace N)).comp
      ((fderiv ℝ F a).comp (ContinuousLinearMap.inl ℝ E (ConfigSpace N)))
  let B : ConfigSpace N →L[ℝ] ConfigSpace N := fderiv ℝ (η a.1) a.2
  let Binv : ConfigSpace N →L[ℝ] ConfigSpace N := fderiv ℝ (η a.1).symm (η a.1 a.2)
  have hB_inv : ∀ w, B (Binv w) = w := fun w ↦ by
    have h0 := ConfigDiffeo.fderiv_comp_symm (η a.1) (η a.1 a.2) w
    rw [(η a.1).symm_apply_apply] at h0
    exact h0
  have hBinv_B : ∀ w, Binv (B w) = w := fun w ↦ by
    have hcomp : ((η a.1).symm : ConfigSpace N → ConfigSpace N) ∘ (η a.1) = fun x ↦ x :=
      funext (η a.1).symm_apply_apply
    have hd : fderiv ℝ (((η a.1).symm : ConfigSpace N → ConfigSpace N) ∘ (η a.1)) a.2 w = w := by
      rw [hcomp, fderiv_fun_id]; rfl
    rw [fderiv_comp a.2 (ConfigDiffeo.differentiable (η a.1).symm (η a.1 a.2))
      (ConfigDiffeo.differentiable (η a.1) a.2)] at hd
    exact hd
  have hLF_apply : ∀ v : E × ConfigSpace N, fderiv ℝ F a v = (v.1, A v.1 + B v.2) := by
    intro ⟨δt, δq⟩
    have hv : (δt, δq) = (δt, (0 : ConfigSpace N)) + ((0 : E), δq) := by
      ext <;> simp
    apply Prod.ext
    · exact hfst_L (δt, δq)
    · conv_lhs => rw [hv]
      rw [map_add, Prod.snd_add, hsnd_inr δq]
      rfl
  let Linv : (E × ConfigSpace N) →L[ℝ] (E × ConfigSpace N) :=
    (ContinuousLinearMap.fst ℝ E (ConfigSpace N)).prod
      (Binv.comp ((ContinuousLinearMap.snd ℝ E (ConfigSpace N)) -
        A.comp (ContinuousLinearMap.fst ℝ E (ConfigSpace N))))
  let e : (E × ConfigSpace N) ≃L[ℝ] (E × ConfigSpace N) :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℝ F a) Linv
      (fun ⟨δt, δq⟩ ↦ by
        rw [hLF_apply]
        apply Prod.ext
        · rfl
        · simp [Linv, hBinv_B])
      (fun ⟨δt, δy⟩ ↦ by
        change fderiv ℝ F a (δt, Binv (δy - A δt)) = (δt, δy)
        rw [hLF_apply]
        apply Prod.ext
        · rfl
        · simp [hB_inv])
  have he_coe : (e : (E × ConfigSpace N) →L[ℝ] (E × ConfigSpace N)) = fderiv ℝ F a := rfl
  have hF_has' : HasFDerivAt F (e : (E × ConfigSpace N) →L[ℝ] (E × ConfigSpace N)) a := by
    rwa [he_coe]
  have hFa_cd : ContDiffAt ℝ ∞ F a := hF.contDiffAt
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hloc : ContDiffAt ℝ ∞ (hFa_cd.localInverse hF_has' hne) (F a) :=
    hFa_cd.to_localInverse hF_has' hne
  let H := hFa_cd.toOpenPartialHomeomorph F hF_has' hne
  have hev : Finv =ᶠ[𝓝 (F a)] hFa_cd.localInverse hF_has' hne := by
    filter_upwards [H.open_target.mem_nhds
      (ContDiffAt.image_mem_toOpenPartialHomeomorph_target hFa_cd hF_has' hne)] with y hy
    have hHy : F (H.symm y) = y := H.right_inv hy
    calc
      Finv y = Finv (F (H.symm y)) := by rw [hHy]
      _ = H.symm y := hF_left (H.symm y)
  rw [← hFa]
  exact hloc.congr_of_eventuallyEq hev

/-- Smooth-family diffeomorphism property of the Theorem 1 factorization $m : B \times S \to U_G$:
for any Banach parameter space $E$ (in particular any finite-dimensional $\mathbb{R}^d$), a smooth
family of contactomorphisms $t \mapsto g_t \in U_G$ has smoothly varying unique factors
$b(g_t) = (\tau_{\psi_t}, \pi^*\psi_t) \in B$ and $s(g_t) = b(g_t)^{-1} g_t \in S$, and
conversely any smooth families $\psi_t$ and $s_t$ compose smoothly under $m$. -/
theorem smooth_family_factorization_iff {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : E → Contactomorphism N) (η : E → ConfigDiffeo N)
    (hη : ∀ t q, ((g t).Φ (q, 0)).1 = η t q) :
    (ContDiff ℝ ∞ (fun p : E × PhaseSpace N ↦ (g p.1).Φ p.2) ∧
      ContDiff ℝ ∞ (fun p : E × PhaseSpace N ↦ (g p.1).φ p.2)) ↔
    ((∀ t, (fiberTranslation (generatingFunc (g t) (η t)))⁻¹ * g t ∈ isostaticSubgroup N) ∧
      ContDiff ℝ ∞ (fun p : E × ConfigSpace N ↦ generatingFunc (g p.1) (η p.1) p.2) ∧
      ContDiff ℝ ∞ (fun p : E × PhaseSpace N ↦
        (((fiberTranslation (generatingFunc (g p.1) (η p.1)))⁻¹ * g p.1).Φ p.2)) ∧
      ContDiff ℝ ∞ (fun p : E × PhaseSpace N ↦
        (((fiberTranslation (generatingFunc (g p.1) (η p.1)))⁻¹ * g p.1).φ p.2))) := by
  let ψ : E → ConfigSpaceFunc N := fun t ↦ generatingFunc (g t) (η t)
  let s : E → Contactomorphism N := fun t ↦ (fiberTranslation (ψ t))⁻¹ * g t
  have hψ_grad_of (hψ : ContDiff ℝ ∞ (fun p : E × ConfigSpace N ↦ ψ p.1 p.2)) :
      ContDiff ℝ ∞ (fun p : E × ConfigSpace N ↦ configGrad (ψ p.1) p.2) := by
    rw [contDiff_pi]
    intro i
    have hpart : ∀ p : E × ConfigSpace N,
        configGrad (ψ p.1) p.2 i =
          fderiv ℝ (fun x : E × ConfigSpace N ↦ ψ x.1 x.2) p (0, Pi.single i 1) := by
      intro ⟨t, q⟩
      have hemb : HasFDerivAt (Prod.mk t : ConfigSpace N → E × ConfigSpace N)
          (ContinuousLinearMap.inr ℝ E (ConfigSpace N)) q :=
        hasFDerivAt_prodMk_right t q
      have hd : DifferentiableAt ℝ (fun x : E × ConfigSpace N ↦ ψ x.1 x.2) (t, q) :=
        hψ.differentiable (by simp) (t, q)
      change fderiv ℝ ((fun x : E × ConfigSpace N ↦ ψ x.1 x.2) ∘ Prod.mk t) q (Pi.single i 1) = _
      rw [fderiv_comp q hd hemb.differentiableAt, ContinuousLinearMap.comp_apply,
        hemb.fderiv, ContinuousLinearMap.inr_apply]
    simp_rw [hpart]
    exact contDiff_fderiv_const hψ (0, Pi.single i 1)
  constructor
  · rintro ⟨hgΦ, hgφ⟩
    have hη_sm : ContDiff ℝ ∞ (fun p : E × ConfigSpace N ↦ η p.1 p.2) := by
      have hEq : (fun p : E × ConfigSpace N ↦ η p.1 p.2) =
          fun p : E × ConfigSpace N ↦ ((g p.1).Φ (p.2, 0)).1 := funext fun ⟨t, q⟩ ↦ (hη t q).symm
      rw [hEq]
      exact contDiff_fst.comp (hgΦ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
    have hη_inv_smooth : ContDiff ℝ ∞ (fun p : E × ConfigSpace N ↦ (η p.1).symm p.2) :=
      contDiff_configDiffeo_family_symm η hη_sm
    have hψ_sm : ContDiff ℝ ∞ (fun p : E × ConfigSpace N ↦ ψ p.1 p.2) := by
      change ContDiff ℝ ∞ (fun p : E × ConfigSpace N ↦ (g p.1).φ ((η p.1).symm p.2, 0))
      exact hgφ.comp (contDiff_fst.prodMk (hη_inv_smooth.prodMk contDiff_const))
    have hψ_grad := hψ_grad_of hψ_sm
    refine ⟨fun t ↦ inv_fiberTranslation_generatingFunc_mul_mem_isostatic (g t) (η t) (hη t),
      hψ_sm, ?_, ?_⟩
    · change ContDiff ℝ ∞ (fun p : E × PhaseSpace N ↦
        (((g p.1).Φ p.2).1, ((g p.1).Φ p.2).2 + configGrad (ψ p.1) ((g p.1).Φ p.2).1))
      exact (contDiff_fst.comp hgΦ).prodMk
        ((contDiff_snd.comp hgΦ).add
          (hψ_grad.comp (contDiff_fst.prodMk (contDiff_fst.comp hgΦ))))
    · change ContDiff ℝ ∞ (fun p : E × PhaseSpace N ↦
        -ψ p.1 ((g p.1).Φ p.2).1 + (g p.1).φ p.2)
      exact (hψ_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp hgΦ))).neg.add hgφ
  · rintro ⟨_, hψ_sm, hsΦ, hsφ⟩
    have hψ_grad := hψ_grad_of hψ_sm
    have hg_eq : ∀ t, g t = fiberTranslation (ψ t) * s t := fun t ↦
      (mul_inv_cancel_left (fiberTranslation (ψ t)) (g t)).symm
    refine ⟨?_, ?_⟩
    · have hΦ_eq : (fun p : E × PhaseSpace N ↦ (g p.1).Φ p.2) =
          fun p : E × PhaseSpace N ↦
            (((s p.1).Φ p.2).1, ((s p.1).Φ p.2).2 - configGrad (ψ p.1) ((s p.1).Φ p.2).1) := by
        ext ⟨t, z⟩ i <;> rw [hg_eq t] <;> rfl
      rw [hΦ_eq]
      exact (contDiff_fst.comp hsΦ).prodMk
        ((contDiff_snd.comp hsΦ).sub
          (hψ_grad.comp (contDiff_fst.prodMk (contDiff_fst.comp hsΦ))))
    · have hφ_eq : (fun p : E × PhaseSpace N ↦ (g p.1).φ p.2) =
          fun p : E × PhaseSpace N ↦ ψ p.1 ((s p.1).Φ p.2).1 + (s p.1).φ p.2 := by
        ext ⟨t, z⟩; rw [hg_eq t]; rfl
      rw [hφ_eq]
      exact (hψ_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp hsΦ))).add hsφ

end Papers.arxiv_2308_02733

end
