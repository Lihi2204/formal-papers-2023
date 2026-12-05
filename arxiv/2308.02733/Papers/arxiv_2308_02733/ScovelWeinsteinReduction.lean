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

public import Papers.arxiv_2308_02733.ScovelWeinstein
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Scovel–Weinstein Reduction, Quotient Lie–Poisson Maps, and Collectivisation

Completes Section 2 ($C(P) = C_{\mathfrak{b}}(P) \oplus C_{\mathfrak{s}}(P)$,
$\mathfrak{g} = \mathfrak{b} \oplus \mathfrak{s}$, duals, $\mathrm{Ad}^*_g$), Section 3 (affine
closure Eq. 271, degree-2 non-closure, ideals $\mathcal{I}_\ell \triangleleft C_{\mathfrak{s}}(P)$,
non-ideal in $C(P)$, $\Gamma$ Eq. 285, $\mathfrak{s}_{\mathcal{I}}$ and $\Gamma_{\mathcal{I}}$
Eq. 301), and Section 5 Eq. 509 from J. W. Burby (`arXiv:2308.02733v1`), under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold Topology

private theorem pairing_def' {N : ℕ} (p q : Fin N → ℝ) : pairing p q = ∑ i : Fin N, p i * q i := rfl

private theorem partialQ_eq_fderiv_slice {N : ℕ} {f : PhaseSpace N → ℝ}
    (hf : Differentiable ℝ f) (z : PhaseSpace N) (j : Fin N) :
    partialQ f z j = fderiv ℝ (fun q ↦ f (q, z.2)) z.1 (Pi.single j 1) := by
  have hemb := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have h := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single j 1))
    (fderiv_comp z.1 (hf (z.1, z.2)) hemb.differentiableAt)
  rw [ContinuousLinearMap.comp_apply, hemb.fderiv, ContinuousLinearMap.inl_apply] at h
  change fderiv ℝ f z (Pi.single j 1, 0) = _; rw [← Prod.mk.eta (p := z)]; exact h.symm

private theorem partialP_eq_fderiv_slice {N : ℕ} {f : PhaseSpace N → ℝ}
    (hf : Differentiable ℝ f) (z : PhaseSpace N) (j : Fin N) :
    partialP f z j = fderiv ℝ (fun p ↦ f (z.1, p)) z.2 (Pi.single j 1) := by
  have hemb := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
  have h := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single j 1))
    (fderiv_comp z.2 (hf (z.1, z.2)) hemb.differentiableAt)
  rw [ContinuousLinearMap.comp_apply, hemb.fderiv, ContinuousLinearMap.inr_apply] at h
  change fderiv ℝ f z (0, Pi.single j 1) = _; rw [← Prod.mk.eta (p := z)]; exact h.symm

private theorem contDiff_p_pow {N : ℕ} (i₀ : Fin N) (m : ℕ) :
    ContDiff ℝ ∞ (fun z : PhaseSpace N ↦ (z.2 i₀) ^ m) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i₀).contDiff.comp
    contDiff_snd).pow m

private theorem partialP_const_mul_p_pow {N : ℕ} (i₀ i : Fin N) (c : ℝ) (m : ℕ)
    (z : PhaseSpace N) :
    partialP (fun w : PhaseSpace N ↦ c * (w.2 i₀) ^ (m + 1)) z i =
      if i = i₀ then (c * (m + 1 : ℝ)) * (z.2 i₀) ^ m else 0 := by
  rw [partialP_eq_fderiv_slice ((contDiff_const.mul (contDiff_p_pow i₀ (m + 1))).differentiable
    (by simp)) z i]
  let pᵢ : ConfigSpace N →L[ℝ] ℝ := ContinuousLinearMap.proj i₀
  have hd := (((pᵢ.hasFDerivAt (x := z.2)).pow (m + 1)).const_mul c).fderiv
  change fderiv ℝ (fun y : ConfigSpace N ↦ c * pᵢ y ^ (m + 1)) z.2 (Pi.single i 1) = _
  rw [hd]; by_cases hi : i = i₀
  · subst hi; simp [pᵢ, smul_eq_mul, nsmul_eq_mul]; ring
  · simp [pᵢ, hi]

/-! ### Taylor Remainder Decomposition and Direct Sums (Section 2, Lines 245–251) -/

/-- Integral Taylor remainder $h_R(q, p)_i = \int_0^1 (\partial h/\partial p_i)(q, t p)\,dt$. -/
def taylorRemainder {N : ℕ} (h : PhaseSpaceFunc N) (q p : ConfigSpace N) (i : Fin N) : ℝ :=
  ∫ t in (0 : ℝ)..1, partialP h (q, t • p) i
theorem taylorRemainder_def {N : ℕ} (h : PhaseSpaceFunc N) (q p : ConfigSpace N) (i : Fin N) :
    taylorRemainder h q p i = ∫ t in (0 : ℝ)..1, partialP h (q, t • p) i := by rfl

theorem contDiff_taylorRemainder {N : ℕ} (h : PhaseSpaceFunc N) (i : Fin N) :
    ContDiff ℝ ∞ (fun z : PhaseSpace N ↦ taylorRemainder h z.1 z.2 i) :=
  contDiff_infty.mpr fun n ↦ (((h.contDiff_partialP_apply i).comp
    (contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd))).of_le (by simp) :
    ContDiff ℝ ((n : ℕ∞) : ℕ∞ω) _).parametric_intervalIntegral

/-- Taylor remainder phase-space function $(q, p) \mapsto h_R(q, p)_i \in C(P)$. -/
def taylorRemainderFunc {N : ℕ} (h : PhaseSpaceFunc N) (i : Fin N) : PhaseSpaceFunc N :=
  PhaseSpaceFunc.ofContDiff (fun z ↦ taylorRemainder h z.1 z.2 i) (contDiff_taylorRemainder h i)
@[simp] theorem taylorRemainderFunc_apply {N : ℕ} (h : PhaseSpaceFunc N) (i : Fin N)
    (z : PhaseSpace N) : taylorRemainderFunc h i z = taylorRemainder h z.1 z.2 i := by rfl

/-- Line 248 Taylor remainder identity: $h(q, p) = h(q, 0) + \langle p, h_R(q, p) \rangle$. -/
theorem phaseSpace_taylor_remainder {N : ℕ} (h : PhaseSpaceFunc N) (q p : ConfigSpace N) :
    h (q, p) = h (q, 0) + pairing p (fun i ↦ taylorRemainder h q p i) := by
  let g' : ℝ → ℝ := fun t ↦ ∑ i : Fin N, p i * partialP h (q, t • p) i
  have hg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ h (q, s • p)) (g' t) t := fun t _ ↦
    ((h.differentiable (q, t • p)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t q).prodMk
      (by simpa using (hasDerivAt_id t).smul_const p))).congr_deriv
      (by rw [fderiv_phase_eq_pairing]; simp [g', pairing_def'])
  have hint (i : Fin N) :
      IntervalIntegrable (fun t : ℝ ↦ p i * partialP h (q, t • p) i) volume 0 1 :=
    (continuous_const.mul ((h.contDiff_partialP_apply i).continuous.comp
      (continuous_const.prodMk (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg (by
    rw [show g' = ∑ i : Fin N, fun t ↦ p i * partialP h (q, t • p) i from funext fun t ↦
      (Finset.sum_apply t Finset.univ (fun i s ↦ p i * partialP h (q, s • p) i)).symm]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ hint i)
  have hint_sum : ∫ t in (0 : ℝ)..1, g' t = ∑ i : Fin N, p i * taylorRemainder h q p i := by
    rw [show g' = fun t ↦ ∑ i : Fin N, p i * partialP h (q, t • p) i from rfl,
      intervalIntegral.integral_finsetSum (fun i _ ↦ hint i)]
    simp_rw [intervalIntegral.integral_const_mul, taylorRemainder_def]
  simp only [one_smul, zero_smul] at hftc; rw [hint_sum, pairing_def'] at *; linarith

/-- Linear restriction $h \mapsto (q \mapsto h(q, 0)) \in C(Q)$ to the zero section $Z$. -/
def zeroSectionRestrictLM (N : ℕ) : PhaseSpaceFunc N →ₗ[ℝ] ConfigSpaceFunc N where
  toFun h := ConfigSpaceFunc.ofContDiff (fun q ↦ h (q, 0))
    (h.smooth.comp (contDiff_id.prodMk contDiff_const))
  map_add' _ _ := by ext q; rfl
  map_smul' _ _ := by ext q; rfl
@[simp] theorem zeroSectionRestrictLM_apply {N : ℕ} (h : PhaseSpaceFunc N) (q : ConfigSpace N) :
    zeroSectionRestrictLM N h q = h (q, 0) := by rfl

/-- Linear pullback $\pi^* : C(Q) \to C(P)$ sending $\psi \mapsto ((q, p) \mapsto \psi(q))$. -/
def pullbackConfigLM (N : ℕ) : ConfigSpaceFunc N →ₗ[ℝ] PhaseSpaceFunc N where
  toFun := pullbackConfig
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl
@[simp] theorem pullbackConfigLM_apply {N : ℕ} (ψ : ConfigSpaceFunc N) :
    pullbackConfigLM N ψ = pullbackConfig ψ := by rfl
theorem pullbackConfig_mem_fiberPhaseSubalgebra {N : ℕ} (ψ : ConfigSpaceFunc N) :
    pullbackConfig ψ ∈ fiberPhaseSubalgebra N := fun z ↦ partialP_pullbackConfig ψ z

/-- Linear projection onto $C_{\mathfrak{s}}(P)$ sending $h \mapsto h - \pi^*(h|_Z)$. -/
def isostaticPartLM (N : ℕ) : PhaseSpaceFunc N →ₗ[ℝ] isostaticPhaseSubalgebra N where
  toFun h := ⟨h - pullbackConfig (zeroSectionRestrictLM N h), fun q ↦ by simp⟩
  map_add' _ _ := by ext z; simp; ring
  map_smul' _ _ := by ext z; simp; ring
@[simp] theorem isostaticPartLM_apply_val {N : ℕ} (h : PhaseSpaceFunc N) (z : PhaseSpace N) :
    (isostaticPartLM N h : PhaseSpaceFunc N) z = h z - h (z.1, 0) := by rfl
@[simp] theorem zeroSectionRestrictLM_isostatic {N : ℕ} (s : isostaticPhaseSubalgebra N) :
    zeroSectionRestrictLM N s.1 = 0 := by ext q; exact s.2 q
@[simp] theorem isostaticPartLM_pullbackConfig {N : ℕ} (ψ : ConfigSpaceFunc N) :
    isostaticPartLM N (pullbackConfig ψ) = 0 := by ext z; simp
@[simp] theorem isostaticPartLM_fiber {N : ℕ} (h : fiberPhaseSubalgebra N) :
    isostaticPartLM N h.1 = 0 := by
  ext ⟨q, p⟩; simp [apply_eq_zero_p_of_mem_fiberPhaseSubalgebra h.2 q p]
theorem phase_eq_pullback_add_isostatic {N : ℕ} (h : PhaseSpaceFunc N) :
    h = pullbackConfig (zeroSectionRestrictLM N h) + (isostaticPartLM N h : PhaseSpaceFunc N) := by
  ext z; simp

/-- Direct-sum decomposition $C(P) = C_{\mathfrak{b}}(P) \oplus C_{\mathfrak{s}}(P)$ (line 245). -/
theorem isCompl_fiberPhase_isostaticPhase (N : ℕ) :
    IsCompl (fiberPhaseSubalgebra N).toSubmodule (isostaticPhaseSubalgebra N).toSubmodule := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨?_, fun h _ ↦ Submodule.mem_sup.mpr ⟨_, pullbackConfig_mem_fiberPhaseSubalgebra _,
    _, (isostaticPartLM N h).2, (phase_eq_pullback_add_isostatic h).symm⟩⟩
  rintro h ⟨hb, hs⟩; rw [Submodule.mem_bot]; ext ⟨q, p⟩
  change h (q, p) = 0; rw [apply_eq_zero_p_of_mem_fiberPhaseSubalgebra hb q p]; exact hs q

/-- Linear isomorphism $C(P) \simeq_{\mathbb{R}} C(Q) \times C_{\mathfrak{s}}(P)$. -/
def phaseConfigDirectSumEquiv (N : ℕ) :
    PhaseSpaceFunc N ≃ₗ[ℝ] ConfigSpaceFunc N × isostaticPhaseSubalgebra N where
  toFun h := (zeroSectionRestrictLM N h, isostaticPartLM N h)
  invFun p := pullbackConfig p.1 + p.2.1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv h := (phase_eq_pullback_add_isostatic h).symm
  right_inv p := Prod.ext (by ext q; simp) (by ext z; simp [p.2.2 z.1])
@[simp] theorem phaseConfigDirectSumEquiv_apply {N : ℕ} (h : PhaseSpaceFunc N) :
    phaseConfigDirectSumEquiv N h = (zeroSectionRestrictLM N h, isostaticPartLM N h) := by rfl
@[simp] theorem phaseConfigDirectSumEquiv_symm_apply {N : ℕ}
    (p : ConfigSpaceFunc N × isostaticPhaseSubalgebra N) :
    (phaseConfigDirectSumEquiv N).symm p = pullbackConfig p.1 + p.2.1 := by rfl

/-- Linear isomorphism $C(Q) \simeq_{\mathbb{R}} C_{\mathfrak{b}}(P)$. -/
def configEquivFiberPhase (N : ℕ) : ConfigSpaceFunc N ≃ₗ[ℝ] fiberPhaseSubalgebra N where
  toFun ψ := ⟨pullbackConfig ψ, pullbackConfig_mem_fiberPhaseSubalgebra ψ⟩
  invFun h := zeroSectionRestrictLM N h.1
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl
  left_inv _ := by ext q; rfl
  right_inv h := by ext ⟨q, p⟩; exact (apply_eq_zero_p_of_mem_fiberPhaseSubalgebra h.2 q p).symm

/-- Direct-sum decomposition $\mathfrak{g} = \mathfrak{b} \oplus \mathfrak{s}$ (line 245). -/
theorem isCompl_fiberLie_isostaticLie (N : ℕ) :
    IsCompl (fiberLieSubalgebra N).toSubmodule (isostaticLieSubalgebra N).toSubmodule := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨?_, fun ξ _ ↦ Submodule.mem_sup.mpr ?_⟩
  · rintro ξ ⟨hb, hs⟩; rw [Submodule.mem_bot]
    apply (infinitesimalLinearEquiv N).injective; rw [infinitesimalLinearEquiv_eq, map_zero]
    have hm : infinitesimalToPhase ξ ∈
        (fiberPhaseSubalgebra N).toSubmodule ⊓ (isostaticPhaseSubalgebra N).toSubmodule :=
      ⟨(mem_fiberLieSubalgebra_iff_phase ξ).mp hb,
       (mem_isostaticLieSubalgebra_iff_phase ξ).mp hs⟩
    rwa [(isCompl_fiberPhase_isostaticPhase N).disjoint.eq_bot] at hm
  · let hξ := infinitesimalToPhase ξ
    refine ⟨phaseToInfinitesimal (pullbackConfig (zeroSectionRestrictLM N hξ)),
      (mem_fiberLieSubalgebra_iff_phase _).mpr ?_, phaseToInfinitesimal (isostaticPartLM N hξ).1,
      (mem_isostaticLieSubalgebra_iff_phase _).mpr ?_, (infinitesimalLinearEquiv N).injective ?_⟩
    · rw [infinitesimalToPhase_phaseToInfinitesimal]
      exact pullbackConfig_mem_fiberPhaseSubalgebra _
    · rw [infinitesimalToPhase_phaseToInfinitesimal]; exact (isostaticPartLM N hξ).2
    · simp only [infinitesimalLinearEquiv_eq, map_add, infinitesimalToPhase_phaseToInfinitesimal]
      exact (phase_eq_pullback_add_isostatic hξ).symm

/-! ### Dual Spaces and Coadjoint Action (Section 2, Eqs. 254, 258, 262) -/

/-- Dual subspace $C_{\mathfrak{b}}^*(P) \subset C^*(P)$ annihilating $C_{\mathfrak{s}}(P)$
(Eq. 258). -/
def fiberPhaseDualSubspace (N : ℕ) : Submodule ℝ (Module.Dual ℝ (PhaseSpaceFunc N)) :=
  (isostaticPhaseSubalgebra N).toSubmodule.dualAnnihilator
@[simp] theorem mem_fiberPhaseDualSubspace_iff {N : ℕ} (f : Module.Dual ℝ (PhaseSpaceFunc N)) :
    f ∈ fiberPhaseDualSubspace N ↔ ∀ s ∈ isostaticPhaseSubalgebra N, f s = 0 :=
  Submodule.mem_dualAnnihilator f

/-- Dual subspace $C_{\mathfrak{s}}^*(P) \subset C^*(P)$ annihilating $C_{\mathfrak{b}}(P)$
(Eq. 258). -/
def isostaticPhaseDualSubspace (N : ℕ) : Submodule ℝ (Module.Dual ℝ (PhaseSpaceFunc N)) :=
  (fiberPhaseSubalgebra N).toSubmodule.dualAnnihilator
@[simp] theorem mem_isostaticPhaseDualSubspace_iff {N : ℕ}
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) :
    f ∈ isostaticPhaseDualSubspace N ↔ ∀ b ∈ fiberPhaseSubalgebra N, f b = 0 :=
  Submodule.mem_dualAnnihilator f

/-- Dual subspace $\mathfrak{b}^* \subset \mathfrak{g}^*$ annihilating $\mathfrak{s}$ (Eq. 254). -/
def fiberLieDualSubspace (N : ℕ) :
    Submodule ℝ (Module.Dual ℝ (InfinitesimalContactomorphism N)) :=
  (isostaticLieSubalgebra N).toSubmodule.dualAnnihilator
/-- Dual subspace $\mathfrak{s}^* \subset \mathfrak{g}^*$ annihilating $\mathfrak{b}$ (Eq. 254). -/
def isostaticLieDualSubspace (N : ℕ) :
    Submodule ℝ (Module.Dual ℝ (InfinitesimalContactomorphism N)) :=
  (fiberLieSubalgebra N).toSubmodule.dualAnnihilator

/-- Direct-sum decomposition $C^*(P) = C_{\mathfrak{b}}^*(P) \oplus C_{\mathfrak{s}}^*(P)$. -/
theorem isCompl_phaseDualSubspaces (N : ℕ) :
    IsCompl (fiberPhaseDualSubspace N) (isostaticPhaseDualSubspace N) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨?_, fun f _ ↦ Submodule.mem_sup.mpr
    ⟨f.comp ((pullbackConfigLM N).comp (zeroSectionRestrictLM N)),
      (mem_fiberPhaseDualSubspace_iff _).mpr fun s hs ↦ ?_,
      f.comp ((isostaticPhaseSubalgebra N).subtype.comp (isostaticPartLM N)),
      (mem_isostaticPhaseDualSubspace_iff _).mpr fun b hb ↦ ?_, ?_⟩⟩
  · rintro f ⟨hfb, hfs⟩; rw [Submodule.mem_bot]; ext h
    rw [phase_eq_pullback_add_isostatic h, map_add, (mem_isostaticPhaseDualSubspace_iff f).mp hfs
      _ (pullbackConfig_mem_fiberPhaseSubalgebra _),
      (mem_fiberPhaseDualSubspace_iff f).mp hfb _ (isostaticPartLM N h).2, add_zero]; rfl
  · change f (pullbackConfigLM N (zeroSectionRestrictLM N s)) = 0
    rw [zeroSectionRestrictLM_isostatic ⟨s, hs⟩, map_zero, map_zero]
  · change f (isostaticPartLM N b).1 = 0
    rw [isostaticPartLM_fiber ⟨b, hb⟩, ZeroMemClass.coe_zero, map_zero]
  · ext h; change f (pullbackConfig (zeroSectionRestrictLM N h)) + f (isostaticPartLM N h).1 = f h
    rw [← map_add, ← phase_eq_pullback_add_isostatic h]

/-- Canonical linear equivalence $C^*(P) \simeq_{\mathbb{R}} C^*(Q) \times
C_{\mathfrak{s}}^*(P)$. -/
def phaseDualEquiv (N : ℕ) :
    Module.Dual ℝ (PhaseSpaceFunc N) ≃ₗ[ℝ]
      Module.Dual ℝ (ConfigSpaceFunc N) × Module.Dual ℝ (isostaticPhaseSubalgebra N) where
  toFun f := (f.comp (pullbackConfigLM N), f.comp (isostaticPhaseSubalgebra N).subtype)
  invFun p := p.1.comp (zeroSectionRestrictLM N) + p.2.comp (isostaticPartLM N)
  map_add' _ _ := by ext x <;> simp
  map_smul' _ _ := by ext x <;> simp
  left_inv f := by
    ext h; change f (pullbackConfig (zeroSectionRestrictLM N h)) + f (isostaticPartLM N h).1 = f h
    rw [← map_add, ← phase_eq_pullback_add_isostatic h]
  right_inv p := Prod.ext (LinearMap.ext fun q ↦ by
      change p.1 (zeroSectionRestrictLM N (pullbackConfig q)) +
        p.2 (isostaticPartLM N (pullbackConfig q)) = p.1 q
      rw [isostaticPartLM_pullbackConfig, map_zero, add_zero]; congr 1)
    (LinearMap.ext fun x ↦ by
      change p.1 (zeroSectionRestrictLM N x.1) + p.2 (isostaticPartLM N x.1) = p.2 x
      rw [zeroSectionRestrictLM_isostatic x, map_zero, zero_add]; congr 1; ext z; simp [x.2 z.1])
@[simp] theorem phaseDualEquiv_symm_apply {N : ℕ} (n : Module.Dual ℝ (ConfigSpaceFunc N))
    (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N)) (h : PhaseSpaceFunc N) :
    (phaseDualEquiv N).symm (n, f₀) h =
      n (zeroSectionRestrictLM N h) + f₀ (isostaticPartLM N h) := by rfl

/-- Left coadjoint action $\mathrm{Ad}^*_g = (\mathrm{Ad}_{g^{-1}})^*$ on $\mathfrak{g}^*$. -/
def contactCoadjointLie {N : ℕ} (g : Contactomorphism N) :
    Module.Dual ℝ (InfinitesimalContactomorphism N) →ₗ[ℝ]
      Module.Dual ℝ (InfinitesimalContactomorphism N) := (contactAdjoint g⁻¹).toLinearMap.dualMap
@[simp] theorem contactCoadjointLie_apply {N : ℕ} (g : Contactomorphism N)
    (μ : Module.Dual ℝ (InfinitesimalContactomorphism N)) (ξ : InfinitesimalContactomorphism N) :
    contactCoadjointLie g μ ξ = μ (contactAdjoint g⁻¹ ξ) := by rfl

/-- Left coadjoint action $\mathrm{Ad}^*_g f = \Phi_* f$ on $C^*(P)$ (Eq. 262). -/
def contactCoadjointPhase {N : ℕ} (g : Contactomorphism N) :
    Module.Dual ℝ (PhaseSpaceFunc N) →ₗ[ℝ] Module.Dual ℝ (PhaseSpaceFunc N) :=
  (contactAdjointPhase g⁻¹).toLinearMap.dualMap
private theorem phaseDiffeo_symm_symm' {N : ℕ} (Φ : PhaseDiffeo N) : Φ.symm.symm = Φ :=
  Diffeomorph.ext fun _ ↦ rfl

@[simp] theorem contactCoadjointPhase_apply {N : ℕ} (g : Contactomorphism N)
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) (h : PhaseSpaceFunc N) :
    contactCoadjointPhase g f h = f (h.compDiffeo g.Φ) := by
  rw [contactCoadjointPhase, LinearMap.dualMap_apply, LieHom.coe_toLinearMap,
    contactAdjointPhase_apply, Contactomorphism.inv_Φ]
  congr 1; ext z; rw [pushforwardPhaseFunc_apply, PhaseSpaceFunc.compDiffeo_apply,
    phaseDiffeo_symm_symm']
@[simp] theorem contactCoadjointPhase_one {N : ℕ} (f : Module.Dual ℝ (PhaseSpaceFunc N)) :
    contactCoadjointPhase (1 : Contactomorphism N) f = f := by
  ext h; rw [contactCoadjointPhase_apply]; congr 1
theorem contactCoadjointPhase_mul {N : ℕ} (g₁ g₂ : Contactomorphism N)
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) :
    contactCoadjointPhase (g₁ * g₂) f = contactCoadjointPhase g₁ (contactCoadjointPhase g₂ f) := by
  ext h; simp only [contactCoadjointPhase_apply]; congr 1
theorem contactCoadjointLie_eq_pullback {N : ℕ} (g : Contactomorphism N)
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) :
    (infinitesimalLieEquiv N).toLinearEquiv.toLinearMap.dualMap (contactCoadjointPhase g f) =
      contactCoadjointLie g ((infinitesimalLieEquiv N).toLinearEquiv.toLinearMap.dualMap f) := by
  ext ξ; simp only [LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap,
    LieEquiv.coe_toLinearEquiv, infinitesimalLieEquiv_eq, contactCoadjointPhase_apply,
    contactCoadjointLie_apply, infinitesimalToPhase_contactAdjoint, Contactomorphism.inv_Φ]
  congr 1; ext z; rw [PhaseSpaceFunc.compDiffeo_apply, pushforwardPhaseFunc_apply,
    phaseDiffeo_symm_symm']

/-! ### Section 3: Affine Closure, Degree-2 Non-Closure, and Vanishing-Order Ideals -/

/-- Affine momentum polynomial $h(q, p) = c(q) + \sum_{i=1}^N c^i(q)\,p_i \in C(P)$ (Eq. 271). -/
def affineMomPoly {N : ℕ} (c : ConfigSpaceFunc N) (cVec : Fin N → ConfigSpaceFunc N) :
    PhaseSpaceFunc N :=
  PhaseSpaceFunc.ofContDiff (fun z ↦ c z.1 + ∑ i : Fin N, cVec i z.1 * z.2 i) <|
    (c.smooth.comp contDiff_fst).add <| ContDiff.sum fun i _ ↦ ((cVec i).smooth.comp
      contDiff_fst).mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
      i).contDiff.comp contDiff_snd)
@[simp] theorem affineMomPoly_apply {N : ℕ} (c : ConfigSpaceFunc N)
    (cVec : Fin N → ConfigSpaceFunc N) (z : PhaseSpace N) :
    affineMomPoly c cVec z = c z.1 + ∑ i : Fin N, cVec i z.1 * z.2 i := by rfl

theorem partialQ_affineMomPoly {N : ℕ} (c : ConfigSpaceFunc N) (cVec : Fin N → ConfigSpaceFunc N)
    (z : PhaseSpace N) (j : Fin N) :
    partialQ (affineMomPoly c cVec) z j =
      configGrad c z.1 j + ∑ i : Fin N, configGrad (cVec i) z.1 j * z.2 i := by
  rw [partialQ_eq_fderiv_slice (affineMomPoly c cVec).differentiable z j]
  change fderiv ℝ ((c : ConfigSpace N → ℝ) + fun q ↦ ∑ i : Fin N, cVec i q * z.2 i)
    z.1 (Pi.single j 1) = _
  rw [fderiv_add (c.differentiable z.1)
      (DifferentiableAt.fun_sum fun i _ ↦ ((cVec i).differentiable z.1).mul_const (z.2 i)),
    add_apply, fderiv_fun_sum fun i _ ↦ ((cVec i).differentiable z.1).mul_const (z.2 i),
    sum_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_mul_const ((cVec i).differentiable z.1), smul_apply, smul_eq_mul, mul_comm]; rfl

theorem partialP_affineMomPoly {N : ℕ} (c : ConfigSpaceFunc N) (cVec : Fin N → ConfigSpaceFunc N)
    (z : PhaseSpace N) (j : Fin N) : partialP (affineMomPoly c cVec) z j = cVec j z.1 := by
  rw [partialP_eq_fderiv_slice (affineMomPoly c cVec).differentiable z j]
  let L : ConfigSpace N →L[ℝ] ℝ := ∑ i : Fin N, cVec i z.1 • ContinuousLinearMap.proj i
  rw [show (fun p ↦ (affineMomPoly c cVec) (z.1, p)) = fun p ↦ c z.1 + L p from
    funext fun p ↦ by simp [L, affineMomPoly_apply, mul_comm], fderiv_const_add, L.fderiv]
  simp [L, Pi.single_apply]

/-- Eq. (271): Exact Poisson bracket of two affine momentum polynomials. -/
theorem lie_affineMomPoly {N : ℕ} (c₁ c₂ : ConfigSpaceFunc N)
    (cVec₁ cVec₂ : Fin N → ConfigSpaceFunc N) :
    ⁅affineMomPoly c₁ cVec₁, affineMomPoly c₂ cVec₂⁆ =
      affineMomPoly (ConfigSpaceFunc.ofContDiff (fun q ↦ -(∑ j : Fin N,
          (cVec₁ j q * configGrad c₂ q j - cVec₂ j q * configGrad c₁ q j)))
        ((ContDiff.sum fun j _ ↦ ((cVec₁ j).smooth.mul (c₂.contDiff_configGrad_apply j)).sub
          ((cVec₂ j).smooth.mul (c₁.contDiff_configGrad_apply j))).neg))
        (fun i ↦ ConfigSpaceFunc.ofContDiff (fun q ↦ -(∑ j : Fin N,
          (cVec₁ j q * configGrad (cVec₂ i) q j - cVec₂ j q * configGrad (cVec₁ i) q j)))
        ((ContDiff.sum fun j _ ↦ ((cVec₁ j).smooth.mul
          ((cVec₂ i).contDiff_configGrad_apply j)).sub ((cVec₂ j).smooth.mul
            ((cVec₁ i).contDiff_configGrad_apply j))).neg)) := by
  ext z; rw [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply, pairing_def', pairing_def',
    affineMomPoly_apply]
  simp only [ConfigSpaceFunc.ofContDiff_apply, partialQ_affineMomPoly, partialP_affineMomPoly,
    add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i ↦ configGrad (cVec₁ i) z.1 j * z.2 i * cVec₂ j z.1),
    Finset.sum_comm (f := fun j i ↦ configGrad (cVec₂ i) z.1 j * z.2 i * cVec₁ j z.1),
    add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·)
    (by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Lie subalgebra of affine momentum polynomials (degree `≤ 1` in `p`) inside $C(P)$. -/
def affineMomPolySubalgebra (N : ℕ) : LieSubalgebra ℝ (PhaseSpaceFunc N) where
  carrier := {h | ∃ c cVec, h = affineMomPoly c cVec}
  zero_mem' := ⟨0, fun _ ↦ 0, by ext z; simp⟩
  add_mem' := by rintro _ _ ⟨c₁, cv₁, rfl⟩ ⟨c₂, cv₂, rfl⟩; exact ⟨c₁ + c₂, fun i ↦ cv₁ i + cv₂ i,
    by ext z; simp [affineMomPoly_apply, add_mul, Finset.sum_add_distrib]; ring⟩
  smul_mem' := by rintro a _ ⟨c, cv, rfl⟩; exact ⟨a • c, fun i ↦ a • cv i,
    by ext z; simp [affineMomPoly_apply, smul_eq_mul, Finset.mul_sum, mul_add, mul_assoc]⟩
  lie_mem' := by rintro _ _ ⟨c₁, cv₁, rfl⟩ ⟨c₂, cv₂, rfl⟩; exact ⟨_, _, lie_affineMomPoly _ _ _ _⟩

/-- Predicate that $h(q, p)$ is a polynomial in momentum $p$ of degree at most $m_0$. -/
def IsMomPolyDegLe (N m₀ : ℕ) (h : PhaseSpaceFunc N) : Prop :=
  ∃ P : ConfigSpace N → MvPolynomial (Fin N) ℝ,
    (∀ q : ConfigSpace N, (P q).totalDegree ≤ m₀) ∧
    ∀ q p : ConfigSpace N, h (q, p) = MvPolynomial.eval p (P q)

private def thirdDiff (φ : ℝ → ℝ) : ℝ := φ 3 - 3 * φ 2 + 3 * φ 1 - φ 0

private theorem thirdDiff_eval_mvPoly_deg_le_two {N : ℕ} (i₀ : Fin N)
    (P₀ : MvPolynomial (Fin N) ℝ) (hdeg : P₀.totalDegree ≤ 2) :
    thirdDiff (fun t : ℝ ↦ MvPolynomial.eval (t • Pi.single i₀ (1 : ℝ)) P₀) = 0 := by
  have heval (t : ℝ) : MvPolynomial.eval (t • Pi.single i₀ (1 : ℝ)) P₀ =
      ∑ d ∈ P₀.support, P₀.coeff d * d.prod (fun j k ↦ ((t • Pi.single i₀ (1 : ℝ)) j) ^ k) := by
    conv_lhs => rw [P₀.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ MvPolynomial.eval_monomial
  simp_rw [heval, show ∀ (S : Finset (Fin N →₀ ℕ)) (F : (Fin N →₀ ℕ) → ℝ → ℝ),
      thirdDiff (fun t ↦ ∑ d ∈ S, F d t) = ∑ d ∈ S, thirdDiff (fun t ↦ F d t) from fun S F ↦ by
    simp only [thirdDiff, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  by_cases hsub : d.support ⊆ {i₀}
  · have hprod (t : ℝ) : d.prod (fun k m ↦ ((t • Pi.single i₀ (1 : ℝ)) k) ^ m) = t ^ (d i₀) := by
      rw [Finsupp.prod, Finset.prod_subset hsub fun x _ hx ↦ by
        simp [Finsupp.notMem_support_iff.mp hx], Finset.prod_singleton]; simp
    have hd_le : d i₀ ≤ 2 := by
      by_cases hi : i₀ ∈ d.support
      · have h1 := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi
        have h2 := MvPolynomial.le_totalDegree hd; rw [Finsupp.sum] at h2; omega
      · simp [Finsupp.notMem_support_iff.mp hi]
    simp_rw [hprod, thirdDiff]
    rcases (by omega : d i₀ = 0 ∨ d i₀ = 1 ∨ d i₀ = 2) with h | h | h <;> simp [h] <;> ring
  · obtain ⟨j, hj, hjne⟩ := Finset.not_subset.mp hsub
    have hz (t : ℝ) : d.prod (fun k m ↦ ((t • Pi.single i₀ (1 : ℝ)) k) ^ m) = 0 :=
      Finset.prod_eq_zero hj (by simp [Finset.mem_singleton.not.mp hjne,
        zero_pow (Finsupp.mem_support_iff.mp hj)])
    simp only [thirdDiff, hz]; ring

/-- Line 273: For $N \ge 1$, smooth momentum polynomials of degree $\le 2$ fail to close under
the canonical Poisson bracket. -/
theorem degTwoMomPoly_not_closed {N : ℕ} (hN : 1 ≤ N) :
    ∃ f g : PhaseSpaceFunc N,
      IsMomPolyDegLe N 2 f ∧ IsMomPolyDegLe N 2 g ∧ ¬ IsMomPolyDegLe N 2 ⁅f, g⁆ := by
  let i₀ : Fin N := ⟨0, hN⟩
  let p₀ : ConfigSpace N →L[ℝ] ℝ := ContinuousLinearMap.proj i₀
  let f := PhaseSpaceFunc.ofContDiff (fun z : PhaseSpace N ↦ z.1 i₀ * (z.2 i₀) ^ 2)
    ((p₀.contDiff.comp contDiff_fst).mul (contDiff_p_pow i₀ 2))
  let g := PhaseSpaceFunc.ofContDiff (fun z : PhaseSpace N ↦ (z.2 i₀) ^ 2) (contDiff_p_pow i₀ 2)
  refine ⟨f, g, ⟨fun q ↦ MvPolynomial.C (q i₀) * MvPolynomial.X i₀ ^ 2, fun q ↦
      le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_C,
        MvPolynomial.totalDegree_X_pow]), fun q p ↦ by
      rw [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]; rfl⟩,
    ⟨fun _ ↦ MvPolynomial.X i₀ ^ 2, fun _ ↦ by rw [MvPolynomial.totalDegree_X_pow],
      fun q p ↦ by rw [map_pow, MvPolynomial.eval_X]; rfl⟩, ?_⟩
  rintro ⟨P, hdeg, heval⟩
  have hbr (t : ℝ) : ⁅f, g⁆ (0, t • Pi.single i₀ (1 : ℝ)) = 2 * t ^ 3 := by
    have hqf : partialQ f (0, t • Pi.single i₀ (1 : ℝ)) = Pi.single i₀ (t ^ 2) := by
      ext j; rw [partialQ_eq_fderiv_slice f.differentiable]
      let L : ConfigSpace N →L[ℝ] ℝ := (t ^ 2) • p₀
      rw [show (fun q : ConfigSpace N ↦ f (q, t • Pi.single i₀ (1 : ℝ))) = L from funext fun q ↦
        by change q i₀ * (t • Pi.single i₀ (1 : ℝ)) i₀ ^ 2 = L q; simp [L, p₀, mul_comm],
        L.fderiv]
      simp [L, p₀, Pi.single_apply, eq_comm]
    have hqg : partialQ g (0, t • Pi.single i₀ (1 : ℝ)) = 0 := by
      ext j; rw [partialQ_eq_fderiv_slice g.differentiable, show (fun q : ConfigSpace N ↦
        g (q, t • Pi.single i₀ (1 : ℝ))) = fun _ ↦ t ^ 2 from funext fun _ ↦ by
          change (t • Pi.single i₀ (1 : ℝ)) i₀ ^ 2 = t ^ 2; simp, fderiv_const_apply]; rfl
    have hpg : partialP g (0, t • Pi.single i₀ (1 : ℝ)) = Pi.single i₀ (2 * t) := by
      ext j; have hp := partialP_const_mul_p_pow i₀ j 1 1 (0, t • Pi.single i₀ (1 : ℝ))
      rw [show (fun w : PhaseSpace N ↦ 1 * (w.2 i₀) ^ (1 + 1)) = g from
        funext fun _ ↦ one_mul _] at hp
      rw [hp]; split_ifs with hj
      · subst hj; simp only [Nat.cast_one, one_mul, pow_one, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, mul_one]; ring
      · rw [Pi.single_eq_of_ne hj]
    rw [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply, hqf, hqg, hpg,
      pairing_zero_left, sub_zero, pairing_single_left, Pi.single_eq_same]; ring
  have htd := thirdDiff_eval_mvPoly_deg_le_two i₀ (P 0) (hdeg 0)
  rw [show (fun t : ℝ ↦ MvPolynomial.eval (t • Pi.single i₀ (1 : ℝ)) (P 0)) =
    fun t ↦ 2 * t ^ 3 from funext fun t ↦ (heval 0 _).symm.trans (hbr t), thirdDiff] at htd
  norm_num at htd

/-- Vanishing on the zero section $Z = \{p = 0\}$ with all $p$-partials up to order $\ell$. -/
def VanishesOrderP {N : ℕ} : ℕ → (PhaseSpace N → ℝ) → Prop
  | 0, f => ∀ q : ConfigSpace N, f (q, 0) = 0
  | ℓ + 1, f => (∀ q : ConfigSpace N, f (q, 0) = 0) ∧
      ∀ i : Fin N, VanishesOrderP ℓ (fun z ↦ partialP f z i)

theorem vanishesOrderP_zero_fn {N : ℕ} : ∀ ℓ : ℕ, VanishesOrderP ℓ (0 : PhaseSpace N → ℝ)
  | 0 => fun _ ↦ rfl
  | ℓ + 1 => ⟨fun _ ↦ rfl, fun i ↦ by
      rw [show (fun z : PhaseSpace N ↦ partialP (0 : PhaseSpace N → ℝ) z i) = 0 by ext z; simp]
      exact vanishesOrderP_zero_fn ℓ⟩

theorem vanishesOrderP_antitone {N : ℕ} :
    ∀ {m ℓ : ℕ} {f : PhaseSpace N → ℝ}, m ≤ ℓ → VanishesOrderP ℓ f → VanishesOrderP m f
  | 0, 0, _, _, hf => hf
  | 0, _ + 1, _, _, hf => hf.1
  | _ + 1, 0, _, _, _ => by omega
  | _ + 1, _ + 1, _, hm, hf => ⟨hf.1, fun i ↦ vanishesOrderP_antitone (by omega) (hf.2 i)⟩

theorem vanishesOrderP_add {N : ℕ} :
    ∀ (ℓ : ℕ) {f g : PhaseSpace N → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      VanishesOrderP ℓ f → VanishesOrderP ℓ g → VanishesOrderP ℓ (fun z ↦ f z + g z)
  | 0, _, _, _, _, hf, hg => fun q ↦ by simp [hf q, hg q]
  | ℓ + 1, f, g, hf_s, hg_s, hf, hg => ⟨fun q ↦ by simp [hf.1 q, hg.1 q], fun i ↦ by
      rw [show (fun z : PhaseSpace N ↦ partialP (fun w ↦ f w + g w) z i) =
          fun z ↦ partialP f z i + partialP g z i from funext fun z ↦ congrFun
        (partialP_add (PhaseSpaceFunc.ofContDiff f hf_s) (PhaseSpaceFunc.ofContDiff g hg_s) z) i]
      exact vanishesOrderP_add ℓ (contDiff_fderiv_const hf_s _) (contDiff_fderiv_const hg_s _)
        (hf.2 i) (hg.2 i)⟩

theorem vanishesOrderP_smul {N : ℕ} :
    ∀ (ℓ : ℕ) (c : ℝ) {f : PhaseSpace N → ℝ},
      ContDiff ℝ ∞ f → VanishesOrderP ℓ f → VanishesOrderP ℓ (fun z ↦ c * f z)
  | 0, _, _, _, hf => fun q ↦ by simp [hf q]
  | ℓ + 1, c, f, hf_s, hf => ⟨fun q ↦ by simp [hf.1 q], fun i ↦ by
      rw [show (fun z : PhaseSpace N ↦ partialP (fun w ↦ c * f w) z i) =
          fun z ↦ c * partialP f z i from funext fun z ↦ congrFun
        (partialP_smul c (PhaseSpaceFunc.ofContDiff f hf_s) z) i]
      exact vanishesOrderP_smul ℓ c (contDiff_fderiv_const hf_s _) (hf.2 i)⟩

private theorem partialP_mul_fn {N : ℕ} {f g : PhaseSpace N → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin N) :
    (fun z : PhaseSpace N ↦ partialP (fun w ↦ f w * g w) z i) =
      fun z ↦ partialP f z i * g z + f z * partialP g z i := funext fun z ↦ by
  change fderiv ℝ (f * g) z (0, Pi.single i 1) = _
  rw [fderiv_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  change f z * partialP g z i + g z * partialP f z i = _; ring

theorem vanishesOrderP_mul_right {N : ℕ} :
    ∀ (ℓ : ℕ) {u g : PhaseSpace N → ℝ}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ g →
      VanishesOrderP ℓ g → VanishesOrderP ℓ (fun z ↦ u z * g z)
  | 0, _, _, _, _, hg => fun q ↦ by simp [hg q]
  | ℓ + 1, u, g, hu_s, hg_s, hg => ⟨fun q ↦ by simp [hg.1 q], fun i ↦ by
      rw [partialP_mul_fn hu_s hg_s i]
      exact vanishesOrderP_add ℓ ((contDiff_fderiv_const hu_s _).mul hg_s)
        (hu_s.mul (contDiff_fderiv_const hg_s _)) (vanishesOrderP_mul_right ℓ
          (contDiff_fderiv_const hu_s _) hg_s (vanishesOrderP_antitone (Nat.le_succ ℓ) hg))
        (vanishesOrderP_mul_right ℓ hu_s (contDiff_fderiv_const hg_s _) (hg.2 i))⟩

private theorem vanishesOrderP_mul_vanish_left {N : ℕ} :
    ∀ (m : ℕ) {f g : PhaseSpace N → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ q : ConfigSpace N, f (q, 0) = 0) → VanishesOrderP m g →
      VanishesOrderP (m + 1) (fun z ↦ f z * g z)
  | 0, f, g, hf_s, hg_s, hf, hg => ⟨fun q ↦ by simp [hf q], fun i q ↦ by
      change fderiv ℝ (f * g) (q, 0) (0, Pi.single i 1) = 0
      rw [fderiv_mul (hf_s.differentiable (by simp) _) (hg_s.differentiable (by simp) _)]
      simp [hf q, hg q]⟩
  | m + 1, f, g, hf_s, hg_s, hf, hg => ⟨fun q ↦ by simp [hf q], fun i ↦ by
      rw [partialP_mul_fn hf_s hg_s i]
      exact vanishesOrderP_add (m + 1) ((contDiff_fderiv_const hf_s _).mul hg_s)
        (hf_s.mul (contDiff_fderiv_const hg_s _)) (vanishesOrderP_mul_right (m + 1)
          (contDiff_fderiv_const hf_s _) hg_s hg)
        (vanishesOrderP_mul_vanish_left m hf_s (contDiff_fderiv_const hg_s _) hf (hg.2 i))⟩

theorem vanishesOrderP_partialQ {N : ℕ} :
    ∀ (ℓ : ℕ) {f : PhaseSpace N → ℝ}, ContDiff ℝ ∞ f → VanishesOrderP ℓ f →
      ∀ j : Fin N, VanishesOrderP ℓ (fun z ↦ partialQ f z j)
  | 0, f, hf_s, hf, j => fun q ↦
      congrFun (partialQ_zeroSection_of_vanish (s := PhaseSpaceFunc.ofContDiff f hf_s) hf q) j
  | ℓ + 1, f, hf_s, hf, j => ⟨fun q ↦ congrFun (partialQ_zeroSection_of_vanish
      (s := PhaseSpaceFunc.ofContDiff f hf_s) hf.1 q) j, fun i ↦ by
      rw [show (fun z : PhaseSpace N ↦ partialP (fun w ↦ partialQ f w j) z i) = fun z ↦
          partialQ (fun w ↦ partialP f w i) z j from funext fun z ↦
        fderiv_fderiv_comm hf_s z (Pi.single j 1, 0) (0, Pi.single i 1)]
      exact vanishesOrderP_partialQ ℓ (contDiff_fderiv_const hf_s _) (hf.2 i) j⟩

private theorem vanishesOrderP_finset_sum {N ι : ℕ} (ℓ : ℕ) (S : Finset (Fin ι))
    {F : Fin ι → PhaseSpace N → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hV : ∀ i, VanishesOrderP ℓ (F i)) : VanishesOrderP ℓ (fun z ↦ ∑ i ∈ S, F i z) := by
  induction S using Finset.induction_on with
  | empty => exact vanishesOrderP_zero_fn ℓ
  | @insert i T hi ih =>
      rw [show (fun z : PhaseSpace N ↦ ∑ j ∈ insert i T, F j z) =
        fun z ↦ F i z + ∑ j ∈ T, F j z from funext fun z ↦ Finset.sum_insert hi]
      exact vanishesOrderP_add ℓ (hF i) (ContDiff.sum fun j _ ↦ hF j) (hV i) ih

/-- Vanishing-order Lie ideal $\mathcal{I}_\ell \triangleleft C_{\mathfrak{s}}(P)$ (lines 291, 490).
-/
def vanishingOrderIdealIso (N ℓ : ℕ) : LieIdeal ℝ (isostaticPhaseSubalgebra N) where
  carrier := {r | VanishesOrderP ℓ r.1}
  zero_mem' := vanishesOrderP_zero_fn ℓ
  add_mem' {r₁ r₂} h₁ h₂ := vanishesOrderP_add ℓ r₁.1.smooth r₂.1.smooth h₁ h₂
  smul_mem' c {r} hr := vanishesOrderP_smul ℓ c r.1.smooth hr
  lie_mem := by
    rintro s r hr; change VanishesOrderP ℓ (canonicalPoissonBracket s.1 r.1)
    rw [show (canonicalPoissonBracket s.1 r.1 : PhaseSpace N → ℝ) = fun z ↦
        (∑ i : Fin N, partialQ s.1 z i * partialP r.1 z i) +
          (-1) * (∑ i : Fin N, partialP s.1 z i * partialQ r.1 z i) from funext fun z ↦ by
      rw [canonicalPoissonBracket_apply, pairing_def', pairing_def',
        Finset.sum_congr rfl fun i _ ↦ mul_comm (partialQ r.1 z i) _]; ring]
    have hsQ := s.1.contDiff_partialQ_apply; have hsP := s.1.contDiff_partialP_apply
    have hrQ := r.1.contDiff_partialQ_apply; have hrP := r.1.contDiff_partialP_apply
    refine vanishesOrderP_add ℓ (ContDiff.sum fun i _ ↦ (hsQ i).mul (hrP i))
      (contDiff_const.mul (ContDiff.sum fun i _ ↦ (hsP i).mul (hrQ i)))
      (vanishesOrderP_finset_sum ℓ Finset.univ (fun i ↦ (hsQ i).mul (hrP i)) fun i ↦ ?_)
      (vanishesOrderP_smul ℓ (-1) (ContDiff.sum fun i _ ↦ (hsP i).mul (hrQ i))
        (vanishesOrderP_finset_sum ℓ Finset.univ (fun i ↦ (hsP i).mul (hrQ i)) fun i ↦
          vanishesOrderP_mul_right ℓ (hsP i) (hrQ i) (vanishesOrderP_partialQ ℓ r.1.smooth hr i)))
    cases ℓ with
    | zero =>
      rw [show (fun z ↦ partialQ s.1 z i * partialP r.1 z i) =
        fun z ↦ partialP r.1 z i * partialQ s.1 z i from funext fun z ↦ mul_comm _ _]
      exact vanishesOrderP_mul_right 0 (hrP i) (hsQ i) (vanishesOrderP_partialQ 0 s.1.smooth s.2 i)
    | succ m =>
      exact vanishesOrderP_mul_vanish_left m (hsQ i) (hrP i)
        (vanishesOrderP_partialQ 0 s.1.smooth s.2 i) (hr.2 i)
@[simp] theorem mem_vanishingOrderIdealIso_iff {N ℓ : ℕ} (r : isostaticPhaseSubalgebra N) :
    r ∈ vanishingOrderIdealIso N ℓ ↔ VanishesOrderP ℓ r.1 := by rfl

/-- Subspace of $C(P)$ corresponding to $\mathcal{I}_\ell$. -/
def vanishingOrderSubspaceIso (N ℓ : ℕ) : Submodule ℝ (PhaseSpaceFunc N) where
  carrier := {r | VanishesOrderP ℓ r}
  zero_mem' := vanishesOrderP_zero_fn ℓ
  add_mem' {r₁ r₂} h₁ h₂ := vanishesOrderP_add ℓ r₁.smooth r₂.smooth h₁ h₂
  smul_mem' c {r} hr := vanishesOrderP_smul ℓ c r.smooth hr
@[simp] theorem mem_vanishingOrderSubspaceIso_iff {N ℓ : ℕ} (r : PhaseSpaceFunc N) :
    r ∈ vanishingOrderSubspaceIso N ℓ ↔ VanishesOrderP ℓ r := by rfl

private theorem vanishesOrderP_p_pow {N : ℕ} (i₀ : Fin N) :
    ∀ (ℓ m : ℕ), ℓ < m → VanishesOrderP ℓ (fun z : PhaseSpace N ↦ (z.2 i₀) ^ m)
  | 0, _, hm => fun _ ↦ by simp [zero_pow hm.ne']
  | ℓ + 1, m + 1, hm => ⟨fun _ ↦ by simp, fun i ↦ by
      rw [show (fun z : PhaseSpace N ↦ partialP (fun w ↦ (w.2 i₀) ^ (m + 1)) z i) =
          fun z ↦ if i = i₀ then (m + 1 : ℝ) * (z.2 i₀) ^ m else 0 from funext fun z ↦ by
        simpa using partialP_const_mul_p_pow i₀ i 1 m z]
      split_ifs
      · exact vanishesOrderP_smul ℓ _ (contDiff_p_pow i₀ m) (vanishesOrderP_p_pow i₀ ℓ m (by omega))
      · exact vanishesOrderP_zero_fn ℓ⟩
  | _ + 1, 0, _ => by omega

private theorem not_vanishesOrderP_const_mul_p_pow {N : ℕ} (i₀ : Fin N) :
    ∀ (m : ℕ) (c : ℝ), c ≠ 0 → ¬ VanishesOrderP m (fun z : PhaseSpace N ↦ c * (z.2 i₀) ^ m)
  | 0, c, hc, h => by have h0 := h 0; simp [hc] at h0
  | m + 1, c, hc, h => by
      have hi := h.2 i₀
      rw [show (fun z : PhaseSpace N ↦ partialP (fun w ↦ c * (w.2 i₀) ^ (m + 1)) z i₀) =
          fun z ↦ (c * (m + 1 : ℝ)) * (z.2 i₀) ^ m from funext fun z ↦ by
        simpa using partialP_const_mul_p_pow i₀ i₀ c m z] at hi
      exact not_vanishesOrderP_const_mul_p_pow i₀ m _ (mul_ne_zero hc (by positivity)) hi

/-- Lines 275 & 291: $\mathcal{I}_\ell$ is an ideal in $C_{\mathfrak{s}}(P)$, NOT in $C(P)$. -/
theorem vanishingOrderIdeal_not_ideal_in_phase {N : ℕ} (hN : 1 ≤ N) (ℓ : ℕ) :
    ∃ r h : PhaseSpaceFunc N,
      r ∈ vanishingOrderSubspaceIso N ℓ ∧ ⁅r, h⁆ ∉ vanishingOrderSubspaceIso N ℓ := by
  let i₀ : Fin N := ⟨0, hN⟩
  let r := PhaseSpaceFunc.ofContDiff (fun z : PhaseSpace N ↦ (z.2 i₀) ^ (ℓ + 1))
    (contDiff_p_pow i₀ (ℓ + 1))
  let h := pullbackConfig (ConfigSpaceFunc.ofContDiff (fun q : ConfigSpace N ↦ q i₀)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i₀).contDiff)
  refine ⟨r, h, vanishesOrderP_p_pow i₀ ℓ (ℓ + 1) (Nat.lt_succ_self ℓ), fun hmem ↦ ?_⟩
  have hbr : ((⁅r, h⁆ : PhaseSpaceFunc N) : PhaseSpace N → ℝ) =
      fun z ↦ (-((ℓ + 1 : ℕ) : ℝ)) * (z.2 i₀) ^ ℓ := funext fun z ↦ by
    have hqr : partialQ r z = 0 := by
      ext j; rw [partialQ_eq_fderiv_slice r.differentiable]; simp [r]
    have hqh : partialQ h z = Pi.single i₀ 1 := by
      ext j; rw [partialQ_eq_fderiv_slice h.differentiable, show (fun q : ConfigSpace N ↦
        h (q, z.2)) = (ContinuousLinearMap.proj i₀ : ConfigSpace N →L[ℝ] ℝ) from rfl,
        ContinuousLinearMap.fderiv]; simp [Pi.single_apply, eq_comm]
    have hpr : partialP r z i₀ = ((ℓ + 1 : ℕ) : ℝ) * (z.2 i₀) ^ ℓ := by
      rw [show (r : PhaseSpace N → ℝ) = fun w ↦ 1 * (w.2 i₀) ^ (ℓ + 1) from
        funext fun _ ↦ (one_mul _).symm, partialP_const_mul_p_pow]; simp
    rw [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply, hqr, partialP_pullbackConfig _ z,
      hqh, pairing_zero_left, zero_sub, pairing_single_left, one_mul, hpr]; ring
  rw [mem_vanishingOrderSubspaceIso_iff] at hmem
  exact not_vanishesOrderP_const_mul_p_pow i₀ ℓ (-((ℓ + 1 : ℕ) : ℝ))
    (neg_ne_zero.mpr (by positivity)) (by rwa [← hbr])

/-! ### Scovel–Weinstein Map $\Gamma$ and Poisson Map Identity (Eqs. 281, 285, 486) -/

/-- The Scovel–Weinstein domain $C(Q) \times C^*(Q) \times C_{\mathfrak{s}}^*(P)$. -/
abbrev SWPhaseSpaceDual (N : ℕ) :=
  ConfigSpaceFunc N × Module.Dual ℝ (ConfigSpaceFunc N) × Module.Dual ℝ (isostaticPhaseSubalgebra N)

/-- The Scovel–Weinstein map $\Gamma(b, b^*, s^*) = \mathrm{Ad}^*_b(b^* + s^*)$ (Eq. 281). -/
def scovelWeinsteinPhaseMap (N : ℕ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N))
    (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N)) : Module.Dual ℝ (PhaseSpaceFunc N) :=
  contactCoadjointPhase (fiberTranslation ψ) ((phaseDualEquiv N).symm (n, f₀))

/-- Eq. (486): $\langle \Gamma(\psi, n, \tilde{f}_0), h \rangle =
\langle n, h(\cdot, -\delta\psi/\delta q) \rangle + \langle \tilde{f}_0, \tau_\psi^* h -
\pi^*\tau_\psi^* h|_Z \rangle$. -/
theorem scovelWeinsteinPhaseMap_apply {N : ℕ} (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N))
    (h : PhaseSpaceFunc N) : scovelWeinsteinPhaseMap N ψ n f₀ h =
      n (zeroSectionRestrictLM N (h.compDiffeo (tauShift ψ))) +
        f₀ (isostaticPartLM N (h.compDiffeo (tauShift ψ))) := by
  rw [scovelWeinsteinPhaseMap, contactCoadjointPhase_apply, phaseDualEquiv_symm_apply,
    fiberTranslation_Φ]

/-- Pullback $\Gamma^* F$ of $F : C^*(P) \to \mathbb{R}$ along $\Gamma$. -/
abbrev swPullback {N : ℕ} (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ) (x : SWPhaseSpaceDual N) :
    ℝ := F (scovelWeinsteinPhaseMap N x.1 x.2.1 x.2.2)

/-- Canonical Poisson bracket on $T^*B \simeq C(Q) \times C^*(Q)$. -/
def fiberCanonicalBracket {N : ℕ} (dψ₁ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn₁ : ConfigSpaceFunc N) (dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn₂ : ConfigSpaceFunc N) : ℝ := dψ₁ dn₂ - dψ₂ dn₁
@[simp] theorem fiberCanonicalBracket_apply {N : ℕ} (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn₁ dn₂ : ConfigSpaceFunc N) :
    fiberCanonicalBracket dψ₁ dn₁ dψ₂ dn₂ = dψ₁ dn₂ - dψ₂ dn₁ := by rfl

/-- Lie–Poisson bracket on $C_{\mathfrak{s}}^*(P)$. -/
def isostaticLiePoissonBracket {N : ℕ} (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N))
    (ds₁ ds₂ : isostaticPhaseSubalgebra N) : ℝ := f₀ ⁅ds₁, ds₂⁆
@[simp] theorem isostaticLiePoissonBracket_apply {N : ℕ}
    (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N)) (ds₁ ds₂ : isostaticPhaseSubalgebra N) :
    isostaticLiePoissonBracket f₀ ds₁ ds₂ = f₀ ⁅ds₁, ds₂⁆ := by rfl

/-- Lie–Poisson bracket on $C^*(P)$. -/
def phaseLiePoissonBracket {N : ℕ} (f : Module.Dual ℝ (PhaseSpaceFunc N))
    (dh₁ dh₂ : PhaseSpaceFunc N) : ℝ := f ⁅dh₁, dh₂⁆
@[simp] theorem phaseLiePoissonBracket_apply {N : ℕ} (f : Module.Dual ℝ (PhaseSpaceFunc N))
    (dh₁ dh₂ : PhaseSpaceFunc N) : phaseLiePoissonBracket f dh₁ dh₂ = f ⁅dh₁, dh₂⁆ := by rfl

/-- Variational derivative $\delta(\Gamma^* F)/\delta n$ when $\delta F/\delta f = h$. -/
def swDerivN {N : ℕ} (ψ : ConfigSpaceFunc N) (h : PhaseSpaceFunc N) : ConfigSpaceFunc N :=
  zeroSectionRestrictLM N (h.compDiffeo (tauShift ψ))
theorem swDerivN_def {N : ℕ} (ψ : ConfigSpaceFunc N) (h : PhaseSpaceFunc N) :
    swDerivN ψ h = zeroSectionRestrictLM N (h.compDiffeo (tauShift ψ)) := by rfl
@[simp] theorem swDerivN_apply {N : ℕ} (ψ : ConfigSpaceFunc N) (h : PhaseSpaceFunc N)
    (q : ConfigSpace N) : swDerivN ψ h q = h (q, -configGrad ψ q) := by
  simp [swDerivN_def, tauShift_apply]
/-- Variational derivative $\delta(\Gamma^* F)/\delta \tilde{f}_0$ when $\delta F/\delta f = h$. -/
def swDerivS {N : ℕ} (ψ : ConfigSpaceFunc N) (h : PhaseSpaceFunc N) :
    isostaticPhaseSubalgebra N := isostaticPartLM N (h.compDiffeo (tauShift ψ))
theorem swDerivS_def {N : ℕ} (ψ : ConfigSpaceFunc N) (h : PhaseSpaceFunc N) :
    swDerivS ψ h = isostaticPartLM N (h.compDiffeo (tauShift ψ)) := by rfl
@[simp] theorem swDerivS_coe_apply {N : ℕ} (ψ : ConfigSpaceFunc N) (h : PhaseSpaceFunc N)
    (z : PhaseSpace N) :
    (swDerivS ψ h : PhaseSpaceFunc N) z =
      h (z.1, z.2 - configGrad ψ z.1) - h (z.1, -configGrad ψ z.1) := by
  simp [swDerivS_def, tauShift_apply]
/-- Variational derivative $\delta(\Gamma^* F)/\delta \psi$ when $\delta F/\delta f = h$. -/
def swDerivPsi {N : ℕ} (ψ : ConfigSpaceFunc N) (n : Module.Dual ℝ (ConfigSpaceFunc N))
    (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N)) (h : PhaseSpaceFunc N) :
    Module.Dual ℝ (ConfigSpaceFunc N) where
  toFun δψ := scovelWeinsteinPhaseMap N ψ n f₀ ⁅h, pullbackConfig δψ⁆
  map_add' _ _ := by rw [show pullbackConfig (_ + _) = pullbackConfig _ + pullbackConfig _ by
    ext z; rfl, lie_add, map_add]
  map_smul' c _ := by rw [show pullbackConfig (c • _) = c • pullbackConfig _ by
    ext z; rfl, lie_smul, map_smul, RingHom.id_apply]
@[simp] theorem swDerivPsi_apply {N : ℕ} (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N))
    (h : PhaseSpaceFunc N) (δψ : ConfigSpaceFunc N) :
    swDerivPsi ψ n f₀ h δψ = scovelWeinsteinPhaseMap N ψ n f₀ ⁅h, pullbackConfig δψ⁆ := by rfl

/-- Unconditional algebraic Scovel–Weinstein Poisson map identity (Eq. 285). -/
theorem scovelWeinstein_poisson_bracket_eq {N : ℕ} (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N))
    (h k : PhaseSpaceFunc N) :
    fiberCanonicalBracket (swDerivPsi ψ n f₀ h) (swDerivN ψ h)
        (swDerivPsi ψ n f₀ k) (swDerivN ψ k) +
      isostaticLiePoissonBracket f₀ (swDerivS ψ h) (swDerivS ψ k) =
      phaseLiePoissonBracket (scovelWeinsteinPhaseMap N ψ n f₀) h k := by
  let hψ := h.compDiffeo (tauShift ψ); let kψ := k.compDiffeo (tauShift ψ)
  let hb := pullbackConfig (swDerivN ψ h); let kb := pullbackConfig (swDerivN ψ k)
  let hs := (swDerivS ψ h : PhaseSpaceFunc N); let ks := (swDerivS ψ k : PhaseSpaceFunc N)
  have hh_dec : hψ = hb + hs := phase_eq_pullback_add_isostatic hψ
  have hk_dec : kψ = kb + ks := phase_eq_pullback_add_isostatic kψ
  have hcomp_tau (u : PhaseSpaceFunc N) (σ : ConfigSpaceFunc N) :
      ⁅u, pullbackConfig σ⁆.compDiffeo (tauShift ψ) =
        ⁅u.compDiffeo (tauShift ψ), pullbackConfig σ⁆ := by
    have hlie := compDiffeo_lie_of_contactomorphism (fiberTranslation ψ) u (pullbackConfig σ)
    rw [fiberTranslation_Φ] at hlie
    rwa [show (pullbackConfig σ).compDiffeo (tauShift ψ) = pullbackConfig σ by ext z; rfl] at hlie
  have hbb : ⁅hb, kb⁆ = 0 := by
    ext z; simp [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply, hb, kb]
  have hsw1 : swDerivPsi ψ n f₀ h (swDerivN ψ k) = (phaseDualEquiv N).symm (n, f₀) ⁅hs, kb⁆ := by
    rw [swDerivPsi_apply, scovelWeinsteinPhaseMap, contactCoadjointPhase_apply, fiberTranslation_Φ,
      hcomp_tau h (swDerivN ψ k)]
    change (phaseDualEquiv N).symm (n, f₀) ⁅hψ, kb⁆ = _; rw [hh_dec, add_lie, hbb, zero_add]
  have hsw2 : -(swDerivPsi ψ n f₀ k (swDerivN ψ h)) =
      (phaseDualEquiv N).symm (n, f₀) ⁅hb, ks⁆ := by
    rw [swDerivPsi_apply, scovelWeinsteinPhaseMap, contactCoadjointPhase_apply, fiberTranslation_Φ,
      hcomp_tau k (swDerivN ψ h)]
    change -((phaseDualEquiv N).symm (n, f₀) ⁅kψ, hb⁆) = _
    rw [hk_dec, add_lie, show ⁅kb, hb⁆ = 0 from by rw [← lie_skew kb hb, hbb, neg_zero],
      zero_add, ← lie_skew hb ks, map_neg]
  have hsw3 : isostaticLiePoissonBracket f₀ (swDerivS ψ h) (swDerivS ψ k) =
      (phaseDualEquiv N).symm (n, f₀) ⁅hs, ks⁆ := by
    rw [isostaticLiePoissonBracket_apply, phaseDualEquiv_symm_apply, show zeroSectionRestrictLM N
      ⁅hs, ks⁆ = 0 from zeroSectionRestrictLM_isostatic ⁅swDerivS ψ h, swDerivS ψ k⁆, map_zero,
      zero_add]; congr 1; ext z; rw [isostaticPartLM_apply_val]
    exact (sub_eq_self.mpr ((⁅swDerivS ψ h, swDerivS ψ k⁆).2 z.1)).symm
  rw [fiberCanonicalBracket_apply, sub_eq_add_neg, hsw1, hsw2, hsw3, ← map_add, ← map_add,
    phaseLiePoissonBracket_apply, scovelWeinsteinPhaseMap, contactCoadjointPhase_apply,
    fiberTranslation_Φ]
  have hlie := compDiffeo_lie_of_contactomorphism (fiberTranslation ψ) h k
  rw [fiberTranslation_Φ] at hlie; congr 1; symm; rw [hlie]
  change ⁅hψ, kψ⁆ = _; rw [hh_dec, hk_dec, add_lie, lie_add, lie_add, hbb, zero_add]; abel

private theorem hasDerivAt_comp_tauShift_at {N : ℕ} (ψ δψ : ConfigSpaceFunc N)
    (u : PhaseSpaceFunc N) (z : PhaseSpace N) (ε : ℝ) :
    HasDerivAt (fun t : ℝ ↦ u.compDiffeo (tauShift (ψ + t • δψ)) z)
      (⁅u, pullbackConfig δψ⁆.compDiffeo (tauShift (ψ + ε • δψ)) z) ε := by
  let γ : ℝ → PhaseSpace N := fun t ↦ (z.1, z.2 - configGrad ψ z.1 - t • configGrad δψ z.1)
  have hsum (t : ℝ) : γ t = tauShift (ψ + t • δψ) z := by
    simp only [γ, tauShift_apply]
    have h1 : ((ψ + t • δψ : ConfigSpaceFunc N) : ConfigSpace N → ℝ) =
        (ψ : ConfigSpace N → ℝ) + ((t • δψ : ConfigSpaceFunc N) : ConfigSpace N → ℝ) := rfl
    have h2 : ((t • δψ : ConfigSpaceFunc N) : ConfigSpace N → ℝ) =
        t • (δψ : ConfigSpace N → ℝ) := rfl
    rw [h1, configGrad_add, h2, configGrad_smul, sub_sub]
  have hγ : HasDerivAt γ (0, -configGrad δψ z.1) ε := (hasDerivAt_const ε z.1).prodMk
    (by simpa using ((hasDerivAt_id ε).smul_const (configGrad δψ z.1)).const_sub _)
  rw [show (fun t : ℝ ↦ u.compDiffeo (tauShift (ψ + t • δψ)) z) = fun t ↦ u (γ t) from
    funext fun t ↦ by rw [PhaseSpaceFunc.compDiffeo_apply, hsum t]]
  refine ((u.differentiable (γ ε)).hasFDerivAt.comp_hasDerivAt ε hγ).congr_deriv ?_
  rw [fderiv_phase_eq_pairing, pairing_zero_right, zero_add, pairing_neg_left, hsum ε,
    PhaseSpaceFunc.compDiffeo_apply, PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply,
    partialP_pullbackConfig, partialQ_pullbackConfig, pairing_zero_right, zero_sub,
    tauShift_apply, pairing_comm]

/-- Pointwise differentiation of $\tau_{\psi + \varepsilon\,\delta\psi}^* u$. -/
theorem hasDerivAt_comp_tauShift_perturbation {N : ℕ} (ψ δψ : ConfigSpaceFunc N)
    (u : PhaseSpaceFunc N) (z : PhaseSpace N) :
    HasDerivAt (fun ε : ℝ ↦ u.compDiffeo (tauShift (ψ + ε • δψ)) z)
      (⁅u, pullbackConfig δψ⁆.compDiffeo (tauShift ψ) z) 0 := by
  simpa using hasDerivAt_comp_tauShift_at ψ δψ u z 0

/-- Dirac point-evaluation functional on $C(Q)$. -/
def diracConfigDual {N : ℕ} (q₀ : ConfigSpace N) : Module.Dual ℝ (ConfigSpaceFunc N) where
  toFun σ := σ q₀; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem diracConfigDual_apply {N : ℕ} (q₀ : ConfigSpace N) (σ : ConfigSpaceFunc N) :
    diracConfigDual q₀ σ = σ q₀ := by rfl
/-- Dirac point-evaluation functional on $C_{\mathfrak{s}}(P)$. -/
def diracIsostaticDual {N : ℕ} (z₀ : PhaseSpace N) :
    Module.Dual ℝ (isostaticPhaseSubalgebra N) where
  toFun s := s.1 z₀; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem diracIsostaticDual_apply {N : ℕ} (z₀ : PhaseSpace N)
    (s : isostaticPhaseSubalgebra N) : diracIsostaticDual z₀ s = s.1 z₀ := by rfl

/-- Regularity predicate ensuring $(n, \tilde{f}_0)$ commutes with $\psi$-variation of $\Gamma$. -/
def HasTauShiftDeriv (N : ℕ) (ψ : ConfigSpaceFunc N) (n : Module.Dual ℝ (ConfigSpaceFunc N))
    (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N)) : Prop :=
  ∀ (δψ : ConfigSpaceFunc N) (u : PhaseSpaceFunc N),
    HasDerivAt (fun ε : ℝ ↦ scovelWeinsteinPhaseMap N (ψ + ε • δψ) n f₀ u)
      (swDerivPsi ψ n f₀ u δψ) 0

theorem hasTauShiftDeriv_iff (N : ℕ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N)) :
    HasTauShiftDeriv N ψ n f₀ ↔
      ∀ (δψ : ConfigSpaceFunc N) (u : PhaseSpaceFunc N),
        HasDerivAt (fun ε : ℝ ↦ scovelWeinsteinPhaseMap N (ψ + ε • δψ) n f₀ u)
          (swDerivPsi ψ n f₀ u δψ) 0 := Iff.rfl

theorem hasDerivAt_swMap_dirac {N : ℕ} (ψ : ConfigSpaceFunc N)
    (q₀ : ConfigSpace N) (z₀ : PhaseSpace N) :
    HasTauShiftDeriv N ψ (diracConfigDual q₀) (diracIsostaticDual z₀) := fun δψ u ↦ by
  simp_rw [scovelWeinsteinPhaseMap_apply, swDerivPsi_apply, scovelWeinsteinPhaseMap_apply]
  exact (hasDerivAt_comp_tauShift_perturbation ψ δψ u (q₀, 0)).add
    ((hasDerivAt_comp_tauShift_perturbation ψ δψ u z₀).sub
      (hasDerivAt_comp_tauShift_perturbation ψ δψ u (z₀.1, 0)))

/-- $L^2$-integral linear functional on $C(Q)$. -/
def integralConfigDual {N : ℕ} (ρ : ConfigSpace N → ℝ)
    (hρ : ∀ σ : ConfigSpaceFunc N, Integrable (fun q ↦ ρ q * σ q)) :
    Module.Dual ℝ (ConfigSpaceFunc N) where
  toFun σ := ∫ q : ConfigSpace N, ρ q * σ q
  map_add' σ₁ σ₂ := by simpa [mul_add] using integral_add (hρ σ₁) (hρ σ₂)
  map_smul' c σ := by rw [show (fun q ↦ ρ q * (c • σ) q) = fun q ↦ c * (ρ q * σ q) from
    funext fun q ↦ mul_left_comm _ _ _, RingHom.id_apply, integral_const_mul, smul_eq_mul]

/-- $L^2$-integral linear functional on $C_{\mathfrak{s}}(P)$. -/
def integralIsostaticDual {N : ℕ} (ρ : PhaseSpace N → ℝ)
    (hρ : ∀ s : isostaticPhaseSubalgebra N, Integrable (fun z ↦ ρ z * s.1 z)) :
    Module.Dual ℝ (isostaticPhaseSubalgebra N) where
  toFun s := ∫ z : PhaseSpace N, ρ z * s.1 z
  map_add' s₁ s₂ := by simpa [mul_add] using integral_add (hρ s₁) (hρ s₂)
  map_smul' c s := by rw [show (fun z ↦ ρ z * (c • s).1 z) = fun z ↦ c * (ρ z * s.1 z) from
    funext fun z ↦ mul_left_comm _ _ _, RingHom.id_apply, integral_const_mul, smul_eq_mul]

theorem hasDerivAt_swMap_integral {N : ℕ} (ψ : ConfigSpaceFunc N)
    (ρₙ : ConfigSpace N → ℝ) (hρₙ : ∀ σ : ConfigSpaceFunc N, Integrable (fun q ↦ ρₙ q * σ q))
    (ρₛ : PhaseSpace N → ℝ)
    (hρₛ : ∀ s : isostaticPhaseSubalgebra N, Integrable (fun z ↦ ρₛ z * s.1 z))
    (hdomₙ : ∀ (δψ : ConfigSpaceFunc N) (u : PhaseSpaceFunc N), ∃ b : ConfigSpace N → ℝ,
      Integrable b ∧ ∀ᵐ q ∂volume, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
        ‖ρₙ q * ⁅u, pullbackConfig δψ⁆.compDiffeo (tauShift (ψ + ε • δψ)) (q, 0)‖ ≤ b q)
    (hdomₛ : ∀ (δψ : ConfigSpaceFunc N) (u : PhaseSpaceFunc N), ∃ b : PhaseSpace N → ℝ,
      Integrable b ∧ ∀ᵐ z ∂volume, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
        ‖ρₛ z * (isostaticPartLM N (⁅u, pullbackConfig δψ⁆.compDiffeo
          (tauShift (ψ + ε • δψ)))).1 z‖ ≤ b z) :
    HasTauShiftDeriv N ψ (integralConfigDual ρₙ hρₙ) (integralIsostaticDual ρₛ hρₛ) := by
  intro δψ u
  let τ (ε : ℝ) := tauShift (ψ + ε • δψ); let f' := ⁅u, pullbackConfig δψ⁆.compDiffeo (τ 0)
  obtain ⟨bₙ, hbₙ_int, hbₙ⟩ := hdomₙ δψ u; obtain ⟨bₛ, hbₛ_int, hbₛ⟩ := hdomₛ δψ u
  have hderivₙ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun ε ↦ (hρₙ (zeroSectionRestrictLM N (u.compDiffeo (τ ε)))).1)
    (hρₙ _) (hρₙ (zeroSectionRestrictLM N f')).1 hbₙ hbₙ_int (Filter.Eventually.of_forall
      fun q ε _ ↦ (hasDerivAt_comp_tauShift_at ψ δψ u (q, 0) ε).const_mul (ρₙ q))).2
  have hderivₛ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun ε ↦ (hρₛ (isostaticPartLM N (u.compDiffeo (τ ε)))).1)
    (hρₛ _) (hρₛ (isostaticPartLM N f')).1 hbₛ hbₛ_int (Filter.Eventually.of_forall fun z ε _ ↦
      ((hasDerivAt_comp_tauShift_at ψ δψ u z ε).sub
        (hasDerivAt_comp_tauShift_at ψ δψ u (z.1, 0) ε)).const_mul (ρₛ z))).2
  convert hderivₙ.add hderivₛ using 1
  · ext ε; simp [τ, scovelWeinsteinPhaseMap_apply, integralConfigDual, integralIsostaticDual]
  · simp [swDerivPsi_apply, scovelWeinsteinPhaseMap_apply, integralConfigDual,
      integralIsostaticDual]

/-- Directional variational derivative predicate on $C^*(P)$. -/
def HasPhaseVariationalDeriv {N : ℕ} (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) (dF : PhaseSpaceFunc N) : Prop :=
  ∀ (γ : ℝ → Module.Dual ℝ (PhaseSpaceFunc N)) (_ : γ 0 = f)
    (γ' : Module.Dual ℝ (PhaseSpaceFunc N)),
    (∀ u : PhaseSpaceFunc N, HasDerivAt (fun t : ℝ ↦ γ t u) (γ' u) 0) →
    HasDerivAt (fun t : ℝ ↦ F (γ t)) (γ' dF) 0

theorem hasPhaseVariationalDeriv_iff {N : ℕ} (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) (dF : PhaseSpaceFunc N) :
    HasPhaseVariationalDeriv F f dF ↔
      ∀ (γ : ℝ → Module.Dual ℝ (PhaseSpaceFunc N)) (_ : γ 0 = f)
        (γ' : Module.Dual ℝ (PhaseSpaceFunc N)),
        (∀ u : PhaseSpaceFunc N, HasDerivAt (fun t : ℝ ↦ γ t u) (γ' u) 0) →
        HasDerivAt (fun t : ℝ ↦ F (γ t)) (γ' dF) 0 := Iff.rfl

theorem hasPhaseVariationalDeriv_linear {N : ℕ} (h : PhaseSpaceFunc N)
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) :
    HasPhaseVariationalDeriv (fun μ : Module.Dual ℝ (PhaseSpaceFunc N) ↦ μ h) f h :=
  fun _ _ _ hγ' ↦ hγ' h

theorem hasPhaseVariationalDeriv_of_fderiv {N m : ℕ} (Φ : (Fin m → ℝ) → ℝ)
    (u : Fin m → PhaseSpaceFunc N) (f : Module.Dual ℝ (PhaseSpaceFunc N))
    (hΦ : DifferentiableAt ℝ Φ (fun j ↦ f (u j))) :
    HasPhaseVariationalDeriv (fun μ : Module.Dual ℝ (PhaseSpaceFunc N) ↦ Φ (fun j ↦ μ (u j))) f
      (∑ j : Fin m, fderiv ℝ Φ (fun i ↦ f (u i)) (Pi.single j 1) • u j) := by
  intro γ h0 γ' hγ'
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (fun j ↦ f (u j))) (fun j ↦ γ 0 (u j)) := by
    simpa [h0] using hΦ.hasFDerivAt
  refine (hΦ'.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun j ↦ hγ' (u j))).congr_deriv ?_
  rw [show (fun j : Fin m ↦ γ' (u j)) = ∑ j : Fin m, γ' (u j) • Pi.single j (1 : ℝ) from
    funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Coordinate-wise directional variational derivative predicate on
$C(Q) \times C^*(Q) \times C_{\mathfrak{s}}^*(P)$. -/
def HasSWVariationalDeriv {N : ℕ} (Φ : SWPhaseSpaceDual N → ℝ) (x : SWPhaseSpaceDual N)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (ds : isostaticPhaseSubalgebra N) : Prop :=
  (∀ δψ : ConfigSpaceFunc N, HasDerivAt (fun t : ℝ ↦ Φ (x.1 + t • δψ, x.2.1, x.2.2)) (dψ δψ) 0) ∧
  (∀ δn : Module.Dual ℝ (ConfigSpaceFunc N),
    HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1 + t • δn, x.2.2)) (δn dn) 0) ∧
  (∀ δf₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N),
    HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1, x.2.2 + t • δf₀)) (δf₀ ds) 0)

theorem hasSWVariationalDeriv_iff {N : ℕ} (Φ : SWPhaseSpaceDual N → ℝ) (x : SWPhaseSpaceDual N)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (ds : isostaticPhaseSubalgebra N) :
    HasSWVariationalDeriv Φ x dψ dn ds ↔
      (∀ δψ : ConfigSpaceFunc N,
        HasDerivAt (fun t : ℝ ↦ Φ (x.1 + t • δψ, x.2.1, x.2.2)) (dψ δψ) 0) ∧
      (∀ δn : Module.Dual ℝ (ConfigSpaceFunc N),
        HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1 + t • δn, x.2.2)) (δn dn) 0) ∧
      (∀ δf₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N),
        HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1, x.2.2 + t • δf₀)) (δf₀ ds) 0) := Iff.rfl

private def compTauShiftLM {N : ℕ} (ψ : ConfigSpaceFunc N) :
    PhaseSpaceFunc N →ₗ[ℝ] PhaseSpaceFunc N where
  toFun u := u.compDiffeo (tauShift ψ)
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl

private theorem hasDerivAt_sw_lin {N : ℕ} (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (f₀ : Module.Dual ℝ (PhaseSpaceFunc N)) (h : PhaseSpaceFunc N)
    (hF : HasPhaseVariationalDeriv F f₀ h) (L : Module.Dual ℝ (PhaseSpaceFunc N))
    (γ : ℝ → Module.Dual ℝ (PhaseSpaceFunc N)) (hγ0 : γ 0 = f₀)
    (hγ : ∀ t u, γ t u = f₀ u + t * L u) : HasDerivAt (fun t : ℝ ↦ F (γ t)) (L h) 0 :=
  hF γ hγ0 L fun u ↦ by
    simpa [hγ] using ((hasDerivAt_id (0 : ℝ)).mul_const (L u)).const_add (f₀ u)

theorem hasSWVariationalDeriv_pullback {N : ℕ} (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (ψ : ConfigSpaceFunc N) (n : Module.Dual ℝ (ConfigSpaceFunc N))
    (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N)) (h : PhaseSpaceFunc N)
    (hF : HasPhaseVariationalDeriv F (scovelWeinsteinPhaseMap N ψ n f₀) h)
    (hτ : HasTauShiftDeriv N ψ n f₀) :
    HasSWVariationalDeriv (swPullback F) (ψ, n, f₀)
      (swDerivPsi ψ n f₀ h) (swDerivN ψ h) (swDerivS ψ h) :=
  ⟨fun δψ ↦ hF (fun t ↦ scovelWeinsteinPhaseMap N (ψ + t • δψ) n f₀) (by simp)
      { toFun := fun u ↦ swDerivPsi ψ n f₀ u δψ
        map_add' := fun _ _ ↦ by simp only [swDerivPsi_apply, add_lie, map_add]
        map_smul' := fun _ _ ↦ by simp [swDerivPsi_apply, smul_lie, map_smul] } (hτ δψ),
    fun δn ↦ hasDerivAt_sw_lin F _ h hF (δn.comp ((zeroSectionRestrictLM N).comp
        (compTauShiftLM ψ))) (fun t ↦ scovelWeinsteinPhaseMap N ψ (n + t • δn) f₀) (by simp)
      fun t u ↦ by simp [scovelWeinsteinPhaseMap_apply, compTauShiftLM]; ring,
    fun δf₀ ↦ hasDerivAt_sw_lin F _ h hF (δf₀.comp ((isostaticPartLM N).comp
        (compTauShiftLM ψ))) (fun t ↦ scovelWeinsteinPhaseMap N ψ n (f₀ + t • δf₀)) (by simp)
      fun t u ↦ by simp [scovelWeinsteinPhaseMap_apply, compTauShiftLM]; ring⟩

/-- **Theorem (Eq. 285)**: The Scovel–Weinstein map $\Gamma$ is a Poisson map:
$\{\Gamma^* F, \Gamma^* G\}_{T^*B} + \{\Gamma^* F, \Gamma^* G\}_{\mathfrak{s}^*} =
\Gamma^* \{F, G\}_{\mathfrak{g}^*}$. -/
theorem scovelWeinstein_poisson_map_identity {N : ℕ}
    (F G : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (f₀ : Module.Dual ℝ (isostaticPhaseSubalgebra N))
    (h k : PhaseSpaceFunc N) (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn₁ dn₂ : ConfigSpaceFunc N) (ds₁ ds₂ : isostaticPhaseSubalgebra N)
    (hF : HasPhaseVariationalDeriv F (scovelWeinsteinPhaseMap N ψ n f₀) h)
    (hG : HasPhaseVariationalDeriv G (scovelWeinsteinPhaseMap N ψ n f₀) k)
    (hτ : HasTauShiftDeriv N ψ n f₀)
    (hF_pb : HasSWVariationalDeriv (swPullback F) (ψ, n, f₀) dψ₁ dn₁ ds₁)
    (hG_pb : HasSWVariationalDeriv (swPullback G) (ψ, n, f₀) dψ₂ dn₂ ds₂) :
    fiberCanonicalBracket dψ₁ dn₁ dψ₂ dn₂ + isostaticLiePoissonBracket f₀ ds₁ ds₂ =
      phaseLiePoissonBracket (scovelWeinsteinPhaseMap N ψ n f₀) h k := by
  have hF_var := hasSWVariationalDeriv_pullback F ψ n f₀ h hF hτ
  have hG_var := hasSWVariationalDeriv_pullback G ψ n f₀ k hG hτ
  let δs (a : isostaticPhaseSubalgebra N) : Module.Dual ℝ (isostaticPhaseSubalgebra N) :=
    { toFun := fun s ↦ f₀ ⁅s, a⁆, map_add' := fun _ _ ↦ by rw [add_lie, map_add],
      map_smul' := fun _ _ ↦ by rw [smul_lie, map_smul, RingHom.id_apply] }
  have hdsA : f₀ ⁅ds₁, ds₂⁆ = f₀ ⁅swDerivS ψ h, ds₂⁆ := (hF_pb.2.2 (δs ds₂)).unique (hF_var.2.2 _)
  have hdsB : f₀ ⁅ds₂, swDerivS ψ h⁆ = f₀ ⁅swDerivS ψ k, swDerivS ψ h⁆ :=
    (hG_pb.2.2 (δs (swDerivS ψ h))).unique (hG_var.2.2 _)
  have hds_eq : isostaticLiePoissonBracket f₀ ds₁ ds₂ =
      isostaticLiePoissonBracket f₀ (swDerivS ψ h) (swDerivS ψ k) := by
    change f₀ ⁅ds₁, ds₂⁆ = f₀ ⁅swDerivS ψ h, swDerivS ψ k⁆
    rw [hdsA, ← lie_skew (swDerivS ψ h) ds₂, map_neg, hdsB,
      ← lie_skew (swDerivS ψ k) (swDerivS ψ h), map_neg, neg_neg]
  rw [fiberCanonicalBracket_apply, (hG_pb.2.1 dψ₁).unique (hG_var.2.1 dψ₁),
    (hF_pb.2.1 dψ₂).unique (hF_var.2.1 dψ₂), (hF_pb.1 (swDerivN ψ k)).unique (hF_var.1 _),
    (hG_pb.1 (swDerivN ψ h)).unique (hG_var.1 _), hds_eq, ← fiberCanonicalBracket_apply]
  exact scovelWeinstein_poisson_bracket_eq ψ n f₀ h k

/-! ### Quotient Lie Algebra $\mathfrak{s}_{\mathcal{I}}$ and Reduced Map $\Gamma_{\mathcal{I}}$
(Eq. 301) -/

/-- Dual map $\pi^* : L_2^* \to L_1^*$ of a Lie homomorphism $\pi : L_1 \to_{\mathrm{Lie}} L_2$. -/
def dualLieHomMap {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]
    (π : L₁ →ₗ⁅ℝ⁆ L₂) : Module.Dual ℝ L₂ →ₗ[ℝ] Module.Dual ℝ L₁ := π.toLinearMap.dualMap
@[simp] theorem dualLieHomMap_apply {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂]
    [LieAlgebra ℝ L₂] (π : L₁ →ₗ⁅ℝ⁆ L₂) (μ : Module.Dual ℝ L₂) (x : L₁) :
    dualLieHomMap π μ x = μ (π x) := by rfl
theorem dualLieHomMap_isPoisson {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (π : L₁ →ₗ⁅ℝ⁆ L₂) (μ : Module.Dual ℝ L₂) (x y : L₁) :
    dualLieHomMap π μ ⁅x, y⁆ = μ ⁅π x, π y⁆ := by simp [dualLieHomMap, LieHom.map_lie]

/-- Dual quotient Lie–Poisson map $\Pi_{\mathcal{I}}^* : \mathfrak{s}_{\mathcal{I}}^* \to
\mathfrak{s}^*$. -/
def quotientDualMap {N : ℕ} (I : LieIdeal ℝ (isostaticPhaseSubalgebra N)) :
    Module.Dual ℝ (isostaticPhaseSubalgebra N ⧸ I) →ₗ[ℝ]
      Module.Dual ℝ (isostaticPhaseSubalgebra N) := dualLieHomMap I.mkQ
@[simp] theorem quotientDualMap_apply {N : ℕ} (I : LieIdeal ℝ (isostaticPhaseSubalgebra N))
    (μ : Module.Dual ℝ (isostaticPhaseSubalgebra N ⧸ I)) (s : isostaticPhaseSubalgebra N) :
    quotientDualMap I μ s = μ (LieSubmodule.Quotient.mk s) := by rfl
theorem quotientDualMap_isPoisson {N : ℕ} (I : LieIdeal ℝ (isostaticPhaseSubalgebra N))
    (μ : Module.Dual ℝ (isostaticPhaseSubalgebra N ⧸ I)) (s₁ s₂ : isostaticPhaseSubalgebra N) :
    isostaticLiePoissonBracket (quotientDualMap I μ) s₁ s₂ = μ ⁅I.mkQ s₁, I.mkQ s₂⁆ :=
  dualLieHomMap_isPoisson I.mkQ μ s₁ s₂

/-- Reduced Scovel–Weinstein map $\Gamma_{\mathcal{I}} = \Gamma \circ (\mathrm{id} \times
\Pi_{\mathcal{I}}^*)$ (Eq. 301). -/
def reducedScovelWeinsteinMap {N : ℕ} (I : LieIdeal ℝ (isostaticPhaseSubalgebra N))
    (ψ : ConfigSpaceFunc N) (n : Module.Dual ℝ (ConfigSpaceFunc N))
    (μ : Module.Dual ℝ (isostaticPhaseSubalgebra N ⧸ I)) : Module.Dual ℝ (PhaseSpaceFunc N) :=
  scovelWeinsteinPhaseMap N ψ n (quotientDualMap I μ)
theorem reducedScovelWeinsteinMap_def {N : ℕ} (I : LieIdeal ℝ (isostaticPhaseSubalgebra N))
    (ψ : ConfigSpaceFunc N) (n : Module.Dual ℝ (ConfigSpaceFunc N))
    (μ : Module.Dual ℝ (isostaticPhaseSubalgebra N ⧸ I)) :
    reducedScovelWeinsteinMap I ψ n μ = scovelWeinsteinPhaseMap N ψ n (quotientDualMap I μ) := by
  rfl

/-- Reduced Scovel–Weinstein Poisson map identity (Eqs. 285 & 301). -/
theorem reducedScovelWeinstein_poisson_bracket_eq {N : ℕ}
    (I : LieIdeal ℝ (isostaticPhaseSubalgebra N)) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : Module.Dual ℝ (isostaticPhaseSubalgebra N ⧸ I))
    (h k : PhaseSpaceFunc N) :
    fiberCanonicalBracket (swDerivPsi ψ n (quotientDualMap I μ) h) (swDerivN ψ h)
        (swDerivPsi ψ n (quotientDualMap I μ) k) (swDerivN ψ k) +
      μ ⁅I.mkQ (swDerivS ψ h), I.mkQ (swDerivS ψ k)⁆ =
      phaseLiePoissonBracket (reducedScovelWeinsteinMap I ψ n μ) h k := by
  rw [← quotientDualMap_isPoisson I μ (swDerivS ψ h) (swDerivS ψ k), reducedScovelWeinsteinMap_def]
  exact scovelWeinstein_poisson_bracket_eq ψ n (quotientDualMap I μ) h k

/-- Variational-derivative Poisson map identity for $\Gamma_{\mathcal{I}}$. -/
theorem reducedScovelWeinstein_poisson_map_identity {N : ℕ}
    (I : LieIdeal ℝ (isostaticPhaseSubalgebra N)) (F G : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (ψ : ConfigSpaceFunc N) (n : Module.Dual ℝ (ConfigSpaceFunc N))
    (μ : Module.Dual ℝ (isostaticPhaseSubalgebra N ⧸ I)) (h k : PhaseSpaceFunc N)
    (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ dn₂ : ConfigSpaceFunc N)
    (ds₁ ds₂ : isostaticPhaseSubalgebra N)
    (hF : HasPhaseVariationalDeriv F (reducedScovelWeinsteinMap I ψ n μ) h)
    (hG : HasPhaseVariationalDeriv G (reducedScovelWeinsteinMap I ψ n μ) k)
    (hτ : HasTauShiftDeriv N ψ n (quotientDualMap I μ))
    (hF_pb : HasSWVariationalDeriv (swPullback F) (ψ, n, quotientDualMap I μ) dψ₁ dn₁ ds₁)
    (hG_pb : HasSWVariationalDeriv (swPullback G) (ψ, n, quotientDualMap I μ) dψ₂ dn₂ ds₂) :
    fiberCanonicalBracket dψ₁ dn₁ dψ₂ dn₂ + μ ⁅I.mkQ ds₁, I.mkQ ds₂⁆ =
      phaseLiePoissonBracket (reducedScovelWeinsteinMap I ψ n μ) h k := by
  rw [← quotientDualMap_isPoisson I μ ds₁ ds₂, reducedScovelWeinsteinMap_def]
  exact scovelWeinstein_poisson_map_identity F G ψ n (quotientDualMap I μ) h k
    dψ₁ dψ₂ dn₁ dn₂ ds₁ ds₂ hF hG hτ hF_pb hG_pb

/-! ### Section 5: Hamiltonian Collectivisation (Lines 506–511, Eq. 509) -/

/-- **Section 5 (Eq. 509)**: Along a Poisson map $\Gamma : \Lambda \to Z$, curves $\lambda(t)$
of $H = \Gamma^* h$ push forward to $z(t) = \Gamma(\lambda(t))$ with $\dot{q} = \{q, h\}_Z$. -/
theorem collectivisation_hamiltonian_evolution {Λ Z : Type*}
    (brΛ : (Λ → ℝ) → (Λ → ℝ) → (Λ → ℝ)) (brZ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ))
    (ObsΛ : Set (Λ → ℝ)) (ObsZ : Set (Z → ℝ)) (Γ : Λ → Z) (hObs : ∀ q ∈ ObsZ, q ∘ Γ ∈ ObsΛ)
    (hPoisson : ∀ q ∈ ObsZ, ∀ h ∈ ObsZ, brΛ (q ∘ Γ) (h ∘ Γ) = brZ q h ∘ Γ)
    (h : Z → ℝ) (_ : h ∈ ObsZ) (lam : ℝ → Λ)
    (hFlow : ∀ F ∈ ObsΛ, ∀ t : ℝ, HasDerivAt (fun s ↦ F (lam s)) (brΛ F (h ∘ Γ) (lam t)) t)
    (q : Z → ℝ) (hq : q ∈ ObsZ) (t : ℝ) :
    HasDerivAt (fun s ↦ q (Γ (lam s))) (brZ q h (Γ (lam t))) t := by
  have h1 := hFlow (q ∘ Γ) (hObs q hq) t; rwa [hPoisson q hq h ‹_›] at h1

/-- Collectivisation specialized to the Scovel–Weinstein map $\Gamma$ on $C^*(P)$ (Eq. 509). -/
theorem collectivisation_sw_evolution {N : ℕ} (Q H : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (lam : ℝ → SWPhaseSpaceDual N) (t : ℝ) (q h : PhaseSpaceFunc N)
    (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ dn₂ : ConfigSpaceFunc N)
    (ds₁ ds₂ : isostaticPhaseSubalgebra N)
    (hQ : HasPhaseVariationalDeriv Q
      (scovelWeinsteinPhaseMap N (lam t).1 (lam t).2.1 (lam t).2.2) q)
    (hH : HasPhaseVariationalDeriv H
      (scovelWeinsteinPhaseMap N (lam t).1 (lam t).2.1 (lam t).2.2) h)
    (hτ : HasTauShiftDeriv N (lam t).1 (lam t).2.1 (lam t).2.2)
    (hQ_pb : HasSWVariationalDeriv (swPullback Q) (lam t) dψ₁ dn₁ ds₁)
    (hH_pb : HasSWVariationalDeriv (swPullback H) (lam t) dψ₂ dn₂ ds₂)
    (hFlow : HasDerivAt (fun s ↦ swPullback Q (lam s))
      (fiberCanonicalBracket dψ₁ dn₁ dψ₂ dn₂ + isostaticLiePoissonBracket (lam t).2.2 ds₁ ds₂) t) :
    HasDerivAt (fun s ↦ swPullback Q (lam s)) (phaseLiePoissonBracket
      (scovelWeinsteinPhaseMap N (lam t).1 (lam t).2.1 (lam t).2.2) q h) t := by
  rwa [scovelWeinstein_poisson_map_identity Q H (lam t).1 (lam t).2.1 (lam t).2.2 q h dψ₁ dψ₂
    dn₁ dn₂ ds₁ ds₂ hQ hH hτ hQ_pb hH_pb] at hFlow

/-- Collectivisation specialized to the reduced Scovel–Weinstein map $\Gamma_{\mathcal{I}}$
(Eqs. 301 & 509). -/
theorem collectivisation_reduced_sw_evolution {N : ℕ}
    (I : LieIdeal ℝ (isostaticPhaseSubalgebra N)) (Q H : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (ψ : ℝ → ConfigSpaceFunc N) (n : ℝ → Module.Dual ℝ (ConfigSpaceFunc N))
    (μ : ℝ → Module.Dual ℝ (isostaticPhaseSubalgebra N ⧸ I)) (t : ℝ) (q h : PhaseSpaceFunc N)
    (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ dn₂ : ConfigSpaceFunc N)
    (ds₁ ds₂ : isostaticPhaseSubalgebra N)
    (hQ : HasPhaseVariationalDeriv Q (reducedScovelWeinsteinMap I (ψ t) (n t) (μ t)) q)
    (hH : HasPhaseVariationalDeriv H (reducedScovelWeinsteinMap I (ψ t) (n t) (μ t)) h)
    (hτ : HasTauShiftDeriv N (ψ t) (n t) (quotientDualMap I (μ t)))
    (hQ_pb : HasSWVariationalDeriv (swPullback Q)
      (ψ t, n t, quotientDualMap I (μ t)) dψ₁ dn₁ ds₁)
    (hH_pb : HasSWVariationalDeriv (swPullback H)
      (ψ t, n t, quotientDualMap I (μ t)) dψ₂ dn₂ ds₂)
    (hFlow : HasDerivAt (fun s ↦ Q (reducedScovelWeinsteinMap I (ψ s) (n s) (μ s)))
      (fiberCanonicalBracket dψ₁ dn₁ dψ₂ dn₂ + μ t ⁅I.mkQ ds₁, I.mkQ ds₂⁆) t) :
    HasDerivAt (fun s ↦ Q (reducedScovelWeinsteinMap I (ψ s) (n s) (μ s)))
      (phaseLiePoissonBracket (reducedScovelWeinsteinMap I (ψ t) (n t) (μ t)) q h) t := by
  rwa [reducedScovelWeinstein_poisson_map_identity I Q H (ψ t) (n t) (μ t) q h dψ₁ dψ₂ dn₁ dn₂
    ds₁ ds₂ hQ hH hτ hQ_pb hH_pb] at hFlow

end Papers.arxiv_2308_02733

end
