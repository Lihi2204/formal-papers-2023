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

public import Papers.arxiv_2308_02733.ScovelWeinsteinReduction
public import Papers.arxiv_2308_02733.ClosurePoissonBracket
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Exact Moment Reduction and Theorem 3 ($\Gamma_{m_0}$ Poisson Map)

Formalizes the adjoint Taylor projection $\Pi_{m_0}^*$, the reduced moment Scovel-Weinstein Poisson
map $\Gamma_{m_0}$ (Eq. `\eqref{sw_poisson_map}`), the pushforward density projection $\pi_*$,
domain-restricted variational derivatives on subspaces $D \subseteq C^*(Q)$, and Theorem 3
(`\label{thm:sw_map_for_moments}`) from Section 5 of J. W. Burby, *"Variable-moment fluid closures
with Hamiltonian structure"* (`arXiv:2308.02733v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».piDualMap`, `Papers.«arxiv-2308.02733».piDualMap_isPoisson`,
  `Papers.«arxiv-2308.02733».piDualMap_momentVecToDual`: adjoint Taylor map $\Pi_{m_0}^*$,
  Lie-Poisson map property, and smooth $L^2$ pairing Eq. (496).
* `Papers.«arxiv-2308.02733».gammaMomentMap`, `Papers.«arxiv-2308.02733».gammaMomentMap_apply`,
  `Papers.«arxiv-2308.02733».pushforwardConfigProj`: the reduced moment map $\Gamma_{m_0}$
  (Eq. `\eqref{sw_poisson_map}`) and pushforward projection $\pi_*$.
* `Papers.«arxiv-2308.02733».HasClosureCoordDeriv`,
  `Papers.«arxiv-2308.02733».HasClosureCoordDerivOn`,
  `Papers.«arxiv-2308.02733».HasClosureVariationalDerivOn`,
  `Papers.«arxiv-2308.02733».HasPhaseVariationalDerivOn`,
  `Papers.«arxiv-2308.02733».theorem3_sw_map_for_moments`,
  `Papers.«arxiv-2308.02733».theorem3_sw_map_for_moments_coord_on`: Theorem 3 establishing that
  $\Gamma_{m_0}$ is a Poisson map in both unrestricted and domain-restricted forms.

## Source correspondence

* Section 5 (`\label{sec:exact_reduction}`, lines 465–505): Theorem 3
  (`\label{thm:sw_map_for_moments}`), Eq. `\eqref{sw_poisson_map}`, $\Pi_{m_0}^*$ Eq. (496), and
  factorization $\Gamma_{m_0} = \Gamma \circ (\mathrm{id} \times \Pi_{m_0}^*)$.

## Formalization notes

None in Section 5, lines 465–505.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold Topology

/-! ### Section 5 Theorem 3: Adjoint Taylor Map $\Pi_{m_0}^*$ and $\Gamma_{m_0}$ -/

/-- Adjoint $\Pi_{m_0}^* : \mathcal{M}_1^{m_0} \to C_{\mathfrak{s}}^*(P)$ of $\Pi_{m_0}$. -/
def piDualMap {N : ℕ} (m₀ : ℕ) :
    MomentDual N 1 m₀ →ₗ[ℝ] Module.Dual ℝ (isostaticPhaseSubalgebra N) :=
  dualLieHomMap (momTaylorExtractLieHom m₀)

/-- Definitional expansion of `piDualMap`. -/
theorem piDualMap_def {N : ℕ} (m₀ : ℕ) :
    piDualMap (N := N) m₀ = dualLieHomMap (momTaylorExtractLieHom m₀) := by rfl

@[simp] theorem piDualMap_apply {N : ℕ} (m₀ : ℕ) (μ : MomentDual N 1 m₀)
    (s : isostaticPhaseSubalgebra N) : piDualMap m₀ μ s = μ (momTaylorExtract m₀ s) := by
  rw [piDualMap_def, dualLieHomMap_apply, momTaylorExtractLieHom_apply]

/-- $\Pi_{m_0}^*$ is a Lie-Poisson map from $\mathcal{M}_1^{m_0}$ to $C_{\mathfrak{s}}^*(P)$. -/
theorem piDualMap_isPoisson {N : ℕ} (m₀ : ℕ) (μ : MomentDual N 1 m₀)
    (s₁ s₂ : isostaticPhaseSubalgebra N) : isostaticLiePoissonBracket (piDualMap m₀ μ) s₁ s₂ =
      liePoissonMomentBracketDual μ (momTaylorExtract m₀ s₁) (momTaylorExtract m₀ s₂) := by
  rw [piDualMap_def, isostaticLiePoissonBracket_apply, dualLieHomMap_isPoisson,
    liePoissonMomentBracketDual_apply, momTaylorExtractLieHom_apply, momTaylorExtractLieHom_apply,
    comomentBracket_def]

/-- Smooth $L^2$ pairing formula for $\Pi_{m_0}^*$ corresponding to Eq. (496). -/
theorem piDualMap_momentVecToDual {N : ℕ} (m₀ : ℕ) (μ_vec : FluidMomentVec N 1 m₀)
    (hμ : ∀ (C : SmoothComomentVec N 1 m₀) (k : Finset.Icc 1 m₀),
      Integrable (tensorContraction (μ_vec k).val (C k).val))
    (s : isostaticPhaseSubalgebra N) : piDualMap m₀ (momentVecToDual μ_vec hμ) s =
      ∑ k : Finset.Icc 1 m₀, (k.1.factorial : ℝ)⁻¹ * ∫ q : ConfigSpace N, tensorContraction
        (μ_vec k).val (fun idx q' ↦ momIteratedPartial k.1 s.1 idx (q', 0)) q := by
  rw [piDualMap_apply, momentVecToDual_apply, momentComomentPairing_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← integral_const_mul]; congr 1; funext q
  simp only [tensorContraction_eq, momTaylorExtract_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

private theorem hasDerivAt_partialP_slice {N : ℕ} {f : PhaseSpace N → ℝ} {q p : ConfigSpace N}
    (hf : DifferentiableAt ℝ f (q, p)) (i : Fin N) :
    HasDerivAt (fun t : ℝ ↦ f (q, p + t • Pi.single i 1)) (partialP f (q, p) i) 0 := by
  rw [partialP_eq]
  have he : HasDerivAt (fun t : ℝ ↦ t • (Pi.single i 1 : ConfigSpace N)) (Pi.single i 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : ConfigSpace N)
  have hf0 : HasFDerivAt f (fderiv ℝ f (q, p)) (q, p + (0 : ℝ) • Pi.single i 1) := by
    simpa using hf.hasFDerivAt
  exact hf0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) q).prodMk (he.const_add p))

private theorem partialP_comp_tauShift {N : ℕ} (ψ : ConfigSpaceFunc N)
    {f : PhaseSpace N → ℝ} (hf : ContDiff ℝ ∞ f) (q p : ConfigSpace N) (i : Fin N) :
    partialP (fun w : PhaseSpace N ↦ f (w.1, w.2 - configGrad ψ w.1)) (q, p) i =
      partialP f (q, p - configGrad ψ q) i := by
  have hg : Differentiable ℝ (fun w : PhaseSpace N ↦ f (w.1, w.2 - configGrad ψ w.1)) :=
    (hf.differentiable (by simp)).comp (differentiable_fst.prodMk (differentiable_snd.sub
      ((ψ.contDiff_configGrad.differentiable (by simp)).comp differentiable_fst)))
  have h1 := hasDerivAt_partialP_slice (hg (q, p)) i
  rw [show (fun t : ℝ ↦ f (q, p + t • Pi.single i 1 - configGrad ψ q)) =
      fun t ↦ f (q, p - configGrad ψ q + t • Pi.single i 1) from funext fun t ↦
    congrArg (fun x ↦ f (q, x)) (funext fun j ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring)] at h1
  exact h1.unique (hasDerivAt_partialP_slice (hf.differentiable (by simp) _) i)

private theorem momIteratedPartial_tauShift_aux {N : ℕ} (ψ : ConfigSpaceFunc N) :
    ∀ (k : ℕ) {f : PhaseSpace N → ℝ}, ContDiff ℝ ∞ f → ∀ (idx : Fin k → Fin N)
      (q p : ConfigSpace N), momIteratedPartial k
        (fun w : PhaseSpace N ↦ f (w.1, w.2 - configGrad ψ w.1)) idx (q, p) =
        momIteratedPartial k f idx (q, p - configGrad ψ q)
  | 0, _, _, _, _, _ => by rw [momIteratedPartial_zero, momIteratedPartial_zero]
  | k + 1, f, hf, idx, q, p => by
      have hpf : ContDiff ℝ ∞ (fun w : PhaseSpace N ↦ partialP f w (idx 0)) := by
        simp_rw [partialP_eq]; exact contDiff_fderiv_const hf (0, Pi.single (idx 0) 1)
      rw [momIteratedPartial_succ, momIteratedPartial_succ,
        show (fun w ↦ partialP (fun u ↦ f (u.1, u.2 - configGrad ψ u.1)) w (idx 0)) =
          fun w ↦ partialP f (w.1, w.2 - configGrad ψ w.1) (idx 0) from
          funext fun ⟨q', p'⟩ ↦ partialP_comp_tauShift ψ hf q' p' (idx 0)]
      exact momIteratedPartial_tauShift_aux ψ k hpf (idx ∘ Fin.succ) q p

/-- Iterated momentum partials of $h \circ \tau_\psi$:
$\partial^k_p (h \circ \tau_\psi)(q, p) = (\partial^k_p h)(q, p - \nabla\psi(q))$. -/
theorem momIteratedPartial_tauShift {N : ℕ} (h : PhaseSpaceFunc N) (ψ : ConfigSpaceFunc N)
    (k : ℕ) (idx : Fin k → Fin N) (q p : ConfigSpace N) :
    momIteratedPartial k (h.compDiffeo (tauShift ψ)) idx (q, p) =
      momIteratedPartial k h idx (q, p - configGrad ψ q) := by
  rw [show ((h.compDiffeo (tauShift ψ) : PhaseSpaceFunc N) : PhaseSpace N → ℝ) =
      fun w ↦ h (w.1, w.2 - configGrad ψ w.1) from
    funext fun w ↦ by rw [PhaseSpaceFunc.compDiffeo_apply, tauShift_apply]]
  exact momIteratedPartial_tauShift_aux ψ k h.smooth idx q p

/-- Subtracting $(q, p) \mapsto f(q, 0)$ preserves momentum partials of order $k \ge 1$. -/
theorem momIteratedPartial_sub_zeroSection {N : ℕ} (f : PhaseSpaceFunc N)
    {k : ℕ} (hk : 1 ≤ k) (idx : Fin k → Fin N) (z : PhaseSpace N) :
    momIteratedPartial k (fun w : PhaseSpace N ↦ f w - f (w.1, 0)) idx z =
      momIteratedPartial k f idx z := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [momIteratedPartial_succ, show (fun w ↦ partialP (fun u ↦ f u - f (u.1, 0)) w (idx 0)) =
      fun w ↦ partialP f w (idx 0) from funext fun w ↦ by
    rw [show (fun w : PhaseSpace N ↦ f w - f (w.1, 0)) = ((f - pullbackConfig
        (zeroSectionRestrictLM N f) : PhaseSpaceFunc N) : PhaseSpace N → ℝ) from
      funext fun _ ↦ by simp, PhaseSpaceFunc.coe_sub, partialP_sub, partialP_pullbackConfig,
      Pi.sub_apply, Pi.zero_apply, sub_zero], momIteratedPartial_succ]

/-- Shifted Taylor comoment $\frac{1}{k!}\partial^k_p h(q, -\nabla\psi(q)) \in \mathcal{C}_k^k$. -/
def shiftedMomTaylorComoment {N : ℕ} (k : ℕ) (ψ : ConfigSpaceFunc N) (h : PhaseSpaceFunc N) :
    SmoothComoment N k where
  val idx q := (k.factorial : ℝ)⁻¹ * momIteratedPartial k h idx (q, -configGrad ψ q)
  isSymmetric σ idx := funext fun q ↦ congrArg _
    (isSymmetricTensor_momIteratedPartial k h.smooth (q, -configGrad ψ q) σ idx)
  smooth idx := (contDiff_const (c := (k.factorial : ℝ)⁻¹)).mul
    ((contDiff_momIteratedPartial k h.smooth idx).comp
      (contDiff_id.prodMk ψ.contDiff_configGrad.neg))

@[simp] theorem shiftedMomTaylorComoment_apply {N : ℕ} (k : ℕ) (ψ : ConfigSpaceFunc N)
    (h : PhaseSpaceFunc N) (idx : Fin k → Fin N) (q : ConfigSpace N) :
    shiftedMomTaylorComoment k ψ h idx q =
      (k.factorial : ℝ)⁻¹ * momIteratedPartial k h idx (q, -configGrad ψ q) := by rfl

/-- Reduced moment Scovel-Weinstein map $\Gamma_{m_0}$ (Eq. `\eqref{sw_poisson_map}`). -/
def gammaMomentMap {N : ℕ} (m₀ : ℕ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀) :
    Module.Dual ℝ (PhaseSpaceFunc N) := scovelWeinsteinPhaseMap N ψ n (piDualMap m₀ μ)

/-- Definitional expansion of `gammaMomentMap`. -/
theorem gammaMomentMap_def {N : ℕ} (m₀ : ℕ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀) :
    gammaMomentMap m₀ ψ n μ = scovelWeinsteinPhaseMap N ψ n (piDualMap m₀ μ) := by rfl

/-- $\Gamma_{m_0}$ agrees with `reducedScovelWeinsteinMap (vanishingOrderIdeal N m₀)`. -/
theorem gammaMomentMap_eq_reducedScovelWeinstein {N : ℕ} (m₀ : ℕ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀) :
    gammaMomentMap m₀ ψ n μ = reducedScovelWeinsteinMap (vanishingOrderIdeal N m₀) ψ n
      (dualLieHomMap (quotientIsostaticLieEquiv m₀).toLieHom μ) := by
  rw [gammaMomentMap_def, reducedScovelWeinsteinMap_def]; congr 1; ext s
  rw [piDualMap_apply, quotientDualMap_apply, dualLieHomMap_apply]
  exact congrArg μ (quotientIsostaticLieEquiv_mk m₀ s).symm

/-- Exact weak distributional pairing formula for $\Gamma_{m_0}$ (Eq. `\eqref{sw_poisson_map}`). -/
theorem gammaMomentMap_apply {N : ℕ} (m₀ : ℕ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀) (h : PhaseSpaceFunc N) :
    gammaMomentMap m₀ ψ n μ h =
      n (ConfigSpaceFunc.ofContDiff (fun q ↦ h (q, -configGrad ψ q))
        (h.smooth.comp (contDiff_id.prodMk ψ.contDiff_configGrad.neg))) +
        μ ⟨fun k ↦ shiftedMomTaylorComoment k.1 ψ h⟩ := by
  rw [gammaMomentMap_def, scovelWeinsteinPhaseMap_apply, piDualMap_apply]; congr 1
  · congr 1; ext q; simp [tauShift_apply]
  · congr 1; ext k idx q
    rw [momTaylorExtract_apply, SmoothComomentVec.mk_apply, shiftedMomTaylorComoment_apply,
      show (((isostaticPartLM N (h.compDiffeo (tauShift ψ)) : isostaticPhaseSubalgebra N) :
          PhaseSpaceFunc N) : PhaseSpace N → ℝ) = fun w ↦
          (h.compDiffeo (tauShift ψ)) w - (h.compDiffeo (tauShift ψ)) (w.1, 0) from
        funext fun w ↦ isostaticPartLM_apply_val _ w,
      momIteratedPartial_sub_zeroSection _ (Finset.mem_Icc.mp k.2).1,
      momIteratedPartial_tauShift, zero_sub]

/-- Smooth $L^2$ integral pairing formula for $\Gamma_{m_0}(\psi, n, \bm{\mu})$. -/
theorem gammaMomentMap_smooth_apply {N : ℕ} (m₀ : ℕ) (ψ : ConfigSpaceFunc N)
    (n_fun : ScalarField N)
    (hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q))
    (μ_vec : FluidMomentVec N 1 m₀)
    (hμ : ∀ (C : SmoothComomentVec N 1 m₀) (k : Finset.Icc 1 m₀),
      Integrable (tensorContraction (μ_vec k).val (C k).val)) (h : PhaseSpaceFunc N) :
    gammaMomentMap m₀ ψ (scalarFieldToDual n_fun hn) (momentVecToDual μ_vec hμ) h =
      (∫ q : ConfigSpace N, n_fun q * h (q, -configGrad ψ q)) +
        ∑ k : Finset.Icc 1 m₀, (k.1.factorial : ℝ)⁻¹ * ∫ q : ConfigSpace N, tensorContraction
          (μ_vec k).val (fun idx q' ↦ momIteratedPartial k.1 h idx (q', -configGrad ψ q')) q := by
  rw [gammaMomentMap_apply, scalarFieldToDual_apply, momentVecToDual_apply,
    momentComomentPairing_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← integral_const_mul]; congr 1; funext q
  simp only [tensorContraction_eq, shiftedMomTaylorComoment_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Integrability of the weighted shifted Taylor contraction $(k!)^{-1} \mu^k : \partial_p^k h$. -/
theorem integrable_inv_fac_contraction {N n m₀ : ℕ} (ψ : ConfigSpaceFunc N)
    (h : PhaseSpaceFunc N) (μ_vec : FluidMomentVec N n m₀)
    (hμ : ∀ (C : SmoothComomentVec N n m₀) (d : Finset.Icc n m₀),
      Integrable (tensorContraction (μ_vec d).val (C d).val)) (d : Finset.Icc n m₀) :
    Integrable (fun q : ConfigSpace N ↦ (d.1.factorial : ℝ)⁻¹ * tensorContraction
      (μ_vec d).val (fun jdx q' ↦ momIteratedPartial d.1 h jdx (q', -configGrad ψ q')) q) := by
  let C :=
    SmoothComomentVec.single n m₀ d.1 ((d.1.factorial : ℝ) • shiftedMomTaylorComoment d.1 ψ h)
  have hEq : tensorContraction (μ_vec d).val (C d).val = fun q ↦ tensorContraction (μ_vec d).val
      (fun jdx q' ↦ momIteratedPartial d.1 h jdx (q', -configGrad ψ q')) q := funext fun q ↦ by
    rw [tensorContraction_eq, tensorContraction_eq]; refine Finset.sum_congr rfl fun jdx _ ↦ ?_
    have hs : (C d).val jdx q = ((d.1.factorial : ℝ) • shiftedMomTaylorComoment d.1 ψ h).val jdx
        q := by
      change (SmoothComomentVec.single n m₀ d.1 _ d).val jdx q = _
      rw [SmoothComomentVec.single_apply_eq d]
    rw [hs, SmoothComoment.smul_apply, shiftedMomTaylorComoment_apply]
    have hfac : (d.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d.1)
    field_simp
  exact ((hμ C d).congr (Filter.Eventually.of_forall (congrFun hEq))).const_mul _

/-- Pullback $\Gamma_{m_0}^* F$ of $F : C^*(P) \to \mathbb{R}$ to `ClosurePhaseSpaceDual N m₀`. -/
abbrev gammaMomentPullback {N m₀ : ℕ} (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (x : ClosurePhaseSpaceDual N m₀) : ℝ := F (gammaMomentMap m₀ x.1 x.2.1 x.2.2)

/-- Pushforward projection $\pi_* : C^*(P) \to C^*(Q)$ sending $f \mapsto f \circ \pi^*$. -/
def pushforwardConfigProj (N : ℕ) (f : Module.Dual ℝ (PhaseSpaceFunc N)) :
    Module.Dual ℝ (ConfigSpaceFunc N) := f.comp (pullbackConfigLM N)

@[simp] theorem pushforwardConfigProj_apply {N : ℕ} (f : Module.Dual ℝ (PhaseSpaceFunc N))
    (σ : ConfigSpaceFunc N) : pushforwardConfigProj N f σ = f (pullbackConfig σ) := by
  rw [pushforwardConfigProj, LinearMap.comp_apply, pullbackConfigLM_apply]

/-- $\pi_*(\Gamma_{m_0}(\psi, n, \bm{\mu})) = n$. -/
@[simp] theorem pushforwardConfigProj_gammaMomentMap {N m₀ : ℕ} (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀) :
    pushforwardConfigProj N (gammaMomentMap m₀ ψ n μ) = n := by
  ext σ; rw [pushforwardConfigProj_apply, gammaMomentMap_def, scovelWeinsteinPhaseMap_apply,
    show (pullbackConfig σ).compDiffeo (tauShift ψ) = pullbackConfig σ from by
      ext ⟨q, p⟩; simp [PhaseSpaceFunc.compDiffeo_apply, tauShift_apply],
    isostaticPartLM_pullbackConfig, map_zero, add_zero]
  exact congrArg n (by ext q; rw [zeroSectionRestrictLM_apply, pullbackConfig_apply])

/-! ### Variational Derivative Predicates and Theorem 3 -/

/-- Coordinate-wise directional variational derivative predicate on `ClosurePhaseSpaceDual N m₀`. -/
def HasClosureCoordDeriv {N m₀ : ℕ} (Φ : ClosurePhaseSpaceDual N m₀ → ℝ)
    (x : ClosurePhaseSpaceDual N m₀) (dψ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn : ConfigSpaceFunc N) (dμ : SmoothComomentVec N 1 m₀) : Prop :=
  (∀ δψ : ConfigSpaceFunc N,
    HasDerivAt (fun t : ℝ ↦ Φ (x.1 + t • δψ, x.2.1, x.2.2)) (dψ δψ) 0) ∧
  (∀ δn : Module.Dual ℝ (ConfigSpaceFunc N),
    HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1 + t • δn, x.2.2)) (δn dn) 0) ∧
  (∀ δμ : MomentDual N 1 m₀,
    HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1, x.2.2 + t • δμ)) (δμ dμ) 0)

theorem hasClosureCoordDeriv_iff {N m₀ : ℕ} (Φ : ClosurePhaseSpaceDual N m₀ → ℝ)
    (x : ClosurePhaseSpaceDual N m₀) (dψ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn : ConfigSpaceFunc N) (dμ : SmoothComomentVec N 1 m₀) :
    HasClosureCoordDeriv Φ x dψ dn dμ ↔
      (∀ δψ : ConfigSpaceFunc N,
        HasDerivAt (fun t : ℝ ↦ Φ (x.1 + t • δψ, x.2.1, x.2.2)) (dψ δψ) 0) ∧
      (∀ δn : Module.Dual ℝ (ConfigSpaceFunc N),
        HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1 + t • δn, x.2.2)) (δn dn) 0) ∧
      (∀ δμ : MomentDual N 1 m₀,
        HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1, x.2.2 + t • δμ)) (δμ dμ) 0) := Iff.rfl

/-- Any functional satisfying `HasClosureVariationalDeriv` also satisfies `HasClosureCoordDeriv`. -/
theorem HasClosureVariationalDeriv.toCoordDeriv {N m₀ : ℕ} {Φ : ClosurePhaseSpaceDual N m₀ → ℝ}
    {x : ClosurePhaseSpaceDual N m₀} {dψ : Module.Dual ℝ (ConfigSpaceFunc N)}
    {dn : ConfigSpaceFunc N} {dμ : SmoothComomentVec N 1 m₀}
    (h : HasClosureVariationalDeriv Φ x dψ dn dμ) : HasClosureCoordDeriv Φ x dψ dn dμ := by
  rw [hasClosureVariationalDeriv_iff] at h
  exact ⟨fun δψ ↦ by simpa [Prod.add_def, Prod.smul_def] using h (δψ, 0, 0),
    fun δn ↦ by simpa [Prod.add_def, Prod.smul_def] using h (0, δn, 0),
    fun δμ ↦ by simpa [Prod.add_def, Prod.smul_def] using h (0, 0, δμ)⟩

/-- Domain-restricted coordinate-wise directional variational derivative on
`ClosurePhaseSpaceDual N m₀`, quantifying $n$-perturbations over $\delta n \in D$. -/
def HasClosureCoordDerivOn {N m₀ : ℕ}
    (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
    (Φ : ClosurePhaseSpaceDual N m₀ → ℝ) (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) : Prop :=
  (∀ δψ : ConfigSpaceFunc N,
    HasDerivAt (fun t : ℝ ↦ Φ (x.1 + t • δψ, x.2.1, x.2.2)) (dψ δψ) 0) ∧
  (∀ δn : Module.Dual ℝ (ConfigSpaceFunc N), δn ∈ D →
    HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1 + t • δn, x.2.2)) (δn dn) 0) ∧
  (∀ δμ : MomentDual N 1 m₀,
    HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1, x.2.2 + t • δμ)) (δμ dμ) 0)

theorem hasClosureCoordDerivOn_iff {N m₀ : ℕ}
    (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
    (Φ : ClosurePhaseSpaceDual N m₀ → ℝ) (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) :
    HasClosureCoordDerivOn D Φ x dψ dn dμ ↔
      (∀ δψ : ConfigSpaceFunc N,
        HasDerivAt (fun t : ℝ ↦ Φ (x.1 + t • δψ, x.2.1, x.2.2)) (dψ δψ) 0) ∧
      (∀ δn : Module.Dual ℝ (ConfigSpaceFunc N), δn ∈ D →
        HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1 + t • δn, x.2.2)) (δn dn) 0) ∧
      (∀ δμ : MomentDual N 1 m₀,
        HasDerivAt (fun t : ℝ ↦ Φ (x.1, x.2.1, x.2.2 + t • δμ)) (δμ dμ) 0) := Iff.rfl

/-- Restrict `HasClosureCoordDeriv` to a subspace $D \subseteq C^*(Q)$. -/
theorem HasClosureCoordDeriv.toOn {N m₀ : ℕ}
    (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
    {Φ : ClosurePhaseSpaceDual N m₀ → ℝ} {x : ClosurePhaseSpaceDual N m₀}
    {dψ : Module.Dual ℝ (ConfigSpaceFunc N)} {dn : ConfigSpaceFunc N}
    {dμ : SmoothComomentVec N 1 m₀} (h : HasClosureCoordDeriv Φ x dψ dn dμ) :
    HasClosureCoordDerivOn D Φ x dψ dn dμ :=
  ⟨h.1, fun δn _ ↦ h.2.1 δn, h.2.2⟩

/-- Restrict `HasClosureCoordDerivOn` to a smaller subspace $D' \le D$. -/
theorem HasClosureCoordDerivOn.mono {N m₀ : ℕ}
    {D D' : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))} (hle : D' ≤ D)
    {Φ : ClosurePhaseSpaceDual N m₀ → ℝ} {x : ClosurePhaseSpaceDual N m₀}
    {dψ : Module.Dual ℝ (ConfigSpaceFunc N)} {dn : ConfigSpaceFunc N}
    {dμ : SmoothComomentVec N 1 m₀} (h : HasClosureCoordDerivOn D Φ x dψ dn dμ) :
    HasClosureCoordDerivOn D' Φ x dψ dn dμ :=
  ⟨h.1, fun δn hδn ↦ h.2.1 δn (hle hδn), h.2.2⟩

@[simp] theorem hasClosureCoordDerivOn_top_iff {N m₀ : ℕ} (Φ : ClosurePhaseSpaceDual N m₀ → ℝ)
    (x : ClosurePhaseSpaceDual N m₀) (dψ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn : ConfigSpaceFunc N) (dμ : SmoothComomentVec N 1 m₀) :
    HasClosureCoordDerivOn ⊤ Φ x dψ dn dμ ↔ HasClosureCoordDeriv Φ x dψ dn dμ :=
  ⟨fun h ↦ ⟨h.1, fun δn ↦ h.2.1 δn trivial, h.2.2⟩, fun h ↦ h.toOn ⊤⟩

/-- Domain-restricted joint variational derivative on `ClosurePhaseSpaceDual N m₀` over
perturbations with $\delta n \in D$. -/
def HasClosureVariationalDerivOn {N m₀ : ℕ}
    (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
    (Φ : ClosurePhaseSpaceDual N m₀ → ℝ) (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) : Prop :=
  ∀ (δψ : ConfigSpaceFunc N) (δn : Module.Dual ℝ (ConfigSpaceFunc N)), δn ∈ D →
    ∀ (δμ : MomentDual N 1 m₀),
      HasDerivAt (fun t : ℝ ↦ Φ (x + t • (δψ, δn, δμ))) (dψ δψ + δn dn + δμ dμ) 0

theorem hasClosureVariationalDerivOn_iff {N m₀ : ℕ}
    (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
    (Φ : ClosurePhaseSpaceDual N m₀ → ℝ) (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) :
    HasClosureVariationalDerivOn D Φ x dψ dn dμ ↔
      ∀ (δψ : ConfigSpaceFunc N) (δn : Module.Dual ℝ (ConfigSpaceFunc N)), δn ∈ D →
        ∀ (δμ : MomentDual N 1 m₀),
          HasDerivAt (fun t : ℝ ↦ Φ (x + t • (δψ, δn, δμ))) (dψ δψ + δn dn + δμ dμ) 0 := Iff.rfl

/-- Any functional satisfying `HasClosureVariationalDerivOn D` satisfies
`HasClosureCoordDerivOn D`. -/
theorem HasClosureVariationalDerivOn.toCoordDerivOn {N m₀ : ℕ}
    {D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))}
    {Φ : ClosurePhaseSpaceDual N m₀ → ℝ} {x : ClosurePhaseSpaceDual N m₀}
    {dψ : Module.Dual ℝ (ConfigSpaceFunc N)} {dn : ConfigSpaceFunc N}
    {dμ : SmoothComomentVec N 1 m₀} (h : HasClosureVariationalDerivOn D Φ x dψ dn dμ) :
    HasClosureCoordDerivOn D Φ x dψ dn dμ := by
  rw [hasClosureVariationalDerivOn_iff] at h
  exact ⟨fun δψ ↦ by simpa [Prod.add_def, Prod.smul_def] using h δψ 0 D.zero_mem 0,
    fun δn hδn ↦ by simpa [Prod.add_def, Prod.smul_def] using h 0 δn hδn 0,
    fun δμ ↦ by simpa [Prod.add_def, Prod.smul_def] using h 0 0 D.zero_mem δμ⟩

/-- Restrict `HasClosureVariationalDeriv` to a subspace $D \subseteq C^*(Q)$. -/
theorem HasClosureVariationalDeriv.toOn {N m₀ : ℕ}
    (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
    {Φ : ClosurePhaseSpaceDual N m₀ → ℝ} {x : ClosurePhaseSpaceDual N m₀}
    {dψ : Module.Dual ℝ (ConfigSpaceFunc N)} {dn : ConfigSpaceFunc N}
    {dμ : SmoothComomentVec N 1 m₀} (h : HasClosureVariationalDeriv Φ x dψ dn dμ) :
    HasClosureVariationalDerivOn D Φ x dψ dn dμ := by
  rw [hasClosureVariationalDeriv_iff] at h
  exact fun δψ δn _ δμ ↦ h (δψ, δn, δμ)

/-- Restrict `HasClosureVariationalDerivOn` to a smaller subspace $D' \le D$. -/
theorem HasClosureVariationalDerivOn.mono {N m₀ : ℕ}
    {D D' : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))} (hle : D' ≤ D)
    {Φ : ClosurePhaseSpaceDual N m₀ → ℝ} {x : ClosurePhaseSpaceDual N m₀}
    {dψ : Module.Dual ℝ (ConfigSpaceFunc N)} {dn : ConfigSpaceFunc N}
    {dμ : SmoothComomentVec N 1 m₀} (h : HasClosureVariationalDerivOn D Φ x dψ dn dμ) :
    HasClosureVariationalDerivOn D' Φ x dψ dn dμ :=
  fun δψ δn hδn δμ ↦ h δψ δn (hle hδn) δμ

@[simp] theorem hasClosureVariationalDerivOn_top_iff {N m₀ : ℕ}
    (Φ : ClosurePhaseSpaceDual N m₀ → ℝ) (x : ClosurePhaseSpaceDual N m₀)
    (dψ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn : ConfigSpaceFunc N)
    (dμ : SmoothComomentVec N 1 m₀) :
    HasClosureVariationalDerivOn ⊤ Φ x dψ dn dμ ↔ HasClosureVariationalDeriv Φ x dψ dn dμ := by
  rw [hasClosureVariationalDeriv_iff, hasClosureVariationalDerivOn_iff]
  exact ⟨fun h ⟨δψ, δn, δμ⟩ ↦ h δψ δn trivial δμ, fun h δψ δn _ δμ ↦ h (δψ, δn, δμ)⟩

/-- Domain-restricted directional variational derivative predicate on $C^*(P)$ along curves whose
projected density $\pi_*(\gamma(t))$ lifts to a differentiable curve in a normed space $E$ via
$\iota : E \to_{\mathbb{R}} C^*(Q)$. -/
def HasPhaseVariationalDerivOn {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : E →ₗ[ℝ] Module.Dual ℝ (ConfigSpaceFunc N))
    (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) (dF : PhaseSpaceFunc N) : Prop :=
  ∀ (γ : ℝ → Module.Dual ℝ (PhaseSpaceFunc N)) (_ : γ 0 = f)
    (γ' : Module.Dual ℝ (PhaseSpaceFunc N)),
    (∀ u : PhaseSpaceFunc N, HasDerivAt (fun t : ℝ ↦ γ t u) (γ' u) 0) →
    ∀ (νE : ℝ → E) (νE' : E),
      (∀ t : ℝ, pushforwardConfigProj N (γ t) = ι (νE t)) →
      HasDerivAt νE νE' 0 →
      HasDerivAt (fun t : ℝ ↦ F (γ t)) (γ' dF) 0

theorem hasPhaseVariationalDerivOn_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : E →ₗ[ℝ] Module.Dual ℝ (ConfigSpaceFunc N))
    (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ)
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) (dF : PhaseSpaceFunc N) :
    HasPhaseVariationalDerivOn ι F f dF ↔
      ∀ (γ : ℝ → Module.Dual ℝ (PhaseSpaceFunc N)) (_ : γ 0 = f)
        (γ' : Module.Dual ℝ (PhaseSpaceFunc N)),
        (∀ u : PhaseSpaceFunc N, HasDerivAt (fun t : ℝ ↦ γ t u) (γ' u) 0) →
        ∀ (νE : ℝ → E) (νE' : E),
          (∀ t : ℝ, pushforwardConfigProj N (γ t) = ι (νE t)) →
          HasDerivAt νE νE' 0 →
          HasDerivAt (fun t : ℝ ↦ F (γ t)) (γ' dF) 0 := Iff.rfl

/-- Any functional satisfying `HasPhaseVariationalDeriv` also satisfies
`HasPhaseVariationalDerivOn ι`. -/
theorem HasPhaseVariationalDeriv.toOn {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : E →ₗ[ℝ] Module.Dual ℝ (ConfigSpaceFunc N))
    {F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ} {f : Module.Dual ℝ (PhaseSpaceFunc N)}
    {dF : PhaseSpaceFunc N} (h : HasPhaseVariationalDeriv F f dF) :
    HasPhaseVariationalDerivOn ι F f dF := by
  rw [hasPhaseVariationalDeriv_iff] at h
  exact fun γ hγ0 γ' hγ' _ _ _ _ ↦ h γ hγ0 γ' hγ'

/-- Unconditional algebraic Poisson map identity for $\Gamma_{m_0}$ (Theorem 3). -/
theorem theorem3_gammaMomentMap_poisson_bracket_eq {N : ℕ} (m₀ : ℕ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀) (h k : PhaseSpaceFunc N) :
    closurePoissonBracketDual μ (swDerivPsi ψ n (piDualMap m₀ μ) h)
        (swDerivPsi ψ n (piDualMap m₀ μ) k) (swDerivN ψ h) (swDerivN ψ k)
        (momTaylorExtract m₀ (swDerivS ψ h)) (momTaylorExtract m₀ (swDerivS ψ k)) =
      phaseLiePoissonBracket (gammaMomentMap m₀ ψ n μ) h k := by
  rw [closurePoissonBracketDual_apply, ← piDualMap_isPoisson m₀ μ (swDerivS ψ h) (swDerivS ψ k),
    canonicalBracket0Dual_apply, ← fiberCanonicalBracket_apply, gammaMomentMap_def]
  exact scovelWeinstein_poisson_bracket_eq ψ n (piDualMap m₀ μ) h k

/-- Uniqueness of the closure Poisson bracket at $(ψ, n, μ)$ from domain-restricted coordinate
derivatives when $D \subseteq C^*(Q)$ separates points of $C(Q)$. -/
theorem closurePoissonBracketDual_eq_of_coordDerivOn {N m₀ : ℕ}
    (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
    (hD_sep : ∀ σ : ConfigSpaceFunc N, (∀ δn ∈ D, δn σ = 0) → σ = 0)
    (F G : ClosurePhaseSpaceDual N m₀ → ℝ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀)
    (dψ₁ dψ₂ dψ₁' dψ₂' : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn₁ dn₂ dn₁' dn₂' : ConfigSpaceFunc N)
    (dμ₁ dμ₂ dμ₁' dμ₂' : SmoothComomentVec N 1 m₀)
    (hF : HasClosureCoordDerivOn D F (ψ, n, μ) dψ₁ dn₁ dμ₁)
    (hF' : HasClosureCoordDerivOn D F (ψ, n, μ) dψ₁' dn₁' dμ₁')
    (hG : HasClosureCoordDerivOn D G (ψ, n, μ) dψ₂ dn₂ dμ₂)
    (hG' : HasClosureCoordDerivOn D G (ψ, n, μ) dψ₂' dn₂' dμ₂') :
    closurePoissonBracketDual μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      closurePoissonBracketDual μ dψ₁' dψ₂' dn₁' dn₂' dμ₁' dμ₂' := by
  have hdn₁ : dn₁ = dn₁' := by
    rw [← sub_eq_zero]; refine hD_sep _ fun δn hδn ↦ ?_
    rw [map_sub, sub_eq_zero]; exact (hF.2.1 δn hδn).unique (hF'.2.1 δn hδn)
  have hdn₂ : dn₂ = dn₂' := by
    rw [← sub_eq_zero]; refine hD_sep _ fun δn hδn ↦ ?_
    rw [map_sub, sub_eq_zero]; exact (hG.2.1 δn hδn).unique (hG'.2.1 δn hδn)
  have hdψ₁ : dψ₁ = dψ₁' := by ext δψ; exact (hF.1 δψ).unique (hF'.1 δψ)
  have hdψ₂ : dψ₂ = dψ₂' := by ext δψ; exact (hG.1 δψ).unique (hG'.1 δψ)
  let δs (a : SmoothComomentVec N 1 m₀) : MomentDual N 1 m₀ :=
    { toFun := fun C ↦ μ (comomentBracket m₀ C a)
      map_add' := fun _ _ ↦ by simp only [← comomentBracket_def, add_lie, map_add]
      map_smul' := fun _ _ ↦ by
        simp only [← comomentBracket_def, smul_lie, map_smul, RingHom.id_apply] }
  have hdμA := (hF.2.2 (δs dμ₂)).unique (hF'.2.2 _)
  have hdμB := (hG.2.2 (δs dμ₁')).unique (hG'.2.2 _)
  have hdμ_eq : liePoissonMomentBracketDual μ dμ₁ dμ₂ = liePoissonMomentBracketDual μ dμ₁' dμ₂' :=
    by
    change μ (comomentBracket m₀ dμ₁ dμ₂) = μ (comomentBracket m₀ dμ₁' dμ₂) at hdμA
    change μ (comomentBracket m₀ dμ₂ dμ₁') = μ (comomentBracket m₀ dμ₂' dμ₁') at hdμB
    rw [liePoissonMomentBracketDual_apply, liePoissonMomentBracketDual_apply,
      hdμA, ← comomentBracket_def, ← lie_skew _ dμ₂, map_neg, comomentBracket_def, hdμB,
      ← comomentBracket_def, ← lie_skew dμ₂', map_neg, neg_neg, comomentBracket_def]
  rw [closurePoissonBracketDual_apply, closurePoissonBracketDual_apply, hdψ₁, hdψ₂, hdn₁, hdn₂,
    hdμ_eq]

/-- Coordinate-wise variational derivative transfer along $\Gamma_{m_0}$. -/
theorem hasClosureCoordDeriv_gammaPullback {N m₀ : ℕ}
    (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀) (h : PhaseSpaceFunc N)
    (hF : HasPhaseVariationalDeriv F (gammaMomentMap m₀ ψ n μ) h)
    (hτ : HasTauShiftDeriv N ψ n (piDualMap m₀ μ)) :
    HasClosureCoordDeriv (gammaMomentPullback F) (ψ, n, μ)
      (swDerivPsi ψ n (piDualMap m₀ μ) h) (swDerivN ψ h) (momTaylorExtract m₀ (swDerivS ψ h)) := by
  have hsw := hasSWVariationalDeriv_pullback F ψ n (piDualMap m₀ μ) h hF hτ
  rw [hasSWVariationalDeriv_iff] at hsw
  refine ⟨fun δψ ↦ by simpa only [gammaMomentPullback, gammaMomentMap_def] using hsw.1 δψ,
    hsw.2.1, fun δμ ↦ ?_⟩
  have hμ := hsw.2.2 (piDualMap m₀ δμ)
  rwa [show (fun t : ℝ ↦ swPullback F (ψ, n, piDualMap m₀ μ + t • piDualMap m₀ δμ)) =
      fun t ↦ gammaMomentPullback F (ψ, n, μ + t • δμ) from funext fun t ↦ by
    change F (scovelWeinsteinPhaseMap N ψ n (piDualMap m₀ μ + t • piDualMap m₀ δμ)) =
      F (scovelWeinsteinPhaseMap N ψ n (piDualMap m₀ (μ + t • δμ)))
    rw [map_add, map_smul], piDualMap_apply] at hμ

private def compTauShiftLM' {N : ℕ} (ψ : ConfigSpaceFunc N) :
    PhaseSpaceFunc N →ₗ[ℝ] PhaseSpaceFunc N where
  toFun u := u.compDiffeo (tauShift ψ)
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl

/-- Domain-restricted coordinate-wise variational derivative transfer along $\Gamma_{m_0}$ for
functionals satisfying `HasPhaseVariationalDerivOn ι`. -/
theorem hasClosureCoordDerivOn_gammaPullback {N m₀ : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : E →ₗ[ℝ] Module.Dual ℝ (ConfigSpaceFunc N))
    (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ) (ψ : ConfigSpaceFunc N)
    (x₀ : E) (μ : MomentDual N 1 m₀) (h : PhaseSpaceFunc N)
    (hF : HasPhaseVariationalDerivOn ι F (gammaMomentMap m₀ ψ (ι x₀) μ) h)
    (hτ : HasTauShiftDeriv N ψ (ι x₀) (piDualMap m₀ μ)) :
    HasClosureCoordDerivOn (LinearMap.range ι) (gammaMomentPullback F) (ψ, ι x₀, μ)
      (swDerivPsi ψ (ι x₀) (piDualMap m₀ μ) h) (swDerivN ψ h)
      (momTaylorExtract m₀ (swDerivS ψ h)) := by
  rw [hasTauShiftDeriv_iff] at hτ
  refine ⟨fun δψ ↦ ?_, fun δn hδn ↦ ?_, fun δμ ↦ ?_⟩
  · refine hF (fun t ↦ gammaMomentMap m₀ (ψ + t • δψ) (ι x₀) μ) (by simp)
      { toFun := fun u ↦ swDerivPsi ψ (ι x₀) (piDualMap m₀ μ) u δψ
        map_add' := fun _ _ ↦ by simp only [swDerivPsi_apply, add_lie, map_add]
        map_smul' := fun _ _ ↦ by simp [swDerivPsi_apply, smul_lie, map_smul] }
      (hτ δψ) (fun _ ↦ x₀) 0 (fun t ↦ pushforwardConfigProj_gammaMomentMap _ _ _)
      (hasDerivAt_const 0 x₀)
  · rcases hδn with ⟨v, rfl⟩
    let L : Module.Dual ℝ (PhaseSpaceFunc N) :=
      (ι v).comp ((zeroSectionRestrictLM N).comp (compTauShiftLM' ψ))
    have hL (t : ℝ) (u : PhaseSpaceFunc N) :
        gammaMomentMap m₀ ψ (ι x₀ + t • ι v) μ u =
          gammaMomentMap m₀ ψ (ι x₀) μ u + t * L u := by
      simp [gammaMomentMap_def, scovelWeinsteinPhaseMap_apply, L, compTauShiftLM']; ring
    simpa [L, compTauShiftLM', swDerivN_def] using
      hF (fun t ↦ gammaMomentMap m₀ ψ (ι x₀ + t • ι v) μ) (by simp) L
        (fun u ↦ by simpa [hL] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (L u)).const_add (gammaMomentMap m₀ ψ (ι x₀) μ u))
        (fun t ↦ x₀ + t • v) v (fun t ↦ by
          rw [pushforwardConfigProj_gammaMomentMap, map_add, map_smul])
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀)
  · let L : Module.Dual ℝ (PhaseSpaceFunc N) :=
      (piDualMap m₀ δμ).comp ((isostaticPartLM N).comp (compTauShiftLM' ψ))
    have hL (t : ℝ) (u : PhaseSpaceFunc N) :
        gammaMomentMap m₀ ψ (ι x₀) (μ + t • δμ) u =
          gammaMomentMap m₀ ψ (ι x₀) μ u + t * L u := by
      simp [gammaMomentMap_def, scovelWeinsteinPhaseMap_apply, L, compTauShiftLM']; ring
    simpa [L, compTauShiftLM', swDerivS_def, piDualMap_apply] using
      hF (fun t ↦ gammaMomentMap m₀ ψ (ι x₀) (μ + t • δμ)) (by simp) L
        (fun u ↦ by simpa [hL] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (L u)).const_add (gammaMomentMap m₀ ψ (ι x₀) μ u))
        (fun _ ↦ x₀) 0 (fun t ↦ pushforwardConfigProj_gammaMomentMap _ _ _)
        (hasDerivAt_const 0 x₀)

private theorem contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private theorem compDiffeo_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → PhaseSpaceFunc N) (Φ : PhaseDiffeo N) :
    (∑ a ∈ s, f a).compDiffeo Φ = ∑ a ∈ s, (f a).compDiffeo Φ := by
  ext z; simp only [PhaseSpaceFunc.compDiffeo_apply, phaseSpaceFunc_sum_apply]

private theorem prod_sub_mul_eq_powerset {k : ℕ} (a b : Fin k → ℝ) (t : ℝ) :
    (∏ i : Fin k, (a i - t * b i)) = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      t ^ S.card * ((-1 : ℝ) ^ S.card * (∏ i ∈ S, b i) * (∏ j ∈ Finset.univ \ S, a j)) := by
  rw [show (∏ i : Fin k, (a i - t * b i)) = ∏ i : Fin k, (-(t * b i) + a i) from
      Finset.prod_congr rfl fun i _ ↦ by ring, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp_rw [show ∀ i : Fin k, -(t * b i) = t * ((-1 : ℝ) * b i) from fun i ↦ by ring,
    Finset.prod_mul_distrib, Finset.prod_const]; ring

private def shiftCoeffHomogPhase {N k : ℕ} (ψ δψ : ConfigSpaceFunc N)
    (C : SmoothComoment N k) (S : Finset (Fin k)) : PhaseSpaceFunc N :=
  PhaseSpaceFunc.ofContDiff (fun z ↦ ∑ idx : Fin k → Fin N, (-1 : ℝ) ^ S.card *
      (∏ i ∈ S, configGrad δψ z.1 (idx i)) *
      (∏ j ∈ Finset.univ \ S, (z.2 (idx j) - configGrad ψ z.1 (idx j))) * C idx z.1)
    (ContDiff.sum fun idx _ ↦ (((contDiff_const.mul (contDiff_finset_prod S fun i _ ↦
      (δψ.contDiff_configGrad_apply (idx i)).comp contDiff_fst)).mul
      (contDiff_finset_prod (Finset.univ \ S) fun j _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
          (idx j)).contDiff.comp contDiff_snd).sub
        ((ψ.contDiff_configGrad_apply (idx j)).comp contDiff_fst))).mul
      ((C.contDiff idx).comp contDiff_fst)))

private theorem compDiffeo_tauShift_homogMomPoly {N k : ℕ} (ψ δψ : ConfigSpaceFunc N)
    (C : SmoothComoment N k) (t : ℝ) : (homogMomPoly C).compDiffeo (tauShift (ψ + t • δψ)) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        t ^ S.card • shiftCoeffHomogPhase ψ δψ C S := by
  ext z; rw [PhaseSpaceFunc.compDiffeo_apply, tauShift_apply, homogMomPoly_apply,
    phaseSpaceFunc_sum_apply]
  have hgrad (i : Fin N) : z.2 i - configGrad (ψ + t • δψ) z.1 i =
      (z.2 i - configGrad ψ z.1 i) - t * configGrad δψ z.1 i := by
    have h1 : ((ψ + t • δψ : ConfigSpaceFunc N) : ConfigSpace N → ℝ) =
        (ψ : ConfigSpace N → ℝ) + ((t • δψ : ConfigSpaceFunc N) : ConfigSpace N → ℝ) := rfl
    have h2 : ((t • δψ : ConfigSpaceFunc N) : ConfigSpace N → ℝ) =
        t • (δψ : ConfigSpace N → ℝ) := rfl
    rw [h1, configGrad_add, h2, configGrad_smul]; simp [smul_eq_mul]; ring
  simp_rw [Pi.sub_apply, hgrad, prod_sub_mul_eq_powerset, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [PhaseSpaceFunc.smul_apply, shiftCoeffHomogPhase, PhaseSpaceFunc.ofContDiff_apply,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun idx _ ↦ by ring

private theorem hasDerivAt_gammaMomentMap_of_poly {N m₀ : ℕ} {ι : Type*} (s : Finset ι)
    (deg : ι → ℕ) (P : ι → PhaseSpaceFunc N) (u : PhaseSpaceFunc N)
    (ψ δψ : ConfigSpaceFunc N) (n δn : Module.Dual ℝ (ConfigSpaceFunc N))
    (μ δμ : MomentDual N 1 m₀)
    (hu : ∀ t : ℝ, u.compDiffeo (tauShift (ψ + t • δψ)) = ∑ a ∈ s, t ^ deg a • P a) :
    HasDerivAt (fun t : ℝ ↦ gammaMomentMap m₀ (ψ + t • δψ) (n + t • δn) (μ + t • δμ) u)
      (swDerivPsi ψ n (piDualMap m₀ μ) u δψ + δn (swDerivN ψ u) +
        δμ (momTaylorExtract m₀ (swDerivS ψ u))) 0 := by
  classical
  have hd_pow (d : ℕ) (c : ℝ) :
      HasDerivAt (fun t : ℝ ↦ t ^ d * c) (if d = 1 then c else 0) 0 :=
    ((hasDerivAt_pow d 0).mul_const c).congr_deriv (by obtain _ | _ | _ := d <;> simp)
  have hP0 : u.compDiffeo (tauShift ψ) = ∑ a ∈ s, (if deg a = 0 then P a else 0) := by
    have h0 := hu 0; rw [zero_smul, add_zero] at h0; rw [h0]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hda : deg a = 0 <;> simp [hda]
  have hP1 : ⁅u, pullbackConfig δψ⁆.compDiffeo (tauShift ψ) =
      ∑ a ∈ s, (if deg a = 1 then P a else 0) := by
    ext z; rw [phaseSpaceFunc_sum_apply]
    refine (hasDerivAt_comp_tauShift_perturbation ψ δψ u z).unique ?_
    rw [show (fun t : ℝ ↦ u.compDiffeo (tauShift (ψ + t • δψ)) z) =
        fun t ↦ ∑ a ∈ s, t ^ deg a * P a z from
      funext fun t ↦ by rw [hu t, phaseSpaceFunc_sum_apply]; rfl]
    exact HasDerivAt.fun_sum fun a _ ↦ (hd_pow (deg a) (P a z)).congr_deriv
      (by by_cases hda : deg a = 1 <;> simp [hda])
  let L0 (a : ι) := n (zeroSectionRestrictLM N (P a)) + piDualMap m₀ μ (isostaticPartLM N (P a))
  let L1 (a : ι) := δn (zeroSectionRestrictLM N (P a)) + piDualMap m₀ δμ (isostaticPartLM N (P a))
  have hpoly : (fun t : ℝ ↦ gammaMomentMap m₀ (ψ + t • δψ) (n + t • δn) (μ + t • δμ) u) =
      fun t : ℝ ↦ (∑ a ∈ s, t ^ deg a * L0 a) + ∑ a ∈ s, t ^ (deg a + 1) * L1 a :=
    funext fun t ↦ by
      rw [gammaMomentMap_def, scovelWeinsteinPhaseMap_apply, hu t, map_add, map_smul]
      simp only [map_sum, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, L0, L1,
        mul_add, Finset.sum_add_distrib]
      simp_rw [show ∀ (d : ℕ) (x : ℝ), t ^ d * (t * x) = t ^ (d + 1) * x from fun d x ↦ by
        rw [pow_succ]; ring]; ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ ∑ a ∈ s, t ^ deg a * L0 a)
      (swDerivPsi ψ n (piDualMap m₀ μ) u δψ) 0 := by
    refine (HasDerivAt.fun_sum fun a _ ↦ hd_pow (deg a) (L0 a)).congr_deriv ?_
    rw [swDerivPsi_apply, scovelWeinsteinPhaseMap_apply, hP1]
    simp only [map_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [L0]
  have hd2 : HasDerivAt (fun t : ℝ ↦ ∑ a ∈ s, t ^ (deg a + 1) * L1 a)
      (δn (swDerivN ψ u) + δμ (momTaylorExtract m₀ (swDerivS ψ u))) 0 := by
    refine (HasDerivAt.fun_sum fun a _ ↦ hd_pow (deg a + 1) (L1 a)).congr_deriv ?_
    rw [swDerivN_def, swDerivS_def, hP0, ← piDualMap_apply]
    simp only [map_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hda : deg a = 0 <;> simp [hda, L1]
  rw [hpoly]; exact (hd1.add hd2).congr_deriv (by ring)

/-- Directional derivative of $\Gamma_{m_0}(\psi + t\,\delta\psi, n + t\,\delta n,
\mu + t\,\delta\mu)$ evaluated against any homogeneous momentum polynomial `homogMomPoly C`. -/
theorem hasDerivAt_gammaMomentMap_homogMomPoly {N m₀ k : ℕ} (C : SmoothComoment N k)
    (ψ δψ : ConfigSpaceFunc N) (n δn : Module.Dual ℝ (ConfigSpaceFunc N))
    (μ δμ : MomentDual N 1 m₀) : HasDerivAt
      (fun t : ℝ ↦
        gammaMomentMap m₀ (ψ + t • δψ) (n + t • δn) (μ + t • δμ) (homogMomPoly C))
      (swDerivPsi ψ n (piDualMap m₀ μ) (homogMomPoly C) δψ + δn (swDerivN ψ (homogMomPoly C)) +
        δμ (momTaylorExtract m₀ (swDerivS ψ (homogMomPoly C)))) 0 :=
  hasDerivAt_gammaMomentMap_of_poly _ Finset.card (shiftCoeffHomogPhase ψ δψ C) (homogMomPoly C)
    ψ δψ n δn μ δμ (compDiffeo_tauShift_homogMomPoly ψ δψ C)

private theorem hasDerivAt_gammaMomentMap_momPolyEmbed {N m₀ n₁ n₂ : ℕ}
    (C : SmoothComomentVec N n₁ n₂) (ψ δψ : ConfigSpaceFunc N)
    (n δn : Module.Dual ℝ (ConfigSpaceFunc N)) (μ δμ : MomentDual N 1 m₀) : HasDerivAt
      (fun t : ℝ ↦
        gammaMomentMap m₀ (ψ + t • δψ) (n + t • δn) (μ + t • δμ) (momPolyEmbed n₁ n₂ C))
      (swDerivPsi ψ n (piDualMap m₀ μ) (momPolyEmbed n₁ n₂ C) δψ +
        δn (swDerivN ψ (momPolyEmbed n₁ n₂ C)) +
        δμ (momTaylorExtract m₀ (swDerivS ψ (momPolyEmbed n₁ n₂ C)))) 0 := by
  rw [show (fun t : ℝ ↦
      gammaMomentMap m₀ (ψ + t • δψ) (n + t • δn) (μ + t • δμ) (momPolyEmbed n₁ n₂ C)) =
      fun t ↦ ∑ k : Finset.Icc n₁ n₂,
        gammaMomentMap m₀ (ψ + t • δψ) (n + t • δn) (μ + t • δμ) (homogMomPoly (C k)) from
      funext fun t ↦ by rw [momPolyEmbed_eq_sum, map_sum]]
  refine (HasDerivAt.fun_sum fun k _ ↦
    hasDerivAt_gammaMomentMap_homogMomPoly (C k) ψ δψ n δn μ δμ).congr_deriv ?_
  rw [momPolyEmbed_eq_sum]; simp only [swDerivPsi_apply, swDerivN_def, swDerivS_def,
    compDiffeo_sum, sum_lie, map_sum, Finset.sum_add_distrib]

/-- Variational derivative transfer along $\Gamma_{m_0}$ for functionals of momentum polynomials
$u_j \in \mathrm{range}(I_0^{d_j})$. -/
theorem hasClosureVariationalDeriv_gammaPullback {N m₀ r : ℕ}
    (F : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ) (Φ : (Fin r → ℝ) → ℝ)
    (d : Fin r → ℕ) (C : ∀ j : Fin r, SmoothComomentVec N 0 (d j))
    (ψ : ConfigSpaceFunc N) (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀)
    (hF_eq : ∀ f, F f = Φ (fun j ↦ f (momPolyEmbed 0 (d j) (C j))))
    (hΦ : DifferentiableAt ℝ Φ (fun j ↦ gammaMomentMap m₀ ψ n μ (momPolyEmbed 0 (d j) (C j)))) :
    let u : Fin r → PhaseSpaceFunc N := fun j ↦ momPolyEmbed 0 (d j) (C j)
    let h : PhaseSpaceFunc N := ∑ j : Fin r,
      fderiv ℝ Φ (fun i ↦ gammaMomentMap m₀ ψ n μ (u i)) (Pi.single j 1) • u j
    HasPhaseVariationalDeriv F (gammaMomentMap m₀ ψ n μ) h ∧
    HasClosureVariationalDeriv (gammaMomentPullback F) (ψ, n, μ)
      (swDerivPsi ψ n (piDualMap m₀ μ) h) (swDerivN ψ h)
      (momTaylorExtract m₀ (swDerivS ψ h)) := by
  intro u h
  refine ⟨by rw [show F = fun f ↦ Φ (fun j ↦ f (u j)) from funext hF_eq]
             exact hasPhaseVariationalDeriv_of_fderiv Φ u (gammaMomentMap m₀ ψ n μ) hΦ, ?_⟩
  rw [hasClosureVariationalDeriv_iff]; rintro ⟨δψ, δn, δμ⟩
  rw [show (fun t : ℝ ↦ gammaMomentPullback F ((ψ, n, μ) + t • (δψ, δn, δμ))) = fun t ↦
      Φ (fun j ↦ gammaMomentMap m₀ (ψ + t • δψ) (n + t • δn) (μ + t • δμ) (u j)) from
    funext fun t ↦ by simp only [gammaMomentPullback, hF_eq]; rfl]
  have h0 : (fun j : Fin r ↦ gammaMomentMap m₀ (ψ + (0 : ℝ) • δψ) (n + (0 : ℝ) • δn)
      (μ + (0 : ℝ) • δμ) (u j)) = fun j ↦ gammaMomentMap m₀ ψ n μ (u j) := by simp
  refine ((h0 ▸ hΦ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun j ↦
    hasDerivAt_gammaMomentMap_momPolyEmbed (C j) ψ δψ n δn μ δμ)).congr_deriv ?_
  rw [h0, show (fun j : Fin r ↦ swDerivPsi ψ n (piDualMap m₀ μ) (u j) δψ +
        δn (swDerivN ψ (u j)) + δμ (momTaylorExtract m₀ (swDerivS ψ (u j)))) = ∑ j : Fin r,
      (swDerivPsi ψ n (piDualMap m₀ μ) (u j) δψ + δn (swDerivN ψ (u j)) +
        δμ (momTaylorExtract m₀ (swDerivS ψ (u j)))) • Pi.single j (1 : ℝ) from
    funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
  have hcs (c : ℝ) (f : PhaseSpaceFunc N) (Φd : PhaseDiffeo N) :
      (c • f).compDiffeo Φd = c • f.compDiffeo Φd := by ext z; rfl
  simp only [map_sum, map_smul, smul_eq_mul, h, swDerivPsi_apply, swDerivN_def, swDerivS_def,
    compDiffeo_sum, hcs, sum_lie, smul_lie, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Coordinate-wise Theorem 3 (`\label{thm:sw_map_for_moments}`) for $\Gamma_{m_0}$. -/
theorem theorem3_sw_map_for_moments_coord {N m₀ : ℕ}
    (F G : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀)
    (h k : PhaseSpaceFunc N) (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn₁ dn₂ : ConfigSpaceFunc N) (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀)
    (hF : HasPhaseVariationalDeriv F (gammaMomentMap m₀ ψ n μ) h)
    (hG : HasPhaseVariationalDeriv G (gammaMomentMap m₀ ψ n μ) k)
    (hτ : HasTauShiftDeriv N ψ n (piDualMap m₀ μ))
    (hF_pb : HasClosureCoordDeriv (gammaMomentPullback F) (ψ, n, μ) dψ₁ dn₁ dμ₁)
    (hG_pb : HasClosureCoordDeriv (gammaMomentPullback G) (ψ, n, μ) dψ₂ dn₂ dμ₂) :
    closurePoissonBracketDual μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      phaseLiePoissonBracket (gammaMomentMap m₀ ψ n μ) h k := by
  rw [closurePoissonBracketDual_eq_of_coordDerivOn ⊤
      (fun σ hσ ↦ by ext q; simpa [diracConfigDual_apply] using hσ (diracConfigDual q) trivial)
      (gammaMomentPullback F) (gammaMomentPullback G) ψ n μ
      dψ₁ dψ₂ _ _ dn₁ dn₂ _ _ dμ₁ dμ₂ _ _
      (hF_pb.toOn ⊤) ((hasClosureCoordDeriv_gammaPullback F ψ n μ h hF hτ).toOn ⊤)
      (hG_pb.toOn ⊤) ((hasClosureCoordDeriv_gammaPullback G ψ n μ k hG hτ).toOn ⊤)]
  exact theorem3_gammaMomentMap_poisson_bracket_eq m₀ ψ n μ h k

/-- **Theorem 3 (`\label{thm:sw_map_for_moments}`)**: $\Gamma_{m_0}$ is a Poisson map
from $(P_{m_0}, \{\cdot, \cdot\}_{m_0})$ to $(C^*(P), \{\cdot, \cdot\}_{C^*(P)})$. -/
theorem theorem3_sw_map_for_moments {N m₀ : ℕ}
    (F G : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ) (ψ : ConfigSpaceFunc N)
    (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀)
    (h k : PhaseSpaceFunc N) (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn₁ dn₂ : ConfigSpaceFunc N) (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀)
    (hF : HasPhaseVariationalDeriv F (gammaMomentMap m₀ ψ n μ) h)
    (hG : HasPhaseVariationalDeriv G (gammaMomentMap m₀ ψ n μ) k)
    (hτ : HasTauShiftDeriv N ψ n (piDualMap m₀ μ))
    (hF_pb : HasClosureVariationalDeriv (gammaMomentPullback F) (ψ, n, μ) dψ₁ dn₁ dμ₁)
    (hG_pb : HasClosureVariationalDeriv (gammaMomentPullback G) (ψ, n, μ) dψ₂ dn₂ dμ₂) :
    closurePoissonBracketDual μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      phaseLiePoissonBracket (gammaMomentMap m₀ ψ n μ) h k :=
  theorem3_sw_map_for_moments_coord F G ψ n μ h k dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ hF hG hτ
    hF_pb.toCoordDeriv hG_pb.toCoordDeriv

/-- Domain-restricted Theorem 3 (`\label{thm:sw_map_for_moments}`) for $\Gamma_{m_0}$ when
$\iota : E \to_{\mathbb{R}} C^*(Q)$ separates points of $C(Q)$. -/
theorem theorem3_sw_map_for_moments_coord_on {N m₀ : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : E →ₗ[ℝ] Module.Dual ℝ (ConfigSpaceFunc N))
    (hι_sep : ∀ σ : ConfigSpaceFunc N, (∀ x : E, ι x σ = 0) → σ = 0)
    (F G : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ) (ψ : ConfigSpaceFunc N)
    (x₀ : E) (μ : MomentDual N 1 m₀)
    (h k : PhaseSpaceFunc N) (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N))
    (dn₁ dn₂ : ConfigSpaceFunc N) (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀)
    (hF : HasPhaseVariationalDerivOn ι F (gammaMomentMap m₀ ψ (ι x₀) μ) h)
    (hG : HasPhaseVariationalDerivOn ι G (gammaMomentMap m₀ ψ (ι x₀) μ) k)
    (hτ : HasTauShiftDeriv N ψ (ι x₀) (piDualMap m₀ μ))
    (hF_pb : HasClosureCoordDerivOn (LinearMap.range ι) (gammaMomentPullback F)
      (ψ, ι x₀, μ) dψ₁ dn₁ dμ₁)
    (hG_pb : HasClosureCoordDerivOn (LinearMap.range ι) (gammaMomentPullback G)
      (ψ, ι x₀, μ) dψ₂ dn₂ dμ₂) :
    closurePoissonBracketDual μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      phaseLiePoissonBracket (gammaMomentMap m₀ ψ (ι x₀) μ) h k := by
  have hD_sep : ∀ σ : ConfigSpaceFunc N, (∀ δn ∈ LinearMap.range ι, δn σ = 0) → σ = 0 :=
    fun σ hσ ↦ hι_sep σ fun x ↦ hσ (ι x) (LinearMap.mem_range_self ι x)
  rw [closurePoissonBracketDual_eq_of_coordDerivOn (LinearMap.range ι) hD_sep
      (gammaMomentPullback F) (gammaMomentPullback G) ψ (ι x₀) μ
      dψ₁ dψ₂ _ _ dn₁ dn₂ _ _ dμ₁ dμ₂ _ _ hF_pb
      (hasClosureCoordDerivOn_gammaPullback ι F ψ x₀ μ h hF hτ) hG_pb
      (hasClosureCoordDerivOn_gammaPullback ι G ψ x₀ μ k hG hτ)]
  exact theorem3_gammaMomentMap_poisson_bracket_eq m₀ ψ (ι x₀) μ h k

end Papers.arxiv_2308_02733

end
