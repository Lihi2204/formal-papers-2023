module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Alexopoulos, Bryn Davies,
   "Topologically protected modes in dispersive materials: the case of undamped systems",
   arXiv:2311.05998, https://arxiv.org/abs/2311.05998. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05998.Defs
public import Papers.arxiv_2311_05998.MirrorSymmetry
public import Papers.arxiv_2311_05998.InterfaceExistence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bulk–Edge Correspondence Theorem for Dispersive Media

End-to-end bulk–edge correspondence (Theorem 3.13) of Alexopoulos and
Davies (`arXiv:2311.05998`) for flux-continuous piecewise-`C¹` Helmholtz wavefields and the
classical `(u, u')` interface gluing specialization.

## Main definitions

* `Papers.arxiv_2311_05998.HasFluxInterfaceGluing`

## Main results

* `Papers.arxiv_2311_05998.flux_gluing_iff`, `Papers.arxiv_2311_05998.IsBlochEigenmode.toFlux`,
  `Papers.arxiv_2311_05998.fluxBloch_val_or_flux_ne_zero`,
  `Papers.arxiv_2311_05998.flux_edge_boundary_vanishing`
* `Papers.arxiv_2311_05998.fluxImpedancePlus_endpoint_limits_of_helmholtz`,
  `Papers.arxiv_2311_05998.fluxImpedanceMinus_endpoint_limits_of_helmholtz`
* `Papers.arxiv_2311_05998.flux_no_interface_mode_of_bulkIndex_sum_ne_zero`,
  `Papers.arxiv_2311_05998.flux_existsUnique_interface_mode_of_bulkIndex_sum_eq_zero`,
  `Papers.arxiv_2311_05998.no_interface_mode_of_bulkIndex_sum_ne_zero`,
  `Papers.arxiv_2311_05998.existsUnique_interface_mode_of_bulkIndex_sum_eq_zero`,
  `Papers.arxiv_2311_05998.no_interface_gluing_of_bulkIndex_sum_ne_zero`,
  `Papers.arxiv_2311_05998.existsUnique_interface_gluing_of_bulkIndex_sum_eq_zero`

## References

- K. Alexopoulos and B. Davies, *Topologically protected modes in dispersive materials: the case
  of undamped systems*, `arXiv:2311.05998`, Section 3.5.3.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_05998

/-! ### Flux Interface Gluing and Bloch-to-Flux Conversion -/

/-- Flux-form continuity of the wavefield and normal flux across an interface `x₀` when the left
pair `(u_A, v_A)` and right pair `(u_B, v_B)` are scaled by `c_A` and `c_B`. -/
def HasFluxInterfaceGluing (u_A v_A u_B v_B : ℝ → ℝ) (x₀ c_A c_B : ℝ) : Prop :=
  c_A * ConservationLaw.leftLimit u_A x₀ = c_B * ConservationLaw.rightLimit u_B x₀ ∧
    c_A * ConservationLaw.leftLimit v_A x₀ = c_B * ConservationLaw.rightLimit v_B x₀

/-- Characterization of `HasFluxInterfaceGluing`. -/
@[grind =]
theorem hasFluxInterfaceGluing_iff (u_A v_A u_B v_B : ℝ → ℝ) (x₀ c_A c_B : ℝ) :
    HasFluxInterfaceGluing u_A v_A u_B v_B x₀ c_A c_B ↔
      c_A * ConservationLaw.leftLimit u_A x₀ = c_B * ConservationLaw.rightLimit u_B x₀ ∧
        c_A * ConservationLaw.leftLimit v_A x₀ = c_B * ConservationLaw.rightLimit v_B x₀ :=
  Iff.rfl

private theorem flux_gluing_nonzero_of_eq_zero {u_A v_A u_B v_B : ℝ → ℝ} {x₀ : ℝ}
    (hvA : ConservationLaw.leftLimit v_A x₀ ≠ 0) (hvB : ConservationLaw.rightLimit v_B x₀ ≠ 0)
    (hz : -(ConservationLaw.leftLimit u_A x₀ / ConservationLaw.leftLimit v_A x₀) +
      ConservationLaw.rightLimit u_B x₀ / ConservationLaw.rightLimit v_B x₀ = 0) :
    ∃ c_A c_B : ℝ, c_A ≠ 0 ∧ c_B ≠ 0 ∧ HasFluxInterfaceGluing u_A v_A u_B v_B x₀ c_A c_B := by
  set uL := ConservationLaw.leftLimit u_A x₀; set fL := ConservationLaw.leftLimit v_A x₀
  set uR := ConservationLaw.rightLimit u_B x₀; set fR := ConservationLaw.rightLimit v_B x₀
  have hdiv : (uR * fL - uL * fR) / (fL * fR) = 0 := by
    rwa [show (uR * fL - uL * fR) / (fL * fR) = -(uL / fL) + uR / fR by field_simp [hvA, hvB]; ring]
  have hcross : uL * fR = uR * fL := by
    linarith [(div_eq_zero_iff.mp hdiv).resolve_right (mul_ne_zero hvA hvB)]
  exact ⟨fR, fL, hvB, hvA, (hasFluxInterfaceGluing_iff _ _ _ _ _ _ _).mpr
    ⟨by rw [mul_comm fR, mul_comm fL]; exact hcross, mul_comm fR fL⟩⟩

/-- Nontrivial flux interface gluing holds if and only if the left and right flux surface
impedances sum to zero. -/
theorem flux_gluing_iff {u_A v_A u_B v_B : ℝ → ℝ} {x₀ : ℝ}
    (hvA : ConservationLaw.leftLimit v_A x₀ ≠ 0) (hvB : ConservationLaw.rightLimit v_B x₀ ≠ 0) :
    (∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧
        HasFluxInterfaceGluing u_A v_A u_B v_B x₀ c_A c_B) ↔
      -(ConservationLaw.leftLimit u_A x₀ / ConservationLaw.leftLimit v_A x₀) +
        ConservationLaw.rightLimit u_B x₀ / ConservationLaw.rightLimit v_B x₀ = 0 := by
  constructor
  · rintro ⟨c_A, c_B, hc, hu, hf⟩
    set uL := ConservationLaw.leftLimit u_A x₀; set fL := ConservationLaw.leftLimit v_A x₀
    set uR := ConservationLaw.rightLimit u_B x₀; set fR := ConservationLaw.rightLimit v_B x₀
    have hcross : uL * fR = uR * fL := hc.elim
      (fun hcA ↦ mul_left_cancel₀ hcA (by linear_combination fR * hu - uR * hf))
      (fun hcB ↦ mul_left_cancel₀ hcB (by linear_combination fL * hu - uL * hf))
    rw [show -(uL / fL) + uR / fR = (uR * fL - uL * fR) / (fL * fR) by
      field_simp [hvA, hvB]; ring, hcross, sub_self, zero_div]
  · intro hz; obtain ⟨c_A, c_B, hcA, _, hgl⟩ := flux_gluing_nonzero_of_eq_zero hvA hvB hz
    exact ⟨c_A, c_B, Or.inl hcA, hgl⟩

/-- When `v_A = (1 / ε₁ ω) u_A'` and `v_B = (1 / ε₁ ω) u_B'` with derivatives continuous at `x₀`,
`HasFluxInterfaceGluing` coincides with `HasInterfaceGluing`. -/
theorem hasFluxInterfaceGluing_iff_hasInterfaceGluing
    {ε₁ : ℝ → ℝ} {u_A v_A u_A' u_B v_B u_B' : ℝ → ℝ} {x₀ ω c_A c_B : ℝ}
    (hvA : ∀ x : ℝ, v_A x = (1 / ε₁ ω) * u_A' x) (hvB : ∀ x : ℝ, v_B x = (1 / ε₁ ω) * u_B' x)
    (huA' : ContinuousAt u_A' x₀) (huB' : ContinuousAt u_B' x₀) :
    HasFluxInterfaceGluing u_A v_A u_B v_B x₀ c_A c_B ↔
      HasInterfaceGluing ε₁ u_A u_A' u_B u_B' x₀ ω c_A c_B := by
  have hL : ConservationLaw.leftLimit v_A x₀ = (1 / ε₁ ω) * ConservationLaw.leftLimit u_A' x₀ := by
    rw [ConservationLaw.leftLimit_eq_of_continuousAt huA']
    exact ConservationLaw.leftLimit_eq_of_tendsto (by
      simpa only [funext hvA] using
        (huA'.const_mul (1 / ε₁ ω)).tendsto.mono_left nhdsWithin_le_nhds)
  have hR : ConservationLaw.rightLimit v_B x₀ =
      (1 / ε₁ ω) * ConservationLaw.rightLimit u_B' x₀ := by
    rw [ConservationLaw.rightLimit_eq_of_continuousAt huB']
    exact ConservationLaw.rightLimit_eq_of_tendsto (by
      simpa only [funext hvB] using
        (huB'.const_mul (1 / ε₁ ω)).tendsto.mono_left nhdsWithin_le_nhds)
  rw [hasFluxInterfaceGluing_iff, hasInterfaceGluing_iff, hL, hR]

/-- A classical `C¹`-flux Bloch eigenmode `(u, u')` over a `1`-periodic permittivity `ε(·, ω)`
yields a flux-continuous eigenmode `(u, (1 / ε) u')` with empty interface set `∅`. -/
theorem IsBlochEigenmode.toFlux {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {lam : ℂ} {u u' : ℝ → ℂ}
    (hu : IsBlochEigenmode μ₀ ε κ ω lam u u') (hε_per : ∀ x : ℝ, ε (x + 1) ω = ε x ω) :
    IsFluxBlochEigenmode μ₀ ε ∅ κ ω lam u (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) := by
  rw [isBlochEigenmode_def] at hu
  obtain ⟨hμ₀, hε_ne, hne, hu_d, hv_d, hqp, heig⟩ := hu
  have hμ₀C : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀
  rw [isFluxBlochEigenmode_def]
  refine ⟨hμ₀, fun x _ ↦ hε_ne x, hne,
    continuous_iff_continuousAt.mpr fun x ↦ (hu_d x).continuousAt,
    continuous_iff_continuousAt.mpr fun x ↦ (hv_d x).continuousAt, fun x _ ↦ ?_, fun x _ ↦ ?_, ?_⟩
  · have hεC : (ε x ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hε_ne x)
    exact (hu_d x).congr_deriv (by push_cast; field_simp [hεC])
  · have he := heig x; rw [helmholtzOp_apply] at he
    have hmul := congrArg ((μ₀ : ℂ) * ·) he
    have hcan : (μ₀ : ℂ) * (-(1 / (μ₀ : ℂ)) * deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x) =
        -deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x := by field_simp [hμ₀C]
    exact (show deriv (fun y ↦ ((1 / ε y ω : ℝ) : ℂ) * u' y) x = -(μ₀ : ℂ) * lam * u x by
      linear_combination -(hcan.symm.trans hmul)) ▸ (hv_d x).hasDerivAt
  · rw [isQuasiPeriodic_def] at hqp ⊢
    exact fun x ↦ ⟨(hqp x).1, by rw [hε_per x, (hqp x).2]; ring⟩

/-! ### Flux Mirror Symmetry, Piecewise Gronwall Uniqueness, and Boundary Vanishing -/

/-- Reflecting a `κ`-quasiperiodic flux eigenmode `(u, v)` yields a `(-κ)`-quasiperiodic flux
eigenmode `(𝒫 u, -𝒫 v)` with the same eigenvalue. -/
theorem isFluxBlochEigenmode_parityOp {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {S : Set ℝ} {lam : ℂ}
    {u v : ℝ → ℂ} (hε : IsSymmetricCellFn (fun y ↦ ε y ω))
    (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S) (hu : IsFluxBlochEigenmode μ₀ ε S κ ω lam u v) :
    IsFluxBlochEigenmode μ₀ ε S (-κ) ω lam (parityOp u) (fun y ↦ -parityOp v y) := by
  rw [isSymmetricCellFn_iff] at hε; rw [isFluxBlochEigenmode_def] at hu ⊢
  obtain ⟨hμ₀, hε_ne, ⟨x₀, hx₀⟩, hu_cont, hv_cont, hu_d, hv_d, hqp⟩ := hu
  have hlin : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) x := fun x ↦
    ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
  refine ⟨hμ₀, fun x hxS ↦ (hε x) ▸ hε_ne (1 - x) fun h ↦ hxS ((hS_sym x).mp h),
    ⟨1 - x₀, by rwa [parityOp_apply, sub_sub_cancel]⟩,
    by rw [parityOp_def]; exact hu_cont.comp (continuous_const.sub continuous_id),
    by simp_rw [parityOp_def]; exact (hv_cont.comp (continuous_const.sub continuous_id)).neg,
    fun x hxS ↦ ?_, fun x hxS ↦ ?_, parityOp_isQuasiPeriodic hqp⟩
  · have hc := (hu_d (1 - x) fun h ↦ hxS ((hS_sym x).mp h)).scomp x (hlin x)
    rw [parityOp_def]; exact hc.congr_deriv (by rw [neg_smul, one_smul, parityOp_apply, hε x]; ring)
  · have hc := ((hv_d (1 - x) fun h ↦ hxS ((hS_sym x).mp h)).scomp x (hlin x)).neg
    rw [show (fun y ↦ -parityOp v y) = fun y ↦ -v (1 - y) by ext y; rw [parityOp_apply]]
    exact hc.congr_deriv (by rw [neg_smul, one_smul, neg_neg, parityOp_apply])

/-- At the band edges `κ ∈ {0, π, -π}`, `(𝒫 u, -𝒫 v)` is a flux eigenmode at the same
quasimomentum `κ` and eigenvalue `lam`. -/
theorem isFluxBlochEigenmode_parityOp_at_edges {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {S : Set ℝ}
    {lam : ℂ} {u v : ℝ → ℂ} (hε : IsSymmetricCellFn (fun y ↦ ε y ω))
    (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S) (hκ : κ ∈ ({0, Real.pi, -Real.pi} : Set ℝ))
    (hu : IsFluxBlochEigenmode μ₀ ε S κ ω lam u v) :
    IsFluxBlochEigenmode μ₀ ε S κ ω lam (parityOp u) (fun y ↦ -parityOp v y) := by
  have hneg := isFluxBlochEigenmode_parityOp hε hS_sym hu
  rw [isFluxBlochEigenmode_def] at hneg ⊢
  obtain ⟨hμ₀, hε_ne, hne, hu_c, hv_c, hu_d, hv_d, hqp⟩ := hneg
  refine ⟨hμ₀, hε_ne, hne, hu_c, hv_c, hu_d, hv_d, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
  rcases hκ with rfl | rfl | rfl
  · rwa [neg_zero] at hqp
  · exact (isQuasiPeriodic_neg_pi_iff _ _).mp hqp
  · rw [neg_neg] at hqp; exact (isQuasiPeriodic_neg_pi_iff _ _).mpr hqp

/-- A nondegenerate flux Bloch eigenmode at a band edge `κ ∈ {0, π, -π}` of a mirror-symmetric
crystal is either symmetric (`𝒫 u = u`) or anti-symmetric (`𝒫 u = -u`). -/
theorem bloch_fluxEdge_mode_parity_or_antiparity {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {S : Set ℝ}
    {lam : ℂ} {u v : ℝ → ℂ} (hε : IsSymmetricCellFn (fun y ↦ ε y ω))
    (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S) (hκ : κ ∈ ({0, Real.pi, -Real.pi} : Set ℝ))
    (hu : IsFluxBlochEigenmode μ₀ ε S κ ω lam u v)
    (hnd : ∀ w w' : ℝ → ℂ,
      IsFluxBlochEigenmode μ₀ ε S κ ω lam w w' → ∃ c : ℂ, w = fun x ↦ c * u x) :
    IsSymmetricCellFn u ∨ IsAntisymmetricCellFn u := by
  obtain ⟨c, hc⟩ := hnd _ _ (isFluxBlochEigenmode_parityOp_at_edges hε hS_sym hκ hu)
  obtain ⟨_, _, ⟨x₀, hx₀⟩, _, _, _, _, _⟩ := (isFluxBlochEigenmode_def _ _ _ _ _ _ _ _).mp hu
  have hc_at : ∀ x : ℝ, u (1 - x) = c * u x := fun x ↦ by
    have h := congrFun hc x; rwa [parityOp_apply] at h
  have hP2 : u x₀ = c ^ 2 * u x₀ := by
    have h1 := hc_at (1 - x₀); rw [sub_sub_cancel, hc_at] at h1; linear_combination h1
  rcases sq_eq_one_iff.mp (mul_right_cancel₀ hx₀ (hP2.symm.trans (one_mul _).symm)) with rfl | rfl
  · exact Or.inl (isSymmetricCellFn_iff.mpr fun x ↦ by simpa only [one_mul] using hc_at x)
  · exact Or.inr (isAntisymmetricCellFn_iff.mpr fun x ↦ by simpa only [neg_one_mul] using hc_at x)

/-- For a continuous flux `v` satisfying `u' = ε v` outside a symmetric set `S` with dense
complement `Sᶜ`, mirror symmetry of `u` forces `v` to be anti-symmetric and vice versa. -/
theorem flux_deriv_parity_of_mode_parity {ω : ℝ} {ε : ℝ → ℝ → ℝ} {S : Set ℝ} {u v : ℝ → ℂ}
    (hε_sym : IsSymmetricCellFn (fun y ↦ ε y ω)) (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S)
    (hS_dense : Dense Sᶜ) (hε_ne : ∀ x : ℝ, x ∉ S → ε x ω ≠ 0) (hv_cont : Continuous v)
    (hu_deriv : ∀ x : ℝ, x ∉ S → HasDerivAt u ((ε x ω : ℂ) * v x) x) :
    (IsSymmetricCellFn u → IsAntisymmetricCellFn v) ∧
      (IsAntisymmetricCellFn u → IsSymmetricCellFn v) := by
  rw [isSymmetricCellFn_iff] at hε_sym
  have hlin : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) x := fun x ↦
    ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hv_refl : Continuous (fun x ↦ v (1 - x)) := hv_cont.comp (continuous_const.sub continuous_id)
  refine ⟨fun hsym ↦ ?_, fun hanti ↦ ?_⟩
  · rw [isSymmetricCellFn_iff] at hsym; rw [isAntisymmetricCellFn_def, parityOp_def]
    refine Continuous.ext_on hS_dense hv_refl hv_cont.neg fun x hxS ↦ ?_
    have hc := (((hu_deriv (1 - x) fun h ↦ hxS ((hS_sym x).mp h)).scomp x
      (hlin x)).congr_deriv (by rw [neg_smul, one_smul, hε_sym x])).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hsym y).symm)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hε_ne x hxS))
      (by rw [Pi.neg_apply, mul_neg]; linear_combination (hu_deriv x hxS).unique hc)
  · rw [isAntisymmetricCellFn_iff] at hanti; rw [isSymmetricCellFn_def, parityOp_def]
    refine Continuous.ext_on hS_dense hv_refl hv_cont fun x hxS ↦ ?_
    have hc := (((hu_deriv (1 - x) fun h ↦ hxS ((hS_sym x).mp h)).scomp x
      (hlin x)).congr_deriv (by rw [neg_smul, one_smul, hε_sym x])).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hanti y).symm)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hε_ne x hxS))
      (neg_inj.mp ((hu_deriv x hxS).neg.unique hc)).symm

private theorem dense_compl_of_fin_sym {S : Set ℝ}
    (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S) (hS_fin : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite) :
    Dense Sᶜ := by
  rw [Metric.dense_iff]; intro x r hr
  rcases le_or_gt (x + r) 0 with hle | hpos
  · have hinf : (Ioo (1 - (x + r)) (1 - (x - r))).Infinite := Set.Ioo_infinite (by linarith)
    have hfin : (S ∩ Ioo (1 - (x + r)) (1 - (x - r))).Finite :=
      (hS_fin (1 - (x - r)) (by linarith)).subset
        (inter_subset_inter_right S (Ioo_subset_Ioo_left (by linarith)))
    obtain ⟨y, hy_mem, hyS⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨1 - y, Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [hy_mem.1, hy_mem.2]), fun hy ↦ hyS ⟨(hS_sym y).mp hy, hy_mem⟩⟩
  · have hinf : (Ioo (max (x - r) 0) (x + r)).Infinite :=
      Set.Ioo_infinite (max_lt (by linarith) hpos)
    have hfin : (S ∩ Ioo (max (x - r) 0) (x + r)).Finite :=
      (hS_fin (x + r) hpos).subset
        (inter_subset_inter_right S (Ioo_subset_Ioo_left (le_max_right _ _)))
    obtain ⟨y, hy_mem, hyS⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨y, Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [(le_max_left _ _).trans_lt hy_mem.1, hy_mem.2]), fun hy ↦ hyS ⟨hy, hy_mem⟩⟩

private theorem gronwall_zero_on_avoiding {z z' : ℝ → ℂ × ℂ} {K a b : ℝ}
    (hK : 0 ≤ K) (hab : a ≤ b) (hz_cont : ContinuousOn z (Icc a b))
    (hz_deriv : ∀ x ∈ Ioo a b, HasDerivAt z (z' x) x)
    (hbound : ∀ x ∈ Ioo a b, ‖z' x‖ ≤ K * ‖z x‖) (ha : z a = 0) :
    ∀ x ∈ Icc a b, z x = 0 := by
  intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact ha
  · have hle : ∀ a₀ ∈ Ioo a x, ‖z x‖ ≤ ‖z a₀‖ * Real.exp (K * (b - a)) := fun a₀ ha₀ ↦ by
      have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := z) (f' := z') (δ := ‖z a₀‖) (K := K) (ε := 0) (a := a₀) (b := x)
        (hz_cont.mono (Icc_subset_Icc ha₀.1.le hx.2))
        (fun t ht ↦ (hz_deriv t ⟨ha₀.1.trans_le ht.1, ht.2.trans_le hx.2⟩).hasDerivWithinAt)
        le_rfl (fun t ht ↦ by
          simpa only [add_zero] using hbound t ⟨ha₀.1.trans_le ht.1, ht.2.trans_le hx.2⟩)
        x (right_mem_Icc.mpr ha₀.2.le)
      rw [gronwallBound_ε0] at hgron
      exact hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ha₀.1, hx.2]) hK)) (norm_nonneg _))
    have hza : Tendsto z (𝓝[>] a) (𝓝 (z a)) :=
      (hz_cont a (left_mem_Icc.mpr hab)).tendsto.mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hax)
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))))
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [ha, norm_zero, zero_mul] using hza.norm.mul_const (Real.exp (K * (b - a))))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hax) hle))

private theorem gronwall_zero_on_Icc_of_finite {z z' : ℝ → ℂ × ℂ} {S : Set ℝ} {K a b : ℝ}
    (hK : 0 ≤ K) (hab : a ≤ b) (hz_cont : ContinuousOn z (Icc a b))
    (hfin : (S ∩ Ioo a b).Finite) (hz_deriv : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt z (z' x) x)
    (hbound : ∀ x ∈ Ioo a b, x ∉ S → ‖z' x‖ ≤ K * ‖z x‖) (ha : z a = 0) :
    ∀ x ∈ Icc a b, z x = 0 := by
  have hmain : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → ContinuousOn z (Icc a b) →
      ∀ (hfin : (S ∩ Ioo a b).Finite), hfin.toFinset.card = n →
      (∀ x ∈ Ioo a b, x ∉ S → HasDerivAt z (z' x) x) →
      (∀ x ∈ Ioo a b, x ∉ S → ‖z' x‖ ≤ K * ‖z x‖) → z a = 0 → ∀ x ∈ Icc a b, z x = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hab hz_cont hfin hcard hz_deriv hbound ha
      by_cases hemp : hfin.toFinset = ∅
      · have hxS : ∀ x ∈ Ioo a b, x ∉ S := fun x hx hS ↦ by
          have := hfin.mem_toFinset.mpr ⟨hS, hx⟩; simp [hemp] at this
        exact gronwall_zero_on_avoiding hK hab hz_cont
          (fun x hx ↦ hz_deriv x hx (hxS x hx)) (fun x hx ↦ hbound x hx (hxS x hx)) ha
      · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have ⟨_, hac, hcb⟩ : c ∈ S ∧ a < c ∧ c < b := hfin.mem_toFinset.mp hc
        have hs₁ : S ∩ Ioo a c ⊆ S ∩ Ioo a b :=
          inter_subset_inter_right S (Ioo_subset_Ioo_right hcb.le)
        have hs₂ : S ∩ Ioo c b ⊆ S ∩ Ioo a b :=
          inter_subset_inter_right S (Ioo_subset_Ioo_left hac.le)
        have hf₁ := hfin.subset hs₁; have hf₂ := hfin.subset hs₂
        have hc₁ : hf₁.toFinset.card < n := hcard ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun _ hx ↦ hfin.mem_toFinset.mpr (hs₁ (hf₁.mem_toFinset.mp hx)),
             fun heq ↦ lt_irrefl c (hf₁.mem_toFinset.mp (heq.symm ▸ hc)).2.2⟩)
        have hc₂ : hf₂.toFinset.card < n := hcard ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun _ hx ↦ hfin.mem_toFinset.mpr (hs₂ (hf₂.mem_toFinset.mp hx)),
             fun heq ↦ lt_irrefl c (hf₂.mem_toFinset.mp (heq.symm ▸ hc)).2.1⟩)
        have h₁ := ih _ hc₁ a c hac.le (hz_cont.mono (Icc_subset_Icc_right hcb.le)) hf₁ rfl
          (fun x hx ↦ hz_deriv x ⟨hx.1, hx.2.trans hcb⟩)
          (fun x hx ↦ hbound x ⟨hx.1, hx.2.trans hcb⟩) ha
        have h₂ := ih _ hc₂ c b hcb.le (hz_cont.mono (Icc_subset_Icc_left hac.le)) hf₂ rfl
          (fun x hx ↦ hz_deriv x ⟨hac.trans hx.1, hx.2⟩)
          (fun x hx ↦ hbound x ⟨hac.trans hx.1, hx.2⟩) (h₁ c (right_mem_Icc.mpr hac.le))
        exact fun x hx ↦ (le_total x c).elim (fun h ↦ h₁ x ⟨hx.1, h⟩) (fun h ↦ h₂ x ⟨h, hx.2⟩)
  exact hmain _ a b hab hz_cont hfin rfl hz_deriv hbound ha

private theorem quasiPeriodic_eq_zero_of_Icc {κ : ℝ} {u v : ℝ → ℂ}
    (hqp : IsQuasiPeriodic κ u v) (h01 : ∀ x ∈ Icc (0 : ℝ) 1, u x = 0) : ∀ x : ℝ, u x = 0 := by
  rw [isQuasiPeriodic_def] at hqp
  have hshift : ∀ (n : ℤ) (y : ℝ), u (y + n) = 0 ↔ u y = 0 := fun n y ↦ by
    induction n using Int.induction_on with
    | zero => simp only [Int.cast_zero, add_zero]
    | succ k ih =>
      rw [show y + (((k : ℤ) + 1 : ℤ) : ℝ) = (y + ((k : ℤ) : ℝ)) + 1 by push_cast; ring,
        (hqp _).1, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), ih]
    | pred k ih =>
      have hstep := (hqp (y + ((-k - 1 : ℤ) : ℝ))).1
      rw [show (y + ((-k - 1 : ℤ) : ℝ)) + 1 = y + ((-k : ℤ) : ℝ) by push_cast; ring] at hstep
      rw [← ih, hstep, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  intro x
  have h0 := h01 _ ⟨sub_nonneg.mpr (Int.floor_le x),
    le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x))⟩
  rwa [← hshift ⌊x⌋ (x - (⌊x⌋ : ℝ)), sub_add_cancel] at h0

/-- **Piecewise Gronwall uniqueness**: a nontrivial `IsFluxBlochEigenmode` over a crystal with
finitely many layer interfaces in `(0, 1)` and bounded permittivity on `[0, 1]` cannot satisfy both
`u(0) = 0` and `v(0) = 0`. -/
theorem fluxBloch_val_or_flux_ne_zero {μ₀ κ ω : ℝ} {ε : ℝ → ℝ → ℝ} {S : Set ℝ} {lam : ℂ}
    {u v : ℝ → ℂ} (hu : IsFluxBlochEigenmode μ₀ ε S κ ω lam u v)
    (hS_fin : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite)
    (hε_bdd : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε x ω| ≤ M) :
    u 0 ≠ 0 ∨ v 0 ≠ 0 := by
  by_contra hboth; push Not at hboth; obtain ⟨hu0, hv0⟩ := hboth
  rw [isFluxBlochEigenmode_def] at hu
  obtain ⟨_, _, ⟨x₀, hx₀⟩, hu_cont, hv_cont, hu_d, hv_d, hqp⟩ := hu
  obtain ⟨M, hM⟩ := hε_bdd; let K : ℝ := max (max M 0) (|μ₀| * ‖lam‖)
  have hK : 0 ≤ K := le_trans (le_max_right M 0) (le_max_left _ _)
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ∉ S →
      ‖((ε x ω : ℂ) * v x, -(μ₀ : ℂ) * lam * u x)‖ ≤ K * ‖(u x, v x)‖ := fun x hx _ ↦ max_le
    (by rw [norm_mul, Complex.norm_real]; exact mul_le_mul ((hM x (Ioo_subset_Icc_self hx)).trans
      (le_trans (le_max_left M 0) (le_max_left _ _))) (le_max_right _ _) (norm_nonneg _) hK)
    (by rw [norm_mul, norm_mul, norm_neg, Complex.norm_real]
        exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hK)
  have hz_zero := gronwall_zero_on_Icc_of_finite hK zero_le_one
    (hu_cont.prodMk hv_cont).continuousOn (hS_fin 1 zero_lt_one)
    (fun x _ hxS ↦ hasDerivAt_iff_hasFDerivAt.mpr
      (((hu_d x hxS).hasFDerivAt.prodMk (hv_d x hxS).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl))) hbound (Prod.ext hu0 hv0)
  exact hx₀ (quasiPeriodic_eq_zero_of_Icc hqp (fun x hx ↦ congrArg Prod.fst (hz_zero x hx)) x₀)

/-- Boundary vanishing and non-vanishing at `x = 0` for mirror-symmetric flux Bloch eigenmodes
at the band edges `κ = 0` and `κ = π`. -/
theorem flux_edge_boundary_vanishing {μ₀ ω : ℝ} {ε : ℝ → ℝ → ℝ} {S : Set ℝ} {κ : ℝ}
    {lam : ℂ} {u v : ℝ → ℂ} (hε_sym : IsSymmetricCellFn (fun y ↦ ε y ω))
    (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S) (hS_fin : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite)
    (hε_bdd : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε x ω| ≤ M)
    (hu : IsFluxBlochEigenmode μ₀ ε S κ ω lam u v) :
    (κ = 0 → IsSymmetricCellFn u → v 0 = 0 ∧ u 0 ≠ 0) ∧
      (κ = 0 → IsAntisymmetricCellFn u → u 0 = 0 ∧ v 0 ≠ 0) ∧
      (κ = Real.pi → IsSymmetricCellFn u → u 0 = 0 ∧ v 0 ≠ 0) ∧
      (κ = Real.pi → IsAntisymmetricCellFn u → v 0 = 0 ∧ u 0 ≠ 0) := by
  have hnondeg := fluxBloch_val_or_flux_ne_zero hu hS_fin hε_bdd
  obtain ⟨_, hε_ne, _, _, hv_cont, hu_d, _, hqp⟩ := (isFluxBlochEigenmode_def _ _ _ _ _ _ _ _).mp hu
  have hrev := flux_deriv_parity_of_mode_parity hε_sym hS_sym
    (dense_compl_of_fin_sym hS_sym hS_fin) hε_ne hv_cont hu_d
  refine ⟨fun hk hs ↦ ?_, fun hk ha ↦ ?_, fun hk hs ↦ ?_, fun hk ha ↦ ?_⟩
  · subst hk; exact ⟨zero_quasiPeriodic_antisym_deriv_zero hqp (hrev.1 hs),
      hnondeg.resolve_right (not_not.mpr (zero_quasiPeriodic_antisym_deriv_zero hqp (hrev.1 hs)))⟩
  · subst hk; exact ⟨zero_quasiPeriodic_antisym_val_zero hqp ha,
      hnondeg.resolve_left (not_not.mpr (zero_quasiPeriodic_antisym_val_zero hqp ha))⟩
  · subst hk; exact ⟨pi_quasiPeriodic_sym_val_zero hqp hs,
      hnondeg.resolve_left (not_not.mpr (pi_quasiPeriodic_sym_val_zero hqp hs))⟩
  · subst hk; exact ⟨pi_quasiPeriodic_sym_deriv_zero hqp (hrev.2 ha),
      hnondeg.resolve_right (not_not.mpr (pi_quasiPeriodic_sym_deriv_zero hqp (hrev.2 ha)))⟩

/-! ### Band-Edge Endpoint Limits Bridge -/

private theorem tendsto_real_re_nz_of_tendsto_complex {f : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) (hf : Tendsto (fun w ↦ (f w : ℂ)) l (𝓝 (c * z))) :
    (c * z).re ≠ 0 ∧ Tendsto f l (𝓝 (c * z).re) := by
  have him_zero : (c * z).im = 0 := by
    have him := Complex.continuous_im.continuousAt.tendsto.comp hf
    rw [show (Complex.im ∘ fun w ↦ (f w : ℂ)) = fun _ ↦ (0 : ℝ) from
      funext fun w ↦ Complex.ofReal_im _] at him
    exact tendsto_nhds_unique him tendsto_const_nhds
  exact ⟨fun h0 ↦ mul_ne_zero hc hz (Complex.ext h0 him_zero), by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hf⟩

private theorem tendsto_real_zero_of_tendsto_complex {f : ℝ → ℝ} {l : Filter ℝ} {c : ℂ}
    (hf : Tendsto (fun w ↦ (f w : ℂ)) l (𝓝 (c * 0))) : Tendsto f l (𝓝 0) := by
  rw [mul_zero] at hf
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
    Complex.continuous_re.continuousAt.tendsto.comp hf

private theorem tendsto_imp_pos_gap
    {Z : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {u_low v_low u_high v_high : ℝ → ℂ} {ω_low ω_high s : ℝ}
    (hω : ω_low < ω_high) (hZ_anti : StrictAntiOn Z (Ioo ω_low ω_high))
    (hZ_eq : ∀ w ∈ Ioo ω_low ω_high, Z w = s * (u 0 w / v 0 w))
    (h_low : ∃ c_low : ℂ, c_low ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[>] ω_low)
      (𝓝 (c_low * u_low 0)) ∧ Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[>] ω_low) (𝓝 (c_low * v_low 0)))
    (h_high : ∃ c_high : ℂ, c_high ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[<] ω_high)
      (𝓝 (c_high * u_high 0)) ∧
      Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[<] ω_high) (𝓝 (c_high * v_high 0)))
    (hv_low : v_low 0 = 0) (hu_low : u_low 0 ≠ 0)
    (hu_high : u_high 0 = 0) (hv_high : v_high 0 ≠ 0) :
    Tendsto Z (𝓝[>] ω_low) atTop ∧ Tendsto Z (𝓝[<] ω_high) (𝓝 0) ∧
      ∀ ω ∈ Ioo ω_low ω_high, 0 < Z ω := by
  obtain ⟨ch, hch, huh, hvh⟩ := h_high
  obtain ⟨hvr, hvhr⟩ := tendsto_real_re_nz_of_tendsto_complex hch hv_high hvh
  have hZh0 : Tendsto (fun w ↦ s * (u 0 w / v 0 w)) (𝓝[<] ω_high) (𝓝 0) := by
    simpa only [Pi.div_apply, zero_div, mul_zero] using
      ((tendsto_real_zero_of_tendsto_complex (hu_high ▸ huh)).div hvhr hvr).const_mul s
  have hZh : Tendsto Z (𝓝[<] ω_high) (𝓝 0) :=
    hZh0.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hω) fun w hw ↦ (hZ_eq w hw).symm)
  have hZp := strictly_pos_on_Ioo_of_strictAntiOn_tendsto_nonneg hZ_anti hZh le_rfl
  obtain ⟨cl, hcl, hul, hvl⟩ := h_low
  obtain ⟨hur, hulr⟩ := tendsto_real_re_nz_of_tendsto_complex hcl hu_low hul
  have hiz0 : Tendsto (fun w ↦ s⁻¹ * (v 0 w / u 0 w)) (𝓝[>] ω_low) (𝓝 0) := by
    simpa only [Pi.div_apply, zero_div, mul_zero] using
      ((tendsto_real_zero_of_tendsto_complex (hv_low ▸ hvl)).div hulr hur).const_mul s⁻¹
  have hiz : Tendsto (fun w ↦ (Z w)⁻¹) (𝓝[>] ω_low) (𝓝 0) :=
    hiz0.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hω) fun w hw ↦ by
      dsimp only; rw [hZ_eq w hw, mul_inv, inv_div])
  exact ⟨(tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hiz,
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hω) fun w hw ↦
      inv_pos.mpr (hZp w hw)⟩)).congr fun w ↦ inv_inv (Z w), hZh, hZp⟩

private theorem tendsto_imp_neg_gap
    {Z : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {u_low v_low u_high v_high : ℝ → ℂ} {ω_low ω_high s : ℝ}
    (hω : ω_low < ω_high) (hZ_anti : StrictAntiOn Z (Ioo ω_low ω_high))
    (hZ_eq : ∀ w ∈ Ioo ω_low ω_high, Z w = s * (u 0 w / v 0 w))
    (h_low : ∃ c_low : ℂ, c_low ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[>] ω_low)
      (𝓝 (c_low * u_low 0)) ∧ Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[>] ω_low) (𝓝 (c_low * v_low 0)))
    (h_high : ∃ c_high : ℂ, c_high ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[<] ω_high)
      (𝓝 (c_high * u_high 0)) ∧
      Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[<] ω_high) (𝓝 (c_high * v_high 0)))
    (hu_low : u_low 0 = 0) (hv_low : v_low 0 ≠ 0)
    (hv_high : v_high 0 = 0) (hu_high : u_high 0 ≠ 0) :
    Tendsto Z (𝓝[>] ω_low) (𝓝 0) ∧ Tendsto Z (𝓝[<] ω_high) atBot ∧
      ∀ ω ∈ Ioo ω_low ω_high, Z ω < 0 := by
  obtain ⟨cl, hcl, hul, hvl⟩ := h_low
  obtain ⟨hvr, hvlr⟩ := tendsto_real_re_nz_of_tendsto_complex hcl hv_low hvl
  have hZl0 : Tendsto (fun w ↦ s * (u 0 w / v 0 w)) (𝓝[>] ω_low) (𝓝 0) := by
    simpa only [Pi.div_apply, zero_div, mul_zero] using
      ((tendsto_real_zero_of_tendsto_complex (hu_low ▸ hul)).div hvlr hvr).const_mul s
  have hZl : Tendsto Z (𝓝[>] ω_low) (𝓝 0) :=
    hZl0.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hω) fun w hw ↦ (hZ_eq w hw).symm)
  have hZn := strictly_neg_on_Ioo_of_strictAntiOn_tendsto_nonpos hZ_anti hZl le_rfl
  obtain ⟨ch, hch, huh, hvh⟩ := h_high
  obtain ⟨hur, huhr⟩ := tendsto_real_re_nz_of_tendsto_complex hch hu_high huh
  have hiz0 : Tendsto (fun w ↦ s⁻¹ * (v 0 w / u 0 w)) (𝓝[<] ω_high) (𝓝 0) := by
    simpa only [Pi.div_apply, zero_div, mul_zero] using
      ((tendsto_real_zero_of_tendsto_complex (hv_high ▸ hvh)).div huhr hur).const_mul s⁻¹
  have hiz : Tendsto (fun w ↦ (Z w)⁻¹) (𝓝[<] ω_high) (𝓝 0) :=
    hiz0.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hω) fun w hw ↦ by
      dsimp only; rw [hZ_eq w hw, mul_inv, inv_div])
  exact ⟨hZl, (tendsto_inv_nhdsLT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hiz,
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hω) fun w hw ↦
      inv_lt_zero.mpr (hZn w hw)⟩)).congr fun w ↦ inv_inv (Z w), hZn⟩

/-- Endpoint limit and gap-sign bridge for any strictly decreasing impedance `Z = s * (u / v)`
coupled to opposite-parity band-edge flux Bloch eigenmodes at `κ_edge ∈ {0, π}`. -/
theorem tendsto_imp_of_strictAntiOn_and_edges
    {Z : ℝ → ℝ} {ε : ℝ → ℝ → ℝ} {S : Set ℝ} {μ₀ κ_edge ω_low ω_high s : ℝ}
    {lam_low lam_high : ℂ} {u v : ℝ → ℝ → ℝ} {u_low v_low u_high v_high : ℝ → ℂ}
    (hω : ω_low < ω_high) (hZ_anti : StrictAntiOn Z (Ioo ω_low ω_high))
    (hZ_eq : ∀ w ∈ Ioo ω_low ω_high, Z w = s * (u 0 w / v 0 w))
    (hε_sym_low : IsSymmetricCellFn (fun y ↦ ε y ω_low))
    (hε_sym_high : IsSymmetricCellFn (fun y ↦ ε y ω_high))
    (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S) (hS_fin : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite)
    (hε_bdd_low : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε x ω_low| ≤ M)
    (hε_bdd_high : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε x ω_high| ≤ M)
    (hu_low : IsFluxBlochEigenmode μ₀ ε S κ_edge ω_low lam_low u_low v_low)
    (hu_high : IsFluxBlochEigenmode μ₀ ε S κ_edge ω_high lam_high u_high v_high)
    (hpar_opp : (IsSymmetricCellFn u_low ∧ IsAntisymmetricCellFn u_high) ∨
      (IsAntisymmetricCellFn u_low ∧ IsSymmetricCellFn u_high))
    (h_low : ∃ c_low : ℂ, c_low ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[>] ω_low)
      (𝓝 (c_low * u_low 0)) ∧ Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[>] ω_low) (𝓝 (c_low * v_low 0)))
    (h_high : ∃ c_high : ℂ, c_high ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[<] ω_high)
      (𝓝 (c_high * u_high 0)) ∧
      Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[<] ω_high) (𝓝 (c_high * v_high 0))) :
    (((κ_edge = 0 ∧ IsSymmetricCellFn u_low) ∨ (κ_edge = Real.pi ∧ IsAntisymmetricCellFn u_low)) →
      Tendsto Z (𝓝[>] ω_low) atTop ∧ Tendsto Z (𝓝[<] ω_high) (𝓝 0) ∧
        ∀ ω ∈ Ioo ω_low ω_high, 0 < Z ω) ∧
    (((κ_edge = 0 ∧ IsAntisymmetricCellFn u_low) ∨ (κ_edge = Real.pi ∧ IsSymmetricCellFn u_low)) →
      Tendsto Z (𝓝[>] ω_low) (𝓝 0) ∧ Tendsto Z (𝓝[<] ω_high) atBot ∧
        ∀ ω ∈ Ioo ω_low ω_high, Z ω < 0) := by
  have hvan_low := flux_edge_boundary_vanishing hε_sym_low hS_sym hS_fin hε_bdd_low hu_low
  have hvan_high := flux_edge_boundary_vanishing hε_sym_high hS_sym hS_fin hε_bdd_high hu_high
  have hnot_both : ¬ (IsSymmetricCellFn u_low ∧ IsAntisymmetricCellFn u_low) := fun ⟨hs, ha⟩ ↦ by
    obtain ⟨x, hx⟩ := ((isFluxBlochEigenmode_def _ _ _ _ _ _ _ _).mp hu_low).2.2.1
    have hsum : u_low x + u_low x = 0 := eq_neg_iff_add_eq_zero.mp
      ((isSymmetricCellFn_iff.mp hs x).symm.trans (isAntisymmetricCellFn_iff.mp ha x))
    rw [← two_mul] at hsum; exact hx ((mul_eq_zero.mp hsum).resolve_left (by norm_num))
  constructor <;> rintro (⟨rfl, hl⟩ | ⟨rfl, hl⟩) <;>
    rcases hpar_opp with ⟨hs_l, ha_h⟩ | ⟨ha_l, hs_h⟩
  · obtain ⟨hv_l, hu_l⟩ := hvan_low.1 rfl hs_l; obtain ⟨hu_h, hv_h⟩ := hvan_high.2.1 rfl ha_h
    exact tendsto_imp_pos_gap hω hZ_anti hZ_eq h_low h_high hv_l hu_l hu_h hv_h
  · exact absurd ⟨hl, ha_l⟩ hnot_both
  · exact absurd ⟨hs_l, hl⟩ hnot_both
  · obtain ⟨hv_l, hu_l⟩ := hvan_low.2.2.2 rfl ha_l; obtain ⟨hu_h, hv_h⟩ := hvan_high.2.2.1 rfl hs_h
    exact tendsto_imp_pos_gap hω hZ_anti hZ_eq h_low h_high hv_l hu_l hu_h hv_h
  · exact absurd ⟨hs_l, hl⟩ hnot_both
  · obtain ⟨hu_l, hv_l⟩ := hvan_low.2.1 rfl ha_l; obtain ⟨hv_h, hu_h⟩ := hvan_high.1 rfl hs_h
    exact tendsto_imp_neg_gap hω hZ_anti hZ_eq h_low h_high hu_l hv_l hv_h hu_h
  · obtain ⟨hu_l, hv_l⟩ := hvan_low.2.2.1 rfl hs_l; obtain ⟨hv_h, hu_h⟩ := hvan_high.2.2.2 rfl ha_h
    exact tendsto_imp_neg_gap hω hZ_anti hZ_eq h_low h_high hu_l hv_l hv_h hu_h
  · exact absurd ⟨hl, ha_l⟩ hnot_both

/-- Endpoint limit bridge for the right flux surface impedance `ω ↦ u(0, ω) / v(0, ω)`. -/
theorem fluxImpedancePlus_endpoint_limits_of_helmholtz
    {ε : ℝ → ℝ → ℝ} {S : Set ℝ} {μ₀ κ_edge ω_low ω_high : ℝ} {lam_low lam_high : ℂ}
    {u v : ℝ → ℝ → ℝ} {u_low v_low u_high v_high : ℝ → ℂ} (hω : ω_low < ω_high)
    (hZ_anti : StrictAntiOn (fun w ↦ u 0 w / v 0 w) (Ioo ω_low ω_high))
    (hε_sym_low : IsSymmetricCellFn (fun y ↦ ε y ω_low))
    (hε_sym_high : IsSymmetricCellFn (fun y ↦ ε y ω_high))
    (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S) (hS_fin : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite)
    (hε_bdd_low : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε x ω_low| ≤ M)
    (hε_bdd_high : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε x ω_high| ≤ M)
    (hu_low : IsFluxBlochEigenmode μ₀ ε S κ_edge ω_low lam_low u_low v_low)
    (hu_high : IsFluxBlochEigenmode μ₀ ε S κ_edge ω_high lam_high u_high v_high)
    (hpar_opp : (IsSymmetricCellFn u_low ∧ IsAntisymmetricCellFn u_high) ∨
      (IsAntisymmetricCellFn u_low ∧ IsSymmetricCellFn u_high))
    (h_low : ∃ c_low : ℂ, c_low ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[>] ω_low)
      (𝓝 (c_low * u_low 0)) ∧ Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[>] ω_low) (𝓝 (c_low * v_low 0)))
    (h_high : ∃ c_high : ℂ, c_high ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[<] ω_high)
      (𝓝 (c_high * u_high 0)) ∧
      Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[<] ω_high) (𝓝 (c_high * v_high 0))) :
    (((κ_edge = 0 ∧ IsSymmetricCellFn u_low) ∨ (κ_edge = Real.pi ∧ IsAntisymmetricCellFn u_low)) →
      Tendsto (fun w ↦ u 0 w / v 0 w) (𝓝[>] ω_low) atTop ∧
        Tendsto (fun w ↦ u 0 w / v 0 w) (𝓝[<] ω_high) (𝓝 0) ∧
        ∀ ω ∈ Ioo ω_low ω_high, 0 < u 0 ω / v 0 ω) ∧
    (((κ_edge = 0 ∧ IsAntisymmetricCellFn u_low) ∨ (κ_edge = Real.pi ∧ IsSymmetricCellFn u_low)) →
      Tendsto (fun w ↦ u 0 w / v 0 w) (𝓝[>] ω_low) (𝓝 0) ∧
        Tendsto (fun w ↦ u 0 w / v 0 w) (𝓝[<] ω_high) atBot ∧
        ∀ ω ∈ Ioo ω_low ω_high, u 0 ω / v 0 ω < 0) :=
  tendsto_imp_of_strictAntiOn_and_edges hω hZ_anti (fun _ _ ↦ (one_mul _).symm) hε_sym_low
    hε_sym_high hS_sym hS_fin hε_bdd_low hε_bdd_high hu_low hu_high hpar_opp h_low h_high

/-- Endpoint limit bridge for the left flux surface impedance `ω ↦ -(u(0, ω) / v(0, ω))`. -/
theorem fluxImpedanceMinus_endpoint_limits_of_helmholtz
    {ε : ℝ → ℝ → ℝ} {S : Set ℝ} {μ₀ κ_edge ω_low ω_high : ℝ} {lam_low lam_high : ℂ}
    {u v : ℝ → ℝ → ℝ} {u_low v_low u_high v_high : ℝ → ℂ} (hω : ω_low < ω_high)
    (hZ_anti : StrictAntiOn (fun w ↦ -(u 0 w / v 0 w)) (Ioo ω_low ω_high))
    (hε_sym_low : IsSymmetricCellFn (fun y ↦ ε y ω_low))
    (hε_sym_high : IsSymmetricCellFn (fun y ↦ ε y ω_high))
    (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S) (hS_fin : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite)
    (hε_bdd_low : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε x ω_low| ≤ M)
    (hε_bdd_high : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε x ω_high| ≤ M)
    (hu_low : IsFluxBlochEigenmode μ₀ ε S κ_edge ω_low lam_low u_low v_low)
    (hu_high : IsFluxBlochEigenmode μ₀ ε S κ_edge ω_high lam_high u_high v_high)
    (hpar_opp : (IsSymmetricCellFn u_low ∧ IsAntisymmetricCellFn u_high) ∨
      (IsAntisymmetricCellFn u_low ∧ IsSymmetricCellFn u_high))
    (h_low : ∃ c_low : ℂ, c_low ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[>] ω_low)
      (𝓝 (c_low * u_low 0)) ∧ Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[>] ω_low) (𝓝 (c_low * v_low 0)))
    (h_high : ∃ c_high : ℂ, c_high ≠ 0 ∧ Tendsto (fun w ↦ (u 0 w : ℂ)) (𝓝[<] ω_high)
      (𝓝 (c_high * u_high 0)) ∧
      Tendsto (fun w ↦ (v 0 w : ℂ)) (𝓝[<] ω_high) (𝓝 (c_high * v_high 0))) :
    (((κ_edge = 0 ∧ IsSymmetricCellFn u_low) ∨ (κ_edge = Real.pi ∧ IsAntisymmetricCellFn u_low)) →
      Tendsto (fun w ↦ -(u 0 w / v 0 w)) (𝓝[>] ω_low) atTop ∧
        Tendsto (fun w ↦ -(u 0 w / v 0 w)) (𝓝[<] ω_high) (𝓝 0) ∧
        ∀ ω ∈ Ioo ω_low ω_high, 0 < -(u 0 ω / v 0 ω)) ∧
    (((κ_edge = 0 ∧ IsAntisymmetricCellFn u_low) ∨ (κ_edge = Real.pi ∧ IsSymmetricCellFn u_low)) →
      Tendsto (fun w ↦ -(u 0 w / v 0 w)) (𝓝[>] ω_low) (𝓝 0) ∧
        Tendsto (fun w ↦ -(u 0 w / v 0 w)) (𝓝[<] ω_high) atBot ∧
        ∀ ω ∈ Ioo ω_low ω_high, -(u 0 ω / v 0 ω) < 0) :=
  tendsto_imp_of_strictAntiOn_and_edges hω hZ_anti (fun _ _ ↦ (neg_one_mul _).symm) hε_sym_low
    hε_sym_high hS_sym hS_fin hε_bdd_low hε_bdd_high hu_low hu_high hpar_opp h_low h_high

/-! ### Theorem 3.13: Bulk–Edge Correspondence -/

private theorem leftLimit_eq_of_cwa {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Iic 0) 0) :
    ConservationLaw.leftLimit f 0 = f 0 :=
  ConservationLaw.leftLimit_eq_of_tendsto
    (hf.tendsto.mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self))

private theorem rightLimit_eq_of_cwa {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Ici 0) 0) :
    ConservationLaw.rightLimit f 0 = f 0 :=
  ConservationLaw.rightLimit_eq_of_tendsto
    (hf.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))

private theorem finite_Ioo_neg_of_sym {S : Set ℝ}
    (hS_sym : ∀ x : ℝ, 1 - x ∈ S ↔ x ∈ S) (hS_fin : ∀ b > (0 : ℝ), (S ∩ Ioo 0 b).Finite) :
    ∀ a < (0 : ℝ), (S ∩ Ioo a 0).Finite := fun a ha ↦
  ((hS_fin (1 - a) (by linarith)).image (fun y ↦ 1 - y)).subset fun x ⟨hxS, hax, hx0⟩ ↦
    ⟨1 - x, ⟨(hS_sym x).mpr hxS, by linarith, by linarith⟩, by ring⟩

private theorem continuousAt_piecewise_zero {fA fB : ℝ → ℝ}
    (hfA : ContinuousWithinAt fA (Iic 0) 0) (hfB : ContinuousWithinAt fB (Ici 0) 0)
    (heq : fA 0 = fB 0) :
    ContinuousAt (fun x : ℝ ↦ if x ≤ 0 then fA x else fB x) 0 := by
  have h0 : (if (0 : ℝ) ≤ 0 then fA 0 else fB 0) = fA 0 := by simp
  refine continuousAt_iff_continuous_left_right.mpr
    ⟨hfA.congr (fun _ hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h) h0,
     hfB.congr (fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ h0.trans heq)
       (fun h ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt h))) (h0.trans heq)⟩

private theorem integrable_sq_piecewise {fA fB : ℝ → ℝ} (c_A c_B : ℝ)
    (hA : IntegrableOn (fun x ↦ fA x ^ 2) (Iio 0))
    (hB : IntegrableOn (fun x ↦ fB x ^ 2) (Ioi 0)) :
    Integrable (fun x : ℝ ↦ (if x ≤ 0 then c_A * fA x else c_B * fB x) ^ 2) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact MeasureTheory.IntegrableOn.union
    (MeasureTheory.IntegrableOn.congr_fun
      (MeasureTheory.IntegrableOn.congr_set_ae (hA.const_mul (c_A ^ 2)) Iio_ae_eq_Iic.symm)
      (fun _ hx ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp hx) h, mul_pow])
      measurableSet_Iic)
    (MeasureTheory.IntegrableOn.congr_fun (hB.const_mul (c_B ^ 2))
      (fun _ hx ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (mem_Ioi.mp hx)), mul_pow])
      measurableSet_Ioi)

private theorem bulkIndex_eq_one_iff_of_parity {u : ℝ → ℂ} (hne : ∃ x : ℝ, u x ≠ 0)
    (hpar : IsSymmetricCellFn u ∨ IsAntisymmetricCellFn u) :
    (bulkIndex u = 1 ↔ IsSymmetricCellFn u) ∧ (bulkIndex u = -1 ↔ IsAntisymmetricCellFn u) := by
  refine ⟨⟨fun h1 ↦ hpar.elim id fun ha ↦ ?_, bulkIndex_eq_one_of_sym⟩,
    ⟨fun hn1 ↦ hpar.elim (fun hs ↦ ?_) id, bulkIndex_eq_neg_one_of_antisym hne⟩⟩
  · have := bulkIndex_eq_neg_one_of_antisym hne ha; omega
  · have := bulkIndex_eq_one_of_sym hs; omega

private theorem cOn_tendsto {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} {l : Filter ℝ}
    (hf : ContinuousOn f s) (hx : s ∈ 𝓝 x) (hl : l ≤ 𝓝 x) : Tendsto f l (𝓝 (f x)) :=
  (hf.continuousAt hx).tendsto.mono_left hl

private theorem existsUnique_add_zero_of_gap_pair {Z_pos Z_neg : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hab : max a₁ a₂ < min b₁ b₂) (hpos_cont : ContinuousOn Z_pos (Ioo a₁ b₁))
    (hpos_anti : StrictAntiOn Z_pos (Ioo a₁ b₁)) (hpos_top : Tendsto Z_pos (𝓝[>] a₁) atTop)
    (hpos_zero : Tendsto Z_pos (𝓝[<] b₁) (𝓝 0)) (hpos_gt : ∀ ω ∈ Ioo a₁ b₁, 0 < Z_pos ω)
    (hneg_cont : ContinuousOn Z_neg (Ioo a₂ b₂)) (hneg_anti : StrictAntiOn Z_neg (Ioo a₂ b₂))
    (hneg_zero : Tendsto Z_neg (𝓝[>] a₂) (𝓝 0)) (hneg_bot : Tendsto Z_neg (𝓝[<] b₂) atBot)
    (hneg_lt : ∀ ω ∈ Ioo a₂ b₂, Z_neg ω < 0) :
    ∃! ω_m ∈ Ioo (max a₁ a₂) (min b₁ b₂), Z_pos ω_m + Z_neg ω_m = 0 := by
  let I := Ioo (max a₁ a₂) (min b₁ b₂)
  have hsub₁ : I ⊆ Ioo a₁ b₁ := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hsub₂ : I ⊆ Ioo a₂ b₂ := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have hb₁' : max a₁ a₂ < b₁ := hab.trans_le (min_le_left _ _)
  have hb₂' : max a₁ a₂ < b₂ := hab.trans_le (min_le_right _ _)
  have hleft : Tendsto (fun ω ↦ Z_pos ω + Z_neg ω) (𝓝[>] max a₁ a₂) atTop ∨
      ∃ L_low : ℝ,
        Tendsto (fun ω ↦ Z_pos ω + Z_neg ω) (𝓝[>] max a₁ a₂) (𝓝 L_low) ∧ 0 < L_low := by
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · have ha₂ : a₂ ∈ Ioo a₁ b₁ := ⟨hlt, (le_max_right _ _).trans_lt hb₁'⟩
      rw [max_eq_right hlt.le]
      have hll : Tendsto (fun ω ↦ Z_pos ω + Z_neg ω) (𝓝[>] a₂) (𝓝 (Z_pos a₂)) := by
        simpa only [Pi.add_apply, add_zero] using
          (cOn_tendsto hpos_cont (isOpen_Ioo.mem_nhds ha₂) nhdsWithin_le_nhds).add hneg_zero
      exact .inr ⟨Z_pos a₂, hll, hpos_gt a₂ ha₂⟩
    · rw [max_self]; exact .inl (by simpa only [Pi.add_apply] using hpos_top.atTop_add hneg_zero)
    · have ha₁ : a₁ ∈ Ioo a₂ b₂ := ⟨hgt, (le_max_left _ _).trans_lt hb₂'⟩
      rw [max_eq_left hgt.le]
      exact .inl (hpos_top.atTop_add
        (cOn_tendsto hneg_cont (isOpen_Ioo.mem_nhds ha₁) nhdsWithin_le_nhds))
  have hright : Tendsto (fun ω ↦ Z_pos ω + Z_neg ω) (𝓝[<] min b₁ b₂) atBot ∨
      ∃ L_high : ℝ,
        Tendsto (fun ω ↦ Z_pos ω + Z_neg ω) (𝓝[<] min b₁ b₂) (𝓝 L_high) ∧ L_high < 0 := by
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · have hb₁ : b₁ ∈ Ioo a₂ b₂ := ⟨(le_max_right _ _).trans_lt hb₁', hlt⟩
      rw [min_eq_left hlt.le]
      have hhl : Tendsto (fun ω ↦ Z_pos ω + Z_neg ω) (𝓝[<] b₁) (𝓝 (Z_neg b₁)) := by
        simpa only [Pi.add_apply, zero_add] using
          hpos_zero.add (cOn_tendsto hneg_cont (isOpen_Ioo.mem_nhds hb₁) nhdsWithin_le_nhds)
      exact .inr ⟨Z_neg b₁, hhl, hneg_lt b₁ hb₁⟩
    · rw [min_self]; exact .inl ((hneg_bot.atBot_add hpos_zero).congr fun _ ↦ add_comm _ _)
    · have hb₂ : b₂ ∈ Ioo a₁ b₁ := ⟨(le_max_left _ _).trans_lt hb₂', hgt⟩
      rw [min_eq_right hgt.le]
      exact .inl ((hneg_bot.atBot_add
        (cOn_tendsto hpos_cont (isOpen_Ioo.mem_nhds hb₂) nhdsWithin_le_nhds)).congr
          fun _ ↦ add_comm _ _)
  obtain ⟨hpos_ex, hneg_ex⟩ := exists_pos_and_neg_of_tendsto_atTop_atBot hab hleft hright
  exact existsUnique_zero_of_continuousOn_strictAntiOn
    ((hpos_cont.mono hsub₁).add (hneg_cont.mono hsub₂))
    (fun _ hx _ hy hxy ↦ add_lt_add (hpos_anti (hsub₁ hx) (hsub₁ hy) hxy)
      (hneg_anti (hsub₂ hx) (hsub₂ hy) hxy)) hpos_ex hneg_ex

private theorem piecewise_hasDerivAt_left {fA fB : ℝ → ℝ} {cA cB d x : ℝ} (hx : x < 0)
    (hd : HasDerivAt fA d x) :
    HasDerivAt (fun y ↦ if y ≤ 0 then cA * fA y else cB * fB y) (cA * d) x :=
  (hd.const_mul cA).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx)
    fun _ hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy.le h)

private theorem piecewise_hasDerivAt_right {fA fB : ℝ → ℝ} {cA cB d x : ℝ} (hx : 0 < x)
    (hd : HasDerivAt fB d x) :
    HasDerivAt (fun y ↦ if y ≤ 0 then cA * fA y else cB * fB y) (cB * d) x :=
  (hd.const_mul cB).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx)
    fun _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hy))

private theorem existsUnique_add_zero_of_gap_cases {Z_A Z_B : ℝ → ℝ} {u_A_low u_B_low : ℝ → ℂ}
    {κ_edge a₁ b₁ a₂ b₂ : ℝ} (hκ : κ_edge = 0 ∨ κ_edge = Real.pi) (hab : max a₁ a₂ < min b₁ b₂)
    (hsum : bulkIndex u_A_low + bulkIndex u_B_low = 0)
    (hA : ContinuousOn Z_A (Ioo a₁ b₁) ∧ StrictAntiOn Z_A (Ioo a₁ b₁) ∧
      (((κ_edge = 0 ∧ bulkIndex u_A_low = 1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_A_low = -1)) →
        Tendsto Z_A (𝓝[>] a₁) atTop ∧ Tendsto Z_A (𝓝[<] b₁) (𝓝 0) ∧ ∀ ω ∈ Ioo a₁ b₁, 0 < Z_A ω) ∧
      (((κ_edge = 0 ∧ bulkIndex u_A_low = -1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_A_low = 1)) →
        Tendsto Z_A (𝓝[>] a₁) (𝓝 0) ∧ Tendsto Z_A (𝓝[<] b₁) atBot ∧ ∀ ω ∈ Ioo a₁ b₁, Z_A ω < 0))
    (hB : ContinuousOn Z_B (Ioo a₂ b₂) ∧ StrictAntiOn Z_B (Ioo a₂ b₂) ∧
      (((κ_edge = 0 ∧ bulkIndex u_B_low = 1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_B_low = -1)) →
        Tendsto Z_B (𝓝[>] a₂) atTop ∧ Tendsto Z_B (𝓝[<] b₂) (𝓝 0) ∧ ∀ ω ∈ Ioo a₂ b₂, 0 < Z_B ω) ∧
      (((κ_edge = 0 ∧ bulkIndex u_B_low = -1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_B_low = 1)) →
        Tendsto Z_B (𝓝[>] a₂) (𝓝 0) ∧ Tendsto Z_B (𝓝[<] b₂) atBot ∧ ∀ ω ∈ Ioo a₂ b₂, Z_B ω < 0)) :
    ∃! ω_m ∈ Ioo (max a₁ a₂) (min b₁ b₂), Z_A ω_m + Z_B ω_m = 0 := by
  obtain ⟨hAc, hAa, hAp, hAn⟩ := hA; obtain ⟨hBc, hBa, hBp, hBn⟩ := hB
  rcases bulkIndex_cases_of_add_eq_zero u_A_low u_B_low hsum with ⟨h1, hn1⟩ | ⟨hn1, h1⟩ <;>
    rcases hκ with rfl | rfl
  · obtain ⟨htA, hzA, hpA⟩ := hAp (Or.inl ⟨rfl, h1⟩)
    obtain ⟨hzB, hbB, hnB⟩ := hBn (Or.inl ⟨rfl, hn1⟩)
    exact existsUnique_add_zero_of_gap_pair hab hAc hAa htA hzA hpA hBc hBa hzB hbB hnB
  · obtain ⟨hzA, hbA, hnA⟩ := hAn (Or.inr ⟨rfl, h1⟩)
    obtain ⟨htB, hzB, hpB⟩ := hBp (Or.inr ⟨rfl, hn1⟩)
    simpa only [max_comm, min_comm, add_comm] using existsUnique_add_zero_of_gap_pair
      (by rwa [max_comm, min_comm]) hBc hBa htB hzB hpB hAc hAa hzA hbA hnA
  · obtain ⟨hzA, hbA, hnA⟩ := hAn (Or.inl ⟨rfl, hn1⟩)
    obtain ⟨htB, hzB, hpB⟩ := hBp (Or.inl ⟨rfl, h1⟩)
    simpa only [max_comm, min_comm, add_comm] using existsUnique_add_zero_of_gap_pair
      (by rwa [max_comm, min_comm]) hBc hBa htB hzB hpB hAc hAa hzA hbA hnA
  · obtain ⟨htA, hzA, hpA⟩ := hAp (Or.inr ⟨rfl, hn1⟩)
    obtain ⟨hzB, hbB, hnB⟩ := hBn (Or.inr ⟨rfl, h1⟩)
    exact existsUnique_add_zero_of_gap_pair hab hAc hAa htA hzA hpA hBc hBa hzB hbB hnB

section FluxBulkEdge

variable {ε_A dε_A u_A v_A ϕ_A ψ_A ε_B dε_B u_B v_B ϕ_B ψ_B : ℝ → ℝ → ℝ} {S_A S_B : Set ℝ}
  {μ₀_A μ₀_B κ_edge ω_low_A ω_high_A ω_low_B ω_high_B : ℝ}
  {lam_A_low lam_A_high lam_B_low lam_B_high : ℂ}
  {u_A_low v_A_low u_A_high v_A_high u_B_low v_B_low u_B_high v_B_high : ℝ → ℂ}

variable (hκ : κ_edge = 0 ∨ κ_edge = Real.pi)
  (hω_A : ω_low_A < ω_high_A) (hω_B : ω_low_B < ω_high_B) (hμ₀_A : 0 < μ₀_A) (hμ₀_B : 0 < μ₀_B)
  (hω_pos_A : ∀ ω ∈ Ioo ω_low_A ω_high_A, 0 < ω) (hω_pos_B : ∀ ω ∈ Ioo ω_low_B ω_high_B, 0 < ω)
  (hS_A_sym : ∀ x, 1 - x ∈ S_A ↔ x ∈ S_A) (hS_B_sym : ∀ x, 1 - x ∈ S_B ↔ x ∈ S_B)
  (hS_A_fin : ∀ b > (0 : ℝ), (S_A ∩ Ioo 0 b).Finite)
  (hS_B_fin : ∀ b > (0 : ℝ), (S_B ∩ Ioo 0 b).Finite)
  (huA0_cont_w : ContinuousOn (fun w ↦ u_A 0 w) (Ioo ω_low_A ω_high_A))
  (hvA0_cont_w : ContinuousOn (fun w ↦ v_A 0 w) (Ioo ω_low_A ω_high_A))
  (hvA0_ne : ∀ w ∈ Ioo ω_low_A ω_high_A, v_A 0 w ≠ 0)
  (hdεA_nonneg : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A → 0 ≤ dε_A x ω)
  (huA_deriv_w : ∀ ω ∈ Ioo ω_low_A ω_high_A, HasDerivAt (fun w ↦ u_A 0 w) (ϕ_A 0 ω) ω)
  (hvA_deriv_w : ∀ ω ∈ Ioo ω_low_A ω_high_A, HasDerivAt (fun w ↦ v_A 0 w) (ψ_A 0 ω) ω)
  (huA_deriv_x : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
    HasDerivAt (fun y ↦ u_A y ω) (ε_A x ω * v_A x ω) x)
  (hvA_deriv_x : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
    HasDerivAt (fun y ↦ v_A y ω) (-μ₀_A * ω ^ 2 * u_A x ω) x)
  (hϕA_deriv_x : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
    HasDerivAt (fun y ↦ ϕ_A y ω) (dε_A x ω * v_A x ω + ε_A x ω * ψ_A x ω) x)
  (hψA_deriv_x : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
    HasDerivAt (fun y ↦ ψ_A y ω) (-2 * μ₀_A * ω * u_A x ω - μ₀_A * ω ^ 2 * ϕ_A x ω) x)
  (hWA_cont : ∀ ω ∈ Ioo ω_low_A ω_high_A, ContinuousOn (fluxWronskian (fun y ↦ u_A y ω)
    (fun y ↦ v_A y ω) (fun y ↦ ϕ_A y ω) (fun y ↦ ψ_A y ω)) (Iic 0))
  (hWA_tendsto : ∀ ω ∈ Ioo ω_low_A ω_high_A, Tendsto (fluxWronskian (fun y ↦ u_A y ω)
    (fun y ↦ v_A y ω) (fun y ↦ ϕ_A y ω) (fun y ↦ ψ_A y ω)) atBot (𝓝 0))
  (huA_int : ∀ ω ∈ Ioo ω_low_A ω_high_A, IntegrableOn (fun x ↦ u_A x ω ^ 2) (Iio 0))
  (huA_pos : ∀ ω ∈ Ioo ω_low_A ω_high_A, 0 < ∫ x in Iio (0 : ℝ), u_A x ω ^ 2)
  (hdεA_int : ∀ ω ∈ Ioo ω_low_A ω_high_A, IntegrableOn (fun x ↦ dε_A x ω * v_A x ω ^ 2) (Iio 0))
  (hεA_sym_low : IsSymmetricCellFn (fun y ↦ ε_A y ω_low_A))
  (hεA_sym_high : IsSymmetricCellFn (fun y ↦ ε_A y ω_high_A))
  (hεA_bdd_low : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε_A x ω_low_A| ≤ M)
  (hεA_bdd_high : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε_A x ω_high_A| ≤ M)
  (huA_low : IsFluxBlochEigenmode μ₀_A ε_A S_A κ_edge ω_low_A lam_A_low u_A_low v_A_low)
  (huA_high : IsFluxBlochEigenmode μ₀_A ε_A S_A κ_edge ω_high_A lam_A_high u_A_high v_A_high)
  (hA_opp : (IsSymmetricCellFn u_A_low ∧ IsAntisymmetricCellFn u_A_high) ∨
    (IsAntisymmetricCellFn u_A_low ∧ IsSymmetricCellFn u_A_high))
  (hA_conv_low : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun w ↦ (u_A 0 w : ℂ)) (𝓝[>] ω_low_A)
    (𝓝 (c * u_A_low 0)) ∧ Tendsto (fun w ↦ (v_A 0 w : ℂ)) (𝓝[>] ω_low_A) (𝓝 (c * v_A_low 0)))
  (hA_conv_high : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun w ↦ (u_A 0 w : ℂ)) (𝓝[<] ω_high_A)
    (𝓝 (c * u_A_high 0)) ∧ Tendsto (fun w ↦ (v_A 0 w : ℂ)) (𝓝[<] ω_high_A) (𝓝 (c * v_A_high 0)))
  (huB0_cont_w : ContinuousOn (fun w ↦ u_B 0 w) (Ioo ω_low_B ω_high_B))
  (hvB0_cont_w : ContinuousOn (fun w ↦ v_B 0 w) (Ioo ω_low_B ω_high_B))
  (hvB0_ne : ∀ w ∈ Ioo ω_low_B ω_high_B, v_B 0 w ≠ 0)
  (hdεB_nonneg : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B → 0 ≤ dε_B x ω)
  (huB_deriv_w : ∀ ω ∈ Ioo ω_low_B ω_high_B, HasDerivAt (fun w ↦ u_B 0 w) (ϕ_B 0 ω) ω)
  (hvB_deriv_w : ∀ ω ∈ Ioo ω_low_B ω_high_B, HasDerivAt (fun w ↦ v_B 0 w) (ψ_B 0 ω) ω)
  (huB_deriv_x : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
    HasDerivAt (fun y ↦ u_B y ω) (ε_B x ω * v_B x ω) x)
  (hvB_deriv_x : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
    HasDerivAt (fun y ↦ v_B y ω) (-μ₀_B * ω ^ 2 * u_B x ω) x)
  (hϕB_deriv_x : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
    HasDerivAt (fun y ↦ ϕ_B y ω) (dε_B x ω * v_B x ω + ε_B x ω * ψ_B x ω) x)
  (hψB_deriv_x : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
    HasDerivAt (fun y ↦ ψ_B y ω) (-2 * μ₀_B * ω * u_B x ω - μ₀_B * ω ^ 2 * ϕ_B x ω) x)
  (hWB_cont : ∀ ω ∈ Ioo ω_low_B ω_high_B, ContinuousOn (fluxWronskian (fun y ↦ u_B y ω)
    (fun y ↦ v_B y ω) (fun y ↦ ϕ_B y ω) (fun y ↦ ψ_B y ω)) (Ici 0))
  (hWB_tendsto : ∀ ω ∈ Ioo ω_low_B ω_high_B, Tendsto (fluxWronskian (fun y ↦ u_B y ω)
    (fun y ↦ v_B y ω) (fun y ↦ ϕ_B y ω) (fun y ↦ ψ_B y ω)) atTop (𝓝 0))
  (huB_int : ∀ ω ∈ Ioo ω_low_B ω_high_B, IntegrableOn (fun x ↦ u_B x ω ^ 2) (Ioi 0))
  (huB_pos : ∀ ω ∈ Ioo ω_low_B ω_high_B, 0 < ∫ x in Ioi (0 : ℝ), u_B x ω ^ 2)
  (hdεB_int : ∀ ω ∈ Ioo ω_low_B ω_high_B, IntegrableOn (fun x ↦ dε_B x ω * v_B x ω ^ 2) (Ioi 0))
  (hεB_sym_low : IsSymmetricCellFn (fun y ↦ ε_B y ω_low_B))
  (hεB_sym_high : IsSymmetricCellFn (fun y ↦ ε_B y ω_high_B))
  (hεB_bdd_low : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε_B x ω_low_B| ≤ M)
  (hεB_bdd_high : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε_B x ω_high_B| ≤ M)
  (huB_low : IsFluxBlochEigenmode μ₀_B ε_B S_B κ_edge ω_low_B lam_B_low u_B_low v_B_low)
  (huB_high : IsFluxBlochEigenmode μ₀_B ε_B S_B κ_edge ω_high_B lam_B_high u_B_high v_B_high)
  (hB_opp : (IsSymmetricCellFn u_B_low ∧ IsAntisymmetricCellFn u_B_high) ∨
    (IsAntisymmetricCellFn u_B_low ∧ IsSymmetricCellFn u_B_high))
  (hB_conv_low : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun w ↦ (u_B 0 w : ℂ)) (𝓝[>] ω_low_B)
    (𝓝 (c * u_B_low 0)) ∧ Tendsto (fun w ↦ (v_B 0 w : ℂ)) (𝓝[>] ω_low_B) (𝓝 (c * v_B_low 0)))
  (hB_conv_high : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun w ↦ (u_B 0 w : ℂ)) (𝓝[<] ω_high_B)
    (𝓝 (c * u_B_high 0)) ∧ Tendsto (fun w ↦ (v_B 0 w : ℂ)) (𝓝[<] ω_high_B) (𝓝 (c * v_B_high 0)))

include hω_A hμ₀_A hω_pos_A hS_A_sym hS_A_fin huA0_cont_w hvA0_cont_w hvA0_ne hdεA_nonneg
  huA_deriv_w hvA_deriv_w huA_deriv_x hvA_deriv_x hϕA_deriv_x hψA_deriv_x hWA_cont hWA_tendsto
  huA_int huA_pos hdεA_int hεA_sym_low hεA_sym_high hεA_bdd_low hεA_bdd_high huA_low huA_high
  hA_opp hA_conv_low hA_conv_high in
private theorem flux_impedance_minus_gap :
    ContinuousOn (fun w ↦ -(u_A 0 w / v_A 0 w)) (Ioo ω_low_A ω_high_A) ∧
      StrictAntiOn (fun w ↦ -(u_A 0 w / v_A 0 w)) (Ioo ω_low_A ω_high_A) ∧
      (((κ_edge = 0 ∧ bulkIndex u_A_low = 1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_A_low = -1)) →
        Tendsto (fun w ↦ -(u_A 0 w / v_A 0 w)) (𝓝[>] ω_low_A) atTop ∧
          Tendsto (fun w ↦ -(u_A 0 w / v_A 0 w)) (𝓝[<] ω_high_A) (𝓝 0) ∧
          ∀ ω ∈ Ioo ω_low_A ω_high_A, 0 < -(u_A 0 ω / v_A 0 ω)) ∧
      (((κ_edge = 0 ∧ bulkIndex u_A_low = -1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_A_low = 1)) →
        Tendsto (fun w ↦ -(u_A 0 w / v_A 0 w)) (𝓝[>] ω_low_A) (𝓝 0) ∧
          Tendsto (fun w ↦ -(u_A 0 w / v_A 0 w)) (𝓝[<] ω_high_A) atBot ∧
          ∀ ω ∈ Ioo ω_low_A ω_high_A, -(u_A 0 ω / v_A 0 ω) < 0) := by
  have hanti := fluxImpedanceMinus_strictAntiOn_of_helmholtz ε_A dε_A u_A v_A ϕ_A ψ_A S_A μ₀_A
    (Ioo ω_low_A ω_high_A) (convex_Ioo _ _) hμ₀_A (fun _ h ↦ hω_pos_A _ (interior_subset h))
    (finite_Ioo_neg_of_sym hS_A_sym hS_A_fin) huA0_cont_w hvA0_cont_w hvA0_ne
    (fun _ h ↦ hdεA_nonneg _ (interior_subset h)) (fun _ h ↦ huA_deriv_w _ (interior_subset h))
    (fun _ h ↦ hvA_deriv_w _ (interior_subset h)) (fun _ h ↦ huA_deriv_x _ (interior_subset h))
    (fun _ h ↦ hvA_deriv_x _ (interior_subset h)) (fun _ h ↦ hϕA_deriv_x _ (interior_subset h))
    (fun _ h ↦ hψA_deriv_x _ (interior_subset h)) (fun _ h ↦ hWA_cont _ (interior_subset h))
    (fun _ h ↦ hWA_tendsto _ (interior_subset h)) (fun _ h ↦ huA_int _ (interior_subset h))
    (fun _ h ↦ huA_pos _ (interior_subset h)) (fun _ h ↦ hdεA_int _ (interior_subset h))
  have hend := fluxImpedanceMinus_endpoint_limits_of_helmholtz hω_A hanti hεA_sym_low hεA_sym_high
    hS_A_sym hS_A_fin hεA_bdd_low hεA_bdd_high huA_low huA_high hA_opp hA_conv_low hA_conv_high
  have hbi := bulkIndex_eq_one_iff_of_parity ((isFluxBlochEigenmode_def _ _ _ _ _ _ _ _).mp
    huA_low).2.2.1 (hA_opp.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  exact ⟨(huA0_cont_w.div hvA0_cont_w hvA0_ne).neg, hanti,
    fun h ↦ hend.1 (h.elim (fun p ↦ .inl ⟨p.1, hbi.1.mp p.2⟩) fun p ↦ .inr ⟨p.1, hbi.2.mp p.2⟩),
    fun h ↦ hend.2 (h.elim (fun p ↦ .inl ⟨p.1, hbi.2.mp p.2⟩) fun p ↦ .inr ⟨p.1, hbi.1.mp p.2⟩)⟩

include hω_B hμ₀_B hω_pos_B hS_B_sym hS_B_fin huB0_cont_w hvB0_cont_w hvB0_ne hdεB_nonneg
  huB_deriv_w hvB_deriv_w huB_deriv_x hvB_deriv_x hϕB_deriv_x hψB_deriv_x hWB_cont hWB_tendsto
  huB_int huB_pos hdεB_int hεB_sym_low hεB_sym_high hεB_bdd_low hεB_bdd_high huB_low huB_high
  hB_opp hB_conv_low hB_conv_high in
private theorem flux_impedance_plus_gap :
    ContinuousOn (fun w ↦ u_B 0 w / v_B 0 w) (Ioo ω_low_B ω_high_B) ∧
      StrictAntiOn (fun w ↦ u_B 0 w / v_B 0 w) (Ioo ω_low_B ω_high_B) ∧
      (((κ_edge = 0 ∧ bulkIndex u_B_low = 1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_B_low = -1)) →
        Tendsto (fun w ↦ u_B 0 w / v_B 0 w) (𝓝[>] ω_low_B) atTop ∧
          Tendsto (fun w ↦ u_B 0 w / v_B 0 w) (𝓝[<] ω_high_B) (𝓝 0) ∧
          ∀ ω ∈ Ioo ω_low_B ω_high_B, 0 < u_B 0 ω / v_B 0 ω) ∧
      (((κ_edge = 0 ∧ bulkIndex u_B_low = -1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_B_low = 1)) →
        Tendsto (fun w ↦ u_B 0 w / v_B 0 w) (𝓝[>] ω_low_B) (𝓝 0) ∧
          Tendsto (fun w ↦ u_B 0 w / v_B 0 w) (𝓝[<] ω_high_B) atBot ∧
          ∀ ω ∈ Ioo ω_low_B ω_high_B, u_B 0 ω / v_B 0 ω < 0) := by
  have hanti := fluxImpedancePlus_strictAntiOn_of_helmholtz ε_B dε_B u_B v_B ϕ_B ψ_B S_B μ₀_B
    (Ioo ω_low_B ω_high_B) (convex_Ioo _ _) hμ₀_B (fun _ h ↦ hω_pos_B _ (interior_subset h))
    hS_B_fin huB0_cont_w hvB0_cont_w hvB0_ne
    (fun _ h ↦ hdεB_nonneg _ (interior_subset h)) (fun _ h ↦ huB_deriv_w _ (interior_subset h))
    (fun _ h ↦ hvB_deriv_w _ (interior_subset h)) (fun _ h ↦ huB_deriv_x _ (interior_subset h))
    (fun _ h ↦ hvB_deriv_x _ (interior_subset h)) (fun _ h ↦ hϕB_deriv_x _ (interior_subset h))
    (fun _ h ↦ hψB_deriv_x _ (interior_subset h)) (fun _ h ↦ hWB_cont _ (interior_subset h))
    (fun _ h ↦ hWB_tendsto _ (interior_subset h)) (fun _ h ↦ huB_int _ (interior_subset h))
    (fun _ h ↦ huB_pos _ (interior_subset h)) (fun _ h ↦ hdεB_int _ (interior_subset h))
  have hend := fluxImpedancePlus_endpoint_limits_of_helmholtz hω_B hanti hεB_sym_low hεB_sym_high
    hS_B_sym hS_B_fin hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp hB_conv_low hB_conv_high
  have hbi := bulkIndex_eq_one_iff_of_parity ((isFluxBlochEigenmode_def _ _ _ _ _ _ _ _).mp
    huB_low).2.2.1 (hB_opp.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  exact ⟨huB0_cont_w.div hvB0_cont_w hvB0_ne, hanti,
    fun h ↦ hend.1 (h.elim (fun p ↦ .inl ⟨p.1, hbi.1.mp p.2⟩) fun p ↦ .inr ⟨p.1, hbi.2.mp p.2⟩),
    fun h ↦ hend.2 (h.elim (fun p ↦ .inl ⟨p.1, hbi.2.mp p.2⟩) fun p ↦ .inr ⟨p.1, hbi.1.mp p.2⟩)⟩

include hκ hω_A hω_B hμ₀_A hμ₀_B hω_pos_A hω_pos_B hS_A_sym hS_B_sym hS_A_fin hS_B_fin
  huA0_cont_w hvA0_cont_w hvA0_ne hdεA_nonneg huA_deriv_w hvA_deriv_w huA_deriv_x hvA_deriv_x
  hϕA_deriv_x hψA_deriv_x hWA_cont hWA_tendsto huA_int huA_pos hdεA_int hεA_sym_low
  hεA_sym_high hεA_bdd_low hεA_bdd_high huA_low huA_high hA_opp hA_conv_low hA_conv_high
  huB0_cont_w hvB0_cont_w hvB0_ne hdεB_nonneg huB_deriv_w hvB_deriv_w huB_deriv_x hvB_deriv_x
  hϕB_deriv_x hψB_deriv_x hWB_cont hWB_tendsto huB_int huB_pos hdεB_int hεB_sym_low
  hεB_sym_high hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp hB_conv_low hB_conv_high

/-- **Theorem 3.13 (`\label{thm:bulksum}`, flux non-existence)**: when `𝒥_A + 𝒥_B ≠ 0`, the flux
surface impedances have the same sign throughout the shared band gap and no nontrivial flux
interface gluing exists at any frequency in `(max ω_low_A ω_low_B, min ω_high_A ω_high_B)`. -/
theorem flux_no_interface_mode_of_bulkIndex_sum_ne_zero
    (huA_cont_x : ∀ w ∈ Ioo ω_low_A ω_high_A, ContinuousWithinAt (fun x ↦ u_A x w) (Iic 0) 0)
    (hvA_cont_x : ∀ w ∈ Ioo ω_low_A ω_high_A, ContinuousWithinAt (fun x ↦ v_A x w) (Iic 0) 0)
    (huB_cont_x : ∀ w ∈ Ioo ω_low_B ω_high_B, ContinuousWithinAt (fun x ↦ u_B x w) (Ici 0) 0)
    (hvB_cont_x : ∀ w ∈ Ioo ω_low_B ω_high_B, ContinuousWithinAt (fun x ↦ v_B x w) (Ici 0) 0)
    (hsum : bulkIndex u_A_low + bulkIndex u_B_low ≠ 0) :
    ∀ ω ∈ Ioo (max ω_low_A ω_low_B) (min ω_high_A ω_high_B),
      -(ConservationLaw.leftLimit (fun x ↦ u_A x ω) 0 /
          ConservationLaw.leftLimit (fun x ↦ v_A x ω) 0) +
        ConservationLaw.rightLimit (fun x ↦ u_B x ω) 0 /
          ConservationLaw.rightLimit (fun x ↦ v_B x ω) 0 ≠ 0 ∧
      ¬ ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧ HasFluxInterfaceGluing (fun x ↦ u_A x ω)
        (fun x ↦ v_A x ω) (fun x ↦ u_B x ω) (fun x ↦ v_B x ω) 0 c_A c_B := by
  obtain ⟨_, _, hA_pos, hA_neg⟩ := flux_impedance_minus_gap (κ_edge := κ_edge) hω_A hμ₀_A hω_pos_A
    hS_A_sym hS_A_fin huA0_cont_w hvA0_cont_w hvA0_ne hdεA_nonneg huA_deriv_w hvA_deriv_w
    huA_deriv_x hvA_deriv_x hϕA_deriv_x hψA_deriv_x hWA_cont hWA_tendsto huA_int huA_pos hdεA_int
    hεA_sym_low hεA_sym_high hεA_bdd_low hεA_bdd_high huA_low huA_high hA_opp hA_conv_low
    hA_conv_high
  obtain ⟨_, _, hB_pos, hB_neg⟩ := flux_impedance_plus_gap (κ_edge := κ_edge) hω_B hμ₀_B hω_pos_B
    hS_B_sym hS_B_fin huB0_cont_w hvB0_cont_w hvB0_ne hdεB_nonneg huB_deriv_w hvB_deriv_w
    huB_deriv_x hvB_deriv_x hϕB_deriv_x hψB_deriv_x hWB_cont hWB_tendsto huB_int huB_pos hdεB_int
    hεB_sym_low hεB_sym_high hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp hB_conv_low
    hB_conv_high
  intro ω hω
  have hωA := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hω
  have hωB := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hω
  have heq_bi := bulkIndex_eq_of_add_ne_zero u_A_low u_B_low hsum
  have hZ_ne : -(u_A 0 ω / v_A 0 ω) + u_B 0 ω / v_B 0 ω ≠ 0 := by
    rcases bulkIndex_mem_pair u_A_low with hbiA | hbiA <;> have hb := heq_bi ▸ hbiA <;>
      rcases hκ with rfl | rfl
    · linarith [(hA_pos (.inl ⟨rfl, hbiA⟩)).2.2 ω hωA, (hB_pos (.inl ⟨rfl, hb⟩)).2.2 ω hωB]
    · linarith [(hA_neg (.inr ⟨rfl, hbiA⟩)).2.2 ω hωA, (hB_neg (.inr ⟨rfl, hb⟩)).2.2 ω hωB]
    · linarith [(hA_neg (.inl ⟨rfl, hbiA⟩)).2.2 ω hωA, (hB_neg (.inl ⟨rfl, hb⟩)).2.2 ω hωB]
    · linarith [(hA_pos (.inr ⟨rfl, hbiA⟩)).2.2 ω hωA, (hB_pos (.inr ⟨rfl, hb⟩)).2.2 ω hωB]
  have hl_vA := leftLimit_eq_of_cwa (hvA_cont_x ω hωA)
  have hr_vB := rightLimit_eq_of_cwa (hvB_cont_x ω hωB)
  have hlim_ne : -(ConservationLaw.leftLimit (fun x ↦ u_A x ω) 0 /
      ConservationLaw.leftLimit (fun x ↦ v_A x ω) 0) +
      ConservationLaw.rightLimit (fun x ↦ u_B x ω) 0 /
      ConservationLaw.rightLimit (fun x ↦ v_B x ω) 0 ≠ 0 := by
    rwa [leftLimit_eq_of_cwa (huA_cont_x ω hωA), hl_vA,
      rightLimit_eq_of_cwa (huB_cont_x ω hωB), hr_vB]
  exact ⟨hlim_ne,
    (flux_gluing_iff (hl_vA ▸ hvA0_ne ω hωA) (hr_vB ▸ hvB0_ne ω hωB)).not.mpr hlim_ne⟩

/-- **Theorem 3.13 (`\label{thm:bulksum}`, flux existence & uniqueness)**: when `𝒥_A + 𝒥_B = 0`
on a nonempty overlapping band gap `(max ω_low_A ω_low_B, min ω_high_A ω_high_B)`, there exists a
unique interface frequency `ω_m` where the flux impedances sum to zero, and at `ω_m` nonzero
scaling coefficients `(c_A, c_B)` glue the half-line solutions into a nontrivial, `L²(ℝ)`,
globally `0`-continuous flux-continuous Helmholtz interface mode. -/
theorem flux_existsUnique_interface_mode_of_bulkIndex_sum_eq_zero
    (huA_cont_x : ∀ w ∈ Ioo ω_low_A ω_high_A, ContinuousWithinAt (fun x ↦ u_A x w) (Iic 0) 0)
    (hvA_cont_x : ∀ w ∈ Ioo ω_low_A ω_high_A, ContinuousWithinAt (fun x ↦ v_A x w) (Iic 0) 0)
    (huB_cont_x : ∀ w ∈ Ioo ω_low_B ω_high_B, ContinuousWithinAt (fun x ↦ u_B x w) (Ici 0) 0)
    (hvB_cont_x : ∀ w ∈ Ioo ω_low_B ω_high_B, ContinuousWithinAt (fun x ↦ v_B x w) (Ici 0) 0)
    (h_overlap : max ω_low_A ω_low_B < min ω_high_A ω_high_B)
    (hsum : bulkIndex u_A_low + bulkIndex u_B_low = 0) :
    ∃! ω_m ∈ Ioo (max ω_low_A ω_low_B) (min ω_high_A ω_high_B),
      -(ConservationLaw.leftLimit (fun x ↦ u_A x ω_m) 0 /
          ConservationLaw.leftLimit (fun x ↦ v_A x ω_m) 0) +
        ConservationLaw.rightLimit (fun x ↦ u_B x ω_m) 0 /
          ConservationLaw.rightLimit (fun x ↦ v_B x ω_m) 0 = 0 ∧
      ∃ c_A c_B : ℝ, c_A ≠ 0 ∧ c_B ≠ 0 ∧
        HasFluxInterfaceGluing (fun x ↦ u_A x ω_m) (fun x ↦ v_A x ω_m)
          (fun x ↦ u_B x ω_m) (fun x ↦ v_B x ω_m) 0 c_A c_B ∧
        let u_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * u_A x ω_m else c_B * u_B x ω_m
        let v_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * v_A x ω_m else c_B * v_B x ω_m
        ContinuousAt u_mode 0 ∧ ContinuousAt v_mode 0 ∧ (∃ x : ℝ, u_mode x ≠ 0) ∧
          Integrable (fun x : ℝ ↦ u_mode x ^ 2) ∧
          (∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
            HasDerivAt u_mode (ε_A x ω_m * v_mode x) x ∧
              HasDerivAt v_mode (-μ₀_A * ω_m ^ 2 * u_mode x) x) ∧
          (∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
            HasDerivAt u_mode (ε_B x ω_m * v_mode x) x ∧
              HasDerivAt v_mode (-μ₀_B * ω_m ^ 2 * u_mode x) x) := by
  obtain ⟨ω_m, ⟨hω_mem, _⟩, huniq⟩ := existsUnique_add_zero_of_gap_cases hκ h_overlap hsum
    (flux_impedance_minus_gap (κ_edge := κ_edge) hω_A hμ₀_A hω_pos_A hS_A_sym hS_A_fin huA0_cont_w
      hvA0_cont_w hvA0_ne hdεA_nonneg huA_deriv_w hvA_deriv_w huA_deriv_x hvA_deriv_x hϕA_deriv_x
      hψA_deriv_x hWA_cont hWA_tendsto huA_int huA_pos hdεA_int hεA_sym_low hεA_sym_high
      hεA_bdd_low hεA_bdd_high huA_low huA_high hA_opp hA_conv_low hA_conv_high)
    (flux_impedance_plus_gap (κ_edge := κ_edge) hω_B hμ₀_B hω_pos_B hS_B_sym hS_B_fin huB0_cont_w
      hvB0_cont_w hvB0_ne hdεB_nonneg huB_deriv_w hvB_deriv_w huB_deriv_x hvB_deriv_x hϕB_deriv_x
      hψB_deriv_x hWB_cont hWB_tendsto huB_int huB_pos hdεB_int hεB_sym_low hεB_sym_high
      hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp hB_conv_low hB_conv_high)
  have hω_A_m := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hω_mem
  have hω_B_m := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hω_mem
  have hl_uA := leftLimit_eq_of_cwa (huA_cont_x ω_m hω_A_m)
  have hl_vA := leftLimit_eq_of_cwa (hvA_cont_x ω_m hω_A_m)
  have hr_uB := rightLimit_eq_of_cwa (huB_cont_x ω_m hω_B_m)
  have hr_vB := rightLimit_eq_of_cwa (hvB_cont_x ω_m hω_B_m)
  have hlim_Z : -(ConservationLaw.leftLimit (fun x ↦ u_A x ω_m) 0 /
      ConservationLaw.leftLimit (fun x ↦ v_A x ω_m) 0) +
      ConservationLaw.rightLimit (fun x ↦ u_B x ω_m) 0 /
      ConservationLaw.rightLimit (fun x ↦ v_B x ω_m) 0 = 0 := by rwa [hl_uA, hl_vA, hr_uB, hr_vB]
  obtain ⟨c_A, c_B, hc_A, hc_B, hgl⟩ := flux_gluing_nonzero_of_eq_zero
    (hl_vA ▸ hvA0_ne ω_m hω_A_m) (hr_vB ▸ hvB0_ne ω_m hω_B_m) hlim_Z
  obtain ⟨hgl_u, hgl_v⟩ := (hasFluxInterfaceGluing_iff _ _ _ _ _ _ _).mp hgl
  rw [hl_uA, hr_uB] at hgl_u; rw [hl_vA, hr_vB] at hgl_v
  let u_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * u_A x ω_m else c_B * u_B x ω_m
  let v_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * v_A x ω_m else c_B * v_B x ω_m
  have hu_nontriv : ∃ x : ℝ, u_mode x ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact (huA_pos ω_m hω_A_m).ne' (setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have hm := hzero x; dsimp only [u_mode] at hm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, mul_eq_zero] at hm
      rw [hm.resolve_left hc_A, sq, mul_zero])
  refine ⟨ω_m, ⟨hω_mem, hlim_Z, c_A, c_B, hc_A, hc_B, hgl,
      continuousAt_piecewise_zero ((huA_cont_x ω_m hω_A_m).const_mul c_A)
        ((huB_cont_x ω_m hω_B_m).const_mul c_B) hgl_u,
      continuousAt_piecewise_zero ((hvA_cont_x ω_m hω_A_m).const_mul c_A)
        ((hvB_cont_x ω_m hω_B_m).const_mul c_B) hgl_v,
      hu_nontriv, integrable_sq_piecewise c_A c_B (huA_int ω_m hω_A_m) (huB_int ω_m hω_B_m),
      fun x hx hxS ↦ ⟨(piecewise_hasDerivAt_left hx (huA_deriv_x ω_m hω_A_m x hx hxS)).congr_deriv
        (by dsimp only [v_mode]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]; ring),
        (piecewise_hasDerivAt_left hx (hvA_deriv_x ω_m hω_A_m x hx hxS)).congr_deriv
        (by dsimp only [u_mode]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]; ring)⟩,
      fun x hx hxS ↦ ⟨(piecewise_hasDerivAt_right hx (huB_deriv_x ω_m hω_B_m x hx hxS)).congr_deriv
        (by dsimp only [v_mode]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]; ring),
        (piecewise_hasDerivAt_right hx (hvB_deriv_x ω_m hω_B_m x hx hxS)).congr_deriv
        (by dsimp only [u_mode]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]; ring)⟩⟩,
    fun ω' ⟨hω', hZ', _⟩ ↦ by
      have hA := Ioo_subset_Ioo (le_max_left ω_low_A ω_low_B) (min_le_left ω_high_A ω_high_B) hω'
      have hB := Ioo_subset_Ioo (le_max_right ω_low_A ω_low_B) (min_le_right ω_high_A ω_high_B) hω'
      rw [leftLimit_eq_of_cwa (huA_cont_x ω' hA), leftLimit_eq_of_cwa (hvA_cont_x ω' hA),
        rightLimit_eq_of_cwa (huB_cont_x ω' hB), rightLimit_eq_of_cwa (hvB_cont_x ω' hB)] at hZ'
      exact huniq ω' ⟨hω', hZ'⟩⟩

end FluxBulkEdge

private theorem tendsto_flux_of_match {ε u' : ℝ → ℝ → ℝ} {ε₁ : ℝ → ℝ} {ω_low ω_high : ℝ}
    {l : Filter ℝ} {z : ℂ} (hl : Ioo ω_low ω_high ∈ l)
    (hε_eq : ∀ w ∈ Ioo ω_low ω_high, ε 0 w = ε₁ w)
    (ht : Tendsto (fun w ↦ (((1 / ε₁ w) * u' 0 w : ℝ) : ℂ)) l (𝓝 z)) :
    Tendsto (fun w ↦ (((1 / ε 0 w) * u' 0 w : ℝ) : ℂ)) l (𝓝 z) :=
  ht.congr' (Filter.eventually_of_mem hl fun w hw ↦ by dsimp only; rw [hε_eq w hw])

private theorem hasDerivAt_flux_zero {ε dε u' ϕ' : ℝ → ℝ → ℝ} {ω : ℝ} (hε0 : ε 0 ω ≠ 0)
    (hε_d : HasDerivAt (ε 0) (dε 0 ω) ω) (hu'_d : HasDerivAt (fun w ↦ u' 0 w) (ϕ' 0 ω) ω) :
    HasDerivAt (fun w ↦ (1 / ε 0 w) * u' 0 w)
      ((-dε 0 ω / ε 0 ω ^ 2) * u' 0 ω + (1 / ε 0 ω) * ϕ' 0 ω) ω :=
  (((hε_d.inv hε0).mul hu'_d).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp only [Pi.mul_apply, Pi.inv_apply, one_div])).congr_deriv
    (by rw [Pi.inv_apply]; ring)

private theorem continuousOn_inv_mul {ε u' : ℝ → ℝ → ℝ} {ε₁ : ℝ → ℝ} {s : Set ℝ}
    (hε₁_c : ContinuousOn ε₁ s) (hε₁_ne : ∀ w ∈ s, ε₁ w ≠ 0)
    (hu'0_c : ContinuousOn (fun w ↦ u' 0 w) s) (hε_m : ∀ w ∈ s, ε 0 w = ε₁ w) :
    ContinuousOn (fun w ↦ (1 / ε 0 w) * u' 0 w) s :=
  ((continuousOn_const.div hε₁_c hε₁_ne).mul hu'0_c).congr fun w hw ↦ by
    change (1 / ε 0 w) * u' 0 w = (1 / ε₁ w) * u' 0 w; rw [hε_m w hw]

private theorem integrableOn_inv_sq_neg {ε dε u' : ℝ → ℝ → ℝ} {s : Set ℝ} {ω : ℝ}
    (hs : MeasurableSet s) (h : IntegrableOn (fun x ↦ u' x ω ^ 2 * (-dε x ω / ε x ω ^ 2)) s) :
    IntegrableOn (fun x ↦ dε x ω * ((1 / ε x ω) * u' x ω) ^ 2) s :=
  h.neg.congr_fun (fun _ _ ↦ by rw [Pi.neg_apply]; ring) hs

private theorem fluxW_eq_impW (ε dε u u' ϕ ϕ' : ℝ → ℝ) :
    fluxWronskian u (fun y ↦ (1 / ε y) * u' y) ϕ
        (fun y ↦ (-dε y / ε y ^ 2) * u' y + (1 / ε y) * ϕ' y) =
      impedanceWronskian (fun y ↦ 1 / ε y) (fun y ↦ -dε y / ε y ^ 2) u u' ϕ ϕ' := by
  ext x; rw [fluxWronskian_apply, impedanceWronskian_apply]

private theorem deriv_u_of_flux_ne {ε u u' : ℝ → ℝ → ℝ} {ω x : ℝ} (hε : ε x ω ≠ 0)
    (hd : HasDerivAt (fun y ↦ u y ω) (u' x ω) x) :
    HasDerivAt (fun y ↦ u y ω) (ε x ω * ((1 / ε x ω) * u' x ω)) x :=
  hd.congr_deriv (by field_simp [hε])

private theorem deriv_ϕ_of_flux_ne {ε dε u' ϕ ϕ' : ℝ → ℝ → ℝ} {ω x : ℝ} (hε : ε x ω ≠ 0)
    (hd : HasDerivAt (fun y ↦ ϕ y ω) (ϕ' x ω) x) :
    HasDerivAt (fun y ↦ ϕ y ω) (dε x ω * ((1 / ε x ω) * u' x ω) +
      ε x ω * ((-dε x ω / ε x ω ^ 2) * u' x ω + (1 / ε x ω) * ϕ' x ω)) x :=
  hd.congr_deriv (by field_simp [hε]; ring)

private theorem cwa_inv_mul {ε u' : ℝ → ℝ → ℝ} {ε₁ : ℝ → ℝ} {s : Set ℝ} {w : ℝ} (hε₁ : ε₁ w ≠ 0)
    (hε_m : ε 0 w = ε₁ w) (hε_cwa : ContinuousWithinAt (fun x ↦ ε x w) s 0)
    (hu'_cwa : ContinuousWithinAt (fun x ↦ u' x w) s 0) :
    ContinuousWithinAt (fun x ↦ (1 / ε x w) * u' x w) s 0 :=
  (continuousWithinAt_const.div hε_cwa (hε_m ▸ hε₁)).mul hu'_cwa

private theorem left_flux_cwa_ne {u' : ℝ → ℝ → ℝ} {ε₁ : ℝ → ℝ} {ω : ℝ} (hε₁ : ε₁ ω ≠ 0)
    (hu'0 : u' 0 ω ≠ 0) (hu'_cwa : ContinuousWithinAt (fun x ↦ u' x ω) (Iic 0) 0) :
    (1 / ε₁ ω) * ConservationLaw.leftLimit (fun x ↦ u' x ω) 0 ≠ 0 :=
  leftLimit_eq_of_cwa hu'_cwa ▸ mul_ne_zero (one_div_ne_zero hε₁) hu'0

private theorem right_flux_cwa_ne {u' : ℝ → ℝ → ℝ} {ε₁ : ℝ → ℝ} {ω : ℝ} (hε₁ : ε₁ ω ≠ 0)
    (hu'0 : u' 0 ω ≠ 0) (hu'_cwa : ContinuousWithinAt (fun x ↦ u' x ω) (Ici 0) 0) :
    (1 / ε₁ ω) * ConservationLaw.rightLimit (fun x ↦ u' x ω) 0 ≠ 0 :=
  rightLimit_eq_of_cwa hu'_cwa ▸ mul_ne_zero (one_div_ne_zero hε₁) hu'0

private theorem gap_congr {Z₁ Z₂ : ℝ → ℝ} {u : ℝ → ℂ} {κ a b : ℝ} (hab : a < b)
    (heq : ∀ w ∈ Ioo a b, Z₁ w = Z₂ w)
    (hZ : ContinuousOn Z₂ (Ioo a b) ∧ StrictAntiOn Z₂ (Ioo a b) ∧
      (((κ = 0 ∧ bulkIndex u = 1) ∨ (κ = Real.pi ∧ bulkIndex u = -1)) →
        Tendsto Z₂ (𝓝[>] a) atTop ∧ Tendsto Z₂ (𝓝[<] b) (𝓝 0) ∧ ∀ ω ∈ Ioo a b, 0 < Z₂ ω) ∧
      (((κ = 0 ∧ bulkIndex u = -1) ∨ (κ = Real.pi ∧ bulkIndex u = 1)) →
        Tendsto Z₂ (𝓝[>] a) (𝓝 0) ∧ Tendsto Z₂ (𝓝[<] b) atBot ∧ ∀ ω ∈ Ioo a b, Z₂ ω < 0)) :
    ContinuousOn Z₁ (Ioo a b) ∧ StrictAntiOn Z₁ (Ioo a b) ∧
      (((κ = 0 ∧ bulkIndex u = 1) ∨ (κ = Real.pi ∧ bulkIndex u = -1)) →
        Tendsto Z₁ (𝓝[>] a) atTop ∧ Tendsto Z₁ (𝓝[<] b) (𝓝 0) ∧ ∀ ω ∈ Ioo a b, 0 < Z₁ ω) ∧
      (((κ = 0 ∧ bulkIndex u = -1) ∨ (κ = Real.pi ∧ bulkIndex u = 1)) →
        Tendsto Z₁ (𝓝[>] a) (𝓝 0) ∧ Tendsto Z₁ (𝓝[<] b) atBot ∧ ∀ ω ∈ Ioo a b, Z₁ ω < 0) :=
  have hevGT := Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun w hw ↦ (heq w hw).symm
  have hevLT := Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun w hw ↦ (heq w hw).symm
  ⟨hZ.1.congr heq, fun _ hx _ hy hxy ↦ by rw [heq _ hx, heq _ hy]; exact hZ.2.1 hx hy hxy,
    fun h ↦ let ⟨h1, h2, h3⟩ := hZ.2.2.1 h
      ⟨h1.congr' hevGT, h2.congr' hevLT, fun w hw ↦ (heq w hw).symm ▸ h3 w hw⟩,
    fun h ↦ let ⟨h1, h2, h3⟩ := hZ.2.2.2 h
      ⟨h1.congr' hevGT, h2.congr' hevLT, fun w hw ↦ (heq w hw).symm ▸ h3 w hw⟩⟩

section SharedBoundaryBulkEdge

variable {ε_A dε_A u_A u_A' ϕ_A ϕ_A' ε_B dε_B u_B u_B' ϕ_B ϕ_B' : ℝ → ℝ → ℝ} {ε₁ : ℝ → ℝ}
  {S_A S_B : Set ℝ} {μ₀_A μ₀_B κ_edge ω_low_A ω_high_A ω_low_B ω_high_B : ℝ}
  {lam_A_low lam_A_high lam_B_low lam_B_high : ℂ}
  {u_A_low v_A_low u_A_high v_A_high u_B_low v_B_low u_B_high v_B_high : ℝ → ℂ}

variable (hκ : κ_edge = 0 ∨ κ_edge = Real.pi)
  (hω_A : ω_low_A < ω_high_A) (hω_B : ω_low_B < ω_high_B) (hμ₀_A : 0 < μ₀_A) (hμ₀_B : 0 < μ₀_B)
  (hω_pos_A : ∀ ω ∈ Ioo ω_low_A ω_high_A, 0 < ω) (hω_pos_B : ∀ ω ∈ Ioo ω_low_B ω_high_B, 0 < ω)
  (hS_A_sym : ∀ x, 1 - x ∈ S_A ↔ x ∈ S_A) (hS_B_sym : ∀ x, 1 - x ∈ S_B ↔ x ∈ S_B)
  (hS_A_fin : ∀ b > (0 : ℝ), (S_A ∩ Ioo 0 b).Finite)
  (hS_B_fin : ∀ b > (0 : ℝ), (S_B ∩ Ioo 0 b).Finite)
  (hε₁_cont_A : ContinuousOn ε₁ (Ioo ω_low_A ω_high_A))
  (hε₁_cont_B : ContinuousOn ε₁ (Ioo ω_low_B ω_high_B))
  (hε₁_ne_A : ∀ w ∈ Ioo ω_low_A ω_high_A, ε₁ w ≠ 0)
  (hε₁_ne_B : ∀ w ∈ Ioo ω_low_B ω_high_B, ε₁ w ≠ 0)
  (hεA_match : ∀ w ∈ Ioo ω_low_A ω_high_A, ε_A 0 w = ε₁ w)
  (hεA_deriv_w : ∀ ω ∈ Ioo ω_low_A ω_high_A, HasDerivAt (ε_A 0) (dε_A 0 ω) ω)
  (hεA_ne : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A → ε_A x ω ≠ 0)
  (hdεA_nonneg : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A → 0 ≤ dε_A x ω)
  (huA0_cont_w : ContinuousOn (fun w ↦ u_A 0 w) (Ioo ω_low_A ω_high_A))
  (huA'0_cont_w : ContinuousOn (fun w ↦ u_A' 0 w) (Ioo ω_low_A ω_high_A))
  (huA'0_ne : ∀ w ∈ Ioo ω_low_A ω_high_A, u_A' 0 w ≠ 0)
  (huA_cont_x : ∀ w ∈ Ioo ω_low_A ω_high_A, ContinuousWithinAt (fun x ↦ u_A x w) (Iic 0) 0)
  (huA'_cont_x : ∀ w ∈ Ioo ω_low_A ω_high_A, ContinuousWithinAt (fun x ↦ u_A' x w) (Iic 0) 0)
  (huA_deriv_w : ∀ ω ∈ Ioo ω_low_A ω_high_A, HasDerivAt (fun w ↦ u_A 0 w) (ϕ_A 0 ω) ω)
  (huA'_deriv_w : ∀ ω ∈ Ioo ω_low_A ω_high_A, HasDerivAt (fun w ↦ u_A' 0 w) (ϕ_A' 0 ω) ω)
  (huA_deriv_x : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
    HasDerivAt (fun y ↦ u_A y ω) (u_A' x ω) x)
  (hϕA_deriv_x : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
    HasDerivAt (fun y ↦ ϕ_A y ω) (ϕ_A' x ω) x)
  (hhelm_A : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
    HasDerivAt (fun y ↦ (1 / ε_A y ω) * u_A' y ω) (-μ₀_A * ω ^ 2 * u_A x ω) x)
  (hhelm_deriv_A : ∀ ω ∈ Ioo ω_low_A ω_high_A, ∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
    HasDerivAt (fun y ↦ (-dε_A y ω / ε_A y ω ^ 2) * u_A' y ω + (1 / ε_A y ω) * ϕ_A' y ω)
      (-2 * μ₀_A * ω * u_A x ω - μ₀_A * ω ^ 2 * ϕ_A x ω) x)
  (hWA_cont : ∀ ω ∈ Ioo ω_low_A ω_high_A, ContinuousOn (impedanceWronskian
    (fun y ↦ 1 / ε_A y ω) (fun y ↦ -dε_A y ω / ε_A y ω ^ 2)
    (fun y ↦ u_A y ω) (fun y ↦ u_A' y ω) (fun y ↦ ϕ_A y ω) (fun y ↦ ϕ_A' y ω)) (Iic 0))
  (hWA_tendsto : ∀ ω ∈ Ioo ω_low_A ω_high_A, Tendsto (impedanceWronskian
    (fun y ↦ 1 / ε_A y ω) (fun y ↦ -dε_A y ω / ε_A y ω ^ 2)
    (fun y ↦ u_A y ω) (fun y ↦ u_A' y ω) (fun y ↦ ϕ_A y ω) (fun y ↦ ϕ_A' y ω)) atBot (𝓝 0))
  (huA_int : ∀ ω ∈ Ioo ω_low_A ω_high_A, IntegrableOn (fun x ↦ u_A x ω ^ 2) (Iio 0))
  (huA_pos : ∀ ω ∈ Ioo ω_low_A ω_high_A, 0 < ∫ x in Iio (0 : ℝ), u_A x ω ^ 2)
  (hdEA_int : ∀ ω ∈ Ioo ω_low_A ω_high_A,
    IntegrableOn (fun x ↦ u_A' x ω ^ 2 * (-dε_A x ω / ε_A x ω ^ 2)) (Iio 0))
  (hεA_sym_low : IsSymmetricCellFn (fun y ↦ ε_A y ω_low_A))
  (hεA_sym_high : IsSymmetricCellFn (fun y ↦ ε_A y ω_high_A))
  (hεA_bdd_low : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε_A x ω_low_A| ≤ M)
  (hεA_bdd_high : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε_A x ω_high_A| ≤ M)
  (huA_low : IsFluxBlochEigenmode μ₀_A ε_A S_A κ_edge ω_low_A lam_A_low u_A_low v_A_low)
  (huA_high : IsFluxBlochEigenmode μ₀_A ε_A S_A κ_edge ω_high_A lam_A_high u_A_high v_A_high)
  (hA_opp : (IsSymmetricCellFn u_A_low ∧ IsAntisymmetricCellFn u_A_high) ∨
    (IsAntisymmetricCellFn u_A_low ∧ IsSymmetricCellFn u_A_high))
  (hA_conv_low : ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun w ↦ (u_A 0 w : ℂ)) (𝓝[>] ω_low_A) (𝓝 (c * u_A_low 0)) ∧
    Tendsto (fun w ↦ (((1 / ε₁ w) * u_A' 0 w : ℝ) : ℂ)) (𝓝[>] ω_low_A) (𝓝 (c * v_A_low 0)))
  (hA_conv_high : ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun w ↦ (u_A 0 w : ℂ)) (𝓝[<] ω_high_A) (𝓝 (c * u_A_high 0)) ∧
    Tendsto (fun w ↦ (((1 / ε₁ w) * u_A' 0 w : ℝ) : ℂ)) (𝓝[<] ω_high_A) (𝓝 (c * v_A_high 0)))
  (hεB_match : ∀ w ∈ Ioo ω_low_B ω_high_B, ε_B 0 w = ε₁ w)
  (hεB_deriv_w : ∀ ω ∈ Ioo ω_low_B ω_high_B, HasDerivAt (ε_B 0) (dε_B 0 ω) ω)
  (hεB_ne : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B → ε_B x ω ≠ 0)
  (hdεB_nonneg : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B → 0 ≤ dε_B x ω)
  (huB0_cont_w : ContinuousOn (fun w ↦ u_B 0 w) (Ioo ω_low_B ω_high_B))
  (huB'0_cont_w : ContinuousOn (fun w ↦ u_B' 0 w) (Ioo ω_low_B ω_high_B))
  (huB'0_ne : ∀ w ∈ Ioo ω_low_B ω_high_B, u_B' 0 w ≠ 0)
  (huB_cont_x : ∀ w ∈ Ioo ω_low_B ω_high_B, ContinuousWithinAt (fun x ↦ u_B x w) (Ici 0) 0)
  (huB'_cont_x : ∀ w ∈ Ioo ω_low_B ω_high_B, ContinuousWithinAt (fun x ↦ u_B' x w) (Ici 0) 0)
  (huB_deriv_w : ∀ ω ∈ Ioo ω_low_B ω_high_B, HasDerivAt (fun w ↦ u_B 0 w) (ϕ_B 0 ω) ω)
  (huB'_deriv_w : ∀ ω ∈ Ioo ω_low_B ω_high_B, HasDerivAt (fun w ↦ u_B' 0 w) (ϕ_B' 0 ω) ω)
  (huB_deriv_x : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
    HasDerivAt (fun y ↦ u_B y ω) (u_B' x ω) x)
  (hϕB_deriv_x : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
    HasDerivAt (fun y ↦ ϕ_B y ω) (ϕ_B' x ω) x)
  (hhelm_B : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
    HasDerivAt (fun y ↦ (1 / ε_B y ω) * u_B' y ω) (-μ₀_B * ω ^ 2 * u_B x ω) x)
  (hhelm_deriv_B : ∀ ω ∈ Ioo ω_low_B ω_high_B, ∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
    HasDerivAt (fun y ↦ (-dε_B y ω / ε_B y ω ^ 2) * u_B' y ω + (1 / ε_B y ω) * ϕ_B' y ω)
      (-2 * μ₀_B * ω * u_B x ω - μ₀_B * ω ^ 2 * ϕ_B x ω) x)
  (hWB_cont : ∀ ω ∈ Ioo ω_low_B ω_high_B, ContinuousOn (impedanceWronskian
    (fun y ↦ 1 / ε_B y ω) (fun y ↦ -dε_B y ω / ε_B y ω ^ 2)
    (fun y ↦ u_B y ω) (fun y ↦ u_B' y ω) (fun y ↦ ϕ_B y ω) (fun y ↦ ϕ_B' y ω)) (Ici 0))
  (hWB_tendsto : ∀ ω ∈ Ioo ω_low_B ω_high_B, Tendsto (impedanceWronskian
    (fun y ↦ 1 / ε_B y ω) (fun y ↦ -dε_B y ω / ε_B y ω ^ 2)
    (fun y ↦ u_B y ω) (fun y ↦ u_B' y ω) (fun y ↦ ϕ_B y ω) (fun y ↦ ϕ_B' y ω)) atTop (𝓝 0))
  (huB_int : ∀ ω ∈ Ioo ω_low_B ω_high_B, IntegrableOn (fun x ↦ u_B x ω ^ 2) (Ioi 0))
  (huB_pos : ∀ ω ∈ Ioo ω_low_B ω_high_B, 0 < ∫ x in Ioi (0 : ℝ), u_B x ω ^ 2)
  (hdEB_int : ∀ ω ∈ Ioo ω_low_B ω_high_B,
    IntegrableOn (fun x ↦ u_B' x ω ^ 2 * (-dε_B x ω / ε_B x ω ^ 2)) (Ioi 0))
  (hεB_sym_low : IsSymmetricCellFn (fun y ↦ ε_B y ω_low_B))
  (hεB_sym_high : IsSymmetricCellFn (fun y ↦ ε_B y ω_high_B))
  (hεB_bdd_low : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε_B x ω_low_B| ≤ M)
  (hεB_bdd_high : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |ε_B x ω_high_B| ≤ M)
  (huB_low : IsFluxBlochEigenmode μ₀_B ε_B S_B κ_edge ω_low_B lam_B_low u_B_low v_B_low)
  (huB_high : IsFluxBlochEigenmode μ₀_B ε_B S_B κ_edge ω_high_B lam_B_high u_B_high v_B_high)
  (hB_opp : (IsSymmetricCellFn u_B_low ∧ IsAntisymmetricCellFn u_B_high) ∨
    (IsAntisymmetricCellFn u_B_low ∧ IsSymmetricCellFn u_B_high))
  (hB_conv_low : ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun w ↦ (u_B 0 w : ℂ)) (𝓝[>] ω_low_B) (𝓝 (c * u_B_low 0)) ∧
    Tendsto (fun w ↦ (((1 / ε₁ w) * u_B' 0 w : ℝ) : ℂ)) (𝓝[>] ω_low_B) (𝓝 (c * v_B_low 0)))
  (hB_conv_high : ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun w ↦ (u_B 0 w : ℂ)) (𝓝[<] ω_high_B) (𝓝 (c * u_B_high 0)) ∧
    Tendsto (fun w ↦ (((1 / ε₁ w) * u_B' 0 w : ℝ) : ℂ)) (𝓝[<] ω_high_B) (𝓝 (c * v_B_high 0)))

include hω_A hμ₀_A hω_pos_A hS_A_sym hS_A_fin hε₁_cont_A hε₁_ne_A hεA_match hεA_deriv_w hεA_ne
  hdεA_nonneg huA0_cont_w huA'0_cont_w huA'0_ne huA_cont_x huA'_cont_x huA_deriv_w huA'_deriv_w
  huA_deriv_x hϕA_deriv_x hhelm_A hhelm_deriv_A hWA_cont hWA_tendsto huA_int huA_pos hdEA_int
  hεA_sym_low hεA_sym_high hεA_bdd_low hεA_bdd_high huA_low huA_high hA_opp hA_conv_low
  hA_conv_high in
private theorem shared_A_gap :
    ContinuousOn (freqSurfaceImpedanceMinus ε₁ u_A u_A' 0) (Ioo ω_low_A ω_high_A) ∧
      StrictAntiOn (freqSurfaceImpedanceMinus ε₁ u_A u_A' 0) (Ioo ω_low_A ω_high_A) ∧
      (((κ_edge = 0 ∧ bulkIndex u_A_low = 1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_A_low = -1)) →
        Tendsto (freqSurfaceImpedanceMinus ε₁ u_A u_A' 0) (𝓝[>] ω_low_A) atTop ∧
          Tendsto (freqSurfaceImpedanceMinus ε₁ u_A u_A' 0) (𝓝[<] ω_high_A) (𝓝 0) ∧
          ∀ ω ∈ Ioo ω_low_A ω_high_A, 0 < freqSurfaceImpedanceMinus ε₁ u_A u_A' 0 ω) ∧
      (((κ_edge = 0 ∧ bulkIndex u_A_low = -1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_A_low = 1)) →
        Tendsto (freqSurfaceImpedanceMinus ε₁ u_A u_A' 0) (𝓝[>] ω_low_A) (𝓝 0) ∧
          Tendsto (freqSurfaceImpedanceMinus ε₁ u_A u_A' 0) (𝓝[<] ω_high_A) atBot ∧
          ∀ ω ∈ Ioo ω_low_A ω_high_A, freqSurfaceImpedanceMinus ε₁ u_A u_A' 0 ω < 0) :=
  gap_congr hω_A (fun w hw ↦ by
      rw [freqSurfaceImpedanceMinus_def, surfaceImpedanceMinus_def,
        leftLimit_eq_of_cwa (huA_cont_x w hw), leftLimit_eq_of_cwa (huA'_cont_x w hw),
        hεA_match w hw])
    (flux_impedance_minus_gap (κ_edge := κ_edge) (v_A := fun y w ↦ (1 / ε_A y w) * u_A' y w)
      (ψ_A := fun y w ↦ (-dε_A y w / ε_A y w ^ 2) * u_A' y w + (1 / ε_A y w) * ϕ_A' y w)
      hω_A hμ₀_A hω_pos_A hS_A_sym hS_A_fin huA0_cont_w
      (continuousOn_inv_mul hε₁_cont_A hε₁_ne_A huA'0_cont_w hεA_match)
      (fun w hw ↦ mul_ne_zero (one_div_ne_zero (hεA_match w hw ▸ hε₁_ne_A w hw)) (huA'0_ne w hw))
      hdεA_nonneg huA_deriv_w (fun ω hω ↦ hasDerivAt_flux_zero (hεA_match ω hω ▸ hε₁_ne_A ω hω)
        (hεA_deriv_w ω hω) (huA'_deriv_w ω hω))
      (fun ω hω x hx hxS ↦ deriv_u_of_flux_ne (hεA_ne ω hω x hx hxS) (huA_deriv_x ω hω x hx hxS))
      hhelm_A (fun ω hω x hx hxS ↦ deriv_ϕ_of_flux_ne (hεA_ne ω hω x hx hxS)
        (hϕA_deriv_x ω hω x hx hxS)) hhelm_deriv_A
      (fun ω hω ↦ (fluxW_eq_impW _ _ _ _ _ _).symm ▸ hWA_cont ω hω)
      (fun ω hω ↦ (fluxW_eq_impW _ _ _ _ _ _).symm ▸ hWA_tendsto ω hω)
      huA_int huA_pos (fun ω hω ↦ integrableOn_inv_sq_neg measurableSet_Iio (hdEA_int ω hω))
      hεA_sym_low hεA_sym_high hεA_bdd_low hεA_bdd_high huA_low huA_high hA_opp
      (let ⟨c, hc, h1, h2⟩ := hA_conv_low; ⟨c, hc, h1,
        tendsto_flux_of_match (Ioo_mem_nhdsGT hω_A) hεA_match h2⟩)
      (let ⟨c, hc, h1, h2⟩ := hA_conv_high; ⟨c, hc, h1,
        tendsto_flux_of_match (Ioo_mem_nhdsLT hω_A) hεA_match h2⟩))

include hω_B hμ₀_B hω_pos_B hS_B_sym hS_B_fin hε₁_cont_B hε₁_ne_B hεB_match hεB_deriv_w hεB_ne
  hdεB_nonneg huB0_cont_w huB'0_cont_w huB'0_ne huB_cont_x huB'_cont_x huB_deriv_w huB'_deriv_w
  huB_deriv_x hϕB_deriv_x hhelm_B hhelm_deriv_B hWB_cont hWB_tendsto huB_int huB_pos hdEB_int
  hεB_sym_low hεB_sym_high hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp hB_conv_low
  hB_conv_high in
private theorem shared_B_gap :
    ContinuousOn (freqSurfaceImpedancePlus ε₁ u_B u_B' 0) (Ioo ω_low_B ω_high_B) ∧
      StrictAntiOn (freqSurfaceImpedancePlus ε₁ u_B u_B' 0) (Ioo ω_low_B ω_high_B) ∧
      (((κ_edge = 0 ∧ bulkIndex u_B_low = 1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_B_low = -1)) →
        Tendsto (freqSurfaceImpedancePlus ε₁ u_B u_B' 0) (𝓝[>] ω_low_B) atTop ∧
          Tendsto (freqSurfaceImpedancePlus ε₁ u_B u_B' 0) (𝓝[<] ω_high_B) (𝓝 0) ∧
          ∀ ω ∈ Ioo ω_low_B ω_high_B, 0 < freqSurfaceImpedancePlus ε₁ u_B u_B' 0 ω) ∧
      (((κ_edge = 0 ∧ bulkIndex u_B_low = -1) ∨ (κ_edge = Real.pi ∧ bulkIndex u_B_low = 1)) →
        Tendsto (freqSurfaceImpedancePlus ε₁ u_B u_B' 0) (𝓝[>] ω_low_B) (𝓝 0) ∧
          Tendsto (freqSurfaceImpedancePlus ε₁ u_B u_B' 0) (𝓝[<] ω_high_B) atBot ∧
          ∀ ω ∈ Ioo ω_low_B ω_high_B, freqSurfaceImpedancePlus ε₁ u_B u_B' 0 ω < 0) :=
  gap_congr hω_B (fun w hw ↦ by
      rw [freqSurfaceImpedancePlus_def, surfaceImpedancePlus_def,
        rightLimit_eq_of_cwa (huB_cont_x w hw), rightLimit_eq_of_cwa (huB'_cont_x w hw),
        hεB_match w hw])
    (flux_impedance_plus_gap (κ_edge := κ_edge) (v_B := fun y w ↦ (1 / ε_B y w) * u_B' y w)
      (ψ_B := fun y w ↦ (-dε_B y w / ε_B y w ^ 2) * u_B' y w + (1 / ε_B y w) * ϕ_B' y w)
      hω_B hμ₀_B hω_pos_B hS_B_sym hS_B_fin huB0_cont_w
      (continuousOn_inv_mul hε₁_cont_B hε₁_ne_B huB'0_cont_w hεB_match)
      (fun w hw ↦ mul_ne_zero (one_div_ne_zero (hεB_match w hw ▸ hε₁_ne_B w hw)) (huB'0_ne w hw))
      hdεB_nonneg huB_deriv_w (fun ω hω ↦ hasDerivAt_flux_zero (hεB_match ω hω ▸ hε₁_ne_B ω hω)
        (hεB_deriv_w ω hω) (huB'_deriv_w ω hω))
      (fun ω hω x hx hxS ↦ deriv_u_of_flux_ne (hεB_ne ω hω x hx hxS) (huB_deriv_x ω hω x hx hxS))
      hhelm_B (fun ω hω x hx hxS ↦ deriv_ϕ_of_flux_ne (hεB_ne ω hω x hx hxS)
        (hϕB_deriv_x ω hω x hx hxS)) hhelm_deriv_B
      (fun ω hω ↦ (fluxW_eq_impW _ _ _ _ _ _).symm ▸ hWB_cont ω hω)
      (fun ω hω ↦ (fluxW_eq_impW _ _ _ _ _ _).symm ▸ hWB_tendsto ω hω)
      huB_int huB_pos (fun ω hω ↦ integrableOn_inv_sq_neg measurableSet_Ioi (hdEB_int ω hω))
      hεB_sym_low hεB_sym_high hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp
      (let ⟨c, hc, h1, h2⟩ := hB_conv_low; ⟨c, hc, h1,
        tendsto_flux_of_match (Ioo_mem_nhdsGT hω_B) hεB_match h2⟩)
      (let ⟨c, hc, h1, h2⟩ := hB_conv_high; ⟨c, hc, h1,
        tendsto_flux_of_match (Ioo_mem_nhdsLT hω_B) hεB_match h2⟩))

include hκ hω_A hω_B hμ₀_A hμ₀_B hω_pos_A hω_pos_B hS_A_sym hS_B_sym hS_A_fin hS_B_fin hε₁_cont_A
  hε₁_cont_B hε₁_ne_A hε₁_ne_B hεA_match hεA_deriv_w hεA_ne hdεA_nonneg huA0_cont_w huA'0_cont_w
  huA'0_ne huA_cont_x huA'_cont_x huA_deriv_w huA'_deriv_w huA_deriv_x hϕA_deriv_x hhelm_A
  hhelm_deriv_A hWA_cont hWA_tendsto huA_int huA_pos hdEA_int hεA_sym_low hεA_sym_high hεA_bdd_low
  hεA_bdd_high huA_low huA_high hA_opp hA_conv_low hA_conv_high hεB_match hεB_deriv_w hεB_ne
  hdεB_nonneg huB0_cont_w huB'0_cont_w huB'0_ne huB_cont_x huB'_cont_x huB_deriv_w huB'_deriv_w
  huB_deriv_x hϕB_deriv_x hhelm_B hhelm_deriv_B hWB_cont hWB_tendsto huB_int huB_pos hdEB_int
  hεB_sym_low hεB_sym_high hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp hB_conv_low hB_conv_high

private theorem shared_existsUnique_zero
    (h_overlap : max ω_low_A ω_low_B < min ω_high_A ω_high_B)
    (hsum : bulkIndex u_A_low + bulkIndex u_B_low = 0) :
    ∃! ω_m ∈ Ioo (max ω_low_A ω_low_B) (min ω_high_A ω_high_B),
      freqSurfaceImpedanceMinus ε₁ u_A u_A' 0 ω_m +
        freqSurfaceImpedancePlus ε₁ u_B u_B' 0 ω_m = 0 :=
  existsUnique_add_zero_of_gap_cases hκ h_overlap hsum
    (shared_A_gap (κ_edge := κ_edge) hω_A hμ₀_A hω_pos_A hS_A_sym hS_A_fin hε₁_cont_A hε₁_ne_A
      hεA_match hεA_deriv_w hεA_ne hdεA_nonneg huA0_cont_w huA'0_cont_w huA'0_ne huA_cont_x
      huA'_cont_x huA_deriv_w huA'_deriv_w huA_deriv_x hϕA_deriv_x hhelm_A hhelm_deriv_A hWA_cont
      hWA_tendsto huA_int huA_pos hdEA_int hεA_sym_low hεA_sym_high hεA_bdd_low hεA_bdd_high
      huA_low huA_high hA_opp hA_conv_low hA_conv_high)
    (shared_B_gap (κ_edge := κ_edge) hω_B hμ₀_B hω_pos_B hS_B_sym hS_B_fin hε₁_cont_B hε₁_ne_B
      hεB_match hεB_deriv_w hεB_ne hdεB_nonneg huB0_cont_w huB'0_cont_w huB'0_ne huB_cont_x
      huB'_cont_x huB_deriv_w huB'_deriv_w huB_deriv_x hϕB_deriv_x hhelm_B hhelm_deriv_B hWB_cont
      hWB_tendsto huB_int huB_pos hdEB_int hεB_sym_low hεB_sym_high hεB_bdd_low hεB_bdd_high
      huB_low huB_high hB_opp hB_conv_low hB_conv_high)

/-- **Theorem 3.13 (`\label{thm:bulksum}`, `freqSurfaceImpedance` non-existence)**: when
`𝒥_A + 𝒥_B ≠ 0`, `Z⁻(ω) + Z⁺(ω) ≠ 0` and no nontrivial `HasInterfaceGluing` exists on
`(max ω_low_A ω_low_B, min ω_high_A ω_high_B)`. -/
theorem no_interface_mode_of_bulkIndex_sum_ne_zero
    (hsum : bulkIndex u_A_low + bulkIndex u_B_low ≠ 0) :
    ∀ ω ∈ Ioo (max ω_low_A ω_low_B) (min ω_high_A ω_high_B),
      freqSurfaceImpedanceMinus ε₁ u_A u_A' 0 ω + freqSurfaceImpedancePlus ε₁ u_B u_B' 0 ω ≠ 0 ∧
        ¬ ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧
          HasInterfaceGluing ε₁ (fun x ↦ u_A x ω) (fun x ↦ u_A' x ω)
            (fun x ↦ u_B x ω) (fun x ↦ u_B' x ω) 0 ω c_A c_B := by
  obtain ⟨_, _, hA_pos, hA_neg⟩ := shared_A_gap (κ_edge := κ_edge) hω_A hμ₀_A hω_pos_A hS_A_sym
    hS_A_fin hε₁_cont_A hε₁_ne_A hεA_match hεA_deriv_w hεA_ne hdεA_nonneg huA0_cont_w huA'0_cont_w
    huA'0_ne huA_cont_x huA'_cont_x huA_deriv_w huA'_deriv_w huA_deriv_x hϕA_deriv_x hhelm_A
    hhelm_deriv_A hWA_cont hWA_tendsto huA_int huA_pos hdEA_int hεA_sym_low hεA_sym_high
    hεA_bdd_low hεA_bdd_high huA_low huA_high hA_opp hA_conv_low hA_conv_high
  obtain ⟨_, _, hB_pos, hB_neg⟩ := shared_B_gap (κ_edge := κ_edge) hω_B hμ₀_B hω_pos_B hS_B_sym
    hS_B_fin hε₁_cont_B hε₁_ne_B hεB_match hεB_deriv_w hεB_ne hdεB_nonneg huB0_cont_w huB'0_cont_w
    huB'0_ne huB_cont_x huB'_cont_x huB_deriv_w huB'_deriv_w huB_deriv_x hϕB_deriv_x hhelm_B
    hhelm_deriv_B hWB_cont hWB_tendsto huB_int huB_pos hdEB_int hεB_sym_low hεB_sym_high
    hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp hB_conv_low hB_conv_high
  intro ω hω
  have hωA := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hω
  have hωB := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hω
  have heq_bi := bulkIndex_eq_of_add_ne_zero u_A_low u_B_low hsum
  have hZ_ne : freqSurfaceImpedanceMinus ε₁ u_A u_A' 0 ω +
      freqSurfaceImpedancePlus ε₁ u_B u_B' 0 ω ≠ 0 := by
    rcases bulkIndex_mem_pair u_A_low with hbiA | hbiA <;> have hb := heq_bi ▸ hbiA <;>
      rcases hκ with rfl | rfl
    · linarith [(hA_pos (.inl ⟨rfl, hbiA⟩)).2.2 ω hωA, (hB_pos (.inl ⟨rfl, hb⟩)).2.2 ω hωB]
    · linarith [(hA_neg (.inr ⟨rfl, hbiA⟩)).2.2 ω hωA, (hB_neg (.inr ⟨rfl, hb⟩)).2.2 ω hωB]
    · linarith [(hA_neg (.inl ⟨rfl, hbiA⟩)).2.2 ω hωA, (hB_neg (.inl ⟨rfl, hb⟩)).2.2 ω hωB]
    · linarith [(hA_pos (.inr ⟨rfl, hbiA⟩)).2.2 ω hωA, (hB_pos (.inr ⟨rfl, hb⟩)).2.2 ω hωB]
  refine ⟨hZ_ne, (impedance_gluing_iff
    (left_flux_cwa_ne (hε₁_ne_A ω hωA) (huA'0_ne ω hωA) (huA'_cont_x ω hωA))
    (right_flux_cwa_ne (hε₁_ne_B ω hωB) (huB'0_ne ω hωB) (huB'_cont_x ω hωB))).not.mpr
      (by rwa [freqSurfaceImpedanceMinus_def, freqSurfaceImpedancePlus_def] at hZ_ne)⟩

/-- **Theorem 3.13 (`\label{thm:bulksum}`, `freqSurfaceImpedance` existence & uniqueness)**: when
`𝒥_A + 𝒥_B = 0` on a nonempty overlapping gap, there exists a unique frequency `ω_m` where
`Z⁻(ω_m) + Z⁺(ω_m) = 0`, with nonzero `HasInterfaceGluing` and a nontrivial, `L²(ℝ)`,
globally `0`-continuous Helmholtz interface mode. -/
theorem existsUnique_interface_mode_of_bulkIndex_sum_eq_zero
    (hεA_cont_x : ∀ w ∈ Ioo ω_low_A ω_high_A, ContinuousWithinAt (fun x ↦ ε_A x w) (Iic 0) 0)
    (hεB_cont_x : ∀ w ∈ Ioo ω_low_B ω_high_B, ContinuousWithinAt (fun x ↦ ε_B x w) (Ici 0) 0)
    (h_overlap : max ω_low_A ω_low_B < min ω_high_A ω_high_B)
    (hsum : bulkIndex u_A_low + bulkIndex u_B_low = 0) :
    ∃! ω_m ∈ Ioo (max ω_low_A ω_low_B) (min ω_high_A ω_high_B),
      freqSurfaceImpedanceMinus ε₁ u_A u_A' 0 ω_m + freqSurfaceImpedancePlus ε₁ u_B u_B' 0 ω_m = 0 ∧
        ∃ c_A c_B : ℝ, c_A ≠ 0 ∧ c_B ≠ 0 ∧
          HasInterfaceGluing ε₁ (fun x ↦ u_A x ω_m) (fun x ↦ u_A' x ω_m)
            (fun x ↦ u_B x ω_m) (fun x ↦ u_B' x ω_m) 0 ω_m c_A c_B ∧
          let u_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * u_A x ω_m else c_B * u_B x ω_m
          let v_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * ((1 / ε_A x ω_m) * u_A' x ω_m)
            else c_B * ((1 / ε_B x ω_m) * u_B' x ω_m)
          ContinuousAt u_mode 0 ∧ ContinuousAt v_mode 0 ∧ (∃ x : ℝ, u_mode x ≠ 0) ∧
            Integrable (fun x : ℝ ↦ u_mode x ^ 2) ∧
            (∀ x ∈ Iio (0 : ℝ), x ∉ S_A →
              HasDerivAt u_mode (c_A * u_A' x ω_m) x ∧
                HasDerivAt v_mode (-μ₀_A * ω_m ^ 2 * u_mode x) x) ∧
            (∀ x ∈ Ioi (0 : ℝ), x ∉ S_B →
              HasDerivAt u_mode (c_B * u_B' x ω_m) x ∧
                HasDerivAt v_mode (-μ₀_B * ω_m ^ 2 * u_mode x) x) := by
  obtain ⟨ω_m, ⟨hω_mem, hZ_m⟩, huniq⟩ := shared_existsUnique_zero hκ hω_A hω_B hμ₀_A hμ₀_B hω_pos_A
    hω_pos_B hS_A_sym hS_B_sym hS_A_fin hS_B_fin hε₁_cont_A hε₁_cont_B hε₁_ne_A hε₁_ne_B hεA_match
    hεA_deriv_w hεA_ne hdεA_nonneg huA0_cont_w huA'0_cont_w huA'0_ne huA_cont_x huA'_cont_x
    huA_deriv_w huA'_deriv_w huA_deriv_x hϕA_deriv_x hhelm_A hhelm_deriv_A hWA_cont hWA_tendsto
    huA_int huA_pos hdEA_int hεA_sym_low hεA_sym_high hεA_bdd_low hεA_bdd_high huA_low huA_high
    hA_opp hA_conv_low hA_conv_high hεB_match hεB_deriv_w hεB_ne hdεB_nonneg huB0_cont_w
    huB'0_cont_w huB'0_ne huB_cont_x huB'_cont_x huB_deriv_w huB'_deriv_w huB_deriv_x hϕB_deriv_x
    hhelm_B hhelm_deriv_B hWB_cont hWB_tendsto huB_int huB_pos hdEB_int hεB_sym_low hεB_sym_high
    hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp hB_conv_low hB_conv_high h_overlap hsum
  have hω_A_m := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hω_mem
  have hω_B_m := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hω_mem
  have hl_uA := leftLimit_eq_of_cwa (huA_cont_x ω_m hω_A_m)
  have hr_uB := rightLimit_eq_of_cwa (huB_cont_x ω_m hω_B_m)
  have hvA_cwa := cwa_inv_mul (hε₁_ne_A ω_m hω_A_m) (hεA_match ω_m hω_A_m) (hεA_cont_x ω_m hω_A_m)
    (huA'_cont_x ω_m hω_A_m)
  have hvB_cwa := cwa_inv_mul (hε₁_ne_B ω_m hω_B_m) (hεB_match ω_m hω_B_m) (hεB_cont_x ω_m hω_B_m)
    (huB'_cont_x ω_m hω_B_m)
  have hl_vA := leftLimit_eq_of_cwa hvA_cwa; have hr_vB := rightLimit_eq_of_cwa hvB_cwa
  have hZ_flux : -(ConservationLaw.leftLimit (fun x ↦ u_A x ω_m) 0 /
      ConservationLaw.leftLimit (fun x ↦ (1 / ε_A x ω_m) * u_A' x ω_m) 0) +
      ConservationLaw.rightLimit (fun x ↦ u_B x ω_m) 0 /
      ConservationLaw.rightLimit (fun x ↦ (1 / ε_B x ω_m) * u_B' x ω_m) 0 = 0 := by
    rw [hl_uA, hl_vA, hr_uB, hr_vB, hεA_match ω_m hω_A_m, hεB_match ω_m hω_B_m]
    simpa only [freqSurfaceImpedanceMinus_def, freqSurfaceImpedancePlus_def,
      surfaceImpedanceMinus_def, surfaceImpedancePlus_def, hl_uA, hr_uB,
      leftLimit_eq_of_cwa (huA'_cont_x ω_m hω_A_m),
      rightLimit_eq_of_cwa (huB'_cont_x ω_m hω_B_m)] using hZ_m
  obtain ⟨c_A, c_B, hc_A, hc_B, hgl_flux⟩ := flux_gluing_nonzero_of_eq_zero
    (hl_vA ▸ (hεA_match ω_m hω_A_m).symm ▸ mul_ne_zero (one_div_ne_zero (hε₁_ne_A ω_m hω_A_m))
      (huA'0_ne ω_m hω_A_m))
    (hr_vB ▸ (hεB_match ω_m hω_B_m).symm ▸ mul_ne_zero (one_div_ne_zero (hε₁_ne_B ω_m hω_B_m))
      (huB'0_ne ω_m hω_B_m)) hZ_flux
  obtain ⟨hgl_u, hgl_v⟩ := (hasFluxInterfaceGluing_iff _ _ _ _ _ _ _).mp hgl_flux
  rw [hl_uA, hr_uB] at hgl_u; rw [hl_vA, hr_vB] at hgl_v
  let u_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * u_A x ω_m else c_B * u_B x ω_m
  let v_mode : ℝ → ℝ := fun x ↦ if x ≤ 0 then c_A * ((1 / ε_A x ω_m) * u_A' x ω_m)
    else c_B * ((1 / ε_B x ω_m) * u_B' x ω_m)
  refine ⟨ω_m, ⟨hω_mem, hZ_m, c_A, c_B, hc_A, hc_B,
      by rw [hasInterfaceGluing_iff, hl_uA, hr_uB, leftLimit_eq_of_cwa (huA'_cont_x ω_m hω_A_m),
           rightLimit_eq_of_cwa (huB'_cont_x ω_m hω_B_m)]
         exact ⟨hgl_u, by simpa only [hεA_match ω_m hω_A_m, hεB_match ω_m hω_B_m] using hgl_v⟩,
      continuousAt_piecewise_zero ((huA_cont_x ω_m hω_A_m).const_mul c_A)
        ((huB_cont_x ω_m hω_B_m).const_mul c_B) hgl_u,
      continuousAt_piecewise_zero (hvA_cwa.const_mul c_A) (hvB_cwa.const_mul c_B) hgl_v,
      by by_contra hzero; push Not at hzero
         exact (huA_pos ω_m hω_A_m).ne' (setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
           have hm := hzero x; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, mul_eq_zero] at hm
           rw [hm.resolve_left hc_A, sq, mul_zero]),
      integrable_sq_piecewise c_A c_B (huA_int ω_m hω_A_m) (huB_int ω_m hω_B_m),
      fun x hx hxS ↦ ⟨piecewise_hasDerivAt_left hx (huA_deriv_x ω_m hω_A_m x hx hxS),
        (piecewise_hasDerivAt_left hx (hhelm_A ω_m hω_A_m x hx hxS)).congr_deriv (by
          dsimp only [u_mode]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]; ring)⟩,
      fun x hx hxS ↦ ⟨piecewise_hasDerivAt_right hx (huB_deriv_x ω_m hω_B_m x hx hxS),
        (piecewise_hasDerivAt_right hx (hhelm_B ω_m hω_B_m x hx hxS)).congr_deriv (by
          dsimp only [u_mode]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]; ring)⟩⟩,
    fun ω' ⟨hω', hZ', _⟩ ↦ huniq ω' ⟨hω', hZ'⟩⟩

/-- **Theorem 3.13 (`\label{thm:bulksum}`, interface gluing non-existence)**: when
`𝒥_A + 𝒥_B ≠ 0`, no nontrivial `HasInterfaceGluing` exists on
`(max ω_low_A ω_low_B, min ω_high_A ω_high_B)`. -/
theorem no_interface_gluing_of_bulkIndex_sum_ne_zero
    (hsum : bulkIndex u_A_low + bulkIndex u_B_low ≠ 0) :
    ∀ ω ∈ Ioo (max ω_low_A ω_low_B) (min ω_high_A ω_high_B),
      ¬ ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧
        HasInterfaceGluing ε₁ (fun x ↦ u_A x ω) (fun x ↦ u_A' x ω)
          (fun x ↦ u_B x ω) (fun x ↦ u_B' x ω) 0 ω c_A c_B := fun ω hω ↦
  (no_interface_mode_of_bulkIndex_sum_ne_zero hκ hω_A hω_B hμ₀_A hμ₀_B hω_pos_A hω_pos_B hS_A_sym
    hS_B_sym hS_A_fin hS_B_fin hε₁_cont_A hε₁_cont_B hε₁_ne_A hε₁_ne_B hεA_match hεA_deriv_w hεA_ne
    hdεA_nonneg huA0_cont_w huA'0_cont_w huA'0_ne huA_cont_x huA'_cont_x huA_deriv_w huA'_deriv_w
    huA_deriv_x hϕA_deriv_x hhelm_A hhelm_deriv_A hWA_cont hWA_tendsto huA_int huA_pos hdEA_int
    hεA_sym_low hεA_sym_high hεA_bdd_low hεA_bdd_high huA_low huA_high hA_opp hA_conv_low
    hA_conv_high hεB_match hεB_deriv_w hεB_ne hdεB_nonneg huB0_cont_w huB'0_cont_w huB'0_ne
    huB_cont_x huB'_cont_x huB_deriv_w huB'_deriv_w huB_deriv_x hϕB_deriv_x hhelm_B hhelm_deriv_B
    hWB_cont hWB_tendsto huB_int huB_pos hdEB_int hεB_sym_low hεB_sym_high hεB_bdd_low
    hεB_bdd_high huB_low huB_high hB_opp hB_conv_low hB_conv_high hsum ω hω).2

/-- **Theorem 3.13 (`\label{thm:bulksum}`, interface gluing existence & uniqueness)**: when
`𝒥_A + 𝒥_B = 0` on a nonempty overlapping gap, there exists a unique frequency `ω_m` admitting a
nontrivial `HasInterfaceGluing`. -/
theorem existsUnique_interface_gluing_of_bulkIndex_sum_eq_zero
    (h_overlap : max ω_low_A ω_low_B < min ω_high_A ω_high_B)
    (hsum : bulkIndex u_A_low + bulkIndex u_B_low = 0) :
    ∃! ω_m ∈ Ioo (max ω_low_A ω_low_B) (min ω_high_A ω_high_B),
      ∃ c_A c_B : ℝ, (c_A ≠ 0 ∨ c_B ≠ 0) ∧
        HasInterfaceGluing ε₁ (fun x ↦ u_A x ω_m) (fun x ↦ u_A' x ω_m)
          (fun x ↦ u_B x ω_m) (fun x ↦ u_B' x ω_m) 0 ω_m c_A c_B := by
  obtain ⟨ω_m, ⟨hω_mem, hZ_m⟩, huniq⟩ := shared_existsUnique_zero hκ hω_A hω_B hμ₀_A hμ₀_B hω_pos_A
    hω_pos_B hS_A_sym hS_B_sym hS_A_fin hS_B_fin hε₁_cont_A hε₁_cont_B hε₁_ne_A hε₁_ne_B hεA_match
    hεA_deriv_w hεA_ne hdεA_nonneg huA0_cont_w huA'0_cont_w huA'0_ne huA_cont_x huA'_cont_x
    huA_deriv_w huA'_deriv_w huA_deriv_x hϕA_deriv_x hhelm_A hhelm_deriv_A hWA_cont hWA_tendsto
    huA_int huA_pos hdEA_int hεA_sym_low hεA_sym_high hεA_bdd_low hεA_bdd_high huA_low huA_high
    hA_opp hA_conv_low hA_conv_high hεB_match hεB_deriv_w hεB_ne hdεB_nonneg huB0_cont_w
    huB'0_cont_w huB'0_ne huB_cont_x huB'_cont_x huB_deriv_w huB'_deriv_w huB_deriv_x hϕB_deriv_x
    hhelm_B hhelm_deriv_B hWB_cont hWB_tendsto huB_int huB_pos hdEB_int hεB_sym_low hεB_sym_high
    hεB_bdd_low hεB_bdd_high huB_low huB_high hB_opp hB_conv_low hB_conv_high h_overlap hsum
  have hA' : ∀ w ∈ Ioo (max ω_low_A ω_low_B) (min ω_high_A ω_high_B),
      (1 / ε₁ w) * ConservationLaw.leftLimit (fun x ↦ u_A' x w) 0 ≠ 0 := fun w hw ↦
    left_flux_cwa_ne (hε₁_ne_A w (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hw))
      (huA'0_ne w (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hw))
      (huA'_cont_x w (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hw))
  have hB' : ∀ w ∈ Ioo (max ω_low_A ω_low_B) (min ω_high_A ω_high_B),
      (1 / ε₁ w) * ConservationLaw.rightLimit (fun x ↦ u_B' x w) 0 ≠ 0 := fun w hw ↦
    right_flux_cwa_ne (hε₁_ne_B w (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hw))
      (huB'0_ne w (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hw))
      (huB'_cont_x w (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hw))
  rw [freqSurfaceImpedanceMinus_def, freqSurfaceImpedancePlus_def] at hZ_m
  exact ⟨ω_m, ⟨hω_mem, (impedance_gluing_iff (hA' ω_m hω_mem) (hB' ω_m hω_mem)).mpr hZ_m⟩,
    fun ω' ⟨hω', hgl'⟩ ↦ huniq ω' ⟨hω', by
      rw [freqSurfaceImpedanceMinus_def, freqSurfaceImpedancePlus_def]
      exact (impedance_gluing_iff (hA' ω' hω') (hB' ω' hω')).mp hgl'⟩⟩

end SharedBoundaryBulkEdge
end Papers.arxiv_2311_05998
