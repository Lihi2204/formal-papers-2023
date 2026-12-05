module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Quantum Search with Adjustable Parameters

This module formalizes Section 2.3 (`subsec:pre_adjustable`, `main.tex:352-391`) of Guanzhong Li
and Lvzhou Li, *Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`):

* **Phase-shift unitaries and generalized Grover operator** (`main.tex:358-360`):
  `phaseShift`, `markedPhaseShift` (`S_M(α) = e^{iα Π_M}`), `initPhaseShift`
  (`S_{ψ₀}(β) = e^{-iβ |ψ₀⟩⟨ψ₀|}`), and `genGrover` (`G(α, β) = S_{ψ₀}(β) ∘ S_M(α)`).
* **Lemma 2 (`lem:long`, `main.tex:365-374`)**: Long's deterministic quantum search
  (`long_exact_search`, `exists_long_angle`, `exists_long_exact_search`), achieving
  `|⟨M | G(α, -α)^k | ψ₀⟩| = 1` for every `k > k_opt = π / (4 arcsin √λ) - 1/2`.
* **Lemma 3 (`lem:beta_fixed`, `main.tex:378-388`)**: deterministic quantum search with a fixed
  uncontrollable phase `β ∈ (0, 2π)` (`fixed_beta_exact_search`), achieving
  `|⟨M | (G(α₁, β) G(α₂, β))^k | ψ₀⟩| = 1` for every `k > k_lower`.
-/

public section

namespace Papers.arxiv_2309_13268

open Real Complex
open scoped InnerProductSpace

section PhaseShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private theorem phaseShift_inv_aux (S : Submodule ℂ E) (φ₁ φ₂ : ℝ) (hφ : φ₁ + φ₂ = 0) (x : E) :
    (x + (Complex.exp (Complex.I * (φ₁ : ℂ)) - 1) • (S.starProjection x : E)) +
      (Complex.exp (Complex.I * (φ₂ : ℂ)) - 1) •
        (S.starProjection (x + (Complex.exp (Complex.I * (φ₁ : ℂ)) - 1) •
          (S.starProjection x : E)) : E) = x := by
  have hp : S.starProjection (S.starProjection x) = S.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S x)
  have hexp : Complex.exp (Complex.I * (φ₂ : ℂ)) * Complex.exp (Complex.I * (φ₁ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (φ₂ : ℂ) + Complex.I * (φ₁ : ℂ) = 0 by
      rw [← mul_add, ← Complex.ofReal_add, add_comm, hφ, Complex.ofReal_zero, mul_zero],
      Complex.exp_zero]
  simp only [map_add, map_smul, hp, smul_add, smul_smul, add_assoc, ← add_smul]
  rw [show (Complex.exp (Complex.I * (φ₁ : ℂ)) - 1) + ((Complex.exp (Complex.I * (φ₂ : ℂ)) - 1) +
    (Complex.exp (Complex.I * (φ₂ : ℂ)) - 1) * (Complex.exp (Complex.I * (φ₁ : ℂ)) - 1)) = 0 by
      linear_combination hexp, zero_smul, add_zero]

/-- The selective phase-shift unitary `e^{iφ Π_S} = I + (e^{iφ} - 1) Π_S` on a subspace
`S ≤ E`. -/
noncomputable def phaseShift (S : Submodule ℂ E) (φ : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun x := x + (Complex.exp (Complex.I * (φ : ℂ)) - 1) • (S.starProjection x : E)
  invFun x := x + (Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) - 1) • (S.starProjection x : E)
  map_add' x y := by simp only [map_add, smul_add]; abel
  map_smul' c x := by simp only [map_smul, RingHom.id_apply, smul_add, smul_comm c]
  left_inv x := phaseShift_inv_aux S φ (-φ) (add_neg_cancel φ) x
  right_inv x := phaseShift_inv_aux S (-φ) φ (neg_add_cancel φ) x
  norm_map' x := by
    set p : E := S.starProjection x; set q : E := x - p
    have horth : ⟪p, q⟫_ℂ = 0 := (Submodule.mem_orthogonal S q).mp
      (Submodule.sub_starProjection_mem_orthogonal x) p (Submodule.starProjection_apply_mem S x)
    have horth' : ⟪Complex.exp (Complex.I * (φ : ℂ)) • p, q⟫_ℂ = 0 := by
      rw [inner_smul_left, horth, mul_zero]
    have hx : x = p + q := by simp [q]
    have hfx : x + (Complex.exp (Complex.I * (φ : ℂ)) - 1) • p =
        Complex.exp (Complex.I * (φ : ℂ)) • p + q := by rw [hx, sub_smul, one_smul]; abel
    have hsq : ‖x + (Complex.exp (Complex.I * (φ : ℂ)) - 1) • p‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [sq]
      rw [hfx, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth']
      conv_rhs => rw [hx]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul,
        show ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit action of `phaseShift S φ`. -/
theorem phaseShift_apply (S : Submodule ℂ E) (φ : ℝ) (x : E) :
    phaseShift S φ x = x + (Complex.exp (Complex.I * (φ : ℂ)) - 1) • S.starProjection x := by rfl

/-- `phaseShift S φ` multiplies vectors in `S` by `e^{iφ}`. -/
theorem phaseShift_of_mem (S : Submodule ℂ E) (φ : ℝ) {x : E} (hx : x ∈ S) :
    phaseShift S φ x = Complex.exp (Complex.I * (φ : ℂ)) • x := by
  rw [phaseShift_apply, Submodule.starProjection_eq_self_iff.mpr hx, sub_smul, one_smul]; abel

/-- `phaseShift S φ` acts as the identity on `Sᗮ`. -/
theorem phaseShift_of_mem_orthogonal (S : Submodule ℂ E) (φ : ℝ) {x : E} (hx : x ∈ Sᗮ) :
    phaseShift S φ x = x := by
  have h0 : S.starProjection x = 0 :=
    LinearMap.mem_ker.mp ((Submodule.ker_starProjection S).symm ▸ hx)
  rw [phaseShift_apply, h0, smul_zero, add_zero]

/-- On a 1-dimensional span `ℂ ∙ u` of a unit vector `u`, `phaseShift` equals
`x + (e^{iφ} - 1) ⟨u, x⟩ u`. -/
theorem phaseShift_span_singleton {u : E} (hu : ‖u‖ = 1) (φ : ℝ) (x : E) :
    phaseShift (ℂ ∙ u) φ x = x + ((Complex.exp (Complex.I * (φ : ℂ)) - 1) * ⟪u, x⟫_ℂ) • u := by
  simp [phaseShift_apply, Submodule.starProjection_singleton, hu, smul_smul]

/-- The marked-subspace phase shift `S_M(α) = e^{iα Π_M}` (`main.tex:359`). -/
@[expose] noncomputable def markedPhaseShift (M : Submodule ℂ E) (α : ℝ) : E ≃ₗᵢ[ℂ] E :=
  phaseShift M α

theorem markedPhaseShift_apply (M : Submodule ℂ E) (α : ℝ) (x : E) :
    markedPhaseShift M α x = x + (Complex.exp (Complex.I * (α : ℂ)) - 1) • M.starProjection x :=
  phaseShift_apply M α x

theorem markedPhaseShift_of_mem {M : Submodule ℂ E} (α : ℝ) {x : E} (hx : x ∈ M) :
    markedPhaseShift M α x = Complex.exp (Complex.I * (α : ℂ)) • x :=
  phaseShift_of_mem M α hx

theorem markedPhaseShift_of_mem_orthogonal {M : Submodule ℂ E} (α : ℝ) {x : E} (hx : x ∈ Mᗮ) :
    markedPhaseShift M α x = x :=
  phaseShift_of_mem_orthogonal M α hx

/-- The initial-state phase shift `S_{ψ₀}(β) = e^{-iβ |ψ₀⟩⟨ψ₀|}` (`main.tex:359`). -/
@[expose] noncomputable def initPhaseShift (ψ₀ : E) (β : ℝ) : E ≃ₗᵢ[ℂ] E :=
  phaseShift (ℂ ∙ ψ₀) (-β)

theorem initPhaseShift_span_singleton {ψ₀ : E} (hψ₀ : ‖ψ₀‖ = 1) (β : ℝ) (x : E) :
    initPhaseShift ψ₀ β x =
      x + ((Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1) * ⟪ψ₀, x⟫_ℂ) • ψ₀ :=
  phaseShift_span_singleton hψ₀ (-β) x

theorem initPhaseShift_two_pi_sub (ψ₀ : E) (β : ℝ) (x : E) :
    initPhaseShift ψ₀ (2 * Real.pi - β) x = phaseShift (ℂ ∙ ψ₀) β x := by
  simp only [initPhaseShift, phaseShift_apply]
  rw [show Complex.I * ((-(2 * Real.pi - β) : ℝ) : ℂ) =
    Complex.I * (β : ℂ) - 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- The generalized Grover iterate `G(α, β) = S_{ψ₀}(β) ∘ S_M(α)` (`main.tex:358-359`). -/
@[expose] noncomputable def genGrover (M : Submodule ℂ E) (ψ₀ : E) (α β : ℝ) : E ≃ₗᵢ[ℂ] E :=
  (markedPhaseShift M α).trans (initPhaseShift ψ₀ β)

theorem genGrover_apply (M : Submodule ℂ E) (ψ₀ : E) (α β : ℝ) (x : E) :
    genGrover M ψ₀ α β x = initPhaseShift ψ₀ β (markedPhaseShift M α x) := rfl

/-- Normalized target component `|M⟩ = Π_M |ψ₀⟩ / ‖Π_M |ψ₀⟩‖` of `ψ₀` inside the marked
subspace `M` (`main.tex:355-356`). -/
@[expose] noncomputable def ketTarget (M : Submodule ℂ E) (ψ₀ : E) : E :=
  ((‖M.starProjection ψ₀‖ : ℂ)⁻¹) • M.starProjection ψ₀

theorem ketTarget_eq_of_proj_eq_smul {M : Submodule ℂ E} {ψ₀ u : E} {r : ℝ}
    (hproj : (M.starProjection ψ₀ : E) = (r : ℂ) • u) (hr : 0 < r) (hu : ‖u‖ = 1) :
    ketTarget M ψ₀ = u := by
  rw [ketTarget, hproj, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, hu, mul_one,
    smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]

/-- Normalized non-target component `|M^⊥⟩ = (I - Π_M) |ψ₀⟩ / ‖(I - Π_M) |ψ₀⟩‖`. -/
@[expose] noncomputable def ketPerp (M : Submodule ℂ E) (ψ₀ : E) : E :=
  ((‖ψ₀ - M.starProjection ψ₀‖ : ℂ)⁻¹) • (ψ₀ - M.starProjection ψ₀)

private theorem decomp_ketTarget_ketPerp {M : Submodule ℂ E} {ψ₀ : E}
    (hs0 : 0 < ‖M.starProjection ψ₀‖) (hc0 : 0 < ‖ψ₀ - M.starProjection ψ₀‖) :
    ψ₀ = (‖M.starProjection ψ₀‖ : ℂ) • ketTarget M ψ₀ +
      (‖ψ₀ - M.starProjection ψ₀‖ : ℂ) • ketPerp M ψ₀ := by
  simp only [ketTarget, ketPerp, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs0.ne'),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc0.ne'), one_smul, add_sub_cancel]

/-- `ketTarget M ψ₀` lies in `M`. -/
theorem ketTarget_mem (M : Submodule ℂ E) (ψ₀ : E) : ketTarget M ψ₀ ∈ M :=
  Submodule.smul_mem M _ (Submodule.starProjection_apply_mem M ψ₀)

/-- `ketPerp M ψ₀` lies in `Mᗮ`. -/
theorem ketPerp_mem_orthogonal (M : Submodule ℂ E) (ψ₀ : E) : ketPerp M ψ₀ ∈ Mᗮ :=
  Submodule.smul_mem Mᗮ _ (Submodule.sub_starProjection_mem_orthogonal ψ₀)

/-- `ketTarget M ψ₀` is a unit vector whenever `M.starProjection ψ₀ ≠ 0`. -/
theorem norm_ketTarget {M : Submodule ℂ E} {ψ₀ : E} (h : 0 < ‖M.starProjection ψ₀‖) :
    ‖ketTarget M ψ₀‖ = 1 := by
  rw [ketTarget, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le,
    inv_mul_cancel₀ h.ne']

/-- `ketPerp M ψ₀` is a unit vector whenever `ψ₀ ∉ M`. -/
theorem norm_ketPerp {M : Submodule ℂ E} {ψ₀ : E} (h : 0 < ‖ψ₀ - M.starProjection ψ₀‖) :
    ‖ketPerp M ψ₀‖ = 1 := by
  rw [ketPerp, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le,
    inv_mul_cancel₀ h.ne']

/-- `ketTarget M ψ₀` and `ketPerp M ψ₀` are orthogonal. -/
theorem inner_ketTarget_ketPerp (M : Submodule ℂ E) (ψ₀ : E) :
    ⟪ketTarget M ψ₀, ketPerp M ψ₀⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal M (ketPerp M ψ₀)).mp (ketPerp_mem_orthogonal M ψ₀)
    (ketTarget M ψ₀) (ketTarget_mem M ψ₀)

/-- Pythagorean decomposition `‖Π_M ψ₀‖² + ‖ψ₀ - Π_M ψ₀‖² = ‖ψ₀‖²`. -/
theorem norm_sq_proj_add_perp (M : Submodule ℂ E) (ψ₀ : E) :
    ‖M.starProjection ψ₀‖ ^ 2 + ‖ψ₀ - M.starProjection ψ₀‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
  have horth : ⟪M.starProjection ψ₀, ψ₀ - M.starProjection ψ₀⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal M _).mp (Submodule.sub_starProjection_mem_orthogonal ψ₀) _
      (Submodule.starProjection_apply_mem M ψ₀)
  have hsum : M.starProjection ψ₀ + (ψ₀ - M.starProjection ψ₀) = ψ₀ := add_sub_cancel _ _
  conv_rhs => rw [← hsum]
  simp only [sq]
  exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth).symm

/-- If there are no marked states overlapping `ψ₀` (`Π_M ψ₀ = 0`), then `G(α, β)` acts on `ψ₀`
as scalar multiplication by `e^{-iβ}`. -/
theorem genGrover_of_proj_eq_zero {M : Submodule ℂ E} {ψ₀ : E}
    (h0 : M.starProjection ψ₀ = 0) (α β : ℝ) :
    genGrover M ψ₀ α β ψ₀ = Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) • ψ₀ := by
  have hM : markedPhaseShift M α ψ₀ = ψ₀ := by
    rw [markedPhaseShift, phaseShift_apply, h0, smul_zero, add_zero]
  rw [genGrover, LinearIsometryEquiv.trans_apply, hM, initPhaseShift,
    phaseShift_of_mem (ℂ ∙ ψ₀) (-β) (Submodule.mem_span_singleton_self ψ₀)]

/-- If `ψ₀` already lies in `M`, then `G(α, β) ψ₀ = e^{i(α - β)} ψ₀`. -/
theorem genGrover_of_mem {M : Submodule ℂ E} {ψ₀ : E} (hmem : ψ₀ ∈ M) (α β : ℝ) :
    genGrover M ψ₀ α β ψ₀ = Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) • ψ₀ := by
  rw [genGrover, LinearIsometryEquiv.trans_apply, markedPhaseShift, phaseShift_of_mem M α hmem,
    map_smul, initPhaseShift,
    phaseShift_of_mem (ℂ ∙ ψ₀) (-β) (Submodule.mem_span_singleton_self ψ₀),
    smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end PhaseShift

/-! ### 2D Rotated-Pauli Quaternion and Chebyshev Calculus -/

private structure Quat where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

private def qmul (a b : Quat) : Quat where
  w := a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z
  x := a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y
  y := a.w * b.y + a.y * b.w + a.z * b.x - a.x * b.z
  z := a.w * b.z + a.z * b.w + a.x * b.y - a.y * b.x

private theorem qmul_assoc (a b d : Quat) : qmul (qmul a b) d = qmul a (qmul b d) := by
  simp only [qmul]; congr 1 <;> ring

private def qNormSq (a : Quat) : ℝ :=
  a.w ^ 2 + a.x ^ 2 + a.y ^ 2 + a.z ^ 2

private theorem qNormSq_qmul (a b : Quat) : qNormSq (qmul a b) = qNormSq a * qNormSq b := by
  unfold qNormSq qmul
  ring

/-- Mutual Chebyshev recurrence `(T_k(x), U_{k-1}(x))` with `U_{-1} := 0`. -/
private def chebPair (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let p := chebPair x k
    (p.1 * x - p.2 * (1 - x ^ 2), p.1 + p.2 * x)

private theorem chebPair_cos (θ : ℝ) (k : ℕ) :
    (chebPair (Real.cos θ) k).1 = Real.cos (k * θ) ∧
      Real.sin θ * (chebPair (Real.cos θ) k).2 = Real.sin (k * θ) := by
  induction k with
  | zero => simp [chebPair]
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    simp only [chebPair, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add, Real.sin_add]
    have hs2 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linear_combination -(Real.sin_sq_add_cos_sq θ)
    constructor
    · rw [h1, hs2]
      linear_combination -Real.sin θ * h2
    · rw [h1]
      linear_combination Real.cos θ * h2

private theorem chebPair_one (k : ℕ) : (chebPair 1 k).1 = 1 := by
  have h := (chebPair_cos 0 k).1
  simpa using h

private theorem chebPair_continuous (k : ℕ) :
    Continuous (fun x : ℝ ↦ chebPair x k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact Continuous.prodMk
      (((continuous_fst.comp ih).mul continuous_id).sub
        ((continuous_snd.comp ih).mul (continuous_const.sub (continuous_id.pow 2))))
      ((continuous_fst.comp ih).add ((continuous_snd.comp ih).mul continuous_id))

private def qPow (q : Quat) : ℕ → Quat
  | 0 => ⟨1, 0, 0, 0⟩
  | k + 1 => qmul (qPow q k) q

private theorem qmul_qPow_comm (q : Quat) (k : ℕ) : qmul q (qPow q k) = qmul (qPow q k) q := by
  induction k with
  | zero => simp [qPow, qmul]
  | succ m ihm => rw [qPow, ← qmul_assoc, ihm, qmul_assoc]

private theorem qPow_eq_cheb {q : Quat} (hq : qNormSq q = 1) (k : ℕ) :
    qPow q k =
      let p := chebPair q.w k
      ⟨p.1, p.2 * q.x, p.2 * q.y, p.2 * q.z⟩ := by
  induction k with
  | zero => simp [qPow, chebPair]
  | succ k ih =>
    simp only [qPow, ih, chebPair, qmul]
    have hv : q.x ^ 2 + q.y ^ 2 + q.z ^ 2 = 1 - q.w ^ 2 := by
      unfold qNormSq at hq; linarith
    congr 1
    · linear_combination -(chebPair q.w k).2 * hv
    · ring
    · ring
    · ring

/-- Action of a quaternion `q` in the rotated Pauli basis `(σ₁', σ₂', σ₃')` associated with
`(s, c) = (sin θ₀, cos θ₀)` on `ℂ × ℂ`. -/
private def pauliAction (s c : ℝ) (q : Quat) (z : ℂ × ℂ) : ℂ × ℂ :=
  let a : ℂ := (q.w : ℂ) - Complex.I * ((q.x * s + q.z * c : ℝ) : ℂ)
  let b : ℂ := -(q.y : ℂ) - Complex.I * ((q.x * c - q.z * s : ℝ) : ℂ)
  let c' : ℂ := (q.y : ℂ) - Complex.I * ((q.x * c - q.z * s : ℝ) : ℂ)
  let d : ℂ := (q.w : ℂ) + Complex.I * ((q.x * s + q.z * c : ℝ) : ℂ)
  (a * z.1 + b * z.2, c' * z.1 + d * z.2)

private theorem pauliAction_one (s c : ℝ) (z : ℂ × ℂ) :
    pauliAction s c ⟨1, 0, 0, 0⟩ z = z := by
  rcases z with ⟨z₁, z₂⟩
  simp [pauliAction]

private theorem pauliAction_qmul {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (a b : Quat) (z : ℂ × ℂ) :
    pauliAction s c a (pauliAction s c b z) = pauliAction s c (qmul a b) z := by
  rcases z with ⟨z₁, z₂⟩
  have hs2 : (s : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by
    have hscC : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsc
    linear_combination hscC
  simp only [pauliAction, qmul, Prod.mk.injEq]
  push_cast
  constructor <;> (ring_nf; simp only [Complex.I_sq, hs2]; ring)

private theorem pauliAction_qPow {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (q : Quat) (k : ℕ)
    (z : ℂ × ℂ) :
    (pauliAction s c q)^[k] z = pauliAction s c (qPow q k) z := by
  induction k with
  | zero => simp [qPow, pauliAction_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, qPow, pauliAction_qmul hsc, qmul_qPow_comm]

private theorem pauliAction_snd_init {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (q : Quat) :
    (pauliAction s c q ((s : ℂ), (c : ℂ))).2 =
      ((q.w * c + q.y * s : ℝ) : ℂ) + Complex.I * (q.z : ℂ) := by
  have hscC : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsc
  simp only [pauliAction]
  push_cast
  linear_combination Complex.I * (q.z : ℂ) * hscC

private def qMarkUV (s c u v : ℝ) : Quat :=
  ⟨u, -s * v, 0, -c * v⟩

private noncomputable def qInit (s c β : ℝ) : Quat :=
  ⟨Real.cos (β / 2), s * Real.sin (β / 2), 0, -c * Real.sin (β / 2)⟩

private noncomputable def gQuatUV (s c u v β : ℝ) : Quat :=
  qmul (qInit s c β) (qMarkUV s c u v)

private noncomputable def gQuat (s c α β : ℝ) : Quat :=
  gQuatUV s c (Real.cos (α / 2)) (Real.sin (α / 2)) β

private theorem qNormSq_gQuatUV {s c u v : ℝ} (hsc : s ^ 2 + c ^ 2 = 1)
    (huv : u ^ 2 + v ^ 2 = 1) (β : ℝ) :
    qNormSq (gQuatUV s c u v β) = 1 := by
  rw [gQuatUV, qNormSq_qmul]
  have h1 : qNormSq (qInit s c β) = 1 := by
    unfold qNormSq qInit
    linear_combination Real.sin (β / 2) ^ 2 * hsc + Real.sin_sq_add_cos_sq (β / 2)
  have h2 : qNormSq (qMarkUV s c u v) = 1 := by
    unfold qNormSq qMarkUV
    linear_combination v ^ 2 * hsc + huv
  rw [h1, h2, mul_one]

private theorem qNormSq_gQuat {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (α β : ℝ) :
    qNormSq (gQuat s c α β) = 1 :=
  qNormSq_gQuatUV hsc (Real.cos_sq_add_sin_sq (α / 2)) β

private theorem gQuatUV_coords {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (u v β : ℝ) :
    (gQuatUV s c u v β).w =
      Real.cos (β / 2) * u - Real.sin (β / 2) * (1 - 2 * s ^ 2) * v ∧
    (gQuatUV s c u v β).x = s * (Real.sin (β / 2) * u - Real.cos (β / 2) * v) ∧
    (gQuatUV s c u v β).y = 2 * s * c * Real.sin (β / 2) * v ∧
    (gQuatUV s c u v β).z = -c * (Real.sin (β / 2) * u + Real.cos (β / 2) * v) := by
  simp only [gQuatUV, qmul, qInit, qMarkUV]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -(Real.sin (β / 2) * v) * hsc
  · ring
  · ring
  · ring

private theorem gQuat_coords {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (α β : ℝ) :
    (gQuat s c α β).w =
      Real.cos ((α + β) / 2) + 2 * s ^ 2 * Real.sin (β / 2) * Real.sin (α / 2) ∧
    (gQuat s c α β).x = s * Real.sin ((β - α) / 2) ∧
    (gQuat s c α β).y = 2 * s * c * Real.sin (β / 2) * Real.sin (α / 2) ∧
    (gQuat s c α β).z = -c * Real.sin ((α + β) / 2) := by
  have h := gQuatUV_coords hsc (Real.cos (α / 2)) (Real.sin (α / 2)) β
  have hadd : (α + β) / 2 = α / 2 + β / 2 := by ring
  have hsub : (β - α) / 2 = β / 2 - α / 2 := by ring
  simp only [gQuat, hadd, hsub, Real.cos_add, Real.sin_add, Real.sin_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [h.1]
  · linarith [h.2.1]
  · exact h.2.2.1
  · linarith [h.2.2.2]

private theorem exp_half_sq (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) =
      ((Real.cos (φ / 2) : ℂ) + Complex.I * (Real.sin (φ / 2) : ℂ)) ^ 2 := by
  have h1 : (Real.cos (φ / 2) : ℂ) + Complex.I * (Real.sin (φ / 2) : ℂ) =
      Complex.exp ((φ / 2 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [h1, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private theorem markedPhaseShift_2D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Submodule ℂ E} {ψ₀ : E} (hψ₀ : ‖ψ₀‖ = 1)
    (α : ℝ) (z : ℂ × ℂ) :
    let u := ketTarget M ψ₀
    let v := ketPerp M ψ₀
    let s := ‖M.starProjection ψ₀‖
    let c := ‖ψ₀ - M.starProjection ψ₀‖
    markedPhaseShift M α (z.1 • u + z.2 • v) =
      Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) •
        ((pauliAction s c (qMarkUV s c (Real.cos (α / 2)) (Real.sin (α / 2))) z).1 • u +
         (pauliAction s c (qMarkUV s c (Real.cos (α / 2)) (Real.sin (α / 2))) z).2 • v) := by
  intro u v s c
  have hsq : s ^ 2 + c ^ 2 = 1 := by
    have h := norm_sq_proj_add_perp M ψ₀; rw [hψ₀, one_pow] at h; exact h
  have hscC : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  have htr : (Real.cos (α / 2) : ℂ) ^ 2 + (Real.sin (α / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (α / 2)
  have hexp : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) =
      (Real.cos (α / 2) : ℂ) + Complex.I * (Real.sin (α / 2) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [map_add, map_smul, map_smul, markedPhaseShift,
    phaseShift_of_mem M α (ketTarget_mem M ψ₀),
    phaseShift_of_mem_orthogonal M α (ketPerp_mem_orthogonal M ψ₀),
    smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
      (pauliAction s c (qMarkUV s c (Real.cos (α / 2)) (Real.sin (α / 2))) z).1 =
      z.1 * Complex.exp (Complex.I * (α : ℂ)) := by
    simp only [pauliAction, qMarkUV]; rw [hexp, exp_half_sq α]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_zero]
    set ca : ℂ := (Real.cos (α / 2) : ℂ)
    set sa : ℂ := (Real.sin (α / 2) : ℂ)
    have hs2 : (s : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by linear_combination hscC
    ring_nf; simp only [Complex.I_sq, hs2]; ring
  have h2 : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
      (pauliAction s c (qMarkUV s c (Real.cos (α / 2)) (Real.sin (α / 2))) z).2 = z.2 := by
    simp only [pauliAction, qMarkUV]; rw [hexp]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_zero]
    set ca : ℂ := (Real.cos (α / 2) : ℂ)
    set sa : ℂ := (Real.sin (α / 2) : ℂ)
    have hs2 : (s : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by linear_combination hscC
    have hca2 : ca ^ 2 = 1 - sa ^ 2 := by linear_combination htr
    ring_nf; simp only [Complex.I_sq, hs2, hca2]; ring
  rw [h1, h2]

private theorem initPhaseShift_2D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Submodule ℂ E} {ψ₀ : E} (hψ₀ : ‖ψ₀‖ = 1)
    (hpos : 0 < ‖M.starProjection ψ₀‖) (hlt : ‖M.starProjection ψ₀‖ < 1)
    (β : ℝ) (z : ℂ × ℂ) :
    let u := ketTarget M ψ₀
    let v := ketPerp M ψ₀
    let s := ‖M.starProjection ψ₀‖
    let c := ‖ψ₀ - M.starProjection ψ₀‖
    initPhaseShift ψ₀ β (z.1 • u + z.2 • v) =
      Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) •
        ((pauliAction s c (qInit s c β) z).1 • u +
         (pauliAction s c (qInit s c β) z).2 • v) := by
  intro u v s c
  have hsq : s ^ 2 + c ^ 2 = 1 := by
    have h := norm_sq_proj_add_perp M ψ₀; rw [hψ₀, one_pow] at h; exact h
  have hcpos : 0 < c := lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp (by nlinarith)).symm
  have hu : ‖u‖ = 1 := norm_ketTarget hpos
  have hv : ‖v‖ = 1 := norm_ketPerp hcpos
  have huv : ⟪u, v⟫_ℂ = 0 := inner_ketTarget_ketPerp M ψ₀
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have hψdecomp : ψ₀ = (s : ℂ) • u + (c : ℂ) • v := decomp_ketTarget_ketPerp hpos hcpos
  have hinner : ⟪ψ₀, z.1 • u + z.2 • v⟫_ℂ = (s : ℂ) * z.1 + (c : ℂ) * z.2 := by
    rw [hψdecomp, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, huv, hvu, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hu, hv]
    simp [Complex.conj_ofReal]
  rw [initPhaseShift, phaseShift_span_singleton hψ₀ (-β), hinner, hψdecomp, smul_add, smul_smul,
    smul_smul, smul_add, smul_smul, smul_smul]
  have hrearr :
      z.1 • u + z.2 • v +
        (((Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1) * ((s : ℂ) * z.1 + (c : ℂ) * z.2) *
            (s : ℂ)) • u +
         ((Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1) * ((s : ℂ) * z.1 + (c : ℂ) * z.2) *
            (c : ℂ)) • v) =
      (z.1 + (Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1) * ((s : ℂ) * z.1 + (c : ℂ) * z.2) *
          (s : ℂ)) • u +
      (z.2 + (Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1) * ((s : ℂ) * z.1 + (c : ℂ) * z.2) *
          (c : ℂ)) • v := by
    rw [add_smul, add_smul]; abel
  rw [hrearr]
  have hscC : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  have htr : (Real.cos (β / 2) : ℂ) ^ 2 + (Real.sin (β / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (β / 2)
  have hexp_half : Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) =
      (Real.cos (β / 2) : ℂ) - Complex.I * (Real.sin (β / 2) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_neg]; ring
  have hexp_full : Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) =
      ((Real.cos (β / 2) : ℂ) - Complex.I * (Real.sin (β / 2) : ℂ)) ^ 2 := by
    rw [← hexp_half, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hcoeff :
      z.1 + (Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1) * ((s : ℂ) * z.1 + (c : ℂ) * z.2) *
          (s : ℂ) =
        Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) * (pauliAction s c (qInit s c β) z).1 ∧
      z.2 + (Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1) * ((s : ℂ) * z.1 + (c : ℂ) * z.2) *
          (c : ℂ) =
        Complex.exp (Complex.I * ((-(β / 2) : ℝ) : ℂ)) * (pauliAction s c (qInit s c β) z).2 := by
    set cb : ℂ := (Real.cos (β / 2) : ℂ); set sb : ℂ := (Real.sin (β / 2) : ℂ)
    have hcb : (Real.cos (β / 2) : ℂ) = cb := rfl; have hsb : (Real.sin (β / 2) : ℂ) = sb := rfl
    have hs2 : (s : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by linear_combination hscC
    have hcb2 : cb ^ 2 = 1 - sb ^ 2 := by linear_combination htr
    constructor <;> (
      simp only [pauliAction, qInit]; rw [hexp_half, hexp_full]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_zero, hcb, hsb]
      ring_nf; simp only [Complex.I_sq, hs2, hcb2]; ring)
  rw [hcoeff.1, hcoeff.2]

private theorem genGrover_2D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Submodule ℂ E} {ψ₀ : E} (hψ₀ : ‖ψ₀‖ = 1)
    (hpos : 0 < ‖M.starProjection ψ₀‖) (hlt : ‖M.starProjection ψ₀‖ < 1)
    (α β : ℝ) (z : ℂ × ℂ) :
    let u := ketTarget M ψ₀
    let v := ketPerp M ψ₀
    let s := ‖M.starProjection ψ₀‖
    let c := ‖ψ₀ - M.starProjection ψ₀‖
    genGrover M ψ₀ α β (z.1 • u + z.2 • v) =
      Complex.exp (Complex.I * (((α - β) / 2 : ℝ) : ℂ)) •
        ((pauliAction s c (gQuat s c α β) z).1 • u +
         (pauliAction s c (gQuat s c α β) z).2 • v) := by
  intro u v s c
  have hsq : s ^ 2 + c ^ 2 = 1 := by
    have h := norm_sq_proj_add_perp M ψ₀; rw [hψ₀, one_pow] at h; exact h
  rw [genGrover, LinearIsometryEquiv.trans_apply, markedPhaseShift_2D hψ₀ α z, map_smul,
    initPhaseShift_2D hψ₀ hpos hlt β, smul_smul, ← Complex.exp_add, pauliAction_qmul hsq]
  have hexp :
      Complex.I * ((α / 2 : ℝ) : ℂ) + Complex.I * ((-(β / 2) : ℝ) : ℂ) =
        Complex.I * (((α - β) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp]; rfl

private theorem iterate_2D {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (u v : E) (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1)
    (q : Quat) (φ : ℝ)
    (hstep : ∀ z : ℂ × ℂ,
      U (z.1 • u + z.2 • v) =
        Complex.exp (Complex.I * (φ : ℂ)) •
          ((pauliAction s c q z).1 • u + (pauliAction s c q z).2 • v))
    (k : ℕ) (z : ℂ × ℂ) :
    U^[k] (z.1 • u + z.2 • v) =
      Complex.exp (Complex.I * ((k * φ : ℝ) : ℂ)) •
        ((pauliAction s c (qPow q k) z).1 • u + (pauliAction s c (qPow q k) z).2 • v) := by
  induction k with
  | zero => simp [qPow, pauliAction_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, hstep, smul_smul, ← Complex.exp_add,
      pauliAction_qmul hsc, qmul_qPow_comm]
    have harg :
        Complex.I * (((k : ℕ) * φ : ℝ) : ℂ) + Complex.I * (φ : ℂ) =
          Complex.I * ((((k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg]; rfl

private theorem norm_inner_eq_one_of_snd_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (φ : ℝ) (z₁ z₂ : ℂ)
    (heq : w = Complex.exp (Complex.I * (φ : ℂ)) • (z₁ • u + z₂ • v)) (hz₂ : z₂ = 0) :
    ‖⟪u, w⟫_ℂ‖ = 1 := by
  rw [hz₂, zero_smul, add_zero, smul_smul] at heq
  have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ)) * z₁‖ = 1 := by
    have h1 : ‖w‖ = ‖Complex.exp (Complex.I * (φ : ℂ)) * z₁‖ * ‖u‖ := by
      rw [heq, norm_smul]
    rw [hw, hu, mul_one] at h1
    exact h1.symm
  rw [heq, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  simpa using hnorm

/-! ### Lemma 2 (`lem:long`, `main.tex:365-374`): Long's Exact Quantum Search -/

/-- The optimal iteration lower bound `k_opt = π / (4 arcsin √λ) - 1/2` in Lemma 2
(`main.tex:372`). -/
@[expose] noncomputable def longKOpt (lam : ℝ) : ℝ :=
  Real.pi / (4 * Real.arcsin (Real.sqrt lam)) - 1 / 2

/-- Existence of Long's phase parameter `α` satisfying `sin(π / (4k + 2)) = √λ sin(α / 2)`
for every `λ ∈ (0, 1]` and `k > k_opt` (`main.tex:366-373`). -/
theorem exists_long_angle {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {k : ℕ} (hk : longKOpt lam < (k : ℝ)) :
    ∃ α : ℝ, Real.sin (Real.pi / (4 * k + 2)) = Real.sqrt lam * Real.sin (α / 2) := by
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hs1 : Real.sqrt lam ≤ 1 := Real.sqrt_le_one.mpr hlam1
  have harc0 : 0 < Real.arcsin (Real.sqrt lam) := Real.arcsin_pos.mpr hs0
  have harc_le : Real.arcsin (Real.sqrt lam) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have h4k2 : (0 : ℝ) < 4 * k + 2 := by positivity
  have hpi_lt : Real.pi / (4 * k + 2) < Real.arcsin (Real.sqrt lam) := by
    unfold longKOpt at hk
    have h1 : Real.pi / (4 * Real.arcsin (Real.sqrt lam)) < (k : ℝ) + 1 / 2 := by linarith
    have h2 : Real.pi < ((k : ℝ) + 1 / 2) * (4 * Real.arcsin (Real.sqrt lam)) :=
      (div_lt_iff₀ (by positivity)).mp h1
    rw [div_lt_iff₀ h4k2]
    linarith
  have hsin_le : Real.sin (Real.pi / (4 * k + 2)) ≤ Real.sqrt lam := by
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, div_pos Real.pi_pos h4k2]) harc_le hpi_lt.le
    rwa [Real.sin_arcsin (by linarith) hs1] at hmono
  have hsin0 : 0 ≤ Real.sin (Real.pi / (4 * k + 2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  refine ⟨2 * Real.arcsin (Real.sin (Real.pi / (4 * k + 2)) / Real.sqrt lam), ?_⟩
  have harg : 2 * Real.arcsin (Real.sin (Real.pi / (4 * k + 2)) / Real.sqrt lam) / 2 =
      Real.arcsin (Real.sin (Real.pi / (4 * k + 2)) / Real.sqrt lam) := by ring
  rw [harg, Real.sin_arcsin (by linarith [div_nonneg hsin0 hs0.le])
    ((div_le_one hs0).mpr hsin_le), mul_div_cancel₀ _ hs0.ne']

/-- **Lemma 2 (`lem:long`, `main.tex:365-374`)**: If `λ = ‖Π_M ψ₀‖² > 0` and `α` satisfies
`sin(π / (4k + 2)) = √λ sin(α / 2)`, then `|⟨M | G(α, -α)^k | ψ₀⟩| = 1`. -/
theorem long_exact_search {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Submodule ℂ E} {ψ₀ : E} (hψ₀ : ‖ψ₀‖ = 1)
    (hlam : 0 < ‖M.starProjection ψ₀‖ ^ 2) {k : ℕ} {α : ℝ}
    (hα : Real.sin (Real.pi / (4 * k + 2)) =
      Real.sqrt (‖M.starProjection ψ₀‖ ^ 2) * Real.sin (α / 2)) :
    ‖⟪ketTarget M ψ₀, (genGrover M ψ₀ α (-α))^[k] ψ₀⟫_ℂ‖ = 1 := by
  set s := ‖M.starProjection ψ₀‖
  have hs0 : 0 < s := lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp hlam).symm
  have hsle : s ≤ 1 := by
    have hsq := norm_sq_proj_add_perp M ψ₀
    rw [hψ₀, one_pow] at hsq
    nlinarith [sq_nonneg ‖ψ₀ - M.starProjection ψ₀‖]
  rcases eq_or_lt_of_le hsle with hs1 | hslt
  · have hperp0 : ψ₀ - M.starProjection ψ₀ = 0 := by
      have hsq := norm_sq_proj_add_perp M ψ₀
      rw [hψ₀, one_pow] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [hs1]))
    have hmem : ψ₀ ∈ M := by
      have heq : M.starProjection ψ₀ = ψ₀ := (sub_eq_zero.mp hperp0).symm
      rw [← heq]; exact Submodule.starProjection_apply_mem M ψ₀
    have hkt : ketTarget M ψ₀ = ψ₀ := by
      simp [ketTarget, Submodule.starProjection_eq_self_iff.mpr hmem, hψ₀]
    have hiter : ∀ m : ℕ, (genGrover M ψ₀ α (-α))^[m] ψ₀ =
        Complex.exp (Complex.I * ((m * (2 * α) : ℝ) : ℂ)) • ψ₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, map_smul, genGrover_of_mem hmem α (-α),
          smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
    rw [hkt, hiter k, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₀]
    simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (↑k * (2 * α))
  · set c := ‖ψ₀ - M.starProjection ψ₀‖
    have hsq : s ^ 2 + c ^ 2 = 1 := by
      have h := norm_sq_proj_add_perp M ψ₀; rw [hψ₀, one_pow] at h; exact h
    have hcpos : 0 < c := lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp (by nlinarith)).symm
    have hψdecomp : ψ₀ = (s : ℂ) • ketTarget M ψ₀ + (c : ℂ) • ketPerp M ψ₀ :=
      decomp_ketTarget_ketPerp hs0 hcpos
    have hiter := iterate_2D (genGrover M ψ₀ α (-α)) (ketTarget M ψ₀) (ketPerp M ψ₀) s c hsq
      (gQuat s c α (-α)) ((α - (-α)) / 2) (genGrover_2D hψ₀ hs0 hslt α (-α)) k ((s : ℂ), (c : ℂ))
    rw [← hψdecomp] at hiter
    have hnorm_w : ‖(genGrover M ψ₀ α (-α))^[k] ψ₀‖ = 1 := by
      have hpres : ∀ m, ‖(genGrover M ψ₀ α (-α))^[m] ψ₀‖ = ‖ψ₀‖ := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ihm]
      rw [hpres k, hψ₀]
    refine norm_inner_eq_one_of_snd_zero (norm_ketTarget hs0) hnorm_w (k * ((α - -α) / 2))
      _ _ hiter ?_
    rw [pauliAction_snd_init hsq, qPow_eq_cheb (qNormSq_gQuat hsq α (-α)) k]
    have hcoords := gQuat_coords hsq α (-α)
    have hzero_arg : (α + -α) / 2 = 0 := by ring
    have hα' : Real.sin (Real.pi / (4 * k + 2)) = s * Real.sin (α / 2) := by
      rwa [Real.sqrt_sq hs0.le] at hα
    set γ : ℝ := Real.pi / (4 * k + 2)
    have hγpos : 0 < γ := div_pos Real.pi_pos (by positivity)
    have hγle : γ ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hqw : (gQuat s c α (-α)).w = Real.cos (2 * γ) := by
      rw [hcoords.1, hzero_arg, Real.cos_zero, neg_div, Real.sin_neg, Real.cos_two_mul']
      have hss : s ^ 2 * Real.sin (α / 2) ^ 2 = Real.sin γ ^ 2 := by rw [hα']; ring
      linear_combination -2 * hss - Real.sin_sq_add_cos_sq γ
    have hqy : (gQuat s c α (-α)).y = -2 * s * c * Real.sin (α / 2) ^ 2 := by
      rw [hcoords.2.2.1, neg_div, Real.sin_neg]; ring
    have hqz : (gQuat s c α (-α)).z = 0 := by
      rw [hcoords.2.2.2, hzero_arg, Real.sin_zero, mul_zero]
    simp only [hqz, mul_zero, Complex.ofReal_zero, add_zero, Complex.ofReal_eq_zero, hqw, hqy]
    have hcheb := chebPair_cos (2 * γ) k
    rw [hcheb.1]
    by_cases hsin2γ : Real.sin (2 * γ) = 0
    · exfalso
      have h2γ_eq : 2 * γ = Real.pi := by
        by_contra hne
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (lt_of_le_of_ne (by linarith) hne)).ne' hsin2γ
      have hsinγ : Real.sin γ = 1 := by
        have : γ = Real.pi / 2 := by linarith
        rw [this, Real.sin_pi_div_two]
      nlinarith [Real.sin_le_one (α / 2)]
    · apply mul_left_cancel₀ hsin2γ
      rw [mul_zero]
      have hmul_lhs :
          Real.sin (2 * γ) *
            (Real.cos (k * (2 * γ)) * c +
              (chebPair (Real.cos (2 * γ)) k).2 * (-2 * s * c * Real.sin (α / 2) ^ 2) * s) =
          2 * c * Real.sin γ *
            (Real.cos (k * (2 * γ)) * Real.cos γ - Real.sin (k * (2 * γ)) * Real.sin γ) := by
        have h2γ : Real.sin (2 * γ) = 2 * Real.sin γ * Real.cos γ := Real.sin_two_mul γ
        have hss : s ^ 2 * Real.sin (α / 2) ^ 2 = Real.sin γ ^ 2 := by rw [hα']; ring
        linear_combination
          (Real.cos (k * (2 * γ)) * c) * h2γ +
          (-2 * c * (s ^ 2 * Real.sin (α / 2) ^ 2)) * hcheb.2 +
          (-2 * c * Real.sin (k * (2 * γ))) * hss
      rw [hmul_lhs, ← Real.cos_add]
      have hpi2 : (k : ℝ) * (2 * γ) + γ = Real.pi / 2 := by
        have h4k2 : (4 * (k : ℝ) + 2) ≠ 0 := by positivity
        unfold γ; field_simp; ring
      rw [hpi2, Real.cos_pi_div_two, mul_zero]

/-- Combined form of Lemma 2 (`lem:long`): for every `k > k_opt`, there exists `α` achieving
unit overlap `|⟨M | G(α, -α)^k | ψ₀⟩| = 1`. -/
theorem exists_long_exact_search {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Submodule ℂ E} {ψ₀ : E} (hψ₀ : ‖ψ₀‖ = 1)
    (hlam : 0 < ‖M.starProjection ψ₀‖ ^ 2) {k : ℕ}
    (hk : longKOpt (‖M.starProjection ψ₀‖ ^ 2) < (k : ℝ)) :
    ∃ α : ℝ, ‖⟪ketTarget M ψ₀, (genGrover M ψ₀ α (-α))^[k] ψ₀⟫_ℂ‖ = 1 := by
  have hle : ‖M.starProjection ψ₀‖ ^ 2 ≤ 1 := by
    have hsq := norm_sq_proj_add_perp M ψ₀
    rw [hψ₀, one_pow] at hsq
    nlinarith [sq_nonneg ‖ψ₀ - M.starProjection ψ₀‖]
  obtain ⟨α, hα⟩ := exists_long_angle hlam hle hk
  exact ⟨α, long_exact_search hψ₀ hlam hα⟩

/-! ### Lemma 3 (`lem:beta_fixed`, `main.tex:378-388`): Fixed-`β` Exact Quantum Search -/

/-- Canonical representative of `x mod [-π/2, π/2]` (`main.tex:387`): shifts `x` by an integer
multiple of `π` into `[-π/2, π/2)`. -/
@[expose] noncomputable def modPiHalf (x : ℝ) : ℝ :=
  x - (⌊x / Real.pi + 1 / 2⌋ : ℤ) * Real.pi

/-- `modPiHalf x` always lies in `[-π/2, π/2)`. -/
theorem modPiHalf_mem (x : ℝ) : -Real.pi / 2 ≤ modPiHalf x ∧ modPiHalf x < Real.pi / 2 := by
  unfold modPiHalf
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x / Real.pi + 1 / 2)) Real.pi_pos.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / Real.pi + 1 / 2)) Real.pi_pos
  have hmul : (x / Real.pi + 1 / 2) * Real.pi = x + Real.pi / 2 := by field_simp
  rw [hmul] at h1 h2; constructor <;> linarith

/-- `modPiHalf x` differs from `x` by an integer multiple of `π`. -/
theorem modPiHalf_exists_int (x : ℝ) : ∃ l : ℤ, modPiHalf x = x + l * Real.pi :=
  ⟨-⌊x / Real.pi + 1 / 2⌋, by unfold modPiHalf; push_cast; ring⟩

theorem modPiHalf_eq_self {x : ℝ} (hlo : -Real.pi / 2 ≤ x) (hhi : x < Real.pi / 2) :
    modPiHalf x = x := by
  unfold modPiHalf
  have hfl : ⌊x / Real.pi + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    have h1 : -(1 / 2 : ℝ) ≤ x / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
    have h2 : x / Real.pi < 1 / 2 := by rw [div_lt_iff₀ Real.pi_pos]; linarith
    constructor <;> linarith
  rw [hfl]; simp

/-- The iteration lower bound `k_lower` of Lemma 3 (`main.tex:385`). -/
@[expose] noncomputable def betaFixedKLower (lam β : ℝ) : ℝ :=
  Real.pi / |modPiHalf (4 * Real.arcsin (Real.sqrt lam * Real.sin (β / 2)))|

theorem betaFixedKLower_eq_of_pos_lt {lam β : ℝ}
    (hpos : 0 < 4 * Real.arcsin (Real.sqrt lam * Real.sin (β / 2)))
    (hlt : 4 * Real.arcsin (Real.sqrt lam * Real.sin (β / 2)) < Real.pi / 2) :
    betaFixedKLower lam β = Real.pi / (4 * Real.arcsin (Real.sqrt lam * Real.sin (β / 2))) := by
  unfold betaFixedKLower
  rw [modPiHalf_eq_self (by linarith [Real.pi_pos]) hlt, abs_of_pos hpos]

private theorem exists_angle_of_unit {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ α : ℝ, Real.cos (α / 2) = u ∧ Real.sin (α / 2) = v := by
  have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v]
  have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v]
  have hsin_sq : Real.sin (Real.arccos u) ^ 2 = v ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
  have hsin_nn : 0 ≤ Real.sin (Real.arccos u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg u) (Real.arccos_le_pi u)
  by_cases hv : 0 ≤ v
  · exact ⟨2 * Real.arccos u, by simp [Real.cos_arccos hu1 hu2],
      by simpa using (show Real.sin (Real.arccos u) = v by nlinarith)⟩
  · push Not at hv
    refine ⟨-2 * Real.arccos u, ?_, ?_⟩
    · rw [show -2 * Real.arccos u / 2 = -Real.arccos u by ring, Real.cos_neg,
        Real.cos_arccos hu1 hu2]
    · rw [show -2 * Real.arccos u / 2 = -Real.arccos u by ring, Real.sin_neg]
      nlinarith

private theorem qmul_gQuatUV_z {s c : ℝ} (hsc : s ^ 2 + c ^ 2 = 1)
    (u₁ v₁ u₂ v₂ β : ℝ) :
    (qmul (gQuatUV s c u₁ v₁ β) (gQuatUV s c u₂ v₂ β)).z =
      c * (((-Real.sin β) * u₁ + (-Real.cos β - 4 * s ^ 2 * Real.sin (β / 2) ^ 2) * v₁) * u₂ +
           ((-Real.cos β) * u₁ + (Real.sin β * (1 - 2 * s ^ 2)) * v₁) * v₂) := by
  have h1 := gQuatUV_coords hsc u₁ v₁ β
  have h2 := gQuatUV_coords hsc u₂ v₂ β
  have hsinβ : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    have : β = 2 * (β / 2) := by ring
    conv_lhs => rw [this, Real.sin_two_mul]
  have hcosβ : Real.cos β = Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 := by
    have : β = 2 * (β / 2) := by ring
    conv_lhs => rw [this, Real.cos_two_mul']
  simp only [qmul, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
    hsinβ, hcosβ]
  ring

private theorem endpoint_cos_le {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) :
    let δ := modPiHalf (4 * φ)
    (4 * Real.sin φ ^ 2 < 1 → Real.cos (4 * φ) ≤ Real.cos |δ|) ∧
    (1 < 4 * Real.sin φ ^ 2 → -Real.cos (4 * φ) ≤ Real.cos |δ|) := by
  intro δ
  have hδ := modPiHalf_mem (4 * φ)
  have hcos_abs : Real.cos |δ| = Real.cos δ := Real.cos_abs δ
  have hcos_nn : 0 ≤ Real.cos |δ| := by
    rw [hcos_abs]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hδ.1], hδ.2.le⟩
  obtain ⟨l, hl⟩ := modPiHalf_exists_int (4 * φ)
  have hcos_eq : Real.cos (4 * φ) = if Even l then Real.cos |δ| else -Real.cos |δ| := by
    rw [hcos_abs]
    have h4 : 4 * φ = δ + (-l : ℤ) * Real.pi := by push_cast; linarith
    rw [h4]
    rcases Int.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hev : Even (m + m) := ⟨m, rfl⟩
      simp only [hev, ↓reduceIte]
      have : δ + (-(m + m) : ℤ) * Real.pi = δ + (-m : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    · have hnot : ¬ Even (2 * m + 1) := by intro ⟨k, hk⟩; omega
      simp only [hnot, ↓reduceIte]
      have : δ + (-(2 * m + 1) : ℤ) * Real.pi = (δ - Real.pi) + (-m : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_sub_pi]
  have hsin_pi6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hsin0 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  constructor
  · intro hlt
    have hsin_lt : Real.sin φ < 1 / 2 := by nlinarith
    have hφ_lt : φ < Real.pi / 6 := by
      by_contra hge
      push Not at hge
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ2.le hge
      linarith
    by_cases h4lt : 4 * φ < Real.pi / 2
    · have hl0 : l = 0 := by
        have hpi := Real.pi_pos
        have hl1 : (-1 : ℝ) < (l : ℝ) := by nlinarith [hδ.1, hl]
        have hl2 : (l : ℝ) < 1 := by nlinarith [hδ.2, hl]
        have : -1 < l := by exact_mod_cast hl1
        have : l < 1 := by exact_mod_cast hl2
        omega
      rw [hcos_eq, hl0]
      simp
    · push Not at h4lt
      have hcos_le0 : Real.cos (4 * φ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le h4lt (by linarith)
      linarith
  · intro hgt
    have hsin_gt : 1 / 2 < Real.sin φ := by nlinarith
    have hφ_gt : Real.pi / 6 < φ := by
      by_contra hle
      push Not at hle
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hle
      linarith
    by_cases h4le : 4 * φ < 3 * Real.pi / 2
    · have hl1 : l = -1 := by
        have hpi := Real.pi_pos
        have hlo : (-2 : ℝ) < (l : ℝ) := by nlinarith [hδ.1, hl]
        have hhi : (l : ℝ) < 0 := by nlinarith [hδ.2, hl]
        have : -2 < l := by exact_mod_cast hlo
        have : l < 0 := by exact_mod_cast hhi
        omega
      rw [hcos_eq, hl1]
      have hnot : ¬ Even (-1 : ℤ) := by decide
      simp [hnot]
    · push Not at h4le
      have hcos_ge0 : 0 ≤ Real.cos (4 * φ) := by
        rw [← Real.cos_two_pi_sub]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith

private theorem continuous_gQuatUV_coords {s c β : ℝ} (hsc : s ^ 2 + c ^ 2 = 1)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun θ ↦ (gQuatUV s c (u θ) (v θ) β).w) ∧
    Continuous (fun θ ↦ (gQuatUV s c (u θ) (v θ) β).x) ∧
    Continuous (fun θ ↦ (gQuatUV s c (u θ) (v θ) β).y) ∧
    Continuous (fun θ ↦ (gQuatUV s c (u θ) (v θ) β).z) := by
  have h (θ : ℝ) := gQuatUV_coords hsc (u θ) (v θ) β
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [(h _).1]; fun_prop
  · simp_rw [(h _).2.1]; fun_prop
  · simp_rw [(h _).2.2.1]; fun_prop
  · simp_rw [(h _).2.2.2]; fun_prop

private theorem continuous_qmul_w {p q : ℝ → Quat}
    (hpw : Continuous fun θ ↦ (p θ).w) (hpx : Continuous fun θ ↦ (p θ).x)
    (hpy : Continuous fun θ ↦ (p θ).y) (hpz : Continuous fun θ ↦ (p θ).z)
    (hqw : Continuous fun θ ↦ (q θ).w) (hqx : Continuous fun θ ↦ (q θ).x)
    (hqy : Continuous fun θ ↦ (q θ).y) (hqz : Continuous fun θ ↦ (q θ).z) :
    Continuous fun θ ↦ (qmul (p θ) (q θ)).w := by
  change Continuous fun θ ↦ (p θ).w * (q θ).w - (p θ).x * (q θ).x -
    (p θ).y * (q θ).y - (p θ).z * (q θ).z
  fun_prop

private theorem continuous_qmul_y {p q : ℝ → Quat}
    (hpw : Continuous fun θ ↦ (p θ).w) (hpx : Continuous fun θ ↦ (p θ).x)
    (hpy : Continuous fun θ ↦ (p θ).y) (hpz : Continuous fun θ ↦ (p θ).z)
    (hqw : Continuous fun θ ↦ (q θ).w) (hqx : Continuous fun θ ↦ (q θ).x)
    (hqy : Continuous fun θ ↦ (q θ).y) (hqz : Continuous fun θ ↦ (q θ).z) :
    Continuous fun θ ↦ (qmul (p θ) (q θ)).y := by
  change Continuous fun θ ↦ (p θ).w * (q θ).y + (p θ).y * (q θ).w +
    (p θ).z * (q θ).x - (p θ).x * (q θ).z
  fun_prop

/-- Rank-1 core (`4 s² sin²(β/2) = 1`) for Lemma 3. -/
private theorem fixed_beta_core_rank1 {s c β : ℝ} (hcpos : 0 < c)
    (hsq : s ^ 2 + c ^ 2 = 1) (hβ0 : 0 < β) (hβ2 : β < 2 * Real.pi)
    (h4s : 4 * s ^ 2 * Real.sin (β / 2) ^ 2 = 1) {k : ℕ} (hk2 : 2 ≤ k) :
    ∃ u₁ v₁ u₂ v₂ : ℝ, u₁ ^ 2 + v₁ ^ 2 = 1 ∧ u₂ ^ 2 + v₂ ^ 2 = 1 ∧
      let q := qmul (gQuatUV s c u₁ v₁ β) (gQuatUV s c u₂ v₂ β)
      q.z = 0 ∧ (chebPair q.w k).1 * c + (chebPair q.w k).2 * q.y * s = 0 := by
  set cb := Real.cos (β / 2); set sb := Real.sin (β / 2)
  have hsb0 : 0 < sb := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsbsq : cb ^ 2 + sb ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
  have hsinβ : Real.sin β = 2 * sb * cb := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.sin_two_mul]
  have hcosβ : Real.cos β = cb ^ 2 - sb ^ 2 := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul']
  set u₂ : ℝ := Real.cos β; set v₂ : ℝ := -Real.sin β
  have huv₂ : u₂ ^ 2 + v₂ ^ 2 = 1 := by simp only [u₂, v₂, neg_sq]; exact Real.cos_sq_add_sin_sq β
  have hcb_eq : Real.cos (β / 2) = cb := rfl; have hsb_eq : Real.sin (β / 2) = sb := rfl
  set g₂ := gQuatUV s c u₂ v₂ β
  have h2 := gQuatUV_coords hsq u₂ v₂ β
  have hg2w : g₂.w = 0 := by
    change (gQuatUV s c u₂ v₂ β).w = 0; rw [h2.1, hcb_eq, hsb_eq]
    simp only [u₂, v₂, hsinβ, hcosβ]; linear_combination cb * hsbsq - cb * h4s
  have hg2x : g₂.x = s * sb * (3 * cb ^ 2 - sb ^ 2) := by
    change (gQuatUV s c u₂ v₂ β).x = _; rw [h2.2.1, hcb_eq, hsb_eq]
    simp only [u₂, v₂, hsinβ, hcosβ]; ring
  have hg2y : g₂.y = -4 * s * c * cb * sb ^ 2 := by
    change (gQuatUV s c u₂ v₂ β).y = _; rw [h2.2.2.1, hsb_eq]; simp only [v₂, hsinβ]; ring
  have hg2z : g₂.z = c * sb := by
    change (gQuatUV s c u₂ v₂ β).z = _; rw [h2.2.2.2, hcb_eq, hsb_eq]
    simp only [u₂, v₂, hsinβ, hcosβ]; linear_combination c * sb * hsbsq
  have hqz_all : ∀ u₁ v₁ : ℝ, (qmul (gQuatUV s c u₁ v₁ β) g₂).z = 0 := fun u₁ v₁ ↦ by
    have h1 := gQuatUV_coords hsq u₁ v₁ β
    dsimp only [qmul]; rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hg2w, hg2x, hg2y, hg2z, hcb_eq, hsb_eq]
    linear_combination c * (-sb * cb * u₁ + v₁ * (1 - cb ^ 2 + sb ^ 2) / 2) * h4s -
      c * v₁ / 2 * hsbsq
  set Aw : ℝ := (qmul (gQuatUV s c 1 0 β) g₂).w; set Bw : ℝ := (qmul (gQuatUV s c 0 1 β) g₂).w
  have hAw : Aw = -Real.cos β := by
    have h1 := gQuatUV_coords hsq 1 0 β
    dsimp only [Aw, qmul]
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hg2w, hg2x, hg2y, hg2z, hcb_eq, hsb_eq,
      show Real.cos β = u₂ from rfl, hcosβ]
    linear_combination sb ^ 2 * hsq + s ^ 2 * sb ^ 2 * hsbsq - cb ^ 2 * h4s
  have hBw : Bw = Real.sin β := by
    have h0 := gQuatUV_coords hsq 0 1 β
    refine mul_left_cancel₀ (by positivity : (4 * sb ^ 2 : ℝ) ≠ 0) ?_
    dsimp only [Bw, qmul]
    rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, hg2w, hg2x, hg2y, hg2z, hcb_eq, hsb_eq, hsinβ]
    linear_combination sb * cb * (3 * cb ^ 2 - sb ^ 2 + 8 * c ^ 2 * sb ^ 2 - 3) * h4s +
      12 * sb ^ 3 * cb * hsq + 3 * sb * cb * hsbsq
  have hAB : Aw ^ 2 + Bw ^ 2 = 1 := by rw [hAw, hBw, neg_sq]; exact Real.cos_sq_add_sin_sq β
  let qCurve : ℝ → Quat := fun t ↦
    qmul (gQuatUV s c (Aw * Real.cos t - Bw * Real.sin t)
      (Bw * Real.cos t + Aw * Real.sin t) β) g₂
  have hqw_eq : ∀ t : ℝ, (qCurve t).w = Real.cos t := fun t ↦ by
    have hlin : ∀ u v : ℝ, (qmul (gQuatUV s c u v β) g₂).w = Aw * u + Bw * v := fun u v ↦ by
      have h1 := gQuatUV_coords hsq 1 0 β; have h0 := gQuatUV_coords hsq 0 1 β
      have hu := gQuatUV_coords hsq u v β
      simp only [Aw, Bw, qmul, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
        h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]; ring
    rw [hlin]; linear_combination Real.cos t * hAB
  let f : ℝ → ℝ := fun t ↦
    (chebPair (qCurve t).w k).1 * c + (chebPair (qCurve t).w k).2 * (qCurve t).y * s
  have hf_cont : Continuous f := by
    have hw : Continuous (fun t ↦ (qCurve t).w) := by simp_rw [hqw_eq]; exact Real.continuous_cos
    have hg1 := continuous_gQuatUV_coords hsq (β := β)
      (u := fun t ↦ Aw * Real.cos t - Bw * Real.sin t)
      (v := fun t ↦ Bw * Real.cos t + Aw * Real.sin t) (by fun_prop) (by fun_prop)
    have hy : Continuous (fun t ↦ (qCurve t).y) :=
      continuous_qmul_y hg1.1 hg1.2.1 hg1.2.2.1 hg1.2.2.2
        continuous_const continuous_const continuous_const continuous_const
    exact (((continuous_fst.comp ((chebPair_continuous k).comp hw)).mul continuous_const).add
      (((continuous_snd.comp ((chebPair_continuous k).comp hw)).mul hy).mul continuous_const))
  have hf0 : 0 < f 0 := by
    simp only [f, hqw_eq, Real.cos_zero]
    have hq0_norm : qNormSq (qCurve 0) = 1 := by
      rw [qNormSq_qmul, qNormSq_gQuatUV hsq _ β, qNormSq_gQuatUV hsq huv₂ β, mul_one]
      simpa [Real.cos_zero, Real.sin_zero] using hAB
    have hy0 : (qCurve 0).y = 0 := by
      have hw1 : (qCurve 0).w = 1 := by rw [hqw_eq, Real.cos_zero]
      unfold qNormSq at hq0_norm
      nlinarith only [hq0_norm, hw1, sq_nonneg (qCurve 0).x, sq_nonneg (qCurve 0).y,
        sq_nonneg (qCurve 0).z]
    rw [chebPair_one, hy0, mul_zero, zero_mul, add_zero, one_mul]; exact hcpos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hf_pik : f (Real.pi / k) < 0 := by
    simp only [f, hqw_eq]
    have hch := chebPair_cos (Real.pi / k) k
    have hkarg : (k : ℝ) * (Real.pi / (k : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hk_pos.ne'
    rw [hch.1, hkarg, Real.cos_pi]
    have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hsin_ne : Real.sin (Real.pi / (k : ℝ)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hk_pos)
        (by rw [div_lt_iff₀ hk_pos]; nlinarith only [Real.pi_pos, hk2R])).ne'
    have hU0 : (chebPair (Real.cos (Real.pi / k)) k).2 = 0 := by
      have h2 := hch.2; rw [hkarg, Real.sin_pi] at h2
      exact (mul_eq_zero.mp h2).resolve_left hsin_ne
    rw [hU0, zero_mul, zero_mul, add_zero]; linarith only [hcpos]
  obtain ⟨t, _, ht⟩ :=
    intermediate_value_Icc' (by positivity) hf_cont.continuousOn ⟨hf_pik.le, hf0.le⟩
  refine ⟨Aw * Real.cos t - Bw * Real.sin t, Bw * Real.cos t + Aw * Real.sin t, u₂, v₂,
    ?_, huv₂, hqz_all _ _, ht⟩
  linear_combination (Real.cos t ^ 2 + Real.sin t ^ 2) * hAB + Real.cos_sq_add_sin_sq t

private noncomputable def nondegP (s β θ : ℝ) : ℝ :=
  (-Real.sin β) * Real.cos θ + (-Real.cos β - 4 * s ^ 2 * Real.sin (β / 2) ^ 2) * Real.sin θ

private noncomputable def nondegQ (s β θ : ℝ) : ℝ :=
  (-Real.cos β) * Real.cos θ + (Real.sin β * (1 - 2 * s ^ 2)) * Real.sin θ

private noncomputable def nondegU2 (s β θ : ℝ) : ℝ :=
  -nondegQ s β θ / Real.sqrt (nondegP s β θ ^ 2 + nondegQ s β θ ^ 2)

private noncomputable def nondegV2 (s β θ : ℝ) : ℝ :=
  nondegP s β θ / Real.sqrt (nondegP s β θ ^ 2 + nondegQ s β θ ^ 2)

private noncomputable def nondegQCurve (s c β θ : ℝ) : Quat :=
  qmul (gQuatUV s c (Real.cos θ) (Real.sin θ) β)
    (gQuatUV s c (nondegU2 s β θ) (nondegV2 s β θ) β)

private theorem nondeg_r_pos {s β : ℝ} (hdet : 4 * s ^ 2 * Real.sin (β / 2) ^ 2 - 1 ≠ 0)
    (θ : ℝ) : 0 < Real.sqrt (nondegP s β θ ^ 2 + nondegQ s β θ ^ 2) := by
  set cb := Real.cos (β / 2); set sb := Real.sin (β / 2)
  have hsbsq : cb ^ 2 + sb ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
  have hsinβ : Real.sin β = 2 * sb * cb := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.sin_two_mul]
  have hcosβ : Real.cos β = cb ^ 2 - sb ^ 2 := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul']
  have hdet_eq : (-Real.sin β) * (Real.sin β * (1 - 2 * s ^ 2)) -
      (-Real.cos β) * (-Real.cos β - 4 * s ^ 2 * sb ^ 2) = 4 * s ^ 2 * sb ^ 2 - 1 := by
    simp only [hsinβ, hcosβ]
    linear_combination (4 * s ^ 2 * sb ^ 2 - cb ^ 2 - sb ^ 2 - 1) * hsbsq
  apply Real.sqrt_pos.mpr; by_contra hle; push Not at hle
  have hP0 : nondegP s β θ = 0 := by
    nlinarith only [hle, sq_nonneg (nondegP s β θ), sq_nonneg (nondegQ s β θ)]
  have hQ0 : nondegQ s β θ = 0 := by
    nlinarith only [hle, sq_nonneg (nondegP s β θ), sq_nonneg (nondegQ s β θ)]
  unfold nondegP at hP0; unfold nondegQ at hQ0
  have hc0 : Real.cos θ = 0 := (mul_eq_zero.mp (by
    rw [← hdet_eq]; linear_combination (Real.sin β * (1 - 2 * s ^ 2)) * hP0 -
      (-Real.cos β - 4 * s ^ 2 * sb ^ 2) * hQ0)).resolve_left hdet
  have hs0' : Real.sin θ = 0 := (mul_eq_zero.mp (by
    rw [← hdet_eq]
    linear_combination -(-Real.cos β) * hP0 + (-Real.sin β) * hQ0)).resolve_left hdet
  have h1 := Real.cos_sq_add_sin_sq θ; rw [hc0, hs0'] at h1; norm_num at h1

private theorem nondeg_endpoint_star {s c β : ℝ} (hs0 : 0 < s) (hslt : s < 1) (hcpos : 0 < c)
    (hsq : s ^ 2 + c ^ 2 = 1) (hβ0 : 0 < β) (hβ2 : β < 2 * Real.pi)
    (hδne : modPiHalf (4 * Real.arcsin (s * Real.sin (β / 2))) ≠ 0) :
    ∃ θstar : ℝ, (nondegQCurve s c β θstar).w = 1 := by
  set cb := Real.cos (β / 2); set sb := Real.sin (β / 2)
  have hsb0 : 0 < sb := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsbsq : cb ^ 2 + sb ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
  have hcb2 : cb ^ 2 = 1 - sb ^ 2 := by linarith
  have hsinβ : Real.sin β = 2 * sb * cb := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.sin_two_mul]
  have hcosβ : Real.cos β = cb ^ 2 - sb ^ 2 := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul']
  set φ := Real.arcsin (s * sb)
  have hssb1 : s * sb < 1 := by nlinarith [Real.sin_le_one (β / 2)]
  have hφ0 : 0 < φ := Real.arcsin_pos.mpr (mul_pos hs0 hsb0)
  have hφ2 : φ < Real.pi / 2 := by
    have hle : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (s * sb)
    by_contra hge; push Not at hge
    have hsin : Real.sin φ = s * sb := Real.sin_arcsin (by nlinarith) hssb1.le
    rw [le_antisymm hle hge, Real.sin_pi_div_two] at hsin; linarith
  have hsinφ : Real.sin φ = s * sb := Real.sin_arcsin (by nlinarith) hssb1.le
  have hns_pos : 0 < (sb * (1 - 2 * s ^ 2)) ^ 2 + cb ^ 2 := by
    by_contra hle; push Not at hle
    have hcb0 : cb = 0 := by nlinarith only [hle, sq_nonneg (sb * (1 - 2 * s ^ 2)), sq_nonneg cb]
    have h12 : sb * (1 - 2 * s ^ 2) = 0 := by
      nlinarith only [hle, sq_nonneg (sb * (1 - 2 * s ^ 2)), sq_nonneg cb]
    have hs2 : s ^ 2 = 1 / 2 := by
      have := (mul_eq_zero.mp h12).resolve_left hsb0.ne'; linarith only [this]
    have hsb_eq : sb = 1 := by nlinarith only [hsbsq, hcb0, hsb0]
    have hsin_eq : Real.sin φ = Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      have h1 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h2 : Real.sin φ ^ 2 = 1 / 2 := by rw [hsinφ, hsb_eq, mul_one, hs2]
      have hs_nn : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith only [hφ2, Real.pi_pos])
      nlinarith only [h1, h2, hs_nn, Real.sqrt_nonneg 2]
    have hφeq : φ = Real.pi / 4 := by
      have h2 := congrArg Real.arcsin hsin_eq
      rw [Real.arcsin_sin (by linarith only [hφ0, Real.pi_pos]) hφ2.le,
        Real.arcsin_sin (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])] at h2
      exact h2
    have hmod0 : modPiHalf (4 * φ) = 0 := by
      unfold modPiHalf
      rw [show 4 * φ = Real.pi by rw [hφeq]; ring, div_self Real.pi_pos.ne']
      have hfl : ⌊(1 : ℝ) + 1 / 2⌋ = 1 := by rw [Int.floor_eq_iff]; constructor <;> norm_num
      rw [hfl]; push_cast; ring
    exact hδne hmod0
  set ns := Real.sqrt ((sb * (1 - 2 * s ^ 2)) ^ 2 + cb ^ 2)
  have hns0 : 0 < ns := Real.sqrt_pos.mpr hns_pos
  have hns_sq : ns ^ 2 = (sb * (1 - 2 * s ^ 2)) ^ 2 + cb ^ 2 := Real.sq_sqrt hns_pos.le
  obtain ⟨αstar, hcs_raw, hss_raw⟩ := exists_angle_of_unit (u := sb * (1 - 2 * s ^ 2) / ns)
    (v := cb / ns) (by field_simp [hns0.ne']; linarith [hns_sq])
  refine ⟨αstar / 2, ?_⟩
  set θstar := αstar / 2
  have hg0 : (gQuatUV s c (Real.cos θstar) (Real.sin θstar) β).w = 0 := by
    rw [(gQuatUV_coords hsq _ _ β).1, hcs_raw, hss_raw]; field_simp [hns0.ne']; ring
  have hPQ_par : nondegP s β θstar * Real.cos θstar + nondegQ s β θstar * Real.sin θstar = 0 := by
    have hz0 : (qmul (gQuatUV s c (Real.cos θstar) (Real.sin θstar) β)
        (gQuatUV s c (Real.cos θstar) (Real.sin θstar) β)).z = 0 := by
      simp only [qmul, hg0]; ring
    rw [qmul_gQuatUV_z hsq] at hz0
    exact (mul_eq_zero.mp hz0).resolve_left hcpos.ne'
  have hPQ_cross :
      nondegP s β θstar * Real.sin θstar - nondegQ s β θstar * Real.cos θstar = -1 := by
    simp only [nondegP, nondegQ, hcs_raw, hss_raw, hsinβ, hcosβ]
    have hsb_eq : Real.sin (β / 2) = sb := rfl
    simp only [hsb_eq]
    field_simp [hns0.ne']; rw [hns_sq]; ring_nf; simp only [hcb2]
    linear_combination -(1 - sb ^ 2 + cb ^ 2) * hsbsq
  have hr_eq1 : Real.sqrt (nondegP s β θstar ^ 2 + nondegQ s β θstar ^ 2) = 1 := by
    have hsq1 : nondegP s β θstar ^ 2 + nondegQ s β θstar ^ 2 = 1 := by
      have hid : (nondegP s β θstar * Real.cos θstar + nondegQ s β θstar * Real.sin θstar) ^ 2 +
          (nondegP s β θstar * Real.sin θstar - nondegQ s β θstar * Real.cos θstar) ^ 2 =
          (nondegP s β θstar ^ 2 + nondegQ s β θstar ^ 2) *
            (Real.cos θstar ^ 2 + Real.sin θstar ^ 2) := by ring
      rw [hPQ_par, hPQ_cross, Real.cos_sq_add_sin_sq] at hid; linarith only [hid]
    rw [hsq1, Real.sqrt_one]
  have hu₂_eq : nondegU2 s β θstar = -Real.cos θstar := by
    simp only [nondegU2, hr_eq1, div_one]
    have hid : nondegQ s β θstar =
        (nondegP s β θstar * Real.cos θstar + nondegQ s β θstar * Real.sin θstar) *
          Real.sin θstar -
        (nondegP s β θstar * Real.sin θstar - nondegQ s β θstar * Real.cos θstar) *
          Real.cos θstar := by
      linear_combination -nondegQ s β θstar * Real.cos_sq_add_sin_sq θstar
    rw [hPQ_par, hPQ_cross] at hid; linarith only [hid]
  have hv₂_eq : nondegV2 s β θstar = -Real.sin θstar := by
    simp only [nondegV2, hr_eq1, div_one]
    have hid : nondegP s β θstar =
        (nondegP s β θstar * Real.cos θstar + nondegQ s β θstar * Real.sin θstar) *
          Real.cos θstar +
        (nondegP s β θstar * Real.sin θstar - nondegQ s β θstar * Real.cos θstar) *
          Real.sin θstar := by
      linear_combination -nondegP s β θstar * Real.cos_sq_add_sin_sq θstar
    rw [hPQ_par, hPQ_cross] at hid; linarith only [hid]
  have hg_neg : gQuatUV s c (nondegU2 s β θstar) (nondegV2 s β θstar) β =
      let g := gQuatUV s c (Real.cos θstar) (Real.sin θstar) β
      ⟨-g.w, -g.x, -g.y, -g.z⟩ := by
    rw [hu₂_eq, hv₂_eq]; simp only [gQuatUV, qmul, qMarkUV, qInit]; congr 1 <;> ring
  have hgnorm := qNormSq_gQuatUV hsq (Real.cos_sq_add_sin_sq θstar) β
  simp only [nondegQCurve, hg_neg, qmul]; unfold qNormSq at hgnorm; rw [hg0] at hgnorm ⊢
  linarith only [hgnorm]

private theorem nondeg_endpoint_neg_half {s c β : ℝ} (hs0 : 0 < s) (hslt : s < 1) (hcpos : 0 < c)
    (hsq : s ^ 2 + c ^ 2 = 1) (hβ0 : 0 < β) (hβ2 : β < 2 * Real.pi)
    (hdet : 4 * s ^ 2 * Real.sin (β / 2) ^ 2 - 1 ≠ 0) :
    (nondegQCurve s c β (-β / 2)).w ≤
      Real.cos |modPiHalf (4 * Real.arcsin (s * Real.sin (β / 2)))| := by
  set cb := Real.cos (β / 2); set sb := Real.sin (β / 2)
  have hsb0 : 0 < sb := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsbsq : cb ^ 2 + sb ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
  have hcb2 : cb ^ 2 = 1 - sb ^ 2 := by linarith
  have hsinβ : Real.sin β = 2 * sb * cb := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.sin_two_mul]
  have hcosβ : Real.cos β = cb ^ 2 - sb ^ 2 := by
    conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul']
  set φ := Real.arcsin (s * sb)
  have hssb1 : s * sb < 1 := by nlinarith [Real.sin_le_one (β / 2)]
  have hφ0 : 0 < φ := Real.arcsin_pos.mpr (mul_pos hs0 hsb0)
  have hφ2 : φ < Real.pi / 2 := by
    have hle : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (s * sb)
    by_contra hge; push Not at hge
    have hsin : Real.sin φ = s * sb := Real.sin_arcsin (by nlinarith) hssb1.le
    rw [le_antisymm hle hge, Real.sin_pi_div_two] at hsin; linarith
  have hsinφ : Real.sin φ = s * sb := Real.sin_arcsin (by nlinarith) hssb1.le
  set det : ℝ := 4 * s ^ 2 * sb ^ 2 - 1
  set θm : ℝ := -β / 2
  have hcm : Real.cos θm = cb := by simp [θm, cb, neg_div]
  have hsm : Real.sin θm = -sb := by simp [θm, sb, neg_div]
  have hPQ_par : nondegP s β θm * Real.cos θm + nondegQ s β θm * Real.sin θm = 0 := by
    have hz0 : (qmul (gQuatUV s c cb (-sb) β) (gQuatUV s c cb (-sb) β)).z = 0 := by
      have hgz : (gQuatUV s c cb (-sb) β).z = 0 := by
        rw [(gQuatUV_coords hsq cb (-sb) β).2.2.2]; ring
      simp only [qmul, hgz]; ring
    rw [qmul_gQuatUV_z hsq] at hz0
    simpa [nondegP, nondegQ, hcm, hsm] using (mul_eq_zero.mp hz0).resolve_left hcpos.ne'
  have hPQ_cross : nondegP s β θm * Real.sin θm - nondegQ s β θm * Real.cos θm = -det := by
    have hsb_eq : Real.sin (β / 2) = sb := rfl
    simp only [nondegP, nondegQ, det, hcm, hsm, hsinβ, hcosβ, hsb_eq]
    ring_nf; simp only [hcb2]
    linear_combination (1 - sb ^ 2 + cb ^ 2) * hsbsq
  have hr_eq : Real.sqrt (nondegP s β θm ^ 2 + nondegQ s β θm ^ 2) = |det| := by
    have hsq1 : nondegP s β θm ^ 2 + nondegQ s β θm ^ 2 = det ^ 2 := by
      have hid : (nondegP s β θm * Real.cos θm + nondegQ s β θm * Real.sin θm) ^ 2 +
          (nondegP s β θm * Real.sin θm - nondegQ s β θm * Real.cos θm) ^ 2 =
          (nondegP s β θm ^ 2 + nondegQ s β θm ^ 2) * (Real.cos θm ^ 2 + Real.sin θm ^ 2) := by
        ring
      rw [hPQ_par, hPQ_cross, Real.cos_sq_add_sin_sq] at hid; linarith only [hid]
    rw [hsq1, Real.sqrt_sq_eq_abs]
  have hQ_eq : nondegQ s β θm = det * Real.cos θm := by
    have hid : nondegQ s β θm =
        (nondegP s β θm * Real.cos θm + nondegQ s β θm * Real.sin θm) * Real.sin θm -
        (nondegP s β θm * Real.sin θm - nondegQ s β θm * Real.cos θm) * Real.cos θm := by
      linear_combination -nondegQ s β θm * Real.cos_sq_add_sin_sq θm
    rw [hPQ_par, hPQ_cross] at hid; linarith only [hid]
  have hP_eq : nondegP s β θm = -det * Real.sin θm := by
    have hid : nondegP s β θm =
        (nondegP s β θm * Real.cos θm + nondegQ s β θm * Real.sin θm) * Real.cos θm +
        (nondegP s β θm * Real.sin θm - nondegQ s β θm * Real.cos θm) * Real.sin θm := by
      linear_combination -nondegP s β θm * Real.cos_sq_add_sin_sq θm
    rw [hPQ_par, hPQ_cross] at hid; linarith only [hid]
  have hgsq_w : (qmul (gQuatUV s c (Real.cos θm) (Real.sin θm) β)
      (gQuatUV s c (Real.cos θm) (Real.sin θm) β)).w = Real.cos (4 * φ) := by
    have hgn := qNormSq_gQuatUV hsq (Real.cos_sq_add_sin_sq θm) β
    have hgw : (gQuatUV s c (Real.cos θm) (Real.sin θm) β).w = Real.cos (2 * φ) := by
      rw [(gQuatUV_coords hsq _ _ β).1, hcm, hsm, Real.cos_two_mul']
      change cb * cb - sb * (1 - 2 * s ^ 2) * -sb = Real.cos φ ^ 2 - Real.sin φ ^ 2
      linear_combination hsbsq - Real.sin_sq_add_cos_sq φ + 2 * (Real.sin φ + s * sb) * hsinφ
    have hqw2 : (qmul (gQuatUV s c (Real.cos θm) (Real.sin θm) β)
        (gQuatUV s c (Real.cos θm) (Real.sin θm) β)).w =
        2 * (gQuatUV s c (Real.cos θm) (Real.sin θm) β).w ^ 2 - 1 := by
      simp only [qmul]; unfold qNormSq at hgn; linarith only [hgn]
    conv_rhs => rw [show 4 * φ = 2 * (2 * φ) by ring, Real.cos_two_mul]
    rw [hqw2, hgw]
  have hend := endpoint_cos_le hφ0 hφ2
  rcases lt_or_gt_of_ne hdet with hlt_d | hgt_d
  · have hu₂m : nondegU2 s β θm = Real.cos θm := by
      rw [nondegU2, hr_eq, hQ_eq, abs_of_neg hlt_d]; field_simp [hlt_d.ne]
    have hv₂m : nondegV2 s β θm = Real.sin θm := by
      rw [nondegV2, hr_eq, hP_eq, abs_of_neg hlt_d]; field_simp [hlt_d.ne]
    rw [show (nondegQCurve s c β θm).w = Real.cos (4 * φ) by
      simp only [nondegQCurve, hu₂m, hv₂m, hgsq_w]]
    exact hend.1 (by rw [hsinφ]; linarith only [hlt_d])
  · have hu₂m : nondegU2 s β θm = -Real.cos θm := by
      rw [nondegU2, hr_eq, hQ_eq, abs_of_pos hgt_d]; field_simp [hgt_d.ne']
    have hv₂m : nondegV2 s β θm = -Real.sin θm := by
      rw [nondegV2, hr_eq, hP_eq, abs_of_pos hgt_d]; field_simp [hgt_d.ne']
    have hneg : gQuatUV s c (-Real.cos θm) (-Real.sin θm) β =
        let g := gQuatUV s c (Real.cos θm) (Real.sin θm) β
        ⟨-g.w, -g.x, -g.y, -g.z⟩ := by
      simp only [gQuatUV, qmul, qMarkUV, qInit]; congr 1 <;> ring
    have hqeq : (nondegQCurve s c β θm).w = -Real.cos (4 * φ) := by
      simp only [nondegQCurve, hu₂m, hv₂m, hneg]; rw [← hgsq_w]; simp only [qmul]; ring
    rw [hqeq]
    exact hend.2 (by rw [hsinφ]; linarith only [hgt_d])

/-- Generic non-degenerate core (`4 s² sin²(β/2) ≠ 1`) for Lemma 3. -/
private theorem fixed_beta_core_nondeg {s c β : ℝ} (hs0 : 0 < s) (hslt : s < 1) (hcpos : 0 < c)
    (hsq : s ^ 2 + c ^ 2 = 1) (hβ0 : 0 < β) (hβ2 : β < 2 * Real.pi)
    (hdet : 4 * s ^ 2 * Real.sin (β / 2) ^ 2 - 1 ≠ 0)
    (hδne : modPiHalf (4 * Real.arcsin (s * Real.sin (β / 2))) ≠ 0)
    {k : ℕ} (hk_gt : Real.pi / |modPiHalf (4 * Real.arcsin (s * Real.sin (β / 2)))| < (k : ℝ)) :
    ∃ u₁ v₁ u₂ v₂ : ℝ, u₁ ^ 2 + v₁ ^ 2 = 1 ∧ u₂ ^ 2 + v₂ ^ 2 = 1 ∧
      let q := qmul (gQuatUV s c u₁ v₁ β) (gQuatUV s c u₂ v₂ β)
      q.z = 0 ∧ (chebPair q.w k).1 * c + (chebPair q.w k).2 * q.y * s = 0 := by
  set δ := modPiHalf (4 * Real.arcsin (s * Real.sin (β / 2)))
  have hδabs0 : 0 < |δ| := abs_pos.mpr hδne
  have hδle : |δ| ≤ Real.pi / 2 := by
    have h := modPiHalf_mem (4 * Real.arcsin (s * Real.sin (β / 2)))
    rw [abs_le]; exact ⟨by linarith [h.1], h.2.le⟩
  have hk_pos : 0 < k := Nat.cast_pos.mp (lt_trans (div_pos Real.pi_pos hδabs0) hk_gt)
  have hpi_k_lt : Real.pi / (k : ℝ) < |δ| := by
    rwa [div_lt_iff₀ (Nat.cast_pos.mpr hk_pos), ← div_lt_iff₀' hδabs0]
  have hr_pos := nondeg_r_pos hdet
  have huv₂fn : ∀ θ : ℝ, nondegU2 s β θ ^ 2 + nondegV2 s β θ ^ 2 = 1 := fun θ ↦ by
    have hr0 := (hr_pos θ).ne'
    have hr2 : Real.sqrt (nondegP s β θ ^ 2 + nondegQ s β θ ^ 2) ^ 2 =
        nondegP s β θ ^ 2 + nondegQ s β θ ^ 2 := Real.sq_sqrt (by positivity)
    simp only [nondegU2, nondegV2]; field_simp [hr0]; linarith
  have hqz_curve : ∀ θ : ℝ, (nondegQCurve s c β θ).z = 0 := fun θ ↦ by
    unfold nondegQCurve; rw [qmul_gQuatUV_z hsq]
    have hr0 := (hr_pos θ).ne'
    change c * (nondegP s β θ * nondegU2 s β θ + nondegQ s β θ * nondegV2 s β θ) = 0
    simp only [nondegU2, nondegV2]; field_simp [hr0]; ring
  have hqnorm_curve : ∀ θ : ℝ, qNormSq (nondegQCurve s c β θ) = 1 := fun θ ↦ by
    unfold nondegQCurve
    rw [qNormSq_qmul, qNormSq_gQuatUV hsq (Real.cos_sq_add_sin_sq θ) β,
      qNormSq_gQuatUV hsq (huv₂fn θ) β, mul_one]
  have hr_cont : Continuous (fun θ ↦ Real.sqrt (nondegP s β θ ^ 2 + nondegQ s β θ ^ 2)) := by
    unfold nondegP nondegQ; fun_prop
  have hu₂_cont : Continuous (nondegU2 s β) :=
    (show Continuous (fun θ ↦ -nondegQ s β θ) by unfold nondegQ; fun_prop).div hr_cont
      (fun θ ↦ (hr_pos θ).ne')
  have hv₂_cont : Continuous (nondegV2 s β) :=
    (show Continuous (nondegP s β) by unfold nondegP; fun_prop).div hr_cont
      (fun θ ↦ (hr_pos θ).ne')
  have hg1_cont := continuous_gQuatUV_coords hsq (β := β) Real.continuous_cos Real.continuous_sin
  have hg2_cont := continuous_gQuatUV_coords hsq (β := β) hu₂_cont hv₂_cont
  have hqw_cont : Continuous (fun θ ↦ (nondegQCurve s c β θ).w) :=
    continuous_qmul_w hg1_cont.1 hg1_cont.2.1 hg1_cont.2.2.1 hg1_cont.2.2.2
      hg2_cont.1 hg2_cont.2.1 hg2_cont.2.2.1 hg2_cont.2.2.2
  have hqy_cont : Continuous (fun θ ↦ (nondegQCurve s c β θ).y) :=
    continuous_qmul_y hg1_cont.1 hg1_cont.2.1 hg1_cont.2.2.1 hg1_cont.2.2.2
      hg2_cont.1 hg2_cont.2.1 hg2_cont.2.2.1 hg2_cont.2.2.2
  obtain ⟨θstar, hqw_star⟩ := nondeg_endpoint_star hs0 hslt hcpos hsq hβ0 hβ2 hδne
  have hqw_m := nondeg_endpoint_neg_half hs0 hslt hcpos hsq hβ0 hβ2 hdet
  have hcos_pik_lt1 : Real.cos (Real.pi / (k : ℝ)) < 1 := by
    have hpos1 : 0 < Real.pi / (k : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr hk_pos)
    simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hpos1.le, by linarith⟩ hpos1
  have hcos_lt : Real.cos |δ| < Real.cos (Real.pi / (k : ℝ)) := by
    have hpos1 : 0 < Real.pi / (k : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr hk_pos)
    exact Real.strictAntiOn_cos ⟨hpos1.le, by linarith⟩ ⟨hδabs0.le, by linarith⟩ hpi_k_lt
  have hmem_w : Real.cos (Real.pi / (k : ℝ)) ∈
      Set.Icc ((nondegQCurve s c β (-β / 2)).w) ((nondegQCurve s c β θstar).w) := by
    rw [hqw_star]; exact ⟨le_trans hqw_m hcos_lt.le, hcos_pik_lt1.le⟩
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁ : ℝ, (nondegQCurve s c β θ₁).w = Real.cos (Real.pi / (k : ℝ)) := by
    rcases le_total (-β / 2) θstar with hle | hle
    · obtain ⟨θ₁, _, h⟩ := intermediate_value_Icc hle hqw_cont.continuousOn hmem_w; exact ⟨θ₁, h⟩
    · obtain ⟨θ₁, _, h⟩ := intermediate_value_Icc' hle hqw_cont.continuousOn hmem_w; exact ⟨θ₁, h⟩
  let f : ℝ → ℝ := fun θ ↦ (chebPair (nondegQCurve s c β θ).w k).1 * c +
    (chebPair (nondegQCurve s c β θ).w k).2 * (nondegQCurve s c β θ).y * s
  have hf_cont : Continuous f :=
    (((continuous_fst.comp ((chebPair_continuous k).comp hqw_cont)).mul continuous_const).add
      (((continuous_snd.comp ((chebPair_continuous k).comp hqw_cont)).mul hqy_cont).mul
        continuous_const))
  have hf_star : 0 < f θstar := by
    simp only [f, hqw_star, chebPair_one, one_mul]
    have hy0 : (nondegQCurve s c β θstar).y = 0 := by
      have hnorm := hqnorm_curve θstar; unfold qNormSq at hnorm; rw [hqw_star] at hnorm
      nlinarith [sq_nonneg (nondegQCurve s c β θstar).x,
        sq_nonneg (nondegQCurve s c β θstar).y, sq_nonneg (nondegQCurve s c β θstar).z]
    rw [hy0, mul_zero, zero_mul, add_zero]; exact hcpos
  have hf_θ₁ : f θ₁ < 0 := by
    simp only [f, hθ₁]
    have hch := chebPair_cos (Real.pi / (k : ℝ)) k
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
    have hkarg : (k : ℝ) * (Real.pi / (k : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hk_ne
    rw [hch.1, hkarg, Real.cos_pi]
    have hsin_ne : Real.sin (Real.pi / (k : ℝ)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Nat.cast_pos.mpr hk_pos))
        (by linarith)).ne'
    have hU0 : (chebPair (Real.cos (Real.pi / (k : ℝ))) k).2 = 0 := by
      have h2 := hch.2; rw [hkarg, Real.sin_pi] at h2
      exact (mul_eq_zero.mp h2).resolve_left hsin_ne
    rw [hU0, zero_mul, zero_mul, add_zero]; linarith
  have hmem_f : (0 : ℝ) ∈ Set.Icc (f θ₁) (f θstar) := ⟨hf_θ₁.le, hf_star.le⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, f θ = 0 := by
    rcases le_total θ₁ θstar with hle | hle
    · obtain ⟨θ, _, h⟩ := intermediate_value_Icc hle hf_cont.continuousOn hmem_f; exact ⟨θ, h⟩
    · obtain ⟨θ, _, h⟩ := intermediate_value_Icc' hle hf_cont.continuousOn hmem_f; exact ⟨θ, h⟩
  exact ⟨Real.cos θ, Real.sin θ, nondegU2 s β θ, nondegV2 s β θ, Real.cos_sq_add_sin_sq θ,
    huv₂fn θ, hqz_curve θ, hθ⟩

/-- **Lemma 3 (`lem:beta_fixed`, `main.tex:378-388`)**: Given any fixed `β ∈ (0, 2π)` and
`0 < λ = ‖Π_M ψ₀‖² ≤ 1` with `modPiHalf (4 arcsin(√λ sin(β/2))) ≠ 0`, for every integer
`k > k_lower = π / |modPiHalf (4 arcsin(√λ sin(β/2)))|`, there exist phases `α₁, α₂ : ℝ` such that
`|⟨M | (G(α₁, β) G(α₂, β))^k | ψ₀⟩| = 1`. -/
theorem fixed_beta_exact_search {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Submodule ℂ E} {ψ₀ : E} (hψ₀ : ‖ψ₀‖ = 1)
    (hlam : 0 < ‖M.starProjection ψ₀‖ ^ 2) {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2 * Real.pi)
    (hmod : modPiHalf (4 * Real.arcsin (Real.sqrt (‖M.starProjection ψ₀‖ ^ 2) *
      Real.sin (β / 2))) ≠ 0)
    {k : ℕ} (hk : betaFixedKLower (‖M.starProjection ψ₀‖ ^ 2) β < (k : ℝ)) :
    ∃ α₁ α₂ : ℝ,
      ‖⟪ketTarget M ψ₀,
        (((genGrover M ψ₀ α₂ β).trans (genGrover M ψ₀ α₁ β))^[k] ψ₀)⟫_ℂ‖ = 1 := by
  set s := ‖M.starProjection ψ₀‖
  have hs0 : 0 < s := lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp hlam).symm
  have hsle : s ≤ 1 := by
    have hsq := norm_sq_proj_add_perp M ψ₀; rw [hψ₀, one_pow] at hsq
    nlinarith [sq_nonneg ‖ψ₀ - M.starProjection ψ₀‖]
  rcases eq_or_lt_of_le hsle with hs1 | hslt
  · have hperp0 : ψ₀ - M.starProjection ψ₀ = 0 := by
      have hsq := norm_sq_proj_add_perp M ψ₀; rw [hψ₀, one_pow] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [hs1]))
    have hmem : ψ₀ ∈ M := by
      have heq : M.starProjection ψ₀ = ψ₀ := (sub_eq_zero.mp hperp0).symm
      rw [← heq]; exact Submodule.starProjection_apply_mem M ψ₀
    have hkt : ketTarget M ψ₀ = ψ₀ := by
      simp [ketTarget, Submodule.starProjection_eq_self_iff.mpr hmem, hψ₀]
    refine ⟨0, 0, ?_⟩
    set Q := (genGrover M ψ₀ 0 β).trans (genGrover M ψ₀ 0 β)
    have hstep : Q ψ₀ = Complex.exp (Complex.I * ((-2 * β : ℝ) : ℂ)) • ψ₀ := by
      simp only [Q, LinearIsometryEquiv.trans_apply, genGrover_of_mem hmem 0 β, map_smul,
        smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
    have hiter : ∀ m : ℕ, Q^[m] ψ₀ =
        Complex.exp (Complex.I * ((m * (-2 * β) : ℝ) : ℂ)) • ψ₀ := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, map_smul, hstep, smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
    rw [hkt, hiter k, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₀]
    simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (↑k * (-2 * β))
  · set c := ‖ψ₀ - M.starProjection ψ₀‖
    have hsq : s ^ 2 + c ^ 2 = 1 := by
      have h := norm_sq_proj_add_perp M ψ₀; rw [hψ₀, one_pow] at h; exact h
    have hcpos : 0 < c := lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp (by nlinarith)).symm
    have hψdecomp : ψ₀ = (s : ℂ) • ketTarget M ψ₀ + (c : ℂ) • ketPerp M ψ₀ :=
      decomp_ketTarget_ketPerp hs0 hcpos
    have hmod' : modPiHalf (4 * Real.arcsin (s * Real.sin (β / 2))) ≠ 0 := by
      simpa [s, Real.sqrt_sq hs0.le] using hmod
    have hk' : Real.pi / |modPiHalf (4 * Real.arcsin (s * Real.sin (β / 2)))| < (k : ℝ) := by
      simpa [betaFixedKLower, s, Real.sqrt_sq hs0.le] using hk
    have hcore : ∃ u₁ v₁ u₂ v₂ : ℝ, u₁ ^ 2 + v₁ ^ 2 = 1 ∧ u₂ ^ 2 + v₂ ^ 2 = 1 ∧
        let q := qmul (gQuatUV s c u₁ v₁ β) (gQuatUV s c u₂ v₂ β)
        q.z = 0 ∧ (chebPair q.w k).1 * c + (chebPair q.w k).2 * q.y * s = 0 := by
      by_cases hdet : 4 * s ^ 2 * Real.sin (β / 2) ^ 2 - 1 = 0
      · have hk2 : 2 ≤ k := by
          have hδle : |modPiHalf (4 * Real.arcsin (s * Real.sin (β / 2)))| ≤ Real.pi / 2 := by
            have h := modPiHalf_mem (4 * Real.arcsin (s * Real.sin (β / 2)))
            rw [abs_le]; exact ⟨by linarith [h.1], h.2.le⟩
          have h2lt : (2 : ℝ) < (k : ℝ) := by
            have hdiv : (2 : ℝ) ≤
                Real.pi / |modPiHalf (4 * Real.arcsin (s * Real.sin (β / 2)))| := by
              rw [le_div_iff₀ (abs_pos.mpr hmod')]; linarith
            linarith
          have : 2 < k := by exact_mod_cast h2lt
          omega
        exact fixed_beta_core_rank1 hcpos hsq hβ0 hβ2 (by linarith) hk2
      · exact fixed_beta_core_nondeg hs0 hslt hcpos hsq hβ0 hβ2 hdet hmod' hk'
    rcases hcore with ⟨u₁, v₁, u₂, v₂, huv₁, huv₂, hqz, hfre⟩
    obtain ⟨α₁, hca₁, hsa₁⟩ := exists_angle_of_unit huv₁
    obtain ⟨α₂, hca₂, hsa₂⟩ := exists_angle_of_unit huv₂
    refine ⟨α₁, α₂, ?_⟩
    set Q := (genGrover M ψ₀ α₂ β).trans (genGrover M ψ₀ α₁ β)
    set q := qmul (gQuat s c α₁ β) (gQuat s c α₂ β)
    have hq_eq : q = qmul (gQuatUV s c u₁ v₁ β) (gQuatUV s c u₂ v₂ β) := by
      simp [q, gQuat, hca₁, hsa₁, hca₂, hsa₂]
    have hqnorm : qNormSq q = 1 := by
      rw [qNormSq_qmul, qNormSq_gQuat hsq, qNormSq_gQuat hsq, mul_one]
    have hstep : ∀ z : ℂ × ℂ,
        Q (z.1 • ketTarget M ψ₀ + z.2 • ketPerp M ψ₀) =
          Complex.exp (Complex.I * (((α₁ + α₂ - 2 * β) / 2 : ℝ) : ℂ)) •
            ((pauliAction s c q z).1 • ketTarget M ψ₀ +
             (pauliAction s c q z).2 • ketPerp M ψ₀) := fun z ↦ by
      simp only [Q, LinearIsometryEquiv.trans_apply]
      rw [genGrover_2D hψ₀ hs0 hslt α₂ β z, map_smul, genGrover_2D hψ₀ hs0 hslt α₁ β, smul_smul,
        ← Complex.exp_add, pauliAction_qmul hsq]
      congr 2; push_cast; ring
    have hiter := iterate_2D Q (ketTarget M ψ₀) (ketPerp M ψ₀) s c hsq q
      ((α₁ + α₂ - 2 * β) / 2) hstep k ((s : ℂ), (c : ℂ))
    rw [← hψdecomp] at hiter
    have hnorm_w : ‖Q^[k] ψ₀‖ = 1 := by
      have hpres : ∀ m, ‖Q^[m] ψ₀‖ = ‖ψ₀‖ := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ihm]
      rw [hpres k, hψ₀]
    refine norm_inner_eq_one_of_snd_zero (norm_ketTarget hs0) hnorm_w
      (k * ((α₁ + α₂ - 2 * β) / 2)) _ _ hiter ?_
    rw [pauliAction_snd_init hsq, qPow_eq_cheb hqnorm k]
    simp only [hq_eq]
    rw [hqz, mul_zero, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_eq_zero]
    exact hfre

end Papers.arxiv_2309_13268
