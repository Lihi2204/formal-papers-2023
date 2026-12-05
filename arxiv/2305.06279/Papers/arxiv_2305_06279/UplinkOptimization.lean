module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie
   Mao, Chunxiao Jiang, Meixia Tao, "Vertical Federated Learning over Cloud-RAN: Convergence
   Analysis and System Optimization", arXiv:2305.06279 (v1), https://arxiv.org/abs/2305.06279.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RelativeLogDet
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2305_06279.UplinkFormulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uplink SCA Subproblem, Covariance Convexity, and Algorithm 2

Formalizes the successive convex approximation (SCA) subproblem
`\eqref{prob: uplink optimization6}`, the covariance optimization subproblem
`\eqref{prob: uplink optimization7}`, and Algorithm 2
convergence of Section IV.B.1 of Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie Mao, Chunxiao Jiang,
and Meixia Tao, *Vertical Federated Learning over Cloud-RAN: Convergence Analysis and System
Optimization*, `arXiv:2305.06279v1` (`cran4vfl.tex:776–834`),
under standard Lean axioms. Section IV.A and Problems `(31)–(36)` are formalized in
`Papers.arxiv_2305_06279.UplinkFormulation` and re-exported via `public import`.

## Main declarations

- **SCA subproblem `(37)`**: `scaQuadTerm`, `scaSurrogateTerm`, `scaSurrogate`,
  `scaQuadTerm_sub_scaSurrogateTerm`, `scaQuadTerm_le_scaSurrogateTerm`, `scaSurrogateTerm_self`,
  `uplinkRealQuadMax_le_scaSurrogate`, `scaSurrogate_self`, `convexOn_scaSurrogateTerm`,
  `convexOn_scaSurrogate`, `convexOn_realQuadForm`, `convex_uplinkRealEllipsoidLe`,
  `convex_uplinkEllipsoidLe`, `uplinkRealQuadMax_le_of_scaStep`,
  `uplinkRealQuadMax_le_of_isMinOn_scaSurrogate`.
- **Covariance subproblem `(38)`**: `uplinkSignalPlusNoiseMat`,
  `uplinkSignalPlusNoiseMat_posSemidef`, `uplinkSignalPlusNoiseMat_posDef`, `uplinkProb7Obj`,
  `convexOn_uplinkProb7Obj`, `convexOn_uplinkProb7Obj_block`, `uplinkProb7Feasible`,
  `uplinkJointCap_eq_relativeLogReDet`, `convex_isPosDiag_tuple`, `convexOn_uplinkJointCap`,
  `strictConvexOn_uplinkJointCap`, `convex_uplinkProb7Feasible`.
- **Algorithm 2 convergence and joint witness**: `innerLoop_antitone_and_tendsto`,
  `uplinkOptProb1Obj_le_of_solveProb7`, `uplinkOptProb1Obj_le_of_normalizedInner`,
  `outerLoop_antitone_and_tendsto`, `exists_joint_uplink_optimization_witness`.
-/

public section

namespace Papers.arxiv_2305_06279

open Matrix
open scoped ComplexOrder

/-! ### Private Helpers -/

private theorem inv_neg_antitone_lt {a b : ℝ} (ha : a < 0) (hb : b < 0) (hab : a ≤ b) :
    -a⁻¹ ≤ -b⁻¹ := by
  have h : (-a)⁻¹ ≤ (-b)⁻¹ :=
    (inv_le_inv₀ (neg_pos.mpr ha) (neg_pos.mpr hb)).mpr (neg_le_neg hab)
  simpa only [inv_neg] using h

private theorem fin_two_sup' (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = f 0 ⊔ f 1 :=
  le_antisymm
    (Finset.sup'_le _ _ fun k _ ↦ by
      fin_cases k
      · exact le_max_left _ _
      · exact le_max_right _ _)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

private theorem fin_two_inf' (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = f 0 ⊓ f 1 :=
  le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
    (Finset.le_inf' _ _ fun k _ ↦ by
      fin_cases k
      · exact min_le_left _ _
      · exact min_le_right _ _)

private theorem dotProduct_mulVec_symm {γ : Type*} [Fintype γ] {H : Matrix γ γ ℝ}
    (hH : H.IsSymm) (x y : γ → ℝ) : x ⬝ᵥ H *ᵥ y = y ⬝ᵥ H *ᵥ x := by
  calc x ⬝ᵥ H *ᵥ y = x ᵥ* H ⬝ᵥ y := Matrix.dotProduct_mulVec x H y
    _ = (Hᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
    _ = y ⬝ᵥ H *ᵥ x := by rw [hH.eq, dotProduct_comm]

private theorem blockDiagonal_convex_comb {M N : ℕ}
    {Q₁ Q₂ : Fin N → Matrix (Fin M) (Fin M) ℂ} (a b : ℝ) :
    Matrix.blockDiagonal (a • Q₁ + b • Q₂) =
      a • Matrix.blockDiagonal Q₁ + b • Matrix.blockDiagonal Q₂ := by
  ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
  by_cases hn : n₁ = n₂ <;> simp [Matrix.blockDiagonal_apply, Complex.real_smul, hn]

private theorem blockDiagonal_injective {M N : ℕ} :
    Function.Injective (Matrix.blockDiagonal :
      (Fin N → Matrix (Fin M) (Fin M) ℂ) → Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) := by
  intro Q₁ Q₂ h; ext n m₁ m₂
  simpa [Matrix.blockDiagonal_apply] using congrFun (congrFun h (m₁, n)) (m₂, n)

/-! ### Section IV.B.1: SCA Surrogate Subproblem (37) -/

section SCA

variable {K : ℕ} {γ : Type*} [Fintype γ]

/-- Concave quadratic term `u(m_r) = m_rᵀ H_tilde m_r` (`cran4vfl.tex:776`). -/
def scaQuadTerm (H_tilde : Matrix γ γ ℝ) (m_r : γ → ℝ) : ℝ := m_r ⬝ᵥ H_tilde *ᵥ m_r

theorem scaQuadTerm_def (H_tilde : Matrix γ γ ℝ) :
    scaQuadTerm H_tilde = fun m_r ↦ m_r ⬝ᵥ H_tilde *ᵥ m_r := by rfl

@[simp, grind =]
theorem scaQuadTerm_apply (H_tilde : Matrix γ γ ℝ) (m_r : γ → ℝ) :
    scaQuadTerm H_tilde m_r = m_r ⬝ᵥ H_tilde *ᵥ m_r := by rfl

/-- First-order tangent majorant term `(2 H_tilde m_ref)ᵀ m_r - m_refᵀ H_tilde m_ref` in `(37)`
(`cran4vfl.tex:780, 786`). -/
def scaSurrogateTerm (H_tilde : Matrix γ γ ℝ) (m_ref m_r : γ → ℝ) : ℝ :=
  (2 • (H_tilde *ᵥ m_ref)) ⬝ᵥ m_r - m_ref ⬝ᵥ H_tilde *ᵥ m_ref

theorem scaSurrogateTerm_def (H_tilde : Matrix γ γ ℝ) (m_ref : γ → ℝ) :
    scaSurrogateTerm H_tilde m_ref =
      fun m_r ↦ (2 • (H_tilde *ᵥ m_ref)) ⬝ᵥ m_r - m_ref ⬝ᵥ H_tilde *ᵥ m_ref := by rfl

@[simp, grind =]
theorem scaSurrogateTerm_apply (H_tilde : Matrix γ γ ℝ) (m_ref m_r : γ → ℝ) :
    scaSurrogateTerm H_tilde m_ref m_r =
      2 * ((H_tilde *ᵥ m_ref) ⬝ᵥ m_r) - m_ref ⬝ᵥ H_tilde *ᵥ m_ref := by
  simp only [scaSurrogateTerm, two_smul, add_dotProduct]; ring

/-- SCA surrogate objective `max_k ((2 H_tilde_k m_ref)ᵀ m_r - m_refᵀ H_tilde_k m_ref)` in `(37)`
(`cran4vfl.tex:785–786`). -/
def scaSurrogate [NeZero K] (H_tilde : Fin K → Matrix γ γ ℝ) (m_ref m_r : γ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ scaSurrogateTerm (H_tilde k) m_ref m_r

theorem scaSurrogate_def [NeZero K] (H_tilde : Fin K → Matrix γ γ ℝ) (m_ref : γ → ℝ) :
    scaSurrogate H_tilde m_ref =
      fun m_r ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
        scaSurrogateTerm (H_tilde k) m_ref m_r := by rfl

@[simp, grind =]
theorem scaSurrogate_apply [NeZero K] (H_tilde : Fin K → Matrix γ γ ℝ) (m_ref m_r : γ → ℝ) :
    scaSurrogate H_tilde m_ref m_r =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦
        2 * ((H_tilde k *ᵥ m_ref) ⬝ᵥ m_r) - m_ref ⬝ᵥ H_tilde k *ᵥ m_ref := by
  simp only [scaSurrogate, scaSurrogateTerm_apply]

/-- Exact quadratic remainder identity for `(37)`: for symmetric `H_tilde`,
`u(m_r) - scaSurrogateTerm H_tilde m_ref m_r = u(m_r - m_ref)`. -/
theorem scaQuadTerm_sub_scaSurrogateTerm {H_tilde : Matrix γ γ ℝ} (hH : H_tilde.IsSymm)
    (m_ref m_r : γ → ℝ) :
    scaQuadTerm H_tilde m_r - scaSurrogateTerm H_tilde m_ref m_r =
      scaQuadTerm H_tilde (m_r - m_ref) := by
  simp only [scaQuadTerm_apply, scaSurrogateTerm_apply, dotProduct_sub, sub_dotProduct,
    Matrix.mulVec_sub]
  have h1 : (H_tilde *ᵥ m_ref) ⬝ᵥ m_r = m_r ⬝ᵥ H_tilde *ᵥ m_ref := dotProduct_comm _ _
  have h2 : m_ref ⬝ᵥ H_tilde *ᵥ m_r = m_r ⬝ᵥ H_tilde *ᵥ m_ref := dotProduct_mulVec_symm hH _ _
  linarith

theorem scaQuadTerm_le_scaSurrogateTerm {H_tilde : Matrix γ γ ℝ} (hH : H_tilde.IsSymm)
    (hNeg : (-H_tilde).PosSemidef) (m_ref m_r : γ → ℝ) :
    scaQuadTerm H_tilde m_r ≤ scaSurrogateTerm H_tilde m_ref m_r := by
  have hnn : 0 ≤ (m_r - m_ref) ⬝ᵥ (-H_tilde) *ᵥ (m_r - m_ref) := by
    simpa using hNeg.dotProduct_mulVec_nonneg (m_r - m_ref)
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_nonneg] at hnn
  rw [← sub_nonpos, scaQuadTerm_sub_scaSurrogateTerm hH m_ref m_r, scaQuadTerm_apply]
  exact hnn

theorem scaSurrogateTerm_self (H_tilde : Matrix γ γ ℝ) (m_ref : γ → ℝ) :
    scaSurrogateTerm H_tilde m_ref m_ref = scaQuadTerm H_tilde m_ref := by
  simp only [scaSurrogateTerm_apply, scaQuadTerm_apply, dotProduct_comm (H_tilde *ᵥ m_ref) m_ref]
  ring

theorem uplinkRealQuadMax_le_scaSurrogate [NeZero K] {H_tilde : Fin K → Matrix γ γ ℝ}
    (hSymm : ∀ k, (H_tilde k).IsSymm) (hNeg : ∀ k, (-H_tilde k).PosSemidef)
    (m_ref m_r : γ → ℝ) :
    uplinkRealQuadMax H_tilde m_r ≤ scaSurrogate H_tilde m_ref m_r := by
  rw [uplinkRealQuadMax_apply, scaSurrogate_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
    (scaQuadTerm_le_scaSurrogateTerm (hSymm k) (hNeg k) m_ref m_r).trans
      (Finset.le_sup' (fun j ↦ scaSurrogateTerm (H_tilde j) m_ref m_r) (Finset.mem_univ k))

theorem scaSurrogate_self [NeZero K] (H_tilde : Fin K → Matrix γ γ ℝ) (m_ref : γ → ℝ) :
    scaSurrogate H_tilde m_ref m_ref = uplinkRealQuadMax H_tilde m_ref := by
  simp only [scaSurrogate_def, uplinkRealQuadMax_apply, scaSurrogateTerm_self, scaQuadTerm_apply]

/-- Each affine tangent term `scaSurrogateTerm` is convex on `Set.univ`. -/
theorem convexOn_scaSurrogateTerm (H_tilde : Matrix γ γ ℝ) (m_ref : γ → ℝ) :
    ConvexOn ℝ Set.univ (scaSurrogateTerm H_tilde m_ref) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [scaSurrogateTerm_apply, smul_eq_mul, dotProduct_add, dotProduct_smul]
  have h1 : a * (m_ref ⬝ᵥ H_tilde *ᵥ m_ref) + b * (m_ref ⬝ᵥ H_tilde *ᵥ m_ref) =
      m_ref ⬝ᵥ H_tilde *ᵥ m_ref := by rw [← add_mul, hab, one_mul]
  linarith

/-- Convexity of the SCA objective in Problem `(37)` (`cran4vfl.tex:785–786`). -/
theorem convexOn_scaSurrogate [NeZero K] (H_tilde : Fin K → Matrix γ γ ℝ) (m_ref : γ → ℝ) :
    ConvexOn ℝ Set.univ (scaSurrogate H_tilde m_ref) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [scaSurrogate_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  have hk := (convexOn_scaSurrogateTerm (H_tilde k) m_ref).2 (Set.mem_univ x) (Set.mem_univ y)
    ha hb hab
  have hx : scaSurrogateTerm (H_tilde k) m_ref x ≤ scaSurrogate H_tilde m_ref x := by
    rw [scaSurrogate_def]
    exact Finset.le_sup' (fun j ↦ scaSurrogateTerm (H_tilde j) m_ref x) (Finset.mem_univ k)
  have hy : scaSurrogateTerm (H_tilde k) m_ref y ≤ scaSurrogate H_tilde m_ref y := by
    rw [scaSurrogate_def]
    exact Finset.le_sup' (fun j ↦ scaSurrogateTerm (H_tilde j) m_ref y) (Finset.mem_univ k)
  exact hk.trans (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))

/-- A real PSD quadratic form `m_r ↦ m_rᵀ Q' m_r` is convex on `Set.univ`. -/
theorem convexOn_realQuadForm {Q' : Matrix γ γ ℝ} (hQ : Q'.PosSemidef) :
    ConvexOn ℝ Set.univ (fun m_r : γ → ℝ ↦ m_r ⬝ᵥ Q' *ᵥ m_r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hxy : y ⬝ᵥ Q' *ᵥ x = x ⬝ᵥ Q' *ᵥ y := dotProduct_mulVec_symm hQ.isHermitian y x
  have hnn : 0 ≤ (x - y) ⬝ᵥ Q' *ᵥ (x - y) := by
    simpa using hQ.dotProduct_mulVec_nonneg (x - y)
  have hdiff_nn : 0 ≤ a * b * ((x - y) ⬝ᵥ Q' *ᵥ (x - y)) :=
    mul_nonneg (mul_nonneg ha hb) hnn
  have hexp1 : (a • x + b • y) ⬝ᵥ Q' *ᵥ (a • x + b • y) =
      a ^ 2 * (x ⬝ᵥ Q' *ᵥ x) + 2 * (a * b) * (x ⬝ᵥ Q' *ᵥ y) + b ^ 2 * (y ⬝ᵥ Q' *ᵥ y) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy]; ring
  have hexp2 : (x - y) ⬝ᵥ Q' *ᵥ (x - y) =
      x ⬝ᵥ Q' *ᵥ x - 2 * (x ⬝ᵥ Q' *ᵥ y) + y ⬝ᵥ Q' *ᵥ y := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hxy]; ring
  have ha_id : a - a ^ 2 = a * b := by calc a - a ^ 2 = a * (a + b) - a ^ 2 := by rw [hab, mul_one]
    _ = a * b := by ring
  have hb_id : b - b ^ 2 = a * b := by calc b - b ^ 2 = b * (a + b) - b ^ 2 := by rw [hab, mul_one]
    _ = a * b := by ring
  have hcalc : a * (x ⬝ᵥ Q' *ᵥ x) + b * (y ⬝ᵥ Q' *ᵥ y) -
      (a ^ 2 * (x ⬝ᵥ Q' *ᵥ x) + 2 * (a * b) * (x ⬝ᵥ Q' *ᵥ y) + b ^ 2 * (y ⬝ᵥ Q' *ᵥ y)) =
      a * b * (x ⬝ᵥ Q' *ᵥ x - 2 * (x ⬝ᵥ Q' *ᵥ y) + y ⬝ᵥ Q' *ᵥ y) := by
    linear_combination (x ⬝ᵥ Q' *ᵥ x) * ha_id + (y ⬝ᵥ Q' *ᵥ y) * hb_id
  dsimp only; rw [hexp1]; rw [hexp2] at hdiff_nn
  change _ ≤ a * (x ⬝ᵥ Q' *ᵥ x) + b * (y ⬝ᵥ Q' *ᵥ y)
  linarith

/-- Convexity of the feasible ellipsoid `uplinkRealEllipsoidLe Q'` in `(36)`–`(37)`. -/
theorem convex_uplinkRealEllipsoidLe {Q' : Matrix γ γ ℝ} (hQ : Q'.PosSemidef) :
    Convex ℝ (uplinkRealEllipsoidLe Q') := by
  simpa [uplinkRealEllipsoidLe_def] using (convexOn_realQuadForm hQ).convex_le 1

/-- Convexity of the complex feasible ellipsoid `uplinkEllipsoidLe Q_tilde` in `(34)`. -/
theorem convex_uplinkEllipsoidLe {Q_tilde : Matrix γ γ ℂ} (hQ : Q_tilde.PosSemidef) :
    Convex ℝ (uplinkEllipsoidLe Q_tilde) := by
  have hpre : uplinkEllipsoidLe Q_tilde =
      (realifyVecEquiv γ) ⁻¹' uplinkRealEllipsoidLe Q_tilde.realify := by
    ext m
    rw [Set.mem_preimage, realifyVecEquiv_apply, realifyVec_mem_uplinkRealEllipsoidLe_iff]
  rw [hpre]
  exact (convex_uplinkRealEllipsoidLe (Matrix.posSemidef_realify_iff.mpr hQ)).linear_preimage
    (realifyVecEquiv γ).toLinearMap

/-- Single-step SCA descent for `(37)`: any update reducing `scaSurrogate H_tilde m_l`
relative to `m_l` decreases `uplinkRealQuadMax H_tilde`. -/
theorem uplinkRealQuadMax_le_of_scaStep [NeZero K] {H_tilde : Fin K → Matrix γ γ ℝ}
    (hSymm : ∀ k, (H_tilde k).IsSymm) (hNeg : ∀ k, (-H_tilde k).PosSemidef)
    {m_l m_next : γ → ℝ} (hstep : scaSurrogate H_tilde m_l m_next ≤ scaSurrogate H_tilde m_l m_l) :
    uplinkRealQuadMax H_tilde m_next ≤ uplinkRealQuadMax H_tilde m_l :=
  (uplinkRealQuadMax_le_scaSurrogate hSymm hNeg m_l m_next).trans
    (hstep.trans_eq (scaSurrogate_self H_tilde m_l))

/-- Single-step SCA descent when `m_next` minimizes `scaSurrogate H_tilde m_l` over `E`. -/
theorem uplinkRealQuadMax_le_of_isMinOn_scaSurrogate [NeZero K] {H_tilde : Fin K → Matrix γ γ ℝ}
    (hSymm : ∀ k, (H_tilde k).IsSymm) (hNeg : ∀ k, (-H_tilde k).PosSemidef) {E : Set (γ → ℝ)}
    {m_l m_next : γ → ℝ} (hm_l : m_l ∈ E)
    (hmin : IsMinOn (scaSurrogate H_tilde m_l) E m_next) :
    uplinkRealQuadMax H_tilde m_next ≤ uplinkRealQuadMax H_tilde m_l :=
  uplinkRealQuadMax_le_of_scaStep hSymm hNeg (hmin hm_l)

end SCA

/-! ### Section IV.B.1: Convexity of Covariance Subproblem (38) -/

section Problem7

variable {K M N : ℕ}

/-- Signal-plus-AWGN matrix `A = P_UL ∑ k h_k h_kᴴ + σ_z^2 I` in the uplink capacity constraint
(`\eqref{prob: uplink optimization1}`, `\eqref{prob: uplink optimization7}`). -/
noncomputable def uplinkSignalPlusNoiseMat (h_UL : Fin K → Fin N → Fin M → ℂ)
    (P_UL sigmaZSq : ℝ) : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
  (P_UL : ℂ) • (∑ k : Fin K, vecMulVec (stackVec (h_UL k)) (star (stackVec (h_UL k)))) +
    (sigmaZSq : ℂ) • 1

theorem uplinkSignalPlusNoiseMat_def (h_UL : Fin K → Fin N → Fin M → ℂ) (P_UL sigmaZSq : ℝ) :
    uplinkSignalPlusNoiseMat h_UL P_UL sigmaZSq =
      (P_UL : ℂ) • (∑ k : Fin K, vecMulVec (stackVec (h_UL k)) (star (stackVec (h_UL k)))) +
        (sigmaZSq : ℂ) • 1 := by rfl

theorem uplinkSignalPlusNoiseMat_posSemidef (h_UL : Fin K → Fin N → Fin M → ℂ)
    {P_UL sigmaZSq : ℝ} (hP : 0 ≤ P_UL) (hσ : 0 ≤ sigmaZSq) :
    (uplinkSignalPlusNoiseMat h_UL P_UL sigmaZSq).PosSemidef := by
  have hS : (∑ k : Fin K, vecMulVec (stackVec (h_UL k)) (star (stackVec (h_UL k)))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_vecMulVec_self_star _
  exact (hS.smul (Complex.zero_le_real.mpr hP)).add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσ))

theorem uplinkSignalPlusNoiseMat_posDef (h_UL : Fin K → Fin N → Fin M → ℂ)
    {P_UL sigmaZSq : ℝ} (hP : 0 ≤ P_UL) (hσ : 0 < sigmaZSq) :
    (uplinkSignalPlusNoiseMat h_UL P_UL sigmaZSq).PosDef := by
  have hS : (∑ k : Fin K, vecMulVec (stackVec (h_UL k)) (star (stackVec (h_UL k)))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_vecMulVec_self_star _
  have hI : ((sigmaZSq : ℂ) • (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hσ, rfl⟩)
  rw [uplinkSignalPlusNoiseMat_def, add_comm]
  exact hI.add_posSemidef (hS.smul (Complex.zero_le_real.mpr hP))

/-- Objective of Subproblem `(38)` (`\eqref{prob: uplink optimization7}`, `cran4vfl.tex:796`):
`mᴴ (σ_z^2 I + Q_UL) m`. -/
def uplinkProb7Obj (sigmaZSq : ℝ) (m : Fin M × Fin N → ℂ)
    (Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) : ℝ :=
  (star m ⬝ᵥ ((sigmaZSq : ℂ) • 1 + Q_UL) *ᵥ m).re

theorem uplinkProb7Obj_def (sigmaZSq : ℝ) (m : Fin M × Fin N → ℂ)
    (Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    uplinkProb7Obj sigmaZSq m Q_UL =
      (star m ⬝ᵥ ((sigmaZSq : ℂ) • 1 + Q_UL) *ᵥ m).re := by rfl

@[simp, grind =]
theorem uplinkProb7Obj_apply (sigmaZSq : ℝ) (m : Fin M × Fin N → ℂ)
    (Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    uplinkProb7Obj sigmaZSq m Q_UL = sigmaZSq * (star m ⬝ᵥ m).re + (star m ⬝ᵥ Q_UL *ᵥ m).re := by
  simp only [uplinkProb7Obj, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]

/-- The objective of Subproblem `(38)` is affine and hence convex in `Q_UL`. -/
theorem convexOn_uplinkProb7Obj (sigmaZSq : ℝ) (m : Fin M × Fin N → ℂ) :
    ConvexOn ℝ Set.univ (uplinkProb7Obj sigmaZSq m) := by
  refine ⟨convex_univ, fun Q₁ _ Q₂ _ a b _ _ hab ↦ ?_⟩
  simp only [uplinkProb7Obj_apply, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hc : (a + b) * (sigmaZSq * (star m ⬝ᵥ m).re) = sigmaZSq * (star m ⬝ᵥ m).re := by
    rw [hab, one_mul]
  linarith

/-- The objective of Subproblem `(38)` is convex in the per-RRH covariance family `Q_n`. -/
theorem convexOn_uplinkProb7Obj_block (sigmaZSq : ℝ) (m : Fin M × Fin N → ℂ) :
    ConvexOn ℝ Set.univ
      (fun Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ ↦
        uplinkProb7Obj sigmaZSq m (Matrix.blockDiagonal Q_n)) := by
  refine ⟨convex_univ, fun Q₁ _ Q₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [blockDiagonal_convex_comb]
  exact (convexOn_uplinkProb7Obj sigmaZSq m).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Feasible set of Subproblem `(38)` (`\eqref{prob: uplink optimization7}`,
`cran4vfl.tex:798–799`). -/
noncomputable def uplinkProb7Feasible (h_UL : Fin K → Fin N → Fin M → ℂ)
    (P_UL sigmaZSq C : ℝ) : Set (Fin N → Matrix (Fin M) (Fin M) ℂ) :=
  {Q_n | (∀ n, IsPosDiag (Q_n n)) ∧ uplinkJointCap h_UL P_UL sigmaZSq Q_n ≤ C}

theorem uplinkProb7Feasible_def (h_UL : Fin K → Fin N → Fin M → ℂ) (P_UL sigmaZSq C : ℝ) :
    uplinkProb7Feasible h_UL P_UL sigmaZSq C =
      {Q_n | (∀ n, IsPosDiag (Q_n n)) ∧ uplinkJointCap h_UL P_UL sigmaZSq Q_n ≤ C} := by rfl

@[simp, grind =]
theorem mem_uplinkProb7Feasible (h_UL : Fin K → Fin N → Fin M → ℂ) (P_UL sigmaZSq C : ℝ)
    (Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    Q_n ∈ uplinkProb7Feasible h_UL P_UL sigmaZSq C ↔
      (∀ n, IsPosDiag (Q_n n)) ∧ uplinkJointCap h_UL P_UL sigmaZSq Q_n ≤ C := by rfl

/-- Identifies `uplinkJointCap` with `Matrix.relativeLogReDet` whenever `0 ≤ P_UL`, `0 ≤ sigmaZSq`,
and every block `Q_n n` is positive-diagonal. -/
theorem uplinkJointCap_eq_relativeLogReDet (h_UL : Fin K → Fin N → Fin M → ℂ) {P_UL sigmaZSq : ℝ}
    (hP : 0 ≤ P_UL) (hσ : 0 ≤ sigmaZSq) {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ}
    (hQ : ∀ n, IsPosDiag (Q_n n)) :
    uplinkJointCap h_UL P_UL sigmaZSq Q_n =
      Matrix.relativeLogReDet (uplinkSignalPlusNoiseMat h_UL P_UL sigmaZSq)
        (Matrix.blockDiagonal Q_n) := by
  have hA : (uplinkSignalPlusNoiseMat h_UL P_UL sigmaZSq).PosSemidef :=
    uplinkSignalPlusNoiseMat_posSemidef h_UL hP hσ
  have hQ_pd : (Matrix.blockDiagonal Q_n).PosDef := (IsPosDiag.blockDiagonal hQ).posDef
  have hAQ_pd := hQ_pd.posSemidef_add hA
  rw [uplinkJointCap_def, Matrix.relativeLogReDet_def, ← uplinkSignalPlusNoiseMat_def]
  exact Real.log_div (Complex.pos_iff.mp hAQ_pd.det_pos).1.ne'
    (Complex.pos_iff.mp hQ_pd.det_pos).1.ne'

/-- Positive-diagonal matrix tuples form a convex cone over `ℝ`. -/
theorem convex_isPosDiag_tuple :
    Convex ℝ {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ | ∀ n, IsPosDiag (Q_n n)} := by
  intro Q₁ h₁ Q₂ h₂ a b ha hb hab n
  have h1 := (isPosDiag_complex_iff (Q₁ n)).mp (h₁ n)
  have h2 := (isPosDiag_complex_iff (Q₂ n)).mp (h₂ n)
  refine (isPosDiag_complex_iff _).mpr ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul]
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · linarith [mul_pos ha_pos (h1.1 i).1, mul_nonneg hb (h2.1 i).1.le]
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using (h2.1 i).1
  · simp [(h1.1 i).2, (h2.1 i).2]
  · simp [h1.2 i j hij, h2.2 i j hij]

/-- Convexity of the joint capacity functional `Q_n ↦ uplinkJointCap h_UL P_UL sigmaZSq Q_n`
on positive-diagonal covariance tuples via `Matrix.convexOn_relativeLogReDet`. -/
theorem convexOn_uplinkJointCap (h_UL : Fin K → Fin N → Fin M → ℂ) {P_UL sigmaZSq : ℝ}
    (hP : 0 ≤ P_UL) (hσ : 0 ≤ sigmaZSq) :
    ConvexOn ℝ {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ | ∀ n, IsPosDiag (Q_n n)}
      (uplinkJointCap h_UL P_UL sigmaZSq) := by
  refine ⟨convex_isPosDiag_tuple, fun Q₁ h₁ Q₂ h₂ a b ha hb hab ↦ ?_⟩
  have hc : ∀ n, IsPosDiag ((a • Q₁ + b • Q₂) n) := convex_isPosDiag_tuple h₁ h₂ ha hb hab
  rw [uplinkJointCap_eq_relativeLogReDet h_UL hP hσ h₁,
    uplinkJointCap_eq_relativeLogReDet h_UL hP hσ h₂,
    uplinkJointCap_eq_relativeLogReDet h_UL hP hσ hc, blockDiagonal_convex_comb]
  exact Matrix.relativeLogReDet_convex_combination_le
    (uplinkSignalPlusNoiseMat_posSemidef h_UL hP hσ) (IsPosDiag.blockDiagonal h₁).posDef
    (IsPosDiag.blockDiagonal h₂).posDef ha hb hab

/-- Strict convexity of `uplinkJointCap` on positive-diagonal covariance tuples when `0 < sigmaZSq`
via `Matrix.strictConvexOn_relativeLogReDet`. -/
theorem strictConvexOn_uplinkJointCap (h_UL : Fin K → Fin N → Fin M → ℂ) {P_UL sigmaZSq : ℝ}
    (hP : 0 ≤ P_UL) (hσ : 0 < sigmaZSq) :
    StrictConvexOn ℝ {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ | ∀ n, IsPosDiag (Q_n n)}
      (uplinkJointCap h_UL P_UL sigmaZSq) := by
  refine ⟨convex_isPosDiag_tuple, fun Q₁ h₁ Q₂ h₂ hne a b ha hb hab ↦ ?_⟩
  have hc : ∀ n, IsPosDiag ((a • Q₁ + b • Q₂) n) :=
    convex_isPosDiag_tuple h₁ h₂ ha.le hb.le hab
  rw [uplinkJointCap_eq_relativeLogReDet h_UL hP hσ.le h₁,
    uplinkJointCap_eq_relativeLogReDet h_UL hP hσ.le h₂,
    uplinkJointCap_eq_relativeLogReDet h_UL hP hσ.le hc, blockDiagonal_convex_comb]
  exact Matrix.relativeLogReDet_convex_combination_lt
    (uplinkSignalPlusNoiseMat_posDef h_UL hP hσ) (IsPosDiag.blockDiagonal h₁).posDef
    (IsPosDiag.blockDiagonal h₂).posDef (blockDiagonal_injective.ne hne) ha hb hab

/-- Convexity of the feasible set `uplinkProb7Feasible` in Subproblem `(38)`
(`cran4vfl.tex:798–802`). -/
theorem convex_uplinkProb7Feasible (h_UL : Fin K → Fin N → Fin M → ℂ) {P_UL sigmaZSq C : ℝ}
    (hP : 0 ≤ P_UL) (hσ : 0 ≤ sigmaZSq) :
    Convex ℝ (uplinkProb7Feasible h_UL P_UL sigmaZSq C) := by
  simpa [uplinkProb7Feasible_def] using (convexOn_uplinkJointCap h_UL hP hσ).convex_le C

end Problem7

/-! ### Algorithm 2 Convergence and Joint Non-Vacuity Witness -/

section Algorithm2

variable {K M N : ℕ}

/-- **Algorithm 2 inner-loop convergence (`cran4vfl.tex:807`)**: any SCA trajectory in
`uplinkRealEllipsoidLe Q_tilde.realify` satisfying surrogate descent has antitone objective bounded
below and converges to its infimum. -/
theorem innerLoop_antitone_and_tendsto [NeZero K]
    {Q_tilde : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hQ : Q_tilde.PosDef) (h_UL : Fin K → Fin N → Fin M → ℂ)
    {m_seq : ℕ → (Fin M × Fin N) ⊕ (Fin M × Fin N) → ℝ}
    (hm_mem : ∀ l, m_seq l ∈ uplinkRealEllipsoidLe Q_tilde.realify)
    (hm_step : ∀ l,
      scaSurrogate (fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))) (m_seq l) (m_seq (l + 1)) ≤
        scaSurrogate (fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))) (m_seq l) (m_seq l)) :
    let H_tilde := fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))
    Antitone (fun l ↦ uplinkRealQuadMax H_tilde (m_seq l)) ∧
      (∀ l, -(star (stackVec (h_UL 0)) ⬝ᵥ Q_tilde⁻¹ *ᵥ stackVec (h_UL 0)).re ≤
        uplinkRealQuadMax H_tilde (m_seq l)) ∧
      Filter.Tendsto (fun l ↦ uplinkRealQuadMax H_tilde (m_seq l)) Filter.atTop
        (nhds (⨅ l, uplinkRealQuadMax H_tilde (m_seq l))) := by
  intro H_tilde
  have hanti : Antitone (fun l ↦ uplinkRealQuadMax H_tilde (m_seq l)) :=
    antitone_nat_of_succ_le fun l ↦
      uplinkRealQuadMax_le_of_scaStep (fun k ↦ uplinkRealChannelMat_isSymm _)
        (fun k ↦ neg_uplinkRealChannelMat_posSemidef _) (hm_step l)
  have hlow : ∀ l, -(star (stackVec (h_UL 0)) ⬝ᵥ Q_tilde⁻¹ *ᵥ stackVec (h_UL 0)).re ≤
      uplinkRealQuadMax H_tilde (m_seq l) := fun l ↦ by
    let m_c := (realifyVecEquiv (Fin M × Fin N)).symm (m_seq l)
    have hm_eq : realifyVec m_c = m_seq l := by
      rw [← realifyVecEquiv_apply]
      exact (realifyVecEquiv (Fin M × Fin N)).apply_symm_apply _
    rw [← hm_eq, uplinkRealQuadMax_realifyVec]
    exact cs_bound_uplinkNegGainMax hQ (fun k ↦ stackVec (h_UL k))
      ((realifyVec_mem_uplinkRealEllipsoidLe_iff Q_tilde m_c).mp (hm_eq ▸ hm_mem l))
  have hbdd : BddBelow (Set.range fun l ↦ uplinkRealQuadMax H_tilde (m_seq l)) :=
    ⟨-(star (stackVec (h_UL 0)) ⬝ᵥ Q_tilde⁻¹ *ᵥ stackVec (h_UL 0)).re,
      by rintro _ ⟨l, rfl⟩; exact hlow l⟩
  exact ⟨hanti, hlow, tendsto_atTop_ciInf hanti hbdd⟩

/-- Outer covariance update step: improving `uplinkProb7Obj` at fixed `m` preserves `m`-inner
products and monotonically decreases `uplinkOptProb1Obj` (`cran4vfl.tex:831`). -/
theorem uplinkOptProb1Obj_le_of_solveProb7 [NeZero K] {P_UL sigmaZSq : ℝ} (hP : 0 ≤ P_UL)
    (h_UL : Fin K → Fin N → Fin M → ℂ) (m : Fin M × Fin N → ℂ)
    {Q_UL Q_UL' : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hstep : uplinkProb7Obj sigmaZSq m Q_UL' ≤ uplinkProb7Obj sigmaZSq m Q_UL) :
    uplinkOptProb1Obj P_UL sigmaZSq h_UL m Q_UL' ≤
      uplinkOptProb1Obj P_UL sigmaZSq h_UL m Q_UL := by
  rw [uplinkOptProb1Obj_def, uplinkOptProb1Obj_def, uplinkNoiseVar_def, uplinkNoiseVar_def]
  rw [uplinkProb7Obj_def, uplinkProb7Obj_def] at hstep
  have hη : 0 ≤ (2 * zfPowerControlFactor P_UL m (fun k ↦ stackVec (h_UL k)))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg zero_le_two (zfPowerControlFactor_nonneg hP m _))
  exact mul_le_mul_of_nonneg_left hstep hη

/-- Outer beamforming update step: running any finite number `L_steps` of inner SCA steps starting
from the `Q̃`-normalized vector `m_norm` maintains nonzero channel gains, stays inside the
ellipsoid, and monotonically decreases `uplinkOptProb1Obj` (`cran4vfl.tex:825–830`). -/
theorem uplinkOptProb1Obj_le_of_normalizedInner [NeZero K] {P_UL sigmaZSq : ℝ} (hP : 0 < P_UL)
    (hσ : 0 ≤ sigmaZSq) (h_UL : Fin K → Fin N → Fin M → ℂ)
    {Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hQ : Q_UL.PosDef)
    {m : Fin M × Fin N → ℂ} (hm : ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0)
    {m_seq : ℕ → (Fin M × Fin N) ⊕ (Fin M × Fin N) → ℝ}
    (hm0 : m_seq 0 = realifyVec (normalizeToEllipsoid (uplinkEffNoiseCov sigmaZSq Q_UL) m))
    (hm_mem : ∀ l, m_seq l ∈ uplinkRealEllipsoidLe (uplinkEffNoiseCov sigmaZSq Q_UL).realify)
    (hm_step : ∀ l,
      scaSurrogate (fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))) (m_seq l) (m_seq (l + 1)) ≤
        scaSurrogate (fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))) (m_seq l) (m_seq l))
    (L_steps : ℕ) :
    let Q_tilde := uplinkEffNoiseCov sigmaZSq Q_UL
    let m' := (realifyVecEquiv (Fin M × Fin N)).symm (m_seq L_steps)
    (∀ k, star m' ⬝ᵥ stackVec (h_UL k) ≠ 0) ∧
      (star m' ⬝ᵥ Q_tilde *ᵥ m').re ≤ 1 ∧
      uplinkOptProb1Obj P_UL sigmaZSq h_UL m' Q_UL ≤
        uplinkOptProb1Obj P_UL sigmaZSq h_UL m Q_UL := by
  intro Q_tilde m'
  have hQ_pd : Q_tilde.PosDef := uplinkEffNoiseCov_posDef_of_posDef hσ hQ
  have hL_le := (innerLoop_antitone_and_tendsto hQ_pd h_UL hm_mem hm_step).1 (Nat.zero_le L_steps)
  have hm'_eq : realifyVec m' = m_seq L_steps := by
    rw [← realifyVecEquiv_apply]
    exact (realifyVecEquiv _).apply_symm_apply _
  have hm0_neg :
      uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) (normalizeToEllipsoid Q_tilde m) < 0 :=
    (uplinkNegGainMax_lt_zero_iff _ _).mpr (normalizeToEllipsoid_dotProduct_ne_zero hQ_pd hm)
  have hm'_neg : uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) m' < 0 := by
    rw [← uplinkRealQuadMax_realifyVec, hm'_eq]
    have h0_eq : uplinkRealQuadMax (fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))) (m_seq 0) =
        uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) (normalizeToEllipsoid Q_tilde m) := by
      rw [hm0, uplinkRealQuadMax_realifyVec]
    exact lt_of_le_of_lt hL_le (by rw [← h0_eq] at hm0_neg; exact hm0_neg)
  have hm'_nz : ∀ k, star m' ⬝ᵥ stackVec (h_UL k) ≠ 0 :=
    (uplinkNegGainMax_lt_zero_iff _ m').mp hm'_neg
  have hm'_ell : (star m' ⬝ᵥ Q_tilde *ᵥ m').re ≤ 1 :=
    (mem_uplinkEllipsoidLe Q_tilde m').mp
      ((realifyVec_mem_uplinkRealEllipsoidLe_iff Q_tilde m').mp (hm'_eq ▸ hm_mem L_steps))
  refine ⟨hm'_nz, hm'_ell, ?_⟩
  rw [uplinkOptProb1Obj_eq_mul_uplinkRayleighMax hP hQ_pd.posSemidef h_UL hm'_nz,
    uplinkOptProb1Obj_eq_mul_uplinkRayleighMax hP hQ_pd.posSemidef h_UL hm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg zero_le_two hP.le))
  have hm'_ne : m' ≠ 0 := fun h0 ↦ by have := hm'_nz 0; simp [h0] at this
  rw [uplinkRayleighMax_eq_quad_mul_inv_neg Q_tilde _ (hQ_pd.re_dotProduct_pos hm'_ne).le hm'_nz,
    uplinkRayleighMax_eq_inv_neg_normalized hQ_pd (fun k ↦ stackVec (h_UL k)) hm]
  have hneg_le : -(uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) m')⁻¹ ≤
      -(uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) (normalizeToEllipsoid Q_tilde m))⁻¹ :=
    inv_neg_antitone_lt hm'_neg hm0_neg (by
      rw [← uplinkRealQuadMax_realifyVec, ← uplinkRealQuadMax_realifyVec, hm'_eq, ← hm0]
      exact hL_le)
  calc (star m' ⬝ᵥ Q_tilde *ᵥ m').re * -(uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) m')⁻¹
      ≤ 1 * -(uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) m')⁻¹ :=
          mul_le_mul_of_nonneg_right hm'_ell (neg_nonneg.mpr (inv_nonpos.mpr hm'_neg.le))
    _ ≤ -(uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) (normalizeToEllipsoid Q_tilde m))⁻¹ := by
          simpa only [one_mul] using hneg_le

/-- **Algorithm 2 outer-loop convergence (`cran4vfl.tex:808`)**: the sequence of objective values
of `\eqref{prob: uplink optimization1}` produced by alternating normalized SCA inner loops on `m`
and `(38)` covariance updates on `Q_n` is antitone, bounded below by `0`, and converges. -/
theorem outerLoop_antitone_and_tendsto [NeZero K] {P_UL sigmaZSq C : ℝ} (hP : 0 < P_UL)
    (hσ : 0 ≤ sigmaZSq) (h_UL : Fin K → Fin N → Fin M → ℂ)
    {m_seq : ℕ → Fin M × Fin N → ℂ} {Q_seq : ℕ → Fin N → Matrix (Fin M) (Fin M) ℂ}
    (hm_init : ∀ k, star (m_seq 0) ⬝ᵥ stackVec (h_UL k) ≠ 0)
    (hQ_feas : ∀ i, Q_seq i ∈ uplinkProb7Feasible h_UL P_UL sigmaZSq C)
    (h_outer : ∀ i, ∃ (L_i : ℕ) (m_in : ℕ → (Fin M × Fin N) ⊕ (Fin M × Fin N) → ℝ),
      let Q_tilde_i := uplinkEffNoiseCov sigmaZSq (Matrix.blockDiagonal (Q_seq i))
      m_in 0 = realifyVec (normalizeToEllipsoid Q_tilde_i (m_seq i)) ∧
      (∀ l, m_in l ∈ uplinkRealEllipsoidLe Q_tilde_i.realify) ∧
      (∀ l, scaSurrogate (fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))) (m_in l)
        (m_in (l + 1)) ≤
        scaSurrogate (fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))) (m_in l) (m_in l)) ∧
      m_seq (i + 1) = (realifyVecEquiv (Fin M × Fin N)).symm (m_in L_i) ∧
      uplinkProb7Obj sigmaZSq (m_seq (i + 1)) (Matrix.blockDiagonal (Q_seq (i + 1))) ≤
        uplinkProb7Obj sigmaZSq (m_seq (i + 1)) (Matrix.blockDiagonal (Q_seq i))) :
    (∀ i k, star (m_seq i) ⬝ᵥ stackVec (h_UL k) ≠ 0) ∧
      Antitone (fun i ↦ uplinkOptProb1Obj P_UL sigmaZSq h_UL (m_seq i)
        (Matrix.blockDiagonal (Q_seq i))) ∧
      (∀ i, 0 ≤ uplinkOptProb1Obj P_UL sigmaZSq h_UL (m_seq i)
        (Matrix.blockDiagonal (Q_seq i))) ∧
      Filter.Tendsto (fun i ↦ uplinkOptProb1Obj P_UL sigmaZSq h_UL (m_seq i)
        (Matrix.blockDiagonal (Q_seq i))) Filter.atTop
        (nhds (⨅ i, uplinkOptProb1Obj P_UL sigmaZSq h_UL (m_seq i)
          (Matrix.blockDiagonal (Q_seq i)))) := by
  have hm_all : ∀ i k, star (m_seq i) ⬝ᵥ stackVec (h_UL k) ≠ 0 := by
    intro i
    induction i with
    | zero => exact hm_init
    | succ i ih =>
      obtain ⟨L_i, m_in, hm0, hm_mem, hm_step, hm_eq, -⟩ := h_outer i
      have hres := uplinkOptProb1Obj_le_of_normalizedInner hP hσ h_UL
        (IsPosDiag.blockDiagonal (hQ_feas i).1).posDef ih hm0 hm_mem hm_step L_i
      rw [← hm_eq] at hres; exact hres.1
  have hanti : Antitone (fun i ↦ uplinkOptProb1Obj P_UL sigmaZSq h_UL (m_seq i)
      (Matrix.blockDiagonal (Q_seq i))) := by
    refine antitone_nat_of_succ_le fun i ↦ ?_
    obtain ⟨L_i, m_in, hm0, hm_mem, hm_step, hm_eq, hprob7⟩ := h_outer i
    have hres := uplinkOptProb1Obj_le_of_normalizedInner hP hσ h_UL
      (IsPosDiag.blockDiagonal (hQ_feas i).1).posDef (hm_all i) hm0 hm_mem hm_step L_i
    have h_m : uplinkOptProb1Obj P_UL sigmaZSq h_UL (m_seq (i + 1))
        (Matrix.blockDiagonal (Q_seq i)) ≤
        uplinkOptProb1Obj P_UL sigmaZSq h_UL (m_seq i) (Matrix.blockDiagonal (Q_seq i)) := by
      rw [hm_eq]; exact hres.2.2
    exact (uplinkOptProb1Obj_le_of_solveProb7 hP.le h_UL (m_seq (i + 1)) hprob7).trans h_m
  have hnn : ∀ i, 0 ≤ uplinkOptProb1Obj P_UL sigmaZSq h_UL (m_seq i)
      (Matrix.blockDiagonal (Q_seq i)) := fun i ↦
    uplinkOptProb1Obj_nonneg hP.le hσ h_UL (m_seq i)
      (IsPosDiag.blockDiagonal (hQ_feas i).1).posSemidef
  exact ⟨hm_all, hanti, hnn, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨i, rfl⟩; exact hnn i⟩⟩

end Algorithm2

/-! ### Joint Non-Vacuity Witness for Problems (31)–(38) and Algorithm 2 -/

section Witness

/-- **Joint Non-Vacuity Witness**: concrete `K = 2, N = 2, M = 1` instance with genuine complex
channels (`±I`), positive `P_UL = 1`, `σ_z^2 = 1`, `C = 6`, strict feasibility under both
`uplinkPerServerMaxCapSum` and `uplinkJointCap`, `0 < uplinkOptProb1Obj`, strict improvement under
covariance update, and simultaneous optimality in `(32)`, `(33)`, `(34)`, `(36)`, and `(37)`. -/
theorem exists_joint_uplink_optimization_witness :
    ∃ (h_UL : Fin 2 → Fin 2 → Fin 1 → ℂ) (P_UL sigmaZSq C : ℝ)
      (Q_n Q_n' : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) (m₀ : Fin 1 × Fin 2 → ℂ),
      let Q_UL := Matrix.blockDiagonal Q_n
      let Q_tilde := uplinkEffNoiseCov sigmaZSq Q_UL
      let m_norm := normalizeToEllipsoid Q_tilde m₀
      let H_tilde := fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))
      0 < P_UL ∧ 0 < sigmaZSq ∧ 0 < C ∧
      (h_UL 0 1 0).im ≠ 0 ∧ (h_UL 1 1 0).im ≠ 0 ∧
      uplinkPerServerMaxCapSum h_UL P_UL sigmaZSq Q_n < C ∧
      Q_n ∈ uplinkProb7Feasible h_UL P_UL sigmaZSq C ∧
      Q_n' ∈ uplinkProb7Feasible h_UL P_UL sigmaZSq C ∧
      0 < uplinkOptProb1Obj P_UL sigmaZSq h_UL m₀ Q_UL ∧
      uplinkOptProb1Obj P_UL sigmaZSq h_UL m₀ (Matrix.blockDiagonal Q_n') <
        uplinkOptProb1Obj P_UL sigmaZSq h_UL m₀ Q_UL ∧
      m_norm ∈ uplinkEllipsoidEq Q_tilde ∧
      (∀ k, star m_norm ⬝ᵥ stackVec (h_UL k) ≠ 0) ∧
      IsMinOn (uplinkNegGainMax fun k ↦ stackVec (h_UL k)) (uplinkEllipsoidLe Q_tilde) m_norm ∧
      IsMinOn (uplinkNegGainMax fun k ↦ stackVec (h_UL k)) (uplinkEllipsoidEq Q_tilde) m_norm ∧
      IsMinOn (uplinkRayleighMax Q_tilde fun k ↦ stackVec (h_UL k))
        {m | ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0} m_norm ∧
      IsMinOn (scaSurrogate H_tilde (realifyVec m_norm))
        (uplinkRealEllipsoidLe Q_tilde.realify) (realifyVec m_norm) := by
  let h_UL : Fin 2 → Fin 2 → Fin 1 → ℂ := fun k n _ ↦
    match k, n with
    | 0, 0 => 1 | 0, 1 => Complex.I | 1, 0 => 1 | 1, 1 => -Complex.I
  let Q_n : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let Q_n' : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ (1 / 2 : ℂ) • 1
  let m₀ : Fin 1 × Fin 2 → ℂ := fun _ ↦ 1
  let Q_UL := Matrix.blockDiagonal Q_n
  let Q_tilde := uplinkEffNoiseCov 1 Q_UL
  let m_norm := normalizeToEllipsoid Q_tilde m₀
  let H_tilde := fun k ↦ uplinkRealChannelMat (stackVec (h_UL k))
  have hQ_pd : ∀ n, IsPosDiag (Q_n n) := fun _ ↦
    (isPosDiag_complex_iff 1).mpr ⟨fun _ ↦ by simp,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hQ'_pd : ∀ n, IsPosDiag (Q_n' n) := fun _ ↦
    (isPosDiag_complex_iff _).mpr ⟨fun _ ↦ by simp [Q_n'],
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hQ_UL_eq : Q_UL = 1 := by
    ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
    fin_cases m₁; fin_cases m₂; fin_cases n₁ <;> fin_cases n₂ <;>
      simp [Q_UL, Q_n, Matrix.blockDiagonal_apply]
  have hQ_tilde_eq : Q_tilde = (2 : ℂ) • 1 := by
    rw [show Q_tilde = uplinkEffNoiseCov 1 Q_UL from rfl, uplinkEffNoiseCov_def, hQ_UL_eq,
      Complex.ofReal_one, one_smul,
      ← two_smul ℂ (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ)]
  have hQ_tilde_pd : Q_tilde.PosDef :=
    uplinkEffNoiseCov_posDef_of_sigmaZSq_pos zero_lt_one (IsPosDiag.blockDiagonal hQ_pd).posSemidef
  have hm₀_ne : m₀ ≠ 0 := fun h ↦ by have := congrFun h (0, 0); simp [m₀] at this
  have h_quad_eq : ∀ m : Fin 1 × Fin 2 → ℂ,
      (star m ⬝ᵥ Q_tilde *ᵥ m).re = 2 * (‖m (0, 0)‖ ^ 2 + ‖m (0, 1)‖ ^ 2) := fun m ↦ by
    rw [hQ_tilde_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    unfold dotProduct
    rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Pi.star_apply, Pi.star_apply,
      Complex.star_def, Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_add, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  have hm₀_quad : (star m₀ ⬝ᵥ Q_tilde *ᵥ m₀).re = 4 := by rw [h_quad_eq]; simp [m₀]; norm_num
  have hm_norm_eq : m_norm = (1 / 2 : ℝ) • m₀ := by
    rw [show m_norm = normalizeToEllipsoid Q_tilde m₀ from rfl, normalizeToEllipsoid_def, hm₀_quad,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hm_norm_ell : m_norm ∈ uplinkEllipsoidEq Q_tilde :=
    normalizeToEllipsoid_mem hQ_tilde_pd hm₀_ne
  have hm_norm_nz : ∀ k, star m_norm ⬝ᵥ stackVec (h_UL k) ≠ 0 := by
    intro k h
    have hre := congrArg Complex.re h
    fin_cases k <;> simp [hm_norm_eq, m₀, h_UL, Complex.real_smul, dotProduct,
      Fintype.sum_prod_type] at hre
  have hm_norm_neg : uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) m_norm = -(1 / 2) := by
    rw [uplinkNegGainMax_apply, fin_two_sup']
    have h0 : ‖star m_norm ⬝ᵥ stackVec (h_UL 0)‖ ^ 2 = 1 / 2 := by
      have hdot : star m_norm ⬝ᵥ stackVec (h_UL 0) =
          ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        simp [hm_norm_eq, m₀, h_UL, Complex.real_smul, dotProduct, Fintype.sum_prod_type]
      rw [hdot, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; norm_num
    have h1 : ‖star m_norm ⬝ᵥ stackVec (h_UL 1)‖ ^ 2 = 1 / 2 := by
      have hdot : star m_norm ⬝ᵥ stackVec (h_UL 1) =
          ((1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        simp [hm_norm_eq, m₀, h_UL, Complex.real_smul, dotProduct, Fintype.sum_prod_type]; ring
      rw [hdot, ← Complex.normSq_eq_norm_sq, sub_eq_add_neg, neg_mul_eq_neg_mul,
        ← Complex.ofReal_neg, Complex.normSq_add_mul_I]; norm_num
    rw [h0, h1, max_self]
  have hsum_gains : ∀ m : Fin 1 × Fin 2 → ℂ,
      ‖star m ⬝ᵥ stackVec (h_UL 0)‖ ^ 2 + ‖star m ⬝ᵥ stackVec (h_UL 1)‖ ^ 2 =
        2 * (‖m (0, 0)‖ ^ 2 + ‖m (0, 1)‖ ^ 2) := fun m ↦ by
    have hd0 : star m ⬝ᵥ stackVec (h_UL 0) = star (m (0, 0)) + star (m (0, 1)) * Complex.I := by
      simp [h_UL, dotProduct, Fintype.sum_prod_type]
    have hd1 : star m ⬝ᵥ stackVec (h_UL 1) = star (m (0, 0)) - star (m (0, 1)) * Complex.I := by
      simp [h_UL, dotProduct, Fintype.sum_prod_type, sub_eq_add_neg]
    rw [hd0, hd1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, Complex.normSq_sub]
    simp only [Complex.normSq_mul, Complex.normSq_I, mul_one]
    simp only [Complex.normSq_eq_norm_sq, norm_star]; ring
  have hm_norm_min_le :
      IsMinOn (uplinkNegGainMax fun k ↦ stackVec (h_UL k)) (uplinkEllipsoidLe Q_tilde) m_norm := by
    intro m hm
    rw [mem_uplinkEllipsoidLe, h_quad_eq] at hm
    have hsg := hsum_gains m
    have hm_ge : -(1 / 2 : ℝ) ≤ uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) m := by
      rw [uplinkNegGainMax_apply, fin_two_sup']
      linarith [le_max_left (-‖star m ⬝ᵥ stackVec (h_UL 0)‖ ^ 2)
          (-‖star m ⬝ᵥ stackVec (h_UL 1)‖ ^ 2),
        le_max_right (-‖star m ⬝ᵥ stackVec (h_UL 0)‖ ^ 2)
          (-‖star m ⬝ᵥ stackVec (h_UL 1)‖ ^ 2)]
    change uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) m_norm ≤
      uplinkNegGainMax (fun k ↦ stackVec (h_UL k)) m; linarith
  have hm_norm_min_eq :
      IsMinOn (uplinkNegGainMax fun k ↦ stackVec (h_UL k)) (uplinkEllipsoidEq Q_tilde) m_norm :=
    fun m hm ↦ hm_norm_min_le ((mem_uplinkEllipsoidLe Q_tilde m).mpr
      (le_of_eq ((mem_uplinkEllipsoidEq Q_tilde m).mp hm)))
  have hm_norm_min_ray : IsMinOn (uplinkRayleighMax Q_tilde fun k ↦ stackVec (h_UL k))
      {m | ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0} m_norm :=
    ((isMinOn_uplinkRayleighMax_iff_unitEllipsoid hQ_tilde_pd (fun k ↦ stackVec (h_UL k))
      ⟨m_norm, hm_norm_nz⟩ hm_norm_ell).mp hm_norm_min_eq).2
  have hsum_H : H_tilde 0 + H_tilde 1 = -((2 : ℝ) • 1) := by
    have hc : vecMulVec (stackVec (h_UL 0)) (star (stackVec (h_UL 0))) +
        vecMulVec (stackVec (h_UL 1)) (star (stackVec (h_UL 1))) = (2 : ℂ) • 1 := by
      ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
      fin_cases m₁; fin_cases m₂; fin_cases n₁ <;> fin_cases n₂ <;>
        simp [h_UL, Matrix.vecMulVec_apply] <;> norm_num
    simp only [H_tilde, uplinkRealChannelMat_def, ← neg_add, ← Matrix.realify_add, hc]
    rw [show (2 : ℂ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) =
        ((2 : ℝ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ)) from rfl,
      Matrix.realify_smul, Matrix.realify_one]
  have hm_norm_sca : IsMinOn (scaSurrogate H_tilde (realifyVec m_norm))
      (uplinkRealEllipsoidLe Q_tilde.realify) (realifyVec m_norm) := by
    intro m_r hm_r
    let m_c := (realifyVecEquiv (Fin 1 × Fin 2)).symm m_r
    have hm_eq : realifyVec m_c = m_r := by
      rw [← realifyVecEquiv_apply]
      exact (realifyVecEquiv _).apply_symm_apply m_r
    have hq_real : ∀ x : (Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2) → ℝ,
        x ⬝ᵥ Q_tilde.realify *ᵥ x = 2 * (x ⬝ᵥ x) := fun x ↦ by
      rw [hQ_tilde_eq, show (2 : ℂ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) =
          (2 : ℝ) • 1 from rfl, Matrix.realify_smul, Matrix.realify_one,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hnorm_mr : m_r ⬝ᵥ m_r ≤ 1 / 2 := by
      have hm_ell := (realifyVec_mem_uplinkRealEllipsoidLe_iff Q_tilde m_c).mp (hm_eq ▸ hm_r)
      rw [mem_uplinkEllipsoidLe] at hm_ell
      have hq := hq_real m_r
      rw [← hm_eq, dotProduct_realifyVec_mulVec] at hq
      rw [hm_eq] at hq
      linarith
    have hnorm_m0 : realifyVec m_norm ⬝ᵥ realifyVec m_norm = 1 / 2 := by
      have hq := hq_real (realifyVec m_norm)
      rw [dotProduct_realifyVec_mulVec, (mem_uplinkEllipsoidEq Q_tilde m_norm).mp hm_norm_ell] at hq
      linarith
    have hdot_le : realifyVec m_norm ⬝ᵥ m_r ≤ 1 / 2 := by
      have hsq : 0 ≤ (realifyVec m_norm - m_r) ⬝ᵥ (realifyVec m_norm - m_r) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_comm m_r (realifyVec m_norm)] at hsq
      linarith
    have hsum_sur : scaSurrogateTerm (H_tilde 0) (realifyVec m_norm) m_r +
        scaSurrogateTerm (H_tilde 1) (realifyVec m_norm) m_r =
        -4 * (realifyVec m_norm ⬝ᵥ m_r) + 2 * (realifyVec m_norm ⬝ᵥ realifyVec m_norm) := by
      simp only [scaSurrogateTerm_apply]
      have ha : (H_tilde 0 *ᵥ realifyVec m_norm) ⬝ᵥ m_r + (H_tilde 1 *ᵥ realifyVec m_norm) ⬝ᵥ m_r =
          -((2 : ℝ) * (realifyVec m_norm ⬝ᵥ m_r)) := by
        rw [← add_dotProduct, ← Matrix.add_mulVec, hsum_H, Matrix.neg_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, neg_dotProduct, smul_dotProduct, smul_eq_mul]
      have hb : realifyVec m_norm ⬝ᵥ H_tilde 0 *ᵥ realifyVec m_norm +
          realifyVec m_norm ⬝ᵥ H_tilde 1 *ᵥ realifyVec m_norm =
          -((2 : ℝ) * (realifyVec m_norm ⬝ᵥ realifyVec m_norm)) := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, hsum_H, Matrix.neg_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul]
      linarith
    have hself : scaSurrogate H_tilde (realifyVec m_norm) (realifyVec m_norm) = -(1 / 2) := by
      rw [scaSurrogate_self, uplinkRealQuadMax_realifyVec, hm_norm_neg]
    change scaSurrogate H_tilde (realifyVec m_norm) (realifyVec m_norm) ≤
      scaSurrogate H_tilde (realifyVec m_norm) m_r
    rw [hself, scaSurrogate_def]; dsimp only; rw [fin_two_sup']
    linarith [le_max_left (scaSurrogateTerm (H_tilde 0) (realifyVec m_norm) m_r)
        (scaSurrogateTerm (H_tilde 1) (realifyVec m_norm) m_r),
      le_max_right (scaSurrogateTerm (H_tilde 0) (realifyVec m_norm) m_r)
        (scaSurrogateTerm (H_tilde 1) (realifyVec m_norm) m_r)]
  have hexp6 : (64 : ℝ) < Real.exp 6 := by
    have hpow : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
  have hcap_max : uplinkPerServerMaxCapSum h_UL 1 1 Q_n < 6 := by
    have hsum : uplinkPerServerMaxCapSum h_UL 1 1 Q_n = Real.log 16 := by
      rw [uplinkPerServerMaxCapSum_def, Fin.sum_univ_two]
      have hn (n : Fin 2) : ((((1 : ℝ) : ℂ) • ∑ k : Fin 2, vecMulVec (h_UL k n)
          (star (h_UL k n))) + ((1 : ℝ) : ℂ) • 1 + Q_n n).det.re / (Q_n n).det.re = 4 := by
        fin_cases n <;> simp [h_UL, Q_n, Matrix.det_unique, Matrix.vecMulVec_apply] <;> norm_num
      simp only [hn]; rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [hsum, Real.log_lt_iff_lt_exp (by norm_num)]; linarith
  have hcap_q : uplinkJointCap h_UL 1 1 Q_n ≤ 6 :=
    (uplinkJointCap_le_perServerMaxCapSum h_UL zero_le_one zero_le_one hQ_pd).trans hcap_max.le
  have hcap_q' : uplinkJointCap h_UL 1 1 Q_n' ≤ 6 := by
    have hmat : (((1 : ℝ) : ℂ) • ∑ k : Fin 2, vecMulVec (stackVec (h_UL k))
        (star (stackVec (h_UL k)))) + ((1 : ℝ) : ℂ) • 1 + Matrix.blockDiagonal Q_n' =
        (7 / 2 : ℂ) • 1 := by
      ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
      fin_cases m₁; fin_cases m₂; fin_cases n₁ <;> fin_cases n₂ <;>
        simp [h_UL, Q_n', Matrix.blockDiagonal_apply, Matrix.vecMulVec_apply] <;> norm_num
    have hq' : Matrix.blockDiagonal Q_n' = (1 / 2 : ℂ) • 1 := by
      ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
      fin_cases m₁; fin_cases m₂; fin_cases n₁ <;> fin_cases n₂ <;>
        simp [Q_n', Matrix.blockDiagonal_apply]
    have hj : uplinkJointCap h_UL 1 1 Q_n' = Real.log 49 := by
      rw [uplinkJointCap_def, hmat, hq', Matrix.det_smul, Matrix.det_smul, Matrix.det_one,
        Fintype.card_prod, Fintype.card_fin]
      norm_num
    rw [hj, Real.log_le_iff_le_exp (by norm_num)]
    exact le_of_lt (lt_trans (by norm_num) hexp6)
  have hη : zfPowerControlFactor 1 m₀ (fun k ↦ stackVec (h_UL k)) = 2 := by
    rw [zfPowerControlFactor_apply, fin_two_inf']
    have h0 : ‖star m₀ ⬝ᵥ stackVec (h_UL 0)‖ ^ 2 = 2 := by
      have hd : star m₀ ⬝ᵥ stackVec (h_UL 0) = 1 + Complex.I := by
        simp [m₀, h_UL, dotProduct, Fintype.sum_prod_type]
      rw [hd, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one, Complex.normSq_I]
      simp; norm_num
    have h1 : ‖star m₀ ⬝ᵥ stackVec (h_UL 1)‖ ^ 2 = 2 := by
      have hd : star m₀ ⬝ᵥ stackVec (h_UL 1) = 1 - Complex.I := by
        simp [m₀, h_UL, dotProduct, Fintype.sum_prod_type, sub_eq_add_neg]
      rw [hd, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_I]
      simp; norm_num
    rw [h0, h1, min_self, one_mul]
  have hobj : uplinkOptProb1Obj 1 1 h_UL m₀ Q_UL = 1 := by
    rw [uplinkOptProb1Obj_def, uplinkNoiseVar_def, hη, ← uplinkEffNoiseCov_def, hm₀_quad]; norm_num
  have hobj' : uplinkOptProb1Obj 1 1 h_UL m₀ (Matrix.blockDiagonal Q_n') = 3 / 4 := by
    have hq' : (1 : ℂ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) +
        Matrix.blockDiagonal Q_n' = (3 / 2 : ℂ) • 1 := by
      ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
      fin_cases m₁; fin_cases m₂; fin_cases n₁ <;> fin_cases n₂ <;>
        simp [Q_n', Matrix.blockDiagonal_apply] <;> norm_num
    rw [uplinkOptProb1Obj_def, uplinkNoiseVar_def, hη, Complex.ofReal_one, hq',
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hm0_dot : (star m₀ ⬝ᵥ m₀) = 2 := by simp [m₀, dotProduct]
    rw [hm0_dot]; norm_num
  refine ⟨h_UL, 1, 1, 6, Q_n, Q_n', m₀, zero_lt_one, zero_lt_one, by norm_num,
    by simp [h_UL], by simp [h_UL], hcap_max, ⟨hQ_pd, hcap_q⟩, ⟨hQ'_pd, hcap_q'⟩,
    by rw [hobj]; norm_num, by rw [hobj, hobj']; norm_num, hm_norm_ell, hm_norm_nz,
    hm_norm_min_le, hm_norm_min_eq, hm_norm_min_ray, hm_norm_sca⟩

end Witness

end Papers.arxiv_2305_06279
