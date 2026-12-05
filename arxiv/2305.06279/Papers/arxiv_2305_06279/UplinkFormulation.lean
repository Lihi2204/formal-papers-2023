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

public import Papers.arxiv_2305_06279.Convergence
public import Papers.arxiv_2305_06279.ZeroForcing
public import TauCeti.Analysis.Matrix.Realify

/-!
# Problem Formulation, Decomposition, and Uplink Reformulations

Formalizes Section IV.A (`\eqref{prob: original problem1}`, `\eqref{prob: uplink optimization}`,
`\eqref{prob: downlink optimization}`) and the reformulations of Section IV.B.1
(`\eqref{prob: uplink optimization1}`–`\eqref{prob: uplink optimization5}`) of Yuanming Shi,
Shuhao Xia, Yong Zhou, Yijie Mao, Chunxiao Jiang, and Meixia Tao, *Vertical Federated Learning
over Cloud-RAN: Convergence Analysis and System Optimization*, `arXiv:2305.06279v1`
(`cran4vfl.tex:649–775`), under standard Lean axioms.

## Main declarations

- **Section IV.A formulation and parallel decomposition**: `jointOptGapObj`, `uplinkOptObj`,
  `downlinkOptObj`, `jointOptGapObj_eq_sum_add`, `isMinOn_jointOptGapObj_of_parallel`,
  `isMinOn_jointOptGapObj_iff_parallel`, `uplinkOptObj_eq_mul`, `isMinOn_uplinkOptObj_iff`,
  `uplinkJointCap_le_C_of_perServerMaxCapSum`, `uplinkJointCap_le_C_of_perServerCapSum_eq`.
- **Problems `(31)–(36)`**: `uplinkEffNoiseCov`, `uplinkOptProb1Obj`, `uplinkRayleighMax`,
  `uplinkNegGainMax`, `uplinkEllipsoidEq`, `uplinkEllipsoidLe`, `normalizeToEllipsoid`,
  `normalizeToEllipsoid_dotProduct_ne_zero`, `cs_bound_uplinkNegGainMax`,
  `uplinkRayleighMax_eq_quad_mul_inv_neg`, `uplinkOptProb1Obj_eq_mul_uplinkRayleighMax`,
  `uplinkRayleighMax_eq_inv_neg_uplinkNegGainMax`, `isMinOn_uplinkRayleighMax_iff_unitEllipsoid`,
  `sInf_uplinkRayleighMax_eq`, `sInf_uplinkNegGainMax_ellipsoidLe_eq`,
  `eq_one_of_isMinOn_uplinkNegGainMax`, `realifyVec`, `realifyVecEquiv`, `uplinkRealChannelMat`,
  `dotProduct_realify_neg_vecMulVec`, `uplinkRealQuadMax`, `uplinkRealEllipsoidLe`,
  `isMinOn_uplinkNegGainMax_iff_real`.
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

private theorem le_inv_neg_of_inv_neg_le {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (h : b ≤ -a⁻¹) : -b⁻¹ ≤ a := by
  have h' : b ≤ (-a)⁻¹ := by simpa only [inv_neg] using h
  have h1 := (inv_le_inv₀ (inv_pos.mpr (neg_pos.mpr ha)) hb).mpr h'
  rw [inv_inv] at h1; linarith

private theorem inv_neg_le_of_le_inv_neg {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (h : -b⁻¹ ≤ a) : b ≤ -a⁻¹ := by
  have h1 := (inv_le_inv₀ (inv_pos.mpr hb) (neg_pos.mpr ha)).mpr (by linarith)
  rw [inv_inv, inv_neg] at h1; exact h1

private theorem cs_posDef_norm_dotProduct_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (v g : ι → ℂ) :
    ‖star v ⬝ᵥ g‖ ^ 2 ≤ (star v ⬝ᵥ A *ᵥ v).re * (star g ⬝ᵥ A⁻¹ *ᵥ g).re := by
  let a : ℂ := star v ⬝ᵥ g
  let c : ℝ := (star g ⬝ᵥ A⁻¹ *ᵥ g).re
  let d : ℝ := (star v ⬝ᵥ A *ᵥ v).re
  have hc : 0 ≤ c := (Complex.nonneg_iff.mp (hA.inv.posSemidef.dotProduct_mulVec_nonneg g)).1
  have hd : 0 ≤ d := (Complex.nonneg_iff.mp (hA.posSemidef.dotProduct_mulVec_nonneg v)).1
  have hquad (t : ℝ) : 0 ≤ d - 2 * t * ‖a‖ ^ 2 + t ^ 2 * ‖a‖ ^ 2 * c := by
    let z : ℂ := (t : ℂ) * star a
    let w : ι → ℂ := z • (A⁻¹ *ᵥ g)
    have hnn : 0 ≤ (star (v - w) ⬝ᵥ A *ᵥ (v - w)).re :=
      (Complex.nonneg_iff.mp (hA.posSemidef.dotProduct_mulVec_nonneg (v - w))).1
    have hAw : A *ᵥ w = z • g := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
    have hvAw : star v ⬝ᵥ A *ᵥ w = z * a := by rw [hAw, dotProduct_smul, smul_eq_mul]
    have hwAv : star w ⬝ᵥ A *ᵥ v = star (z * a) := by
      have hcomm := hA.isHermitian.star_dotProduct_mulVec_comm v w
      rw [hvAw] at hcomm; exact hcomm.symm
    have hna : z * a = ((t * ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [show z = (t : ℂ) * star a from rfl, mul_assoc, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_mul]
    have hstar : star z * z = ((t ^ 2 * ‖a‖ ^ 2 : ℝ) : ℂ) := by
      calc star z * z = ((t : ℂ) * a) * ((t : ℂ) * star a) := by
              simp [z, Complex.conj_ofReal]
        _ = ((t ^ 2 : ℝ) : ℂ) * (a * star a) := by push_cast; ring
        _ = ((t ^ 2 * ‖a‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm a, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
                ← Complex.ofReal_mul]
    have hwAw : star w ⬝ᵥ A *ᵥ w = (star z * z) * (star g ⬝ᵥ A⁻¹ *ᵥ g) := by
      calc star w ⬝ᵥ A *ᵥ w = star (z • (A⁻¹ *ᵥ g)) ⬝ᵥ (z • g) := by rw [hAw]
        _ = (star z * z) * (star (A⁻¹ *ᵥ g) ⬝ᵥ g) := by
              rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        _ = (star z * z) * (star g ⬝ᵥ A⁻¹ *ᵥ g) := by
              congr 1; rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hA.inv.isHermitian.eq]
    have hexp : star (v - w) ⬝ᵥ A *ᵥ (v - w) =
        star v ⬝ᵥ A *ᵥ v - star v ⬝ᵥ A *ᵥ w - star w ⬝ᵥ A *ᵥ v + star w ⬝ᵥ A *ᵥ w := by
      rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
    rw [hexp, hvAw, hwAv, hwAw, hna, hstar] at hnn
    simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re,
      Complex.ofReal_re, Complex.re_ofReal_mul] at hnn
    dsimp only [d, c]; linarith
  rcases eq_or_lt_of_le hc with hc0 | hc_pos
  · rw [← hc0] at hquad
    have h0 : ‖a‖ ^ 2 = 0 := by
      by_contra hne
      have ha0 : a ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hbad := hquad ((d + 1) / (2 * ‖a‖ ^ 2))
      have heq : 2 * ((d + 1) / (2 * ‖a‖ ^ 2)) * ‖a‖ ^ 2 = d + 1 := by field_simp [ha0]
      rw [heq] at hbad; linarith
    rw [h0]; exact mul_nonneg hd hc
  · have hopt := hquad c⁻¹
    have hsimp : d - 2 * c⁻¹ * ‖a‖ ^ 2 + (c⁻¹) ^ 2 * ‖a‖ ^ 2 * c = d - ‖a‖ ^ 2 / c := by
      field_simp; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hc_pos] at hopt; exact hopt

/-! ### Section IV.A: Joint Problem Formulation, Decomposition, and Capacity Relations -/

section ProblemFormulation

variable {K M N : ℕ}

/-- Joint `T`-round Cloud-RAN optimization objective `\eqref{prob: original problem1}`
(`cran4vfl.tex:661`), coinciding with `optimalityGapB`. -/
noncomputable def jointOptGapObj (T : ℕ) (ρ : ℝ) (Phi1 Phi2 : ℕ → Fin K → ℝ)
    (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) : ℝ :=
  optimalityGapB T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq

theorem jointOptGapObj_def (T : ℕ) (ρ : ℝ) (Phi1 Phi2 : ℕ → Fin K → ℝ)
    (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) :
    jointOptGapObj T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq =
      ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) *
        ∑ k : Fin K, (Phi1 t k * σ_UL_sq t + Phi2 t k * σ_DL_sq t k) := by
  rw [jointOptGapObj, optimalityGapB_apply]

@[simp, grind =]
theorem jointOptGapObj_apply (T : ℕ) (ρ : ℝ) (Phi1 Phi2 : ℕ → Fin K → ℝ)
    (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) :
    jointOptGapObj T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq =
      ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) *
        ∑ k : Fin K, (Phi1 t k * σ_UL_sq t + Phi2 t k * σ_DL_sq t k) := by
  rw [jointOptGapObj, optimalityGapB_apply]

theorem jointOptGapObj_eq_optimalityGapB (T : ℕ) (ρ : ℝ) (Phi1 Phi2 : ℕ → Fin K → ℝ)
    (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) :
    jointOptGapObj T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq =
      optimalityGapB T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq := by rfl

/-- Per-round uplink optimization objective `\eqref{prob: uplink optimization}`
(`cran4vfl.tex:688`). -/
def uplinkOptObj (Phi1 : Fin K → ℝ) (σ_UL_sq : ℝ) : ℝ :=
  ∑ k : Fin K, Phi1 k * σ_UL_sq

theorem uplinkOptObj_def (Phi1 : Fin K → ℝ) :
    uplinkOptObj Phi1 = fun σ_UL_sq ↦ ∑ k : Fin K, Phi1 k * σ_UL_sq := by rfl

@[simp, grind =]
theorem uplinkOptObj_apply (Phi1 : Fin K → ℝ) (σ_UL_sq : ℝ) :
    uplinkOptObj Phi1 σ_UL_sq = ∑ k : Fin K, Phi1 k * σ_UL_sq := by rfl

/-- Factoring out the scalar uplink noise variance `σ_UL_sq` from `uplinkOptObj`. -/
theorem uplinkOptObj_eq_mul (Phi1 : Fin K → ℝ) (σ_UL_sq : ℝ) :
    uplinkOptObj Phi1 σ_UL_sq = (∑ k : Fin K, Phi1 k) * σ_UL_sq := by
  rw [uplinkOptObj_apply, Finset.sum_mul]

/-- Per-round downlink optimization objective `\eqref{prob: downlink optimization}`
(`cran4vfl.tex:697`). -/
def downlinkOptObj (Phi2 : Fin K → ℝ) (σ_DL_sq : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Phi2 k * σ_DL_sq k

theorem downlinkOptObj_def (Phi2 : Fin K → ℝ) :
    downlinkOptObj Phi2 = fun σ_DL_sq ↦ ∑ k : Fin K, Phi2 k * σ_DL_sq k := by rfl

@[simp, grind =]
theorem downlinkOptObj_apply (Phi2 : Fin K → ℝ) (σ_DL_sq : Fin K → ℝ) :
    downlinkOptObj Phi2 σ_DL_sq = ∑ k : Fin K, Phi2 k * σ_DL_sq k := by rfl

/-- Exact additive decomposition of `jointOptGapObj` into per-round uplink and downlink
objectives (`cran4vfl.tex:670, 683–684`). -/
theorem jointOptGapObj_eq_sum_add (T : ℕ) (ρ : ℝ) (Phi1 Phi2 : ℕ → Fin K → ℝ)
    (σ_UL_sq : ℕ → ℝ) (σ_DL_sq : ℕ → Fin K → ℝ) :
    jointOptGapObj T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq =
      ∑ t ∈ Finset.range T, ρ ^ (T - 1 - t) *
        (uplinkOptObj (Phi1 t) (σ_UL_sq t) + downlinkOptObj (Phi2 t) (σ_DL_sq t)) := by
  simp only [jointOptGapObj_apply, uplinkOptObj_apply, downlinkOptObj_apply,
    Finset.sum_add_distrib]

theorem jointOptGapObj_nonneg {T : ℕ} {ρ : ℝ} {Phi1 Phi2 : ℕ → Fin K → ℝ}
    {σ_UL_sq : ℕ → ℝ} {σ_DL_sq : ℕ → Fin K → ℝ} (hρ : 0 ≤ ρ)
    (hPhi1 : ∀ t ∈ Finset.range T, ∀ k, 0 ≤ Phi1 t k)
    (hPhi2 : ∀ t ∈ Finset.range T, ∀ k, 0 ≤ Phi2 t k)
    (hUL : ∀ t ∈ Finset.range T, 0 ≤ σ_UL_sq t)
    (hDL : ∀ t ∈ Finset.range T, ∀ k, 0 ≤ σ_DL_sq t k) :
    0 ≤ jointOptGapObj T ρ Phi1 Phi2 σ_UL_sq σ_DL_sq :=
  optimalityGapB_nonneg hρ hPhi1 hPhi2 hUL hDL

/-- Parallel decomposition sufficiency: solving the per-round uplink subproblem `\eqref{prob:
uplink optimization}` and downlink subproblem `\eqref{prob: downlink optimization}` at each
round `t < T` minimizes `\eqref{prob: original problem1}` on the product feasible set. -/
theorem isMinOn_jointOptGapObj_of_parallel {α β : Type*} (T : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Phi1 Phi2 : ℕ → Fin K → ℝ) (σ_UL : ℕ → α → ℝ) (σ_DL : ℕ → β → Fin K → ℝ)
    (U : ℕ → Set α) (D : ℕ → Set β) (u_star : ℕ → α) (d_star : ℕ → β)
    (hu_min : ∀ t ∈ Finset.range T, IsMinOn (fun u ↦ uplinkOptObj (Phi1 t) (σ_UL t u))
      (U t) (u_star t))
    (hd_min : ∀ t ∈ Finset.range T, IsMinOn (fun v ↦ downlinkOptObj (Phi2 t) (σ_DL t v))
      (D t) (d_star t)) :
    IsMinOn (fun p : ℕ → α × β ↦
        jointOptGapObj T ρ Phi1 Phi2 (fun t ↦ σ_UL t (p t).1) (fun t ↦ σ_DL t (p t).2))
      {p | ∀ t ∈ Finset.range T, (p t).1 ∈ U t ∧ (p t).2 ∈ D t}
      (fun t ↦ (u_star t, d_star t)) := by
  intro p hp
  simp only [jointOptGapObj_eq_sum_add]
  exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
    (add_le_add (hu_min t ht (hp t ht).1) (hd_min t ht (hp t ht).2)) (pow_nonneg hρ _)

/-- Parallel decomposition equivalence when `0 < ρ`: minimizing `\eqref{prob: original problem1}`
over the product feasible set holds if and only if each round independently minimizes
`\eqref{prob: uplink optimization}` and `\eqref{prob: downlink optimization}`. -/
theorem isMinOn_jointOptGapObj_iff_parallel {α β : Type*} (T : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (Phi1 Phi2 : ℕ → Fin K → ℝ) (σ_UL : ℕ → α → ℝ) (σ_DL : ℕ → β → Fin K → ℝ)
    (U : ℕ → Set α) (D : ℕ → Set β) (p_star : ℕ → α × β)
    (hp_mem : ∀ t ∈ Finset.range T, (p_star t).1 ∈ U t ∧ (p_star t).2 ∈ D t) :
    IsMinOn (fun p : ℕ → α × β ↦
        jointOptGapObj T ρ Phi1 Phi2 (fun t ↦ σ_UL t (p t).1) (fun t ↦ σ_DL t (p t).2))
      {p | ∀ t ∈ Finset.range T, (p t).1 ∈ U t ∧ (p t).2 ∈ D t} p_star ↔
      (∀ t ∈ Finset.range T,
        IsMinOn (fun u ↦ uplinkOptObj (Phi1 t) (σ_UL t u)) (U t) (p_star t).1) ∧
      (∀ t ∈ Finset.range T,
        IsMinOn (fun v ↦ downlinkOptObj (Phi2 t) (σ_DL t v)) (D t) (p_star t).2) := by
  classical
  constructor
  · intro hmin
    have hstep : ∀ t ∈ Finset.range T, ∀ (u : α) (v : β), u ∈ U t → v ∈ D t →
        uplinkOptObj (Phi1 t) (σ_UL t (p_star t).1) +
          downlinkOptObj (Phi2 t) (σ_DL t (p_star t).2) ≤
          uplinkOptObj (Phi1 t) (σ_UL t u) + downlinkOptObj (Phi2 t) (σ_DL t v) := by
      intro t ht u v hu hv
      let p' : ℕ → α × β := Function.update p_star t (u, v)
      have hp' : ∀ s ∈ Finset.range T, (p' s).1 ∈ U s ∧ (p' s).2 ∈ D s := fun s hs ↦ by
        by_cases hst : s = t
        · subst hst; simp [p', hu, hv]
        · simpa [p', Function.update_of_ne hst] using hp_mem s hs
      have hle := hmin hp'
      change jointOptGapObj T ρ Phi1 Phi2 (fun s ↦ σ_UL s (p_star s).1)
          (fun s ↦ σ_DL s (p_star s).2) ≤
        jointOptGapObj T ρ Phi1 Phi2 (fun s ↦ σ_UL s (p' s).1)
          (fun s ↦ σ_DL s (p' s).2) at hle
      simp only [jointOptGapObj_eq_sum_add] at hle
      rw [← Finset.add_sum_erase _ _ ht, ← Finset.add_sum_erase _ _ ht] at hle
      have hrest :
          ∑ s ∈ (Finset.range T).erase t, ρ ^ (T - 1 - s) *
            (uplinkOptObj (Phi1 s) (σ_UL s (p' s).1) +
              downlinkOptObj (Phi2 s) (σ_DL s (p' s).2)) =
          ∑ s ∈ (Finset.range T).erase t, ρ ^ (T - 1 - s) *
            (uplinkOptObj (Phi1 s) (σ_UL s (p_star s).1) +
              downlinkOptObj (Phi2 s) (σ_DL s (p_star s).2)) :=
        Finset.sum_congr rfl fun s hs ↦ by
          simp [p', Function.update_of_ne (Finset.ne_of_mem_erase hs)]
      rw [hrest, add_le_add_iff_right] at hle
      simpa [p', Function.update_self] using le_of_mul_le_mul_left hle (pow_pos hρ (T - 1 - t))
    refine ⟨fun t ht u hu ↦ ?_, fun t ht v hv ↦ ?_⟩
    · have h := hstep t ht u (p_star t).2 hu (hp_mem t ht).2
      change uplinkOptObj (Phi1 t) (σ_UL t (p_star t).1) ≤ uplinkOptObj (Phi1 t) (σ_UL t u)
      linarith
    · have h := hstep t ht (p_star t).1 v (hp_mem t ht).1 hv
      change downlinkOptObj (Phi2 t) (σ_DL t (p_star t).2) ≤ downlinkOptObj (Phi2 t) (σ_DL t v)
      linarith
  · rintro ⟨hu, hd⟩
    exact isMinOn_jointOptGapObj_of_parallel T hρ.le Phi1 Phi2 σ_UL σ_DL U D
      (fun t ↦ (p_star t).1) (fun t ↦ (p_star t).2) hu hd

/-- When `0 < ∑ k, Phi1 k`, minimizing `uplinkOptObj Phi1 ∘ f` on `S` is equivalent to
minimizing `f` on `S` (`\eqref{prob: uplink optimization}` to `\eqref{prob: uplink optimization1}`).
-/
theorem isMinOn_uplinkOptObj_iff {α : Type*} {Phi1 : Fin K → ℝ}
    (hPhi : 0 < ∑ k : Fin K, Phi1 k) {f : α → ℝ} {S : Set α} {x_star : α} :
    IsMinOn (fun x ↦ uplinkOptObj Phi1 (f x)) S x_star ↔ IsMinOn f S x_star := by
  constructor
  · intro h x hx
    have hle := h hx
    change uplinkOptObj Phi1 (f x_star) ≤ uplinkOptObj Phi1 (f x) at hle
    rw [uplinkOptObj_eq_mul, uplinkOptObj_eq_mul] at hle
    exact le_of_mul_le_mul_left hle hPhi
  · intro h x hx
    change uplinkOptObj Phi1 (f x_star) ≤ uplinkOptObj Phi1 (f x)
    rw [uplinkOptObj_eq_mul, uplinkOptObj_eq_mul]
    exact mul_le_mul_of_nonneg_left (h hx) hPhi.le

/-- Any covariance allocation `Q_n` satisfying the per-RRH max-power capacity constraint
`uplinkPerServerMaxCapSum ≤ C` automatically satisfies both `uplinkPerServerCapSum ≤ C` (for
all `b_UL` with `‖b_UL k‖^2 ≤ P_UL`) and the joint stacked constraint `uplinkJointCap ≤ C`
(`\eqref{prob: uplink optimization1}`, `\eqref{prob: uplink optimization7}`). -/
theorem uplinkJointCap_le_C_of_perServerMaxCapSum (h_UL : Fin K → Fin N → Fin M → ℂ)
    (b_UL : Fin K → ℂ) {P_UL sigmaZSq C : ℝ} (hP : 0 ≤ P_UL) (hb : ∀ k, ‖b_UL k‖ ^ 2 ≤ P_UL)
    (hσ : 0 ≤ sigmaZSq) {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n))
    (hC : uplinkPerServerMaxCapSum h_UL P_UL sigmaZSq Q_n ≤ C) :
    uplinkPerServerCapSum h_UL b_UL sigmaZSq Q_n ≤ C ∧
      uplinkJointCap h_UL P_UL sigmaZSq Q_n ≤ C :=
  ⟨(uplinkPerServerCapSum_le_max h_UL b_UL hb hσ hQ).trans hC,
    (uplinkJointCap_le_perServerMaxCapSum h_UL hP hσ hQ).trans hC⟩

/-- If every device transmits at full power `‖b_UL k‖^2 = P_UL`, then `uplinkPerServerCapSum ≤ C`
implies `uplinkJointCap ≤ C` via Fischer's inequality `uplinkJointCap_le_perServerMaxCapSum`. -/
theorem uplinkJointCap_le_C_of_perServerCapSum_eq (h_UL : Fin K → Fin N → Fin M → ℂ)
    (b_UL : Fin K → ℂ) {P_UL sigmaZSq C : ℝ} (hP : 0 ≤ P_UL) (hb : ∀ k, ‖b_UL k‖ ^ 2 = P_UL)
    (hσ : 0 ≤ sigmaZSq) {Q_n : Fin N → Matrix (Fin M) (Fin M) ℂ} (hQ : ∀ n, IsPosDiag (Q_n n))
    (hC : uplinkPerServerCapSum h_UL b_UL sigmaZSq Q_n ≤ C) :
    uplinkJointCap h_UL P_UL sigmaZSq Q_n ≤ C := by
  have hmax : uplinkPerServerMaxCapSum h_UL P_UL sigmaZSq Q_n =
      uplinkPerServerCapSum h_UL b_UL sigmaZSq Q_n := by
    have hmat (n : Fin N) :
        (P_UL : ℂ) • ∑ k : Fin K, vecMulVec (h_UL k n) (star (h_UL k n)) =
          ∑ k : Fin K, (‖b_UL k‖ : ℂ) ^ 2 • vecMulVec (h_UL k n) (star (h_UL k n)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.ofReal_pow, hb k]
    simp only [uplinkPerServerMaxCapSum_def, uplinkPerServerCapSum_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hmat n]
  exact (uplinkJointCap_le_perServerMaxCapSum h_UL hP hσ hQ).trans (hmax.symm ▸ hC)

end ProblemFormulation

/-! ### Section IV.B.1: Problems (31)–(36) — Equivalent Reformulations & Complex-to-Real -/

section UplinkReformulations

variable {K M N : ℕ} {ι : Type*}

/-- Effective uplink noise-plus-quantization covariance `Q̃ = σ_z^2 I + Q_UL`
(`cran4vfl.tex:724`). -/
def uplinkEffNoiseCov [DecidableEq ι] (sigmaZSq : ℝ) (Q_UL : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (sigmaZSq : ℂ) • 1 + Q_UL

theorem uplinkEffNoiseCov_def [DecidableEq ι] (sigmaZSq : ℝ) (Q_UL : Matrix ι ι ℂ) :
    uplinkEffNoiseCov sigmaZSq Q_UL = (sigmaZSq : ℂ) • 1 + Q_UL := by rfl

@[simp, grind =]
theorem uplinkEffNoiseCov_apply [DecidableEq ι] (sigmaZSq : ℝ) (Q_UL : Matrix ι ι ℂ) (i j : ι) :
    uplinkEffNoiseCov sigmaZSq Q_UL i j = (if i = j then (sigmaZSq : ℂ) else 0) + Q_UL i j := by
  simp [uplinkEffNoiseCov_def, Matrix.one_apply]

/-- `uplinkEffNoiseCov` is positive definite whenever `0 < sigmaZSq` and `Q_UL.PosSemidef`. -/
theorem uplinkEffNoiseCov_posDef_of_sigmaZSq_pos [Finite ι] [DecidableEq ι] {sigmaZSq : ℝ}
    (hσ : 0 < sigmaZSq) {Q_UL : Matrix ι ι ℂ} (hQ : Q_UL.PosSemidef) :
    (uplinkEffNoiseCov sigmaZSq Q_UL).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hσ, rfl⟩)).add_posSemidef hQ

/-- `uplinkEffNoiseCov` is positive definite whenever `0 ≤ sigmaZSq` and `Q_UL.PosDef`. -/
theorem uplinkEffNoiseCov_posDef_of_posDef [Finite ι] [DecidableEq ι] {sigmaZSq : ℝ}
    (hσ : 0 ≤ sigmaZSq) {Q_UL : Matrix ι ι ℂ} (hQ : Q_UL.PosDef) :
    (uplinkEffNoiseCov sigmaZSq Q_UL).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [uplinkEffNoiseCov_def, add_comm]
  exact hQ.add_posSemidef (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσ))

/-- Objective of Problem `(31)` (`\eqref{prob: uplink optimization1}`, `cran4vfl.tex:712`):
uplink noise variance evaluated at the zero-forcing power control factor `zfPowerControlFactor`. -/
noncomputable def uplinkOptProb1Obj [NeZero K] (P_UL sigmaZSq : ℝ)
    (h_UL : Fin K → Fin N → Fin M → ℂ) (m : Fin M × Fin N → ℂ)
    (Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) : ℝ :=
  uplinkNoiseVar sigmaZSq Q_UL m (zfPowerControlFactor P_UL m (fun k ↦ stackVec (h_UL k)))

theorem uplinkOptProb1Obj_def [NeZero K] (P_UL sigmaZSq : ℝ) (h_UL : Fin K → Fin N → Fin M → ℂ)
    (m : Fin M × Fin N → ℂ) (Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    uplinkOptProb1Obj P_UL sigmaZSq h_UL m Q_UL =
      uplinkNoiseVar sigmaZSq Q_UL m
        (zfPowerControlFactor P_UL m (fun k ↦ stackVec (h_UL k))) := by rfl

@[simp, grind =]
theorem uplinkOptProb1Obj_apply [NeZero K] (P_UL sigmaZSq : ℝ) (h_UL : Fin K → Fin N → Fin M → ℂ)
    (m : Fin M × Fin N → ℂ) (Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    uplinkOptProb1Obj P_UL sigmaZSq h_UL m Q_UL =
      uplinkNoiseVar sigmaZSq Q_UL m
        (P_UL * Finset.univ.inf' Finset.univ_nonempty fun k ↦
          ‖star m ⬝ᵥ stackVec (h_UL k)‖ ^ 2) := by
  rw [uplinkOptProb1Obj_def, zfPowerControlFactor_apply]

theorem uplinkOptProb1Obj_nonneg [NeZero K] {P_UL sigmaZSq : ℝ} (hP : 0 ≤ P_UL)
    (hσ : 0 ≤ sigmaZSq) (h_UL : Fin K → Fin N → Fin M → ℂ) (m : Fin M × Fin N → ℂ)
    {Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hQ : Q_UL.PosSemidef) :
    0 ≤ uplinkOptProb1Obj P_UL sigmaZSq h_UL m Q_UL :=
  uplinkNoiseVar_nonneg hσ (zfPowerControlFactor_nonneg hP m _) hQ m

/-- Objective of Problem `(32)` (`\eqref{prob: uplink optimization2}`, `cran4vfl.tex:724`):
`max_k ((mᴴ Q̃ m) / ‖mᴴ h_UL_k‖^2)`. -/
noncomputable def uplinkRayleighMax [NeZero K] [Fintype ι] (Q_tilde : Matrix ι ι ℂ)
    (h_UL : Fin K → ι → ℂ) (m : ι → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ (star m ⬝ᵥ Q_tilde *ᵥ m).re / ‖star m ⬝ᵥ h_UL k‖ ^ 2

theorem uplinkRayleighMax_def [NeZero K] [Fintype ι] (Q_tilde : Matrix ι ι ℂ)
    (h_UL : Fin K → ι → ℂ) :
    uplinkRayleighMax Q_tilde h_UL = fun m ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦
      (star m ⬝ᵥ Q_tilde *ᵥ m).re / ‖star m ⬝ᵥ h_UL k‖ ^ 2 := by rfl

@[simp, grind =]
theorem uplinkRayleighMax_apply [NeZero K] [Fintype ι] (Q_tilde : Matrix ι ι ℂ)
    (h_UL : Fin K → ι → ℂ) (m : ι → ℂ) :
    uplinkRayleighMax Q_tilde h_UL m = Finset.univ.sup' Finset.univ_nonempty fun k ↦
      (star m ⬝ᵥ Q_tilde *ᵥ m).re / ‖star m ⬝ᵥ h_UL k‖ ^ 2 := by rfl

/-- Objective of Problems `(33)`–`(34)` (`\eqref{prob: uplink optimization3}`,
`\eqref{prob: uplink optimization4}`, `cran4vfl.tex:742, 749`): `max_k (-‖mᴴ h_UL_k‖^2)`. -/
noncomputable def uplinkNegGainMax [NeZero K] [Fintype ι] (h_UL : Fin K → ι → ℂ) (m : ι → ℂ) :
    ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ -(‖star m ⬝ᵥ h_UL k‖ ^ 2)

theorem uplinkNegGainMax_def [NeZero K] [Fintype ι] (h_UL : Fin K → ι → ℂ) :
    uplinkNegGainMax h_UL =
      fun m ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ -(‖star m ⬝ᵥ h_UL k‖ ^ 2) := by rfl

@[simp, grind =]
theorem uplinkNegGainMax_apply [NeZero K] [Fintype ι] (h_UL : Fin K → ι → ℂ) (m : ι → ℂ) :
    uplinkNegGainMax h_UL m =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ -(‖star m ⬝ᵥ h_UL k‖ ^ 2) := by rfl

/-- Complex unit ellipsoid boundary `{m | Re(mᴴ Q̃ m) = 1}` in `(33)`. -/
def uplinkEllipsoidEq [Fintype ι] (Q_tilde : Matrix ι ι ℂ) : Set (ι → ℂ) :=
  {m | (star m ⬝ᵥ Q_tilde *ᵥ m).re = 1}

theorem uplinkEllipsoidEq_def [Fintype ι] (Q_tilde : Matrix ι ι ℂ) :
    uplinkEllipsoidEq Q_tilde = {m | (star m ⬝ᵥ Q_tilde *ᵥ m).re = 1} := by rfl

@[simp, grind =]
theorem mem_uplinkEllipsoidEq [Fintype ι] (Q_tilde : Matrix ι ι ℂ) (m : ι → ℂ) :
    m ∈ uplinkEllipsoidEq Q_tilde ↔ (star m ⬝ᵥ Q_tilde *ᵥ m).re = 1 := by rfl

/-- Relaxed complex ellipsoid `{m | Re(mᴴ Q̃ m) ≤ 1}` in `(34)`. -/
def uplinkEllipsoidLe [Fintype ι] (Q_tilde : Matrix ι ι ℂ) : Set (ι → ℂ) :=
  {m | (star m ⬝ᵥ Q_tilde *ᵥ m).re ≤ 1}

theorem uplinkEllipsoidLe_def [Fintype ι] (Q_tilde : Matrix ι ι ℂ) :
    uplinkEllipsoidLe Q_tilde = {m | (star m ⬝ᵥ Q_tilde *ᵥ m).re ≤ 1} := by rfl

@[simp, grind =]
theorem mem_uplinkEllipsoidLe [Fintype ι] (Q_tilde : Matrix ι ι ℂ) (m : ι → ℂ) :
    m ∈ uplinkEllipsoidLe Q_tilde ↔ (star m ⬝ᵥ Q_tilde *ᵥ m).re ≤ 1 := by rfl

/-- Rescales `m` onto the unit ellipsoid `uplinkEllipsoidEq Q_tilde`. -/
noncomputable def normalizeToEllipsoid [Fintype ι] (Q_tilde : Matrix ι ι ℂ) (m : ι → ℂ) : ι → ℂ :=
  (Real.sqrt (star m ⬝ᵥ Q_tilde *ᵥ m).re)⁻¹ • m

theorem normalizeToEllipsoid_def [Fintype ι] (Q_tilde : Matrix ι ι ℂ) (m : ι → ℂ) :
    normalizeToEllipsoid Q_tilde m = (Real.sqrt (star m ⬝ᵥ Q_tilde *ᵥ m).re)⁻¹ • m := by rfl

@[simp, grind =]
theorem normalizeToEllipsoid_apply [Fintype ι] (Q_tilde : Matrix ι ι ℂ) (m : ι → ℂ) (i : ι) :
    normalizeToEllipsoid Q_tilde m i =
      (Real.sqrt (star m ⬝ᵥ Q_tilde *ᵥ m).re : ℂ)⁻¹ * m i := by
  simp [normalizeToEllipsoid_def, Complex.real_smul]

private theorem real_smul_dotProduct [Fintype ι] (r : ℝ) (m h : ι → ℂ) :
    star (r • m) ⬝ᵥ h = (r : ℂ) * (star m ⬝ᵥ h) := by
  have h1 : r • m = (r : ℂ) • m := by ext p; simp [Complex.real_smul]
  rw [h1, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]

private theorem real_smul_quad_re [Fintype ι] (Q_tilde : Matrix ι ι ℂ) (r : ℝ) (m : ι → ℂ) :
    (star (r • m) ⬝ᵥ Q_tilde *ᵥ (r • m)).re = r ^ 2 * (star m ⬝ᵥ Q_tilde *ᵥ m).re := by
  have h1 : r • m = (r : ℂ) • m := by ext p; simp [Complex.real_smul]
  rw [h1, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, sq]

/-- Normalizing a vector with all channel inner products nonzero preserves nonzeroness of every
channel inner product. -/
theorem normalizeToEllipsoid_dotProduct_ne_zero [NeZero K] [Fintype ι]
    {Q_tilde : Matrix ι ι ℂ} (hQ : Q_tilde.PosDef) {h_UL : Fin K → ι → ℂ} {m : ι → ℂ}
    (hm : ∀ k, star m ⬝ᵥ h_UL k ≠ 0) :
    ∀ k, star (normalizeToEllipsoid Q_tilde m) ⬝ᵥ h_UL k ≠ 0 := by
  have hm0 : m ≠ 0 := fun h0 ↦ by have := hm 0; simp [h0] at this
  have hτ : 0 < (star m ⬝ᵥ Q_tilde *ᵥ m).re := hQ.re_dotProduct_pos hm0
  intro k
  rw [normalizeToEllipsoid_def, real_smul_dotProduct]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr hτ))) (hm k)

private theorem uplinkNegGainMax_nonneg_of_zero_dot [NeZero K] [Fintype ι]
    {h_UL : Fin K → ι → ℂ} {m : ι → ℂ} (hm : ¬∀ k, star m ⬝ᵥ h_UL k ≠ 0) :
    0 ≤ uplinkNegGainMax h_UL m := by
  obtain ⟨k, hk⟩ := not_forall.mp hm
  rw [not_ne_iff] at hk
  have h := Finset.le_sup' (fun j ↦ -(‖star m ⬝ᵥ h_UL j‖ ^ 2)) (Finset.mem_univ k)
  rw [hk, norm_zero, zero_pow (by norm_num), neg_zero] at h
  rw [uplinkNegGainMax_apply]
  exact h

/-- Cauchy–Schwarz lower bound on `uplinkNegGainMax` over the relaxed ellipsoid
`uplinkEllipsoidLe Q_tilde`: `-(h_UL 0ᴴ Q_tilde⁻¹ h_UL 0).re ≤ uplinkNegGainMax h_UL m`. -/
theorem cs_bound_uplinkNegGainMax [NeZero K] [Fintype ι] [DecidableEq ι]
    {Q_tilde : Matrix ι ι ℂ} (hQ : Q_tilde.PosDef) (h_UL : Fin K → ι → ℂ) {m : ι → ℂ}
    (hm : m ∈ uplinkEllipsoidLe Q_tilde) :
    -(star (h_UL 0) ⬝ᵥ Q_tilde⁻¹ *ᵥ h_UL 0).re ≤ uplinkNegGainMax h_UL m := by
  rw [mem_uplinkEllipsoidLe] at hm
  have hc0 : 0 ≤ (star (h_UL 0) ⬝ᵥ Q_tilde⁻¹ *ᵥ h_UL 0).re :=
    (Complex.nonneg_iff.mp (hQ.inv.posSemidef.dotProduct_mulVec_nonneg (h_UL 0))).1
  have hcs := (cs_posDef_norm_dotProduct_sq hQ m (h_UL 0)).trans (mul_le_mul_of_nonneg_right hm hc0)
  rw [one_mul] at hcs
  have h0 := Finset.le_sup' (fun k ↦ -(‖star m ⬝ᵥ h_UL k‖ ^ 2)) (Finset.mem_univ (0 : Fin K))
  rw [uplinkNegGainMax_apply]; linarith

/-- Factors `uplinkRayleighMax` as `(mᴴ Q_tilde m).re * -(uplinkNegGainMax h_UL m)⁻¹` when
`(mᴴ Q_tilde m).re ≥ 0` and all channel inner products are nonzero. -/
theorem uplinkRayleighMax_eq_quad_mul_inv_neg [NeZero K] [Fintype ι]
    (Q_tilde : Matrix ι ι ℂ) (h_UL : Fin K → ι → ℂ) {m : ι → ℂ}
    (hτ : 0 ≤ (star m ⬝ᵥ Q_tilde *ᵥ m).re) (hm_nz : ∀ k, star m ⬝ᵥ h_UL k ≠ 0) :
    uplinkRayleighMax Q_tilde h_UL m =
      (star m ⬝ᵥ Q_tilde *ᵥ m).re * -(uplinkNegGainMax h_UL m)⁻¹ := by
  let a : ℝ := (star m ⬝ᵥ Q_tilde *ᵥ m).re
  let d : Fin K → ℝ := fun k ↦ ‖star m ⬝ᵥ h_UL k‖ ^ 2
  have hd_pos : ∀ k, 0 < d k := fun k ↦ sq_pos_of_pos (norm_pos_iff.mpr (hm_nz k))
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ -d k)
  have hsup_pos : 0 < -(Finset.univ.sup' Finset.univ_nonempty fun k ↦ -d k) := by
    rw [hk₀]; simpa using hd_pos k₀
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ a / d k) =
      a * (-(Finset.univ.sup' Finset.univ_nonempty fun k ↦ -d k))⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hd_pos k) hsup_pos).mpr ?_) hτ
      linarith [Finset.le_sup' (fun j ↦ -d j) (Finset.mem_univ k)]
    · rw [hk₀, neg_neg, ← div_eq_mul_inv]
      exact Finset.le_sup' (fun k ↦ a / d k) (Finset.mem_univ k₀)
  simpa [uplinkRayleighMax_apply, uplinkNegGainMax_apply] using hsup_eq

/-- Exact algebraic equivalence between Problem `(31)` and Problem `(32)` when `0 < P_UL`,
`Q̃.PosSemidef`, and all effective gains `mᴴ h_UL_k` are nonzero. -/
theorem uplinkOptProb1Obj_eq_mul_uplinkRayleighMax [NeZero K] {P_UL sigmaZSq : ℝ}
    (hP : 0 < P_UL) {Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hQ : (uplinkEffNoiseCov sigmaZSq Q_UL).PosSemidef) (h_UL : Fin K → Fin N → Fin M → ℂ)
    {m : Fin M × Fin N → ℂ} (hm : ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0) :
    uplinkOptProb1Obj P_UL sigmaZSq h_UL m Q_UL =
      (2 * P_UL)⁻¹ *
        uplinkRayleighMax (uplinkEffNoiseCov sigmaZSq Q_UL) (fun k ↦ stackVec (h_UL k)) m := by
  let h_stk : Fin K → Fin M × Fin N → ℂ := fun k ↦ stackVec (h_UL k)
  let d : Fin K → ℝ := fun k ↦ ‖star m ⬝ᵥ h_stk k‖ ^ 2
  let a : ℝ := (star m ⬝ᵥ uplinkEffNoiseCov sigmaZSq Q_UL *ᵥ m).re
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg m)).1
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty d :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
      sq_pos_of_pos (norm_pos_iff.mpr (hm k))
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ a / d k) =
      a / Finset.univ.inf' Finset.univ_nonempty d :=
    le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
        div_le_div_of_nonneg_left ha hinf_pos (Finset.inf'_le d (Finset.mem_univ k)))
      (hk₀ ▸ Finset.le_sup' (fun k ↦ a / d k) (Finset.mem_univ k₀))
  rw [uplinkOptProb1Obj_def, uplinkNoiseVar_def, zfPowerControlFactor_apply,
    ← uplinkEffNoiseCov_def, uplinkRayleighMax_apply]
  change (2 * (P_UL * Finset.univ.inf' Finset.univ_nonempty d))⁻¹ * a =
    (2 * P_UL)⁻¹ * Finset.univ.sup' Finset.univ_nonempty fun k ↦ a / d k
  rw [hsup_eq]
  have hP0 : P_UL ≠ 0 := hP.ne'
  have hinf0 : Finset.univ.inf' Finset.univ_nonempty d ≠ 0 := hinf_pos.ne'
  field_simp

/-- Scaling invariance of the Rayleigh quotient maximum `uplinkRayleighMax` under nonzero real
scalar multiplication. -/
theorem uplinkRayleighMax_smul [NeZero K] [Fintype ι] (Q_tilde : Matrix ι ι ℂ)
    (h_UL : Fin K → ι → ℂ) {c : ℝ} (hc : c ≠ 0) (m : ι → ℂ) :
    uplinkRayleighMax Q_tilde h_UL (c • m) = uplinkRayleighMax Q_tilde h_UL m := by
  simp only [uplinkRayleighMax_apply]
  congr 1; ext k
  have hden : ‖star (c • m) ⬝ᵥ h_UL k‖ ^ 2 = c ^ 2 * ‖star m ⬝ᵥ h_UL k‖ ^ 2 := by
    rw [real_smul_dotProduct, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_smul_quad_re, hden]
  by_cases hk : ‖star m ⬝ᵥ h_UL k‖ ^ 2 = 0
  · simp [hk]
  · exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- Normalization maps any nonzero vector onto `uplinkEllipsoidEq Q_tilde` when `Q_tilde.PosDef`. -/
theorem normalizeToEllipsoid_mem [Fintype ι] {Q_tilde : Matrix ι ι ℂ} (hQ : Q_tilde.PosDef)
    {m : ι → ℂ} (hm : m ≠ 0) : normalizeToEllipsoid Q_tilde m ∈ uplinkEllipsoidEq Q_tilde := by
  have hτ : 0 < (star m ⬝ᵥ Q_tilde *ᵥ m).re := hQ.re_dotProduct_pos hm
  rw [mem_uplinkEllipsoidEq, normalizeToEllipsoid_def, real_smul_quad_re, inv_pow,
    Real.sq_sqrt hτ.le, inv_mul_cancel₀ hτ.ne']

/-- Scaling by a nonzero real scalar scales `uplinkNegGainMax` quadratically. -/
theorem uplinkNegGainMax_smul [NeZero K] [Fintype ι] (h_UL : Fin K → ι → ℂ) (c : ℝ)
    (m : ι → ℂ) :
    uplinkNegGainMax h_UL (c • m) = c ^ 2 * uplinkNegGainMax h_UL m := by
  let f : Fin K → ℝ := fun k ↦ -(‖star m ⬝ᵥ h_UL k‖ ^ 2)
  have hf_eq (k : Fin K) : -(‖star (c • m) ⬝ᵥ h_UL k‖ ^ 2) = c ^ 2 * f k := by
    rw [real_smul_dotProduct, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [f]; ring
  simp only [uplinkNegGainMax_apply, hf_eq]
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ k)) (sq_nonneg c))
    (hk₀ ▸ Finset.le_sup' (fun k ↦ c ^ 2 * f k) (Finset.mem_univ k₀))

/-- On `uplinkEllipsoidEq Q_tilde`, `uplinkNegGainMax` is strictly negative iff all channel inner
products are nonzero. -/
theorem uplinkNegGainMax_lt_zero_iff [NeZero K] [Fintype ι] (h_UL : Fin K → ι → ℂ)
    (m : ι → ℂ) :
    uplinkNegGainMax h_UL m < 0 ↔ ∀ k, star m ⬝ᵥ h_UL k ≠ 0 := by
  simp only [uplinkNegGainMax_apply, Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left,
    neg_lt_zero, sq_pos_iff, norm_ne_zero_iff]

/-- **Equivalence `(32) ↔ (33)` (pointwise identity)**: on `uplinkEllipsoidEq Q_tilde` with
nonzero channel gains, `uplinkRayleighMax = -(uplinkNegGainMax)⁻¹`. -/
theorem uplinkRayleighMax_eq_inv_neg_uplinkNegGainMax [NeZero K] [Fintype ι]
    (Q_tilde : Matrix ι ι ℂ) (h_UL : Fin K → ι → ℂ) {m : ι → ℂ}
    (hm_ell : m ∈ uplinkEllipsoidEq Q_tilde) (hm_nz : ∀ k, star m ⬝ᵥ h_UL k ≠ 0) :
    uplinkRayleighMax Q_tilde h_UL m = -(uplinkNegGainMax h_UL m)⁻¹ := by
  rw [mem_uplinkEllipsoidEq] at hm_ell
  rw [uplinkRayleighMax_eq_quad_mul_inv_neg Q_tilde h_UL (hm_ell ▸ zero_le_one) hm_nz, hm_ell,
    one_mul]

/-- Normalized `(32) ↔ (33)` pointwise identity for any `m` with `∀ k, mᴴ h_k ≠ 0`. -/
theorem uplinkRayleighMax_eq_inv_neg_normalized [NeZero K] [Fintype ι]
    {Q_tilde : Matrix ι ι ℂ} (hQ : Q_tilde.PosDef) (h_UL : Fin K → ι → ℂ)
    {m : ι → ℂ} (hm : ∀ k, star m ⬝ᵥ h_UL k ≠ 0) :
    uplinkRayleighMax Q_tilde h_UL m =
      -(uplinkNegGainMax h_UL (normalizeToEllipsoid Q_tilde m))⁻¹ := by
  have hm0 : m ≠ 0 := fun h0 ↦ by have := hm 0; simp [h0] at this
  have hsc : (Real.sqrt (star m ⬝ᵥ Q_tilde *ᵥ m).re)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (hQ.re_dotProduct_pos hm0))
  rw [← uplinkRayleighMax_smul Q_tilde h_UL hsc m]
  exact uplinkRayleighMax_eq_inv_neg_uplinkNegGainMax Q_tilde h_UL
    (normalizeToEllipsoid_mem hQ hm0) (normalizeToEllipsoid_dotProduct_ne_zero hQ hm)

/-- **Minimizer equivalence `(32) ↔ (33)`**: on `uplinkEllipsoidEq Q_tilde`, `m_star` minimizes
`uplinkNegGainMax` over the unit ellipsoid (assuming at least one vector is non-orthogonal to all
channels) iff `m_star` has nonzero gains and minimizes `uplinkRayleighMax` over nonzero-gain
vectors. -/
theorem isMinOn_uplinkRayleighMax_iff_unitEllipsoid [NeZero K] [Fintype ι]
    {Q_tilde : Matrix ι ι ℂ} (hQ : Q_tilde.PosDef) (h_UL : Fin K → ι → ℂ)
    (hex : ∃ m₀ : ι → ℂ, ∀ k, star m₀ ⬝ᵥ h_UL k ≠ 0) {m_star : ι → ℂ}
    (hm_ell : m_star ∈ uplinkEllipsoidEq Q_tilde) :
    IsMinOn (uplinkNegGainMax h_UL) (uplinkEllipsoidEq Q_tilde) m_star ↔
      (∀ k, star m_star ⬝ᵥ h_UL k ≠ 0) ∧
        IsMinOn (uplinkRayleighMax Q_tilde h_UL)
          {m : ι → ℂ | ∀ k, star m ⬝ᵥ h_UL k ≠ 0} m_star := by
  obtain ⟨m₀, hm₀⟩ := hex
  have hm₀0 : m₀ ≠ 0 := fun h0 ↦ by have := hm₀ 0; simp [h0] at this
  have hm₀_ell : normalizeToEllipsoid Q_tilde m₀ ∈ uplinkEllipsoidEq Q_tilde :=
    normalizeToEllipsoid_mem hQ hm₀0
  have hm₀_neg : uplinkNegGainMax h_UL (normalizeToEllipsoid Q_tilde m₀) < 0 :=
    (uplinkNegGainMax_lt_zero_iff h_UL _).mpr (normalizeToEllipsoid_dotProduct_ne_zero hQ hm₀)
  constructor
  · intro hmin
    have hstar_neg : uplinkNegGainMax h_UL m_star < 0 := lt_of_le_of_lt (hmin hm₀_ell) hm₀_neg
    have hm_nz : ∀ k, star m_star ⬝ᵥ h_UL k ≠ 0 :=
      (uplinkNegGainMax_lt_zero_iff h_UL m_star).mp hstar_neg
    refine ⟨hm_nz, fun m hm ↦ ?_⟩
    have hm_ne : m ≠ 0 := fun h0 ↦ by have := hm 0; simp [h0] at this
    have hmn_neg : uplinkNegGainMax h_UL (normalizeToEllipsoid Q_tilde m) < 0 :=
      (uplinkNegGainMax_lt_zero_iff h_UL _).mpr (normalizeToEllipsoid_dotProduct_ne_zero hQ hm)
    change uplinkRayleighMax Q_tilde h_UL m_star ≤ uplinkRayleighMax Q_tilde h_UL m
    rw [uplinkRayleighMax_eq_inv_neg_uplinkNegGainMax Q_tilde h_UL hm_ell hm_nz,
      uplinkRayleighMax_eq_inv_neg_normalized hQ h_UL hm]
    exact inv_neg_antitone_lt hstar_neg hmn_neg (hmin (normalizeToEllipsoid_mem hQ hm_ne))
  · rintro ⟨hm_nz, hmin⟩ m hm_m
    have hstar_neg : uplinkNegGainMax h_UL m_star < 0 :=
      (uplinkNegGainMax_lt_zero_iff h_UL m_star).mpr hm_nz
    by_cases hm_ok : ∀ k, star m ⬝ᵥ h_UL k ≠ 0
    · have hm_neg : uplinkNegGainMax h_UL m < 0 := (uplinkNegGainMax_lt_zero_iff h_UL m).mpr hm_ok
      have hle : uplinkRayleighMax Q_tilde h_UL m_star ≤ uplinkRayleighMax Q_tilde h_UL m :=
        hmin hm_ok
      rw [uplinkRayleighMax_eq_inv_neg_uplinkNegGainMax Q_tilde h_UL hm_ell hm_nz,
        uplinkRayleighMax_eq_inv_neg_uplinkNegGainMax Q_tilde h_UL hm_m hm_ok] at hle
      have hle' : (-uplinkNegGainMax h_UL m_star)⁻¹ ≤ (-uplinkNegGainMax h_UL m)⁻¹ := by
        simpa only [inv_neg] using hle
      have h_neg := (inv_le_inv₀ (neg_pos.mpr hstar_neg) (neg_pos.mpr hm_neg)).mp hle'
      change uplinkNegGainMax h_UL m_star ≤ uplinkNegGainMax h_UL m; linarith
    · have h0 := uplinkNegGainMax_nonneg_of_zero_dot hm_ok
      change uplinkNegGainMax h_UL m_star ≤ uplinkNegGainMax h_UL m; linarith

/-- Global infimum equivalence `(32) ↔ (33)`:
`sInf (uplinkRayleighMax '' U_nz) = -(sInf (uplinkNegGainMax '' uplinkEllipsoidEq))⁻¹`. -/
theorem sInf_uplinkRayleighMax_eq [NeZero K] [Fintype ι] {Q_tilde : Matrix ι ι ℂ}
    (hQ : Q_tilde.PosDef) (h_UL : Fin K → ι → ℂ)
    (hex : ∃ m₀ : ι → ℂ, ∀ k, star m₀ ⬝ᵥ h_UL k ≠ 0) :
    sInf (uplinkRayleighMax Q_tilde h_UL '' {m : ι → ℂ | ∀ k, star m ⬝ᵥ h_UL k ≠ 0}) =
      -(sInf (uplinkNegGainMax h_UL '' uplinkEllipsoidEq Q_tilde))⁻¹ := by
  classical
  let U : Set (ι → ℂ) := {m | ∀ k, star m ⬝ᵥ h_UL k ≠ 0}
  let E : Set (ι → ℂ) := uplinkEllipsoidEq Q_tilde
  obtain ⟨m₀, hm₀⟩ := hex
  have hm₀0 : m₀ ≠ 0 := fun h0 ↦ by have := hm₀ 0; simp [h0] at this
  have hm₀_ell : normalizeToEllipsoid Q_tilde m₀ ∈ E := normalizeToEllipsoid_mem hQ hm₀0
  have hm₀_neg : uplinkNegGainMax h_UL (normalizeToEllipsoid Q_tilde m₀) < 0 :=
    (uplinkNegGainMax_lt_zero_iff h_UL _).mpr (normalizeToEllipsoid_dotProduct_ne_zero hQ hm₀)
  have hU_bdd : BddBelow (uplinkRayleighMax Q_tilde h_UL '' U) := by
    refine ⟨0, ?_⟩; rintro _ ⟨m, -, rfl⟩
    rw [uplinkRayleighMax_apply]
    exact le_trans
      (div_nonneg (Complex.nonneg_iff.mp (hQ.posSemidef.dotProduct_mulVec_nonneg m)).1
        (sq_nonneg ‖star m ⬝ᵥ h_UL (0 : Fin K)‖))
      (Finset.le_sup' (fun k ↦ (star m ⬝ᵥ Q_tilde *ᵥ m).re / ‖star m ⬝ᵥ h_UL k‖ ^ 2)
        (Finset.mem_univ (0 : Fin K)))
  have hE_bdd : BddBelow (uplinkNegGainMax h_UL '' E) := by
    refine ⟨-(star (h_UL 0) ⬝ᵥ Q_tilde⁻¹ *ᵥ h_UL 0).re, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact cs_bound_uplinkNegGainMax hQ h_UL (le_of_eq hm)
  let v32 := sInf (uplinkRayleighMax Q_tilde h_UL '' U)
  let v33 := sInf (uplinkNegGainMax h_UL '' E)
  have hv33_lt : v33 < 0 :=
    lt_of_le_of_lt (csInf_le hE_bdd ⟨_, hm₀_ell, rfl⟩) hm₀_neg
  have hv32_ge : -v33⁻¹ ≤ v32 := by
    refine le_csInf ⟨_, ⟨m₀, hm₀, rfl⟩⟩ ?_; rintro _ ⟨m, hm, rfl⟩
    have hm0 : m ≠ 0 := fun h0 ↦ by have := hm 0; simp [h0] at this
    have hmn_neg : uplinkNegGainMax h_UL (normalizeToEllipsoid Q_tilde m) < 0 :=
      (uplinkNegGainMax_lt_zero_iff h_UL _).mpr (normalizeToEllipsoid_dotProduct_ne_zero hQ hm)
    rw [uplinkRayleighMax_eq_inv_neg_normalized hQ h_UL hm]
    exact inv_neg_antitone_lt hv33_lt hmn_neg (csInf_le hE_bdd ⟨_, normalizeToEllipsoid_mem hQ hm0,
      rfl⟩)
  have hv32_pos : 0 < v32 := lt_of_lt_of_le (neg_pos.mpr (inv_lt_zero.mpr hv33_lt)) hv32_ge
  have hv33_ge : -v32⁻¹ ≤ v33 := by
    refine le_csInf ⟨_, ⟨_, hm₀_ell, rfl⟩⟩ ?_; rintro _ ⟨m, hm, rfl⟩
    by_cases hm_ok : m ∈ U
    · have hle : v32 ≤ uplinkRayleighMax Q_tilde h_UL m := csInf_le hU_bdd ⟨m, hm_ok, rfl⟩
      rw [uplinkRayleighMax_eq_inv_neg_uplinkNegGainMax Q_tilde h_UL hm hm_ok] at hle
      exact le_inv_neg_of_inv_neg_le ((uplinkNegGainMax_lt_zero_iff h_UL m).mpr hm_ok) hv32_pos hle
    · linarith [uplinkNegGainMax_nonneg_of_zero_dot hm_ok, inv_pos.mpr hv32_pos]
  exact le_antisymm (inv_neg_le_of_le_inv_neg hv33_lt hv32_pos hv33_ge) hv32_ge

/-- Relaxation tightness `(33) → (34)`: `sInf` of `uplinkNegGainMax` on `uplinkEllipsoidLe`
equals `sInf` on `uplinkEllipsoidEq`. -/
theorem sInf_uplinkNegGainMax_ellipsoidLe_eq [NeZero K] [Fintype ι] [Nonempty ι]
    {Q_tilde : Matrix ι ι ℂ} (hQ : Q_tilde.PosDef) (h_UL : Fin K → ι → ℂ) :
    sInf (uplinkNegGainMax h_UL '' uplinkEllipsoidLe Q_tilde) =
      sInf (uplinkNegGainMax h_UL '' uplinkEllipsoidEq Q_tilde) := by
  classical
  let e₀ : ι → ℂ := fun _ ↦ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 (Classical.arbitrary ι)
  let m₁ := normalizeToEllipsoid Q_tilde e₀
  have hm₁_ell : m₁ ∈ uplinkEllipsoidEq Q_tilde := normalizeToEllipsoid_mem hQ he₀_ne
  have hLe_bdd : BddBelow (uplinkNegGainMax h_UL '' uplinkEllipsoidLe Q_tilde) :=
    ⟨-(star (h_UL 0) ⬝ᵥ Q_tilde⁻¹ *ᵥ h_UL 0).re,
      by rintro _ ⟨m, hm, rfl⟩; exact cs_bound_uplinkNegGainMax hQ h_UL hm⟩
  have hEq_sub : uplinkEllipsoidEq Q_tilde ⊆ uplinkEllipsoidLe Q_tilde := fun _ hm ↦ le_of_eq hm
  refine le_antisymm (csInf_le_csInf hLe_bdd ⟨_, ⟨m₁, hm₁_ell, rfl⟩⟩ (Set.image_mono hEq_sub)) ?_
  refine le_csInf ⟨_, ⟨m₁, hEq_sub hm₁_ell, rfl⟩⟩ ?_; rintro _ ⟨m, hm, rfl⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hm₁_le0 : uplinkNegGainMax h_UL m₁ ≤ 0 :=
      Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ neg_nonpos.mpr (sq_nonneg _)
    have hm0_val : uplinkNegGainMax h_UL 0 = 0 := by simp [uplinkNegGainMax_apply]
    exact (csInf_le (hLe_bdd.mono (Set.image_mono hEq_sub)) ⟨m₁, hm₁_ell, rfl⟩).trans
      (hm₁_le0.trans_eq hm0_val.symm)
  · have hτ : 0 < (star m ⬝ᵥ Q_tilde *ᵥ m).re := hQ.re_dotProduct_pos hm0
    rw [mem_uplinkEllipsoidLe] at hm
    have hneg_le0 : uplinkNegGainMax h_UL m ≤ 0 :=
      Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ neg_nonpos.mpr (sq_nonneg _)
    have hinv_ge : 1 ≤ ((star m ⬝ᵥ Q_tilde *ᵥ m).re)⁻¹ := (one_le_inv₀ hτ).mpr hm
    have hscale : uplinkNegGainMax h_UL (normalizeToEllipsoid Q_tilde m) =
        ((star m ⬝ᵥ Q_tilde *ᵥ m).re)⁻¹ * uplinkNegGainMax h_UL m := by
      rw [normalizeToEllipsoid_def, uplinkNegGainMax_smul, inv_pow, Real.sq_sqrt hτ.le]
    exact (csInf_le (hLe_bdd.mono (Set.image_mono hEq_sub))
      ⟨_, normalizeToEllipsoid_mem hQ hm0, rfl⟩).trans (by rw [hscale]; nlinarith)

/-- Any minimizer of Problem `(34)` achieving strictly negative objective (guaranteed whenever
`∃ m₀, ∀ k, m₀ᴴ h_k ≠ 0`) lies on the unit ellipsoid boundary `uplinkEllipsoidEq Q_tilde`
(`eq_one_of_isMinOn_uplinkNegGainMax`). -/
theorem eq_one_of_isMinOn_uplinkNegGainMax [NeZero K] [Fintype ι] {Q_tilde : Matrix ι ι ℂ}
    (hQ : Q_tilde.PosDef) (h_UL : Fin K → ι → ℂ)
    (hex : ∃ m₀ : ι → ℂ, ∀ k, star m₀ ⬝ᵥ h_UL k ≠ 0) {m_star : ι → ℂ}
    (hm_le : m_star ∈ uplinkEllipsoidLe Q_tilde)
    (hmin : IsMinOn (uplinkNegGainMax h_UL) (uplinkEllipsoidLe Q_tilde) m_star) :
    (star m_star ⬝ᵥ Q_tilde *ᵥ m_star).re = 1 := by
  obtain ⟨m₀, hm₀⟩ := hex
  have hm₀0 : m₀ ≠ 0 := fun h0 ↦ by have := hm₀ 0; simp [h0] at this
  have hstar_neg : uplinkNegGainMax h_UL m_star < 0 :=
    lt_of_le_of_lt (hmin (le_of_eq (normalizeToEllipsoid_mem hQ hm₀0)))
      ((uplinkNegGainMax_lt_zero_iff h_UL _).mpr (normalizeToEllipsoid_dotProduct_ne_zero hQ hm₀))
  have hm_ne : m_star ≠ 0 := fun h0 ↦ by
    have : uplinkNegGainMax h_UL m_star = 0 := by simp [h0, uplinkNegGainMax_apply]
    linarith
  have hτ : 0 < (star m_star ⬝ᵥ Q_tilde *ᵥ m_star).re := hQ.re_dotProduct_pos hm_ne
  rw [mem_uplinkEllipsoidLe] at hm_le
  by_contra hne
  have hinv_gt : 1 < ((star m_star ⬝ᵥ Q_tilde *ᵥ m_star).re)⁻¹ :=
    (one_lt_inv₀ hτ).mpr (lt_of_le_of_ne hm_le hne)
  have hscale : uplinkNegGainMax h_UL (normalizeToEllipsoid Q_tilde m_star) =
      ((star m_star ⬝ᵥ Q_tilde *ᵥ m_star).re)⁻¹ * uplinkNegGainMax h_UL m_star := by
    rw [normalizeToEllipsoid_def, uplinkNegGainMax_smul, inv_pow, Real.sq_sqrt hτ.le]
  exact not_lt_of_ge (hmin (le_of_eq (normalizeToEllipsoid_mem hQ hm_ne)))
    (by rw [hscale]; nlinarith)

/-- Complex-to-real coordinate stacking `\tilde{m} = [Re(m)ᵀ Im(m)ᵀ]ᵀ` (`cran4vfl.tex:759`). -/
def realifyVec (m : ι → ℂ) : ι ⊕ ι → ℝ := Sum.elim (fun p ↦ (m p).re) (fun p ↦ (m p).im)

theorem realifyVec_def (m : ι → ℂ) :
    realifyVec m = Sum.elim (fun p ↦ (m p).re) (fun p ↦ (m p).im) := by rfl

@[simp, grind =]
theorem realifyVec_apply_inl (m : ι → ℂ) (p : ι) : realifyVec m (Sum.inl p) = (m p).re := by rfl

@[simp, grind =]
theorem realifyVec_apply_inr (m : ι → ℂ) (p : ι) : realifyVec m (Sum.inr p) = (m p).im := by rfl

/-- `ℝ`-linear equivalence `(ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ)` implementing `realifyVec`. -/
noncomputable def realifyVecEquiv (ι : Type*) : (ι → ℂ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun := realifyVec
  invFun v p := ⟨v (Sum.inl p), v (Sum.inr p)⟩
  left_inv m := by ext p; rfl
  right_inv v := by ext x; cases x <;> rfl
  map_add' x y := by ext p; cases p <;> simp
  map_smul' c x := by ext p; cases p <;> simp

@[simp]
theorem realifyVecEquiv_apply (m : ι → ℂ) : realifyVecEquiv ι m = realifyVec m := by rfl

@[simp]
theorem realifyVecEquiv_symm_apply (v : ι ⊕ ι → ℝ) (p : ι) :
    (realifyVecEquiv ι).symm v p = ⟨v (Sum.inl p), v (Sum.inr p)⟩ := by rfl

/-- Realified negative rank-one channel matrix `\tilde{H}_k` in `(35b)` (`cran4vfl.tex:760–763`). -/
noncomputable def uplinkRealChannelMat (h_k : ι → ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  -(vecMulVec h_k (star h_k)).realify

theorem uplinkRealChannelMat_def (h_k : ι → ℂ) :
    uplinkRealChannelMat h_k = -(vecMulVec h_k (star h_k)).realify := by rfl

theorem uplinkRealChannelMat_isSymm [Finite ι] (h_k : ι → ℂ) :
    (uplinkRealChannelMat h_k).IsSymm := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [uplinkRealChannelMat_def]
  exact (Matrix.posSemidef_vecMulVec_self_star h_k).isHermitian.isSymm_realify.neg

theorem neg_uplinkRealChannelMat_posSemidef [Finite ι] (h_k : ι → ℂ) :
    (-uplinkRealChannelMat h_k).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [uplinkRealChannelMat_def, neg_neg]
  exact Matrix.posSemidef_realify_iff.mpr (Matrix.posSemidef_vecMulVec_self_star h_k)

/-- Exact quadratic identity `(35b)` (`dotProduct_realify_neg_vecMulVec`):
`realifyVec m ⬝ᵥ uplinkRealChannelMat h_k *ᵥ realifyVec m = -‖mᴴ h_k‖^2`. -/
theorem dotProduct_realify_neg_vecMulVec [Fintype ι] (h_k m : ι → ℂ) :
    realifyVec m ⬝ᵥ uplinkRealChannelMat h_k *ᵥ realifyVec m = -(‖star m ⬝ᵥ h_k‖ ^ 2) := by
  rw [uplinkRealChannelMat_def, Matrix.neg_mulVec, dotProduct_neg]
  have hre : realifyVec m ⬝ᵥ (vecMulVec h_k (star h_k)).realify *ᵥ realifyVec m =
      (star m ⬝ᵥ (vecMulVec h_k (star h_k)) *ᵥ m).re := by
    simpa [realifyVec_def] using Matrix.dotProduct_realify_mulVec (vecMulVec h_k (star h_k)) m
  have hmul : vecMulVec h_k (star h_k) *ᵥ m = (star h_k ⬝ᵥ m) • h_k := by
    ext i
    simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, mul_comm (h_k i)]
  have hconj : star h_k ⬝ᵥ m = star (star m ⬝ᵥ h_k) := by simp [dotProduct, mul_comm]
  rw [hre, hmul, dotProduct_smul, smul_eq_mul, mul_comm, hconj, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Realified quadratic form identity `(35c)`:
`realifyVec m ⬝ᵥ Q_tilde.realify *ᵥ realifyVec m = Re(mᴴ Q_tilde m)`. -/
theorem dotProduct_realifyVec_mulVec [Fintype ι] (Q_tilde : Matrix ι ι ℂ) (m : ι → ℂ) :
    realifyVec m ⬝ᵥ Q_tilde.realify *ᵥ realifyVec m = (star m ⬝ᵥ Q_tilde *ᵥ m).re := by
  simpa [realifyVec_def] using Matrix.dotProduct_realify_mulVec Q_tilde m

/-- Realified max-quadratic objective `max_k (m_rᵀ H_tilde_k m_r)` in `(36)`
(`cran4vfl.tex:772`). -/
def uplinkRealQuadMax [NeZero K] {γ : Type*} [Fintype γ] (H_tilde : Fin K → Matrix γ γ ℝ)
    (m_r : γ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ m_r ⬝ᵥ H_tilde k *ᵥ m_r

theorem uplinkRealQuadMax_def [NeZero K] {γ : Type*} [Fintype γ]
    (H_tilde : Fin K → Matrix γ γ ℝ) :
    uplinkRealQuadMax H_tilde =
      fun m_r ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ m_r ⬝ᵥ H_tilde k *ᵥ m_r := by rfl

@[simp, grind =]
theorem uplinkRealQuadMax_apply [NeZero K] {γ : Type*} [Fintype γ]
    (H_tilde : Fin K → Matrix γ γ ℝ) (m_r : γ → ℝ) :
    uplinkRealQuadMax H_tilde m_r =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ m_r ⬝ᵥ H_tilde k *ᵥ m_r := by rfl

/-- Realified feasible ellipsoid `{m_r | m_rᵀ Q' m_r ≤ 1}` in `(36)`–`(37)`. -/
def uplinkRealEllipsoidLe {γ : Type*} [Fintype γ] (Q' : Matrix γ γ ℝ) : Set (γ → ℝ) :=
  {m_r | m_r ⬝ᵥ Q' *ᵥ m_r ≤ 1}

theorem uplinkRealEllipsoidLe_def {γ : Type*} [Fintype γ] (Q' : Matrix γ γ ℝ) :
    uplinkRealEllipsoidLe Q' = {m_r | m_r ⬝ᵥ Q' *ᵥ m_r ≤ 1} := by rfl

@[simp, grind =]
theorem mem_uplinkRealEllipsoidLe {γ : Type*} [Fintype γ] (Q' : Matrix γ γ ℝ) (m_r : γ → ℝ) :
    m_r ∈ uplinkRealEllipsoidLe Q' ↔ m_r ⬝ᵥ Q' *ᵥ m_r ≤ 1 := by rfl

/-- Exact objective equivalence between `(34)` and `(36)`. -/
theorem uplinkRealQuadMax_realifyVec [NeZero K] [Fintype ι] (h_UL : Fin K → ι → ℂ) (m : ι → ℂ) :
    uplinkRealQuadMax (fun k ↦ uplinkRealChannelMat (h_UL k)) (realifyVec m) =
      uplinkNegGainMax h_UL m := by
  simp only [uplinkRealQuadMax_apply, uplinkNegGainMax_apply]
  congr 1; ext k; exact dotProduct_realify_neg_vecMulVec (h_UL k) m

/-- Exact feasible-set equivalence between `(34)` and `(36)`. -/
theorem realifyVec_mem_uplinkRealEllipsoidLe_iff [Fintype ι] (Q_tilde : Matrix ι ι ℂ)
    (m : ι → ℂ) :
    realifyVec m ∈ uplinkRealEllipsoidLe Q_tilde.realify ↔ m ∈ uplinkEllipsoidLe Q_tilde := by
  simp only [mem_uplinkRealEllipsoidLe, mem_uplinkEllipsoidLe, dotProduct_realifyVec_mulVec]

/-- Minimizer equivalence between complex Problem `(34)` and real Problem `(36)`. -/
theorem isMinOn_uplinkNegGainMax_iff_real [NeZero K] [Fintype ι] (Q_tilde : Matrix ι ι ℂ)
    (h_UL : Fin K → ι → ℂ) (m_star : ι → ℂ) :
    IsMinOn (uplinkNegGainMax h_UL) (uplinkEllipsoidLe Q_tilde) m_star ↔
      IsMinOn (uplinkRealQuadMax (fun k ↦ uplinkRealChannelMat (h_UL k)))
        (uplinkRealEllipsoidLe Q_tilde.realify) (realifyVec m_star) := by
  constructor
  · intro hmin m_r hm_r
    let m := (realifyVecEquiv ι).symm m_r
    have hm_eq : realifyVec m = m_r := (realifyVecEquiv ι).apply_symm_apply m_r
    have hle := hmin (by rwa [← realifyVec_mem_uplinkRealEllipsoidLe_iff, hm_eq])
    change uplinkNegGainMax h_UL m_star ≤ uplinkNegGainMax h_UL m at hle
    rwa [← uplinkRealQuadMax_realifyVec, ← uplinkRealQuadMax_realifyVec, hm_eq] at hle
  · intro hmin m hm_ell
    have hle := hmin ((realifyVec_mem_uplinkRealEllipsoidLe_iff Q_tilde m).mpr hm_ell)
    change uplinkRealQuadMax (fun k ↦ uplinkRealChannelMat (h_UL k)) (realifyVec m_star) ≤
      uplinkRealQuadMax (fun k ↦ uplinkRealChannelMat (h_UL k)) (realifyVec m) at hle
    rwa [uplinkRealQuadMax_realifyVec, uplinkRealQuadMax_realifyVec] at hle

end UplinkReformulations

end Papers.arxiv_2305_06279
