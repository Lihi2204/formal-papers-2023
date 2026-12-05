module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Sébastien Brouillon, Andrea Martin,
   John Lygeros, Florian Dörfler, Giancarlo Ferrari Trecate, "Distributionally robust
   infinite-horizon control: from a pool of samples to the design of dependable controllers",
   arXiv:2312.07324, https://arxiv.org/abs/2312.07324. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07324.Defs
public import Papers.arxiv_2312_07324.ShadowCost

/-!
# Quadratic Distributionally Robust Optimization Reformulations (`arXiv:2312.07324`)

Formalizes the quadratic Wasserstein DRO dual and SDP reformulations of Brouillon et al.
(`arXiv:2312.07324`) under standard Lean axioms inside `namespace Papers.arxiv_2312_07324`:

* **Proposition 10** (`prop:quad_dro_prob_is_limit_linear`, Eq. (28)): `prop10Inner`,
  `Prop10DualFeasible`, weak duality `prop10_quadRisk_le_sInf`, and exactness when
  `maxEigenvalue Q ≤ lamStar` or `maxEigenvalue Q ≤ shadowCost`.
* **Lemma 3** (`coro:quad_dro_prob_is_limit_linear`, Eq. (19)): `QuadDROSDPFeasible`,
  `lemma3_exists_sdp_of_posSemidef_sub`, weak duality `lemma3_quadRisk_le_sInf`, and exactness
  under dual-multiplier, shadow-cost, and Proposition 2 boundary-distance conditions.
* **Corollary 4** (`cor_drinc_cost`, Eq. (20)): `UnboundedQuadDROFeasible`, unbounded exactness
  `cor4_unbounded_quadRisk_eq_sInf`, and equivalence `cor4_sdpFeasible_iff_unbounded_of_zero`
  when `H = 0` and `h = 0`.
* **Non-vacuity witness**: `exists_lemma3_nonvacuous_witness` on an anisotropic 2D polytope.
-/

open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory Optimization

public section

namespace Papers.arxiv_2312_07324

section SharedHelpers

private lemma wassersteinBall_eq_transportAmbiguityBall {nH d N : ℕ}
    (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    transportAmbiguityBall
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) ε =
      wassersteinBall H h ξHat ε := by
  have hball := transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall
    (Ξ := EuclideanSpace ℝ (Fin d)) (p := 2) (by norm_num) (by simp)
    (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) hε
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show ε ^ (2⁻¹ : ℝ) = Real.sqrt ε by rw [Real.sqrt_eq_rpow, one_div]] at hball
  rwa [← wassersteinBall_def] at hball

private lemma norm_sq_euclidean {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ^ 2 = ξ.ofLp ⬝ᵥ ξ.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

private lemma norm_sub_sq_euclidean {d : ℕ} (ξ ξi : EuclideanSpace ℝ (Fin d)) :
    ‖ξ - ξi‖ ^ 2 = (ξ.ofLp - ξi.ofLp) ⬝ᵥ (ξ.ofLp - ξi.ofLp) := by
  rw [norm_sq_euclidean]
  rfl

private lemma quadRisk_le_of_pointwise_bound {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {s : Fin N → ℝ}
    (hpt : ∀ i, ∀ ξ ∈ polyhedralSupport H h,
      ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lam * ‖ξ - ξHat i‖ ^ 2 ≤ s i) :
    quadRisk H h ξHat ε Q ≤ lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp
  have hlam_mem : lam ∈ quadWassersteinDualFeasible (polyhedralSupport H h) ξHat
      (fun _ ↦ (1 : ℝ) / N) f := by
    refine ⟨hlam, fun i _ ↦ ⟨s i, ?_⟩⟩
    rintro _ ⟨ξ, hξm, rfl⟩
    exact hpt i ξ hξm
  have hobj_le : quadWassersteinDualObj (polyhedralSupport H h) ξHat (fun _ ↦ (1 : ℝ) / N) ε f lam ≤
      lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i := by
    rw [quadWassersteinDualObj_apply, Finset.mul_sum]
    gcongr with i _
    refine csSup_le ⟨_, ξHat i, hξ i, rfl⟩ ?_
    rintro _ ⟨ξ, hξm, rfl⟩
    exact hpt i ξ hξm
  rw [quadRisk_def]
  refine (csSup_le ((wassersteinBall_nonempty hN hξ hε).image _) ?_).trans hobj_le
  rintro _ ⟨Q', hQ', rfl⟩
  have hQ'_t : Q' ∈ transportAmbiguityBall
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
      (polyhedralSupport H h) (finiteProbMeasure ξHat (fun _ ↦ (1 : ℝ) / N)) ε := by
    rw [← empiricalNoiseMeasure_def, wassersteinBall_eq_transportAmbiguityBall H h ξHat hε]
    exact hQ'
  have hint : Integrable f Q' := integrable_of_mem_wassersteinBall_of_quadGrowth hN hε hQ'
    (measurable_quadForm Q) (C₁ := 0) (C₂ := ∑ i, ∑ j, |Q i j|)
    (fun ξ _ ↦ by simpa using quadForm_abs_le_opNorm_norm_sq Q ξ)
  exact integral_le_quadWassersteinDualObj (isWeightVec_uniform hN) hε hQ'_t hint hlam_mem

private lemma exists_dualOpt_ge_shadowCost {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 < ε) (Q : Matrix (Fin d) (Fin d) ℝ) :
    ∃ lamStar : ℝ,
      lamStar ∈ quadWassersteinDualFeasible (polyhedralSupport H h) ξHat
        (fun _ ↦ (1 : ℝ) / N) (fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp) ∧
      quadWassersteinDualObj (polyhedralSupport H h) ξHat (fun _ ↦ (1 : ℝ) / N) ε
        (fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp) lamStar = quadRisk H h ξHat ε Q ∧
      shadowCost H h ξHat ε Q ≤ lamStar := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp
  obtain ⟨lamStar, hlam_mem, _, hatt⟩ := exists_isLeast_quadWassersteinDualObj_of_pos hξ
    (isWeightVec_uniform hN) hε (measurable_quadForm Q) (C₁ := 0) (C₂ := ∑ i, ∑ j, |Q i j|)
    (fun ξ _ ↦ by simpa using quadForm_abs_le_opNorm_norm_sq Q ξ)
  have hatt_risk : quadWassersteinDualObj (polyhedralSupport H h) ξHat (fun _ ↦ (1 : ℝ) / N) ε
      f lamStar = quadRisk H h ξHat ε Q := by
    rw [quadRisk_def, ← wassersteinBall_eq_transportAmbiguityBall H h ξHat hε.le,
      empiricalNoiseMeasure_def]
    exact hatt
  refine ⟨lamStar, hlam_mem, hatt_risk, ?_⟩
  rw [shadowCost_apply]
  refine csSup_le ⟨_, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨Δε, hΔε, rfl⟩
  have hΔ : 0 < Δε := hΔε
  have hslope := quadWasserstein_slope_le_of_dual_attained hξ (isWeightVec_uniform hN) hε.le hΔ
    (fun Q' hQ' ↦ integrable_of_mem_quadTransportBall_of_quadGrowth (isWeightVec_uniform hN) hQ'
      (measurable_quadForm Q) (C₁ := 0) (C₂ := ∑ i, ∑ j, |Q i j|)
      (fun ξ _ ↦ by simpa using quadForm_abs_le_opNorm_norm_sq Q ξ))
    hlam_mem hatt
  have hrisk_eq : ∀ ε' : ℝ, 0 ≤ ε' → sSup ((fun Q' ↦ ∫ ξ, f ξ ∂Q') ''
      transportAmbiguityBall
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (polyhedralSupport H h) (finiteProbMeasure ξHat (fun _ ↦ (1 : ℝ) / N)) ε') =
      quadRisk H h ξHat ε' Q := fun ε' hε' ↦ by
    rw [quadRisk_def, ← wassersteinBall_eq_transportAmbiguityBall H h ξHat hε',
      empiricalNoiseMeasure_def]
  rwa [hrisk_eq (ε + Δε) (by linarith), hrisk_eq ε hε.le] at hslope

private lemma innerQuad_eq_neg_qpObj {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (ξi ξ : EuclideanSpace ℝ (Fin d)) :
    ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lam * ‖ξ - ξi‖ ^ 2 =
      -qpObj ((2 : ℝ) • (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q)) (-(2 * lam) • ξi.ofLp) ξ.ofLp -
        lam * ‖ξi‖ ^ 2 := by
  rw [qpObj_def, norm_sub_sq_euclidean, norm_sq_euclidean]
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm ξ.ofLp ξi.ofLp]
  ring

private lemma exists_inner_qp_kkt {nH d : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    (hne : (polyhedralSupport H h).Nonempty) (hb : Bornology.IsBounded (polyhedralSupport H h))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (lam : ℝ)
    (ξi : EuclideanSpace ℝ (Fin d)) :
    ∃ (ξStar : EuclideanSpace ℝ (Fin d)) (ψ : Fin nH → ℝ),
      ξStar ∈ polyhedralSupport H h ∧
      (∀ k, 0 ≤ ψ k) ∧
      (∀ k, ψ k * ((H *ᵥ ξStar.ofLp) k - h k) = 0) ∧
      (2 : ℝ) • ((lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) *ᵥ ξStar.ofLp) =
        (2 * lam) • ξi.ofLp - Hᵀ *ᵥ ψ ∧
      ξStar.ofLp ⬝ᵥ Q *ᵥ ξStar.ofLp - lam * ‖ξStar - ξi‖ ^ 2 =
        sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lam * ‖ξ - ξi‖ ^ 2) '' polyhedralSupport H h) := by
  let M : Matrix (Fin d) (Fin d) ℝ := lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q
  let Hqp : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • M
  let gqp : Fin d → ℝ := -(2 * lam) • ξi.ofLp
  have hcomp : IsCompact (polyhedralSupport H h) := isCompact_polyhedralSupport_of_isBounded hb
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ qpObj Hqp gqp ξ.ofLp) :=
    (continuous_qpObj Hqp gqp).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  obtain ⟨ξStar, hξStar_mem, hξStar_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hopt : IsQPPrimalOpt Hqp gqp H h ξStar.ofLp := by
    rw [isQPPrimalOpt_iff]
    refine ⟨fun k ↦ (mem_polyhedralSupport_iff.mp hξStar_mem) k, fun q hq ↦ ?_⟩
    have hq_mem : WithLp.toLp 2 q ∈ polyhedralSupport H h :=
      mem_polyhedralSupport_iff.mpr fun k ↦ isQPFeasible_iff.mp hq k
    exact hξStar_min hq_mem
  have hHqp_symm : Hqp.IsSymm := ((Matrix.isSymm_one.smul lam).sub hQ).smul 2
  obtain ⟨ψ, hkkt⟩ := exists_isQPKKT_of_isQPPrimalOpt hHqp_symm hopt
  have hstat : (2 : ℝ) • (M *ᵥ ξStar.ofLp) = (2 * lam) • ξi.ofLp - Hᵀ *ᵥ ψ := by
    have hs := hkkt.stationarity
    ext j
    have hsj := congrFun hs j
    simp only [Hqp, gqp, Pi.add_apply, Pi.zero_apply, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, neg_mul, Pi.sub_apply] at hsj ⊢
    linarith
  have hsup : ξStar.ofLp ⬝ᵥ Q *ᵥ ξStar.ofLp - lam * ‖ξStar - ξi‖ ^ 2 =
      sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lam * ‖ξ - ξi‖ ^ 2) '' polyhedralSupport H h) := by
    refine le_antisymm ?_ (csSup_le (hne.image _) ?_)
    · refine le_csSup ⟨ξStar.ofLp ⬝ᵥ Q *ᵥ ξStar.ofLp - lam * ‖ξStar - ξi‖ ^ 2, ?_⟩
        ⟨ξStar, hξStar_mem, rfl⟩
      rintro _ ⟨ξ, hξm, rfl⟩
      dsimp only
      have hmin : qpObj ((2 : ℝ) • (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q))
          (-(2 * lam) • ξi.ofLp) ξStar.ofLp ≤
          qpObj ((2 : ℝ) • (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q))
            (-(2 * lam) • ξi.ofLp) ξ.ofLp := hξStar_min hξm
      rw [innerQuad_eq_neg_qpObj, innerQuad_eq_neg_qpObj]
      linarith
    · rintro _ ⟨ξ, hξm, rfl⟩
      dsimp only
      have hmin : qpObj ((2 : ℝ) • (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q))
          (-(2 * lam) • ξi.ofLp) ξStar.ofLp ≤
          qpObj ((2 : ℝ) • (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q))
            (-(2 * lam) • ξi.ofLp) ξ.ofLp := hξStar_min hξm
      rw [innerQuad_eq_neg_qpObj, innerQuad_eq_neg_qpObj]
      linarith
  exact ⟨ξStar, ψ, hξStar_mem, hkkt.lam_nonneg, hkkt.comp_slack, hstat, hsup⟩

private lemma transpose_mulVec_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose Aᵀ u, Matrix.transpose_transpose]

private lemma symm_mulVec_dotProduct {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (u v : Fin d → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  simpa [hA.eq] using transpose_mulVec_dotProduct A u v

private lemma posSemidef_sub_inv_mul_self {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (hsub : (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).PosSemidef) :
    (Q - lam⁻¹ • (Q * Q)).PosSemidef := by
  let R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Q
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hR_symm : R.IsSymm := hR_psd.isHermitian.isSymm
  have hRR : R * R = Q := by
    simpa [R, hR_symm.eq] using hQ.sqrt_mul_transpose_sqrt
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hQQ_symm : (Q * Q).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hQsymm.apply j k, hQsymm.apply k i, mul_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm (hQsymm.sub (hQQ_symm.smul lam⁻¹)), fun x ↦ ?_⟩
  let y : Fin d → ℝ := R *ᵥ x
  have hy_quad : x ⬝ᵥ (Q - lam⁻¹ • (Q * Q)) *ᵥ x =
      lam⁻¹ * (y ⬝ᵥ (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) *ᵥ y) := by
    have h1 : x ⬝ᵥ Q *ᵥ x = y ⬝ᵥ y := by
      rw [← hRR, ← Matrix.mulVec_mulVec, ← symm_mulVec_dotProduct hR_symm]
    have h2 : x ⬝ᵥ (Q * Q) *ᵥ x = y ⬝ᵥ Q *ᵥ y := by
      calc x ⬝ᵥ (Q * Q) *ᵥ x
          = x ⬝ᵥ (R * (Q * R)) *ᵥ x := by
              rw [← hRR, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = y ⬝ᵥ (Q * R) *ᵥ x := by
              rw [← Matrix.mulVec_mulVec, ← symm_mulVec_dotProduct hR_symm]
        _ = y ⬝ᵥ Q *ᵥ y := by rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2]
    field_simp [hlam.ne']
  rw [star_trivial, hy_quad]
  exact mul_nonneg (inv_nonneg.mpr hlam.le) (by simpa using hsub.dotProduct_mulVec_nonneg y)

end SharedHelpers

section Proposition10

/-- Inner objective of Proposition 10 (`arXiv:2312.07324`, Eq. (28)). -/
noncomputable def prop10Inner {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (ξi : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (κ : Fin nH → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(ξ.ofLp ⬝ᵥ (Q - lam⁻¹ • (Q * Q)) *ᵥ ξ.ofLp) +
    2 * (ξ.ofLp ⬝ᵥ Q *ᵥ ξi.ofLp) +
    (1 / (4 * lam)) * (κ ⬝ᵥ (H * Hᵀ) *ᵥ κ) -
    lam⁻¹ * (ξ.ofLp ⬝ᵥ (Q * Hᵀ) *ᵥ κ) +
    (h - H *ᵥ ξi.ofLp) ⬝ᵥ κ

/-- Definitional unfolding of `prop10Inner`. -/
theorem prop10Inner_def {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (ξi : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (κ : Fin nH → ℝ) :
    prop10Inner H h Q ξi lam κ = fun ξ : EuclideanSpace ℝ (Fin d) ↦
      -(ξ.ofLp ⬝ᵥ (Q - lam⁻¹ • (Q * Q)) *ᵥ ξ.ofLp) +
        2 * (ξ.ofLp ⬝ᵥ Q *ᵥ ξi.ofLp) +
        (1 / (4 * lam)) * (κ ⬝ᵥ (H * Hᵀ) *ᵥ κ) -
        lam⁻¹ * (ξ.ofLp ⬝ᵥ (Q * Hᵀ) *ᵥ κ) +
        (h - H *ᵥ ξi.ofLp) ⬝ᵥ κ := by
  ext ξ; simp only [prop10Inner]

/-- Evaluation formula for `prop10Inner`. -/
@[simp]
theorem prop10Inner_apply {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (ξi : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (κ : Fin nH → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    prop10Inner H h Q ξi lam κ ξ =
      -(ξ.ofLp ⬝ᵥ (Q - lam⁻¹ • (Q * Q)) *ᵥ ξ.ofLp) +
        2 * (ξ.ofLp ⬝ᵥ Q *ᵥ ξi.ofLp) +
        (1 / (4 * lam)) * (κ ⬝ᵥ (H * Hᵀ) *ᵥ κ) -
        lam⁻¹ * (ξ.ofLp ⬝ᵥ (Q * Hᵀ) *ᵥ κ) +
        (h - H *ᵥ ξi.ofLp) ⬝ᵥ κ := by
  simp only [prop10Inner]

/-- Dual feasibility predicate of Proposition 10 (`arXiv:2312.07324`, Eq. (28)). -/
def Prop10DualFeasible {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (s : Fin N → ℝ) (κ : Fin N → Fin nH → ℝ) : Prop :=
  0 < lam ∧ (∀ i k, 0 ≤ κ i k) ∧
    ∀ i, ∀ ξ ∈ polyhedralSupport H h, prop10Inner H h Q (ξHat i) lam (κ i) ξ ≤ s i

/-- Definitional unfolding of `Prop10DualFeasible`. -/
theorem prop10DualFeasible_def {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (s : Fin N → ℝ) (κ : Fin N → Fin nH → ℝ) :
    Prop10DualFeasible H h ξHat Q lam s κ =
      (0 < lam ∧ (∀ i k, 0 ≤ κ i k) ∧
        ∀ i, ∀ ξ ∈ polyhedralSupport H h, prop10Inner H h Q (ξHat i) lam (κ i) ξ ≤ s i) := by
  simp only [Prop10DualFeasible]

/-- Characterization of `Prop10DualFeasible`. -/
@[simp]
theorem prop10DualFeasible_iff {nH d N : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {Q : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    {s : Fin N → ℝ} {κ : Fin N → Fin nH → ℝ} :
    Prop10DualFeasible H h ξHat Q lam s κ ↔
      0 < lam ∧ (∀ i k, 0 ≤ κ i k) ∧
        ∀ i, ∀ ξ ∈ polyhedralSupport H h, prop10Inner H h Q (ξHat i) lam (κ i) ξ ≤ s i :=
  Iff.rfl

/-- Exact completion-of-squares identity relating `prop10Inner` to the Wasserstein inner
objective `ξᵀ Q ξ - lam ‖ξ - ξi‖²`. -/
theorem prop10Inner_sub_quadForm_eq {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (ξi : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) (κ : Fin nH → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    prop10Inner H h Q ξi lam κ ξ - (ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lam * ‖ξ - ξi‖ ^ 2) =
      lam⁻¹ * ((Q *ᵥ ξ.ofLp - (1 / 2 : ℝ) • (Hᵀ *ᵥ κ) - lam • (ξ.ofLp - ξi.ofLp)) ⬝ᵥ
        (Q *ᵥ ξ.ofLp - (1 / 2 : ℝ) • (Hᵀ *ᵥ κ) - lam • (ξ.ofLp - ξi.ofLp))) +
        (h - H *ᵥ ξ.ofLp) ⬝ᵥ κ := by
  have hq : (Q *ᵥ ξ.ofLp) ⬝ᵥ (Q *ᵥ ξ.ofLp) = ξ.ofLp ⬝ᵥ (Q * Q) *ᵥ ξ.ofLp := by
    rw [symm_mulVec_dotProduct hQ, Matrix.mulVec_mulVec]
  have hp : (Hᵀ *ᵥ κ) ⬝ᵥ (Hᵀ *ᵥ κ) = κ ⬝ᵥ (H * Hᵀ) *ᵥ κ := by
    rw [transpose_mulVec_dotProduct, Matrix.mulVec_mulVec]
  have hqp : (Q *ᵥ ξ.ofLp) ⬝ᵥ (Hᵀ *ᵥ κ) = ξ.ofLp ⬝ᵥ (Q * Hᵀ) *ᵥ κ := by
    rw [symm_mulVec_dotProduct hQ, Matrix.mulVec_mulVec]
  have hpq : (Hᵀ *ᵥ κ) ⬝ᵥ (Q *ᵥ ξ.ofLp) = ξ.ofLp ⬝ᵥ (Q * Hᵀ) *ᵥ κ := by
    rw [dotProduct_comm, hqp]
  have hqx₀ : (Q *ᵥ ξ.ofLp) ⬝ᵥ ξi.ofLp = ξ.ofLp ⬝ᵥ Q *ᵥ ξi.ofLp :=
    symm_mulVec_dotProduct hQ ξ.ofLp ξi.ofLp
  have hx₀q : ξi.ofLp ⬝ᵥ (Q *ᵥ ξ.ofLp) = ξ.ofLp ⬝ᵥ Q *ᵥ ξi.ofLp := by
    rw [dotProduct_comm, hqx₀]
  have hqx : (Q *ᵥ ξ.ofLp) ⬝ᵥ ξ.ofLp = ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp := dotProduct_comm _ _
  have hpx : (Hᵀ *ᵥ κ) ⬝ᵥ ξ.ofLp = (H *ᵥ ξ.ofLp) ⬝ᵥ κ := by
    rw [transpose_mulVec_dotProduct, dotProduct_comm]
  have hxp : ξ.ofLp ⬝ᵥ (Hᵀ *ᵥ κ) = (H *ᵥ ξ.ofLp) ⬝ᵥ κ := by
    rw [dotProduct_comm, hpx]
  have hpx₀ : (Hᵀ *ᵥ κ) ⬝ᵥ ξi.ofLp = (H *ᵥ ξi.ofLp) ⬝ᵥ κ := by
    rw [transpose_mulVec_dotProduct, dotProduct_comm]
  have hx₀p : ξi.ofLp ⬝ᵥ (Hᵀ *ᵥ κ) = (H *ᵥ ξi.ofLp) ⬝ᵥ κ := by
    rw [dotProduct_comm, hpx₀]
  have hx₀x : ξi.ofLp ⬝ᵥ ξ.ofLp = ξ.ofLp ⬝ᵥ ξi.ofLp := dotProduct_comm _ _
  rw [prop10Inner_apply, norm_sub_sq_euclidean]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hq, hp, hqp, hpq, hqx₀, hx₀q, hqx, hpx, hxp,
    hpx₀, hx₀p, hx₀x]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hlam_ne]
  ring

private lemma continuous_prop10Inner {nH d : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (ξi : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (κ : Fin nH → ℝ) :
    Continuous (prop10Inner H h Q ξi lam κ) := by
  have hof : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  have hdot : ∀ v : Fin d → ℝ, Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp ⬝ᵥ v) := by
    intro v
    have hsum : ∀ s : Finset (Fin d),
        Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ j ∈ s, ξ.ofLp j * v j) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp [continuous_const]
      | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact (((continuous_apply j).comp hof).mul continuous_const).add ih
    simpa [dotProduct] using hsum Finset.univ
  have hq : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ξ.ofLp ⬝ᵥ (Q - lam⁻¹ • (Q * Q)) *ᵥ ξ.ofLp) := by
    have hmul : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (Q - lam⁻¹ • (Q * Q)) *ᵥ ξ.ofLp) :=
      (Matrix.mulVecLin (Q - lam⁻¹ • (Q * Q))).continuous_of_finiteDimensional.comp hof
    have hsum : ∀ s : Finset (Fin d), Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ∑ j ∈ s, ξ.ofLp j * ((Q - lam⁻¹ • (Q * Q)) *ᵥ ξ.ofLp) j) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp [continuous_const]
      | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          exact (((continuous_apply j).comp hof).mul ((continuous_apply j).comp hmul)).add ih
    simpa [dotProduct] using hsum Finset.univ
  rw [prop10Inner_def]
  exact (((hq.neg.add (continuous_const.mul (hdot (Q *ᵥ ξi.ofLp)))).add continuous_const).sub
    (continuous_const.mul (hdot ((Q * Hᵀ) *ᵥ κ)))).add continuous_const

/-- Pointwise weak duality for Proposition 10: every dual-feasible tuple bounds `quadRisk`. -/
theorem prop10_quadRisk_le_obj_of_feasible {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    {lam : ℝ} {s : Fin N → ℝ} {κ : Fin N → Fin nH → ℝ}
    (hfeas : Prop10DualFeasible H h ξHat Q lam s κ) :
    quadRisk H h ξHat ε Q ≤ lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i := by
  rcases prop10DualFeasible_iff.mp hfeas with ⟨hlam, hκ, hbound⟩
  refine quadRisk_le_of_pointwise_bound hN hξ hε hlam.le fun i ξ hξm ↦ ?_
  have hid := prop10Inner_sub_quadForm_eq H h hQ (ξHat i) hlam (κ i) ξ
  have hv_nn : 0 ≤ (Q *ᵥ ξ.ofLp - (1 / 2 : ℝ) • (Hᵀ *ᵥ κ i) - lam • (ξ.ofLp - (ξHat i).ofLp)) ⬝ᵥ
      (Q *ᵥ ξ.ofLp - (1 / 2 : ℝ) • (Hᵀ *ᵥ κ i) - lam • (ξ.ofLp - (ξHat i).ofLp)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hslack_nn : 0 ≤ (h - H *ᵥ ξ.ofLp) ⬝ᵥ κ i := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (hκ i k)
    exact sub_nonneg.mpr ((mem_polyhedralSupport_iff.mp hξm) k)
  have hterm_nn : 0 ≤ lam⁻¹ *
      ((Q *ᵥ ξ.ofLp - (1 / 2 : ℝ) • (Hᵀ *ᵥ κ i) - lam • (ξ.ofLp - (ξHat i).ofLp)) ⬝ᵥ
        (Q *ᵥ ξ.ofLp - (1 / 2 : ℝ) • (Hᵀ *ᵥ κ i) - lam • (ξ.ofLp - (ξHat i).ofLp))) :=
    mul_nonneg (inv_nonneg.mpr hlam.le) hv_nn
  linarith [hbound i ξ hξm]

/-- Proposition 10 weak duality (`arXiv:2312.07324`, Eq. (28)): `quadRisk` is bounded above by
the infimum of the Proposition 10 dual problem. -/
theorem prop10_quadRisk_le_sInf {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 < ε) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (hb : Bornology.IsBounded (polyhedralSupport H h)) :
    quadRisk H h ξHat ε Q ≤
      sInf {v : ℝ | ∃ lam s κ, Prop10DualFeasible H h ξHat Q lam s κ ∧
        v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} := by
  have hne_set : {v : ℝ | ∃ lam s κ, Prop10DualFeasible H h ξHat Q lam s κ ∧
      v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i}.Nonempty := by
    have hcomp : IsCompact (polyhedralSupport H h) := isCompact_polyhedralSupport_of_isBounded hb
    let s : Fin N → ℝ := fun i ↦
      sSup ((prop10Inner H h Q (ξHat i) 1 0) '' polyhedralSupport H h)
    refine ⟨1 * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i, 1, s, 0, ?_, rfl⟩
    refine prop10DualFeasible_iff.mpr ⟨zero_lt_one, fun _ _ ↦ le_rfl, fun i ξ hξm ↦ ?_⟩
    exact le_csSup (hcomp.bddAbove_image (continuous_prop10Inner H h Q (ξHat i) 1 0).continuousOn)
      ⟨ξ, hξm, rfl⟩
  refine le_csInf hne_set ?_
  rintro _ ⟨lam, s, κ, hfeas, rfl⟩
  exact prop10_quadRisk_le_obj_of_feasible hN hξ hε.le hQ.isHermitian.isSymm hfeas

/-- Proposition 10 strong duality (`arXiv:2312.07324`, App. E, Eq. (28)): when a Wasserstein dual
optimizer `lamStar` satisfies `maxEigenvalue Q ≤ lamStar`, the Proposition 10 infimum is attained
and equals `quadRisk`. -/
theorem prop10_quadRisk_eq_sInf_of_dualOpt_ge {nH d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 < ε) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (hb : Bornology.IsBounded (polyhedralSupport H h)) {lamStar : ℝ}
    (hatt : quadWassersteinDualObj (polyhedralSupport H h) ξHat (fun _ ↦ (1 : ℝ) / N) ε
      (fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp) lamStar = quadRisk H h ξHat ε Q)
    (hlam_ge : maxEigenvalue Q hQ.isHermitian ≤ lamStar) :
    quadRisk H h ξHat ε Q =
        sInf {v : ℝ | ∃ lam s κ, Prop10DualFeasible H h ξHat Q lam s κ ∧
          v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} ∧
      IsLeast {v : ℝ | ∃ lam s κ, Prop10DualFeasible H h ξHat Q lam s κ ∧
        v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} (quadRisk H h ξHat ε Q) := by
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hlam_pos : 0 < lamStar := (maxEigenvalue_pos_of_posDef hd hQ).trans_le hlam_ge
  have hsub : (lamStar • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).PosSemidef :=
    posSemidef_smul_one_sub_of_maxEigenvalue_le hQ.isHermitian hlam_ge
  have hM1_psd : (Q - lamStar⁻¹ • (Q * Q)).PosSemidef :=
    posSemidef_sub_inv_mul_self hQ.posSemidef hlam_pos hsub
  have hne : (polyhedralSupport H h).Nonempty := ⟨ξHat ⟨0, hN⟩, hξ ⟨0, hN⟩⟩
  have hkkt_all : ∀ i : Fin N, ∃ (ξStar : EuclideanSpace ℝ (Fin d)) (κi : Fin nH → ℝ),
      ξStar ∈ polyhedralSupport H h ∧ (∀ k, 0 ≤ κi k) ∧
      (∀ k, κi k * ((H *ᵥ ξStar.ofLp) k - h k) = 0) ∧
      (2 : ℝ) • ((lamStar • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) *ᵥ ξStar.ofLp) =
        (2 * lamStar) • (ξHat i).ofLp - Hᵀ *ᵥ κi ∧
      ξStar.ofLp ⬝ᵥ Q *ᵥ ξStar.ofLp - lamStar * ‖ξStar - ξHat i‖ ^ 2 =
        sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lamStar * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) :=
    fun i ↦ exists_inner_qp_kkt hne hb hQsymm lamStar (ξHat i)
  choose ξStar κ hξStar_mem hκ_nn hκ_comp hκ_stat hs_sup using hkkt_all
  let s : Fin N → ℝ := fun i ↦
    (ξStar i).ofLp ⬝ᵥ Q *ᵥ (ξStar i).ofLp - lamStar * ‖ξStar i - ξHat i‖ ^ 2
  have hfeas : Prop10DualFeasible H h ξHat Q lamStar s κ := by
    refine prop10DualFeasible_iff.mpr ⟨hlam_pos, hκ_nn, fun i ξ _ ↦ ?_⟩
    have hv0 : Q *ᵥ (ξStar i).ofLp - (1 / 2 : ℝ) • (Hᵀ *ᵥ κ i) -
        lamStar • ((ξStar i).ofLp - (ξHat i).ofLp) = 0 := by
      ext j
      have hj := congrFun (hκ_stat i) j
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      linarith
    have hslack0 : (h - H *ᵥ (ξStar i).ofLp) ⬝ᵥ κ i = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := hκ_comp i k
      simp only [Pi.sub_apply]
      linarith
    have hval_star : prop10Inner H h Q (ξHat i) lamStar (κ i) (ξStar i) = s i := by
      have hid := prop10Inner_sub_quadForm_eq H h hQsymm (ξHat i) hlam_pos (κ i) (ξStar i)
      rw [hv0, dotProduct_zero, mul_zero, hslack0, add_zero] at hid
      linarith
    let M₁ : Matrix (Fin d) (Fin d) ℝ := Q - lamStar⁻¹ • (Q * Q)
    have hM1_symm : M₁.IsSymm := hM1_psd.isHermitian.isSymm
    have hgrad : (2 : ℝ) • (M₁ *ᵥ (ξStar i).ofLp) =
        (2 : ℝ) • (Q *ᵥ (ξHat i).ofLp) - lamStar⁻¹ • ((Q * Hᵀ) *ᵥ κ i) := by
      have hQv : Q *ᵥ (Q *ᵥ (ξStar i).ofLp - (1 / 2 : ℝ) • (Hᵀ *ᵥ κ i) -
          lamStar • ((ξStar i).ofLp - (ξHat i).ofLp)) = 0 := by
        rw [hv0, Matrix.mulVec_zero]
      ext j
      have hj := congrFun hQv j
      simp only [M₁, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      have hlam_ne : lamStar ≠ 0 := hlam_pos.ne'
      field_simp [hlam_ne]
      linarith
    have hdiff : prop10Inner H h Q (ξHat i) lamStar (κ i) ξ -
        prop10Inner H h Q (ξHat i) lamStar (κ i) (ξStar i) =
        -((ξ.ofLp - (ξStar i).ofLp) ⬝ᵥ M₁ *ᵥ (ξ.ofLp - (ξStar i).ofLp)) := by
      have hsym : (ξStar i).ofLp ⬝ᵥ M₁ *ᵥ ξ.ofLp = ξ.ofLp ⬝ᵥ M₁ *ᵥ (ξStar i).ofLp := by
        rw [← symm_mulVec_dotProduct hM1_symm, dotProduct_comm]
      have hdot_grad : (ξ.ofLp - (ξStar i).ofLp) ⬝ᵥ ((2 : ℝ) • (M₁ *ᵥ (ξStar i).ofLp)) =
          (ξ.ofLp - (ξStar i).ofLp) ⬝ᵥ
            ((2 : ℝ) • (Q *ᵥ (ξHat i).ofLp) - lamStar⁻¹ • ((Q * Hᵀ) *ᵥ κ i)) := by
        rw [hgrad]
      simp only [prop10Inner_apply, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hsym] at hdot_grad ⊢
      linarith
    have hnn : 0 ≤ (ξ.ofLp - (ξStar i).ofLp) ⬝ᵥ M₁ *ᵥ (ξ.ofLp - (ξStar i).ofLp) := by
      simpa using hM1_psd.dotProduct_mulVec_nonneg (ξ.ofLp - (ξStar i).ofLp)
    linarith
  have hobj_eq : lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i = quadRisk H h ξHat ε Q := by
    rw [← hatt, quadWassersteinDualObj_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [s]
    rw [hs_sup i]
  have hleast : IsLeast {v : ℝ | ∃ lam s κ, Prop10DualFeasible H h ξHat Q lam s κ ∧
      v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} (quadRisk H h ξHat ε Q) := by
    refine ⟨⟨lamStar, s, κ, hfeas, hobj_eq.symm⟩, ?_⟩
    rintro _ ⟨lam, s', κ', hfeas', rfl⟩
    exact prop10_quadRisk_le_obj_of_feasible hN hξ hε.le hQsymm hfeas'
  exact ⟨hleast.csInf_eq.symm, hleast⟩

/-- Proposition 10 strong duality under the shadow-cost condition
`maxEigenvalue Q ≤ shadowCost H h ξHat ε Q`. -/
theorem prop10_quadRisk_eq_sInf_of_shadowCost_ge {nH d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 < ε) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (hb : Bornology.IsBounded (polyhedralSupport H h))
    (hsc : maxEigenvalue Q hQ.isHermitian ≤ shadowCost H h ξHat ε Q) :
    quadRisk H h ξHat ε Q =
        sInf {v : ℝ | ∃ lam s κ, Prop10DualFeasible H h ξHat Q lam s κ ∧
          v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} ∧
      IsLeast {v : ℝ | ∃ lam s κ, Prop10DualFeasible H h ξHat Q lam s κ ∧
        v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} (quadRisk H h ξHat ε Q) := by
  obtain ⟨lamStar, _, hatt, hsc_le⟩ := exists_dualOpt_ge_shadowCost hN hξ hε Q
  exact prop10_quadRisk_eq_sInf_of_dualOpt_ge hd hN hξ hε hQ hb hatt (hsc.trans hsc_le)

end Proposition10

section Lemma3

/-- SDP feasibility predicate of Lemma 3 (`arXiv:2312.07324`, Eq. (19)). -/
def QuadDROSDPFeasible {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ) (lam α : ℝ)
    (s : Fin N → ℝ) (ψ μ : Fin N → Fin nH → ℝ) : Prop :=
  0 ≤ lam ∧ 0 ≤ α ∧ (∀ i k, 0 ≤ μ i k) ∧ (∀ i k, μ i k ≤ ψ i k) ∧
    (∀ i, (quadLMI (s i - h ⬝ᵥ ψ i + lam * ‖ξHat i‖ ^ 2)
      (Sum.elim ((2 * lam) • (ξHat i).ofLp - Hᵀ *ᵥ ψ i) (Hᵀ *ᵥ μ i))
      (Matrix.fromBlocks ((4 : ℝ) • (lam • 1 - Q)) 0 0 ((4 : ℝ) • Q))).PosSemidef) ∧
    (∀ i, (quadLMI α (Hᵀ *ᵥ μ i) (lam • 1 - Q)).PosSemidef)

/-- Definitional unfolding of `QuadDROSDPFeasible`. -/
theorem quadDROSDPFeasible_def {nH d N : ℕ} (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ) (lam α : ℝ)
    (s : Fin N → ℝ) (ψ μ : Fin N → Fin nH → ℝ) :
    QuadDROSDPFeasible H h ξHat Q lam α s ψ μ =
      (0 ≤ lam ∧ 0 ≤ α ∧ (∀ i k, 0 ≤ μ i k) ∧ (∀ i k, μ i k ≤ ψ i k) ∧
        (∀ i, (quadLMI (s i - h ⬝ᵥ ψ i + lam * ‖ξHat i‖ ^ 2)
          (Sum.elim ((2 * lam) • (ξHat i).ofLp - Hᵀ *ᵥ ψ i) (Hᵀ *ᵥ μ i))
          (Matrix.fromBlocks ((4 : ℝ) • (lam • 1 - Q)) 0 0 ((4 : ℝ) • Q))).PosSemidef) ∧
        (∀ i, (quadLMI α (Hᵀ *ᵥ μ i) (lam • 1 - Q)).PosSemidef)) := by
  simp only [QuadDROSDPFeasible]

/-- Characterization of `QuadDROSDPFeasible`. -/
@[simp]
theorem quadDROSDPFeasible_iff {nH d N : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {Q : Matrix (Fin d) (Fin d) ℝ} {lam α : ℝ}
    {s : Fin N → ℝ} {ψ μ : Fin N → Fin nH → ℝ} :
    QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ↔
      0 ≤ lam ∧ 0 ≤ α ∧ (∀ i k, 0 ≤ μ i k) ∧ (∀ i k, μ i k ≤ ψ i k) ∧
        (∀ i, (quadLMI (s i - h ⬝ᵥ ψ i + lam * ‖ξHat i‖ ^ 2)
          (Sum.elim ((2 * lam) • (ξHat i).ofLp - Hᵀ *ᵥ ψ i) (Hᵀ *ᵥ μ i))
          (Matrix.fromBlocks ((4 : ℝ) • (lam • 1 - Q)) 0 0 ((4 : ℝ) • Q))).PosSemidef) ∧
        (∀ i, (quadLMI α (Hᵀ *ᵥ μ i) (lam • 1 - Q)).PosSemidef) :=
  Iff.rfl

private lemma fromBlocks_four_eq_smul {d : ℕ} (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.fromBlocks ((4 : ℝ) • M₁) 0 0 ((4 : ℝ) • M₂) =
      (4 : ℝ) • Matrix.fromBlocks M₁ 0 0 M₂ := by
  ext (i | i) (j | j) <;> simp

/-- Any Lemma 3 SDP-feasible tuple certifies the pointwise quadratic bound
`ξᵀ Q ξ - lam ‖ξ - ξHat i‖² ≤ s i` for every `ξ ∈ polyhedralSupport H h`. -/
theorem lemma3_quadForm_le_of_sdpFeasible {nH d N : ℕ} {H : Matrix (Fin nH) (Fin d) ℝ}
    {h : Fin nH → ℝ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {Q : Matrix (Fin d) (Fin d) ℝ}
    {lam α : ℝ} {s : Fin N → ℝ} {ψ μ : Fin N → Fin nH → ℝ}
    (hfeas : QuadDROSDPFeasible H h ξHat Q lam α s ψ μ) (i : Fin N)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξm : ξ ∈ polyhedralSupport H h) :
    ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lam * ‖ξ - ξHat i‖ ^ 2 ≤ s i := by
  rcases quadDROSDPFeasible_iff.mp hfeas with ⟨_, _, hμ_nn, hμ_le, hLMI, _⟩
  have hQsymm : Q.IsSymm := by
    have hH := (hLMI i).isHermitian
    ext a b
    have hab := hH.apply (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inr a))
    simp only [quadLMI_def, star_trivial, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, smul_eq_mul] at hab
    rw [Matrix.transpose_apply]
    linarith
  have hM_symm : (Matrix.fromBlocks (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) 0 0 Q).IsSymm := by
    have h1 := ((Matrix.isSymm_one.smul lam).sub hQsymm)
    ext (a | a) (b | b) <;> simp [h1.apply, hQsymm.apply]
  have h4 := hLMI i
  rw [fromBlocks_four_eq_smul, posSemidef_quadLMI_four_iff _ _ hM_symm] at h4
  have htest := h4.2 (Sum.elim ξ.ofLp (0 : Fin d → ℝ))
  have hquad_eval : Sum.elim ξ.ofLp (0 : Fin d → ℝ) ⬝ᵥ
      Matrix.fromBlocks (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) 0 0 Q *ᵥ
        Sum.elim ξ.ofLp (0 : Fin d → ℝ) =
      ξ.ofLp ⬝ᵥ (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) *ᵥ ξ.ofLp := by
    simp [dotProduct, Matrix.mulVec]
  have hlin_eval : Sum.elim ((2 * lam) • (ξHat i).ofLp - Hᵀ *ᵥ ψ i) (Hᵀ *ᵥ μ i) ⬝ᵥ
      Sum.elim ξ.ofLp (0 : Fin d → ℝ) =
      ((2 * lam) • (ξHat i).ofLp - Hᵀ *ᵥ ψ i) ⬝ᵥ ξ.ofLp := by
    simp [dotProduct]
  rw [hquad_eval, hlin_eval] at htest
  have hHψ : (Hᵀ *ᵥ ψ i) ⬝ᵥ ξ.ofLp = (H *ᵥ ξ.ofLp) ⬝ᵥ ψ i := by
    rw [transpose_mulVec_dotProduct, dotProduct_comm]
  have hslack : (H *ᵥ ξ.ofLp) ⬝ᵥ ψ i ≤ h ⬝ᵥ ψ i := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ ((hμ_nn i k).trans (hμ_le i k))
    exact (mem_polyhedralSupport_iff.mp hξm) k
  rw [norm_sq_euclidean] at htest
  rw [norm_sub_sq_euclidean]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hHψ,
    dotProduct_comm ξ.ofLp (ξHat i).ofLp] at htest ⊢
  linarith

/-- Pointwise weak duality for Lemma 3: every SDP-feasible tuple bounds `quadRisk`. -/
theorem lemma3_quadRisk_le_obj_of_sdpFeasible {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin d) (Fin d) ℝ} {lam α : ℝ}
    {s : Fin N → ℝ} {ψ μ : Fin N → Fin nH → ℝ}
    (hfeas : QuadDROSDPFeasible H h ξHat Q lam α s ψ μ) :
    quadRisk H h ξHat ε Q ≤ lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i :=
  quadRisk_le_of_pointwise_bound hN hξ hε hfeas.1 fun i _ hξm ↦
    lemma3_quadForm_le_of_sdpFeasible hfeas i hξm

/-- Construction of an exact Lemma 3 SDP-feasible tuple for any `Q.PosSemidef` and `lam ≥ 0`
satisfying `(lam • 1 - Q).PosSemidef` on a bounded polyhedral support. -/
theorem lemma3_exists_sdp_of_posSemidef_sub {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (hb : Bornology.IsBounded (polyhedralSupport H h)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hsub : (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).PosSemidef) :
    ∃ (s : Fin N → ℝ) (ψ μ : Fin N → Fin nH → ℝ) (α : ℝ),
      QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
      ∀ i, s i = sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lam * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) := by
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hne : (polyhedralSupport H h).Nonempty := ⟨ξHat ⟨0, hN⟩, hξ ⟨0, hN⟩⟩
  have hkkt_all : ∀ i : Fin N, ∃ (ξStar : EuclideanSpace ℝ (Fin d)) (ψi : Fin nH → ℝ),
      ξStar ∈ polyhedralSupport H h ∧ (∀ k, 0 ≤ ψi k) ∧
      (∀ k, ψi k * ((H *ᵥ ξStar.ofLp) k - h k) = 0) ∧
      (2 : ℝ) • ((lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) *ᵥ ξStar.ofLp) =
        (2 * lam) • (ξHat i).ofLp - Hᵀ *ᵥ ψi ∧
      ξStar.ofLp ⬝ᵥ Q *ᵥ ξStar.ofLp - lam * ‖ξStar - ξHat i‖ ^ 2 =
        sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lam * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) :=
    fun i ↦ exists_inner_qp_kkt hne hb hQsymm lam (ξHat i)
  choose ξStar ψ _ hψ_nn hψ_comp hψ_stat hs_sup using hkkt_all
  let s : Fin N → ℝ := fun i ↦
    (ξStar i).ofLp ⬝ᵥ Q *ᵥ (ξStar i).ofLp - lam * ‖ξStar i - ξHat i‖ ^ 2
  refine ⟨s, ψ, 0, 0, ?_, hs_sup⟩
  have hMsub_symm : (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).IsSymm :=
    (Matrix.isSymm_one.smul lam).sub hQsymm
  have hblk_symm : (Matrix.fromBlocks (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) 0 0 Q).IsSymm := by
    ext (a | a) (b | b) <;> simp [hMsub_symm.apply, hQsymm.apply]
  refine quadDROSDPFeasible_iff.mpr ⟨hlam, le_rfl, fun _ _ ↦ le_rfl, hψ_nn, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.zero_apply]
    rw [fromBlocks_four_eq_smul, posSemidef_quadLMI_four_iff _ _ hblk_symm]
    refine ⟨posSemidef_fromBlocks_diag_iff.mpr ⟨hsub, hQ⟩, fun z ↦ ?_⟩
    set u : Fin d → ℝ := z ∘ Sum.inl
    set v : Fin d → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim u v := by ext (a | b) <;> rfl
    have hquad_z : z ⬝ᵥ Matrix.fromBlocks (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) 0 0 Q *ᵥ z =
        u ⬝ᵥ (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) *ᵥ u + v ⬝ᵥ Q *ᵥ v := by
      rw [hz_eq]; simp [dotProduct, Matrix.mulVec]
    have hlin_z : Sum.elim ((2 * lam) • (ξHat i).ofLp - Hᵀ *ᵥ ψ i) (Hᵀ *ᵥ (0 : Fin nH → ℝ)) ⬝ᵥ z =
        ((2 * lam) • (ξHat i).ofLp - Hᵀ *ᵥ ψ i) ⬝ᵥ u := by
      rw [hz_eq]; simp [dotProduct]
    rw [hquad_z, hlin_z, ← hψ_stat i]
    have hvQ : 0 ≤ v ⬝ᵥ Q *ᵥ v := by simpa using hQ.dotProduct_mulVec_nonneg v
    let M : Matrix (Fin d) (Fin d) ℝ := lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q
    have hdiff_nn : 0 ≤ (u - (ξStar i).ofLp) ⬝ᵥ M *ᵥ (u - (ξStar i).ofLp) := by
      simpa using hsub.dotProduct_mulVec_nonneg (u - (ξStar i).ofLp)
    have hsym_u : (ξStar i).ofLp ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ (ξStar i).ofLp := by
      rw [← symm_mulVec_dotProduct hMsub_symm, dotProduct_comm]
    have hcomp_dot : h ⬝ᵥ ψ i = (H *ᵥ (ξStar i).ofLp) ⬝ᵥ ψ i := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := hψ_comp i k
      linarith
    have hstar_dot : (2 : ℝ) * ((ξStar i).ofLp ⬝ᵥ M *ᵥ (ξStar i).ofLp) =
        2 * lam * ((ξHat i).ofLp ⬝ᵥ (ξStar i).ofLp) - h ⬝ᵥ ψ i := by
      have hd_eq : ((2 : ℝ) • (M *ᵥ (ξStar i).ofLp)) ⬝ᵥ (ξStar i).ofLp =
          ((2 * lam) • (ξHat i).ofLp - Hᵀ *ᵥ ψ i) ⬝ᵥ (ξStar i).ofLp := by
        rw [hψ_stat i]
      have hHt : (Hᵀ *ᵥ ψ i) ⬝ᵥ (ξStar i).ofLp = (H *ᵥ (ξStar i).ofLp) ⬝ᵥ ψ i := by
        rw [transpose_mulVec_dotProduct, dotProduct_comm]
      simp only [smul_dotProduct, sub_dotProduct, smul_eq_mul,
        dotProduct_comm (M *ᵥ (ξStar i).ofLp), hHt, ← hcomp_dot] at hd_eq
      exact hd_eq
    have hs_eq : s i - h ⬝ᵥ ψ i + lam * ‖ξHat i‖ ^ 2 = (ξStar i).ofLp ⬝ᵥ M *ᵥ (ξStar i).ofLp := by
      dsimp only [s]
      rw [norm_sub_sq_euclidean, norm_sq_euclidean]
      have hMstar : (ξStar i).ofLp ⬝ᵥ M *ᵥ (ξStar i).ofLp =
          lam * ((ξStar i).ofLp ⬝ᵥ (ξStar i).ofLp) - (ξStar i).ofLp ⬝ᵥ Q *ᵥ (ξStar i).ofLp := by
        simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (ξStar i).ofLp (ξHat i).ofLp]
      linarith
    have hsq_exp : (u - (ξStar i).ofLp) ⬝ᵥ M *ᵥ (u - (ξStar i).ofLp) =
        u ⬝ᵥ M *ᵥ u - 2 * ((M *ᵥ (ξStar i).ofLp) ⬝ᵥ u) +
          (ξStar i).ofLp ⬝ᵥ M *ᵥ (ξStar i).ofLp := by
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsym_u,
        dotProduct_comm (M *ᵥ (ξStar i).ofLp) u]
      ring
    simp only [smul_dotProduct, smul_eq_mul]
    linarith
  · simp only [Pi.zero_apply, Matrix.mulVec_zero]
    rw [posSemidef_quadLMI_iff _ _ hMsub_symm]
    refine ⟨hsub, fun ξ ↦ ?_⟩
    simp only [zero_dotProduct, mul_zero, add_zero, neg_nonpos]
    simpa using hsub.dotProduct_mulVec_nonneg ξ

/-- Lemma 3 weak duality (`arXiv:2312.07324`, Eq. (19)): `quadRisk` is bounded above by the
infimum of the Lemma 3 SDP, whose feasible set is nonempty for bounded polytopes and
`Q.PosSemidef`. -/
theorem lemma3_quadRisk_le_sInf {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (hb : Bornology.IsBounded (polyhedralSupport H h)) :
    quadRisk H h ξHat ε Q ≤
        sInf {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
          v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} ∧
      {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
        v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i}.Nonempty := by
  let lam₀ : ℝ := maxEigenvalue Q hQ.isHermitian
  obtain ⟨s, ψ, μ, α, hfeas, _⟩ := lemma3_exists_sdp_of_posSemidef_sub hN hξ hQ hb
    (maxEigenvalue_nonneg_of_posSemidef hQ)
    (posSemidef_smul_one_sub_of_maxEigenvalue_le hQ.isHermitian le_rfl)
  have hne : {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
      v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i}.Nonempty :=
    ⟨lam₀ * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i, lam₀, α, s, ψ, μ, hfeas, rfl⟩
  refine ⟨le_csInf hne ?_, hne⟩
  rintro _ ⟨lam, α', s', ψ', μ', hfeas', rfl⟩
  exact lemma3_quadRisk_le_obj_of_sdpFeasible hN hξ hε hfeas'

/-- Lemma 3 strong duality (`arXiv:2312.07324`, Eq. (19)): when a Wasserstein dual optimizer
`lamStar ≥ 0` satisfies `(lamStar • 1 - Q).PosSemidef`, the Lemma 3 SDP attains `quadRisk`. -/
theorem lemma3_quadRisk_eq_sInf_of_dualOpt_ge {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (hb : Bornology.IsBounded (polyhedralSupport H h)) {lamStar : ℝ} (hlam0 : 0 ≤ lamStar)
    (hsub : (lamStar • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).PosSemidef)
    (hatt : quadWassersteinDualObj (polyhedralSupport H h) ξHat (fun _ ↦ (1 : ℝ) / N) ε
      (fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp) lamStar = quadRisk H h ξHat ε Q) :
    quadRisk H h ξHat ε Q =
        sInf {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
          v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} ∧
      IsLeast {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
        v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} (quadRisk H h ξHat ε Q) := by
  obtain ⟨s, ψ, μ, α, hfeas, hs_sup⟩ :=
    lemma3_exists_sdp_of_posSemidef_sub hN hξ hQ hb hlam0 hsub
  have hobj_eq : lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i = quadRisk H h ξHat ε Q := by
    rw [← hatt, quadWassersteinDualObj_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hs_sup i]
  have hleast : IsLeast {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
      v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} (quadRisk H h ξHat ε Q) := by
    refine ⟨⟨lamStar, α, s, ψ, μ, hfeas, hobj_eq.symm⟩, ?_⟩
    rintro _ ⟨lam, α', s', ψ', μ', hfeas', rfl⟩
    exact lemma3_quadRisk_le_obj_of_sdpFeasible hN hξ hε hfeas'
  exact ⟨hleast.csInf_eq.symm, hleast⟩

/-- Lemma 3 strong duality under the shadow-cost condition
`maxEigenvalue Q ≤ shadowCost H h ξHat ε Q`. -/
theorem lemma3_quadRisk_eq_sInf_of_shadowCost_ge {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 < ε) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (hb : Bornology.IsBounded (polyhedralSupport H h))
    (hsc : maxEigenvalue Q hQ.isHermitian ≤ shadowCost H h ξHat ε Q) :
    quadRisk H h ξHat ε Q =
        sInf {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
          v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} ∧
      IsLeast {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
        v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} (quadRisk H h ξHat ε Q) := by
  obtain ⟨lamStar, hlam_mem, hatt, hsc_le⟩ := exists_dualOpt_ge_shadowCost hN hξ hε Q
  have hsub := posSemidef_smul_one_sub_of_maxEigenvalue_le hQ.isHermitian (hsc.trans hsc_le)
  exact lemma3_quadRisk_eq_sInf_of_dualOpt_ge hN hξ hε.le hQ hb hlam_mem.1 hsub hatt

/-- Combined Proposition 2 + Lemma 3 exactness: on a full-dimensional bounded polytope with
`0 < ε < avgBoundarySqDist H h ξHat`, the Lemma 3 SDP attains `quadRisk`. -/
theorem lemma3_quadRisk_eq_sInf_of_avgBoundarySqDist {nH d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 < ε) (hΞ : IsFullDimPolytope H h) (hgap : ε < avgBoundarySqDist H h ξHat)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) :
    quadRisk H h ξHat ε Q =
        sInf {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
          v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} ∧
      IsLeast {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
        v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} (quadRisk H h ξHat ε Q) :=
  lemma3_quadRisk_eq_sInf_of_shadowCost_ge hN hξ hε hQ hΞ.2
    (prop2_shadowCost_ge_maxEigenvalue hd hN hε hΞ hξ hgap hQ.isHermitian)

end Lemma3

section Corollary4

/-- SDP feasibility predicate of Corollary 4 (`arXiv:2312.07324`, Eq. (20) / unbounded support). -/
def UnboundedQuadDROFeasible {d N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (s : Fin N → ℝ) : Prop :=
  0 ≤ lam ∧
    ∀ i, (quadLMI (s i + lam * ‖ξHat i‖ ^ 2) (lam • (ξHat i).ofLp) (lam • 1 - Q)).PosSemidef

/-- Definitional unfolding of `UnboundedQuadDROFeasible`. -/
theorem unboundedQuadDROFeasible_def {d N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (s : Fin N → ℝ) :
    UnboundedQuadDROFeasible ξHat Q lam s =
      (0 ≤ lam ∧ ∀ i, (quadLMI (s i + lam * ‖ξHat i‖ ^ 2) (lam • (ξHat i).ofLp)
        (lam • 1 - Q)).PosSemidef) := by
  simp only [UnboundedQuadDROFeasible]

/-- Characterization of `UnboundedQuadDROFeasible`. -/
@[simp]
theorem unboundedQuadDROFeasible_iff {d N : ℕ} {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
    {Q : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} {s : Fin N → ℝ} :
    UnboundedQuadDROFeasible ξHat Q lam s ↔
      0 ≤ lam ∧ ∀ i, (quadLMI (s i + lam * ‖ξHat i‖ ^ 2) (lam • (ξHat i).ofLp)
        (lam • 1 - Q)).PosSemidef :=
  Iff.rfl

private lemma polyhedralSupport_zero_eq_univ {nH d : ℕ} :
    polyhedralSupport (0 : Matrix (Fin nH) (Fin d) ℝ) 0 = Set.univ := by
  ext ξ
  simp [mem_polyhedralSupport_iff]

private lemma posSemidef_smul_one_sub_of_bddAbove_univ {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (ξ₀ : EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hbdd : BddAbove ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lam * ‖ξ - ξ₀‖ ^ 2) '' Set.univ)) :
    (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).PosSemidef := by
  rcases hbdd with ⟨M, hM⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm ((Matrix.isSymm_one.smul lam).sub hQ), fun x ↦ ?_⟩
  rw [star_trivial]
  by_contra hlt
  push Not at hlt
  set a : ℝ := -(x ⬝ᵥ (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) *ᵥ x)
  have ha : 0 < a := neg_pos.mpr hlt
  let t : ℝ := Real.sqrt ((|M + lam * ‖ξ₀‖ ^ 2| + 1) / a)
  have ht_sq : a * t ^ 2 = |M + lam * ‖ξ₀‖ ^ 2| + 1 := by
    rw [Real.sq_sqrt (div_nonneg (by positivity) ha.le), mul_div_cancel₀ _ ha.ne']
  have hplus := hM ⟨WithLp.toLp 2 (t • x), Set.mem_univ _, rfl⟩
  have hminus := hM ⟨WithLp.toLp 2 ((-t) • x), Set.mem_univ _, rfl⟩
  dsimp only at hplus hminus
  have heval : ∀ r : ℝ,
      (WithLp.toLp 2 (r • x)).ofLp ⬝ᵥ Q *ᵥ (WithLp.toLp 2 (r • x)).ofLp -
        lam * ‖WithLp.toLp 2 (r • x) - ξ₀‖ ^ 2 =
      a * r ^ 2 + 2 * lam * r * (x ⬝ᵥ ξ₀.ofLp) - lam * ‖ξ₀‖ ^ 2 := fun r ↦ by
    rw [norm_sub_sq_euclidean, norm_sq_euclidean]
    simp only [a, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm ξ₀.ofLp x]
    ring
  rw [heval t] at hplus
  rw [heval (-t)] at hminus
  linarith [le_abs_self (M + lam * ‖ξ₀‖ ^ 2)]

/-- Corollary 4 (`arXiv:2312.07324`, Eq. (20)): for unbounded support `H = 0, h = 0` and
symmetric `Q`, `quadRisk` equals the attained infimum of the simplified SDP. -/
theorem cor4_unbounded_quadRisk_eq_sInf {nH d N : ℕ} (hN : 0 < N)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) :
    quadRisk (0 : Matrix (Fin nH) (Fin d) ℝ) 0 ξHat ε Q =
        sInf {v : ℝ | ∃ lam s, UnboundedQuadDROFeasible ξHat Q lam s ∧
          v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} ∧
      IsLeast {v : ℝ | ∃ lam s, UnboundedQuadDROFeasible ξHat Q lam s ∧
        v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i}
        (quadRisk (0 : Matrix (Fin nH) (Fin d) ℝ) 0 ξHat ε Q) := by
  have hξ : ∀ i, ξHat i ∈ polyhedralSupport (0 : Matrix (Fin nH) (Fin d) ℝ) 0 := fun i ↦ by
    rw [polyhedralSupport_zero_eq_univ]; trivial
  obtain ⟨lamStar, hlam_mem, hatt, _⟩ := exists_dualOpt_ge_shadowCost hN hξ hε Q
  have hbdd_i : ∀ i : Fin N, BddAbove ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lamStar * ‖ξ - ξHat i‖ ^ 2) '' Set.univ) := fun i ↦ by
    have hpos_w : (0 : ℝ) < (1 : ℝ) / N := by positivity
    simpa [polyhedralSupport_zero_eq_univ] using hlam_mem.2 i hpos_w
  have hsub : (lamStar • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).PosSemidef :=
    posSemidef_smul_one_sub_of_bddAbove_univ hQ (ξHat ⟨0, hN⟩) (hbdd_i ⟨0, hN⟩)
  let sStar : Fin N → ℝ := fun i ↦ sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
    ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp - lamStar * ‖ξ - ξHat i‖ ^ 2) '' Set.univ)
  have hMsub_symm : (lamStar • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).IsSymm :=
    (Matrix.isSymm_one.smul lamStar).sub hQ
  have hfeas_star : UnboundedQuadDROFeasible ξHat Q lamStar sStar := by
    refine unboundedQuadDROFeasible_iff.mpr ⟨hlam_mem.1, fun i ↦ ?_⟩
    rw [posSemidef_quadLMI_iff _ _ hMsub_symm]
    refine ⟨hsub, fun x ↦ ?_⟩
    have hle := le_csSup (hbdd_i i) ⟨WithLp.toLp 2 x, Set.mem_univ _, rfl⟩
    dsimp only at hle
    rw [norm_sub_sq_euclidean] at hle
    rw [norm_sq_euclidean]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (ξHat i).ofLp x] at hle ⊢
    linarith
  have hobj_star : lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, sStar i =
      quadRisk (0 : Matrix (Fin nH) (Fin d) ℝ) 0 ξHat ε Q := by
    rw [← hatt, quadWassersteinDualObj_apply, polyhedralSupport_zero_eq_univ, Finset.mul_sum]
  have hleast : IsLeast {v : ℝ | ∃ lam s, UnboundedQuadDROFeasible ξHat Q lam s ∧
      v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i}
      (quadRisk (0 : Matrix (Fin nH) (Fin d) ℝ) 0 ξHat ε Q) := by
    refine ⟨⟨lamStar, sStar, hfeas_star, hobj_star.symm⟩, ?_⟩
    rintro _ ⟨lam, s, hfeas, rfl⟩
    rcases unboundedQuadDROFeasible_iff.mp hfeas with ⟨hlam0, hLMI⟩
    refine quadRisk_le_of_pointwise_bound hN hξ hε.le hlam0 fun i ξ _ ↦ ?_
    have hL := (posSemidef_quadLMI_iff _ _ ((Matrix.isSymm_one.smul lam).sub hQ)).mp (hLMI i)
    have hpt := hL.2 ξ.ofLp
    rw [norm_sq_euclidean] at hpt
    rw [norm_sub_sq_euclidean]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (ξHat i).ofLp ξ.ofLp] at hpt ⊢
    linarith
  exact ⟨hleast.csInf_eq.symm, hleast⟩

/-- Equivalence of Lemma 3 SDP feasibility and Corollary 4 unbounded feasibility when `H = 0`,
`h = 0`, and `Q.PosSemidef`. -/
theorem cor4_sdpFeasible_iff_unbounded_of_zero {nH d N : ℕ}
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (lam : ℝ) (s : Fin N → ℝ) :
    (∃ α ψ μ, QuadDROSDPFeasible (0 : Matrix (Fin nH) (Fin d) ℝ) 0 ξHat Q lam α s ψ μ) ↔
      UnboundedQuadDROFeasible ξHat Q lam s := by
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hMsub_symm : (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q).IsSymm :=
    (Matrix.isSymm_one.smul lam).sub hQsymm
  have hblk_symm : (Matrix.fromBlocks (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) 0 0 Q).IsSymm := by
    ext (a | a) (b | b) <;> simp [hMsub_symm.apply, hQsymm.apply]
  constructor
  · rintro ⟨α, ψ, μ, hfeas⟩
    rcases quadDROSDPFeasible_iff.mp hfeas with ⟨hlam0, _, _, _, hLMI, _⟩
    refine unboundedQuadDROFeasible_iff.mpr ⟨hlam0, fun i ↦ ?_⟩
    have h4 := hLMI i
    simp only [Matrix.transpose_zero, Matrix.zero_mulVec, sub_zero, zero_dotProduct] at h4
    rw [fromBlocks_four_eq_smul, posSemidef_quadLMI_four_iff _ _ hblk_symm,
      posSemidef_fromBlocks_diag_iff] at h4
    rw [posSemidef_quadLMI_iff _ _ hMsub_symm]
    refine ⟨h4.1.1, fun x ↦ ?_⟩
    have htest := h4.2 (Sum.elim x (0 : Fin d → ℝ))
    have hquad_eval : Sum.elim x (0 : Fin d → ℝ) ⬝ᵥ
        Matrix.fromBlocks (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) 0 0 Q *ᵥ
          Sum.elim x (0 : Fin d → ℝ) =
        x ⬝ᵥ (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) *ᵥ x := by
      simp [dotProduct, Matrix.mulVec]
    have hlin_eval : Sum.elim ((2 * lam) • (ξHat i).ofLp) (0 : Fin d → ℝ) ⬝ᵥ
        Sum.elim x (0 : Fin d → ℝ) = 2 * ((lam • (ξHat i).ofLp) ⬝ᵥ x) := by
      simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  · intro hunbdd
    rcases unboundedQuadDROFeasible_iff.mp hunbdd with ⟨hlam0, hLMI⟩
    refine ⟨0, 0, 0, quadDROSDPFeasible_iff.mpr
      ⟨hlam0, le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · have hL := (posSemidef_quadLMI_iff _ _ hMsub_symm).mp (hLMI i)
      simp only [Matrix.transpose_zero, Matrix.zero_mulVec, sub_zero, zero_dotProduct]
      rw [fromBlocks_four_eq_smul, posSemidef_quadLMI_four_iff _ _ hblk_symm]
      refine ⟨posSemidef_fromBlocks_diag_iff.mpr ⟨hL.1, hQ⟩, fun z ↦ ?_⟩
      set u : Fin d → ℝ := z ∘ Sum.inl
      set v : Fin d → ℝ := z ∘ Sum.inr
      have hz_eq : z = Sum.elim u v := by ext (a | b) <;> rfl
      have hquad_z : z ⬝ᵥ Matrix.fromBlocks (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) 0 0 Q *ᵥ z =
          u ⬝ᵥ (lam • (1 : Matrix (Fin d) (Fin d) ℝ) - Q) *ᵥ u + v ⬝ᵥ Q *ᵥ v := by
        rw [hz_eq]; simp [dotProduct, Matrix.mulVec]
      have hlin_z : Sum.elim ((2 * lam) • (ξHat i).ofLp) (0 : Fin d → ℝ) ⬝ᵥ z =
          2 * ((lam • (ξHat i).ofLp) ⬝ᵥ u) := by
        rw [hz_eq]
        simp only [dotProduct, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, Pi.zero_apply,
          zero_mul, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hvQ : 0 ≤ v ⬝ᵥ Q *ᵥ v := by simpa using hQ.dotProduct_mulVec_nonneg v
      linarith [hL.2 u]
    · have hL := (posSemidef_quadLMI_iff _ _ hMsub_symm).mp (hLMI i)
      simp only [Matrix.transpose_zero, Matrix.zero_mulVec]
      rw [posSemidef_quadLMI_iff _ _ hMsub_symm]
      refine ⟨hL.1, fun x ↦ ?_⟩
      simp only [zero_dotProduct, mul_zero, add_zero, neg_nonpos]
      simpa using hL.1.dotProduct_mulVec_nonneg x

end Corollary4

section NonVacuityWitness

private noncomputable def box2H : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

private noncomputable def box2h : Fin 4 → ℝ := ![2, 2, 2, 2]

private lemma mem_box2Support_iff {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ polyhedralSupport box2H box2h ↔ |ξ.ofLp 0| ≤ 2 ∧ |ξ.ofLp 1| ≤ 2 := by
  rw [mem_polyhedralSupport_iff, Pi.le_def]
  constructor
  · intro hle
    have h0 : ξ.ofLp 0 ≤ 2 := by
      simpa [box2H, box2h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hle 0
    have h1 : -ξ.ofLp 0 ≤ 2 := by
      simpa [box2H, box2h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hle 1
    have h2 : ξ.ofLp 1 ≤ 2 := by
      simpa [box2H, box2h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hle 2
    have h3 : -ξ.ofLp 1 ≤ 2 := by
      simpa [box2H, box2h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hle 3
    exact ⟨abs_le.mpr ⟨by linarith, h0⟩, abs_le.mpr ⟨by linarith, h2⟩⟩
  · rintro ⟨h0, h1⟩ k
    rcases abs_le.mp h0 with ⟨h0l, h0u⟩
    rcases abs_le.mp h1 with ⟨h1l, h1u⟩
    fin_cases k <;>
      simp [box2H, box2h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

private lemma box2_isFullDimPolytope : IsFullDimPolytope box2H box2h := by
  refine ⟨⟨0, mem_interior.mpr ⟨Metric.ball 0 1, fun ξ hξ ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩⟩,
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 4)).subset
      fun ξ hξ ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hξ
    have h0 : |ξ.ofLp 0| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
    have h1 : |ξ.ofLp 1| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 1
    exact mem_box2Support_iff.mpr ⟨by linarith, by linarith⟩
  · rcases mem_box2Support_iff.mp hξ with ⟨h0, h1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖ξ‖ ^ 2 ≤ 4 ^ 2 := by
      rw [norm_sq_euclidean, dotProduct, Fin.sum_univ_two]
      have h0s : ξ.ofLp 0 * ξ.ofLp 0 ≤ 4 := by nlinarith [abs_le.mp h0]
      have h1s : ξ.ofLp 1 * ξ.ofLp 1 ≤ 4 := by nlinarith [abs_le.mp h1]
      linarith
    nlinarith [norm_nonneg ξ]

private lemma posDef_diag12 : (Matrix.diagonal ![1, (2 : ℝ)]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _), fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_contra hle
  push Not at hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Non-vacuity witness on a 2D polytope `[-2, 2]²` with anisotropic positive definite cost
`Q = diag(1, 2)` and `ε = 1 < 4 = avgBoundarySqDist`, where both Proposition 10 and Lemma 3
attain `quadRisk` with equality. -/
theorem exists_lemma3_nonvacuous_witness :
    ∃ (nH d N : ℕ) (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
      (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ),
      Q.PosDef ∧ d = 2 ∧ 0 < N ∧ 0 < ε ∧ IsFullDimPolytope H h ∧
        (∀ i, ξHat i ∈ polyhedralSupport H h) ∧
        ε < avgBoundarySqDist H h ξHat ∧
        (quadRisk H h ξHat ε Q =
          sInf {v : ℝ | ∃ lam s κ, Prop10DualFeasible H h ξHat Q lam s κ ∧
            v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} ∧
          IsLeast {v : ℝ | ∃ lam s κ, Prop10DualFeasible H h ξHat Q lam s κ ∧
            v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} (quadRisk H h ξHat ε Q)) ∧
        (quadRisk H h ξHat ε Q =
          sInf {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
            v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} ∧
          IsLeast {v : ℝ | ∃ lam α s ψ μ, QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
            v = lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i} (quadRisk H h ξHat ε Q)) := by
  let ξHat : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (2 : ℝ)]
  have hQ : Q.PosDef := posDef_diag12
  have hξ : ∀ i, ξHat i ∈ polyhedralSupport box2H box2h := fun i ↦ by
    fin_cases i
    exact mem_box2Support_iff.mpr (by simp [ξHat])
  have hdist0 : 4 ≤ polyBoundarySqDist box2H box2h 0 := by
    rw [polyBoundarySqDist_apply]
    have hb0 : WithLp.toLp 2 ![2, (0 : ℝ)] ∈ polyBoundary box2H box2h := by
      refine mem_polyBoundary_iff.mpr ⟨mem_box2Support_iff.mpr (by norm_num), 0, ?_⟩
      simp [box2H, box2h, Matrix.mulVec, dotProduct]
    refine le_csInf ⟨_, WithLp.toLp 2 ![2, (0 : ℝ)], hb0, rfl⟩ ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [zero_sub, norm_neg, norm_sq_euclidean, dotProduct, Fin.sum_univ_two]
    rcases (mem_polyBoundary_iff.mp hζ).2 with ⟨k, hk⟩
    fin_cases k <;>
      simp [box2H, box2h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hk <;>
      nlinarith [sq_nonneg (ζ.ofLp 0), sq_nonneg (ζ.ofLp 1)]
  have hgap : (1 : ℝ) < avgBoundarySqDist box2H box2h ξHat := by
    rw [avgBoundarySqDist_apply, Fin.sum_univ_one]
    simp only [ξHat, Matrix.cons_val_fin_one, Nat.cast_one, inv_one, one_mul]
    linarith
  have hsc := prop2_shadowCost_ge_maxEigenvalue (by norm_num) (by norm_num) zero_lt_one
    box2_isFullDimPolytope hξ hgap hQ.isHermitian
  have hp10 := prop10_quadRisk_eq_sInf_of_shadowCost_ge (by norm_num) (by norm_num) hξ zero_lt_one
    hQ box2_isFullDimPolytope.2 hsc
  have hl3 := lemma3_quadRisk_eq_sInf_of_avgBoundarySqDist (by norm_num) (by norm_num) hξ
    zero_lt_one box2_isFullDimPolytope hgap hQ.posSemidef
  exact ⟨4, 2, 1, box2H, box2h, ξHat, 1, Q, hQ, rfl, by norm_num, zero_lt_one,
    box2_isFullDimPolytope, hξ, hgap, hp10, hl3⟩

end NonVacuityWitness

end Papers.arxiv_2312_07324
