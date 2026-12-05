module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Kosuke Okabe, "A
   second-order sequential optimality condition for nonlinear second-order cone programming
   problems", arXiv:2310.01971, https://arxiv.org/abs/2310.01971, DOI:
   https://doi.org/10.1007/s10589-025-00649-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.LorentzJordan
public import Papers.arxiv_2310_01971.Problem
public import Papers.arxiv_2310_01971.SequentialOptimality

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quartic Penalty Realization (Theorem 3.4) and Robinson CQ Multiplier Boundedness

Formalization of the quartic $L^2$ penalty realization theorem (`[AN19]` Theorems 3.1–3.2,
Theorem 3.4, `main.tex:380-395`) and Robinson CQ multiplier boundedness and KKT convergence
(`[AN19]` Theorem 3.3, `main.tex:1121`) for $C^2$ nonlinear second-order cone programs.

## Main declarations

In `Papers.arxiv_2310_01971.SocpProblem`:
- `penaltyFunction`, `penaltyFunction_def`, `penaltyFunction_apply`,
  `continuous_penaltyFunction`, `hasGradientAt_penaltyFunction`,
  `exists_isLocalMin_penalty_and_isCAKKT_isAKKT`,
  `IsAKKTSeqAt.exists_subseq_isKKTPoint_of_hasRobinsonCQ`.

## Source correspondence

Anchored to `main.tex`:
- Section 3 (Theorem 3.4, lines 380–395): `penaltyFunction`,
  `exists_isLocalMin_penalty_and_isCAKKT_isAKKT`.
- Section 4.2 (`[AN19]` Theorem 3.3, line 1121):
  `IsAKKTSeqAt.exists_subseq_isKKTPoint_of_hasRobinsonCQ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_01971

open Filter Set Optimization ProperCone
open scoped Topology BigOperators InnerProductSpace Gradient

namespace SocpProblem

private abbrev Vec (m : ℕ) := EuclideanSpace ℝ (Fin m)

private abbrev tailLp {m : ℕ} (v : Vec (m + 1)) : Vec m :=
  WithLp.toLp 2 (socTail v.ofLp)

private lemma tailLp_neg {m : ℕ} (v : Vec (m + 1)) : tailLp (-v) = -tailLp v := by ext j; rfl

private lemma tailLp_smul {m : ℕ} (c : ℝ) (v : Vec (m + 1)) :
    tailLp (c • v) = c • tailLp v := by ext j; rfl

private lemma continuous_tailLp {m : ℕ} : Continuous (tailLp (m := m)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j.succ)

private lemma norm_tailLp_sq {m : ℕ} (v : Vec (m + 1)) :
    ‖tailLp v‖ ^ 2 = socTail v.ofLp ⬝ᵥ socTail v.ofLp := norm_toLp_socTail_sq v.ofLp

private lemma inner_tailLp_eq {m : ℕ} (a b : Vec (m + 1)) :
    ⟪tailLp a, tailLp b⟫_ℝ = socTail a.ofLp ⬝ᵥ socTail b.ofLp := by
  simp [tailLp, PiLp.inner_apply, dotProduct, mul_comm]

private lemma tailLp_socJordanMul {m : ℕ} (g ω : Vec (m + 1)) :
    WithLp.toLp 2 (socTail (socJordanMul g.ofLp ω.ofLp)) = g 0 • tailLp ω + ω 0 • tailLp g := by
  ext j; simp [tailLp, socTail_apply, socJordanMul_succ]

private lemma neg_mem_polar_euclideanLorentz {m : ℕ} {y : Vec (m + 1)}
    (hy : y ∈ euclideanLorentz m) : -y ∈ (euclideanLorentz m).polar := by
  rw [ProperCone.mem_polar_iff_neg_mem_innerDual, (isSelfDual_euclideanLorentz m).innerDual_eq,
    neg_neg]; exact hy

private lemma exists_strictMono_nat_rec {R : ℕ → ℕ → Prop}
    (hstep : ∀ N m : ℕ, ∃ k : ℕ, N < k ∧ R m k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, R m (φ m) := by
  choose step hgt hR using hstep
  refine ⟨Nat.rec (step 0 0) (fun m prev ↦ step prev (m + 1)),
    strictMono_nat_of_lt_succ fun m ↦ hgt _ (m + 1), fun m ↦ ?_⟩
  cases m with | zero => exact hR 0 0 | succ m => exact hR _ (m + 1)

private lemma IsStrictAKKTSeqAt.comp_strictMono {n p r : ℕ} {d : Fin r → ℕ}
    {P : SocpProblem n p r d} {xStar : Vec n} {xSeq : ℕ → Vec n} {μSeq : ℕ → Vec p}
    {ωSeq : ℕ → (i : Fin r) → Vec (d i + 1)}
    (h : P.IsStrictAKKTSeqAt xStar xSeq μSeq ωSeq) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    P.IsStrictAKKTSeqAt xStar (xSeq ∘ φ) (μSeq ∘ φ) (ωSeq ∘ φ) :=
  ⟨h.1.comp hφ.tendsto_atTop, fun k i ↦ h.2.1 (φ k) i, h.2.2.1.comp hφ.tendsto_atTop,
    fun i hi ↦ (h.2.2.2.1 i hi).comp hφ.tendsto_atTop, fun i hi ↦ (h.2.2.2.2 i hi).elim
      (fun h0 ↦ Or.inl (h0.comp hφ.tendsto_atTop))
      (fun ⟨hbd, hdir⟩ ↦ Or.inr ⟨hφ.tendsto_atTop.eventually hbd, hdir.comp hφ.tendsto_atTop⟩)⟩

private lemma tendsto_adjoint_apply {n m : ℕ} {F : Vec n → Vec m} (hF : ContDiff ℝ 2 F)
    {xStar : Vec n} {xSeq : ℕ → Vec n} (hx : Tendsto xSeq atTop (𝓝 xStar))
    {uSeq : ℕ → Vec m} {uLim : Vec m} (hu : Tendsto uSeq atTop (𝓝 uLim)) :
    Tendsto (fun k ↦ (fderiv ℝ F (xSeq k)).adjoint (uSeq k)) atTop
      (𝓝 ((fderiv ℝ F xStar).adjoint uLim)) := by
  have hadj := ContinuousLinearMap.adjoint.continuous.tendsto _ |>.comp
    ((hF.continuous_fderiv (by norm_num)).tendsto xStar |>.comp hx)
  have hp : Tendsto (fun k ↦ ((fderiv ℝ F (xSeq k)).adjoint, uSeq k)) atTop
      (𝓝 ((fderiv ℝ F xStar).adjoint, uLim)) := by rw [nhds_prod_eq]; exact hadj.prodMk hu
  exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp hp

/-! ### 4. Penalty Theorem (Theorem 3.4) and Robinson CQ Multiplier Boundedness -/

section PenaltyAndRobinsonCQ

variable {n p r : ℕ} {d : Fin r → ℕ}

/-- Quartic-augmented exact $L^2$ penalty function `F(x) = f(x) + (1 / 4) ‖x - xStar‖⁴ + ρ Q(x)`. -/
noncomputable def penaltyFunction (P : SocpProblem n p r d)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x + (1 / 4 : ℝ) * ‖x - xStar‖ ^ 4 + ρ * P.feasibilityMeasure x

/-- Definitional unfolding of `SocpProblem.penaltyFunction`. -/
theorem penaltyFunction_def (P : SocpProblem n p r d) (xStar : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : P.penaltyFunction xStar ρ x =
      P.obj x + (1 / 4 : ℝ) * ‖x - xStar‖ ^ 4 + ρ * P.feasibilityMeasure x := by
  dsimp [penaltyFunction]

@[simp, grind =] theorem penaltyFunction_apply (P : SocpProblem n p r d)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.penaltyFunction xStar ρ x =
      P.obj x + (1 / 4 : ℝ) * ‖x - xStar‖ ^ 4 + ρ * P.feasibilityMeasure x := by
  dsimp [penaltyFunction]

private lemma continuous_feasibilityMeasure {P : SocpProblem n p r d} (hP : P.IsC2) :
    Continuous P.feasibilityMeasure := by
  rw [show P.feasibilityMeasure = fun x ↦ (1 / 2 : ℝ) * ‖P.eqCon x‖ ^ 2 + (1 / 2 : ℝ) *
      ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 from funext fun x ↦
    P.feasibilityMeasure_def x]
  exact (continuous_const.mul ((continuous_norm.comp hP.continuous_eqCon).pow 2)).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_norm.comp
      ((euclideanLorentz (d i)).lipschitzWith_one_proj.continuous.comp
        (hP.continuous_socCon i).neg)).pow 2))

private lemma feasibilityMeasure_sq_le (P : SocpProblem n p r d) (x : Vec n) :
    ‖P.eqCon x‖ ^ 2 ≤ 2 * P.feasibilityMeasure x ∧
      ∀ i, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 ≤ 2 * P.feasibilityMeasure x := by
  rw [P.feasibilityMeasure_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖P.eqCon x‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) *
      ∑ i : Fin r, ‖(euclideanLorentz (d i)).proj (-(P.socCon i x))‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ⟨by linarith, fun i ↦ by linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg
    ‖(euclideanLorentz (d j)).proj (-(P.socCon j x))‖) (Finset.mem_univ i)]⟩

/-- Continuity of `SocpProblem.penaltyFunction` under `C^2` regularity. -/
theorem continuous_penaltyFunction (P : SocpProblem n p r d) (hP : P.IsC2)
    (xStar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) : Continuous (P.penaltyFunction xStar ρ) :=
  (hP.continuous_obj.add (continuous_const.mul ((continuous_norm.comp
    (continuous_id.sub continuous_const)).pow 4))).add
    (continuous_const.mul (continuous_feasibilityMeasure hP))

/-- Exact gradient formula for `SocpProblem.penaltyFunction`. -/
theorem hasGradientAt_penaltyFunction (P : SocpProblem n p r d) (hP : P.IsC2)
    (xStar x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    HasGradientAt (P.penaltyFunction xStar ρ)
      (P.lagrangianGrad x (ρ • P.eqCon x)
          (fun i ↦ ρ • (euclideanLorentz (d i)).proj (-(P.socCon i x))) +
        ‖x - xStar‖ ^ 2 • (x - xStar)) x := by
  have hq : HasFDerivAt (fun z : Vec n ↦ (1 / 4 : ℝ) * ‖z - xStar‖ ^ 4)
      (InnerProductSpace.toDual ℝ _ (‖x - xStar‖ ^ 2 • (x - xStar))) x := by
    rw [show (fun z : Vec n ↦ (1 / 4 : ℝ) * ‖z - xStar‖ ^ 4) = fun z ↦
        (1 / 4 : ℝ) * (⟪z - xStar, z - xStar⟫_ℝ) ^ 2 from funext fun z ↦ by
      rw [real_inner_self_eq_norm_sq]; ring]
    have hid : HasFDerivAt (fun z : Vec n ↦ z - xStar) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const xStar
    refine (((hid.inner ℝ hid).pow 2).const_mul (1 / 4 : ℝ)).congr_fderiv ?_; ext v
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, inner_smul_left,
      RCLike.conj_to_real]; rw [real_inner_comm v (x - xStar)]; ring
  rw [show P.penaltyFunction xStar ρ = fun z ↦ P.obj z + (1 / 4 : ℝ) * ‖z - xStar‖ ^ 4 +
      ρ * P.feasibilityMeasure z from funext fun z ↦ P.penaltyFunction_def xStar ρ z,
    hasGradientAt_iff_hasFDerivAt]
  refine (((hP.differentiable_obj x).hasGradientAt.hasFDerivAt.add hq).add
    ((hasGradientAt_iff_hasFDerivAt.mp (P.hasGradientAt_feasibilityMeasure hP x)).const_mul
      ρ)).congr_fderiv ?_
  rw [P.lagrangianGrad_eq hP]; ext v
  simp only [map_add, map_sub, map_sum, map_smul, add_apply, sub_apply, sum_apply, smul_apply,
    smul_eq_mul]; rw [mul_sub, mul_sub, Finset.mul_sum]; ring

private lemma socJordanMul_proj_neg_bounds {m : ℕ} (g : Vec (m + 1)) :
    let p := (euclideanLorentz m).proj (-g)
    |(socJordanMul g.ofLp p.ofLp) 0| ≤ ‖p‖ ^ 2 ∧
      ‖WithLp.toLp 2 (socTail (socJordanMul g.ofLp p.ofLp))‖ ≤ ‖p‖ ^ 2 := by
  intro p; have ho := (euclideanLorentz m).inner_sub_proj_self (-g)
  rw [inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq] at ho
  have hi : ⟪g, p⟫_ℝ = -‖p‖ ^ 2 := by linarith
  refine ⟨by rw [socJordanMul_zero, show g.ofLp ⬝ᵥ p.ofLp = ⟪g, p⟫_ℝ from by
      simp [PiLp.inner_apply, dotProduct, mul_comm], hi, abs_neg, abs_of_nonneg (sq_nonneg _)], ?_⟩
  rw [tailLp_socJordanMul g p]; dsimp only [p]; rw [euclideanLorentz_proj_eq (-g)]
  split_ifs with h1 h2
  · have hng : ‖g‖ ^ 2 = g 0 ^ 2 + ‖tailLp g‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, norm_tailLp_sq]
      simp [dotProduct, socTail_apply, Real.norm_eq_abs, sq]
    rw [PiLp.neg_apply, tailLp_neg, norm_neg, show g 0 • (-tailLp g) + (-g 0) • tailLp g =
        (-2 * g 0) • tailLp g from by ext j; simp; ring, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_of_nonneg zero_le_two, hng]
    nlinarith [sq_nonneg (|g 0| - ‖tailLp g‖), sq_abs (g 0)]
  · have htail0 : tailLp (0 : Vec (m + 1)) = 0 := by ext j; simp [socTail_apply]
    simp [htail0]
  · rw [PiLp.neg_apply, show ‖WithLp.toLp 2 (socTail (-g).ofLp)‖ = ‖tailLp g‖ by
      change ‖tailLp (-g)‖ = _; rw [tailLp_neg, norm_neg]] at h1 h2 ⊢
    set r := ‖tailLp g‖; set α : ℝ := (-g 0 + r) / 2
    have hr : 0 < r := by linarith [not_le.mp h1, not_le.mp h2]
    have hα : 0 < α := by dsimp [α]; linarith [not_le.mp h1]
    change ‖g 0 • tailLp (α • socCoordEquiv m (WithLp.toLp 2 (1, r⁻¹ • tailLp (-g)))) + _‖ ≤ _
    rw [tailLp_neg]
    let q := α • socCoordEquiv m (WithLp.toLp 2 (1, r⁻¹ • (-tailLp g)))
    change ‖g 0 • tailLp q + q 0 • tailLp g‖ ≤ ‖q‖ ^ 2
    have hq0 : q 0 = α := by dsimp [q]; simp [α]
    have hqt : tailLp q = (-(α * r⁻¹)) • tailLp g := by ext j; dsimp [q, tailLp]; simp; ring
    have hqn : ‖q‖ ^ 2 = 2 * α ^ 2 := by
      dsimp [q]; rw [norm_smul, (socCoordEquiv m).norm_map, mul_pow, Real.norm_eq_abs, sq_abs,
        WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        Real.norm_of_nonneg zero_le_one, one_pow, show ‖r⁻¹ • (-tailLp g)‖ = 1 from by
          rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
            inv_mul_cancel₀ hr.ne'], one_pow]; ring
    rw [hq0, hqt, hqn, show g 0 • ((-(α * r⁻¹)) • tailLp g) + α • tailLp g =
        (2 * α ^ 2 * r⁻¹) • tailLp g from by
        rw [smul_smul, ← add_smul]; congr 1; dsimp [α]; field_simp [hr.ne'], norm_smul,
      Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

private lemma penalty_bdPos_akkt_compl {P : SocpProblem n p r d} (hP : P.IsC2)
    {xStar : Vec n} {xSeq : ℕ → Vec n} {ρSeq : ℕ → ℝ}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hρ : ∀ᶠ k in atTop, 0 < ρSeq k)
    {i : Fin r} (hiB : i ∈ P.bdPosActiveSet xStar) : ∀ ε > 0, ∀ᶠ k in atTop,
      ‖ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))‖ < ε ∨
        ((ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))) ∈
            (euclideanLorentz (d i)).boundaryPos ∧
          dist (‖tailLp (ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k))))‖⁻¹ •
              tailLp (ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))))
            (-(‖tailLp (P.socCon i xStar)‖⁻¹ • tailLp (P.socCon i xStar))) < ε) := by
  intro ε hε; have hgl := (hP.continuous_socCon i).continuousAt.tendsto.comp hx
  have hrp := (P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB).2.2.1
  have hdl := (((continuous_norm.comp continuous_tailLp).tendsto _ |>.comp hgl).inv₀
    hrp.ne').smul (continuous_tailLp.tendsto _ |>.comp hgl)
  filter_upwards [hρ, P.eventually_pos_of_mem_bdPosActiveSet hx hiB
    (hP.continuous_socCon i).continuousAt, hdl.eventually (Metric.ball_mem_nhds _ hε)]
    with k hkρ ⟨hg0, hgr⟩ hdir
  rw [euclideanLorentz_proj_eq (-(P.socCon i (xSeq k))), PiLp.neg_apply,
    show ‖WithLp.toLp 2 (socTail (-(P.socCon i (xSeq k))).ofLp)‖ = ‖tailLp (P.socCon i (xSeq k))‖
      by change ‖tailLp (-P.socCon i (xSeq k))‖ = _; rw [tailLp_neg, norm_neg]]
  split_ifs with h1 h2
  · exfalso; linarith [norm_nonneg (tailLp (P.socCon i (xSeq k)))]
  · exact Or.inl (by simp [hε])
  · set rk := ‖tailLp (P.socCon i (xSeq k))‖
    have hrk : 0 < rk := hgr
    set ck : ℝ := ρSeq k * ((-P.socCon i (xSeq k) 0 + rk) / 2)
    have hck : 0 < ck := mul_pos hkρ (half_pos (by linarith [not_le.mp h1]))
    set uk := -(rk⁻¹ • tailLp (P.socCon i (xSeq k)))
    have huk : ‖uk‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk.le),
        inv_mul_cancel₀ hrk.ne']
    have hproj_eq : ρSeq k • (((-P.socCon i (xSeq k) 0 + rk) / 2) • socCoordEquiv (d i)
        (WithLp.toLp 2 (1, rk⁻¹ • WithLp.toLp 2 (socTail (-(P.socCon i (xSeq k))).ofLp)))) =
        ck • socCoordEquiv (d i) (WithLp.toLp 2 (1, uk)) := by
      change ρSeq k • (((-P.socCon i (xSeq k) 0 + rk) / 2) • socCoordEquiv (d i)
        (WithLp.toLp 2 (1, rk⁻¹ • tailLp (-P.socCon i (xSeq k))))) = _
      rw [smul_smul, tailLp_neg, smul_neg]
    rw [hproj_eq]
    have htw : tailLp (ck • socCoordEquiv (d i) (WithLp.toLp 2 (1, uk))) = ck • uk := by
      ext j; simp
    refine Or.inr ⟨by rw [mem_boundaryPos_euclideanLorentz_iff]; change ‖tailLp _‖ = _ ∧ _; rw [htw,
        norm_smul, Real.norm_of_nonneg hck.le, huk, mul_one]; exact ⟨by simp, fun h0 ↦ hck.ne' (by
          have h00 : (ck • socCoordEquiv (d i) (WithLp.toLp 2 (1, uk))) 0 = 0 := by rw [h0]; rfl
          simpa using h00)⟩, ?_⟩
    rw [htw, norm_smul, Real.norm_of_nonneg hck.le, huk, mul_one, smul_smul,
      inv_mul_cancel₀ hck.ne', one_smul]
    dsimp only [uk]; rw [dist_neg_neg]; exact hdir

private lemma penalty_closedBall_seq (P : SocpProblem n p r d) (hP : P.IsC2)
    {xStar : Vec n} (hxStar : P.IsLocalMin xStar)
    {ρSeq : ℕ → ℝ} (hρ_lim : Tendsto ρSeq atTop atTop) (hρ_pos : ∀ᶠ k in atTop, 0 < ρSeq k) :
    ∃ xSeq : ℕ → Vec n, Tendsto xSeq atTop (𝓝 xStar) ∧
      (∀ᶠ k in atTop, _root_.IsLocalMin (P.penaltyFunction xStar (ρSeq k)) (xSeq k)) ∧
      Tendsto (fun k ↦ ρSeq k * P.feasibilityMeasure (xSeq k)) atTop (𝓝 0) ∧
      (∀ k, ¬ 0 < ρSeq k → xSeq k = xStar) := by
  obtain ⟨hfeas, hminOn⟩ := hxStar
  obtain ⟨r₁, hr₁, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hminOn)
  let B := Metric.closedBall xStar (r₁ / 2)
  have hB : IsCompact B := isCompact_closedBall xStar (r₁ / 2)
  have hBne : B.Nonempty := ⟨xStar, Metric.mem_closedBall_self (half_pos hr₁).le⟩
  choose xMin hxMin_B hxMin_min using fun k : ℕ ↦
    hB.exists_isMinOn hBne (P.continuous_penaltyFunction hP xStar (ρSeq k)).continuousOn
  obtain ⟨xObj, _, hxObj_min⟩ := hB.exists_isMinOn hBne hP.continuous_obj.continuousOn
  let xSeq : ℕ → Vec n := fun k ↦ if 0 < ρSeq k then xMin k else xStar
  have hxB : ∀ k, xSeq k ∈ B := fun k ↦ by
    dsimp only [xSeq]; split_ifs; exacts [hxMin_B k, Metric.mem_closedBall_self (half_pos hr₁).le]
  have hpen : ∀ k, 0 < ρSeq k → P.obj (xSeq k) + (1 / 4 : ℝ) * ‖xSeq k - xStar‖ ^ 4 +
      ρSeq k * P.feasibilityMeasure (xSeq k) ≤ P.obj xStar := fun k hk ↦ by
    have hle := hxMin_min k (Metric.mem_closedBall_self (half_pos hr₁).le)
    rw [show xSeq k = xMin k by dsimp only [xSeq]; split_ifs; rfl]
    simpa [penaltyFunction_apply, (P.feasibilityMeasure_eq_zero_iff_isFeasible xStar).mpr hfeas]
      using hle
  have hsub : ∀ {φ : ℕ → ℕ} {xB : Vec n}, StrictMono φ →
      Tendsto (xSeq ∘ φ) atTop (𝓝 xB) → xB = xStar := fun {φ xB} hφ hxB' ↦ by
    have hQl := squeeze_zero' (Eventually.of_forall fun m ↦ P.feasibilityMeasure_nonneg _)
      (hφ.tendsto_atTop.eventually hρ_pos |>.mono fun m hm ↦ by
        have h1 := hpen (φ m) hm; have h2 : P.obj xObj ≤ P.obj (xSeq (φ m)) := hxObj_min (hxB _)
        have h3 : 0 ≤ (1 / 4 : ℝ) * ‖xSeq (φ m) - xStar‖ ^ 4 := by positivity
        exact (le_div_iff₀' hm).mpr (by linarith)) ((tendsto_const_nhds
        (x := P.obj xStar - P.obj xObj)).div_atTop (hρ_lim.comp hφ.tendsto_atTop))
    have hfg : P.obj xStar ≤ P.obj xB := hball _ (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp
      (hB.isClosed.mem_of_tendsto hxB' (Eventually.of_forall fun m ↦ hxB _))).trans_lt
        (half_lt_self hr₁))) ((P.feasibilityMeasure_eq_zero_iff_isFeasible xB).mp
      (tendsto_nhds_unique ((continuous_feasibilityMeasure hP).tendsto xB |>.comp hxB') hQl))
    have hql : Tendsto (fun m ↦ P.obj (xSeq (φ m)) + (1 / 4 : ℝ) * ‖xSeq (φ m) - xStar‖ ^ 4)
        atTop (𝓝 (P.obj xB + (1 / 4 : ℝ) * ‖xB - xStar‖ ^ 4)) := (hP.continuous_obj.tendsto xB
      |>.comp hxB').add ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (((continuous_norm.comp
      (continuous_id.sub (continuous_const (y := xStar)))).pow 4).tendsto xB |>.comp hxB'))
    have hle : P.obj xB + (1 / 4 : ℝ) * ‖xB - xStar‖ ^ 4 ≤ P.obj xStar :=
      le_of_tendsto hql (hφ.tendsto_atTop.eventually hρ_pos |>.mono fun m hm ↦ by
        linarith [hpen (φ m) hm, mul_nonneg hm.le (P.feasibilityMeasure_nonneg (xSeq (φ m)))])
    have hn0 : ‖xB - xStar‖ ^ 4 = 0 := by
      have hnn : 0 ≤ (1 / 4 : ℝ) * ‖xB - xStar‖ ^ 4 := by positivity
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn0))
  have hxL : Tendsto xSeq atTop (𝓝 xStar) := by
    by_contra hn; rw [Metric.tendsto_atTop] at hn; push Not at hn; obtain ⟨ε, _, hf⟩ := hn
    obtain ⟨φ, hφm, hφd⟩ := exists_strictMono_nat_rec (R := fun _ k ↦ ε ≤ dist (xSeq k) xStar)
      fun N _ ↦ by obtain ⟨k, h1, h2⟩ := hf (N + 1); exact ⟨k, h1, h2⟩
    obtain ⟨xB, _, ψ, hψm, hxB'⟩ := hB.tendsto_subseq (fun m ↦ hxB (φ m))
    have hdl : ε ≤ dist xB xStar := ge_of_tendsto ((continuous_id.dist
      (continuous_const (y := xStar))).tendsto xB |>.comp hxB') (Eventually.of_forall fun m ↦
      hφd (ψ m))
    rw [hsub (hφm.comp hψm) hxB', dist_self] at hdl; linarith
  have hloc : ∀ᶠ k in atTop, _root_.IsLocalMin (P.penaltyFunction xStar (ρSeq k)) (xSeq k) := by
    filter_upwards [hρ_pos, hxL.eventually (Metric.ball_mem_nhds xStar (half_pos hr₁))] with k h1 h2
    rw [_root_.IsLocalMin, IsMinFilter, ← nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds h2) Metric.ball_subset_closedBall),
      show xSeq k = xMin k by simp [xSeq, h1]]
    exact eventually_nhdsWithin_of_forall fun x hx ↦ hxMin_min k hx
  have hobj_diff : Tendsto (fun k ↦ P.obj xStar - P.obj (xSeq k)) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds (x := P.obj xStar)).sub (hP.continuous_obj.tendsto xStar |>.comp hxL)
  exact ⟨xSeq, hxL, hloc, squeeze_zero' (hρ_pos.mono fun _ hk ↦ mul_nonneg hk.le
    (P.feasibilityMeasure_nonneg _)) (hρ_pos.mono fun k hk ↦ by
      have h1 := hpen k hk; have h2 : 0 ≤ (1 / 4 : ℝ) * ‖xSeq k - xStar‖ ^ 4 := by positivity
      linarith) hobj_diff, fun k hk ↦ by simp [xSeq, hk]⟩

/-- **Penalty realization theorem (`[AN19]` Theorems 3.1 & 3.2, Theorem 3.4)**. -/
theorem exists_isLocalMin_penalty_and_isCAKKT_isAKKT (P : SocpProblem n p r d) (hP : P.IsC2)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : P.IsLocalMin xStar)
    {ρSeq : ℕ → ℝ} (hρ_lim : Tendsto ρSeq atTop atTop)
    (hρ_pos : ∀ᶠ k in atTop, 0 < ρSeq k) :
    ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin n), Tendsto xSeq atTop (𝓝 xStar) ∧
      (∀ᶠ k in atTop, _root_.IsLocalMin (P.penaltyFunction xStar (ρSeq k)) (xSeq k)) ∧
      Tendsto (fun k ↦ ρSeq k * P.feasibilityMeasure (xSeq k)) atTop (𝓝 0) ∧
      let μSeq : ℕ → EuclideanSpace ℝ (Fin p) := fun k ↦ ρSeq k • P.eqCon (xSeq k)
      let ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1)) :=
        fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))
      P.IsCAKKTSeqAt xStar xSeq μSeq ωSeq ∧ P.IsAKKTSeqAt xStar xSeq μSeq ωSeq ∧
      P.IsCAKKT xStar ∧ P.IsAKKT xStar := by
  obtain ⟨xSeq, hxSeq, hloc, hρQ, hx_off⟩ := penalty_closedBall_seq P hP hxStar hρ_lim hρ_pos
  have h2Q : Tendsto (fun k ↦ 2 * (ρSeq k * P.feasibilityMeasure (xSeq k))) atTop (𝓝 0) := by
    simpa using hρQ.const_mul 2
  let μSeq : ℕ → Vec p := fun k ↦ ρSeq k • P.eqCon (xSeq k)
  let ωSeq : ℕ → (i : Fin r) → Vec (d i + 1) :=
    fun k i ↦ ρSeq k • (euclideanLorentz (d i)).proj (-(P.socCon i (xSeq k)))
  have hω : ∀ k i, ωSeq k i ∈ euclideanLorentz (d i) := fun k i ↦ by
    dsimp only [ωSeq]; by_cases hk : 0 < ρSeq k
    · exact (euclideanLorentz (d i)).smul_mem ((euclideanLorentz (d i)).proj_mem _) hk.le
    · rw [hx_off k hk, (euclideanLorentz (d i)).proj_eq_zero_iff.mpr
        (neg_mem_polar_euclideanLorentz (hxStar.1.2 i)), smul_zero]
      exact (euclideanLorentz (d i)).zero_mem
  have hgrad : Tendsto (fun k ↦ P.lagrangianGrad (xSeq k) (μSeq k) (ωSeq k)) atTop (𝓝 0) := by
    have hc : Continuous (fun x : Vec n ↦ -(‖x - xStar‖ ^ 2 • (x - xStar))) :=
      (((continuous_norm.comp (continuous_id.sub (continuous_const (y := xStar)))).pow 2).smul
        (continuous_id.sub (continuous_const (y := xStar)))).neg
    have hrem : Tendsto (fun k ↦ -(‖xSeq k - xStar‖ ^ 2 • (xSeq k - xStar))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hc.tendsto xStar).comp hxSeq
    refine hrem.congr' (hloc.mono fun k hkmin ↦ ?_)
    have hg0 : gradient (P.penaltyFunction xStar (ρSeq k)) (xSeq k) = 0 := by
      change (InnerProductSpace.toDual ℝ _).symm
        (fderiv ℝ (P.penaltyFunction xStar (ρSeq k)) (xSeq k)) = 0
      rw [_root_.IsLocalMin.fderiv_eq_zero hkmin, map_zero]
    have hge := (P.hasGradientAt_penaltyFunction hP xStar (xSeq k) (ρSeq k)).gradient
    rw [hg0] at hge; exact (eq_neg_of_add_eq_zero_left hge.symm).symm
  have hjordan : ∀ i : Fin r,
      Tendsto (fun k ↦ socJordanMul (P.socCon i (xSeq k)).ofLp (ωSeq k i).ofLp) atTop (𝓝 0) := by
    intro i; rw [tendsto_pi_nhds]; intro ℓ
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) (hρ_pos.mono fun k hkρ ↦ ?_) h2Q)
    set g := P.socCon i (xSeq k); set pk := (euclideanLorentz (d i)).proj (-g)
    rw [show socJordanMul g.ofLp (ωSeq k i).ofLp = ρSeq k • socJordanMul g.ofLp pk.ofLp from by
      ext j; refine Fin.cases (by simp [ωSeq, pk, g, dotProduct_smul])
        (fun _ ↦ by simp [ωSeq, pk, g]; ring) j,
      Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hkρ]
    obtain ⟨hb0, hb1⟩ := socJordanMul_proj_neg_bounds g
    have hc : |(socJordanMul g.ofLp pk.ofLp) ℓ| ≤ ‖pk‖ ^ 2 := Fin.cases hb0 (fun j ↦ by
      have hj := PiLp.norm_apply_le (WithLp.toLp 2 (socTail (socJordanMul g.ofLp pk.ofLp))) j
      rw [Real.norm_eq_abs] at hj; exact le_trans (by simpa [socJordanMul_succ, socTail_apply]
        using hj) hb1) ℓ
    calc ρSeq k * |(socJordanMul g.ofLp pk.ofLp) ℓ| ≤ ρSeq k * ‖pk‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hc hkρ.le
      _ ≤ ρSeq k * (2 * P.feasibilityMeasure (xSeq k)) :=
          mul_le_mul_of_nonneg_left ((P.feasibilityMeasure_sq_le (xSeq k)).2 i) hkρ.le
      _ = 2 * (ρSeq k * P.feasibilityMeasure (xSeq k)) := by ring
  have heqc : ∀ j : Fin p, Tendsto (fun k ↦ P.eqCon (xSeq k) j * μSeq k j) atTop (𝓝 0) :=
    fun j ↦ squeeze_zero' (hρ_pos.mono fun k _ ↦ by
        change 0 ≤ P.eqCon (xSeq k) j * (ρSeq k * P.eqCon (xSeq k) j)
        nlinarith [sq_nonneg (P.eqCon (xSeq k) j)])
      (hρ_pos.mono fun k hkρ ↦ by
        have hsq : P.eqCon (xSeq k) j ^ 2 ≤ ‖P.eqCon (xSeq k)‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
            (f := fun l : Fin p ↦ ‖P.eqCon (xSeq k) l‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j)
        change P.eqCon (xSeq k) j * (ρSeq k * P.eqCon (xSeq k) j) ≤ _
        calc P.eqCon (xSeq k) j * (ρSeq k * P.eqCon (xSeq k) j) =
              ρSeq k * P.eqCon (xSeq k) j ^ 2 := by ring
          _ ≤ ρSeq k * (2 * P.feasibilityMeasure (xSeq k)) :=
              mul_le_mul_of_nonneg_left
                (hsq.trans (P.feasibilityMeasure_sq_le (xSeq k)).1) hkρ.le
          _ = 2 * (ρSeq k * P.feasibilityMeasure (xSeq k)) := by ring) h2Q
  have hAKKT : P.IsAKKTComplementarityAt xStar ωSeq := by
    refine ⟨fun i hiI ↦ ?_, fun i hiB ↦ penalty_bdPos_akkt_compl hP hxSeq hρ_pos hiB⟩
    refine tendsto_const_nhds.congr' ((P.eventually_mem_interior_of_mem_intActiveSet hxSeq hiI
      (hP.continuous_socCon i).continuousAt).mono fun k hk ↦ ?_)
    simp [ωSeq, (euclideanLorentz (d i)).proj_eq_zero_iff.mpr
      (neg_mem_polar_euclideanLorentz (interior_subset hk))]
  exact ⟨xSeq, hxSeq, hloc, hρQ, ⟨hxSeq, hω, hgrad, hjordan, heqc⟩,
    ⟨hxSeq, hω, hgrad, hAKKT⟩, ⟨hxStar.1, xSeq, μSeq, ωSeq, ⟨hxSeq, hω, hgrad, hjordan, heqc⟩⟩,
    ⟨hxStar.1, xSeq, μSeq, ωSeq, ⟨hxSeq, hω, hgrad, hAKKT⟩⟩⟩

private lemma kkt_compl_of_strictAKKTComplementarityAt
    {P : SocpProblem n p r d} {xStar : Vec n} (hfeas : P.IsFeasible xStar)
    {ωSeq : ℕ → (i : Fin r) → Vec (d i + 1)} {cSeq : ℕ → ℝ}
    (hc : ∀ᶠ k in atTop, 0 < cSeq k ∧ cSeq k ≤ 1)
    (hω : ∀ k i, ωSeq k i ∈ euclideanLorentz (d i))
    (hstrict : P.IsStrictAKKTComplementarityAt xStar ωSeq)
    {ωLim : (i : Fin r) → Vec (d i + 1)}
    (hlim : ∀ i, Tendsto (fun k ↦ cSeq k • ωSeq k i) atTop (𝓝 (ωLim i))) :
    ∀ i, ωLim i ∈ euclideanLorentz (d i) ∧ ⟪P.socCon i xStar, ωLim i⟫_ℝ = 0 := by
  intro i
  refine ⟨(euclideanLorentz (d i)).isClosed.mem_of_tendsto (hlim i)
    (hc.mono fun k hk ↦ (euclideanLorentz (d i)).smul_mem (hω k i) hk.1.le), ?_⟩
  have hsmul0 : Tendsto (fun k ↦ ωSeq k i) atTop (𝓝 0) →
      Tendsto (fun k ↦ cSeq k • ωSeq k i) atTop (𝓝 0) := fun h0 ↦ by
    have hn0 : Tendsto (fun k ↦ ‖ωSeq k i‖) atTop (𝓝 0) := by simpa using h0.norm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) (hc.mono fun k ⟨hc0, hc1⟩ ↦ by
        rw [norm_smul, Real.norm_of_nonneg hc0.le]
        exact mul_le_of_le_one_left (norm_nonneg (ωSeq k i)) hc1) hn0)
  rcases P.mem_activeSets_of_isFeasible hfeas i with hi0 | hiB | hiI
  · rw [P.mem_zeroActiveSet_iff.mp hi0, inner_zero_left]
  · rcases hstrict.2 i hiB with h0 | ⟨hbd, hdir⟩
    · rw [tendsto_nhds_unique (hlim i) (hsmul0 h0), inner_zero_right]
    · set uStar := -(‖tailLp (P.socCon i xStar)‖⁻¹ • tailLp (P.socCon i xStar))
      have hdir' :
          Tendsto (fun k ↦ ‖tailLp (ωSeq k i)‖⁻¹ • tailLp (ωSeq k i)) atTop (𝓝 uStar) := hdir
      have hh : ωLim i 0 = ‖tailLp (ωLim i)‖ :=
        tendsto_nhds_unique (((PiLp.continuous_apply 2 _ 0).tendsto _).comp (hlim i))
          (((continuous_norm.comp continuous_tailLp).tendsto _ |>.comp (hlim i)).congr'
            ((hbd.and hc).mono fun k ⟨hkb, hc0, _⟩ ↦ by
              have hkb_eq : ‖tailLp (ωSeq k i)‖ = ωSeq k i 0 :=
                (mem_boundaryPos_euclideanLorentz_iff.mp hkb).1
              dsimp only [Function.comp_def]
              rw [tailLp_smul, norm_smul, Real.norm_of_nonneg hc0.le, hkb_eq]; rfl))
      have ht : tailLp (ωLim i) = ‖tailLp (ωLim i)‖ • uStar :=
        tendsto_nhds_unique (continuous_tailLp.tendsto _ |>.comp (hlim i))
          ((((continuous_norm.comp continuous_tailLp).tendsto _ |>.comp
            (hlim i)).smul hdir').congr' ((hbd.and hc).mono fun k ⟨hkb, hc0, _⟩ ↦ by
              have hp : 0 < ‖tailLp (ωSeq k i)‖ := (socTail_ne_zero_of_mem_boundaryPos hkb).1
              dsimp only [Function.comp_def]
              rw [tailLp_smul, norm_smul, Real.norm_of_nonneg hc0.le, smul_smul, mul_assoc,
                mul_inv_cancel₀ hp.ne', mul_one]))
      obtain ⟨_, _, hr_pos, hr_eq⟩ := P.pos_head_and_norm_tail_of_mem_bdPosActiveSet hiB
      have hr_pos' : 0 < ‖tailLp (P.socCon i xStar)‖ := hr_pos
      have hr_eq' : ‖tailLp (P.socCon i xStar)‖ = P.socCon i xStar 0 := hr_eq
      rw [PiLp.inner_apply, show ∑ ℓ : Fin (d i + 1), ⟪(P.socCon i xStar).ofLp ℓ,
          (ωLim i).ofLp ℓ⟫_ℝ = (P.socCon i xStar).ofLp ⬝ᵥ (ωLim i).ofLp from by
          simp [dotProduct, mul_comm], dotProduct_eq_head_add_socTail, ← inner_tailLp_eq,
        ht, ← hr_eq', hh, inner_smul_right, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq]; field_simp [hr_pos'.ne']; ring
  · rw [tendsto_nhds_unique (hlim i) (hsmul0 (hstrict.1 i hiI)), inner_zero_right]

private lemma exists_subseq_tendsto_prod_of_bound {p r : ℕ} {d : Fin r → ℕ} {C : ℝ}
    (μ : ℕ → Vec p) (ω : ℕ → (i : Fin r) → Vec (d i + 1))
    (hC : ∀ k, ‖μ k‖ ≤ C ∧ ∀ i, ‖ω k i‖ ≤ C) :
    ∃ (μB : Vec p) (ωB : (i : Fin r) → Vec (d i + 1)) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Tendsto (μ ∘ ψ) atTop (𝓝 μB) ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ωB) := by
  have hm : ∀ k, (μ k, ω k) ∈ Metric.closedBall (0 : Vec p) C ×ˢ
      Set.pi univ fun i ↦ Metric.closedBall (0 : Vec (d i + 1)) C := fun k ↦
    ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (hC k).1),
      fun i _ ↦ Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using (hC k).2 i)⟩
  obtain ⟨⟨μB, ωB⟩, _, ψ, hψ, hl⟩ := ((isCompact_closedBall 0 C).prod (isCompact_univ_pi fun i ↦
    isCompact_closedBall 0 C)).tendsto_subseq hm
  exact ⟨μB, ωB, ψ, hψ, continuous_fst.tendsto _ |>.comp hl, continuous_snd.tendsto _ |>.comp hl⟩

private lemma exists_strictMono_tendsto_atTop_of_not_bdd (u : ℕ → ℝ)
    (hunb : ¬ ∃ C : ℝ, ∀ k, u k ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ m, 0 < u (φ m)) ∧ Tendsto (u ∘ φ) atTop atTop := by
  obtain ⟨φ, hm, hg⟩ := exists_strictMono_nat_rec (R := fun m k ↦ (m : ℝ) + 1 < u k) fun N m ↦ by
    let C₀ : ℝ := max ((m : ℝ) + 1) (∑ j ∈ Finset.range (N + 1), max (u j) 0)
    by_contra hn; push Not at hn
    exact hunb ⟨C₀, fun k ↦ by
      by_cases hk : k ≤ N
      · exact (le_max_left _ 0).trans ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _))
      · exact (hn k (not_le.mp hk)).trans (le_max_left _ _)⟩
  exact ⟨φ, hm, fun m ↦ lt_trans (by positivity) (hg m),
    tendsto_atTop_mono (fun m ↦ (le_of_lt (hg m)).trans' (by linarith)) tendsto_natCast_atTop_atTop⟩

private lemma exists_multiplier_bound_of_hasRobinsonCQ {P : SocpProblem n p r d}
    {xStar : Vec n} {xSeq : ℕ → Vec n} {μSeq : ℕ → Vec p}
    {ωSeq : ℕ → (i : Fin r) → Vec (d i + 1)}
    (h : P.IsAKKTSeqAt xStar xSeq μSeq ωSeq) (hP : P.IsC2) (hrcq : P.HasRobinsonCQ xStar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖μSeq k‖ ≤ C ∧ ∀ i, ‖ωSeq k i‖ ≤ C := by
  rw [hasRobinsonCQ_def] at hrcq; obtain ⟨hfeas, hsurj, dVec, hd_eq, hd_int⟩ := hrcq
  by_contra hunb
  have hunb_sum : ¬ ∃ C : ℝ, ∀ k, ‖μSeq k‖ + ∑ i : Fin r, ‖ωSeq k i‖ ≤ C := by
    rintro ⟨C, hC⟩; refine hunb ⟨max C 0, le_max_right _ _, fun k ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · have hs := Finset.sum_nonneg (s := Finset.univ) fun (i : Fin r) _ ↦ norm_nonneg (ωSeq k i)
      exact le_trans (by linarith [hC k, hs]) (le_max_left C 0)
    · have hi := Finset.single_le_sum (fun (j : Fin r) _ ↦ norm_nonneg (ωSeq k j))
        (Finset.mem_univ i)
      exact le_trans (by linarith [norm_nonneg (μSeq k), hC k, hi]) (le_max_left C 0)
  obtain ⟨φ₁, hφ₁, hMp, hMl⟩ := exists_strictMono_tendsto_atTop_of_not_bdd
    (fun k ↦ ‖μSeq k‖ + ∑ i : Fin r, ‖ωSeq k i‖) hunb_sum
  obtain ⟨φ₂, hφ₂, hS₂⟩ :=
    (show P.IsAKKTSeqAt xStar (xSeq ∘ φ₁) (μSeq ∘ φ₁) (ωSeq ∘ φ₁) from
      ⟨h.1.comp hφ₁.tendsto_atTop, fun k i ↦ h.2.1 (φ₁ k) i, h.2.2.1.comp hφ₁.tendsto_atTop,
        fun i hi ↦ (h.2.2.2.1 i hi).comp hφ₁.tendsto_atTop,
        fun i hi ε hε ↦ hφ₁.tendsto_atTop.eventually (h.2.2.2.2 i hi ε hε)⟩).exists_strictAKKTSeqAt
  let φ := φ₁ ∘ φ₂; let M : ℕ → ℝ := fun k ↦ ‖μSeq (φ k)‖ + ∑ i : Fin r, ‖ωSeq (φ k) i‖
  have hMp' : ∀ k, 0 < M k := fun k ↦ hMp (φ₂ k)
  let μT : ℕ → Vec p := fun k ↦ (M k)⁻¹ • μSeq (φ k)
  let ωT : ℕ → (i : Fin r) → Vec (d i + 1) := fun k i ↦ (M k)⁻¹ • ωSeq (φ k) i
  obtain ⟨μBar, ωBar, ψ, hψ, hμBl, hωBl'⟩ := exists_subseq_tendsto_prod_of_bound μT ωT fun k ↦
    ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hMp' k).le), inv_mul_le_one₀ (hMp' k)]
        linarith [Finset.sum_nonneg (s := Finset.univ)
          fun (i : Fin r) _ ↦ norm_nonneg (ωSeq (φ k) i)],
     fun i ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hMp' k).le), inv_mul_le_one₀ (hMp' k)]
        linarith [norm_nonneg (μSeq (φ k)), Finset.single_le_sum
          (fun (j : Fin r) _ ↦ norm_nonneg (ωSeq (φ k) j)) (Finset.mem_univ i)]⟩
  have hωBl : ∀ i, Tendsto (fun k ↦ ωT (ψ k) i) atTop (𝓝 (ωBar i)) :=
    fun i ↦ (continuous_apply i).tendsto _ |>.comp hωBl'
  have hMs := (hMl.comp hφ₂.tendsto_atTop).comp hψ.tendsto_atTop
  have hc_ev : ∀ᶠ k in atTop, 0 < (M (ψ k))⁻¹ ∧ (M (ψ k))⁻¹ ≤ 1 :=
    (hMs.eventually_ge_atTop 1).mono fun k hk ↦
      ⟨inv_pos.mpr (by linarith [show 1 ≤ M (ψ k) from hk]),
        inv_le_one_of_one_le₀ (by linarith [show 1 ≤ M (ψ k) from hk])⟩
  obtain ⟨hx₃, hω₃, hgrad₃, hcomp₃⟩ := hS₂.comp_strictMono hψ
  have hc_bar := kkt_compl_of_strictAKKTComplementarityAt hfeas hc_ev hω₃ hcomp₃ hωBl
  have hstat : (fderiv ℝ P.eqCon xStar).adjoint μBar -
      ∑ i : Fin r, (fderiv ℝ (P.socCon i) xStar).adjoint (ωBar i) = 0 := by
    have hL1 : Tendsto (fun k ↦ (M (ψ k))⁻¹ •
        P.lagrangianGrad (xSeq (φ (ψ k))) (μSeq (φ (ψ k))) (ωSeq (φ (ψ k)))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) • (0 : Vec n) = 0 := zero_smul _ _
      have ht := (tendsto_inv_atTop_zero.comp hMs).smul hgrad₃
      dsimp only [Function.comp_def, φ] at ht ⊢; rwa [h0] at ht
    have hL2 : Tendsto (fun k ↦ (M (ψ k))⁻¹ •
        P.lagrangianGrad (xSeq (φ (ψ k))) (μSeq (φ (ψ k))) (ωSeq (φ (ψ k)))) atTop
        (𝓝 ((fderiv ℝ P.eqCon xStar).adjoint μBar -
          ∑ i : Fin r, (fderiv ℝ (P.socCon i) xStar).adjoint (ωBar i))) := by
      have heq : (fun k ↦ (M (ψ k))⁻¹ •
            P.lagrangianGrad (xSeq (φ (ψ k))) (μSeq (φ (ψ k))) (ωSeq (φ (ψ k)))) =
          fun k ↦ (M (ψ k))⁻¹ • gradient P.obj (xSeq (φ (ψ k))) +
            (fderiv ℝ P.eqCon (xSeq (φ (ψ k)))).adjoint (μT (ψ k)) -
            ∑ i : Fin r, (fderiv ℝ (P.socCon i) (xSeq (φ (ψ k)))).adjoint (ωT (ψ k) i) := by
        funext k; rw [P.lagrangianGrad_eq hP, smul_sub, smul_add, Finset.smul_sum]
        simp only [← map_smul]; rfl
      rw [heq]
      have hgo : Continuous (gradient P.obj) := by
        rw [show gradient P.obj = fun x ↦ (InnerProductSpace.toDual ℝ (Vec n)).symm
          (fderiv ℝ P.obj x) from funext fun _ ↦ rfl]
        exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (hP.1.continuous_fderiv (by norm_num))
      have hobj :
          Tendsto (fun k ↦ (M (ψ k))⁻¹ • gradient P.obj (xSeq (φ (ψ k)))) atTop (𝓝 0) := by
        have ht := (tendsto_inv_atTop_zero.comp hMs).smul (hgo.tendsto xStar |>.comp hx₃)
        have h0 : (0 : ℝ) • gradient P.obj xStar = 0 := zero_smul _ _
        dsimp only [Function.comp_def, φ] at ht ⊢; rwa [h0] at ht
      have htot := (hobj.add (tendsto_adjoint_apply hP.2.1 hx₃ hμBl)).sub
        (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_adjoint_apply (hP.2.2 i) hx₃ (hωBl i))
      rwa [zero_add] at htot
    exact tendsto_nhds_unique hL2 hL1
  have hsum0 :
      ∑ i : Fin r, ⟪P.socCon i xStar + fderiv ℝ (P.socCon i) xStar dVec, ωBar i⟫_ℝ = 0 := by
    have h0 := congrArg (fun v ↦ ⟪v, dVec⟫_ℝ) hstat
    rw [inner_zero_left, inner_sub_left, sum_inner, ContinuousLinearMap.adjoint_inner_left,
      hd_eq, inner_zero_right, zero_sub, neg_eq_zero] at h0
    calc _ = ∑ i : Fin r, ⟪(fderiv ℝ (P.socCon i) xStar).adjoint (ωBar i), dVec⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [inner_add_left, (hc_bar i).2, zero_add,
              real_inner_comm, ContinuousLinearMap.adjoint_inner_left]
        _ = 0 := h0
  have hω0 : ∀ i : Fin r, ωBar i = 0 := fun i ↦ by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ ⟪P.socCon j xStar + fderiv ℝ (P.socCon j) xStar dVec, ωBar j⟫_ℝ := fun j _ ↦ by
      have hj : ωBar j ∈ ProperCone.innerDual (euclideanLorentz (d j) : Set _) := by
        rw [(isSelfDual_euclideanLorentz (d j)).innerDual_eq]; exact (hc_bar j).1
      exact hj (interior_subset (hd_int j))
    have hi_eq := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    by_contra hne
    have hi_d : ωBar i ∈ ProperCone.innerDual (euclideanLorentz (d i) : Set _) := by
      rw [(isSelfDual_euclideanLorentz (d i)).innerDual_eq]; exact (hc_bar i).1
    linarith [ProperCone.inner_pos_of_mem_interior_of_mem_innerDual (hd_int i) hi_d hne]
  have hμ0 : μBar = 0 := by
    have hadj0 : (fderiv ℝ P.eqCon xStar).adjoint μBar = 0 := by simpa [hω0] using hstat
    obtain ⟨v, hv⟩ := hsurj μBar
    exact inner_self_eq_zero.mp (by
      conv_lhs => rhs; rw [← hv]
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj0, inner_zero_left])
  have heq1 : ∀ k, ‖μT (ψ k)‖ + ∑ i : Fin r, ‖ωT (ψ k) i‖ = 1 := fun k ↦ by
    have hp := hMp' (ψ k)
    simp only [μT, ωT, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← Finset.mul_sum,
      ← mul_add]; exact inv_mul_cancel₀ hp.ne'
  have hn1 := tendsto_nhds_unique (hμBl.norm.add (tendsto_finsetSum Finset.univ fun i _ ↦
    (hωBl i).norm)) (tendsto_const_nhds.congr fun k ↦ (heq1 k).symm)
  simp [hμ0, hω0] at hn1

/-- **`[AN19]` Theorem 3.3 (boundedness and KKT convergence under Robinson CQ)**: under `C^2`
regularity and `P.HasRobinsonCQ xStar`, any AKKT sequence `(xSeq, μSeq, ωSeq)` at `xStar` has
bounded multipliers and admits a subsequence `StrictMono φ` along which `(μSeq (φ k), ωSeq (φ k))`
converges to KKT multipliers `(μStar, ωStar)` satisfying `P.IsKKTPoint xStar μStar ωStar`. -/
theorem IsAKKTSeqAt.exists_subseq_isKKTPoint_of_hasRobinsonCQ {P : SocpProblem n p r d}
    {xStar : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {μSeq : ℕ → EuclideanSpace ℝ (Fin p)}
    {ωSeq : ℕ → (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))}
    (h : P.IsAKKTSeqAt xStar xSeq μSeq ωSeq) (hP : P.IsC2) (hrcq : P.HasRobinsonCQ xStar) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖μSeq k‖ ≤ C ∧ ∀ i, ‖ωSeq k i‖ ≤ C) ∧
      ∃ (μStar : EuclideanSpace ℝ (Fin p))
        (ωStar : (i : Fin r) → EuclideanSpace ℝ (Fin (d i + 1))) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (μSeq ∘ φ) atTop (𝓝 μStar) ∧
        Tendsto (ωSeq ∘ φ) atTop (𝓝 ωStar) ∧ P.IsKKTPoint xStar μStar ωStar := by
  have hfeas : P.IsFeasible xStar := (P.hasRobinsonCQ_def xStar ▸ hrcq).1
  obtain ⟨C, hC0, hC⟩ := exists_multiplier_bound_of_hasRobinsonCQ h hP hrcq
  obtain ⟨φ₁, hφ₁, hS₁⟩ := h.exists_strictAKKTSeqAt
  obtain ⟨μStar, ωStar, φ₂, hφ₂, hμl, hωl⟩ := exists_subseq_tendsto_prod_of_bound (μSeq ∘ φ₁)
    (ωSeq ∘ φ₁) (fun k ↦ hC (φ₁ k))
  let φ := φ₁ ∘ φ₂; obtain ⟨hx₂, hω₂, hgrad₂, hcomp₂⟩ := hS₁.comp_strictMono hφ₂
  have hcs := kkt_compl_of_strictAKKTComplementarityAt hfeas (cSeq := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, le_rfl⟩) hω₂ hcomp₂ (ωLim := ωStar) fun i ↦ by
      have hi := (continuous_apply i).tendsto _ |>.comp hωl
      simpa [Function.comp_def, φ] using hi
  have htr : Tendsto (fun k ↦ (xSeq (φ k), μSeq (φ k), ωSeq (φ k))) atTop
      (𝓝 (xStar, μStar, ωStar)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact (show Tendsto (xSeq ∘ φ) atTop (𝓝 xStar) from hx₂).prodMk (hμl.prodMk hωl)
  have hgs := (P.continuous_lagrangianGrad hP).tendsto (xStar, μStar, ωStar) |>.comp htr
  refine ⟨⟨C, hC0, hC⟩, μStar, ωStar, φ, hφ₁.comp hφ₂, hμl, hωl, ?_⟩
  rw [isKKTPoint_iff]
  exact ⟨hfeas, fun i ↦ (hcs i).1, tendsto_nhds_unique hgs hgrad₂, fun i ↦ (hcs i).2⟩

end PenaltyAndRobinsonCQ

end SocpProblem

end Papers.arxiv_2310_01971
