module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, Giovanni Bruccola, Gabriele
   Scrivanti, The Hung Tran, "Forward-Backward algorithms for weakly convex problems",
   arXiv:2303.14021 (v1), https://arxiv.org/abs/2303.14021. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14021.Defs

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Proximal Operators, Approximate Criticality, and Standing Algorithm Setup

Formalizes Section 3 and the standing sharpness, problem, iterate, and
step-size definitions of Sections 4–5 of Bednarczuk, Bruccola, Scrivanti, and Tran,
*Forward-Backward algorithms for weakly convex problems* (`arXiv:2303.14021v1`,
`13_arxiv.tex`), strictly inside
`namespace Papers.arxiv_2303_14021`.

## Main declarations

* `proxMap`, `proxMap_eq_epsProxSet_zero`, `multivaluedDom_proxMap_eq_univ_of_bddBelow`,
  `not_multivaluedDom_proxMap_eq_univ_of_bddBelow_hilbert`, `existsUnique_mem_proxMap_of_lt`,
  `multivaluedDom_proxMap_eq_univ`, `norm_sub_le_of_mem_proxMap`, `lipschitzWith_proxMap`,
  `epsCritSet`, `mem_proxMap_self_iff_isEpsCritical`:
  Section 3 exact proximal operator (`\label{def:prox}`, `13_arxiv.tex:543–557`), proper-space
  bounded-below proximal domain theorem and infinite-dimensional Hilbert `ℓ^2` counterexample,
  `(1 - α * ρ)⁻¹`-Lipschitz continuity, and `C`-`ε`-critical point set.
* `cor_proxsub_2`, `not_cor_proxsub_2_forall`, `smul_sub_mem_proxEpsSubdiff_zero_of_mem_proxMap`:
  Lemma 1 together with a counterexample to universal perturbation
  quantification on `ℝ`, and Remark 1 (`13_arxiv.tex:623`).
* `solutionSet`, `IsLocallySharp`, `IsGloballySharp`,
  `forall_pos_isLocallySharp_iff_isGloballySharp`, `critLower`, `critUpper`: Definition 7 and
  criticality radii `τ₁(ε), τ₂(ε)` (`\eqref{eq: t12}`).
* `IsFBProblem`, `IsInexactFBSeq`, `StepSizeConditions`, `tubeLower`, `tubeUpper`:
  Assumption 1, Algorithm 1, Assumption 2, and convergence-tube thresholds `E⁻, E⁺`.

## Source correspondence

Anchored to `13_arxiv.tex` (`arXiv:2303.14021v1`):

* `\label{def:prox}` (`13_arxiv.tex:543, 551, 556–557`), `\label{def:epssol}`
  (`13_arxiv.tex:569`), `\label{def:eps_prox}` (`13_arxiv.tex:580`), `\label{def:crit}`
  (`13_arxiv.tex:595`), `\label{cor:proxsub:2}` (`13_arxiv.tex:613`), Remark 1
  (`13_arxiv.tex:623`):
  `proxMap`, `multivaluedDom_proxMap_eq_univ_of_bddBelow`,
  `not_multivaluedDom_proxMap_eq_univ_of_bddBelow_hilbert`, `existsUnique_mem_proxMap_of_lt`,
  `multivaluedDom_proxMap_eq_univ`, `norm_sub_le_of_mem_proxMap`, `lipschitzWith_proxMap`,
  `mem_proxMap_self_iff_isEpsCritical`, `epsCritSet`, `cor_proxsub_2`, `not_cor_proxsub_2_forall`,
  `smul_sub_mem_proxEpsSubdiff_zero_of_mem_proxMap`.
* `\label{def:sharpness}` (`13_arxiv.tex:652`), `\label{eq: t12}` (`13_arxiv.tex:708`),
  `\label{assu:problem}` (`13_arxiv.tex:895`), `\label{alg:epsFB}` (`13_arxiv.tex:907`),
  `\label{assu:conditions}` (`13_arxiv.tex:1005`):
  `solutionSet`, `IsLocallySharp`, `IsGloballySharp`,
  `forall_pos_isLocallySharp_iff_isGloballySharp`, `critLower`, `critUpper`, `IsFBProblem`,
  `IsInexactFBSeq`, `StepSizeConditions`, `tubeLower`, `tubeUpper`.

## Formalization notes

* Definition 3 (`\label{def:prox}`, `13_arxiv.tex:551`, `arXiv:2303.14021v1`): states on a
  general Hilbert space `X` that when `h` is bounded from below (without assuming `1 / α > ρ`),
  `dom prox_{α h} = X`. This holds on proper spaces (in particular finite-dimensional Hilbert
  spaces) for proper lower-semicontinuous `h` (`multivaluedDom_proxMap_eq_univ_of_bddBelow`),
  whereas on `ℓ^2(ℕ, ℝ)` there exist `h ∈ Γ_2` with `h ≥ 0` and `α = 1` such that
  `prox_{α h}(0) = ∅` (`not_multivaluedDom_proxMap_eq_univ_of_bddBelow_hilbert`).
* Lemma 1 (`\label{cor:proxsub:2}`, `13_arxiv.tex:612–619`, `arXiv:2303.14021v1`): states
  universal quantification "for any `e ∈ X`" with `‖e‖ ^ 2 / (2 * α) ≤ ε`, whereas the cited
  perturbation theorem (and its application in the proof of Proposition 4, `13_arxiv.tex:949`) is
  existential. Disproved on `h(x) = x ^ 2 / 2` in `not_cor_proxsub_2_forall`; proved existentially
  in `cor_proxsub_2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_14021

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Proximal operators, `ε`-criticality, and perturbation inclusions -/

section ProximalOperators

/-- Exact proximal set `{x | IsMinOn (fun z ↦ h z + ‖z - y‖ ^ 2 / (2 * α)) univ x}` of an
extended-real functional `h : X → EReal` with step parameter `α : ℝ` at `y : X`. -/
def proxMap {X : Type*} [SeminormedAddCommGroup X] (α : ℝ) (h : X → EReal) (y : X) : Set X :=
  {x : X | IsMinOn (fun z ↦ h z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) univ x}

/-- Definitional unfolding of `proxMap`. -/
theorem proxMap_def {X : Type*} [SeminormedAddCommGroup X] (α : ℝ) (h : X → EReal) (y : X) :
    proxMap α h y =
      {x : X | IsMinOn (fun z ↦ h z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) univ x} := rfl

@[simp, grind =]
theorem mem_proxMap_iff {X : Type*} [SeminormedAddCommGroup X] {α : ℝ} {h : X → EReal} {x y : X} :
    x ∈ proxMap α h y ↔
      IsMinOn (fun z ↦ h z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) univ x := Iff.rfl

/-- For proper `h`, `proxMap α h y` coincides with `epsProxSet 0 α h y`. -/
theorem proxMap_eq_epsProxSet_zero {X : Type*} [SeminormedAddCommGroup X] {α : ℝ} {h : X → EReal}
    (hh : TauCeti.IsProper h) (y : X) :
    proxMap α h y = epsProxSet 0 α h y := by
  have hprop : TauCeti.IsProper (fun z : X ↦ h z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hh.ne_bot z, EReal.coe_ne_bot _⟩, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
    exact ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩
  ext x
  rw [mem_proxMap_iff, mem_epsProxSet_iff, isEpsSolution_zero_iff_isMinOn hprop]

/-- On a proper seminormed additive group `X`, if `h : X → EReal` is proper, lower semicontinuous,
and bounded from below, then `multivaluedDom (proxMap α h) = univ` for every `α > 0`. -/
theorem multivaluedDom_proxMap_eq_univ_of_bddBelow {X : Type*} [SeminormedAddCommGroup X]
    [ProperSpace X] {α : ℝ} {h : X → EReal} (hh : TauCeti.IsProper h)
    (hlsc : LowerSemicontinuous h) (hbdd : ∃ m : ℝ, ∀ x : X, (m : EReal) ≤ h x) (hα : 0 < α) :
    multivaluedDom (proxMap α h) = univ := by
  ext y; simp only [mem_multivaluedDom_iff, mem_univ, iff_true]
  obtain ⟨m, hm⟩ := hbdd; obtain ⟨x₀, hx₀_top⟩ := hh.exists_ne_top
  set φ : X → EReal := fun z ↦ h z + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)
  have hcont : Continuous (fun z : X ↦ ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (((continuous_id.sub continuous_const).norm.pow 2).div_const _)
  have hφ_lsc : LowerSemicontinuous φ := hlsc.add' hcont.lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  set v₀ : ℝ := (h x₀).toReal + ‖x₀ - y‖ ^ 2 / (2 * α)
  set R : ℝ := max ‖x₀ - y‖ (Real.sqrt (max 0 (2 * α * (v₀ - m))))
  have hx₀_ball : x₀ ∈ Metric.closedBall y R := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left _ _
  obtain ⟨xStar, -, hxStar_min⟩ := (hφ_lsc.lowerSemicontinuousOn (Metric.closedBall y R)
    ).exists_isMinOn ⟨x₀, hx₀_ball⟩ (isCompact_closedBall y R)
  refine ⟨xStar, ?_⟩
  rw [mem_proxMap_iff, isMinOn_univ_iff]
  intro z
  by_cases hz : z ∈ Metric.closedBall y R
  · exact hxStar_min hz
  · have hR_lt : R < ‖z - y‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hsq : max 0 (2 * α * (v₀ - m)) ≤ ‖z - y‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hR_lt.le) 2
      rwa [Real.sq_sqrt (le_max_left _ _)] at hpow
    have hv₀_le : v₀ ≤ m + ‖z - y‖ ^ 2 / (2 * α) := by
      linarith [(le_div_iff₀' (by positivity : 0 < 2 * α)).2 ((le_max_right _ _).trans hsq)]
    calc φ xStar ≤ φ x₀ := hxStar_min hx₀_ball
      _ = (v₀ : EReal) := by simp [φ, v₀, EReal.coe_toReal hx₀_top (hh.ne_bot x₀)]
      _ ≤ (m : EReal) + ((‖z - y‖ ^ 2 / (2 * α) : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hv₀_le
      _ ≤ φ z := add_le_add (hm z) le_rfl

private lemma convexOn_norm_sq_comp_linearMap {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] (L : F →ₗ[ℝ] F) : ConvexOn ℝ univ (fun x : F ↦ ‖L x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]
  have htri : ‖a • L x + b • L y‖ ≤ a * ‖L x‖ + b * ‖L y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  obtain rfl : b = 1 - a := by linarith
  nlinarith [sq_nonneg (‖L x‖ - ‖L y‖), mul_nonneg ha hb]

/-- On the infinite-dimensional real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, there exist `ρ, α : ℝ`
and a nonnegative functional `h ∈ Γ_ρ` with `0 < α` such that `proxMap α h 0 = ∅`, hence
`multivaluedDom (proxMap α h) ≠ univ`. -/
theorem not_multivaluedDom_proxMap_eq_univ_of_bddBelow_hilbert :
    ∃ (ρ α : ℝ) (h : lp (fun _ : ℕ ↦ ℝ) 2 → EReal),
      IsGammaRho ρ h ∧ (∀ x, (0 : EReal) ≤ h x) ∧ 0 < α ∧
        proxMap α h 0 = ∅ ∧ multivaluedDom (proxMap α h) ≠ univ := by
  let w : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ((n : ℝ) + 2)
  have hw_pos (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hw_le (n : ℕ) : w n ≤ 1 := div_le_one_of_le₀
    (Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
  have hw_mul (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) : ‖w n * x n‖ ≤ ‖x n‖ := by
    rw [norm_mul, Real.norm_of_nonneg (hw_pos n).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw_le n)
  let D₀ : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ w n * x n, (lp.memℓp x).mono' (hw_mul x)⟩
      map_add' := fun x y ↦ by ext n; change w n * (x n + y n) = w n * x n + w n * y n; ring
      map_smul' := fun c x ↦ by ext n; change w n * (c * x n) = c * (w n * x n); ring }
  let D : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    D₀.mkContinuous 1 fun x ↦ by rw [one_mul]; exact lp.norm_mono (by norm_num) (hw_mul x)
  let hR : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun x ↦ max (1 - ‖x‖ ^ 2) (‖D x‖ ^ 2)
  let h : lp (fun _ : ℕ ↦ ℝ) 2 → EReal := fun x ↦ (hR x : EReal)
  have hh_gamma : IsGammaRho 2 h := by
    refine ⟨TauCeti.isProper_coe hR, (continuous_coe_real_ereal.comp
      ((continuous_const.sub (continuous_norm.pow 2)).max ((D.continuous.norm).pow 2))
      ).lowerSemicontinuous, VariationalAnalysis.isWeaklyConvexEReal_of_isWeaklyConvexOn ?_⟩
    rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
    refine ⟨by norm_num, ((convexOn_const 1 convex_univ).sup
      ((convexOn_norm_sq_comp_linearMap D.toLinearMap).add
        (convexOn_norm_sq_comp_linearMap LinearMap.id))).congr fun x _ ↦ ?_⟩
    change max 1 (‖D x‖ ^ 2 + ‖x‖ ^ 2) = max (1 - ‖x‖ ^ 2) (‖D x‖ ^ 2) + 2 / 2 * ‖x‖ ^ 2
    rw [show 2 / 2 * ‖x‖ ^ 2 = ‖x‖ ^ 2 by ring, ← max_add_add_right, sub_add_cancel]
  have hemp : proxMap 1 h 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_proxMap_iff, isMinOn_univ_iff] at hx
    have hgt : 1 / 2 < hR x + ‖x‖ ^ 2 / 2 := by
      rcases lt_or_ge (‖x‖ ^ 2) 1 with hlt | hge
      · linarith [le_max_left (1 - ‖x‖ ^ 2) (‖D x‖ ^ 2)]
      · have hx_ne : x ≠ 0 := by rintro rfl; norm_num [lp.norm_zero] at hge
        have ⟨n₀, hn₀⟩ : ∃ n : ℕ, x n ≠ 0 := by
          by_contra! hall; exact hx_ne (lp.ext (funext hall))
        have hDx_ne : D x ≠ 0 := fun hD0 ↦
          mul_ne_zero (hw_pos n₀).ne' hn₀ (by change (D x) n₀ = 0; rw [hD0]; rfl)
        linarith [sq_pos_of_pos (norm_pos_iff.2 hDx_ne), le_max_right (1 - ‖x‖ ^ 2) (‖D x‖ ^ 2)]
    let δ : ℝ := hR x + ‖x‖ ^ 2 / 2 - 1 / 2
    have hδ : 0 < δ := sub_pos.2 hgt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    set ek : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 k 1
    have hek_norm : ‖ek‖ = 1 := by simp [ek]
    have hDek : D ek = lp.single 2 k (w k) := by
      ext n
      change w n * lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 n =
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (w k) n
      rcases eq_or_ne n k with rfl | hnk
      · rw [lp.single_apply_self, lp.single_apply_self, mul_one]
      · rw [lp.single_apply_ne _ _ _ hnk, lp.single_apply_ne _ _ _ hnk, mul_zero]
    have hDek_sq : ‖D ek‖ ^ 2 = 1 / ((k : ℝ) + 2) := by
      rw [hDek, lp.norm_single (by norm_num), Real.norm_of_nonneg (hw_pos k).le]
      dsimp [w]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hhR_ek : hR ek = 1 / ((k : ℝ) + 2) := by
      dsimp [hR]; rw [hek_norm, hDek_sq, one_pow, sub_self, max_eq_right (by positivity)]
    have hmin_ek := hx ek
    simp only [h, sub_zero, mul_one, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_ek
    rw [hhR_ek, hek_norm, one_pow] at hmin_ek
    have hinv_lt : 1 / ((k : ℝ) + 2) < δ :=
      (div_lt_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ hδ).1 (by linarith :
        1 / δ < (k : ℝ) + 2)])
    dsimp [δ] at hinv_lt
    linarith
  refine ⟨2, 1, h, hh_gamma,
    fun x ↦ EReal.coe_nonneg.2 ((sq_nonneg ‖D x‖).trans (le_max_right _ _)),
    zero_lt_one, hemp, fun huniv ↦ ?_⟩
  have hmem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ multivaluedDom (proxMap 1 h) := by
    rw [huniv]; exact mem_univ 0
  rw [mem_multivaluedDom_iff, hemp] at hmem
  exact Set.not_nonempty_empty hmem

/-- Set of `C`-`ε`-critical points `{x : X | 0 ∈ proxEpsSubdiff C ε h x}` of `h : X → EReal` on a
real inner product space `X`. -/
def epsCritSet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (C ε : ℝ)
    (h : X → EReal) : Set X :=
  {x : X | IsEpsCritical C ε h x}

/-- Definitional unfolding of `epsCritSet`. -/
theorem epsCritSet_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (C ε : ℝ)
    (h : X → EReal) :
    epsCritSet C ε h = {x : X | IsEpsCritical C ε h x} := rfl

@[simp, grind =]
theorem mem_epsCritSet_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C ε : ℝ} {h : X → EReal} {x : X} :
    x ∈ epsCritSet C ε h ↔ (0 : X) ∈ proxEpsSubdiff C ε h x := Iff.rfl

section HilbertProx

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- On a real Hilbert space `X`, when `h ∈ Γ_ρ(X)`, `0 < α`, and `α * ρ < 1`, `proxMap α h y` is a
singleton at every `y : X`. -/
theorem existsUnique_mem_proxMap_of_lt [CompleteSpace X] {ρ α : ℝ} {h : X → EReal}
    (hh : IsGammaRho ρ h) (hα : 0 < α) (hαρ : α * ρ < 1) (y : X) :
    ∃! x : X, x ∈ proxMap α h y := by
  set τ : ℝ≥0 := Real.toNNReal α
  have hτ : 0 < τ := Real.toNNReal_pos.2 hα
  have hτ_coe : (τ : ℝ) = α := Real.coe_toNNReal α hα.le
  rw [proxMap_eq_epsProxSet_zero hh.isProper,
    VariationalAnalysis.epsProxSet_zero_eq_moreauYosidaResolvent hh.isProper hα]
  exact TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
    hh.isProper hh.lowerSemicontinuous hh.geodesicallyConvex hτ (by rw [hτ_coe]; linarith) y

/-- On a real Hilbert space `X`, when `h ∈ Γ_ρ(X)`, `0 < α`, and `α * ρ < 1`,
`multivaluedDom (proxMap α h) = univ`. -/
theorem multivaluedDom_proxMap_eq_univ [CompleteSpace X] {ρ α : ℝ} {h : X → EReal}
    (hh : IsGammaRho ρ h) (hα : 0 < α) (hαρ : α * ρ < 1) :
    multivaluedDom (proxMap α h) = univ := by
  ext y; simp only [mem_multivaluedDom_iff, mem_univ, iff_true]
  exact ⟨_, (existsUnique_mem_proxMap_of_lt hh hα hαρ y).choose_spec.1⟩

/-- On a real inner product space `X`, if `h ∈ Γ_ρ(X)`, `0 < α`, `α * ρ < 1`,
`x₁ ∈ proxMap α h y₁`, and `x₂ ∈ proxMap α h y₂`, then
`‖x₁ - x₂‖ ≤ (1 - α * ρ)⁻¹ * ‖y₁ - y₂‖`. -/
theorem norm_sub_le_of_mem_proxMap {ρ α : ℝ} {h : X → EReal} {x₁ x₂ y₁ y₂ : X}
    (hh : IsGammaRho ρ h) (hα : 0 < α) (hαρ : α * ρ < 1)
    (hx₁ : x₁ ∈ proxMap α h y₁) (hx₂ : x₂ ∈ proxMap α h y₂) :
    ‖x₁ - x₂‖ ≤ (1 - α * ρ)⁻¹ * ‖y₁ - y₂‖ := by
  rw [proxMap_eq_epsProxSet_zero hh.isProper] at hx₁ hx₂
  have hv₁ := VariationalAnalysis.smul_sub_mem_proxEpsSubdiff_zero_of_mem_epsProxSet hh hα hαρ hx₁
  have hv₂ := VariationalAnalysis.smul_sub_mem_proxEpsSubdiff_zero_of_mem_epsProxSet hh hα hαρ hx₂
  rw [VariationalAnalysis.proxEpsSubdiff_zero_eq_strongSubdifferential,
    show -2 * (ρ / 2) = -ρ by ring] at hv₁ hv₂
  have hmono := TauCeti.lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential hv₁ hv₂
  rw [show α⁻¹ • (y₁ - x₁) - α⁻¹ • (y₂ - x₂) = α⁻¹ • ((y₁ - y₂) - (x₁ - x₂)) by
      rw [← smul_sub]; congr 1; abel,
    real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono hα.le
  rw [mul_inv_cancel_left₀ hα.ne'] at hmul
  by_cases hx0 : ‖x₁ - x₂‖ = 0
  · rw [hx0]; exact mul_nonneg (inv_nonneg.2 (by linarith)) (norm_nonneg _)
  · have hx_pos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have hmul_assoc : (1 - α * ρ) * ‖x₁ - x₂‖ * ‖x₁ - x₂‖ ≤ ‖y₁ - y₂‖ * ‖x₁ - x₂‖ := by
      nlinarith [sq ‖x₁ - x₂‖, real_inner_le_norm (y₁ - y₂) (x₁ - x₂)]
    exact (le_inv_mul_iff₀ (by linarith)).2 (le_of_mul_le_mul_right hmul_assoc hx_pos)

/-- On a real Hilbert space `X`, when `h ∈ Γ_ρ(X)`, `0 < α`, and `α * ρ < 1`, the unique proximal
selector `y ↦ (existsUnique_mem_proxMap_of_lt hh hα hαρ y).choose` is `(1 - α * ρ)⁻¹`-Lipschitz. -/
theorem lipschitzWith_proxMap [CompleteSpace X] {ρ α : ℝ} {h : X → EReal}
    (hh : IsGammaRho ρ h) (hα : 0 < α) (hαρ : α * ρ < 1) :
    LipschitzWith (Real.toNNReal (1 - α * ρ)⁻¹)
      (fun y ↦ (existsUnique_mem_proxMap_of_lt hh hα hαρ y).choose) := by
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ (inv_nonneg.2 (by linarith))]
  intro y₁ y₂; rw [dist_eq_norm, dist_eq_norm]
  exact norm_sub_le_of_mem_proxMap hh hα hαρ
    (existsUnique_mem_proxMap_of_lt hh hα hαρ y₁).choose_spec.1
    (existsUnique_mem_proxMap_of_lt hh hα hαρ y₂).choose_spec.1

/-- On a real inner product space `X`, fixed points of `proxMap α h` coincide with
`(ρ / 2)`-`0`-critical points whenever `h ∈ Γ_ρ(X)`, `0 < α`, and `α * ρ < 1`. -/
theorem mem_proxMap_self_iff_isEpsCritical {ρ α : ℝ} {h : X → EReal}
    (hh : IsGammaRho ρ h) (hα : 0 < α) (hαρ : α * ρ < 1) (x : X) :
    x ∈ proxMap α h x ↔ x ∈ epsCritSet (ρ / 2) 0 h := by
  rw [proxMap_eq_epsProxSet_zero hh.isProper,
    VariationalAnalysis.mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff hh hα hαρ,
    sub_self, smul_zero, mem_epsCritSet_iff]

/-- Existential perturbation inclusion for `ε`-proximal points on a real Hilbert space `X`: for
`h ∈ Γ_ρ(X)`, `0 ≤ ε`, `0 < α`, and `xε ∈ epsProxSet ε α h y`, there exists `e : X` with
`‖e‖ ^ 2 / (2 * α) ≤ ε` such that `α⁻¹ • (y - xε - e) ∈ proxEpsSubdiff (ρ / 2) ε h xε`. -/
theorem cor_proxsub_2 [CompleteSpace X] {ρ ε α : ℝ} {h : X → EReal} {y xε : X}
    (hh : IsGammaRho ρ h) (hε : 0 ≤ ε) (hα : 0 < α) (hxε : xε ∈ epsProxSet ε α h y) :
    ∃ e : X, ‖e‖ ^ 2 / (2 * α) ≤ ε ∧
      α⁻¹ • (y - xε - e) ∈ proxEpsSubdiff (ρ / 2) ε h xε :=
  VariationalAnalysis.exists_mem_proxEpsSubdiff_of_mem_epsProxSet hh hα hε hxε

/-- Counterexample on `ℝ` to universal perturbation quantification in `epsProxSet`: for
`h(x) = x ^ 2 / 2 ∈ Γ_0(ℝ)`, `α = 1`, `ε = 1 / 2`, `y = 0`, and
`xε = 1 / √2 ∈ epsProxSet ε α h 0`, the perturbation `e = 0` satisfies `‖e‖ ^ 2 / (2 * α) ≤ ε`
while `α⁻¹ • (y - xε - e) ∉ proxEpsSubdiff (ρ / 2) ε h xε`. -/
theorem not_cor_proxsub_2_forall :
    ∃ (h : ℝ → EReal) (ρ ε α y xε e : ℝ),
      IsGammaRho ρ h ∧ 0 ≤ ε ∧ 0 < α ∧ xε ∈ epsProxSet ε α h y ∧
        ‖e‖ ^ 2 / (2 * α) ≤ ε ∧
        α⁻¹ • (y - xε - e) ∉ proxEpsSubdiff (ρ / 2) ε h xε := by
  let h : ℝ → EReal := fun x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
  refine ⟨h, 0, 1 / 2, 1, 0, 1 / Real.sqrt 2, 0, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine ⟨TauCeti.isProper_coe _, (continuous_coe_real_ereal.comp
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 / 2)).lowerSemicontinuous,
      VariationalAnalysis.isWeaklyConvexEReal_of_isWeaklyConvexOn ?_⟩
    rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
    refine ⟨le_rfl, convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, zero_div, zero_mul, add_zero]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (x - z), mul_nonneg ha hb]
  · rw [mem_epsProxSet_iff, isEpsSolution_iff]
    refine ⟨by simp [h], by simp [h], fun z ↦ ?_⟩
    simp only [h, sub_zero, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg z]
  · norm_num
  · rw [mem_proxEpsSubdiff_coe_iff]; push Not; refine ⟨0, ?_⟩
    have hpow : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    simp only [sub_zero, zero_sub, inv_one, one_smul, RCLike.inner_apply, conj_trivial,
      zero_div, zero_mul, Real.norm_eq_abs, sq_abs]
    nlinarith [sq (1 / Real.sqrt 2)]

/-- On a real Hilbert space `X`, for any `h ∈ Γ_ρ(X)`, `0 < α`, and `x₀ ∈ proxMap α h y`,
`α⁻¹ • (y - x₀)` belongs to `proxEpsSubdiff (ρ / 2) 0 h x₀`. -/
theorem smul_sub_mem_proxEpsSubdiff_zero_of_mem_proxMap [CompleteSpace X] {ρ α : ℝ}
    {h : X → EReal} {y x₀ : X} (hh : IsGammaRho ρ h) (hα : 0 < α) (hx₀ : x₀ ∈ proxMap α h y) :
    α⁻¹ • (y - x₀) ∈ proxEpsSubdiff (ρ / 2) 0 h x₀ := by
  rw [proxMap_eq_epsProxSet_zero hh.isProper] at hx₀
  obtain ⟨e, he_norm, hmem⟩ := cor_proxsub_2 hh le_rfl hα hx₀
  have he0 : e = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
    ((div_le_iff₀ (by positivity : 0 < 2 * α)).1 he_norm |>.trans_eq (zero_mul _)) (sq_nonneg _)))
  simpa [he0] using hmem

end HilbertProx

end ProximalOperators

/-! ### Sharpness, problem assumptions, inexact FB iterates, and convergence tubes -/

section StandingSetup

/-- Set of global minimizers `{x : X | IsMinOn h univ x}` of an extended-real functional `h`. -/
def solutionSet {X : Type*} (h : X → EReal) : Set X := {x : X | IsMinOn h univ x}

/-- Definitional unfolding of `solutionSet`. -/
theorem solutionSet_def {X : Type*} (h : X → EReal) :
    solutionSet h = {x : X | IsMinOn h univ x} := rfl

@[simp, grind =]
theorem mem_solutionSet_iff {X : Type*} {h : X → EReal} {x : X} :
    x ∈ solutionSet h ↔ ∀ y : X, h x ≤ h y := by
  simp [solutionSet_def, isMinOn_univ_iff]

/-- If `xStar ∈ solutionSet h`, then `h xStar = ⨅ z, h z`. -/
theorem apply_eq_iInf_of_mem_solutionSet {X : Type*} {h : X → EReal} {xStar : X}
    (hx : xStar ∈ solutionSet h) : h xStar = ⨅ z, h z :=
  le_antisymm (le_iInf fun z ↦ mem_solutionSet_iff.1 hx z) (iInf_le h xStar)

/-- For proper `h` and `xStar ∈ solutionSet h`, `h xStar` is finite (`≠ ⊥` and `≠ ⊤`). -/
theorem finite_of_mem_solutionSet {X : Type*} {h : X → EReal} (hh : TauCeti.IsProper h)
    {xStar : X} (hx : xStar ∈ solutionSet h) : h xStar ≠ ⊥ ∧ h xStar ≠ ⊤ := by
  refine ⟨hh.ne_bot xStar, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  exact ne_top_of_le_ne_top hx₀ (mem_solutionSet_iff.1 hx x₀)

/-- The solution set `solutionSet h` of any lower-semicontinuous functional `h` is closed. -/
theorem isClosed_solutionSet_of_lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {h : X → EReal} (hlsc : LowerSemicontinuous h) : IsClosed (solutionSet h) := by
  have heq : solutionSet h = ⋂ y : X, {x : X | h x ≤ h y} := by
    ext x; simp [mem_solutionSet_iff]
  rw [heq]
  exact isClosed_iInter fun y ↦ hlsc.isClosed_preimage (h y)

/-- Local sharpness of `h : X → EReal` with modulus `μ > 0` and radius `δ > 0`: `solutionSet h` is
nonempty and `(⨅ z, h z) + μ * Metric.infDist x (solutionSet h) ≤ h x` for every
`x ∈ setNeighborhood (solutionSet h) δ`. -/
def IsLocallySharp {X : Type*} [PseudoMetricSpace X] (μ δ : ℝ) (h : X → EReal) : Prop :=
  0 < μ ∧ 0 < δ ∧ (solutionSet h).Nonempty ∧
    ∀ x ∈ setNeighborhood (solutionSet h) δ,
      (⨅ z, h z) + ((μ * Metric.infDist x (solutionSet h) : ℝ) : EReal) ≤ h x

/-- Definitional unfolding of `IsLocallySharp`. -/
theorem isLocallySharp_def {X : Type*} [PseudoMetricSpace X] (μ δ : ℝ) (h : X → EReal) :
    IsLocallySharp μ δ h =
      (0 < μ ∧ 0 < δ ∧ (solutionSet h).Nonempty ∧
        ∀ x ∈ setNeighborhood (solutionSet h) δ,
          (⨅ z, h z) + ((μ * Metric.infDist x (solutionSet h) : ℝ) : EReal) ≤ h x) := rfl

@[simp, grind =]
theorem isLocallySharp_iff {X : Type*} [PseudoMetricSpace X] {μ δ : ℝ} {h : X → EReal} :
    IsLocallySharp μ δ h ↔
      0 < μ ∧ 0 < δ ∧ (solutionSet h).Nonempty ∧
        ∀ x ∈ setNeighborhood (solutionSet h) δ,
          (⨅ z, h z) + ((μ * Metric.infDist x (solutionSet h) : ℝ) : EReal) ≤ h x := Iff.rfl

/-- Global sharpness of `h : X → EReal` with modulus `μ > 0`: `solutionSet h` is nonempty and
`(⨅ z, h z) + μ * Metric.infDist x (solutionSet h) ≤ h x` for every `x : X`. -/
def IsGloballySharp {X : Type*} [PseudoMetricSpace X] (μ : ℝ) (h : X → EReal) : Prop :=
  0 < μ ∧ (solutionSet h).Nonempty ∧
    ∀ x : X, (⨅ z, h z) + ((μ * Metric.infDist x (solutionSet h) : ℝ) : EReal) ≤ h x

/-- Definitional unfolding of `IsGloballySharp`. -/
theorem isGloballySharp_def {X : Type*} [PseudoMetricSpace X] (μ : ℝ) (h : X → EReal) :
    IsGloballySharp μ h =
      (0 < μ ∧ (solutionSet h).Nonempty ∧
        ∀ x : X, (⨅ z, h z) + ((μ * Metric.infDist x (solutionSet h) : ℝ) : EReal) ≤ h x) := rfl

@[simp, grind =]
theorem isGloballySharp_iff {X : Type*} [PseudoMetricSpace X] {μ : ℝ} {h : X → EReal} :
    IsGloballySharp μ h ↔
      0 < μ ∧ (solutionSet h).Nonempty ∧
        ∀ x : X, (⨅ z, h z) + ((μ * Metric.infDist x (solutionSet h) : ℝ) : EReal) ≤ h x := Iff.rfl

/-- Local sharpness with modulus `μ` holds for every radius `δ > 0` if and only if global
sharpness holds with modulus `μ`. -/
theorem forall_pos_isLocallySharp_iff_isGloballySharp {X : Type*} [PseudoMetricSpace X] {μ : ℝ}
    {h : X → EReal} :
    (∀ δ > 0, IsLocallySharp μ δ h) ↔ IsGloballySharp μ h := by
  refine ⟨fun hall ↦ ?_, fun hg δ hδ ↦ ⟨hg.1, hδ, hg.2.1, fun x _ ↦ hg.2.2 x⟩⟩
  obtain ⟨hμ, -, hne, -⟩ := hall 1 zero_lt_one
  refine ⟨hμ, hne, fun x ↦ ?_⟩
  obtain ⟨xStar, hxStar⟩ := hne
  set δ : ℝ := dist x xStar + 1
  have hδ : 0 < δ := by positivity
  exact (hall δ hδ).2.2.2 x (mem_setNeighborhood_iff.2 ⟨xStar, hxStar, by simp [δ]⟩)

/-- Real-valued difference bound from `IsGloballySharp` for proper `h` when `h x ≠ ⊤`. -/
theorem IsGloballySharp.mul_infDist_le_sub_toReal {X : Type*} [PseudoMetricSpace X] {μ : ℝ}
    {h : X → EReal} (hh : TauCeti.IsProper h) (hs : IsGloballySharp μ h) {xStar x : X}
    (hxStar : xStar ∈ solutionSet h) (hx : h x ≠ ⊤) :
    μ * Metric.infDist x (solutionSet h) ≤ (h x).toReal - (h xStar).toReal := by
  obtain ⟨hbot_s, htop_s⟩ := finite_of_mem_solutionSet hh hxStar
  have hle := hs.2.2 x
  rw [← apply_eq_iInf_of_mem_solutionSet hxStar, ← EReal.coe_toReal htop_s hbot_s,
    ← EReal.coe_toReal hx (hh.ne_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

/-- Lower criticality radius `(μ - √(μ ^ 2 - 4 * C * ε)) / (2 * C)`. -/
def critLower (μ C ε : ℝ) : ℝ := (μ - Real.sqrt (μ ^ 2 - 4 * C * ε)) / (2 * C)

/-- Definitional unfolding of `critLower`. -/
theorem critLower_def (μ C ε : ℝ) :
    critLower μ C ε = (μ - Real.sqrt (μ ^ 2 - 4 * C * ε)) / (2 * C) := rfl

/-- Upper criticality radius `(μ + √(μ ^ 2 - 4 * C * ε)) / (2 * C)`. -/
def critUpper (μ C ε : ℝ) : ℝ := (μ + Real.sqrt (μ ^ 2 - 4 * C * ε)) / (2 * C)

/-- Definitional unfolding of `critUpper`. -/
theorem critUpper_def (μ C ε : ℝ) :
    critUpper μ C ε = (μ + Real.sqrt (μ ^ 2 - 4 * C * ε)) / (2 * C) := rfl

/-- Standing composite weakly convex problem hypotheses on a real inner product space `X`:
`f ∈ Γ_ρ(X)` is bounded from below, `g : X → ℝ` is convex on `univ` with `Lg`-Lipschitz gradient
field `gradG`, and `solutionSet (compositeObjective f g)` is nonempty. -/
def IsFBProblem {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (ρ Lg : ℝ) (f : X → EReal) (g : X → ℝ) (gradG : X → X) : Prop :=
  IsGammaRho ρ f ∧
    (∃ m : ℝ, ∀ x : X, (m : EReal) ≤ f x) ∧
    ConvexOn ℝ univ g ∧
    TauCeti.HasLipschitzGrad Lg g gradG ∧
    (solutionSet (compositeObjective f g)).Nonempty

/-- Definitional unfolding of `IsFBProblem`. -/
theorem isFBProblem_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (ρ Lg : ℝ) (f : X → EReal) (g : X → ℝ) (gradG : X → X) :
    IsFBProblem ρ Lg f g gradG =
      (IsGammaRho ρ f ∧ (∃ m : ℝ, ∀ x : X, (m : EReal) ≤ f x) ∧ ConvexOn ℝ univ g ∧
        TauCeti.HasLipschitzGrad Lg g gradG ∧
        (solutionSet (compositeObjective f g)).Nonempty) := rfl

@[simp, grind =]
theorem isFBProblem_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ρ Lg : ℝ} {f : X → EReal} {g : X → ℝ} {gradG : X → X} :
    IsFBProblem ρ Lg f g gradG ↔
      IsGammaRho ρ f ∧ (∃ m : ℝ, ∀ x : X, (m : EReal) ≤ f x) ∧ ConvexOn ℝ univ g ∧
        TauCeti.HasLipschitzGrad Lg g gradG ∧
        (solutionSet (compositeObjective f g)).Nonempty := Iff.rfl

/-- Under `IsFBProblem ρ Lg f g gradG`, `compositeObjective f g` belongs to `Γ_ρ(X)` (since `g` is
convex and continuous, hence `0`-weakly convex and lower semicontinuous). -/
theorem IsFBProblem.isGammaRho_compositeObjective {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {ρ Lg : ℝ} {f : X → EReal} {g : X → ℝ} {gradG : X → X}
    (hp : IsFBProblem ρ Lg f g gradG) :
    IsGammaRho ρ (compositeObjective f g) := by
  rcases hp with ⟨hf, -, hg_conv, hg_lip, -⟩
  have hwc0 : PaperLib.Optimization.IsWeaklyConvexOn 0 g univ := by
    rw [PaperLib.Optimization.isWeaklyConvexOn_iff]
    refine ⟨le_rfl, ?_⟩
    refine hg_conv.congr fun x _ ↦ ?_
    simp
  simpa [compositeObjective_def, add_zero] using
    hf.add_coe_of_isWeaklyConvex hwc0 hg_lip.continuous.lowerSemicontinuous

/-- Under `IsFBProblem`, `solutionSet (compositeObjective f g)` is closed. -/
theorem IsFBProblem.isClosed_solutionSet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ρ Lg : ℝ} {f : X → EReal} {g : X → ℝ} {gradG : X → X}
    (hp : IsFBProblem ρ Lg f g gradG) :
    IsClosed (solutionSet (compositeObjective f g)) :=
  isClosed_solutionSet_of_lowerSemicontinuous hp.isGammaRho_compositeObjective.lowerSemicontinuous

/-- Iterate predicate for an inexact forward-backward sequence `(x t)_{t ∈ ℕ}` with step sizes
`(α t)_{t ∈ ℕ}` and accuracies `(ε t)_{t ∈ ℕ}`: `f (x 0) ≠ ⊤`, `0 ≤ ε t`, `0 < α t`, and
`x (t + 1) ∈ epsProxSet (ε t) (α t) f (x t - α t • gradG (x t))` for all `t`. -/
def IsInexactFBSeq {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (f : X → EReal) (gradG : X → X) (α ε : ℕ → ℝ) (x : ℕ → X) : Prop :=
  f (x 0) ≠ ⊤ ∧ (∀ t : ℕ, 0 ≤ ε t) ∧ (∀ t : ℕ, 0 < α t) ∧
    ∀ t : ℕ, x (t + 1) ∈ epsProxSet (ε t) (α t) f (x t - α t • gradG (x t))

/-- Definitional unfolding of `IsInexactFBSeq`. -/
theorem isInexactFBSeq_def {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (f : X → EReal) (gradG : X → X) (α ε : ℕ → ℝ) (x : ℕ → X) :
    IsInexactFBSeq f gradG α ε x =
      (f (x 0) ≠ ⊤ ∧ (∀ t : ℕ, 0 ≤ ε t) ∧ (∀ t : ℕ, 0 < α t) ∧
        ∀ t : ℕ, x (t + 1) ∈ epsProxSet (ε t) (α t) f (x t - α t • gradG (x t))) := rfl

@[simp, grind =]
theorem isInexactFBSeq_iff {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    {f : X → EReal} {gradG : X → X} {α ε : ℕ → ℝ} {x : ℕ → X} :
    IsInexactFBSeq f gradG α ε x ↔
      f (x 0) ≠ ⊤ ∧ (∀ t : ℕ, 0 ≤ ε t) ∧ (∀ t : ℕ, 0 < α t) ∧
        ∀ t : ℕ, x (t + 1) ∈ epsProxSet (ε t) (α t) f (x t - α t • gradG (x t)) := Iff.rfl

/-- Every iterate `x t` of `IsInexactFBSeq` satisfies `f (x t) ≠ ⊤`. -/
theorem IsInexactFBSeq.apply_ne_top {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    {f : X → EReal} {gradG : X → X} {α ε : ℕ → ℝ} {x : ℕ → X}
    (hseq : IsInexactFBSeq f gradG α ε x) (t : ℕ) : f (x t) ≠ ⊤ := by
  rcases t with _ | t
  · exact hseq.1
  · intro htop
    have hpen := (hseq.2.2.2 t).2.1
    dsimp only at hpen
    simp [htop] at hpen

/-- Constant accuracy `ε ≥ 0` and step size `α > 0` admissibility bounds for sharp composite
convergence. Writing `α * Lg < 1 ∧ α * (ρ + 1) < 1` avoids division by zero when `Lg = 0` and
coincides with `α < min (1 / Lg) (1 / (ρ + 1))` whenever `0 < Lg` and `0 ≤ ρ`. -/
def StepSizeConditions (μ ρ Lg ε α : ℝ) : Prop :=
  0 ≤ ε ∧ 0 < α ∧
    ε < μ ^ 2 / (2 * (ρ + 1)) * min (1 / (Lg + 1)) (1 / (ρ + 2)) ∧
    2 * ε * (ρ + 1) / (μ ^ 2 - 2 * ε * (ρ + 1)) ≤ α ∧
    α * Lg < 1 ∧ α * (ρ + 1) < 1

/-- Definitional unfolding of `StepSizeConditions`. -/
theorem stepSizeConditions_def (μ ρ Lg ε α : ℝ) :
    StepSizeConditions μ ρ Lg ε α =
      (0 ≤ ε ∧ 0 < α ∧
        ε < μ ^ 2 / (2 * (ρ + 1)) * min (1 / (Lg + 1)) (1 / (ρ + 2)) ∧
        2 * ε * (ρ + 1) / (μ ^ 2 - 2 * ε * (ρ + 1)) ≤ α ∧
        α * Lg < 1 ∧ α * (ρ + 1) < 1) := rfl

@[simp, grind =]
theorem stepSizeConditions_iff {μ ρ Lg ε α : ℝ} :
    StepSizeConditions μ ρ Lg ε α ↔
      0 ≤ ε ∧ 0 < α ∧
        ε < μ ^ 2 / (2 * (ρ + 1)) * min (1 / (Lg + 1)) (1 / (ρ + 2)) ∧
        2 * ε * (ρ + 1) / (μ ^ 2 - 2 * ε * (ρ + 1)) ≤ α ∧
        α * Lg < 1 ∧ α * (ρ + 1) < 1 := Iff.rfl

/-- When `0 ≤ ρ` and `0 < Lg`, `StepSizeConditions μ ρ Lg ε α` is equivalent to the step-size bound
with `α < min (1 / Lg) (1 / (ρ + 1))`. -/
theorem stepSizeConditions_iff_lt_min {μ ρ Lg ε α : ℝ} (hρ : 0 ≤ ρ) (hLg : 0 < Lg) :
    StepSizeConditions μ ρ Lg ε α ↔
      0 ≤ ε ∧ 0 < α ∧
        ε < μ ^ 2 / (2 * (ρ + 1)) * min (1 / (Lg + 1)) (1 / (ρ + 2)) ∧
        2 * ε * (ρ + 1) / (μ ^ 2 - 2 * ε * (ρ + 1)) ≤ α ∧
        α < min (1 / Lg) (1 / (ρ + 1)) := by
  have hρ1 : 0 < ρ + 1 := by linarith
  rw [stepSizeConditions_iff, lt_min_iff, lt_div_iff₀ hLg, lt_div_iff₀ hρ1, mul_comm α Lg,
    mul_comm α (ρ + 1)]

/-- Inner convergence-tube radius `(μ - √(μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α))) / (ρ + 1)`. -/
def tubeLower (μ ρ ε α : ℝ) : ℝ :=
  (μ - Real.sqrt (μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α))) / (ρ + 1)

/-- Definitional unfolding of `tubeLower`. -/
theorem tubeLower_def (μ ρ ε α : ℝ) :
    tubeLower μ ρ ε α =
      (μ - Real.sqrt (μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α))) / (ρ + 1) := rfl

/-- Outer convergence-tube radius `(μ + √(μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α))) / (ρ + 1)`. -/
def tubeUpper (μ ρ ε α : ℝ) : ℝ :=
  (μ + Real.sqrt (μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α))) / (ρ + 1)

/-- Definitional unfolding of `tubeUpper`. -/
theorem tubeUpper_def (μ ρ ε α : ℝ) :
    tubeUpper μ ρ ε α =
      (μ + Real.sqrt (μ ^ 2 - 2 * ε * (ρ + 1) * ((α + 1) / α))) / (ρ + 1) := rfl

end StandingSetup

end Papers.arxiv_2303_14021

end
