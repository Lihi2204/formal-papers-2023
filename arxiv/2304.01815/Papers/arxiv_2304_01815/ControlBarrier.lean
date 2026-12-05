module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Dimitra Panagou,
   "Consolidated Control Barrier Functions: Synthesis and Online Verification via Adaptation
   under Input Constraints", arXiv:2304.01815, https://arxiv.org/abs/2304.01815. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01815.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Time-Varying Control Barrier Functions and Consolidated CBFs (`arXiv:2304.01815`)

Formalization of Section 2.2 (Theorem 1 and input-box geometry), Section 3.1 (Problem 1,
class-`ℒℒ` kernels, and consolidated CBF safe-set properties), and the C-CBF derivative expansion
from Section 3.2 of Mitchell Black and Dimitra Panagou, *"Consolidated Control Barrier Functions:
Synthesis and Online Verification via Adaptation under Input Constraints"* (`arXiv:2304.01815`),
proved under standard Lean axioms.

## Main declarations

* `nonneg_of_hasDerivWithinAt_ge_neg_extendedClassK`: extended class-`𝒦` comparison lemma.
* `hasDerivAt_comp_trajectory`, `cbf_invariance`, `cbf_invariance_of_isTimeVaryingCBF`: Theorem 1.
* `inputBox_{nonempty,convex,isClosed,isCompact}`, `exists_mem_inputBox_inner_eq`,
  `sSup_{inner,affine}_inputBox_eq`, `cbfControlSet_nonempty_{iff_sup_ge,of_strict_delta}`:
  symmetric input-box geometry and supremum identities.
* `isClassLL_{exp,reciprocal}`, `ccbfSafeSet_subset_completeConstraintSet{_of_nonneg,}`,
  `ccbfSafeSet_pos_of_one_lt`, `consolidatedCBF_{,strict_}mono_weight`,
  `ccbfSafeSet_mono_weights{_inter,}`: Problem 1 consolidated CBF properties.
* `deriv_t_consolidatedCBF`, `gradient_{x,w}_consolidatedCBF`,
  `inner_gradient_x_consolidatedCBF_{drift,control}`, `inner_gradient_w_consolidatedCBF`,
  `ccbfDeriv_consolidatedCBF_eq`: C-CBF derivative expansion in control-affine form.
-/

public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2304_01815

/-! ## 1. Extended Class-`𝒦` Comparison Lemma -/

section ComparisonLemma

/-- Extended class-`𝒦` scalar comparison lemma: if `η` is continuous on `[t₀, T]`, starts
nonnegative at `t₀`, and has right-hand derivative `η' s ≥ -α (η s)` on `[t₀, T)` for an
extended class-`𝒦` function `α`, then `0 ≤ η T`. -/
theorem nonneg_of_hasDerivWithinAt_ge_neg_extendedClassK
    {η η' α : ℝ → ℝ} {t₀ T : ℝ} (hα : ODE.IsExtendedClassK α) (hT : t₀ ≤ T)
    (hη_cont : ContinuousOn η (Icc t₀ T))
    (hη_deriv : ∀ s ∈ Ico t₀ T, HasDerivWithinAt η (η' s) (Ici s) s)
    (hη_ge : ∀ s ∈ Ico t₀ T, -α (η s) ≤ η' s) (hη0 : 0 ≤ η t₀) :
    0 ≤ η T := by
  by_contra hnot
  let Z : Set ℝ := {s ∈ Icc t₀ T | 0 ≤ η s}
  have hZ_closed : IsClosed Z := hη_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZ_bdd : BddAbove Z := ⟨T, fun _ hs ↦ hs.1.2⟩
  let tstar := sSup Z
  have htstar_mem : tstar ∈ Z := hZ_closed.csSup_mem ⟨t₀, ⟨le_rfl, hT⟩, hη0⟩ hZ_bdd
  have htstar_lt : tstar < T :=
    lt_of_le_of_ne htstar_mem.1.2 fun hEq ↦ hnot (hEq ▸ htstar_mem.2)
  have hneg_after : ∀ s ∈ Ioc tstar T, η s < 0 := fun s hs ↦ by_contra fun hge ↦
    not_lt_of_ge (le_csSup hZ_bdd ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩) hs.1
  have hηtstar_eq : η tstar = 0 := by
    refine le_antisymm ?_ htstar_mem.2
    have : (𝓝[Ioc tstar T] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT htstar_lt]; infer_instance
    exact le_of_tendsto
      ((hη_cont tstar htstar_mem.1).mono
        fun (s : ℝ) (hs : s ∈ Ioc tstar T) ↦ ⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg_after s hs).le)
  let Δ : ℝ := T - tstar
  let w : ℝ → ℝ := fun r ↦ -η (tstar + r)
  let w' : ℝ → ℝ := fun r ↦ -η' (tstar + r)
  have hshift_cont : Continuous fun r : ℝ ↦ tstar + r := continuous_const.add continuous_id
  have hw_cont : ContinuousOn w (Ico 0 Δ) :=
    (hη_cont.comp hshift_cont.continuousOn fun r hr ↦
      ⟨by linarith [htstar_mem.1.1, hr.1], by linarith [hr.2]⟩).fun_neg
  have hw_deriv : ∀ r ∈ Ico 0 Δ, HasDerivWithinAt w (w' r) (Ici r) r := fun r hr ↦ by
    have hshift : MapsTo (fun u : ℝ ↦ tstar + u) (Ici r) (Ici (tstar + r)) :=
      fun u hu ↦ show tstar + r ≤ tstar + u by linarith [Set.mem_Ici.mp hu]
    have hd := (hη_deriv (tstar + r)
      ⟨by linarith [htstar_mem.1.1, hr.1], by linarith [hr.2]⟩).comp r
      ((hasDerivWithinAt_id r (Ici r)).const_add tstar) hshift
    simpa [Function.comp_def, w, w'] using hd.fun_neg
  have hdec : ∀ r ∈ Ico 0 Δ, 0 < w r → w' r ≤ 0 := fun r hr hwr ↦ by
    have hη_neg : η (tstar + r) < 0 := by dsimp only [w] at hwr; linarith
    have hge := hη_ge (tstar + r) ⟨by linarith [htstar_mem.1.1, hr.1], by linarith [hr.2]⟩
    have hpos := hα.zero_le_neg_of_nonpos hη_neg.le
    dsimp only [w']; linarith
  have hw_le := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hw_cont hw_deriv
    (by simp [w, hηtstar_eq]) hdec
  have hTendsto : Tendsto w (𝓝[Ico 0 Δ] Δ) (𝓝 (w Δ)) :=
    (((hη_cont (tstar + Δ) ⟨by linarith [htstar_mem.1.1], by simp [Δ]⟩).comp
      hshift_cont.continuousAt.continuousWithinAt
      fun r hr ↦ ⟨by linarith [htstar_mem.1.1, hr.1], by linarith [hr.2]⟩).fun_neg).mono
      Ico_subset_Icc_self
  have : (𝓝[Ico 0 Δ] Δ).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT (sub_pos.mpr htstar_lt)]; infer_instance
  have hwΔ_le : w Δ ≤ 0 := le_of_tendsto hTendsto (eventually_nhdsWithin_of_forall hw_le)
  exact hnot (by simp only [w, Δ, add_sub_cancel] at hwΔ_le; linarith)

end ComparisonLemma

/-! ## 2. Chain Rule and Time-Varying CBF Forward Invariance (Theorem 1) -/

section CBFInvariance

variable {n m : ℕ} {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
  {U : Set (EuclideanSpace ℝ (Fin m))}

/-- Chain rule along a control-affine trajectory: if `Function.uncurry h` is differentiable at
`(t, xTraj t)` and `xTraj` satisfies `ẋ = f(x) + g(x) u` at `t`, then `τ ↦ h τ (xTraj τ)` has
derivative `cbfDeriv h f g t (xTraj t) (uTraj t)` at `t`. -/
theorem hasDerivAt_comp_trajectory
    {xTraj : ℝ → EuclideanSpace ℝ (Fin n)} {uTraj : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hh : DifferentiableAt ℝ (Function.uncurry h) (t, xTraj t))
    (hx : HasDerivAt xTraj (f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t)) t) :
    HasDerivAt (fun τ ↦ h τ (xTraj τ)) (cbfDeriv h f g t (xTraj t) (uTraj t)) t := by
  set xdot := f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t)
  set L := fderiv ℝ (Function.uncurry h) (t, xTraj t)
  have hL : HasFDerivAt (Function.uncurry h) L (t, xTraj t) := hh.hasFDerivAt
  have hpath : HasDerivAt (fun τ ↦ (τ, xTraj τ)) ((1 : ℝ), xdot) t :=
    (hasDerivAt_id t).prodMk hx
  have hcomp : HasDerivAt (fun τ ↦ h τ (xTraj τ)) (L ((1 : ℝ), xdot)) t := by
    simpa [Function.comp_def] using hL.comp_hasDerivAt t hpath
  have hpath_t : HasDerivAt (fun τ ↦ (τ, xTraj t)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (xTraj t))
  have ht_deriv : HasDerivAt (fun τ ↦ h τ (xTraj t))
      (L ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))) t := by
    simpa [Function.comp_def] using hL.comp_hasDerivAt t hpath_t
  have hx_fderiv : HasFDerivAt (h t)
      (L.comp (ContinuousLinearMap.prod 0
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) (xTraj t) :=
    hL.comp (xTraj t) ((hasFDerivAt_const t (xTraj t)).prodMk (hasFDerivAt_id (xTraj t)))
  have hgrad : ⟪gradient (h t) (xTraj t), xdot⟫_ℝ = L (0, xdot) := by
    change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (h t) (xTraj t)), xdot⟫_ℝ = L (0, xdot)
    rw [InnerProductSpace.toDual_symm_apply, hx_fderiv.fderiv]
    rfl
  have hval : L ((1 : ℝ), xdot) = cbfDeriv h f g t (xTraj t) (uTraj t) := by
    have hsplit : ((1 : ℝ), xdot) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (0, xdot) := by
      ext <;> simp
    rw [hsplit, map_add, cbfDeriv_apply, ht_deriv.deriv, hgrad]
  rwa [hval] at hcomp

/-- Forward invariance of a time-varying CBF safe set (Theorem 1): any trajectory starting in
`constraintSafeSet h t₀` whose control lies in `cbfControlSet h f g U α t (xTraj t)` for all
`t ≥ t₀` remains in `constraintSafeSet h t` for all `t ≥ t₀`. -/
theorem cbf_invariance {α : ℝ → ℝ} {t₀ : ℝ}
    {xTraj : ℝ → EuclideanSpace ℝ (Fin n)} {uTraj : ℝ → EuclideanSpace ℝ (Fin m)}
    (hα : ODE.IsExtendedClassK α) (hx₀ : xTraj t₀ ∈ constraintSafeSet h t₀)
    (hcont : ContinuousOn (fun t ↦ h t (xTraj t)) (Ici t₀))
    (hderiv : ∀ t ≥ t₀,
      HasDerivAt (fun τ ↦ h τ (xTraj τ)) (cbfDeriv h f g t (xTraj t) (uTraj t)) t)
    (hu : ∀ t ≥ t₀, uTraj t ∈ cbfControlSet h f g U α t (xTraj t)) :
    ∀ t ≥ t₀, xTraj t ∈ constraintSafeSet h t := fun _ hT ↦
  mem_constraintSafeSet_iff.mpr <| nonneg_of_hasDerivWithinAt_ge_neg_extendedClassK hα hT
    (hcont.mono Icc_subset_Ici_self) (fun s hs ↦ (hderiv s hs.1).hasDerivWithinAt)
    (fun s hs ↦ by linarith [(mem_cbfControlSet_iff.mp (hu s hs.1)).2])
    (mem_constraintSafeSet_iff.mp hx₀)

/-- Theorem 1 unpacked directly from `IsTimeVaryingCBF`: extracts nonemptiness and compactness of
`U`, `C²` regularity of `h`, an extended class-`𝒦` comparison function `α`, nonemptiness of
`cbfControlSet h f g U α t x` along `constraintSafeSet h t`, and forward invariance for every
control-affine trajectory driven by `cbfControlSet h f g U α`. -/
theorem cbf_invariance_of_isTimeVaryingCBF {t₀ : ℝ} (hCBF : IsTimeVaryingCBF h f g U t₀) :
    U.Nonempty ∧ IsCompact U ∧
      (∀ t ≥ t₀, ∀ x : EuclideanSpace ℝ (Fin n),
        ContDiffAt ℝ 2 (Function.uncurry h) (t, x)) ∧
      ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧ LocallyLipschitz α ∧
        (∀ t ≥ t₀, ∀ x ∈ constraintSafeSet h t,
          -α (h t x) ≤ sSup ((fun u ↦ cbfDeriv h f g t x u) '' U) ∧
          (cbfControlSet h f g U α t x).Nonempty) ∧
        ∀ (xTraj : ℝ → EuclideanSpace ℝ (Fin n)) (uTraj : ℝ → EuclideanSpace ℝ (Fin m)),
          xTraj t₀ ∈ constraintSafeSet h t₀ →
          (∀ t ≥ t₀, HasDerivAt xTraj
            (f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t)) t) →
          (∀ t ≥ t₀, uTraj t ∈ cbfControlSet h f g U α t (xTraj t)) →
          ∀ t ≥ t₀, xTraj t ∈ constraintSafeSet h t := by
  rcases isTimeVaryingCBF_iff.mp hCBF with ⟨hU_ne, hU_cpt, hh_c2, α, hα, hLip, hsup⟩
  refine ⟨hU_ne, hU_cpt, hh_c2, α, hα, hLip, ?_, ?_⟩
  · intro t ht x hx
    refine ⟨hsup t ht x hx, ?_⟩
    have hcont : Continuous fun u ↦ cbfDeriv h f g t x u := by
      have heq : (fun u ↦ cbfDeriv h f g t x u) =
          fun u ↦ (deriv (fun τ ↦ h τ x) t + ⟪gradient (h t) x, f x⟫_ℝ) +
            ⟪matMulVec (g x)ᵀ (gradient (h t) x), u⟫_ℝ :=
        funext fun u ↦ by rw [cbfDeriv_apply, inner_add_right, inner_matMulVec, add_assoc]
      exact heq ▸ continuous_const.add (continuous_const.inner continuous_id)
    rcases hU_cpt.exists_isMaxOn hU_ne hcont.continuousOn with ⟨uStar, huStar_mem, huStar_max⟩
    have hgreat : IsGreatest ((fun u ↦ cbfDeriv h f g t x u) '' U) (cbfDeriv h f g t x uStar) :=
      ⟨⟨uStar, huStar_mem, rfl⟩, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ huStar_max hu⟩
    refine ⟨uStar, mem_cbfControlSet_iff.mpr ⟨huStar_mem, ?_⟩⟩
    linarith [hgreat.csSup_eq ▸ hsup t ht x hx]
  · intro xTraj uTraj hx₀ hx_ode hu
    have hderiv : ∀ t ≥ t₀,
        HasDerivAt (fun τ ↦ h τ (xTraj τ)) (cbfDeriv h f g t (xTraj t) (uTraj t)) t :=
      fun t ht ↦ hasDerivAt_comp_trajectory
        ((hh_c2 t ht (xTraj t)).differentiableAt (by simp)) (hx_ode t ht)
    have hcont : ContinuousOn (fun t ↦ h t (xTraj t)) (Ici t₀) :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    exact cbf_invariance hα hx₀ hcont hderiv hu

end CBFInvariance

/-! ## 3. Symmetric Input Box Geometry and Supremum Identities -/

section InputBoxGeometry

variable {n m : ℕ} {h : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
  {uMax : Fin m → ℝ} {α : ℝ → ℝ}

/-- The symmetric input box `inputBox uMax` is nonempty whenever `0 ≤ uMax j` for all `j`. -/
theorem inputBox_nonempty (huMax : ∀ j : Fin m, 0 ≤ uMax j) : (inputBox uMax).Nonempty :=
  ⟨0, mem_inputBox_iff.mpr fun j ↦ by
    simp only [PiLp.zero_apply]; exact ⟨neg_nonpos.mpr (huMax j), huMax j⟩⟩

/-- The symmetric input box `inputBox uMax` is convex. -/
theorem inputBox_convex (uMax : Fin m → ℝ) : Convex ℝ (inputBox uMax) := by
  intro u hu v hv a b ha hb hab
  refine mem_inputBox_iff.mpr fun j ↦ ?_
  have huj := mem_inputBox_iff.mp hu j
  have hvj := mem_inputBox_iff.mp hv j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The symmetric input box `inputBox uMax` is closed. -/
theorem inputBox_isClosed (uMax : Fin m → ℝ) : IsClosed (inputBox uMax) := by
  have hEq : inputBox uMax =
      ⋂ j : Fin m, (fun u : EuclideanSpace ℝ (Fin m) ↦ u.ofLp j) ⁻¹' Icc (-uMax j) (uMax j) := by
    ext u; simp [mem_inputBox_iff, mem_Icc]
  exact hEq ▸ isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)

/-- The symmetric input box `inputBox uMax` is compact. -/
theorem inputBox_isCompact (uMax : Fin m → ℝ) : IsCompact (inputBox uMax) := by
  have hEq : inputBox uMax =
      (WithLp.toLp 2) '' (Set.pi Set.univ fun j : Fin m ↦ Icc (-uMax j) (uMax j)) := by
    ext u
    exact ⟨fun hu ↦ ⟨u.ofLp, fun j _ ↦ (mem_inputBox_iff.mp hu) j, rfl⟩,
      fun ⟨_, hf, hfu⟩ ↦ hfu ▸ mem_inputBox_iff.mpr fun j ↦ hf j (mem_univ j)⟩
  exact hEq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- Linear functional maximization over `inputBox uMax`: for nonnegative bounds `uMax`, the inner
product `⟪v, u⟫` attains its maximum `∑ j, |v_j| * uMax_j` on `inputBox uMax`. -/
theorem exists_mem_inputBox_inner_eq (huMax : ∀ j : Fin m, 0 ≤ uMax j)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∃ uStar ∈ inputBox uMax,
      ⟪v, uStar⟫_ℝ = ∑ j : Fin m, |v.ofLp j| * uMax j ∧
      ∀ u ∈ inputBox uMax, ⟪v, u⟫_ℝ ≤ ∑ j : Fin m, |v.ofLp j| * uMax j := by
  let uStar : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ if 0 ≤ v.ofLp j then uMax j else -uMax j
  refine ⟨uStar, mem_inputBox_iff.mpr fun j ↦ ?_, ?_, ?_⟩
  · dsimp only [uStar]; split_ifs <;> constructor <;> linarith [huMax j]
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [uStar]
    split_ifs with h
    · rw [abs_of_nonneg h, mul_comm]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  · intro u hu
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have habs : |u.ofLp j| ≤ uMax j := abs_le.mpr (mem_inputBox_iff.mp hu j)
    calc u.ofLp j * v.ofLp j ≤ |u.ofLp j * v.ofLp j| := le_abs_self _
      _ = |u.ofLp j| * |v.ofLp j| := abs_mul _ _
      _ ≤ uMax j * |v.ofLp j| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |v.ofLp j| * uMax j := mul_comm _ _

/-- Exact supremum of a linear functional over `inputBox uMax`. -/
theorem sSup_inner_inputBox_eq (huMax : ∀ j : Fin m, 0 ≤ uMax j)
    (v : EuclideanSpace ℝ (Fin m)) :
    sSup ((fun u ↦ ⟪v, u⟫_ℝ) '' inputBox uMax) = ∑ j : Fin m, |v.ofLp j| * uMax j := by
  rcases exists_mem_inputBox_inner_eq huMax v with ⟨uStar, huStar, heq, hle⟩
  exact IsGreatest.csSup_eq ⟨⟨uStar, huStar, heq⟩, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hle u hu⟩

/-- Exact supremum of an affine functional over `inputBox uMax`, together with attainment. -/
theorem sSup_affine_inputBox_eq (huMax : ∀ j : Fin m, 0 ≤ uMax j) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    sSup ((fun u ↦ a + ⟪v, u⟫_ℝ) '' inputBox uMax) = a + ∑ j : Fin m, |v.ofLp j| * uMax j ∧
    ∃ uStar ∈ inputBox uMax,
      a + ⟪v, uStar⟫_ℝ = sSup ((fun u ↦ a + ⟪v, u⟫_ℝ) '' inputBox uMax) := by
  rcases exists_mem_inputBox_inner_eq huMax v with ⟨uStar, huStar, heq, hle⟩
  have hgreat : IsGreatest ((fun u ↦ a + ⟪v, u⟫_ℝ) '' inputBox uMax)
      (a + ∑ j : Fin m, |v.ofLp j| * uMax j) :=
    ⟨⟨uStar, huStar, by dsimp only; rw [heq]⟩,
      fun _ ⟨u, hu, hEq⟩ ↦ by subst hEq; dsimp only; linarith [hle u hu]⟩
  exact ⟨hgreat.csSup_eq, uStar, huStar, by rw [hgreat.csSup_eq, heq]⟩

private theorem cbfDeriv_eq_affine
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    cbfDeriv h f g t x u =
      (deriv (fun τ ↦ h τ x) t + ⟪gradient (h t) x, f x⟫_ℝ) +
        ⟪matMulVec (g x)ᵀ (gradient (h t) x), u⟫_ℝ := by
  rw [cbfDeriv_apply, inner_add_right, inner_matMulVec, add_assoc]

/-- Feasibility characterization for `cbfControlSet` on `inputBox uMax`: a feasible control exists
if and only if the supremum of `cbfDeriv` over `inputBox uMax` is at least `-α (h t x)`. -/
theorem cbfControlSet_nonempty_iff_sup_ge
    (huMax : ∀ j : Fin m, 0 ≤ uMax j) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (cbfControlSet h f g (inputBox uMax) α t x).Nonempty ↔
      -α (h t x) ≤ sSup ((fun u ↦ cbfDeriv h f g t x u) '' inputBox uMax) := by
  set a := deriv (fun τ ↦ h τ x) t + ⟪gradient (h t) x, f x⟫_ℝ
  set v := matMulVec (g x)ᵀ (gradient (h t) x)
  have hfun : (fun u ↦ cbfDeriv h f g t x u) = fun u ↦ a + ⟪v, u⟫_ℝ :=
    funext fun u ↦ cbfDeriv_eq_affine (h := h) (f := f) (g := g) t x u
  rw [hfun]
  rcases sSup_affine_inputBox_eq huMax a v with ⟨hsup, uStar, huStar, hattain⟩
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hge ↦ ⟨uStar, mem_cbfControlSet_iff.mpr ⟨huStar, ?_⟩⟩⟩
  · rcases mem_cbfControlSet_iff.mp hu with ⟨hu_box, hu_ineq⟩
    rw [cbfDeriv_eq_affine] at hu_ineq
    rcases exists_mem_inputBox_inner_eq huMax v with ⟨_, _, _, hle⟩
    linarith [hle u hu_box]
  · rw [cbfDeriv_eq_affine]; linarith

/-- Sufficient strict margin condition for nonemptiness of `cbfControlSet` on `inputBox uMax`. -/
theorem cbfControlSet_nonempty_of_strict_delta
    (huMax : ∀ j : Fin m, 0 ≤ uMax j) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hδ : -sSup ((fun u ↦ ⟪gradient (h t) x, matMulVec (g x) u⟫_ℝ) '' inputBox uMax) <
      deriv (fun τ ↦ h τ x) t + ⟪gradient (h t) x, f x⟫_ℝ + α (h t x)) :
    (cbfControlSet h f g (inputBox uMax) α t x).Nonempty := by
  set a := deriv (fun τ ↦ h τ x) t + ⟪gradient (h t) x, f x⟫_ℝ
  set v := matMulVec (g x)ᵀ (gradient (h t) x)
  have hlin : (fun u ↦ ⟪gradient (h t) x, matMulVec (g x) u⟫_ℝ) = fun u ↦ ⟪v, u⟫_ℝ :=
    funext fun u ↦ inner_matMulVec (g x) (gradient (h t) x) u
  have hfun : (fun u ↦ cbfDeriv h f g t x u) = fun u ↦ a + ⟪v, u⟫_ℝ :=
    funext fun u ↦ cbfDeriv_eq_affine (h := h) (f := f) (g := g) t x u
  rw [cbfControlSet_nonempty_iff_sup_ge huMax, hfun, (sSup_affine_inputBox_eq huMax a v).1]
  rw [hlin, sSup_inner_inputBox_eq huMax v] at hδ; linarith

end InputBoxGeometry

/-! ## 4. Class-`ℒℒ` Kernels and Consolidated CBF Safe-Set Properties (Section 3.1) -/

section ConsolidatedCBFProperties

variable {n c : ℕ} {φ : ℝ → ℝ → ℝ} {h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {t : ℝ} {w w₁ w₂ : EuclideanSpace ℝ (Fin c)} {x : EuclideanSpace ℝ (Fin n)}

/-- The exponential kernel `φ(r, s) = exp(-r * s)` belongs to class `ℒℒ`. -/
theorem isClassLL_exp : IsClassLL (fun r s ↦ Real.exp (-r * s)) := by
  rw [isClassLL_iff]
  refine ⟨fun _ _ _ _ ↦ (Real.exp_pos _).le, fun _ _ ↦ by simp, fun _ _ ↦ by simp, ?_, ?_⟩
  · exact fun s hs ↦ ⟨fun _ _ _ _ hlt ↦ Real.exp_lt_exp.mpr (by nlinarith),
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hs)⟩
  · refine fun r hr ↦ ⟨fun _ _ _ _ hlt ↦ Real.exp_lt_exp.mpr (by nlinarith), ?_⟩
    have hneg : Tendsto (fun s : ℝ ↦ -r * s) atTop atBot := by
      convert tendsto_neg_atTop_atBot.atBot_mul_const hr using 1; ext s; ring
    exact Real.tendsto_exp_atBot.comp hneg

/-- The reciprocal kernel `φ(r, s) = v / (r * s + v)` (`v > 0`) belongs to class `ℒℒ`. -/
theorem isClassLL_reciprocal {v : ℝ} (hv : 0 < v) :
    IsClassLL (fun r s ↦ v / (r * s + v)) := by
  rw [isClassLL_iff]
  refine ⟨fun _ hr _ hs ↦ div_nonneg hv.le (by nlinarith),
    fun _ _ ↦ by simp [hv.ne'], fun _ _ ↦ by simp [hv.ne'], ?_, ?_⟩
  · exact fun s hs ↦ ⟨fun _ hr₁ _ _ hlt ↦
        div_lt_div_of_pos_left hv (by nlinarith [Set.mem_Ici.mp hr₁]) (by nlinarith),
      tendsto_const_nhds.div_atTop
        ((tendsto_id.atTop_mul_const hs).atTop_add tendsto_const_nhds)⟩
  · exact fun r hr ↦ ⟨fun _ hs₁ _ _ hlt ↦
        div_lt_div_of_pos_left hv (by nlinarith [Set.mem_Ici.mp hs₁]) (by nlinarith),
      tendsto_const_nhds.div_atTop
        ((tendsto_id.const_mul_atTop hr).atTop_add tendsto_const_nhds)⟩

/-- Containment of the C-CBF zero super-level set inside the complete constraint set under
nonnegativity and `r < 0 → 1 < φ r s` for positive weights. -/
theorem ccbfSafeSet_subset_completeConstraintSet_of_nonneg
    (hφ : ∀ r s, (0 : ℝ) < s → 0 ≤ φ r s ∧ (r < 0 → 1 < φ r s))
    (hw : ∀ i : Fin c, 0 < w.ofLp i) :
    ccbfSafeSet (consolidatedCBF φ h) t w ⊆ completeConstraintSet h t := by
  intro x hx
  rw [mem_ccbfSafeSet_iff, consolidatedCBF_apply] at hx
  refine mem_completeConstraintSet_iff.mpr fun i ↦ by_contra fun hlt ↦ ?_
  have hgt1 : 1 < φ (h i t x) (w.ofLp i) := (hφ (h i t x) (w.ofLp i) (hw i)).2 (lt_of_not_ge hlt)
  have hle_sum : φ (h i t x) (w.ofLp i) ≤ ∑ j : Fin c, φ (h j t x) (w.ofLp j) :=
    Finset.single_le_sum (fun j _ ↦ (hφ (h j t x) (w.ofLp j) (hw j)).1) (Finset.mem_univ i)
  linarith

/-- Problem 1 containment: for any class-`ℒℒ` kernel satisfying `1 < φ r s` whenever `r < 0` and
`s > 0`, positive weights yield `ccbfSafeSet (consolidatedCBF φ h) t w ⊆ completeConstraintSet h t`.
-/
theorem ccbfSafeSet_subset_completeConstraintSet
    (hφ : IsClassLL φ) (hneg : ∀ r < (0 : ℝ), ∀ s > (0 : ℝ), 1 < φ r s)
    (hw : ∀ i : Fin c, 0 < w.ofLp i) :
    ccbfSafeSet (consolidatedCBF φ h) t w ⊆ completeConstraintSet h t :=
  ccbfSafeSet_subset_completeConstraintSet_of_nonneg (fun r s hs ↦
    ⟨(le_or_gt 0 r).elim (fun hr ↦ (isClassLL_iff.mp hφ).1 r hr s hs.le)
      (fun hr ↦ by linarith [hneg r hr s hs]), fun hr ↦ hneg r hr s hs⟩) hw

/-- Strict interiority for `c > 1` constraints: when `φ r s > 0` for `s > 0` and `1 < c`, every
state in `ccbfSafeSet (consolidatedCBF φ h) t w` satisfies `0 < h i t x` for all `i`. -/
theorem ccbfSafeSet_pos_of_one_lt (hc : 1 < c) (hφ : IsClassLL φ)
    (hneg : ∀ r < (0 : ℝ), ∀ s > (0 : ℝ), 1 < φ r s) (hpos : ∀ r s, (0 : ℝ) < s → 0 < φ r s)
    (hw : ∀ i : Fin c, 0 < w.ofLp i) (hx : x ∈ ccbfSafeSet (consolidatedCBF φ h) t w) :
    ∀ i : Fin c, 0 < h i t x := by
  have hcomp := mem_completeConstraintSet_iff.mp
    (ccbfSafeSet_subset_completeConstraintSet hφ hneg hw hx)
  rw [mem_ccbfSafeSet_iff, consolidatedCBF_apply] at hx
  intro i
  refine lt_of_le_of_ne (hcomp i) fun heq ↦ ?_
  have hphi_i : φ (h i t x) (w.ofLp i) = 1 :=
    heq ▸ (isClassLL_iff.mp hφ).2.2.1 (w.ofLp i) (hw i).le
  have hex : ∃ j : Fin c, j ≠ i := by
    by_cases hi0 : i.1 = 0
    · exact ⟨⟨1, hc⟩, fun hEq ↦ Nat.one_ne_zero (by simpa [hi0] using congrArg Fin.val hEq)⟩
    · exact ⟨⟨0, by omega⟩, fun hEq ↦ hi0 (congrArg Fin.val hEq).symm⟩
  rcases hex with ⟨j, hji⟩
  have hphi_j : 0 < φ (h j t x) (w.ofLp j) := hpos (h j t x) (w.ofLp j) (hw j)
  have hsum_ge : φ (h i t x) (w.ofLp i) + φ (h j t x) (w.ofLp j) ≤
      ∑ k : Fin c, φ (h k t x) (w.ofLp k) := by
    have hpair : ∑ k ∈ ({i, j} : Finset (Fin c)), φ (h k t x) (w.ofLp k) =
        φ (h i t x) (w.ofLp i) + φ (h j t x) (w.ofLp j) := Finset.sum_pair hji.symm
    exact hpair ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
      (hpos (h k t x) (w.ofLp k) (hw k)).le
  linarith

private theorem phi_antitone_weight_of_nonneg
    {r s₁ s₂ : ℝ} (hφ : IsClassLL φ) (hr : 0 ≤ r) (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    φ r s₂ ≤ φ r s₁ := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [(isClassLL_iff.mp hφ).2.2.1 s₂ (hs₁.le.trans hle),
      (isClassLL_iff.mp hφ).2.2.1 s₁ hs₁.le]
  · exact ((isClassLL_iff.mp hφ).2.2.2.2 r hpos).1.antitoneOn hs₁.le (hs₁.le.trans hle) hle

/-- Monotonicity of `consolidatedCBF` with respect to positive weights on `completeConstraintSet`.
-/
theorem consolidatedCBF_mono_weight (hφ : IsClassLL φ) (hw₁ : ∀ i : Fin c, 0 < w₁.ofLp i)
    (hle : ∀ i : Fin c, w₁.ofLp i ≤ w₂.ofLp i) (hx : x ∈ completeConstraintSet h t) :
    consolidatedCBF φ h t w₁ x ≤ consolidatedCBF φ h t w₂ x := by
  rw [consolidatedCBF_apply, consolidatedCBF_apply]
  have hsum : ∑ i : Fin c, φ (h i t x) (w₂.ofLp i) ≤ ∑ i : Fin c, φ (h i t x) (w₁.ofLp i) :=
    Finset.sum_le_sum fun i _ ↦
      phi_antitone_weight_of_nonneg hφ (mem_completeConstraintSet_iff.mp hx i) (hw₁ i) (hle i)
  linarith

/-- Strict monotonicity of `consolidatedCBF` with respect to weights when at least one constraint
is strictly positive and its weight strictly increases. -/
theorem consolidatedCBF_strict_mono_weight (hφ : IsClassLL φ) (hw₁ : ∀ i : Fin c, 0 < w₁.ofLp i)
    (hle : ∀ i : Fin c, w₁.ofLp i ≤ w₂.ofLp i) (hx : x ∈ completeConstraintSet h t)
    (hstrict : ∃ i : Fin c, 0 < h i t x ∧ w₁.ofLp i < w₂.ofLp i) :
    consolidatedCBF φ h t w₁ x < consolidatedCBF φ h t w₂ x := by
  rw [consolidatedCBF_apply, consolidatedCBF_apply]
  have hsum : ∑ i : Fin c, φ (h i t x) (w₂.ofLp i) < ∑ i : Fin c, φ (h i t x) (w₁.ofLp i) := by
    refine Finset.sum_lt_sum (fun i _ ↦
      phi_antitone_weight_of_nonneg hφ (mem_completeConstraintSet_iff.mp hx i) (hw₁ i) (hle i)) ?_
    rcases hstrict with ⟨i, hpos, hlt⟩
    exact ⟨i, Finset.mem_univ i, ((isClassLL_iff.mp hφ).2.2.2.2 (h i t x) hpos).1
      (hw₁ i).le ((hw₁ i).le.trans (hle i)) hlt⟩
  linarith

/-- Monotonicity of the C-CBF safe set intersected with `completeConstraintSet` under increasing
positive weights. -/
theorem ccbfSafeSet_mono_weights_inter (hφ : IsClassLL φ) (hw₁ : ∀ i : Fin c, 0 < w₁.ofLp i)
    (hle : ∀ i : Fin c, w₁.ofLp i ≤ w₂.ofLp i) :
    ccbfSafeSet (consolidatedCBF φ h) t w₁ ∩ completeConstraintSet h t ⊆
      ccbfSafeSet (consolidatedCBF φ h) t w₂ := fun _ ⟨hxH, hxh⟩ ↦
  mem_ccbfSafeSet_iff.mpr
    ((mem_ccbfSafeSet_iff.mp hxH).trans (consolidatedCBF_mono_weight hφ hw₁ hle hxh))

/-- Monotonicity of the C-CBF safe set under increasing positive weights. -/
theorem ccbfSafeSet_mono_weights (hφ : IsClassLL φ)
    (hneg : ∀ r < (0 : ℝ), ∀ s > (0 : ℝ), 1 < φ r s)
    (hw₁ : ∀ i : Fin c, 0 < w₁.ofLp i) (hle : ∀ i : Fin c, w₁.ofLp i ≤ w₂.ofLp i) :
    ccbfSafeSet (consolidatedCBF φ h) t w₁ ⊆ ccbfSafeSet (consolidatedCBF φ h) t w₂ := fun _ hx ↦
  ccbfSafeSet_mono_weights_inter hφ hw₁ hle
    ⟨hx, ccbfSafeSet_subset_completeConstraintSet hφ hneg hw₁ hx⟩

end ConsolidatedCBFProperties

/-! ## 5. C-CBF Derivative Expansion (Section 3.2) -/

section CCBFDerivativeExpansion

variable {n m c : ℕ} {φ : ℝ → ℝ → ℝ} {h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
  {t : ℝ} {w : EuclideanSpace ℝ (Fin c)} {x : EuclideanSpace ℝ (Fin n)}

/-- Partial time derivative of `consolidatedCBF φ h`. -/
theorem deriv_t_consolidatedCBF
    (hφ_h : ∀ i : Fin c, DifferentiableAt ℝ (fun r ↦ φ r (w.ofLp i)) (h i t x))
    (hh_t : ∀ i : Fin c, DifferentiableAt ℝ (fun τ ↦ h i τ x) t) :
    deriv (fun τ ↦ consolidatedCBF φ h τ w x) t = -⟪phiGradH φ h t w x, lieTime h t x⟫_ℝ := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin c, φ (h i τ x) (w.ofLp i))
      (∑ i : Fin c, deriv (fun r ↦ φ r (w.ofLp i)) (h i t x) * deriv (fun τ ↦ h i τ x) t) t := by
    simpa using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      show HasDerivAt (fun τ ↦ φ (h i τ x) (w.ofLp i)) _ t by
        simpa [Function.comp_def] using (hφ_h i).hasDerivAt.comp t (hh_t i).hasDerivAt
  have hH : HasDerivAt (fun τ ↦ consolidatedCBF φ h τ w x)
      (-(∑ i : Fin c, deriv (fun r ↦ φ r (w.ofLp i)) (h i t x) * deriv (fun τ ↦ h i τ x) t)) t :=
    by simpa [consolidatedCBF_apply] using (hasDerivAt_const t (1 : ℝ)).fun_sub hsum
  rw [hH.deriv]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    phiGradH_apply, lieTime_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Spatial gradient of `consolidatedCBF φ h` with respect to `x`. -/
theorem gradient_x_consolidatedCBF
    (hφ_h : ∀ i : Fin c, DifferentiableAt ℝ (fun r ↦ φ r (w.ofLp i)) (h i t x))
    (hh_x : ∀ i : Fin c, DifferentiableAt ℝ (h i t) x) :
    gradient (fun y ↦ consolidatedCBF φ h t w y) x =
      -(∑ i : Fin c, (phiGradH φ h t w x).ofLp i • gradient (h i t) x) := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin c, φ (h i t y) (w.ofLp i))
      (∑ i : Fin c, (phiGradH φ h t w x).ofLp i • fderiv ℝ (h i t) x) x := by
    simpa using HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      show HasFDerivAt (fun y ↦ φ (h i t y) (w.ofLp i)) _ x by
        simpa [Function.comp_def, phiGradH_apply] using
          (hφ_h i).hasDerivAt.comp_hasFDerivAt x (hh_x i).hasFDerivAt
  have hH : HasFDerivAt (fun y ↦ consolidatedCBF φ h t w y)
      (-(∑ i : Fin c, (phiGradH φ h t w x).ofLp i • fderiv ℝ (h i t) x)) x := by
    simpa [consolidatedCBF_apply] using (hasFDerivAt_const (1 : ℝ) x).fun_sub hsum
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  convert hH using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, neg_apply, sum_apply, smul_apply,
    smul_eq_mul, inner_neg_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (y := fderiv ℝ (h i t) x) (x := v))

/-- Drift Lie derivative of `consolidatedCBF φ h` along `f`. -/
theorem inner_gradient_x_consolidatedCBF_drift
    (hφ_h : ∀ i : Fin c, DifferentiableAt ℝ (fun r ↦ φ r (w.ofLp i)) (h i t x))
    (hh_x : ∀ i : Fin c, DifferentiableAt ℝ (h i t) x) :
    ⟪gradient (fun y ↦ consolidatedCBF φ h t w y) x, f x⟫_ℝ =
      -⟪phiGradH φ h t w x, lieDrift h f t x⟫_ℝ := by
  rw [gradient_x_consolidatedCBF hφ_h hh_x, inner_neg_left, sum_inner]
  congr 1
  simp only [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, lieDrift_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Control Lie derivative of `consolidatedCBF φ h` along `g(x) u`. -/
theorem inner_gradient_x_consolidatedCBF_control {u : EuclideanSpace ℝ (Fin m)}
    (hφ_h : ∀ i : Fin c, DifferentiableAt ℝ (fun r ↦ φ r (w.ofLp i)) (h i t x))
    (hh_x : ∀ i : Fin c, DifferentiableAt ℝ (h i t) x) :
    ⟪gradient (fun y ↦ consolidatedCBF φ h t w y) x, matMulVec (g x) u⟫_ℝ =
      -⟪matMulVec (lieControl h g t x)ᵀ (phiGradH φ h t w x), u⟫_ℝ := by
  have hcol : matMulVec (g x) u =
      ∑ j : Fin m, u.ofLp j • WithLp.toLp 2 (fun k : Fin n ↦ g x k j) := by
    ext k
    simp only [matMulVec_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [gradient_x_consolidatedCBF hφ_h hh_x, inner_neg_left, sum_inner]
  congr 1
  simp only [inner_smul_left, RCLike.conj_to_real, hcol, inner_sum, inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, matMulVec_apply,
    Matrix.transpose_apply, lieControl_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Weight gradient of `consolidatedCBF φ h` with respect to `w`. -/
theorem gradient_w_consolidatedCBF
    (hφ_w : ∀ i : Fin c, DifferentiableAt ℝ (fun s ↦ φ (h i t x) s) (w.ofLp i)) :
    gradient (fun v ↦ consolidatedCBF φ h t v x) w = -phiGradW φ h t w x := by
  have hsum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin c) ↦ ∑ i : Fin c, φ (h i t x) (v.ofLp i))
      (∑ i : Fin c, (phiGradW φ h t w x).ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i) w := by
    simpa using HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      show HasFDerivAt (fun v : EuclideanSpace ℝ (Fin c) ↦ φ (h i t x) (v.ofLp i)) _ w by
        simpa [Function.comp_def, phiGradW_apply] using
          (hφ_w i).hasDerivAt.comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hH : HasFDerivAt (fun v ↦ consolidatedCBF φ h t v x)
      (-(∑ i : Fin c, (phiGradW φ h t w x).ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i)) w := by
    simpa [consolidatedCBF_apply] using (hasFDerivAt_const (1 : ℝ) w).fun_sub hsum
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
  convert hH using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    neg_apply, sum_apply, smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Directional weight derivative of `consolidatedCBF φ h` along `wdot`. -/
theorem inner_gradient_w_consolidatedCBF {wdot : EuclideanSpace ℝ (Fin c)}
    (hφ_w : ∀ i : Fin c, DifferentiableAt ℝ (fun s ↦ φ (h i t x) s) (w.ofLp i)) :
    ⟪gradient (fun v ↦ consolidatedCBF φ h t v x) w, wdot⟫_ℝ = -⟪phiGradW φ h t w x, wdot⟫_ℝ := by
  rw [gradient_w_consolidatedCBF hφ_w, inner_neg_left]

/-- Control-affine expansion of `Ḣ + α(H)` for `consolidatedCBF φ h` under the weight adaptation
law `ẇ = μ + ν u`. -/
theorem ccbfDeriv_consolidatedCBF_eq
    {μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c)}
    {ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ}
    {α : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hφ_h : ∀ i : Fin c, DifferentiableAt ℝ (fun r ↦ φ r (w.ofLp i)) (h i t x))
    (hφ_w : ∀ i : Fin c, DifferentiableAt ℝ (fun s ↦ φ (h i t x) s) (w.ofLp i))
    (hh_t : ∀ i : Fin c, DifferentiableAt ℝ (fun τ ↦ h i τ x) t)
    (hh_x : ∀ i : Fin c, DifferentiableAt ℝ (h i t) x) :
    ccbfDeriv (consolidatedCBF φ h) f g t w (adaptationLaw μ ν t w x u) x u +
        α (consolidatedCBF φ h t w x) =
      (α (consolidatedCBF φ h t w x) -
          ⟪phiGradH φ h t w x, lieTime h t x + lieDrift h f t x⟫_ℝ -
          ⟪phiGradW φ h t w x, μ t w x⟫_ℝ) +
        ⟪-(matMulVec (lieControl h g t x)ᵀ (phiGradH φ h t w x) +
            matMulVec (ν t w x)ᵀ (phiGradW φ h t w x)), u⟫_ℝ := by
  rw [ccbfDeriv_apply, adaptationLaw_apply, inner_add_right, inner_add_right,
    deriv_t_consolidatedCBF hφ_h hh_t, inner_gradient_x_consolidatedCBF_drift hφ_h hh_x,
    inner_gradient_x_consolidatedCBF_control hφ_h hh_x, inner_gradient_w_consolidatedCBF hφ_w,
    inner_gradient_w_consolidatedCBF hφ_w, inner_matMulVec (ν t w x) (phiGradW φ h t w x) u,
    inner_add_right, inner_neg_left, inner_add_left]
  ring

end CCBFDerivativeExpansion

end Papers.arxiv_2304_01815
