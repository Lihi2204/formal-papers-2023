module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Gabor Orosz, Aaron D.
   Ames, "On the Safety of Connected Cruise Control: Analysis and Synthesis with Control Barrier
   Functions", arXiv:2309.00074 (v1), https://arxiv.org/abs/2309.00074. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2309_00074.ControlBarrier

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section III (Part 2): Extended Control Barrier Functions and Corollaries 1–2

Formalization of the relative-degree-2 extended CBF construction in Section III of Molnar, Orosz,
and Ames, *"On the Safety of Connected Cruise Control: Analysis and Synthesis with Control
Barrier Functions"* (`arXiv:2309.00074v1`), proved under standard Lean axioms using canonical
`ODE.IsExtendedClassKInf` and `ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf`.

## Source correspondence

- Compiled source: `2023_cdc.tex` (Section III,
  `arXiv:2309.00074v1`):
  - Eqs. (21)–(22), (25): `extendedBarrier`, `extendedSafeSet`, `extendedSafeBoundary`,
    `extendedScalarSafeInput`.
  - Corollary 1:
    `extended_cbf_safety_corollary`, `extended_nagumo_of_extended_cbf_safety_condition`.
  - Corollary 2:
    `HasCornerInwardDirection`, `hasCornerInwardDirection_of_linearIndependent`,
    `extended_nagumo_safety_corollary`, `extended_nagumo_safety_of_boundary`,
    `exists_counterexample_extended_nagumo_without_corner_transversality`.

## Formalization Notes

- **Corollary 2 (`\label{cor:extendedNagumo}` in `2023_cdc.tex`, `arXiv:2309.00074v1`)**:
  Omits a transversality hypothesis at $\partial\mathcal{S} \cap \partial\mathcal{S}_{\rm e}$
  and asserts invariance of $\mathcal{S} \cap \mathcal{S}_{\rm e}$ from
  `0 ≤ barrierDeriv he f g x (k x)` only on $\partial\mathcal{S}_{\rm e} \cap \mathcal{S}$.
  `exists_counterexample_extended_nagumo_without_corner_transversality` exhibits a smooth planar
  system satisfying all standing and local hypotheses of Section III and Corollary 2 whose
  trajectory from `0 ∈ ∂S ∩ ∂Se` exits $\mathcal{S} \cap \mathcal{S}_{\rm e}$. Adding
  `HasCornerInwardDirection` (or the boundary inequality on all of $\partial\mathcal{S}_{\rm e}$)
  repairs the result in `extended_nagumo_safety_corollary` and
  `extended_nagumo_safety_of_boundary`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2309_00074

/-! ## 1. Extended Barrier Function and Corollary 1 -/

section ExtendedCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Extended barrier function $h_{\rm e}(x) = L_f h(x) + \alpha(h(x))$ for relative-degree-2
systems. -/
noncomputable def extendedBarrier (h : E → ℝ) (f : E → E) (α : ℝ → ℝ) (x : E) : ℝ :=
  lieDerivF h f x + α (h x)
theorem extendedBarrier_def (h : E → ℝ) (f : E → E) (α : ℝ → ℝ) (x : E) :
    extendedBarrier h f α x = lieDerivF h f x + α (h x) := by rw [extendedBarrier]
@[simp, grind =] theorem extendedBarrier_apply (h : E → ℝ) (f : E → E) (α : ℝ → ℝ) (x : E) :
    extendedBarrier h f α x = lieDerivF h f x + α (h x) := by rw [extendedBarrier]

/-- Extended safe set $\mathcal{S}_{\rm e} = \{x : h_{\rm e}(x) \geq 0\}$. -/
noncomputable def extendedSafeSet (h : E → ℝ) (f : E → E) (α : ℝ → ℝ) : Set E :=
  safeSet (extendedBarrier h f α)
theorem extendedSafeSet_def (h : E → ℝ) (f : E → E) (α : ℝ → ℝ) :
    extendedSafeSet h f α = safeSet (extendedBarrier h f α) := by rw [extendedSafeSet]
@[simp, grind =] theorem mem_extendedSafeSet_iff {h : E → ℝ} {f : E → E} {α : ℝ → ℝ} {x : E} :
    x ∈ extendedSafeSet h f α ↔ 0 ≤ extendedBarrier h f α x := mem_safeSet_iff

/-- Extended safe boundary $\partial\mathcal{S}_{\rm e} = \{x : h_{\rm e}(x) = 0\}$. -/
noncomputable def extendedSafeBoundary (h : E → ℝ) (f : E → E) (α : ℝ → ℝ) : Set E :=
  safeBoundary (extendedBarrier h f α)
theorem extendedSafeBoundary_def (h : E → ℝ) (f : E → E) (α : ℝ → ℝ) :
    extendedSafeBoundary h f α = safeBoundary (extendedBarrier h f α) := by
  rw [extendedSafeBoundary]
@[simp, grind =] theorem mem_extendedSafeBoundary_iff {h : E → ℝ} {f : E → E} {α : ℝ → ℝ} {x : E} :
    x ∈ extendedSafeBoundary h f α ↔ extendedBarrier h f α x = 0 := mem_safeBoundary_iff

/-- Safe scalar input threshold for the extended barrier function `extendedBarrier h f α`. -/
noncomputable def extendedScalarSafeInput (h : E → ℝ) (f gVec : E → E) (α αe : ℝ → ℝ) (x : E) :
    ℝ := scalarSafeInput (extendedBarrier h f α) f gVec αe x
theorem extendedScalarSafeInput_def (h : E → ℝ) (f gVec : E → E) (α αe : ℝ → ℝ) (x : E) :
    extendedScalarSafeInput h f gVec α αe x =
      -(lieDerivF (extendedBarrier h f α) f x + αe (extendedBarrier h f α x)) /
        scalarLieDerivG (extendedBarrier h f α) gVec x := by
  rw [extendedScalarSafeInput, scalarSafeInput_apply]
@[simp, grind =] theorem extendedScalarSafeInput_apply (h : E → ℝ) (f gVec : E → E) (α αe : ℝ → ℝ)
    (x : E) : extendedScalarSafeInput h f gVec α αe x =
      -(lieDerivF (extendedBarrier h f α) f x + αe (extendedBarrier h f α x)) /
        scalarLieDerivG (extendedBarrier h f α) gVec x := by
  rw [extendedScalarSafeInput, scalarSafeInput_apply]

/-- **Extended CBF safety corollary**: on `[ProperSpace E]`, if `h` is differentiable,
`ODE.IsExtendedClassKInf α`, `lieDerivG h g x = 0` everywhere, `extendedBarrier h f α` is a CBF
with `αe`, `closedLoopField f g k` is locally Lipschitz, and
`-αe (he x) ≤ barrierDeriv he f g x (k x)` on `extendedSafeSet h f α`, then
`safeSet h ∩ extendedSafeSet h f α` is closed-loop safe. -/
theorem extended_cbf_safety_corollary [ProperSpace E]
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {h : E → ℝ} {α αe : ℝ → ℝ}
    (hh_diff : Differentiable ℝ h) (hα : ODE.IsExtendedClassKInf α)
    (hlg0 : ∀ x, lieDerivG h g x = 0)
    (hce : IsControlBarrierFunctionWith f g (extendedBarrier h f α) αe)
    (hklip : LocallyLipschitz (closedLoopField f g k))
    (hsafe_cond : ∀ x ∈ extendedSafeSet h f α,
      -αe (extendedBarrier h f α x) ≤ barrierDeriv (extendedBarrier h f α) f g x (k x)) :
    IsSafeClosedLoop f g k (safeSet h ∩ extendedSafeSet h f α) := by
  have hSe_inv := isSafeClosedLoop_iff.mp (cbf_safety_theorem hce hklip hsafe_cond)
  rw [isSafeClosedLoop_iff]
  intro x₀ hx₀ γ hγ t ht
  have ht_Se : ∀ s ∈ Ici (0 : ℝ), γ s ∈ extendedSafeSet h f α := fun s hs ↦
    hSe_inv x₀ hx₀.2 γ hγ s hs
  refine ⟨?_, ht_Se t ht⟩
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (h ∘ γ) (lieDerivF h f (γ s)) (Ici s) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_barrier_comp (k := k) (γ := γ) (s := Ici s) (t := s)
      (hh_diff (γ s)) (hγ.hasDerivWithinAt_Ici hs)
    simpa only [barrierDeriv_apply, hlg0, zero_apply, add_zero] using hd
  have h0_nn : 0 ≤ (h ∘ γ) 0 := by
    simpa only [Function.comp_def, hγ.apply_zero] using mem_safeSet_iff.mp hx₀.1
  exact mem_safeSet_iff.mpr (ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf hα
    (hh_diff.continuous.comp_continuousOn hγ.continuousOn) h0_nn hderiv (fun s hs ↦ by
      have hse_nn : 0 ≤ extendedBarrier h f α (γ s) := mem_extendedSafeSet_iff.mp (ht_Se s hs)
      rw [extendedBarrier_apply] at hse_nn; dsimp only [Function.comp_apply]; linarith) t ht)

/-- The extended CBF inequality on `extendedSafeSet h f α` implies the extended Nagumo boundary
condition on `extendedSafeBoundary h f α ∩ safeSet h`. -/
theorem extended_nagumo_of_extended_cbf_safety_condition
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {h : E → ℝ} {α αe : ℝ → ℝ} (hαe0 : αe 0 = 0)
    (hsafe_cond : ∀ x ∈ extendedSafeSet h f α,
      -αe (extendedBarrier h f α x) ≤ barrierDeriv (extendedBarrier h f α) f g x (k x)) :
    ∀ x ∈ extendedSafeBoundary h f α ∩ safeSet h,
      0 ≤ barrierDeriv (extendedBarrier h f α) f g x (k x) := by
  intro x hx
  have h1 := hsafe_cond x (safeBoundary_subset_safeSet _ hx.1)
  rwa [mem_extendedSafeBoundary_iff.mp hx.1, hαe0, neg_zero] at h1

/-! ## 2. Corner Transversality and Repaired Extended Nagumo Corollary -/

/-- Corner transversality condition at `∂S ∩ ∂Se`: at every corner point where both `h x = 0`
and `he x = 0`, there is a common strict inward direction `w` with `0 < fderiv ℝ h x w` and
`0 < fderiv ℝ he x w`. -/
def HasCornerInwardDirection (h he : E → ℝ) : Prop :=
  ∀ x ∈ safeBoundary h ∩ safeBoundary he, ∃ w : E, 0 < fderiv ℝ h x w ∧ 0 < fderiv ℝ he x w
theorem hasCornerInwardDirection_def (h he : E → ℝ) : HasCornerInwardDirection h he =
    ∀ x ∈ safeBoundary h ∩ safeBoundary he, ∃ w : E, 0 < fderiv ℝ h x w ∧ 0 < fderiv ℝ he x w := by
  rw [HasCornerInwardDirection]
@[grind =] theorem hasCornerInwardDirection_iff {h he : E → ℝ} : HasCornerInwardDirection h he ↔
    ∀ x ∈ safeBoundary h ∩ safeBoundary he, ∃ w : E, 0 < fderiv ℝ h x w ∧ 0 < fderiv ℝ he x w :=
  Iff.rfl

/-- Linear independence of `fderiv ℝ h x` and `fderiv ℝ he x` at every corner point in
`safeBoundary h ∩ safeBoundary he` implies `HasCornerInwardDirection h he`. -/
theorem hasCornerInwardDirection_of_linearIndependent {h he : E → ℝ}
    (hli : ∀ x ∈ safeBoundary h ∩ safeBoundary he,
      LinearIndependent ℝ ![fderiv ℝ h x, fderiv ℝ he x]) :
    HasCornerInwardDirection h he := by
  intro x hx
  have hlin := hli x hx
  have hnot_dep : ¬ ∃ c : ℝ, c • fderiv ℝ h x = fderiv ℝ he x := by
    rintro ⟨c, hc⟩
    have hsum : ![-c, (1 : ℝ)] 0 • ![fderiv ℝ h x, fderiv ℝ he x] 0 +
        ![-c, (1 : ℝ)] 1 • ![fderiv ℝ h x, fderiv ℝ he x] 1 = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
      rw [hc, neg_add_cancel]
    have hcoeff := (Fintype.linearIndependent_iff.mp hlin) ![(-c : ℝ), 1] (by
      simpa only [Fin.sum_univ_two] using hsum) 1
    simp at hcoeff
  have hh_ne : fderiv ℝ h x ≠ 0 := by
    intro hz
    have h1 := (Fintype.linearIndependent_iff.mp hlin) ![1, 0] (by
      simp [Fin.sum_univ_two, hz]) 0
    exact one_ne_zero h1
  have hker_not_le : ¬ (fderiv ℝ h x).ker ≤ (fderiv ℝ he x).ker := by
    intro hle
    obtain ⟨u, hu⟩ := exists_pos_fderiv_of_fderiv_ne_zero hh_ne
    let c : ℝ := fderiv ℝ he x u / fderiv ℝ h x u
    refine hnot_dep ⟨c, ContinuousLinearMap.ext fun y ↦ ?_⟩
    have hy_ker : y - (fderiv ℝ h x y / fderiv ℝ h x u) • u ∈ (fderiv ℝ h x).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hu.ne', sub_self]
    have hy_he := hle hy_ker
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul] at hy_he
    have heq : fderiv ℝ he x y = (fderiv ℝ h x y / fderiv ℝ h x u) * fderiv ℝ he x u :=
      sub_eq_zero.mp hy_he
    simp only [smul_apply, smul_eq_mul, c, heq]; ring
  rw [IsConcreteLE.not_le_iff_exists] at hker_not_le
  obtain ⟨v₀, hv₀_h, hv₀_he⟩ := hker_not_le
  have hv₀_h0 : fderiv ℝ h x v₀ = 0 := LinearMap.mem_ker.mp hv₀_h
  have hv₀_he_ne : fderiv ℝ he x v₀ ≠ 0 := fun h0 ↦ hv₀_he (LinearMap.mem_ker.mpr h0)
  obtain ⟨v, hv_he⟩ : ∃ v : E, fderiv ℝ h x v = 0 ∧ 0 < fderiv ℝ he x v := by
    rcases lt_or_gt_of_ne hv₀_he_ne with hneg | hpos
    · exact ⟨-v₀, by simp [hv₀_h0], by simpa only [map_neg, neg_pos] using hneg⟩
    · exact ⟨v₀, hv₀_h0, hpos⟩
  obtain ⟨u, hu_h⟩ := exists_pos_fderiv_of_fderiv_ne_zero hh_ne
  let M : ℝ := max 0 ((-fderiv ℝ he x u + 1) / fderiv ℝ he x v)
  refine ⟨u + M • v, ?_, ?_⟩
  · rw [map_add, map_smul, hv_he.1, smul_zero, add_zero]; exact hu_h
  · rw [map_add, map_smul, smul_eq_mul]
    have hM_ge : (-fderiv ℝ he x u + 1) / fderiv ℝ he x v ≤ M := le_max_right _ _
    have hmul := (div_le_iff₀ hv_he.2).mp hM_ge
    linarith

private lemma add_smul_mem_inter_safeSet_eventually_of_pos_fderiv
    {h he : E → ℝ} {x d : E} (hx : h x = 0) (hxe : he x = 0)
    (hd : DifferentiableAt ℝ h x) (hde : DifferentiableAt ℝ he x)
    (hpos : 0 < fderiv ℝ h x d) (hpose : 0 < fderiv ℝ he x d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • d ∈ safeSet h ∩ safeSet he :=
  (add_smul_mem_safeSet_eventually_of_pos_fderiv hx hd hpos).and
    (add_smul_mem_safeSet_eventually_of_pos_fderiv hxe hde hpose)

private lemma mem_tangentConeAt_inter_safeSet {h he : E → ℝ}
    (hh_diff : Differentiable ℝ h) (hhe_diff : Differentiable ℝ he)
    (hh_grad : ∀ x ∈ safeBoundary h ∩ safeSet he, fderiv ℝ h x ≠ 0)
    (hhe_grad : ∀ x ∈ safeBoundary he ∩ safeSet h, fderiv ℝ he x ≠ 0)
    (hcorner : HasCornerInwardDirection h he)
    {x w : E} (hx : x ∈ safeSet h ∩ safeSet he)
    (hw_h : h x = 0 → 0 ≤ fderiv ℝ h x w)
    (hw_he : he x = 0 → 0 ≤ fderiv ℝ he x w) :
    w ∈ tangentConeAt ℝ≥0 (safeSet h ∩ safeSet he) x := by
  have hxh : 0 ≤ h x := mem_safeSet_iff.mp hx.1
  have hxhe : 0 ≤ he x := mem_safeSet_iff.mp hx.2
  rcases hxh.eq_or_lt with hh0 | hhpos
  · rcases hxhe.eq_or_lt with hhe0 | hhepos
    · have hxc : x ∈ safeBoundary h ∩ safeBoundary he :=
        ⟨mem_safeBoundary_iff.mpr hh0.symm, mem_safeBoundary_iff.mpr hhe0.symm⟩
      obtain ⟨u, hu_h, hu_he⟩ := hcorner x hxc
      have hpert : ∀ ε : ℝ, 0 < ε →
          w + ε • u ∈ tangentConeAt ℝ≥0 (safeSet h ∩ safeSet he) x := fun ε hε ↦ by
        have hpos_h : 0 < fderiv ℝ h x (w + ε • u) := by
          rw [map_add, map_smul, smul_eq_mul]; nlinarith [hw_h hh0.symm]
        have hpos_he : 0 < fderiv ℝ he x (w + ε • u) := by
          rw [map_add, map_smul, smul_eq_mul]; nlinarith [hw_he hhe0.symm]
        exact mem_tangentConeAt_nnreal_of_eventually_add_smul_mem
          (add_smul_mem_inter_safeSet_eventually_of_pos_fderiv hh0.symm hhe0.symm
            (hh_diff x) (hhe_diff x) hpos_h hpos_he)
      have hlim : Tendsto (fun ε : ℝ ↦ w + ε • u) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
        simpa only [id_eq, zero_smul, add_zero] using tendsto_const_nhds.add
          (((continuous_id.tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).smul_const u)
      exact (ODE.isClosed_tangentConeAt (safeSet h ∩ safeSet he) x).mem_of_tendsto hlim
        (eventually_nhdsWithin_of_forall fun ε hε ↦ hpert ε hε)
    · rw [tangentConeAt_inter_nhds (safeSet_mem_nhds_of_pos hhe_diff.continuous hhepos)]
      exact mem_tangentConeAt_safeSet_of_fderiv_nonneg hh_diff.continuous hx.1 fun h0 ↦
        ⟨hh_diff x, hh_grad x ⟨mem_safeBoundary_iff.mpr h0, hx.2⟩, hw_h h0⟩
  · rcases hxhe.eq_or_lt with hhe0 | hhepos
    · rw [Set.inter_comm,
        tangentConeAt_inter_nhds (safeSet_mem_nhds_of_pos hh_diff.continuous hhpos)]
      exact mem_tangentConeAt_safeSet_of_fderiv_nonneg hhe_diff.continuous hx.2 fun h0 ↦
        ⟨hhe_diff x, hhe_grad x ⟨mem_safeBoundary_iff.mpr h0, hx.1⟩, hw_he h0⟩
    · have hx_int : x ∈ interior (safeSet h ∩ safeSet he) := by
        rw [interior_inter, mem_inter_iff]
        exact ⟨mem_interior_iff_mem_nhds.mpr (safeSet_mem_nhds_of_pos hh_diff.continuous hhpos),
          mem_interior_iff_mem_nhds.mpr (safeSet_mem_nhds_of_pos hhe_diff.continuous hhepos)⟩
      rw [ODE.tangentConeAt_eq_univ_of_mem_interior hx_int]
      trivial

/-- **Repaired extended Nagumo safety corollary**: on `[ProperSpace E]`, assuming `h` and
`he = extendedBarrier h f α` are differentiable with `α 0 = 0`, `lieDerivG h g x = 0` everywhere,
`fderiv ℝ h x ≠ 0` on `safeBoundary h ∩ extendedSafeSet h f α`, `fderiv ℝ he x ≠ 0` on
`extendedSafeBoundary h f α ∩ safeSet h`, `HasCornerInwardDirection h he`, locally Lipschitz
`closedLoopField f g k`, and `0 ≤ barrierDeriv he f g x (k x)` on
`extendedSafeBoundary h f α ∩ safeSet h`, the intersection `safeSet h ∩ extendedSafeSet h f α` is
closed-loop safe. -/
theorem extended_nagumo_safety_corollary [ProperSpace E]
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {h : E → ℝ} {α : ℝ → ℝ}
    (hh_diff : Differentiable ℝ h) (hhe_diff : Differentiable ℝ (extendedBarrier h f α))
    (hα0 : α 0 = 0) (hlg0 : ∀ x, lieDerivG h g x = 0)
    (hh_grad : ∀ x ∈ safeBoundary h ∩ extendedSafeSet h f α, fderiv ℝ h x ≠ 0)
    (hhe_grad : ∀ x ∈ extendedSafeBoundary h f α ∩ safeSet h,
      fderiv ℝ (extendedBarrier h f α) x ≠ 0)
    (hcorner : HasCornerInwardDirection h (extendedBarrier h f α))
    (hklip : LocallyLipschitz (closedLoopField f g k))
    (hnag : ∀ x ∈ extendedSafeBoundary h f α ∩ safeSet h,
      0 ≤ barrierDeriv (extendedBarrier h f α) f g x (k x)) :
    IsSafeClosedLoop f g k (safeSet h ∩ extendedSafeSet h f α) := by
  rw [isSafeClosedLoop_def]
  have hS_closed : IsClosed (safeSet h ∩ extendedSafeSet h f α) :=
    (isClosed_safeSet hh_diff.continuous).inter (isClosed_safeSet hhe_diff.continuous)
  refine isForwardInvariant_of_locallyLipschitz_tangentCone hS_closed hklip fun x hx ↦ ?_
  refine mem_tangentConeAt_inter_safeSet hh_diff hhe_diff hh_grad hhe_grad hcorner hx ?_ ?_
  · intro hh0
    have hhe_nn : 0 ≤ extendedBarrier h f α x := mem_extendedSafeSet_iff.mp hx.2
    rw [extendedBarrier_apply, hh0, hα0, add_zero] at hhe_nn
    have hbd : barrierDeriv h f g x (k x) = lieDerivF h f x := by
      simp only [barrierDeriv_apply, hlg0, zero_apply, add_zero]
    rw [← barrierDeriv_closedLoop, hbd]; exact hhe_nn
  · intro hhe0
    rw [← barrierDeriv_closedLoop]; exact hnag x ⟨mem_extendedSafeBoundary_iff.mpr hhe0, hx.1⟩

/-- **Alternative repair of extended Nagumo via full boundary safety**: if
`0 ≤ barrierDeriv he f g x (k x)` holds on all of `extendedSafeBoundary h f α` and
`ODE.IsExtendedClassKInf α`, then `safeSet h ∩ extendedSafeSet h f α` is closed-loop safe even
when corner gradients are anti-parallel. -/
theorem extended_nagumo_safety_of_boundary [ProperSpace E]
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {h : E → ℝ} {α : ℝ → ℝ}
    (hh_diff : Differentiable ℝ h) (hhe_diff : Differentiable ℝ (extendedBarrier h f α))
    (hα : ODE.IsExtendedClassKInf α) (hlg0 : ∀ x, lieDerivG h g x = 0)
    (hhe_grad : ∀ x ∈ extendedSafeBoundary h f α, fderiv ℝ (extendedBarrier h f α) x ≠ 0)
    (hklip : LocallyLipschitz (closedLoopField f g k))
    (hnag : ∀ x ∈ extendedSafeBoundary h f α,
      0 ≤ barrierDeriv (extendedBarrier h f α) f g x (k x)) :
    IsSafeClosedLoop f g k (safeSet h ∩ extendedSafeSet h f α) := by
  have hSe_inv := isSafeClosedLoop_iff.mp
    (nagumo_safety_sufficiency hhe_diff.continuous (fun x _ ↦ hhe_diff x) hhe_grad hklip hnag)
  rw [isSafeClosedLoop_iff]
  intro x₀ hx₀ γ hγ t ht
  have ht_Se : ∀ s ∈ Ici (0 : ℝ), γ s ∈ extendedSafeSet h f α := fun s hs ↦
    hSe_inv x₀ hx₀.2 γ hγ s hs
  refine ⟨?_, ht_Se t ht⟩
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (h ∘ γ) (lieDerivF h f (γ s)) (Ici s) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_barrier_comp (k := k) (γ := γ) (s := Ici s) (t := s)
      (hh_diff (γ s)) (hγ.hasDerivWithinAt_Ici hs)
    simpa only [barrierDeriv_apply, hlg0, zero_apply, add_zero] using hd
  have h0_nn : 0 ≤ (h ∘ γ) 0 := by
    simpa only [Function.comp_def, hγ.apply_zero] using mem_safeSet_iff.mp hx₀.1
  exact mem_safeSet_iff.mpr (ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf hα
    (hh_diff.continuous.comp_continuousOn hγ.continuousOn) h0_nn hderiv (fun s hs ↦ by
      have hse_nn : 0 ≤ extendedBarrier h f α (γ s) := mem_extendedSafeSet_iff.mp (ht_Se s hs)
      rw [extendedBarrier_apply] at hse_nn; dsimp only [Function.comp_apply]; linarith) t ht)

/-! ## 3. Explicit Planar Counterexample Without Corner Transversality -/

private noncomputable def ceProj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
private noncomputable def ceProj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
private noncomputable def ceH (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 - (x 1) ^ 2
private noncomputable def ceF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-2 * x 0 + 2 * x 1) • EuclideanSpace.single (0 : Fin 2) 1 +
    EuclideanSpace.single (1 : Fin 2) 1
private noncomputable def ceGVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 * x 1) • EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1
private def ceK (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 0
private def ceAlpha (r : ℝ) : ℝ := r

private lemma ceProj_hasFDerivAt (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma ceH_contDiff : ContDiff ℝ 1 ceH := by
  have heq : ceH = fun x : EuclideanSpace ℝ (Fin 2) ↦ ceProj0 x - (ceProj1 x) ^ 2 := by
    ext x; rfl
  rw [heq]
  exact ceProj0.contDiff.sub (ceProj1.contDiff.pow 2)

private lemma ceH_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ceH (ceProj0 - (2 * x 1) • ceProj1) x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2) ((2 * x 1) • ceProj1) x := by
    simpa [pow_one, ceProj1] using (ceProj_hasFDerivAt 1 x).pow 2
  exact (ceProj_hasFDerivAt 0 x).sub h1

private lemma ceH_fderiv_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ceH x v = v 0 - 2 * x 1 * v 1 := by
  rw [(ceH_hasFDerivAt x).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, ceProj0, ceProj1, PiLp.proj_apply]

private lemma ceLieDerivF_eq (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivF ceH ceF x = -2 * x 0 := by
  rw [lieDerivF_apply, ceH_fderiv_apply]
  simp only [ceF, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue]
  norm_num

private lemma ceExtendedBarrier_eq (x : EuclideanSpace ℝ (Fin 2)) :
    extendedBarrier ceH ceF ceAlpha x = -x 0 - (x 1) ^ 2 := by
  rw [extendedBarrier_apply, ceLieDerivF_eq]; simp only [ceAlpha, ceH]; ring

private lemma ceExtendedBarrier_contDiff : ContDiff ℝ 1 (extendedBarrier ceH ceF ceAlpha) := by
  have heq : extendedBarrier ceH ceF ceAlpha =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ -ceProj0 x - (ceProj1 x) ^ 2 :=
    funext ceExtendedBarrier_eq
  rw [heq]
  exact ceProj0.contDiff.neg.sub (ceProj1.contDiff.pow 2)

private lemma ceExtendedBarrier_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (extendedBarrier ceH ceF ceAlpha) (-ceProj0 - (2 * x 1) • ceProj1) x := by
  have heq : extendedBarrier ceH ceF ceAlpha =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 0 - (z 1) ^ 2 := funext ceExtendedBarrier_eq
  rw [heq]
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2) ((2 * x 1) • ceProj1) x := by
    simpa [pow_one, ceProj1] using (ceProj_hasFDerivAt 1 x).pow 2
  exact (ceProj_hasFDerivAt 0 x).neg.sub h1

private lemma ceExtendedBarrier_fderiv_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (extendedBarrier ceH ceF ceAlpha) x v = -v 0 - 2 * x 1 * v 1 := by
  rw [(ceExtendedBarrier_hasFDerivAt x).fderiv]
  simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul, ceProj0, ceProj1, PiLp.proj_apply]

private lemma ceClosedLoop_apply (x : EuclideanSpace ℝ (Fin 2)) :
    closedLoopField ceF (scalarInputMap ceGVec) ceK x = ceF x := by
  simp only [closedLoopField_apply, scalarInputMap_apply, ceK, zero_smul, add_zero]

private lemma ceF_lipschitz : LocallyLipschitz ceF := by
  have hlip : LipschitzWith 4 ceF := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ceF, ceF]
    have hdiff : ((-2 * x 0 + 2 * x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) 1) -
        ((-2 * y 0 + 2 * y 1) • EuclideanSpace.single (0 : Fin 2) 1 +
          EuclideanSpace.single (1 : Fin 2) 1) =
        (-2 * (x 0 - y 0) + 2 * (x 1 - y 1)) • EuclideanSpace.single (0 : Fin 2) 1 := by
      rw [add_sub_add_right_eq_sub, ← sub_smul]; congr 1; ring
    rw [hdiff, norm_smul, PiLp.norm_single, norm_one, mul_one, NNReal.coe_ofNat, Real.norm_eq_abs]
    have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
    have h1 : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
    have htri : |-2 * (x 0 - y 0) + 2 * (x 1 - y 1)| ≤ 2 * |x 0 - y 0| + 2 * |x 1 - y 1| := by
      calc |-2 * (x 0 - y 0) + 2 * (x 1 - y 1)|
          ≤ |-2 * (x 0 - y 0)| + |2 * (x 1 - y 1)| := abs_add_le _ _
        _ = 2 * |x 0 - y 0| + 2 * |x 1 - y 1| := by rw [abs_mul, abs_mul]; norm_num
    linarith
  exact hlip.locallyLipschitz

private lemma ceGVec_lipschitz : LocallyLipschitz ceGVec := by
  have hlip : LipschitzWith 2 ceGVec := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ceGVec, ceGVec]
    have hdiff : ((2 * x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) 1) -
        ((2 * y 1) • EuclideanSpace.single (0 : Fin 2) 1 +
          EuclideanSpace.single (1 : Fin 2) 1) =
        (2 * (x 1 - y 1)) • EuclideanSpace.single (0 : Fin 2) 1 := by
      rw [add_sub_add_right_eq_sub, ← sub_smul]; congr 1; ring
    rw [hdiff, norm_smul, PiLp.norm_single, norm_one, mul_one, NNReal.coe_ofNat, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
    linarith
  exact hlip.locallyLipschitz

private noncomputable def ceTrajFrom0 (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  x₀ 1 - 1 / 2 + t + (x₀ 0 - x₀ 1 + 1 / 2) * Real.exp (-2 * t)
private noncomputable def ceTrajFrom (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ceTrajFrom0 x₀ t • EuclideanSpace.single (0 : Fin 2) 1 +
    (x₀ 1 + t) • EuclideanSpace.single (1 : Fin 2) 1
private lemma ceTrajFrom_coord0 (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ceTrajFrom x₀ t 0 = ceTrajFrom0 x₀ t := by simp [ceTrajFrom]
private lemma ceTrajFrom_coord1 (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ceTrajFrom x₀ t 1 = x₀ 1 + t := by simp [ceTrajFrom]

private lemma ceTrajFrom0_hasDerivAt (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (ceTrajFrom0 x₀) (-2 * ceTrajFrom0 x₀ t + 2 * (x₀ 1 + t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ (x₀ 0 - x₀ 1 + 1 / 2) * Real.exp (-2 * s))
      ((x₀ 0 - x₀ 1 + 1 / 2) * (Real.exp (-2 * t) * (-2))) t :=
    (((hasDerivAt_id' t).const_mul (-2)).congr_deriv (by ring)).exp.const_mul _
  have hlin : HasDerivAt (fun s : ℝ ↦ x₀ 1 - 1 / 2 + s) 1 t :=
    (hasDerivAt_id' t).const_add _
  exact (hlin.add hexp).congr_deriv (by dsimp only [ceTrajFrom0]; ring)

private lemma ceTrajFrom_isGlobalForwardODESol (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ODE.IsGlobalForwardODESol (closedLoopField ceF (scalarInputMap ceGVec) ceK)
      Set.univ x₀ (ceTrajFrom x₀) := by
  refine ⟨?_, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
  · ext i; fin_cases i
    · change ceTrajFrom x₀ 0 0 = x₀ 0
      simp only [ceTrajFrom_coord0, ceTrajFrom0, mul_zero, Real.exp_zero]; ring
    · change ceTrajFrom x₀ 0 1 = x₀ 1
      simp only [ceTrajFrom_coord1, add_zero]
  · have h0 : HasDerivAt
        (fun s : ℝ ↦ ceTrajFrom0 x₀ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        ((-2 * ceTrajFrom0 x₀ t + 2 * (x₀ 1 + t)) • EuclideanSpace.single (0 : Fin 2) 1) t :=
      (ceTrajFrom0_hasDerivAt x₀ t).smul_const _
    have h1 : HasDerivAt
        (fun s : ℝ ↦ (x₀ 1 + s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1) t :=
      ((hasDerivAt_id' t).const_add (x₀ 1)).smul_const _
    exact ((h0.add h1).congr_deriv (by
      rw [one_smul, ceClosedLoop_apply, ceF, ceTrajFrom_coord0,
        ceTrajFrom_coord1])).hasDerivWithinAt

/-- **Sharp counterexample to extended Nagumo without corner transversality**: in
`EuclideanSpace ℝ (Fin 2)` with `h x = x₀ - x₁²`, `f x = (-2 x₀ + 2 x₁, 1)`,
`gVec x = (2 x₁, 1)`, `k x = 0`, and `α = id`, every standing and local hypothesis of Section III
holds (including `ContDiff ℝ 1`, `ODE.IsExtendedClassKInf α`, local Lipschitzness of `f`, `gVec`,
`k`, and the closed-loop field, global forward solution existence from every initial state,
`lieDerivG h g = 0`, nonvanishing gradients on both boundaries, and the Nagumo inequality on
`extendedSafeBoundary h f α ∩ safeSet h`), yet `safeSet h ∩ extendedSafeSet h f α` is not
closed-loop safe. -/
theorem exists_counterexample_extended_nagumo_without_corner_transversality :
    ∃ (f gVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (k : EuclideanSpace ℝ (Fin 2) → ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ → ℝ),
      ContDiff ℝ 1 h ∧ ContDiff ℝ 1 (extendedBarrier h f α) ∧ ContDiff ℝ 1 α ∧
      ODE.IsExtendedClassKInf α ∧
      LocallyLipschitz f ∧ LocallyLipschitz gVec ∧ LocallyLipschitz k ∧
      LocallyLipschitz (closedLoopField f (scalarInputMap gVec) k) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol (closedLoopField f (scalarInputMap gVec) k) Set.univ x₀ γ) ∧
      (∀ x, lieDerivG h (scalarInputMap gVec) x = 0) ∧
      (∀ x ∈ safeBoundary h, fderiv ℝ h x ≠ 0) ∧
      (∀ x ∈ extendedSafeBoundary h f α, fderiv ℝ (extendedBarrier h f α) x ≠ 0) ∧
      (∀ x ∈ extendedSafeBoundary h f α ∩ safeSet h,
        0 ≤ barrierDeriv (extendedBarrier h f α) f (scalarInputMap gVec) x (k x)) ∧
      ¬ IsSafeClosedLoop f (scalarInputMap gVec) k (safeSet h ∩ extendedSafeSet h f α) := by
  refine ⟨ceF, ceGVec, ceK, ceH, ceAlpha, ceH_contDiff, ceExtendedBarrier_contDiff, contDiff_id,
    ODE.isExtendedClassKInf_id, ceF_lipschitz, ceGVec_lipschitz,
    (LipschitzWith.const (0 : ℝ)).locallyLipschitz, ?_,
    fun x₀ ↦ ⟨ceTrajFrom x₀, ceTrajFrom_isGlobalForwardODESol x₀⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hcl : closedLoopField ceF (scalarInputMap ceGVec) ceK = ceF := funext ceClosedLoop_apply
    rw [hcl]; exact ceF_lipschitz
  · intro x
    rw [lieDerivG_scalarInputMap_eq_zero_iff, scalarLieDerivG_apply, ceH_fderiv_apply]
    simp only [ceGVec, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      Fin.isValue]
    norm_num
  · intro x _ hz
    have h0 := DFunLike.congr_fun hz (EuclideanSpace.single (0 : Fin 2) 1)
    rw [ceH_fderiv_apply, zero_apply] at h0; simp at h0
  · intro x _ hz
    have h0 := DFunLike.congr_fun hz (EuclideanSpace.single (0 : Fin 2) 1)
    rw [ceExtendedBarrier_fderiv_apply, zero_apply] at h0; simp at h0
  · intro x ⟨hx_b, hx_s⟩
    rw [mem_extendedSafeBoundary_iff, ceExtendedBarrier_eq] at hx_b
    rw [mem_safeSet_iff, ceH] at hx_s
    have hx1_sq : (x 1) ^ 2 ≤ 0 := by linarith
    have hx1_zero : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hx1_sq (sq_nonneg _))
    have hx0_zero : x 0 = 0 := by nlinarith
    rw [barrierDeriv_closedLoop, ceClosedLoop_apply, ceExtendedBarrier_fderiv_apply]
    simp only [ceF, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Fin.isValue,
      hx0_zero, hx1_zero]
    norm_num
  · intro hsafe
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        safeSet ceH ∩ extendedSafeSet ceH ceF ceAlpha := by
      refine ⟨by simp [mem_safeSet_iff, ceH], ?_⟩
      rw [mem_extendedSafeSet_iff, ceExtendedBarrier_eq]; simp
    have hmem1 := isSafeClosedLoop_iff.mp hsafe 0 h0_mem (ceTrajFrom 0)
      (ceTrajFrom_isGlobalForwardODESol 0) 1 zero_le_one
    have hh1 : 0 ≤ ceH (ceTrajFrom 0 1) := mem_safeSet_iff.mp hmem1.1
    rw [ceH, ceTrajFrom_coord0, ceTrajFrom_coord1, ceTrajFrom0] at hh1
    have hexp_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [PiLp.zero_apply] at hh1
    linarith

end ExtendedCBF

end Papers.arxiv_2309_00074
