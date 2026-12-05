module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Takeshi Takaishi, Yoshimi
   Tanaka, "What is the physical origin of the gradient flow structure of variational fracture
   models?", arXiv:2311.00730, https://arxiv.org/abs/2311.00730. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2311_00730.CrackEvolution

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Velocity-Dependent Fracture Energy, Inverse Mobility, and the Crack-Tip ODE Law

Constitutive, complementarity, and Cauchy–Lipschitz well-posedness theory for crack propagation
under a velocity-dependent fracture energy `G_c^*(V) = G_c + α^*(V)`:

1. **Constitutive law and inverse mobility**: `IsVelocityDissipation`, `velocityFractureEnergy`,
   surjectivity `α^*([0, ∞)) = [0, ∞)` under coercivity, and `inverseMobility` (`β^*(s)`) with
   order, inverse, and continuity properties.
2. **Velocity-dependent Griffith complementarity and bounded-`α^*` sharpness**:
   `IsVelocityGriffithState`, unconditional equivalence with `α^*(V) = (G - G_c)_+`, dissipation
   rate identities, inverse-mobility equivalence under range membership or coercivity, and bounded
   benchmark `boundedVelocityDissipation` (`α^*(V) = V / (1 + V)`).
3. **Crack-tip ODE and Cauchy–Lipschitz local well-posedness**: `IsVelocityGriffithODESol`,
   pointwise Griffith equivalence, monotonicity, local Lipschitzness of `β^*`, and
   Cauchy–Lipschitz local existence and uniqueness.
4. **Linear viscosity law and tent release rate**: `linearVelocityDissipation` (`α^*(V) = α V`),
   `inverseMobility_linear` (`β^*(s) = α⁻¹ (s)_+`), rate-viscous ODE equivalence, and local
   well-posedness for `tentReleaseRate`.

## Main declarations

- `Papers.arxiv_2311_00730.IsVelocityDissipation`,
  `Papers.arxiv_2311_00730.velocityFractureEnergy`,
  `Papers.arxiv_2311_00730.IsVelocityDissipation.image_Ici_of_tendsto`,
  `Papers.arxiv_2311_00730.inverseMobility`,
  `Papers.arxiv_2311_00730.IsVelocityDissipation.αStar_inverseMobility`,
  `Papers.arxiv_2311_00730.IsVelocityDissipation.continuous_inverseMobility`.
- `Papers.arxiv_2311_00730.IsVelocityGriffithState`,
  `Papers.arxiv_2311_00730.isVelocityGriffithState_iff_eq_posPart`,
  `Papers.arxiv_2311_00730.sub_mul_eq_αStar_mul_of_isVelocityGriffithState`,
  `Papers.arxiv_2311_00730.mul_eq_αStar_mul_of_eq_posPart`,
  `Papers.arxiv_2311_00730.isVelocityGriffithState_iff_eq_inverseMobility_of_mem_image`,
  `Papers.arxiv_2311_00730.isVelocityGriffithState_iff_eq_inverseMobility`,
  `Papers.arxiv_2311_00730.boundedVelocityDissipation`,
  `Papers.arxiv_2311_00730.not_exists_isVelocityGriffithState_boundedVelocityDissipation`,
  `Papers.arxiv_2311_00730.not_exists_nonneg_response_equiv_boundedVelocityDissipation`.
- `Papers.arxiv_2311_00730.IsVelocityGriffithODESol`,
  `Papers.arxiv_2311_00730.isVelocityGriffithODESol_iff_forall_isVelocityGriffithState`,
  `Papers.arxiv_2311_00730.IsVelocityGriffithODESol.monotoneOn`,
  `Papers.arxiv_2311_00730.locallyLipschitz_inverseMobility`,
  `Papers.arxiv_2311_00730.exists_local_unique_isVelocityGriffithODESol`,
  `Papers.arxiv_2311_00730.exists_local_unique_isVelocityGriffithODESol_of_contDiffOn`.
- `Papers.arxiv_2311_00730.linearVelocityDissipation`,
  `Papers.arxiv_2311_00730.inverseMobility_linear`,
  `Papers.arxiv_2311_00730.lipschitzWith_inverseMobility_linear`,
  `Papers.arxiv_2311_00730.isVelocityGriffithODESol_linear_iff`,
  `Papers.arxiv_2311_00730.isVelocityGriffithODESol_linear_iff_mul_derivWithin`,
  `Papers.arxiv_2311_00730.tentReleaseRate`,
  `Papers.arxiv_2311_00730.exists_local_unique_isVelocityGriffithODESol_tentReleaseRate`.

## Source correspondence

- `V-dep-Gc-v7.tex` (`arXiv:2311.00730`): Section 3.1 and Section 3.2: condition
  `\eqref{HGcV}`, system `\eqref{G2}`, `\label{P1}` (`\eqref{aV}`, `\eqref{V=beta}`), `\label{wp}`
  (`\eqref{G2I2}`), and `\label{alphaV}` (`\eqref{aODE}`).

## Formalization Notes

Condition `\eqref{HGcV}` assumes `G_c > 0` and that `\alpha^*` is continuous and strictly
increasing on `[0, \infty)` with `\alpha^*(0) = 0`, without requiring `\alpha^*` to be unbounded
above (`\lim_{V \to \infty} \alpha^*(V) = +\infty`). Under `\eqref{HGcV}` alone, the equivalence
between `\eqref{G2}` and `\alpha^*(V) = (G - G_c)_+` (`\eqref{aV}`) holds unconditionally
(`isVelocityGriffithState_iff_eq_posPart`), whereas evaluating `(\alpha^*)^{-1}(s)` on all
`s \ge 0` in `\beta^*` and passing to `V = \beta^*(G - G_c)` (`\eqref{V=beta}`) and the ODE
`\eqref{G2I2}` requires `(G - G_c)_+ \in \alpha^*([0, \infty))` pointwise
(`isVelocityGriffithState_iff_eq_inverseMobility_of_mem_image`), or globally
`\lim_{V \to \infty} \alpha^*(V) = +\infty` (`isVelocityGriffithState_iff_eq_inverseMobility`). For
`\alpha^*(V) = V / (1 + V)` with `G_c = 1` and `G = 2`, `\eqref{G2}` admits no solution `V \ge 0`,
so no response function `\beta` makes `\eqref{G2}` equivalent to `V = \beta(G - G_c)`
(`not_exists_isVelocityGriffithState_boundedVelocityDissipation`,
`not_exists_nonneg_response_equiv_boundedVelocityDissipation`).
-/

public section

namespace Papers.arxiv_2311_00730

open scoped NNReal Topology

/-! ### 1. Velocity-Dependent Fracture Energy and Inverse Mobility -/

/-- Constitutive hypotheses on `G_c^*(V) = G_c + α^*(V)`: `G_c > 0`, `α^*(0) = 0`, and `α^*` is
continuous and strictly increasing on `[0, ∞)`. -/
def IsVelocityDissipation (Gc : ℝ) (αStar : ℝ → ℝ) : Prop :=
  0 < Gc ∧ αStar 0 = 0 ∧ ContinuousOn αStar (Set.Ici 0) ∧ StrictMonoOn αStar (Set.Ici 0)

/-- Unfolding identity for `IsVelocityDissipation`. -/
theorem isVelocityDissipation_def (Gc : ℝ) (αStar : ℝ → ℝ) :
    IsVelocityDissipation Gc αStar =
      (0 < Gc ∧ αStar 0 = 0 ∧ ContinuousOn αStar (Set.Ici 0) ∧ StrictMonoOn αStar (Set.Ici 0)) := by
  rfl

@[simp, grind =] theorem isVelocityDissipation_iff {Gc : ℝ} {αStar : ℝ → ℝ} :
    IsVelocityDissipation Gc αStar ↔
      0 < Gc ∧ αStar 0 = 0 ∧ ContinuousOn αStar (Set.Ici 0) ∧ StrictMonoOn αStar (Set.Ici 0) := by
  rfl

/-- Velocity-dependent fracture energy `G_c^*(V) := G_c + α^*(V)`. -/
def velocityFractureEnergy (Gc : ℝ) (αStar : ℝ → ℝ) (V : ℝ) : ℝ := Gc + αStar V

/-- Unfolding identity for `velocityFractureEnergy`. -/
theorem velocityFractureEnergy_def (Gc : ℝ) (αStar : ℝ → ℝ) (V : ℝ) :
    velocityFractureEnergy Gc αStar V = Gc + αStar V := by rfl

@[simp, grind =] theorem velocityFractureEnergy_apply (Gc : ℝ) (αStar : ℝ → ℝ) (V : ℝ) :
    velocityFractureEnergy Gc αStar V = Gc + αStar V := by rfl

/-- Inverse mobility response `β^*(s)`: zero for `s < 0`, and the right-inverse
`Function.invFunOn αStar (Set.Ici 0) s` on `[0, ∞)` for `s ≥ 0`. -/
noncomputable def inverseMobility (αStar : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < 0 then 0 else Function.invFunOn αStar (Set.Ici 0) s

/-- Unfolding identity for `inverseMobility`. -/
theorem inverseMobility_def (αStar : ℝ → ℝ) (s : ℝ) :
    inverseMobility αStar s = if s < 0 then 0 else Function.invFunOn αStar (Set.Ici 0) s := by rfl

/-- For `s < 0`, `inverseMobility αStar s = 0`. -/
theorem inverseMobility_of_neg (αStar : ℝ → ℝ) {s : ℝ} (hs : s < 0) :
    inverseMobility αStar s = 0 := by rw [inverseMobility_def]; exact ite_eq_left hs

/-- For `s ≥ 0`, `inverseMobility αStar s = Function.invFunOn αStar (Set.Ici 0) s`. -/
theorem inverseMobility_of_nonneg (αStar : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    inverseMobility αStar s = Function.invFunOn αStar (Set.Ici 0) s := by
  rw [inverseMobility_def]; exact ite_eq_right (not_lt.mpr hs)

/-- Whenever `s < 0` or `s ∈ αStar '' Set.Ici 0`, `inverseMobility αStar s` is nonnegative. -/
theorem inverseMobility_nonneg_of_mem_image {αStar : ℝ → ℝ} {s : ℝ}
    (hs : s < 0 ∨ s ∈ αStar '' Set.Ici 0) : 0 ≤ inverseMobility αStar s := by
  by_cases hneg : s < 0
  · rw [inverseMobility_of_neg αStar hneg]
  · rw [inverseMobility_of_nonneg αStar (not_lt.mp hneg)]
    rcases hs with hlt | ⟨V, hV, rfl⟩
    · exact absurd hlt hneg
    · exact Function.invFunOn_mem ⟨V, hV, rfl⟩

/-- Right-inverse identity `αStar (inverseMobility αStar s) = s` for `s ≥ 0` in
`αStar '' Set.Ici 0`. -/
theorem αStar_inverseMobility_of_mem_image {αStar : ℝ → ℝ} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ∈ αStar '' Set.Ici 0) : αStar (inverseMobility αStar s) = s := by
  rw [inverseMobility_of_nonneg αStar hs0]
  rcases hs with ⟨V, hV, rfl⟩
  exact Function.invFunOn_eq ⟨V, hV, rfl⟩

section ConstitutiveProperties

variable {Gc : ℝ} {αStar : ℝ → ℝ}

/-- Positivity of `Gc` under `IsVelocityDissipation Gc αStar`. -/
theorem IsVelocityDissipation.Gc_pos (hα : IsVelocityDissipation Gc αStar) : 0 < Gc := by
  exact hα.1

/-- Nonnegativity of `αStar V` for every `V ≥ 0` under `IsVelocityDissipation Gc αStar`. -/
theorem IsVelocityDissipation.nonneg (hα : IsVelocityDissipation Gc αStar) {V : ℝ} (hV : 0 ≤ V) :
    0 ≤ αStar V := by
  rw [← hα.2.1]; exact hα.2.2.2.monotoneOn Set.self_mem_Ici hV hV

/-- Equivalence `(0 ≤ V ∧ 0 ≤ αStar V) ↔ 0 ≤ V` encoding nonnegativity on `[0, ∞)`. -/
theorem IsVelocityDissipation.nonneg_iff (hα : IsVelocityDissipation Gc αStar) {V : ℝ} :
    (0 ≤ V ∧ 0 ≤ αStar V) ↔ 0 ≤ V := ⟨fun h ↦ h.1, fun hV ↦ ⟨hV, hα.nonneg hV⟩⟩

/-- For `V ≥ 0`, `αStar V > 0` holds if and only if `V > 0`. -/
theorem IsVelocityDissipation.pos_iff (hα : IsVelocityDissipation Gc αStar) {V : ℝ} (hV : 0 ≤ V) :
    0 < αStar V ↔ 0 < V := by
  nth_rw 1 [← hα.2.1]; exact hα.2.2.2.lt_iff_lt Set.self_mem_Ici hV

/-- For `V ≥ 0`, `αStar V = 0` holds if and only if `V = 0`. -/
theorem IsVelocityDissipation.eq_zero_iff (hα : IsVelocityDissipation Gc αStar) {V : ℝ}
    (hV : 0 ≤ V) : αStar V = 0 ↔ V = 0 := by
  exact ⟨fun h0 ↦ hα.2.2.2.injOn hV Set.self_mem_Ici (h0.trans hα.2.1.symm), fun h0 ↦ h0 ▸ hα.2.1⟩

/-- If `IsVelocityDissipation Gc αStar` holds and `αStar V → +∞` as `V → +∞`, then the image of
`[0, ∞)` under `αStar` is `[0, ∞)`. -/
theorem IsVelocityDissipation.image_Ici_of_tendsto (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop) :
    αStar '' Set.Ici 0 = Set.Ici 0 := by
  refine Set.Subset.antisymm (fun _ ⟨V, hV, hEq⟩ ↦ hEq ▸ hα.nonneg hV) ?_
  simpa [hα.2.1] using intermediate_value_Ici hα.2.2.1 hcoerc

/-- Left-inverse identity `inverseMobility αStar (αStar V) = V` for `V ≥ 0`. -/
theorem IsVelocityDissipation.inverseMobility_αStar (hα : IsVelocityDissipation Gc αStar) {V : ℝ}
    (hV : 0 ≤ V) : inverseMobility αStar (αStar V) = V := by
  rw [inverseMobility_of_nonneg αStar (hα.nonneg hV)]; exact hα.2.2.2.injOn.leftInvOn_invFunOn hV

/-- Under `IsVelocityDissipation Gc αStar`, `inverseMobility αStar 0 = 0`. -/
theorem IsVelocityDissipation.inverseMobility_zero (hα : IsVelocityDissipation Gc αStar) :
    inverseMobility αStar 0 = 0 := by
  have h := hα.inverseMobility_αStar (le_rfl : (0 : ℝ) ≤ 0); rwa [hα.2.1] at h

/-- Under `IsVelocityDissipation Gc αStar`, `inverseMobility αStar s = 0` for all `s ≤ 0`. -/
theorem IsVelocityDissipation.inverseMobility_of_nonpos (hα : IsVelocityDissipation Gc αStar)
    {s : ℝ} (hs : s ≤ 0) : inverseMobility αStar s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact inverseMobility_of_neg αStar hlt
  · exact hα.inverseMobility_zero

/-- Under `IsVelocityDissipation Gc αStar`, `inverseMobility αStar s` coincides for all `s : ℝ`
with `Function.invFunOn αStar (Set.Ici 0) (posPart s)`. -/
theorem IsVelocityDissipation.inverseMobility_eq_posPart_comp (hα : IsVelocityDissipation Gc αStar)
    (s : ℝ) : inverseMobility αStar s = Function.invFunOn αStar (Set.Ici 0) (posPart s) := by
  rcases lt_or_ge s 0 with hlt | hge
  · rw [inverseMobility_of_neg αStar hlt, posPart_eq_zero hlt.le,
      ← inverseMobility_of_nonneg αStar le_rfl, hα.inverseMobility_zero]
  · rw [inverseMobility_of_nonneg αStar hge, posPart_eq_self hge]

private lemma IsVelocityDissipation.inverseMobility_posPart (hα : IsVelocityDissipation Gc αStar)
    (s : ℝ) : inverseMobility αStar (posPart s) = inverseMobility αStar s := by
  rw [hα.inverseMobility_eq_posPart_comp (posPart s), hα.inverseMobility_eq_posPart_comp s,
    posPart_eq_self (posPart_nonneg s)]

private lemma IsVelocityDissipation.αStar_inverseMobility_of_posPart_mem_image
    (hα : IsVelocityDissipation Gc αStar) {s : ℝ} (hs : posPart s ∈ αStar '' Set.Ici 0) :
    0 ≤ inverseMobility αStar s ∧ αStar (inverseMobility αStar s) = posPart s := by
  rcases hs with ⟨V, hV, hVs⟩
  rw [hα.inverseMobility_eq_posPart_comp s, ← hVs, hα.2.2.2.injOn.leftInvOn_invFunOn hV]
  exact ⟨hV, rfl⟩

/-- Under `IsVelocityDissipation Gc αStar` and `αStar V → +∞`, `inverseMobility αStar` is
everywhere nonnegative on `ℝ`. -/
theorem IsVelocityDissipation.inverseMobility_nonneg (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop) (s : ℝ) :
    0 ≤ inverseMobility αStar s := by
  exact (hα.αStar_inverseMobility_of_posPart_mem_image
    ((hα.image_Ici_of_tendsto hcoerc).symm ▸ posPart_nonneg s)).1

/-- Under `IsVelocityDissipation Gc αStar` and `αStar V → +∞`,
`αStar (inverseMobility αStar s) = posPart s` holds for every `s : ℝ`. -/
theorem IsVelocityDissipation.αStar_inverseMobility (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop) (s : ℝ) :
    αStar (inverseMobility αStar s) = posPart s := by
  exact (hα.αStar_inverseMobility_of_posPart_mem_image
    ((hα.image_Ici_of_tendsto hcoerc).symm ▸ posPart_nonneg s)).2

/-- Under `IsVelocityDissipation Gc αStar` and `αStar V → +∞`, `inverseMobility αStar` is strictly
increasing on `[0, ∞)`. -/
theorem IsVelocityDissipation.strictMonoOn_inverseMobility (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop) :
    StrictMonoOn (inverseMobility αStar) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  refine (hα.2.2.2.lt_iff_lt (hα.inverseMobility_nonneg hcoerc s₁)
    (hα.inverseMobility_nonneg hcoerc s₂)).mp ?_
  rwa [hα.αStar_inverseMobility hcoerc s₁, hα.αStar_inverseMobility hcoerc s₂,
    posPart_eq_self hs₁, posPart_eq_self hs₂]

/-- Under `IsVelocityDissipation Gc αStar` and `αStar V → +∞`, `inverseMobility αStar` is monotone
on `ℝ`. -/
theorem IsVelocityDissipation.monotone_inverseMobility (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop) :
    Monotone (inverseMobility αStar) := by
  intro s₁ s₂ hle
  refine (hα.2.2.2.le_iff_le (hα.inverseMobility_nonneg hcoerc s₁)
    (hα.inverseMobility_nonneg hcoerc s₂)).mp ?_
  rw [hα.αStar_inverseMobility hcoerc s₁, hα.αStar_inverseMobility hcoerc s₂]
  exact posPart_mono hle

/-- Under `IsVelocityDissipation Gc αStar` and `αStar V → +∞`, `inverseMobility αStar` is
continuous on `ℝ`. -/
theorem IsVelocityDissipation.continuous_inverseMobility (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop) :
    Continuous (inverseMobility αStar) := by
  let αExt : ℝ → ℝ := fun x ↦ if x < 0 then x else αStar x
  have hmono : StrictMono αExt := fun x y hxy ↦ by
    dsimp only [αExt]; split_ifs with hx hy hy
    · exact hxy
    · exact lt_of_lt_of_le hx (hα.nonneg (not_lt.mp hy))
    · exact absurd (lt_trans hxy hy) hx
    · exact hα.2.2.2 (not_lt.mp hx) (not_lt.mp hy) hxy
  have hsurj : Function.Surjective αExt := fun s ↦ by
    rcases lt_or_ge s 0 with hs | hs
    · exact ⟨s, ite_eq_left hs⟩
    · obtain ⟨v, hv, rfl⟩ : s ∈ αStar '' Set.Ici 0 := (hα.image_Ici_of_tendsto hcoerc).symm ▸ hs
      exact ⟨v, ite_eq_right (not_lt.mpr hv)⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective αExt hsurj
  have heq : inverseMobility αStar = fun s ↦ posPart (e.symm s) := by
    ext s
    rcases lt_or_ge s 0 with hs | hs
    · have hsymm : e.symm s = s := by
        have h1 : αExt s = s := ite_eq_left hs
        simpa [e, h1] using hmono.orderIsoOfSurjective_symm_apply_self αExt hsurj s
      rw [inverseMobility_of_neg αStar hs, hsymm, posPart_eq_zero hs.le]
    · let v := inverseMobility αStar s
      have hv0 : 0 ≤ v := hα.inverseMobility_nonneg hcoerc s
      have hv_eq : αExt v = s := by
        dsimp only [αExt]
        rw [ite_eq_right (not_lt.mpr hv0), hα.αStar_inverseMobility hcoerc s, posPart_eq_self hs]
      have hsymm : e.symm s = v := by
        simpa [e, hv_eq] using hmono.orderIsoOfSurjective_symm_apply_self αExt hsurj v
      rw [hsymm, posPart_eq_self hv0]
  rw [heq]
  exact continuous_posPart.comp e.symm.continuous

end ConstitutiveProperties

/-! ### 2. Velocity-Dependent Griffith Complementarity and Bounded-`α^*` Counterexample -/

/-- Velocity-dependent Griffith complementarity state `(G, V)` for fracture energy
`G_c^*(V) = G_c + α^*(V)`: `V ≥ 0`, `G ≤ G_c^*(V)`, and `V * (G_c^*(V) - G) = 0`. -/
def IsVelocityGriffithState (Gc : ℝ) (αStar : ℝ → ℝ) (G V : ℝ) : Prop :=
  0 ≤ V ∧ G ≤ velocityFractureEnergy Gc αStar V ∧
    V * (velocityFractureEnergy Gc αStar V - G) = 0

/-- Unfolding identity for `IsVelocityGriffithState`. -/
theorem isVelocityGriffithState_def (Gc : ℝ) (αStar : ℝ → ℝ) (G V : ℝ) :
    IsVelocityGriffithState Gc αStar G V =
      (0 ≤ V ∧ G ≤ velocityFractureEnergy Gc αStar V ∧
        V * (velocityFractureEnergy Gc αStar V - G) = 0) := by rfl

@[simp, grind =] theorem isVelocityGriffithState_iff {Gc : ℝ} {αStar : ℝ → ℝ} {G V : ℝ} :
    IsVelocityGriffithState Gc αStar G V ↔
      0 ≤ V ∧ G ≤ velocityFractureEnergy Gc αStar V ∧
        V * (velocityFractureEnergy Gc αStar V - G) = 0 := by rfl

/-- Unconditional positive-part reformulation: under `IsVelocityDissipation Gc αStar`,
`IsVelocityGriffithState Gc αStar G V` holds if and only if `0 ≤ V` and
`αStar V = posPart (G - Gc)`. -/
theorem isVelocityGriffithState_iff_eq_posPart {Gc : ℝ} {αStar : ℝ → ℝ}
    (hα : IsVelocityDissipation Gc αStar) {G V : ℝ} :
    IsVelocityGriffithState Gc αStar G V ↔ 0 ≤ V ∧ αStar V = posPart (G - Gc) := by
  have hsub : G - Gc = αStar V - (velocityFractureEnergy Gc αStar V - G) := by
    rw [velocityFractureEnergy_def]; ring
  rw [isVelocityGriffithState_iff, hsub, eq_posPart_sub_iff]
  constructor
  · rintro ⟨hV, hle, hmul⟩
    refine ⟨hV, hα.nonneg hV, sub_nonneg.mpr hle, ?_⟩
    rcases mul_eq_zero.mp hmul with hV0 | h0
    · exact mul_eq_zero_of_left ((hα.eq_zero_iff hV).mpr hV0) _
    · exact mul_eq_zero_of_right _ h0
  · rintro ⟨hV, _, hsub_nonneg, hmul⟩
    refine ⟨hV, sub_nonneg.mp hsub_nonneg, ?_⟩
    rcases mul_eq_zero.mp hmul with hα0 | h0
    · exact mul_eq_zero_of_left ((hα.eq_zero_iff hV).mp hα0) _
    · exact mul_eq_zero_of_right _ h0

/-- Dissipation rate identity `(G - Gc) * V = αStar V * V` for any velocity-dependent Griffith
state `(G, V)`. -/
theorem sub_mul_eq_αStar_mul_of_isVelocityGriffithState {Gc : ℝ} {αStar : ℝ → ℝ} {G V : ℝ}
    (h : IsVelocityGriffithState Gc αStar G V) : (G - Gc) * V = αStar V * V := by
  have hmul := h.2.2; rw [velocityFractureEnergy_def] at hmul; linear_combination -hmul

/-- Dissipation rate identity `(G - Gc) * V = αStar V * V` derived from `0 ≤ V` and
`αStar V = posPart (G - Gc)` under `IsVelocityDissipation Gc αStar`. -/
theorem mul_eq_αStar_mul_of_eq_posPart {Gc : ℝ} {αStar : ℝ → ℝ}
    (hα : IsVelocityDissipation Gc αStar) {G V : ℝ} (hV : 0 ≤ V)
    (heq : αStar V = posPart (G - Gc)) : (G - Gc) * V = αStar V * V :=
  sub_mul_eq_αStar_mul_of_isVelocityGriffithState
    ((isVelocityGriffithState_iff_eq_posPart hα).mpr ⟨hV, heq⟩)

/-- Pointwise inverse-mobility reformulation whenever `posPart (G - Gc)` belongs to
`αStar '' Set.Ici 0`. -/
theorem isVelocityGriffithState_iff_eq_inverseMobility_of_mem_image {Gc : ℝ} {αStar : ℝ → ℝ}
    (hα : IsVelocityDissipation Gc αStar) {G V : ℝ}
    (hrange : posPart (G - Gc) ∈ αStar '' Set.Ici 0) :
    IsVelocityGriffithState Gc αStar G V ↔ V = inverseMobility αStar (G - Gc) := by
  rw [isVelocityGriffithState_iff_eq_posPart hα]
  refine ⟨fun ⟨hV, heq⟩ ↦ ?_, fun hEq ↦ hEq ▸ hα.αStar_inverseMobility_of_posPart_mem_image hrange⟩
  rw [hα.inverseMobility_eq_posPart_comp (G - Gc), ← heq]
  exact (hα.2.2.2.injOn.leftInvOn_invFunOn hV).symm

/-- Global inverse-mobility reformulation under `IsVelocityDissipation Gc αStar` and coercivity
`αStar V → +∞` as `V → +∞`. -/
theorem isVelocityGriffithState_iff_eq_inverseMobility {Gc : ℝ} {αStar : ℝ → ℝ}
    (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop) {G V : ℝ} :
    IsVelocityGriffithState Gc αStar G V ↔ V = inverseMobility αStar (G - Gc) :=
  isVelocityGriffithState_iff_eq_inverseMobility_of_mem_image hα
    ((hα.image_Ici_of_tendsto hcoerc).symm ▸ posPart_nonneg (G - Gc))

/-- Smooth bounded velocity-dissipation benchmark `α^*(V) := V / (1 + V)` on `[0, ∞)`. -/
noncomputable def boundedVelocityDissipation (V : ℝ) : ℝ := V / (1 + V)

/-- Unfolding identity for `boundedVelocityDissipation`. -/
theorem boundedVelocityDissipation_def (V : ℝ) :
    boundedVelocityDissipation V = V / (1 + V) := by rfl

@[simp, grind =] theorem boundedVelocityDissipation_zero : boundedVelocityDissipation 0 = 0 := by
  simp [boundedVelocityDissipation]

private lemma boundedVelocityDissipation_lt_one {V : ℝ} (hV : 0 ≤ V) :
    boundedVelocityDissipation V < 1 := by
  rw [boundedVelocityDissipation_def, div_lt_one (by linarith)]; linarith

private lemma hasDerivAt_boundedVelocityDissipation {V : ℝ} (hV : -1 < V) :
    HasDerivAt boundedVelocityDissipation (1 / (1 + V) ^ 2) V := by
  rw [show boundedVelocityDissipation = fun x ↦ x / (1 + x) from rfl]
  exact ((hasDerivAt_id' V).div ((hasDerivAt_id' V).const_add 1) (by linarith)).congr_deriv
    (by ring)

/-- `boundedVelocityDissipation` satisfies `IsVelocityDissipation 1 boundedVelocityDissipation`. -/
theorem isVelocityDissipation_boundedVelocityDissipation :
    IsVelocityDissipation 1 boundedVelocityDissipation := by
  refine ⟨zero_lt_one, boundedVelocityDissipation_zero,
    continuousOn_id.div (continuousOn_const.add continuousOn_id) fun _ hV ↦
      by linarith [Set.mem_Ici.mp hV], fun V₁ hV₁ V₂ hV₂ hlt ↦ ?_⟩
  rw [boundedVelocityDissipation_def, boundedVelocityDissipation_def,
    div_lt_div_iff₀ (by linarith [Set.mem_Ici.mp hV₁]) (by linarith [Set.mem_Ici.mp hV₂])]
  linarith

/-- `boundedVelocityDissipation` is `C^1` on `[0, ∞)`. -/
theorem contDiffOn_boundedVelocityDissipation :
    ContDiffOn ℝ 1 boundedVelocityDissipation (Set.Ici 0) := by
  exact contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun _ hV ↦
    by linarith [Set.mem_Ici.mp hV]

/-- On `[0, ∞)`, `derivWithin boundedVelocityDissipation (Set.Ici 0) V` is strictly positive. -/
theorem derivWithin_boundedVelocityDissipation_pos :
    ∀ V ∈ Set.Ici (0 : ℝ), 0 < derivWithin boundedVelocityDissipation (Set.Ici 0) V := by
  intro V hV
  have hd : HasDerivWithinAt boundedVelocityDissipation (1 / (1 + V) ^ 2) (Set.Ici 0) V :=
    (hasDerivAt_boundedVelocityDissipation (by linarith [Set.mem_Ici.mp hV])).hasDerivWithinAt
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 V hV)]
  have hpos : 0 < 1 + V := by linarith [Set.mem_Ici.mp hV]
  positivity

/-- The value `1` does not lie in `boundedVelocityDissipation '' Set.Ici 0`. -/
theorem one_notMem_image_boundedVelocityDissipation :
    (1 : ℝ) ∉ boundedVelocityDissipation '' Set.Ici 0 := by
  rintro ⟨_, hV, hEq⟩; linarith [boundedVelocityDissipation_lt_one hV]

/-- For `Gc = 1`, `αStar = boundedVelocityDissipation`, and `G = 2`, no velocity `V : ℝ` satisfies
`IsVelocityGriffithState 1 boundedVelocityDissipation 2 V`. -/
theorem not_exists_isVelocityGriffithState_boundedVelocityDissipation :
    ¬ ∃ V : ℝ, IsVelocityGriffithState 1 boundedVelocityDissipation 2 V := by
  rintro ⟨V, hstate⟩
  obtain ⟨hV, heq⟩ :=
    (isVelocityGriffithState_iff_eq_posPart isVelocityDissipation_boundedVelocityDissipation).mp
      hstate
  exact one_notMem_image_boundedVelocityDissipation
    ⟨V, hV, heq.trans (by norm_num [posPart_eq_self])⟩

/-- For `Gc = 1`, `αStar = boundedVelocityDissipation`, and `G = 2`, no nonnegative response
function `β : ℝ → ℝ` makes `IsVelocityGriffithState 1 boundedVelocityDissipation 2 V` equivalent to
`V = β (2 - 1)` for all `V : ℝ`. -/
theorem not_exists_nonneg_response_equiv_boundedVelocityDissipation :
    ¬ ∃ β : ℝ → ℝ, (∀ s : ℝ, 0 ≤ β s) ∧
      ∀ V : ℝ, IsVelocityGriffithState 1 boundedVelocityDissipation 2 V ↔ V = β (2 - 1) := by
  rintro ⟨β, -, hβ⟩
  exact not_exists_isVelocityGriffithState_boundedVelocityDissipation
    ⟨β (2 - 1), (hβ (β (2 - 1))).mpr rfl⟩

/-! ### 3. Crack-Tip ODE Initial Value Problem and Cauchy–Lipschitz Local Well-Posedness -/

/-- Solution `L : ℝ → ℝ` on `[t₀, t₁]` of `L'(t) = β^*(G(L(t), t) - G_c)`, `L(t₀) = ℓ₀`. -/
def IsVelocityGriffithODESol (Gc : ℝ) (αStar : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (t₀ t₁ ℓ₀ : ℝ) (L : ℝ → ℝ) : Prop :=
  L t₀ = ℓ₀ ∧ ContinuousOn L (Set.Icc t₀ t₁) ∧
    ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt L (inverseMobility αStar (G (L t) t - Gc)) (Set.Icc t₀ t₁) t

/-- Unfolding identity for `IsVelocityGriffithODESol`. -/
theorem isVelocityGriffithODESol_def (Gc : ℝ) (αStar : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (t₀ t₁ ℓ₀ : ℝ) (L : ℝ → ℝ) :
    IsVelocityGriffithODESol Gc αStar G t₀ t₁ ℓ₀ L =
      (L t₀ = ℓ₀ ∧ ContinuousOn L (Set.Icc t₀ t₁) ∧
        ∀ t ∈ Set.Icc t₀ t₁,
          HasDerivWithinAt L (inverseMobility αStar (G (L t) t - Gc)) (Set.Icc t₀ t₁) t) := by rfl

@[simp, grind =] theorem isVelocityGriffithODESol_iff {Gc : ℝ} {αStar : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {t₀ t₁ ℓ₀ : ℝ} {L : ℝ → ℝ} :
    IsVelocityGriffithODESol Gc αStar G t₀ t₁ ℓ₀ L ↔
      L t₀ = ℓ₀ ∧ ContinuousOn L (Set.Icc t₀ t₁) ∧
        ∀ t ∈ Set.Icc t₀ t₁,
          HasDerivWithinAt L (inverseMobility αStar (G (L t) t - Gc)) (Set.Icc t₀ t₁) t := by rfl

section ODESolAPI

variable {Gc : ℝ} {αStar : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {t₀ t₁ ℓ₀ : ℝ} {L : ℝ → ℝ}

/-- For `t₀ < t₁`, `derivWithin L (Set.Icc t₀ t₁) t = inverseMobility αStar (G (L t) t - Gc)`. -/
theorem IsVelocityGriffithODESol.derivWithin_eq
    (hL : IsVelocityGriffithODESol Gc αStar G t₀ t₁ ℓ₀ L) (ht₀₁ : t₀ < t₁)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    derivWithin L (Set.Icc t₀ t₁) t = inverseMobility αStar (G (L t) t - Gc) := by
  exact (hL.2.2 t ht).derivWithin ((uniqueDiffOn_Icc ht₀₁).uniqueDiffWithinAt ht)

/-- Restriction of a crack-tip ODE solution on `[t₀, t₁]` to `[t₀, t₂]` for `t₂ ≤ t₁`. -/
theorem IsVelocityGriffithODESol.restrict {t₂ : ℝ}
    (hL : IsVelocityGriffithODESol Gc αStar G t₀ t₁ ℓ₀ L) (ht₂ : t₂ ≤ t₁) :
    IsVelocityGriffithODESol Gc αStar G t₀ t₂ ℓ₀ L := by
  have hsub : Set.Icc t₀ t₂ ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc_right ht₂
  exact ⟨hL.1, hL.2.1.mono hsub, fun t ht ↦ (hL.2.2 t (hsub ht)).mono hsub⟩

/-- Equivalence on `[t₀, t₁]` (`t₀ < t₁`) between `IsVelocityGriffithODESol` and differentiability
with initial value `ℓ₀` satisfying pointwise `IsVelocityGriffithState` under
`IsVelocityDissipation Gc αStar` and coercivity `αStar V → +∞`. -/
theorem isVelocityGriffithODESol_iff_forall_isVelocityGriffithState
    (ht₀₁ : t₀ < t₁) (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop) :
    IsVelocityGriffithODESol Gc αStar G t₀ t₁ ℓ₀ L ↔
      L t₀ = ℓ₀ ∧ DifferentiableOn ℝ L (Set.Icc t₀ t₁) ∧
        ∀ t ∈ Set.Icc t₀ t₁,
          IsVelocityGriffithState Gc αStar (G (L t) t) (derivWithin L (Set.Icc t₀ t₁) t) := by
  exact ⟨fun hL ↦ ⟨hL.1, fun t ht ↦ (hL.2.2 t ht).differentiableWithinAt, fun _ ht ↦
    (isVelocityGriffithState_iff_eq_inverseMobility hα hcoerc).mpr (hL.derivWithin_eq ht₀₁ ht)⟩,
  fun ⟨hinit, hdiff, hstate⟩ ↦ ⟨hinit, hdiff.continuousOn, fun t ht ↦
    ((isVelocityGriffithState_iff_eq_inverseMobility hα hcoerc).mp (hstate t ht)) ▸
      (hdiff t ht).hasDerivWithinAt⟩⟩

/-- Pointwise velocity-dependent Griffith state along any solution of the crack-tip ODE on
`[t₀, t₁]` (`t₀ < t₁`) under `IsVelocityDissipation Gc αStar` and `αStar V → +∞`. -/
theorem IsVelocityGriffithODESol.isVelocityGriffithState
    (hL : IsVelocityGriffithODESol Gc αStar G t₀ t₁ ℓ₀ L) (ht₀₁ : t₀ < t₁)
    (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    IsVelocityGriffithState Gc αStar (G (L t) t) (derivWithin L (Set.Icc t₀ t₁) t) :=
  ((isVelocityGriffithODESol_iff_forall_isVelocityGriffithState ht₀₁ hα hcoerc).mp hL).2.2 t ht

/-- Under `IsVelocityDissipation Gc αStar` and `αStar V → +∞`, any solution `L` of the crack-tip
ODE on `[t₀, t₁]` is monotone nondecreasing on `[t₀, t₁]`. -/
theorem IsVelocityGriffithODESol.monotoneOn
    (hL : IsVelocityGriffithODESol Gc αStar G t₀ t₁ ℓ₀ L)
    (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop) :
    MonotoneOn L (Set.Icc t₀ t₁) := by
  exact monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t ↦ inverseMobility αStar (G (L t) t - Gc)) (convex_Icc t₀ t₁) hL.2.1
    (fun t ht ↦ (hL.2.2 t (interior_subset ht)).mono interior_subset)
    (fun t _ ↦ hα.inverseMobility_nonneg hcoerc (G (L t) t - Gc))

end ODESolAPI

/-- Under `IsVelocityDissipation Gc αStar`, `αStar V → +∞`, `ContDiffOn ℝ 1 αStar (Set.Ici 0)`, and
`derivWithin αStar (Set.Ici 0) V > 0` for all `V ≥ 0`, `inverseMobility αStar` is Lipschitz on
every upper-bounded half-line `Set.Iic S` (`S ≥ 0`). -/
theorem lipschitzOnWith_inverseMobility_Iic {Gc : ℝ} {αStar : ℝ → ℝ}
    (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop)
    (hsmooth : ContDiffOn ℝ 1 αStar (Set.Ici 0))
    (hderiv : ∀ V ∈ Set.Ici 0, 0 < derivWithin αStar (Set.Ici 0) V)
    {S : ℝ} (hS : 0 ≤ S) :
    ∃ K : ℝ≥0, LipschitzOnWith K (inverseMobility αStar) (Set.Iic S) := by
  let VS := inverseMobility αStar S
  have hVS : 0 ≤ VS := hα.inverseMobility_nonneg hcoerc S
  let D := Set.Icc (0 : ℝ) VS
  have hD_sub : D ⊆ Set.Ici 0 := fun _ hx ↦ hx.1
  have hg_cont : ContinuousOn (derivWithin αStar (Set.Ici 0)) D :=
    (hsmooth.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono hD_sub
  obtain ⟨v₀, hv₀D, hv₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr hVS⟩ hg_cont
  let m := derivWithin αStar (Set.Ici 0) v₀
  have hm : 0 < m := hderiv v₀ (hD_sub hv₀D)
  have hdiff_Ici : DifferentiableOn ℝ αStar (Set.Ici 0) := hsmooth.differentiableOn one_ne_zero
  have hdiff_int : DifferentiableOn ℝ αStar (interior D) := fun x hx ↦ by
    rw [interior_Icc] at hx
    exact ((hdiff_Ici x hx.1.le).differentiableAt (Ici_mem_nhds hx.1)).differentiableWithinAt
  have hle_deriv : ∀ x ∈ interior D, m ≤ deriv αStar x := fun x hx ↦ by
    rw [interior_Icc] at hx; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx.1)]
    exact hv₀_min ⟨hx.1.le, hx.2.le⟩
  have hmvt := (convex_Icc 0 VS).mul_sub_le_image_sub_of_le_deriv (hα.2.2.1.mono hD_sub)
    hdiff_int hle_deriv
  let K : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hm.le⟩
  have hstep : ∀ u₁ ∈ Set.Icc 0 S, ∀ u₂ ∈ Set.Icc 0 S, u₁ ≤ u₂ →
      dist (inverseMobility αStar u₁) (inverseMobility αStar u₂) ≤ K * dist u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ hu
    let v₁ := inverseMobility αStar u₁; let v₂ := inverseMobility αStar u₂
    have hv₁0 : 0 ≤ v₁ := hα.inverseMobility_nonneg hcoerc u₁
    have hv₁₂ : v₁ ≤ v₂ := hα.monotone_inverseMobility hcoerc hu
    have hv₂S : v₂ ≤ VS := hα.monotone_inverseMobility hcoerc hu₂.2
    have hα₁ : αStar v₁ = u₁ := by
      rw [hα.αStar_inverseMobility hcoerc u₁, posPart_eq_self hu₁.1]
    have hα₂ : αStar v₂ = u₂ := by
      rw [hα.αStar_inverseMobility hcoerc u₂, posPart_eq_self hu₂.1]
    have hineq : m * (v₂ - v₁) ≤ u₂ - u₁ := by
      simpa [hα₁, hα₂] using hmvt v₁ ⟨hv₁0, hv₁₂.trans hv₂S⟩ v₂ ⟨hv₁0.trans hv₁₂, hv₂S⟩ hv₁₂
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm v₁ v₂, abs_of_nonneg (sub_nonneg.mpr hv₁₂),
      abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (le_div_iff₀' hm).mpr hineq |>.trans_eq (inv_mul_eq_div m (u₂ - u₁)).symm
  have hmaps : ∀ s ∈ Set.Iic S, posPart s ∈ Set.Icc 0 S := fun s hs ↦
    ⟨posPart_nonneg s, by rw [posPart_def]; exact max_le hs hS⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  rw [← hα.inverseMobility_posPart s₁, ← hα.inverseMobility_posPart s₂]
  have hp : dist (posPart s₁) (posPart s₂) ≤ dist s₁ s₂ := by
    simpa using lipschitzWith_posPart.dist_le_mul s₁ s₂
  refine (?_ : _ ≤ K * dist (posPart s₁) (posPart s₂)).trans (mul_le_mul_of_nonneg_left hp K.2)
  rcases le_total (posPart s₁) (posPart s₂) with hle | hle
  · exact hstep _ (hmaps s₁ hs₁) _ (hmaps s₂ hs₂) hle
  · rw [dist_comm (inverseMobility αStar (posPart s₁)), dist_comm (posPart s₁)]
    exact hstep _ (hmaps s₂ hs₂) _ (hmaps s₁ hs₁) hle

/-- If `IsVelocityDissipation Gc αStar` holds with `αStar V → +∞`,
`ContDiffOn ℝ 1 αStar (Set.Ici 0)`, and `derivWithin αStar (Set.Ici 0) V > 0` for all `V ≥ 0`,
then `inverseMobility αStar` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitz_inverseMobility {Gc : ℝ} {αStar : ℝ → ℝ}
    (hα : IsVelocityDissipation Gc αStar)
    (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop)
    (hsmooth : ContDiffOn ℝ 1 αStar (Set.Ici 0))
    (hderiv : ∀ V ∈ Set.Ici 0, 0 < derivWithin αStar (Set.Ici 0) V) :
    LocallyLipschitz (inverseMobility αStar) := fun x ↦ by
  let S := max (x + 1) 0
  have hxS : x < S := lt_of_lt_of_le (lt_add_one x) (le_max_left _ _)
  obtain ⟨K, hK⟩ := lipschitzOnWith_inverseMobility_Iic hα hcoerc hsmooth hderiv (le_max_right _ _)
  exact ⟨K, Set.Iic S, Iic_mem_nhds hxS, hK⟩

private lemma hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {y a b t : ℝ}
    (h : HasDerivWithinAt f y (Set.Icc a b) t) (ht : t ∈ Set.Ico a b) :
    HasDerivWithinAt f y (Set.Ici t) t :=
  h.mono_of_mem_nhdsWithin <| Filter.mem_of_superset
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht.2)))
    fun _ hs ↦ ⟨ht.1.trans hs.1, hs.2⟩

/-- **Cauchy–Lipschitz local existence and uniqueness for the crack-tip ODE**: if `G(ℓ, t)` is
continuous on `[ℓ₀ - r, ℓ₀ + r] × [t₀, t₀ + T]` (`r > 0`, `T > 0`), uniformly Lipschitz in `ℓ` on
`[ℓ₀ - r, ℓ₀ + r]` for `t ∈ [t₀, t₀ + T]`, and `inverseMobility αStar` is locally Lipschitz on `ℝ`,
then there exist `δ ∈ (0, T]` and a solution `L` of
`IsVelocityGriffithODESol Gc αStar G t₀ (t₀ + δ) ℓ₀` remaining inside `[ℓ₀ - r, ℓ₀ + r]` on
`[t₀, t₀ + δ]` such that any solution `L₂` on `[t₀, t₀ + δ]` agrees with `L` on `[t₀, t₀ + δ]`. -/
theorem exists_local_unique_isVelocityGriffithODESol
    {Gc : ℝ} {αStar : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {t₀ ℓ₀ r T : ℝ} {KG : ℝ≥0}
    (hr : 0 < r) (hT : 0 < T)
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
      (Set.Icc (ℓ₀ - r) (ℓ₀ + r) ×ˢ Set.Icc t₀ (t₀ + T)))
    (hG_lip : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      LipschitzOnWith KG (fun ℓ ↦ G ℓ t) (Set.Icc (ℓ₀ - r) (ℓ₀ + r)))
    (hβ_lip : LocallyLipschitz (inverseMobility αStar)) :
    ∃ δ ∈ Set.Ioc 0 T, ∃ L : ℝ → ℝ,
      IsVelocityGriffithODESol Gc αStar G t₀ (t₀ + δ) ℓ₀ L ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + δ), L t ∈ Set.Icc (ℓ₀ - r) (ℓ₀ + r)) ∧
      ∀ L₂ : ℝ → ℝ, IsVelocityGriffithODESol Gc αStar G t₀ (t₀ + δ) ℓ₀ L₂ →
        Set.EqOn L₂ L (Set.Icc t₀ (t₀ + δ)) := by
  let Q := Set.Icc (ℓ₀ - r) (ℓ₀ + r) ×ˢ Set.Icc t₀ (t₀ + T)
  have hQ_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let φ : ℝ × ℝ → ℝ := fun p ↦ G p.1 p.2 - Gc
  have hφ_cont : ContinuousOn φ Q := hG_cont.sub continuousOn_const
  obtain ⟨Kβ, hKβ⟩ := hβ_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hQ_compact.image_of_continuousOn hφ_cont)
  let f : ℝ → ℝ → ℝ := fun t ℓ ↦ inverseMobility αStar (G ℓ t - Gc)
  have hf_lip : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      LipschitzOnWith (Kβ * KG) (f t) (Set.Icc (ℓ₀ - r) (ℓ₀ + r)) := fun t ht ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have h1 := hKβ.dist_le_mul (G x t - Gc) ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      (G y t - Gc) ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    rw [dist_sub_right] at h1
    exact h1.trans (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left ((hG_lip t ht).dist_le_mul x hx y hy) Kβ.2)
  let F : ℝ × ℝ → ℝ := fun p ↦ f p.2 p.1
  have hF_cont : ContinuousOn F Q := hβ_lip.continuous.comp_continuousOn hφ_cont
  obtain ⟨C, hC⟩ := hQ_compact.exists_bound_of_continuousOn hF_cont
  let M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hf_norm : ∀ t ∈ Set.Icc t₀ (t₀ + T), ∀ ℓ ∈ Set.Icc (ℓ₀ - r) (ℓ₀ + r), ‖f t ℓ‖ ≤ M :=
    fun t ht ℓ hℓ ↦ (hC (ℓ, t) ⟨hℓ, ht⟩).trans (le_max_left _ _)
  let clamp : ℝ → ℝ := fun ℓ ↦ max (ℓ₀ - r) (min (ℓ₀ + r) ℓ)
  have hclamp_mem : ∀ ℓ : ℝ, clamp ℓ ∈ Set.Icc (ℓ₀ - r) (ℓ₀ + r) := fun ℓ ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ ℓ ∈ Set.Icc (ℓ₀ - r) (ℓ₀ + r), clamp ℓ = ℓ := fun ℓ hℓ ↦ by
    dsimp only [clamp]; rw [min_eq_right hℓ.2, max_eq_right hℓ.1]
  have hclamp_lip : LipschitzWith 1 clamp := by
    simpa [clamp] using
      (LipschitzWith.const (ℓ₀ - r)).max ((LipschitzWith.const (ℓ₀ + r)).min LipschitzWith.id)
  let fClamp : ℝ → ℝ → ℝ := fun t ℓ ↦ f t (clamp ℓ)
  have hfClamp_lip : ∀ t ∈ Set.Icc t₀ (t₀ + T), LipschitzWith (Kβ * KG) (fClamp t) :=
    fun t ht ↦ LipschitzWith.of_dist_le_mul fun x y ↦
      ((hf_lip t ht).dist_le_mul _ (hclamp_mem x) _ (hclamp_mem y)).trans
        (mul_le_mul_of_nonneg_left (by simpa using hclamp_lip.dist_le_mul x y) (Kβ * KG).2)
  have hfClamp_cont : ∀ ℓ : ℝ, ContinuousOn (fun t ↦ fClamp t ℓ) (Set.Icc t₀ (t₀ + T)) :=
    fun ℓ ↦ hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hclamp_mem ℓ, ht⟩
  have hfClamp_norm : ∀ t ∈ Set.Icc t₀ (t₀ + T), ∀ ℓ : ℝ, ‖fClamp t ℓ‖ ≤ M :=
    fun t ht ℓ ↦ hf_norm t ht (clamp ℓ) (hclamp_mem ℓ)
  let δ := min T ((r / 2) / ((M : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min hT (by positivity)
  have hMδ : (M : ℝ) * δ ≤ r / 2 := calc (M : ℝ) * δ
    _ ≤ (M : ℝ) * ((r / 2) / ((M : ℝ) + 1)) := by gcongr; exact min_le_right _ _
    _ = (M : ℝ) / ((M : ℝ) + 1) * (r / 2) := by ring
    _ ≤ 1 * (r / 2) := by
        gcongr; rw [div_le_one (by positivity : (0 : ℝ) < (M : ℝ) + 1)]; linarith
    _ = r / 2 := one_mul _
  have hsub_T : Set.Icc t₀ (t₀ + δ) ⊆ Set.Icc t₀ (t₀ + T) :=
    Set.Icc_subset_Icc_right (by linarith [min_le_left T ((r / 2) / ((M : ℝ) + 1))])
  have hPL : IsPicardLindelof fClamp (tmin := t₀) (tmax := t₀ + δ)
      ⟨t₀, ⟨le_rfl, by linarith⟩⟩ ℓ₀ ⟨r / 2, by positivity⟩ 0 M (Kβ * KG) :=
    ⟨fun t ht ↦ (hfClamp_lip t (hsub_T ht)).lipschitzOnWith,
      fun ℓ _ ↦ (hfClamp_cont ℓ).mono hsub_T, fun t ht ℓ _ ↦ hfClamp_norm t (hsub_T ht) ℓ, by
        change (M : ℝ) * max (t₀ + δ - t₀) (t₀ - t₀) ≤ r / 2 - 0
        rwa [add_sub_cancel_left, sub_self, max_eq_left hδ_pos.le, sub_zero]⟩
  obtain ⟨L, hL_init, hL_derivClamp⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hL_half : ∀ t ∈ Set.Icc t₀ (t₀ + δ), |L t - ℓ₀| ≤ r / 2 := fun t ht ↦ by
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := L) (f' := fun τ ↦ fClamp τ (L τ)) (s := Set.Icc t₀ (t₀ + δ)) (C := (M : ℝ))
      hL_derivClamp (fun τ hτ ↦ hfClamp_norm τ (hsub_T hτ) (L τ))
      (convex_Icc t₀ (t₀ + δ)) ⟨le_rfl, by linarith⟩ ht
    rw [hL_init, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left (by linarith [ht.2]) M.2).trans hMδ)
  have hL_mem : ∀ t ∈ Set.Icc t₀ (t₀ + δ), L t ∈ Set.Icc (ℓ₀ - r) (ℓ₀ + r) := fun t ht ↦ by
    have h := abs_le.mp (hL_half t ht); exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hL_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + δ),
      HasDerivWithinAt L (f t (L t)) (Set.Icc t₀ (t₀ + δ)) t := fun t ht ↦ by
    have hcl : fClamp t (L t) = f t (L t) := by
      dsimp only [fClamp]; rw [hclamp_eq (L t) (hL_mem t ht)]
    exact hcl ▸ hL_derivClamp t ht
  have hL_sol : IsVelocityGriffithODESol Gc αStar G t₀ (t₀ + δ) ℓ₀ L :=
    ⟨hL_init, HasDerivWithinAt.continuousOn hL_deriv, hL_deriv⟩
  refine ⟨δ, ⟨hδ_pos, min_le_left _ _⟩, L, hL_sol, hL_mem, fun L₂ hL₂ ↦ ?_⟩
  have huniq_upto : ∀ tStar ∈ Set.Icc t₀ (t₀ + δ),
      (∀ t ∈ Set.Ico t₀ tStar, L₂ t ∈ Set.Icc (ℓ₀ - r) (ℓ₀ + r)) →
      Set.EqOn L₂ L (Set.Icc t₀ tStar) := fun tStar htStar hL₂_mem ↦ by
    have hsubStar : Set.Icc t₀ tStar ⊆ Set.Icc t₀ (t₀ + δ) := Set.Icc_subset_Icc_right htStar.2
    exact ODE_solution_unique_of_mem_Icc_right
      (v := f) (s := fun _ ↦ Set.Icc (ℓ₀ - r) (ℓ₀ + r)) (K := Kβ * KG)
      (fun t ht ↦ hf_lip t (hsub_T (hsubStar ⟨ht.1, ht.2.le⟩)))
      (hL₂.2.1.mono hsubStar)
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc
        ((hL₂.2.2 t (hsubStar ⟨ht.1, ht.2.le⟩)).mono hsubStar) ht)
      hL₂_mem (hL_sol.2.1.mono hsubStar)
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc
        ((hL_sol.2.2 t (hsubStar ⟨ht.1, ht.2.le⟩)).mono hsubStar) ht)
      (fun t ht ↦ hL_mem t (hsubStar ⟨ht.1, ht.2.le⟩))
      (hL₂.1.trans hL_sol.1.symm)
  let Cset := Set.Icc t₀ (t₀ + δ) ∩ (fun t ↦ |L₂ t - ℓ₀|) ⁻¹' Set.Ici r
  by_cases hC_ne : Cset.Nonempty
  · exfalso
    have hC_closed : IsClosed Cset :=
      ((hL₂.2.1.sub continuousOn_const).abs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hC_bdd : BddBelow Cset := ⟨t₀, fun _ ht ↦ ht.1.1⟩
    have htStar : sInf Cset ∈ Cset := hC_closed.csInf_mem hC_ne hC_bdd
    have hbefore : ∀ t ∈ Set.Ico t₀ (sInf Cset), L₂ t ∈ Set.Icc (ℓ₀ - r) (ℓ₀ + r) := fun t ht ↦ by
      have hnot : t ∉ Cset := fun hmem ↦ not_le_of_gt ht.2 (csInf_le hC_bdd hmem)
      have habs := abs_lt.mp <|
        lt_of_not_ge fun hge ↦ hnot ⟨⟨ht.1, ht.2.le.trans htStar.1.2⟩, hge⟩
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have heqStar : L₂ (sInf Cset) = L (sInf Cset) :=
      huniq_upto (sInf Cset) htStar.1 hbefore ⟨htStar.1.1, le_rfl⟩
    have hge : r ≤ |L₂ (sInf Cset) - ℓ₀| := htStar.2
    rw [heqStar] at hge; linarith [hL_half (sInf Cset) htStar.1]
  · refine huniq_upto (t₀ + δ) ⟨by linarith, le_rfl⟩ fun t ht ↦ ?_
    have habs := abs_lt.mp <| lt_of_not_ge fun hge ↦ hC_ne ⟨t, ⟨ht.1, ht.2.le⟩, hge⟩
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Cauchy–Lipschitz local existence, uniqueness, and pointwise Griffith satisfaction when `αStar`
satisfies `IsVelocityDissipation Gc αStar`, `αStar V → +∞`, `ContDiffOn ℝ 1 αStar (Set.Ici 0)`, and
`derivWithin αStar (Set.Ici 0) V > 0` on `[0, ∞)`. -/
theorem exists_local_unique_isVelocityGriffithODESol_of_contDiffOn
    {Gc : ℝ} {αStar : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {t₀ ℓ₀ r T : ℝ} {KG : ℝ≥0}
    (hα : IsVelocityDissipation Gc αStar) (hcoerc : Filter.Tendsto αStar Filter.atTop Filter.atTop)
    (hsmooth : ContDiffOn ℝ 1 αStar (Set.Ici 0))
    (hderiv : ∀ V ∈ Set.Ici 0, 0 < derivWithin αStar (Set.Ici 0) V) (hr : 0 < r) (hT : 0 < T)
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
      (Set.Icc (ℓ₀ - r) (ℓ₀ + r) ×ˢ Set.Icc t₀ (t₀ + T)))
    (hG_lip : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      LipschitzOnWith KG (fun ℓ ↦ G ℓ t) (Set.Icc (ℓ₀ - r) (ℓ₀ + r))) :
    ∃ δ ∈ Set.Ioc 0 T, ∃ L : ℝ → ℝ,
      IsVelocityGriffithODESol Gc αStar G t₀ (t₀ + δ) ℓ₀ L ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + δ), IsVelocityGriffithState Gc αStar (G (L t) t)
        (derivWithin L (Set.Icc t₀ (t₀ + δ)) t)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + δ), L t ∈ Set.Icc (ℓ₀ - r) (ℓ₀ + r)) ∧
      ∀ L₂ : ℝ → ℝ, IsVelocityGriffithODESol Gc αStar G t₀ (t₀ + δ) ℓ₀ L₂ →
        Set.EqOn L₂ L (Set.Icc t₀ (t₀ + δ)) := by
  obtain ⟨δ, hδ, L, hL, hmem, huniq⟩ := exists_local_unique_isVelocityGriffithODESol hr hT
    hG_cont hG_lip (locallyLipschitz_inverseMobility hα hcoerc hsmooth hderiv)
  exact ⟨δ, hδ, L, hL, fun _ ht ↦ hL.isVelocityGriffithState (by linarith [hδ.1]) hα hcoerc ht,
    hmem, huniq⟩

/-! ### 4. Linear Velocity Law and Tent Energy Release Rate -/

/-- Linear velocity-dependent dissipation `α^*(V) := α * V`. -/
def linearVelocityDissipation (α V : ℝ) : ℝ := α * V

/-- Unfolding identity for `linearVelocityDissipation`. -/
theorem linearVelocityDissipation_def (α V : ℝ) : linearVelocityDissipation α V = α * V := by rfl

@[simp, grind =] theorem linearVelocityDissipation_apply (α V : ℝ) :
    linearVelocityDissipation α V = α * V := by rfl

/-- For `Gc > 0` and `α > 0`, `IsVelocityDissipation Gc (linearVelocityDissipation α)` holds. -/
theorem isVelocityDissipation_linear {Gc α : ℝ} (hGc : 0 < Gc) (hα : 0 < α) :
    IsVelocityDissipation Gc (linearVelocityDissipation α) := by
  exact ⟨hGc, mul_zero α, (continuous_const.mul continuous_id).continuousOn,
    fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt hα⟩

/-- For `α > 0`, `linearVelocityDissipation α V → +∞` as `V → +∞`. -/
theorem tendsto_linearVelocityDissipation_atTop {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (linearVelocityDissipation α) Filter.atTop Filter.atTop := by
  exact Filter.Tendsto.const_mul_atTop hα Filter.tendsto_id

/-- For `α > 0`, `inverseMobility (linearVelocityDissipation α) s = α⁻¹ * posPart s`. -/
theorem inverseMobility_linear {α : ℝ} (hα : 0 < α) (s : ℝ) :
    inverseMobility (linearVelocityDissipation α) s = α⁻¹ * posPart s := by
  have hdiss := isVelocityDissipation_linear zero_lt_one hα
  have hcoerc := tendsto_linearVelocityDissipation_atTop hα
  refine hdiss.2.2.2.injOn (hdiss.inverseMobility_nonneg hcoerc s)
    (mul_nonneg (inv_nonneg.mpr hα.le) (posPart_nonneg s)) ?_
  rw [hdiss.αStar_inverseMobility hcoerc s, linearVelocityDissipation_def,
    ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

/-- For `α > 0`, `inverseMobility (linearVelocityDissipation α)` is globally `‖α⁻¹‖₊`-Lipschitz. -/
theorem lipschitzWith_inverseMobility_linear {α : ℝ} (hα : 0 < α) :
    LipschitzWith ‖α⁻¹‖₊ (inverseMobility (linearVelocityDissipation α)) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  have hp : dist (posPart s₁) (posPart s₂) ≤ dist s₁ s₂ := by
    simpa using lipschitzWith_posPart.dist_le_mul s₁ s₂
  rw [inverseMobility_linear hα s₁, inverseMobility_linear hα s₂, Real.dist_eq, ← mul_sub,
    abs_mul, ← Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)

/-- Equivalence of `IsVelocityGriffithODESol` for `linearVelocityDissipation α` (`α > 0`) with
`L'(t) = α⁻¹ * posPart (G(L(t), t) - Gc)` on `[t₀, t₁]`. -/
theorem isVelocityGriffithODESol_linear_iff {Gc α : ℝ} (hα : 0 < α)
    {G : ℝ → ℝ → ℝ} {t₀ t₁ ℓ₀ : ℝ} {L : ℝ → ℝ} :
    IsVelocityGriffithODESol Gc (linearVelocityDissipation α) G t₀ t₁ ℓ₀ L ↔
      L t₀ = ℓ₀ ∧ ContinuousOn L (Set.Icc t₀ t₁) ∧ ∀ t ∈ Set.Icc t₀ t₁,
        HasDerivWithinAt L (α⁻¹ * posPart (G (L t) t - Gc)) (Set.Icc t₀ t₁) t := by
  simp only [isVelocityGriffithODESol_iff, inverseMobility_linear hα]

/-- Equivalence of `IsVelocityGriffithODESol` for `linearVelocityDissipation α` (`α > 0`) on
`[t₀, t₁]` (`t₀ < t₁`) with `α * L'(t) = posPart (G(L(t), t) - Gc)`. -/
theorem isVelocityGriffithODESol_linear_iff_mul_derivWithin {Gc α : ℝ} (hα : 0 < α)
    {G : ℝ → ℝ → ℝ} {t₀ t₁ ℓ₀ : ℝ} {L : ℝ → ℝ} (ht₀₁ : t₀ < t₁) :
    IsVelocityGriffithODESol Gc (linearVelocityDissipation α) G t₀ t₁ ℓ₀ L ↔
      L t₀ = ℓ₀ ∧ DifferentiableOn ℝ L (Set.Icc t₀ t₁) ∧ ∀ t ∈ Set.Icc t₀ t₁,
        α * derivWithin L (Set.Icc t₀ t₁) t = posPart (G (L t) t - Gc) := by
  rw [isVelocityGriffithODESol_linear_iff hα]
  refine ⟨fun ⟨hinit, _, hderiv⟩ ↦ ⟨hinit, fun _ ht ↦ (hderiv _ ht).differentiableWithinAt,
    fun t ht ↦ ?_⟩, fun ⟨hinit, hdiff, hmul⟩ ↦ ⟨hinit, hdiff.continuousOn, fun t ht ↦ ?_⟩⟩
  · rw [(hderiv t ht).derivWithin ((uniqueDiffOn_Icc ht₀₁).uniqueDiffWithinAt ht),
      ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  · have hval : derivWithin L (Set.Icc t₀ t₁) t = α⁻¹ * posPart (G (L t) t - Gc) := by
      rw [← hmul t ht, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    exact hval ▸ (hdiff t ht).hasDerivWithinAt

/-- Benchmark tent energy release rate `G(ℓ, t) := t * (2 - ||ℓ - 1| - 1|)`. -/
def tentReleaseRate (ℓ t : ℝ) : ℝ := t * (2 - |(|ℓ - 1| - 1)|)

/-- Unfolding identity for `tentReleaseRate`. -/
theorem tentReleaseRate_def (ℓ t : ℝ) : tentReleaseRate ℓ t = t * (2 - |(|ℓ - 1| - 1)|) := by rfl

@[simp, grind =] theorem tentReleaseRate_zero_left (t : ℝ) : tentReleaseRate 0 t = 2 * t := by
  norm_num [tentReleaseRate]; ring
@[simp, grind =] theorem tentReleaseRate_one_left (t : ℝ) : tentReleaseRate 1 t = t := by
  norm_num [tentReleaseRate]
@[simp, grind =] theorem tentReleaseRate_two_left (t : ℝ) : tentReleaseRate 2 t = 2 * t := by
  norm_num [tentReleaseRate]; ring
@[simp, grind =] theorem tentReleaseRate_three_left (t : ℝ) : tentReleaseRate 3 t = t := by
  norm_num [tentReleaseRate]

/-- Joint continuity of `(ℓ, t) ↦ tentReleaseRate ℓ t` on `ℝ × ℝ`. -/
theorem continuous_tentReleaseRate : Continuous (Function.uncurry tentReleaseRate) := by
  have heq : Function.uncurry tentReleaseRate =
      fun p : ℝ × ℝ ↦ p.2 * (2 - |(|p.1 - 1| - 1)|) := by ext ⟨ℓ, t⟩; exact tentReleaseRate_def ℓ t
  rw [heq]; exact continuous_snd.mul
    (continuous_const.sub (((continuous_fst.sub continuous_const).abs.sub continuous_const).abs))

/-- For each fixed time `t : ℝ`, `ℓ ↦ tentReleaseRate ℓ t` is globally `‖t‖₊`-Lipschitz. -/
theorem lipschitzWith_tentReleaseRate (t : ℝ) :
    LipschitzWith ‖t‖₊ (fun ℓ ↦ tentReleaseRate ℓ t) := by
  refine LipschitzWith.of_dist_le_mul fun ℓ₁ ℓ₂ ↦ ?_
  rw [tentReleaseRate_def, tentReleaseRate_def, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
    coe_nnNorm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
  rw [show (2 - |(|ℓ₁ - 1| - 1)|) - (2 - |(|ℓ₂ - 1| - 1)|) =
    |(|ℓ₂ - 1| - 1)| - |(|ℓ₁ - 1| - 1)| by ring]
  calc |(|(|ℓ₂ - 1| - 1)| - |(|ℓ₁ - 1| - 1)|)|
    _ ≤ |(|ℓ₂ - 1| - 1) - (|ℓ₁ - 1| - 1)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(|ℓ₂ - 1| - |ℓ₁ - 1|)| := by ring_nf
    _ ≤ |(ℓ₂ - 1) - (ℓ₁ - 1)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |ℓ₁ - ℓ₂| := by rw [sub_sub_sub_cancel_right, abs_sub_comm]

/-- Local existence, uniqueness, and pointwise Griffith satisfaction for the linear crack-tip ODE
driven by `tentReleaseRate` for any `Gc > 0`, `α > 0`, `t₀, ℓ₀ : ℝ`, and radii `r > 0`, `T > 0`. -/
theorem exists_local_unique_isVelocityGriffithODESol_tentReleaseRate
    {Gc α : ℝ} (hGc : 0 < Gc) (hα : 0 < α) (t₀ ℓ₀ : ℝ) {r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    ∃ δ ∈ Set.Ioc 0 T, ∃ L : ℝ → ℝ,
      IsVelocityGriffithODESol Gc (linearVelocityDissipation α) tentReleaseRate t₀ (t₀ + δ) ℓ₀ L ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + δ), IsVelocityGriffithState Gc (linearVelocityDissipation α)
        (tentReleaseRate (L t) t) (derivWithin L (Set.Icc t₀ (t₀ + δ)) t)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + δ), L t ∈ Set.Icc (ℓ₀ - r) (ℓ₀ + r)) ∧
      ∀ L₂ : ℝ → ℝ, IsVelocityGriffithODESol Gc (linearVelocityDissipation α)
          tentReleaseRate t₀ (t₀ + δ) ℓ₀ L₂ → Set.EqOn L₂ L (Set.Icc t₀ (t₀ + δ)) := by
  let KT : ℝ≥0 := ⟨max |t₀| |t₀ + T|, le_max_of_le_left (abs_nonneg t₀)⟩
  have hlip : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      LipschitzOnWith KT (fun ℓ ↦ tentReleaseRate ℓ t) (Set.Icc (ℓ₀ - r) (ℓ₀ + r)) := fun t ht ↦ by
    refine (lipschitzWith_tentReleaseRate t).lipschitzOnWith.weaken ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; change |t| ≤ max |t₀| |t₀ + T|
    exact abs_le.mpr ⟨by linarith [ht.1, neg_abs_le t₀, neg_le_neg (le_max_left |t₀| |t₀ + T|)],
      by linarith [ht.2, le_abs_self (t₀ + T), le_max_right |t₀| |t₀ + T|]⟩
  obtain ⟨δ, hδ, L, hL, hmem, huniq⟩ := exists_local_unique_isVelocityGriffithODESol hr hT
    continuous_tentReleaseRate.continuousOn hlip
    (lipschitzWith_inverseMobility_linear hα).locallyLipschitz
  have hdiss := isVelocityDissipation_linear hGc hα
  have hcoerc := tendsto_linearVelocityDissipation_atTop hα
  exact ⟨δ, hδ, L, hL, fun _ ht ↦ hL.isVelocityGriffithState (by linarith [hδ.1]) hdiss hcoerc ht,
    hmem, huniq⟩

end Papers.arxiv_2311_00730
