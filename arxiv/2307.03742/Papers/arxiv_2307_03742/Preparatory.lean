module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitoriano Ruas, "Fine error bounds for
   approximate asymmetric saddle point problems", arXiv:2307.03742,
   https://arxiv.org/abs/2307.03742. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Preparatory Hilbert-Space and Real-Algebraic Lemmas

This module formalizes the preparatory functional-analytic and algebraic results of Section 2 of
Vitoriano Ruas, *Fine error bounds for approximate asymmetric saddle point problems*
(`arXiv:2307.03742`):

1. **Minimum modulus of a bounded linear isomorphism**: for a continuous linear isomorphism
   `J : V ≃L[ℝ] U` between real Hilbert spaces, the infimum of `‖J v‖ / ‖v‖` over `v ≠ 0` equals
   `‖J.symm‖⁻¹`.
2. **Minimum modulus and adjoint surjectivity**: for `K : Y →L[ℝ] X` between real Hilbert spaces,
   existence of `κ > 0` with `κ * ‖μ‖ ≤ ‖K μ‖` for all `μ : Y` is equivalent to closedness of
   `Set.range K` together with `K.ker = ⊥`, and also equivalent to surjectivity of
   `K.adjoint`.
3. **Optimal lower-bound constant and adjoint restriction**: viewing `K` as an isomorphism onto
   its closed range, `‖K_iso.symm‖⁻¹` is the largest constant `κ` for which `κ * ‖μ‖ ≤ ‖K μ‖`
   holds on `Y`, and any such bound transfers unchanged to `K.adjoint` restricted to
   `K.adjoint.kerᗮ`.
4. **Dupire's two-variable max inequality**: for `a₁, a₃ > 0`, `a₂ ≥ 0`, and `x₁, x₂ ≥ 0`,
   `max (a₁ * x₁ - a₂ * x₂) (a₃ * x₂) ≥ (a₁ * a₃ / √(a₁ ^ 2 + (a₂ + a₃) ^ 2)) * √(x₁ ^ 2 + x₂ ^ 2)`.

## Main declarations

- `Papers.«arxiv-2307.03742».conorm_eq_opNorm_symm_inv`
- `Papers.«arxiv-2307.03742».exists_infSup_iff_isClosed_range_and_ker_eq_bot`
- `Papers.«arxiv-2307.03742».exists_infSup_iff_surjective_adjoint`
- `Papers.«arxiv-2307.03742».rangeEquivOfInfSup`
- `Papers.«arxiv-2307.03742».isGreatest_infSup_bound`
- `Papers.«arxiv-2307.03742».adjoint_infSup_on_ker_adjoint_orth`
- `Papers.«arxiv-2307.03742».dupire_max_ineq`

## Source correspondence

- `main.tex` (`arXiv:2307.03742`):
  - `\label{conorm}` (`main.tex:81-85`): `conorm_eq_opNorm_symm_inv`
  - `\label{surjection}`, `\label{minored}` (`main.tex:105-113`):
    `exists_infSup_iff_isClosed_range_and_ker_eq_bot`, `exists_infSup_iff_surjective_adjoint`
  - `\label{corollary1}` (`main.tex:129-132`): `rangeEquivOfInfSup`, `isGreatest_infSup_bound`
  - `\label{corollary2,minored*}`, `\label{minored*}` (`main.tex:137-144`):
    `adjoint_infSup_on_ker_adjoint_orth`
  - `\label{LemmaII-5-1}` (`main.tex:156-163`): `dupire_max_ineq`
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2307_03742

section HilbertOperators

variable {V U Y X : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace V] [CompleteSpace U] in
private lemma bddBelow_ratio_set (T : V →L[ℝ] U) :
    BddBelow ((fun v : {v : V // v ≠ 0} ↦ ‖T v.1‖ / ‖v.1‖) '' Set.univ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

omit [CompleteSpace V] [CompleteSpace U] in
/-- For a continuous linear isomorphism `J : V ≃L[ℝ] U` between real Hilbert spaces, the infimum
of `‖J v‖ / ‖v‖` over all nonzero `v : V` equals `‖J.symm‖⁻¹`. -/
theorem conorm_eq_opNorm_symm_inv (J : V ≃L[ℝ] U) :
    sInf ((fun v : {v : V // v ≠ 0} ↦ ‖J v.1‖ / ‖v.1‖) '' Set.univ) =
      ‖J.symm.toContinuousLinearMap‖⁻¹ := by
  by_cases hV : Nontrivial V
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hne : ((fun v : {v : V // v ≠ 0} ↦ ‖J v.1‖ / ‖v.1‖) '' Set.univ).Nonempty :=
      ⟨‖J v₀‖ / ‖v₀‖, ⟨⟨v₀, hv₀⟩, Set.mem_univ _, rfl⟩⟩
    have hsymm_pos : 0 < ‖J.symm.toContinuousLinearMap‖ := by
      rw [norm_pos_iff]
      intro h0
      have : J.symm (J v₀) = 0 := by
        have := congr($h0 (J v₀))
        simpa using this
      rw [J.symm_apply_apply] at this
      exact hv₀ this
    refine le_antisymm ?_ ?_
    · by_cases hinf_pos :
          0 < sInf ((fun v : {v : V // v ≠ 0} ↦ ‖J v.1‖ / ‖v.1‖) '' Set.univ)
      · rw [← one_div, le_div_iff₀ hsymm_pos, mul_comm, ← le_div_iff₀ hinf_pos]
        refine J.symm.toContinuousLinearMap.opNorm_le_bound
          (div_nonneg zero_le_one hinf_pos.le) fun u ↦ ?_
        rcases eq_or_ne u 0 with rfl | hu
        · simp
        · have hv_ne : J.symm u ≠ 0 := by
            intro h0
            exact hu (by simpa using congrArg J h0)
          have hinf_le :
              sInf ((fun v : {v : V // v ≠ 0} ↦ ‖J v.1‖ / ‖v.1‖) '' Set.univ) ≤
                ‖J (J.symm u)‖ / ‖J.symm u‖ :=
            csInf_le (bddBelow_ratio_set J.toContinuousLinearMap)
              ⟨⟨J.symm u, hv_ne⟩, Set.mem_univ _, rfl⟩
          rw [J.apply_symm_apply, le_div_iff₀ (norm_pos_iff.mpr hv_ne)] at hinf_le
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hinf_pos, mul_comm]
          exact hinf_le
      · exact (not_lt.mp hinf_pos).trans (inv_nonneg.mpr hsymm_pos.le)
    · refine le_csInf hne ?_
      rintro _ ⟨v, -, rfl⟩
      rw [le_div_iff₀ (norm_pos_iff.mpr v.2), inv_mul_le_iff₀ hsymm_pos]
      calc ‖v.1‖ = ‖J.symm (J v.1)‖ := by rw [J.symm_apply_apply]
        _ ≤ ‖J.symm.toContinuousLinearMap‖ * ‖J v.1‖ :=
            J.symm.toContinuousLinearMap.le_opNorm (J v.1)
  · rw [not_nontrivial_iff_subsingleton] at hV
    have hempty : IsEmpty {v : V // v ≠ 0} := ⟨fun v ↦ v.2 (Subsingleton.elim v.1 0)⟩
    have hnorm0 : ‖J.symm.toContinuousLinearMap‖ = 0 := by
      rw [norm_eq_zero]
      ext u
      exact Subsingleton.elim (J.symm u) 0
    simp [Set.image_univ, Set.range_eq_empty, hnorm0]

/-- A continuous linear operator `K : Y →L[ℝ] X` between real Hilbert spaces admits a positive
lower bound `κ * ‖μ‖ ≤ ‖K μ‖` (`κ > 0`) if and only if `Set.range K` is closed and
`K.ker = ⊥`. -/
theorem exists_infSup_iff_isClosed_range_and_ker_eq_bot (K : Y →L[ℝ] X) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ μ : Y, κ * ‖μ‖ ≤ ‖K μ‖) ↔
      IsClosed (Set.range K) ∧ K.ker = ⊥ := by
  refine ⟨fun ⟨κ, hκ, hbound⟩ ↦ ⟨?_, ?_⟩, fun ⟨hclosed, hker⟩ ↦ ?_⟩
  · have hanti : AntilipschitzWith κ⁻¹.toNNReal K := by
      refine K.antilipschitz_of_bound fun μ ↦ ?_
      rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hκ.le), le_inv_mul_iff₀ hκ]
      exact hbound μ
    exact hanti.isClosed_range K.uniformContinuous
  · rw [Submodule.eq_bot_iff]
    intro μ hμ
    have h0 : κ * ‖μ‖ ≤ 0 := by
      have hK0 : K μ = 0 := hμ
      simpa [hK0] using hbound μ
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hκ) (norm_nonneg μ))
  · have : CompleteSpace K.range := hclosed.completeSpace_coe
    let K_range : Y →L[ℝ] K.range := K.codRestrict K.range fun μ ↦ ⟨μ, rfl⟩
    have hinj : Function.Injective K_range := by
      intro μ₁ μ₂ h
      have hsub : μ₁ - μ₂ ∈ K.ker := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact congrArg Subtype.val h
      rw [hker, Submodule.mem_bot] at hsub
      exact sub_eq_zero.mp hsub
    have hsurj : Function.Surjective K_range := by
      rintro ⟨_, μ, rfl⟩
      exact ⟨μ, rfl⟩
    let J : Y ≃L[ℝ] K.range := ContinuousLinearEquiv.ofBijective K_range
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
    by_cases hY : Nontrivial Y
    · obtain ⟨μ₀, hμ₀⟩ := exists_ne (0 : Y)
      have hpos : 0 < ‖J.symm.toContinuousLinearMap‖ := by
        rw [norm_pos_iff]
        intro h0
        have : J.symm (J μ₀) = 0 := by
          have := congr($h0 (J μ₀))
          simpa using this
        rw [J.symm_apply_apply] at this
        exact hμ₀ this
      refine ⟨‖J.symm.toContinuousLinearMap‖⁻¹, inv_pos.mpr hpos, fun μ ↦ ?_⟩
      rw [inv_mul_le_iff₀ hpos]
      calc ‖μ‖ = ‖J.symm (J μ)‖ := by rw [J.symm_apply_apply]
        _ ≤ ‖J.symm.toContinuousLinearMap‖ * ‖J μ‖ :=
            J.symm.toContinuousLinearMap.le_opNorm (J μ)
        _ = ‖J.symm.toContinuousLinearMap‖ * ‖K μ‖ := rfl
    · rw [not_nontrivial_iff_subsingleton] at hY
      refine ⟨1, zero_lt_one, fun μ ↦ ?_⟩
      rw [Subsingleton.elim μ 0]
      simp

/-- A continuous linear operator `K : Y →L[ℝ] X` between real Hilbert spaces admits a positive
lower bound `κ * ‖μ‖ ≤ ‖K μ‖` (`κ > 0`) if and only if its Hilbert-space adjoint
`K.adjoint : X →L[ℝ] Y` is surjective. -/
theorem exists_infSup_iff_surjective_adjoint (K : Y →L[ℝ] X) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ μ : Y, κ * ‖μ‖ ≤ ‖K μ‖) ↔ Function.Surjective K.adjoint := by
  rw [exists_infSup_iff_isClosed_range_and_ker_eq_bot]
  refine ⟨fun ⟨hclosed, hker⟩ ↦ ?_, fun hsurj ↦ ⟨?_, ?_⟩⟩
  · have hclosed_adj : IsClosed (Set.range K.adjoint) :=
      K.isClosed_range_adjoint_iff.mpr hclosed
    have hrange_adj : K.adjoint.range = ⊤ := by
      have horth : K.adjoint.rangeᗮ = ⊥ := by
        rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_adjoint, hker]
      have : CompleteSpace K.adjoint.range := hclosed_adj.completeSpace_coe
      rw [← K.adjoint.range.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]
    intro μ
    have hmem : μ ∈ K.adjoint.range := hrange_adj.symm ▸ Submodule.mem_top
    exact hmem
  · have hrange_adj : Set.range K.adjoint = Set.univ := Set.range_eq_univ.mpr hsurj
    have hclosed_adj : IsClosed (Set.range K.adjoint) := hrange_adj ▸ isClosed_univ
    exact K.isClosed_range_adjoint_iff.mp hclosed_adj
  · rw [← ContinuousLinearMap.adjoint_adjoint K, ← ContinuousLinearMap.orthogonal_range]
    have htop : K.adjoint.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [htop, Submodule.top_orthogonal_eq_bot]

/-- Given `K : Y →L[ℝ] X` with `0 < κ` and `∀ μ : Y, κ * ‖μ‖ ≤ ‖K μ‖`, the induced continuous
linear isomorphism `Y ≃L[ℝ] K.range` onto the closed range of `K`. -/
def rangeEquivOfInfSup (K : Y →L[ℝ] X) {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ μ : Y, κ * ‖μ‖ ≤ ‖K μ‖) : Y ≃L[ℝ] K.range :=
  have hclosed : IsClosed (Set.range K) :=
    ((exists_infSup_iff_isClosed_range_and_ker_eq_bot K).mp ⟨κ, hκ, hbound⟩).1
  have hker : K.ker = ⊥ :=
    ((exists_infSup_iff_isClosed_range_and_ker_eq_bot K).mp ⟨κ, hκ, hbound⟩).2
  have : CompleteSpace K.range := hclosed.completeSpace_coe
  let K_range : Y →L[ℝ] K.range := K.codRestrict K.range fun μ ↦ ⟨μ, rfl⟩
  have hinj : Function.Injective K_range := by
    intro μ₁ μ₂ h
    have hsub : μ₁ - μ₂ ∈ K.ker := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    rw [hker, Submodule.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  have hsurj : Function.Surjective K_range := by
    rintro ⟨_, μ, rfl⟩
    exact ⟨μ, rfl⟩
  ContinuousLinearEquiv.ofBijective K_range
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)

/-- On a nontrivial real Hilbert space `Y`, the largest constant `κ` for which
`∀ μ : Y, κ * ‖μ‖ ≤ ‖K μ‖` holds is `‖(rangeEquivOfInfSup K hκ hbound).symm‖⁻¹`. -/
theorem isGreatest_infSup_bound [Nontrivial Y] (K : Y →L[ℝ] X) {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ μ : Y, κ * ‖μ‖ ≤ ‖K μ‖) :
    IsGreatest {c : ℝ | ∀ μ : Y, c * ‖μ‖ ≤ ‖K μ‖}
      ‖(rangeEquivOfInfSup K hκ hbound).symm.toContinuousLinearMap‖⁻¹ := by
  let J := rangeEquivOfInfSup K hκ hbound
  obtain ⟨μ₀, hμ₀⟩ := exists_ne (0 : Y)
  have hpos : 0 < ‖J.symm.toContinuousLinearMap‖ := by
    rw [norm_pos_iff]
    intro h0
    have : J.symm (J μ₀) = 0 := by
      have := congr($h0 (J μ₀))
      simpa using this
    rw [J.symm_apply_apply] at this
    exact hμ₀ this
  refine ⟨fun μ ↦ ?_, fun c hc ↦ ?_⟩
  · rw [inv_mul_le_iff₀ hpos]
    calc ‖μ‖ = ‖J.symm (J μ)‖ := by rw [J.symm_apply_apply]
      _ ≤ ‖J.symm.toContinuousLinearMap‖ * ‖J μ‖ :=
          J.symm.toContinuousLinearMap.le_opNorm (J μ)
      _ = ‖J.symm.toContinuousLinearMap‖ * ‖K μ‖ := rfl
  · by_cases hc0 : c ≤ 0
    · exact hc0.trans (inv_nonneg.mpr hpos.le)
    · push Not at hc0
      rw [← one_div, le_div_iff₀ hpos, mul_comm, ← le_div_iff₀ hc0]
      refine J.symm.toContinuousLinearMap.opNorm_le_bound
        (div_nonneg zero_le_one hc0.le) fun w ↦ ?_
      have hcw := hc (J.symm w)
      have hJw : ‖K (J.symm w)‖ = ‖w‖ := by
        change ‖J (J.symm w)‖ = ‖w‖
        rw [J.apply_symm_apply]
      rw [hJw] at hcw
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
      exact hcw

/-- If `K : Y →L[ℝ] X` satisfies `κ * ‖μ‖ ≤ ‖K μ‖` for all `μ : Y`, then its adjoint `K.adjoint`
satisfies `κ * ‖ζ‖ ≤ ‖K.adjoint ζ‖` for every `ζ ∈ K.adjoint.kerᗮ`. -/
theorem adjoint_infSup_on_ker_adjoint_orth (K : Y →L[ℝ] X) {κ : ℝ}
    (hbound : ∀ μ : Y, κ * ‖μ‖ ≤ ‖K μ‖) {ζ : X} (hζ : ζ ∈ K.adjoint.kerᗮ) :
    κ * ‖ζ‖ ≤ ‖K.adjoint ζ‖ := by
  by_cases hκ : 0 < κ
  · have hclosed : IsClosed (Set.range K) :=
      ((exists_infSup_iff_isClosed_range_and_ker_eq_bot K).mp ⟨κ, hκ, hbound⟩).1
    have : CompleteSpace K.range := hclosed.completeSpace_coe
    have hrange_eq : K.adjoint.kerᗮ = K.range := by
      rw [← ContinuousLinearMap.orthogonal_range, K.range.orthogonal_orthogonal]
    have hζ_mem : ζ ∈ K.range := hrange_eq ▸ hζ
    let J := rangeEquivOfInfSup K hκ hbound
    let z : K.range := ⟨ζ, hζ_mem⟩
    change κ * ‖z‖ ≤ ‖K.adjoint ζ‖
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hinner : ‖z‖ ^ 2 ≤ ‖K.adjoint ζ‖ * ‖J.symm z‖ := by
        calc ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
          _ = ⟪z, J (J.symm z)⟫_ℝ := by rw [J.apply_symm_apply]
          _ = ⟪ζ, K (J.symm z)⟫_ℝ := rfl
          _ = ⟪K.adjoint ζ, J.symm z⟫_ℝ := (K.adjoint_inner_left (J.symm z) ζ).symm
          _ ≤ ‖K.adjoint ζ‖ * ‖J.symm z‖ := real_inner_le_norm _ _
      have hJ_bound : κ * ‖J.symm z‖ ≤ ‖z‖ := by
        have h1 := hbound (J.symm z)
        have h2 : K (J.symm z) = z.1 := congrArg Subtype.val (J.apply_symm_apply z)
        rwa [h2] at h1
      have hmul : κ * ‖z‖ ^ 2 ≤ ‖K.adjoint ζ‖ * ‖z‖ := by
        calc κ * ‖z‖ ^ 2 ≤ ‖K.adjoint ζ‖ * (κ * ‖J.symm z‖) := by
              nlinarith [norm_nonneg (K.adjoint ζ)]
          _ ≤ ‖K.adjoint ζ‖ * ‖z‖ :=
              mul_le_mul_of_nonneg_left hJ_bound (norm_nonneg _)
      refine le_of_mul_le_mul_right ?_ hz_pos
      simpa [sq, mul_assoc] using hmul
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hκ) (norm_nonneg ζ)).trans (norm_nonneg _)

end HilbertOperators

section Algebraic

/-- Dupire's two-variable max inequality: for `a₁, a₃ > 0`, `a₂ ≥ 0`, and `x₁, x₂ ≥ 0`,
`max (a₁ * x₁ - a₂ * x₂) (a₃ * x₂)` bounds
`(a₁ * a₃ / √(a₁ ^ 2 + (a₂ + a₃) ^ 2)) * √(x₁ ^ 2 + x₂ ^ 2)` from above. -/
theorem dupire_max_ineq {a₁ a₂ a₃ x₁ x₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 < a₃)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    (a₁ * a₃ / Real.sqrt (a₁ ^ 2 + (a₂ + a₃) ^ 2)) * Real.sqrt (x₁ ^ 2 + x₂ ^ 2) ≤
      max (a₁ * x₁ - a₂ * x₂) (a₃ * x₂) := by
  set a₄ := max (a₁ * x₁ - a₂ * x₂) (a₃ * x₂)
  have ha₄_nn : 0 ≤ a₄ := le_trans (mul_nonneg ha₃.le hx₂) (le_max_right _ _)
  have hx₂_le : x₂ ≤ a₄ / a₃ := by
    rw [le_div_iff₀ ha₃, mul_comm]
    exact le_max_right _ _
  have hx₁_le : x₁ ≤ a₄ * (a₂ + a₃) / (a₁ * a₃) := by
    have h1 : a₁ * x₁ - a₂ * x₂ ≤ a₄ := le_max_left _ _
    have h2 : a₁ * x₁ ≤ a₄ + a₂ * (a₄ / a₃) := by
      nlinarith [mul_le_mul_of_nonneg_left hx₂_le ha₂]
    have h3 : a₁ * x₁ ≤ a₄ * (a₂ + a₃) / a₃ := by
      have : a₄ + a₂ * (a₄ / a₃) = a₄ * (a₂ + a₃) / a₃ := by
        field_simp [ha₃.ne']
        ring
      linarith
    rw [le_div_iff₀ (mul_pos ha₁ ha₃)]
    have h4 : a₁ * x₁ * a₃ ≤ a₄ * (a₂ + a₃) := (le_div_iff₀ ha₃).mp h3
    linarith
  have hsq : x₁ ^ 2 + x₂ ^ 2 ≤ a₄ ^ 2 * (a₁ ^ 2 + (a₂ + a₃) ^ 2) / (a₁ * a₃) ^ 2 := by
    have hx₁_sq : x₁ ^ 2 ≤ (a₄ * (a₂ + a₃) / (a₁ * a₃)) ^ 2 := pow_le_pow_left₀ hx₁ hx₁_le 2
    have hx₂_sq : x₂ ^ 2 ≤ (a₄ / a₃) ^ 2 := pow_le_pow_left₀ hx₂ hx₂_le 2
    have hid : (a₄ * (a₂ + a₃) / (a₁ * a₃)) ^ 2 + (a₄ / a₃) ^ 2 =
        a₄ ^ 2 * (a₁ ^ 2 + (a₂ + a₃) ^ 2) / (a₁ * a₃) ^ 2 := by
      field_simp [ha₁.ne', ha₃.ne']
      ring
    linarith
  have hden_pos : 0 < Real.sqrt (a₁ ^ 2 + (a₂ + a₃) ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hprod_sq :
      (a₁ * a₃ * Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) ^ 2 ≤
        (a₄ * Real.sqrt (a₁ ^ 2 + (a₂ + a₃) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow (a := a₄), Real.sq_sqrt (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (a₁ * a₃))
    have hne : (a₁ * a₃) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero ha₁.ne' ha₃.ne')
    calc (a₁ * a₃) ^ 2 * (x₁ ^ 2 + x₂ ^ 2)
        ≤ (a₁ * a₃) ^ 2 * (a₄ ^ 2 * (a₁ ^ 2 + (a₂ + a₃) ^ 2) / (a₁ * a₃) ^ 2) := hmul
      _ = a₄ ^ 2 * (a₁ ^ 2 + (a₂ + a₃) ^ 2) := by field_simp [hne]
  have hlhs_nn : 0 ≤ a₁ * a₃ * Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := by positivity
  have hrhs_nn : 0 ≤ a₄ * Real.sqrt (a₁ ^ 2 + (a₂ + a₃) ^ 2) := by positivity
  nlinarith [sq_nonneg (a₄ * Real.sqrt (a₁ ^ 2 + (a₂ + a₃) ^ 2) -
    a₁ * a₃ * Real.sqrt (x₁ ^ 2 + x₂ ^ 2))]

end Algebraic

end Papers.arxiv_2307_03742

end
