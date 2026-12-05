module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Congruence.Basic
public import Papers.arxiv_2311_04134.ExamplesLift
public import Papers.arxiv_2311_04134.ParabolicPositiveStepSMap

import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Examples of Centralizers: Parabolic Automorphisms and Section 8 (`arXiv:2311.04134`, §8)

Formalization of `main.tex` Section 8 (lines 1608–1647):

1. **Parabolic automorphisms (`EX_parab-autom`, `RM_quotient`, lines 1608–1629)**:
   `unitDiscFixZero`, `exists_parabolicAut_canonical_model`, `parabAutQuotientMap`,
   `parabAutQuotientMap_surjective`, `parabAutQuotientMap_fiber_eq`,
   `countable_fiber_parabAutQuotientMap`, `parabAutCongr`, `parabAutQuotientEquiv`,
   `koenigsShiftSemigroup_eq_upper_of_isParabolic_isAutomorphism` / `_lower_`, and
   `isParabolic_zeroStep_tMap_of_upperHalfPlane` / `_lowerHalfPlane` (the semigroup
   correspondence and dichotomy are in `ExamplesParabolicAutSemigroups.lean`).
2. **Rigid hyperbolic centralizer (Example 8.3, lines 1633–1635)**
   (`ex_hyperbolic_rigid_centralizer`) and **non-embeddable parabolic map (`EX_non-non`,
   lines 1642–1647)** (`ex_non_non`).

All proofs rely exclusively on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology
open scoped Papers.arxiv_2311_04134 ContDiff Manifold MatrixGroups UpperHalfPlane

/-! ### Subsemigroup `unitDiscFixZero` (`\mathcal{U}_0(\mathbb{D})`) -/

section UnitDiscFixZero

/-- The submonoid `U_0(𝔻) := {f ∈ U(𝔻) : f(0) = 0}` of univalent disc self-maps fixing `0`. -/
@[expose] def unitDiscFixZero : Submonoid (UnivalentSelfMap unitDisc) where
  carrier := {f : UnivalentSelfMap unitDisc |
    f ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩}
  mul_mem' {f g} hf hg := by
    change (f * g) ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩
    rw [UnivalentSelfMap.mul_apply, hg, hf]
  one_mem' := rfl

lemma unitDiscFixZero_def :
    (unitDiscFixZero : Set (UnivalentSelfMap unitDisc)) =
      {f : UnivalentSelfMap unitDisc | f ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩} := rfl

@[simp, grind =]
lemma mem_unitDiscFixZero_iff {f : UnivalentSelfMap unitDisc} :
    f ∈ unitDiscFixZero ↔ f ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩ := Iff.rfl

private lemma conjUnivalentSelfMap_mem_unitDiscFixZero {f : UnivalentSelfMap unitDisc}
    (hf : f ∈ unitDiscFixZero) : conjUnivalentSelfMap f ∈ unitDiscFixZero := by
  rw [mem_unitDiscFixZero_iff] at hf ⊢; ext; simp [hf]

private def conjUnitDiscFixZeroHom : unitDiscFixZero →* unitDiscFixZero where
  toFun f := ⟨conjUnivalentSelfMap f.1, conjUnivalentSelfMap_mem_unitDiscFixZero f.2⟩
  map_one' := Subtype.ext conjUnivalentSelfMap_one
  map_mul' f g := Subtype.ext (conjUnivalentSelfMap_mul f.1 g.1)

private lemma conjUnitDiscFixZeroHom_involutive : Function.Involutive conjUnitDiscFixZeroHom :=
  fun f ↦ Subtype.ext (conjUnivalentSelfMap_conj f.1)

private def conjCentHom (φ : UnivalentSelfMap unitDisc) :
    discCentralizer φ →* discCentralizer (conjUnivalentSelfMap φ) where
  toFun ψ := ⟨conjUnivalentSelfMap ψ.1, mem_discCentralizer_conj_iff.mp ψ.2⟩
  map_one' := Subtype.ext conjUnivalentSelfMap_one
  map_mul' ψ₁ ψ₂ := Subtype.ext (conjUnivalentSelfMap_mul ψ₁.1 ψ₂.1)

end UnitDiscFixZero

/-! ### Canonical Model of a Parabolic Automorphism (`EX_parab-autom`) -/

section CanonicalModelAut

private lemma cayleyAt_eq (τ z : ℂ) : cayleyAt τ z = I * (τ + z) / (τ - z) := rfl

/-- Every parabolic automorphism of `unitDisc` is of positive hyperbolic step. -/
theorem not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism) :
    ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap :=
  fun h0 ↦ not_isAutomorphism_of_isParabolic_zeroStep hφ h0 haut

/-- Every parabolic automorphism of `unitDisc` satisfies `HolSelfMap.IsPositiveHyperbolicStep`. -/
theorem isPositiveHyperbolicStep_of_isParabolic_isAutomorphism {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism) :
    HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap :=
  hφ.1.positiveHyperbolicStep_or_zeroHyperbolicStep.1.resolve_right
    (not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut)

/-- For a parabolic automorphism `φ` with `canonicalHalfPlaneSign φ = true`,
`koenigsDom φ = upperHalfPlaneSet`. -/
theorem koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) : koenigsDom φ = upperHalfPlaneSet := by
  rw [koenigsDom_eq_horizStrip_of_isAutomorphism hφ.1 haut,
    canonicalModelInterval_eq_Ioi_of_upper hφ
      (isPositiveHyperbolicStep_of_isParabolic_isAutomorphism hφ haut)
      ((canonicalHalfPlaneSign_eq_true_iff φ).mp hsign)]
  rfl

/-- For a parabolic automorphism `φ` with `canonicalHalfPlaneSign φ = false`,
`koenigsDom φ = lowerHalfPlaneSet`. -/
theorem koenigsDom_eq_lowerHalfPlaneSet_of_isAutomorphism {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = false) : koenigsDom φ = lowerHalfPlaneSet := by
  rw [koenigsDom_eq_horizStrip_of_isAutomorphism hφ.1 haut,
    canonicalModelInterval_eq_Iio_of_lower hφ
      (isPositiveHyperbolicStep_of_isParabolic_isAutomorphism hφ haut)
      ((canonicalHalfPlaneSign_eq_false_iff φ).mp hsign)]
  rfl

private def cayleyAtBiholomorph {τ : ℂ} (hτ : ‖τ‖ = 1) : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toFun z := ⟨cayleyAt τ z.1, (bijOn_cayleyAt hτ).mapsTo z.2⟩
  invFun w := ⟨cayleyInvAt τ w.1, (bijOn_cayleyInvAt hτ).mapsTo w.im_pos⟩
  left_inv z := Subtype.ext (cayleyInvAt_cayleyAt hτ z.2)
  right_inv w := UpperHalfPlane.ext
    (cayleyAt_cayleyInvAt hτ (TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le))
  contMDiff_toFun := ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
    (MDifferentiable.contMDiff (mdifferentiable_unitDisc_of_differentiableOn
      (differentiableOn_cayleyAt hτ)))
  contMDiff_invFun := by
    have : Nonempty unitDisc := nonempty_unitDisc
    refine ContMDiff.of_comp_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal ?_
    refine MDifferentiable.contMDiff fun w ↦ ?_
    exact (mdifferentiableAt_iff_differentiableAt.mpr ((differentiableOn_cayleyInvAt
      τ).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos))).comp w
      ((UpperHalfPlane.contMDiff_coe.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable
        one_ne_zero w)

private lemma sl2_parabolic_pow_eq (M : SL(2, ℝ)) (ε : ℝ) (hε : ε ^ 2 = 1)
    (htr : M 0 0 + M 1 1 = 2 * ε) (n : ℕ) :
    ((M : Matrix (Fin 2) (Fin 2) ℝ) ^ n) =
      (ε ^ n) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (n : ℝ) • (ε • (M : Matrix (Fin 2) (Fin 2) ℝ) - 1)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ε • (M : Matrix (Fin 2) (Fin 2) ℝ)
  let N : Matrix (Fin 2) (Fin 2) ℝ := A - 1
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
    (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ)).symm.trans M.prop
  have hM2 : (M : Matrix (Fin 2) (Fin 2) ℝ) * M =
      (2 * ε) • (M : Matrix (Fin 2) (Fin 2) ℝ) - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, zero_ne_one, ↓reduceIte]
    · linear_combination M 0 0 * htr - hdet
    · linear_combination M 0 1 * htr
    · linear_combination M 1 0 * htr
    · linear_combination M 1 1 * htr - hdet
  have hA2 : A * A = (2 : ℝ) • A - 1 := by
    rw [show A * A = (ε * ε) • ((M : Matrix (Fin 2) (Fin 2) ℝ) * M) by simp [A, smul_smul],
      hM2, smul_sub, smul_smul, show ε * ε * (2 * ε) = 2 * (ε ^ 2 * ε) by ring, hε, one_mul,
      show ε * ε = ε ^ 2 by ring, hε, one_smul]
    simp [A, smul_smul, mul_comm]
  have hN2 : N * N = 0 := by
    dsimp only [N]; rw [mul_sub, sub_mul, sub_mul, Matrix.one_mul, Matrix.mul_one, hA2]
    ext i j; simp; ring
  have hpow : ∀ k : ℕ, A ^ k = 1 + (k : ℝ) • N := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, show A = 1 + N by simp [N], mul_add, add_mul, add_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, hN2, smul_zero, add_zero]
      ext i j; simp; ring
  have hM_eq : (M : Matrix (Fin 2) (Fin 2) ℝ) = ε • A := by
    rw [show ε • A = (ε ^ 2) • (M : Matrix (Fin 2) (Fin 2) ℝ) by simp [A, smul_smul, sq],
      hε, one_smul]
  conv_lhs => rw [hM_eq, smul_pow, hpow n]

private lemma norm_cayleyAt_tendsto_atTop {τ : ℂ} (hτ : ‖τ‖ = 1) {u : ℕ → unitDisc}
    (hu : Tendsto (fun n ↦ (u n : ℂ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ‖cayleyAt τ (u n : ℂ)‖) atTop atTop := by
  have hnum : Tendsto (fun n ↦ ‖τ + (u n : ℂ)‖) atTop (𝓝 2) := by
    simpa [← two_mul, hτ] using ((tendsto_const_nhds (x := τ)).add hu).norm
  have hden : Tendsto (fun n ↦ ‖τ - (u n : ℂ)‖) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [sub_self] using ((tendsto_const_nhds (x :=
      τ)).sub hu).norm,
      Eventually.of_forall fun n ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
        (mem_unitDisc_iff.mp (u n).2).ne (by rw [← h, hτ]))⟩
  refine (Filter.tendsto_atTop.mpr fun C ↦ ?_).congr fun n ↦ by
    rw [cayleyAt_eq, norm_div, norm_mul, norm_I, one_mul]
  filter_upwards [hnum (Ioi_mem_nhds one_lt_two),
    (tendsto_inv_nhdsGT_zero.comp hden).eventually_ge_atTop (max C 0)] with n hn1 hn2
  dsimp only [Function.comp_apply] at hn2
  have h3 : 1 * ‖τ - (u n : ℂ)‖⁻¹ ≤ ‖τ + (u n : ℂ)‖ * ‖τ - (u n : ℂ)‖⁻¹ :=
    mul_le_mul_of_nonneg_right (show (1 : ℝ) < ‖τ + (u n : ℂ)‖ from hn1).le
      (inv_nonneg.mpr (norm_nonneg _))
  rw [one_mul, ← div_eq_mul_inv] at h3; exact (le_max_left C 0).trans (hn2.trans h3)

private lemma parabolicAut_sl2_trace_sq_eq_four {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    {Cτ : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ} {α_uhp : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ}
    (hα : α_uhp = (Cτ.symm.trans (φ.toBiholomorph_unitDisc haut)).trans Cτ)
    {M : SL(2, ℝ)} (hM : ∀ w : ℍ, α_uhp w = M • w) : (M 0 0 + M 1 1) ^ 2 = 4 := by
  have hMod : IsHolomorphicModel φ ℍ Cτ α_uhp :=
    ⟨mdifferentiable_biholomorph Cτ, Cτ.injective, fun z ↦ by
      rw [hα]; change Cτ (φ z) = Cτ (φ (Cτ.symm (Cτ z))); rw [Cτ.symm_apply_apply],
      eq_univ_of_forall fun w ↦ mem_iUnion.mpr ⟨0, w, ⟨Cτ.symm w, Cτ.apply_symm_apply w⟩, rfl⟩⟩
  rcases lt_trichotomy ((M 0 0 + M 1 1) ^ 2) 4 with hlt | heq | hgt
  · exfalso; obtain ⟨w₀, hw₀⟩ := exists_fixedPoint_sl2R_of_trace_sq_lt_four hlt
    exact HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ.1 (Cτ.symm w₀) <| Subtype.ext <|
      congrArg Subtype.val <| Cτ.injective <| by
        have h1 : α_uhp w₀ = w₀ := (hM w₀).trans hw₀; rw [hα] at h1; simpa using h1
  · exact heq
  · exfalso; obtain ⟨K, l₁, l₂, hne, hK⟩ := exists_conj_diagonal_of_hyperbolic hgt
    have hdetK : l₁ * l₂ = 1 := by
      have h1 : ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := (K⁻¹ * M * K).prop
      rw [hK, Matrix.det_fin_two] at h1; simpa using h1
    have hl₂_ne : l₂ ≠ 0 := right_ne_zero_of_mul_eq_one hdetK
    have hl₁_ne : l₁ ≠ 0 := left_ne_zero_of_mul_eq_one hdetK
    let μ₀ : ℝ := l₁ / l₂
    have hμ₀_pos : 0 < μ₀ := by
      have : μ₀ = (l₂⁻¹) ^ 2 := by dsimp only [μ₀]; field_simp [hl₂_ne]; linear_combination hdetK
      rw [this]; positivity
    obtain ⟨K_fin, μ, hμ_gt1, hsmul⟩ : ∃ (K_fin : SL(2, ℝ)) (μ : ℝ), 1 < μ ∧
        ∀ w : ℍ, (((K_fin⁻¹ * M * K_fin) • w : ℍ) : ℂ) = (μ : ℂ) * (w : ℂ) := by
      by_cases hlt : 1 < μ₀
      · refine ⟨K, μ₀, hlt, fun w ↦ ?_⟩
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp only [Algebra.algebraMap_self_apply]
        have hm : ∀ i j, (K⁻¹ * M * K) i j =
            ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j := fun _ _ ↦ rfl
        rw [hm 0 0, hm 0 1, hm 1 0, hm 1 1, hK]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        push_cast [μ₀]; field_simp [Complex.ofReal_ne_zero.mpr hl₂_ne]; ring
      · let S_flip : SL(2, ℝ) := ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩
        refine ⟨K * S_flip, μ₀⁻¹,
          one_lt_inv_iff₀.mpr ⟨hμ₀_pos, lt_of_le_of_ne (not_lt.mp hlt)
            (fun h1 ↦ hne ((div_eq_one_iff_eq hl₂_ne).mp h1))⟩, fun w ↦ ?_⟩
        rw [show ((K * S_flip)⁻¹ * M * (K * S_flip) : SL(2, ℝ)) =
            S_flip⁻¹ * (K⁻¹ * M * K) * S_flip by group, UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [Algebra.algebraMap_self_apply]
        have hSi : (S_flip⁻¹ : SL(2, ℝ)) = -S_flip := mul_eq_one_iff_inv_eq.mp <| Subtype.ext <| by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
            Matrix.SpecialLinearGroup.coe_one]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [S_flip, Matrix.mul_apply, Fin.sum_univ_two]
        have hmat : ((S_flip⁻¹ * (K⁻¹ * M * K) * S_flip : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
            Matrix.of ![![l₂, 0], ![0, l₁]] := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hK,
            show ((S_flip⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
              -((S_flip : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) from congrArg Subtype.val hSi]
          ext i j; fin_cases i <;> fin_cases j <;> simp [S_flip, Matrix.mul_apply, Fin.sum_univ_two]
        have hm : ∀ i j, (S_flip⁻¹ * (K⁻¹ * M * K) * S_flip) i j =
            ((S_flip⁻¹ * (K⁻¹ * M * K) * S_flip : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j :=
          fun _ _ ↦ rfl
        rw [hm 0 0, hm 0 1, hm 1 0, hm 1 1, hmat]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        push_cast [μ₀]
        field_simp [Complex.ofReal_ne_zero.mpr hl₁_ne, Complex.ofReal_ne_zero.mpr hl₂_ne]; ring
    let γ : ℝ := Real.pi / Real.log μ
    have hγ : 0 < γ := div_pos Real.pi_pos (Real.log_pos hμ_gt1)
    let E := horizStripIooEquivUpperHalfPlane hγ
    let e₂ := (sl2Biholomorph K_fin⁻¹).trans E.symm
    have hα₂_eq : (e₂.symm.trans α_uhp).trans e₂ = horizStripShift (Ioo 0 γ) isOpen_Ioo 1 := by
      ext w
      rw [show (((e₂.symm.trans α_uhp).trans e₂) w : ℂ) =
          (E.symm (K_fin⁻¹ • α_uhp ((K_fin⁻¹)⁻¹ • E w)) : ℂ) from rfl,
        inv_inv, hM (K_fin • E w), ← mul_smul, ← mul_smul]
      have hE_eq : (K_fin⁻¹ * M * K_fin) • E w = E (horizStripShift (Ioo 0 γ) isOpen_Ioo 1 w) := by
        apply UpperHalfPlane.ext
        rw [hsmul (E w), horizStripIooEquivUpperHalfPlane_apply,
          horizStripIooEquivUpperHalfPlane_apply, horizStripShift_apply, Complex.ofReal_one,
          show ((Real.pi / (γ - 0) : ℝ) : ℂ) = (Real.log μ : ℂ) by
            dsimp only [γ]; rw [sub_zero, div_div_eq_mul_div, mul_comm,
              mul_div_cancel_right₀ _ Real.pi_pos.ne'],
          Complex.ofReal_zero, zero_mul, sub_zero, sub_zero, mul_add, mul_one, Complex.exp_add,
          ← Complex.ofReal_exp, Real.exp_log (zero_lt_one.trans hμ_gt1), mul_comm (μ : ℂ)]
      rw [hE_eq, E.symm_apply_apply]
    exact hφ.1.hyperbolic_or_parabolic.2
      ⟨(isHyperbolic_of_model_horizStrip hγ (hα₂_eq ▸ hMod.transfer e₂)).1, hφ⟩

/-- **Example `\label{EX_parab-autom}` (explicit canonical model)**: for any parabolic
automorphism `φ` with Denjoy--Wolff point `τ`, there exists `a ∈ ℝ \ {0}` such that
`h(z) = i a (τ + z) / (τ - z)` maps `unitDisc` bijectively onto `upperHalfPlaneSet` (when `a > 0`)
or `lowerHalfPlaneSet` (when `a < 0`), intertwines `φ` with `w ↦ w + 1`, coincides with
`koenigsFun φ` on `unitDisc`, and satisfies `koenigsDom φ = sgn(a) ℍ`. -/
theorem exists_parabolicAut_canonical_model {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism) :
    let τ := HolSelfMap.denjoyWolffPoint φ.toHolMap
    ∃ a : ℝ, a ≠ 0 ∧ (0 < a ↔ canonicalHalfPlaneSign φ = true) ∧
      let h : ℂ → ℂ := fun z ↦ I * (a : ℂ) * (τ + z) / (τ - z)
      Set.BijOn h unitDisc (if 0 < a then upperHalfPlaneSet else lowerHalfPlaneSet) ∧
      (∀ z : unitDisc, h (φ z : ℂ) = h z.1 + 1) ∧
      (∀ z : unitDisc, koenigsFun φ z = h z.1) ∧
      koenigsDom φ = (if 0 < a then upperHalfPlaneSet else lowerHalfPlaneSet) := by
  set τ := HolSelfMap.denjoyWolffPoint φ.toHolMap
  have hτ : ‖τ‖ = 1 := hφ.1.norm_denjoyWolffPoint
  let Cτ := cayleyAtBiholomorph hτ
  let α_uhp : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (Cτ.symm.trans (φ.toBiholomorph_unitDisc haut)).trans Cτ
  obtain ⟨g, hg, _⟩ := Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane α_uhp
  refine QuotientGroup.induction_on g (fun M hM ↦ ?_) hg
  have hM_smul : ∀ w : ℍ, α_uhp w = M • w := fun w ↦ by rw [hM w, UpperHalfPlane.pslMk_smul]
  have htr : (M 0 0 + M 1 1) ^ 2 = 4 := parabolicAut_sl2_trace_sq_eq_four hφ haut rfl hM_smul
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
    (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ)).symm.trans M.prop
  have hm10 : M 1 0 = 0 := by
    by_contra hr
    have htr2 : M 0 0 + M 1 1 = 2 ∨ M 0 0 + M 1 1 = -2 := by
      rcases mul_eq_zero.mp (by linarith : (M 0 0 + M 1 1 - 2) * (M 0 0 + M 1 1 + 2) = 0) with
        h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
    obtain ⟨ε, hε, htr_eq⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ M 0 0 + M 1 1 = 2 * ε :=
      htr2.elim (fun h ↦ ⟨1, by norm_num, by linarith⟩) (fun h ↦ ⟨-1, by norm_num, by linarith⟩)
    let A : Matrix (Fin 2) (Fin 2) ℝ := ε • (M : Matrix (Fin 2) (Fin 2) ℝ)
    let N : Matrix (Fin 2) (Fin 2) ℝ := A - 1
    have hN10 : N 1 0 ≠ 0 := by
      change ε * M 1 0 - 0 ≠ 0; rw [sub_zero]
      exact mul_ne_zero (fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hε; exact zero_ne_one hε) hr
    have hden_lim : Tendsto (fun n : ℕ ↦ ((N 1 0 : ℂ) * I + (N 1 1 : ℂ)) +
        (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((N 1 0 : ℂ) * I + (N 1 1 : ℂ))) := by
      simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    have hden_ne : (N 1 0 : ℂ) * I + (N 1 1 : ℂ) ≠ 0 := fun h0 ↦
      hN10 (by simpa using congrArg Complex.im h0)
    have hnum_lim : Tendsto (fun n : ℕ ↦ ((N 0 0 : ℂ) * I + (N 0 1 : ℂ)) +
        (((n : ℝ)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 ((N 0 0 : ℂ) * I + (N 0 1 : ℂ))) := by
      simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const I)
    let L : ℂ := ((N 0 0 : ℂ) * I + (N 0 1 : ℂ)) / ((N 1 0 : ℂ) * I + (N 1 1 : ℂ))
    have hiter_M : ∀ n : ℕ,
        (Cτ (φ^[n] ⟨0, zero_mem_unitDisc⟩) : ℂ) = ((M ^ n • (⟨I, by simp⟩ : ℍ) : ℍ) : ℂ) := by
      intro n; induction n with
      | zero =>
        have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
        change cayleyAt τ 0 = ((1 • (⟨I, by simp⟩ : ℍ) : ℍ) : ℂ)
        rw [cayleyAt_eq, one_smul]; simp [hτ0]
      | succ k ih =>
        have hstep : Cτ (φ^[k + 1] ⟨0, zero_mem_unitDisc⟩) =
            α_uhp (Cτ (φ^[k] ⟨0, zero_mem_unitDisc⟩)) := by
          rw [Function.iterate_succ_apply']; change _ = Cτ (φ (Cτ.symm (Cτ _)))
          rw [Cτ.symm_apply_apply]
        rw [hstep, hM_smul, pow_succ', mul_smul]
        exact congrArg (fun x : ℍ ↦ ((M • x : ℍ) : ℂ)) (UpperHalfPlane.ext ih)
    have hlim_M : Tendsto (fun n : ℕ ↦ (Cτ (φ^[n] ⟨0, zero_mem_unitDisc⟩) : ℂ)) atTop (𝓝 L) := by
      refine (hnum_lim.div hden_lim hden_ne).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn))
      have hε0 : ε ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hε; exact zero_ne_one hε
      have hMpow := sl2_parabolic_pow_eq M ε hε htr_eq n
      dsimp only
      rw [hiter_M n, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self_apply]
      have hMn : ∀ i j, (M ^ n) i j = ((M : Matrix (Fin 2) (Fin 2) ℝ) ^ n) i j := fun _ _ ↦ rfl
      rw [hMn 0 0, hMn 0 1, hMn 1 0, hMn 1 1, hMpow]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply,
        smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_add, sub_zero]
      let K : ℂ := ((ε ^ n : ℝ) : ℂ) * (n : ℂ)
      have hK0 : K ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero n hε0)) hnC
      have hnum_eq : ((ε ^ n * (1 + (n : ℝ) * (ε * M 0 0 - 1)) : ℝ) : ℂ) * I +
          ((ε ^ n * ((n : ℝ) * (ε * M 0 1)) : ℝ) : ℂ) =
          K * (((N 0 0 : ℂ) * I + (N 0 1 : ℂ)) + (((n : ℝ)⁻¹ : ℝ) : ℂ) * I) := by
        dsimp only [K, N, A]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fin.isValue, ↓reduceIte, zero_ne_one]
        push_cast; field_simp [hnC]; ring
      have hden_eq : ((ε ^ n * ((n : ℝ) * (ε * M 1 0)) : ℝ) : ℂ) * I +
          ((ε ^ n * (1 + (n : ℝ) * (ε * M 1 1 - 1)) : ℝ) : ℂ) =
          K * (((N 1 0 : ℂ) * I + (N 1 1 : ℂ)) + (((n : ℝ)⁻¹ : ℝ) : ℂ)) := by
        dsimp only [K, N, A]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fin.isValue, ↓reduceIte, one_ne_zero]
        push_cast; field_simp [hnC]; ring
      rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hK0]; rfl
    obtain ⟨n, hn1, hn2⟩ := ((hlim_M.norm.eventually (Iio_mem_nhds (lt_add_one ‖L‖))).and
      ((norm_cayleyAt_tendsto_atTop hτ
        (hφ.1.tendsto_iterate ⟨0, zero_mem_unitDisc⟩)).eventually_gt_atTop (‖L‖ + 1))).exists
    change ‖cayleyAt τ ((φ^[n] ⟨0, zero_mem_unitDisc⟩ : unitDisc) : ℂ)‖ < ‖L‖ + 1 at hn1
    change ‖L‖ + 1 < ‖cayleyAt τ ((φ^[n] ⟨0, zero_mem_unitDisc⟩ : unitDisc) : ℂ)‖ at hn2
    linarith
  have hm_eq : M 0 0 = M 1 1 := by
    rw [hm10, mul_zero, sub_zero] at hdet
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination htr - 4 * hdet))
  have hm11_sq : M 1 1 ^ 2 = 1 := by rw [hm10, mul_zero, sub_zero, hm_eq, ← sq] at hdet; exact hdet
  have hm11_ne : M 1 1 ≠ 0 :=
    fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hm11_sq; exact zero_ne_one hm11_sq
  let b : ℝ := M 0 1 / M 1 1
  have hshift_C : ∀ z : unitDisc, cayleyAt τ (φ z : ℂ) = cayleyAt τ z.1 + (b : ℂ) := fun z ↦ by
    have h1 := congrArg (fun x : ℍ ↦ (x : ℂ)) (hM_smul (Cτ z))
    have h2 : (α_uhp (Cτ z) : ℂ) = cayleyAt τ (φ z : ℂ) := by
      change (Cτ (φ (Cτ.symm (Cτ z))) : ℂ) = _; rw [Cτ.symm_apply_apply]; rfl
    rw [h2, UpperHalfPlane.coe_specialLinearGroup_apply] at h1
    simp only [Algebra.algebraMap_self_apply] at h1
    rw [h1, hm10, hm_eq]
    change ((M 1 1 : ℂ) * cayleyAt τ z.1 + (M 0 1 : ℂ)) / (0 * cayleyAt τ z.1 + (M 1 1 : ℂ)) = _
    push_cast [b]; field_simp [Complex.ofReal_ne_zero.mpr hm11_ne]; ring
  have hb_ne : b ≠ 0 := fun hb0 ↦ (UnivalentSelfMap.toHolMap_ne_one_iff.mp hφ.1.ne_one) <| by
    ext z; exact (bijOn_cayleyAt hτ).injOn (φ z).2 z.2
      (by rw [hshift_C z, hb0, Complex.ofReal_zero, add_zero]; rfl)
  let a : ℝ := b⁻¹
  have ha_ne : a ≠ 0 := inv_ne_zero hb_ne
  let h : ℂ → ℂ := fun z ↦ I * (a : ℂ) * (τ + z) / (τ - z)
  have hh_eq : ∀ z : ℂ, h z = (a : ℂ) * cayleyAt τ z := fun z ↦ by
    dsimp only [h]; rw [cayleyAt_eq]; ring
  have hinter : ∀ z : unitDisc, h (φ z : ℂ) = h z.1 + 1 := fun z ↦ by
    rw [hh_eq, hh_eq, hshift_C z, mul_add, ← Complex.ofReal_mul, inv_mul_cancel₀ hb_ne,
      Complex.ofReal_one]
  have hh0_re : (h 0).re = 0 := by
    have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
    rw [hh_eq, cayleyAt_eq]; simp [hτ0]
  have hh_diff : DifferentiableOn ℂ h unitDisc :=
    ((differentiableOn_cayleyAt hτ).const_mul (a : ℂ)).congr fun z _ ↦ hh_eq z
  by_cases ha_pos : 0 < a
  · have hbij : Set.BijOn h unitDisc upperHalfPlaneSet := by
      have ha_scale : Set.BijOn (fun w : ℂ ↦ (a : ℂ) * w) upperHalfPlaneSet upperHalfPlaneSet :=
        ⟨fun w hw ↦ by simpa [mem_upperHalfPlaneSet_iff] using mul_pos ha_pos hw,
          fun _ _ _ _ heq ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha_ne) heq,
          fun w hw ↦ ⟨(a⁻¹ : ℝ) * w,
            by simpa [mem_upperHalfPlaneSet_iff] using mul_pos (inv_pos.mpr ha_pos) hw,
            by dsimp only; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha_ne,
              Complex.ofReal_one, one_mul]⟩⟩
      exact (ha_scale.comp (bijOn_cayleyAt hτ)).congr fun z _ ↦ (hh_eq z).symm
    let hM_map : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi :=
      fun z ↦ ⟨h z.1, hbij.mapsTo z.2⟩
    have hMod_pos : IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) hM_map
        (horizStripShift (Ioi 0) isOpen_Ioi 1) :=
      ⟨mdifferentiable_unitDisc_mk hh_diff hbij.mapsTo,
        fun z₁ z₂ heq ↦ Subtype.ext (hbij.injOn z₁.2 z₂.2 (congrArg Subtype.val heq)),
        fun z ↦ Subtype.ext (hinter z),
        eq_univ_of_forall fun w ↦ mem_iUnion.mpr ⟨0, let ⟨z, hz, hw⟩ := hbij.surjOn w.2
          ⟨hM_map ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, Subtype.ext hw⟩⟩⟩
    obtain ⟨hsign, hkoen⟩ := koenigsFun_eq_of_normalized_model_upperHalfPlane hMod_pos hh0_re
    refine ⟨a, ha_ne, ⟨fun _ ↦ hsign, fun _ ↦ ha_pos⟩, ?_, hinter, hkoen, ?_⟩
    · simpa [ite_eq_left ha_pos] using hbij
    · rw [ite_eq_left ha_pos, koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign]
  · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha_ne
    have hbij : Set.BijOn h unitDisc lowerHalfPlaneSet := by
      have ha_scale : Set.BijOn (fun w : ℂ ↦ (a : ℂ) * w) upperHalfPlaneSet lowerHalfPlaneSet :=
        ⟨fun w hw ↦ by simpa [mem_lowerHalfPlaneSet_iff] using mul_neg_of_neg_of_pos ha_neg hw,
          fun _ _ _ _ heq ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha_ne) heq,
          fun w hw ↦ ⟨(a⁻¹ : ℝ) * w,
            by simpa [mem_upperHalfPlaneSet_iff] using
              mul_pos_of_neg_of_neg (inv_lt_zero.mpr ha_neg) hw,
            by dsimp only; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha_ne,
              Complex.ofReal_one, one_mul]⟩⟩
      exact (ha_scale.comp (bijOn_cayleyAt hτ)).congr fun z _ ↦ (hh_eq z).symm
    let hM_map : unitDisc → horizStripOpen (Iio (0 : ℝ)) isOpen_Iio :=
      fun z ↦ ⟨h z.1, hbij.mapsTo z.2⟩
    have hMod_neg : IsHolomorphicModel φ (horizStripOpen (Iio (0 : ℝ)) isOpen_Iio) hM_map
        (horizStripShift (Iio 0) isOpen_Iio 1) :=
      ⟨mdifferentiable_unitDisc_mk hh_diff hbij.mapsTo,
        fun z₁ z₂ heq ↦ Subtype.ext (hbij.injOn z₁.2 z₂.2 (congrArg Subtype.val heq)),
        fun z ↦ Subtype.ext (hinter z),
        eq_univ_of_forall fun w ↦ mem_iUnion.mpr ⟨0, let ⟨z, hz, hw⟩ := hbij.surjOn w.2
          ⟨hM_map ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, Subtype.ext hw⟩⟩⟩
    obtain ⟨hsign, hkoen⟩ := koenigsFun_eq_of_normalized_model_lowerHalfPlane hMod_neg hh0_re
    refine ⟨a, ha_ne, ⟨fun hp ↦ absurd hp ha_pos, fun ht ↦ absurd (hsign.symm.trans ht)
        Bool.false_ne_true⟩, ?_, hinter, hkoen, ?_⟩
    · simpa [ite_eq_right ha_pos] using hbij
    · rw [ite_eq_right ha_pos, koenigsDom_eq_lowerHalfPlaneSet_of_isAutomorphism hφ haut hsign]

/-- **Theorem `\label{Thm:general}` for parabolic automorphisms (`EX_parab-autom`)**:
when `canonicalHalfPlaneSign φ = true`, `discCentralizer φ` is in bijection with the full
centralizer `riemannCentralizer (w ↦ w + 1)` on `upperHalfPlaneOpen`. -/
def discCentralizerEquivRiemannCentralizerUHP {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) :
    discCentralizer φ ≃
      riemannCentralizer (RiemannUnivalentSelfMap.ofBiholomorph
        (horizStripShift (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) 1)) :=
  let hM := isHolomorphicModel_koenigs_of_isNonElliptic hφ.1
  let e1 := discCentralizerEquivRiemannCentralizer hM
  let R := riemannCentralizer (RiemannUnivalentSelfMap.ofBiholomorph
    (horizStripShift (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) 1))
  let hsub : ∀ g : R, g.1 '' Set.range (fun z ↦ ⟨koenigsFun φ z,
      koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩) ⊆
      Set.range (fun z ↦ ⟨koenigsFun φ z,
        koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩) := by
    rintro g _ ⟨w, _, rfl⟩
    have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
    have hw : (g.1 w : ℂ) ∈ koenigsDom φ := by
      rw [hdom, mem_upperHalfPlaneSet_iff, ← Set.mem_Ioi]
      have hI := canonicalModelInterval_eq_Ioi_of_upper hφ
        (isPositiveHyperbolicStep_of_isParabolic_isAutomorphism hφ haut)
        ((canonicalHalfPlaneSign_eq_true_iff φ).mp hsign)
      rw [← hI]; exact (g.1 w).2
    obtain ⟨z, hz⟩ := hw; exact ⟨z, Subtype.ext hz⟩
  e1.trans ⟨Subtype.val, fun g ↦ ⟨g, hsub g⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end CanonicalModelAut

/-! ### Quotient Homomorphism and Congruence (`EX_parab-autom`, `RM_quotient`) -/

section QuotientHomomorphism

lemma isAutomorphism_conj_of {φ : UnivalentSelfMap unitDisc} (haut : φ.IsAutomorphism) :
    (conjUnivalentSelfMap φ).IsAutomorphism := fun w ↦ by
  obtain ⟨z, hz⟩ := haut ⟨starRingEnd ℂ w.1, conj_mem_unitDisc_iff.mpr w.2⟩
  refine ⟨⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩, Subtype.ext ?_⟩
  simp only [conjUnivalentSelfMap_apply, conj_conj]
  simpa using congrArg (starRingEnd ℂ) (congrArg Subtype.val hz)

lemma autInv_conjUnivalentSelfMap {φ : UnivalentSelfMap unitDisc}
    (haut : φ.IsAutomorphism) :
    conjUnivalentSelfMap (UnivalentSelfMap.autInv isOpen_unitDisc haut) =
      UnivalentSelfMap.autInv isOpen_unitDisc (isAutomorphism_conj_of haut) := by
  have h1 : conjUnivalentSelfMap (UnivalentSelfMap.autInv isOpen_unitDisc haut) *
      conjUnivalentSelfMap φ = 1 := by
    rw [← conjUnivalentSelfMap_mul, UnivalentSelfMap.autInv_mul isOpen_unitDisc haut,
      conjUnivalentSelfMap_one]
  calc conjUnivalentSelfMap (UnivalentSelfMap.autInv isOpen_unitDisc haut)
      = conjUnivalentSelfMap (UnivalentSelfMap.autInv isOpen_unitDisc haut) *
          (conjUnivalentSelfMap φ *
            UnivalentSelfMap.autInv isOpen_unitDisc (isAutomorphism_conj_of haut)) := by
          rw [UnivalentSelfMap.mul_autInv, mul_one]
    _ = (conjUnivalentSelfMap (UnivalentSelfMap.autInv isOpen_unitDisc haut) *
          conjUnivalentSelfMap φ) *
          UnivalentSelfMap.autInv isOpen_unitDisc (isAutomorphism_conj_of haut) :=
          (mul_assoc _ _ _).symm
    _ = UnivalentSelfMap.autInv isOpen_unitDisc (isAutomorphism_conj_of haut) := by
          rw [h1, one_mul]

private lemma conjUnivalentSelfMap_zpowAut {φ : UnivalentSelfMap unitDisc}
    (haut : φ.IsAutomorphism) (k : ℤ) :
    conjUnivalentSelfMap (UnivalentSelfMap.zpowAut isOpen_unitDisc haut k) =
      UnivalentSelfMap.zpowAut isOpen_unitDisc (isAutomorphism_conj_of haut) k := by
  have hpow : ∀ (a : UnivalentSelfMap unitDisc) (n : ℕ),
      conjUnivalentSelfMap (a ^ n) = conjUnivalentSelfMap a ^ n := fun a n ↦ by
    induction n with
    | zero => simp [conjUnivalentSelfMap_one]
    | succ m ih => rw [pow_succ, conjUnivalentSelfMap_mul, ih, pow_succ]
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, UnivalentSelfMap.zpowAut_natCast,
      UnivalentSelfMap.zpowAut_natCast, hpow]
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      UnivalentSelfMap.zpowAut_neg_natCast, UnivalentSelfMap.zpowAut_neg_natCast,
      hpow, autInv_conjUnivalentSelfMap]

lemma zpowAut_mem_discCentralizer {φ : UnivalentSelfMap unitDisc}
    (haut : φ.IsAutomorphism) (k : ℤ) :
    UnivalentSelfMap.zpowAut isOpen_unitDisc haut k ∈ discCentralizer φ := by
  rw [mem_discCentralizer_iff]
  have hinv : φ * UnivalentSelfMap.autInv isOpen_unitDisc haut =
      UnivalentSelfMap.autInv isOpen_unitDisc haut * φ := by
    rw [UnivalentSelfMap.mul_autInv, UnivalentSelfMap.autInv_mul]
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, UnivalentSelfMap.zpowAut_natCast]; exact (Commute.refl φ).pow_right n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, UnivalentSelfMap.zpowAut_neg_natCast]
    exact Commute.pow_right hinv (n + 1)

private lemma zpowAut_comm_of_mem_discCentralizer {φ : UnivalentSelfMap unitDisc}
    (haut : φ.IsAutomorphism) {ψ : UnivalentSelfMap unitDisc}
    (hψ : ψ ∈ discCentralizer φ) (k : ℤ) :
    UnivalentSelfMap.zpowAut isOpen_unitDisc haut k * ψ =
      ψ * UnivalentSelfMap.zpowAut isOpen_unitDisc haut k := by
  have hcomm : φ * ψ = ψ * φ := mem_discCentralizer_iff.mp hψ
  have hinv : UnivalentSelfMap.autInv isOpen_unitDisc haut * ψ =
      ψ * UnivalentSelfMap.autInv isOpen_unitDisc haut := by
    calc UnivalentSelfMap.autInv isOpen_unitDisc haut * ψ
        = UnivalentSelfMap.autInv isOpen_unitDisc haut *
            (ψ * (φ * UnivalentSelfMap.autInv isOpen_unitDisc haut)) := by
            rw [UnivalentSelfMap.mul_autInv, mul_one]
      _ = UnivalentSelfMap.autInv isOpen_unitDisc haut *
            ((φ * ψ) * UnivalentSelfMap.autInv isOpen_unitDisc haut) := by rw [hcomm, mul_assoc]
      _ = (UnivalentSelfMap.autInv isOpen_unitDisc haut * φ) * ψ *
            UnivalentSelfMap.autInv isOpen_unitDisc haut := by simp only [mul_assoc]
      _ = ψ * UnivalentSelfMap.autInv isOpen_unitDisc haut := by
            rw [UnivalentSelfMap.autInv_mul, one_mul]
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, UnivalentSelfMap.zpowAut_natCast]
    exact Commute.pow_left hcomm n
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega, UnivalentSelfMap.zpowAut_neg_natCast]
    exact Commute.pow_left hinv (n + 1)

private lemma parabAutQuotientUpper_aux {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) (ψ : discCentralizer φ) :
    ∃ f : unitDiscFixZero,
      ∀ w (hw : w ∈ upperHalfPlaneSet), ∀ z : unitDisc, koenigsFun φ z = w →
        (f.1 ⟨expTwoPiI w, expTwoPiI_mem_unitDisc_iff.mpr hw⟩ : ℂ) =
          expTwoPiI (koenigsFun φ (ψ.1 z)) := by
  have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
  obtain ⟨g, hg_diff, hg_inj, hg_maps, hg_per, _, hg_eq⟩ :=
    exists_uhp_map_of_mem_discCentralizer_upper hφ hpos hsign ψ.2
  obtain ⟨f, hf_diff, hf_inj, hf0, hf_eq, -, -, -⟩ :=
    exists_univalent_unitDisc_comp_expTwoPiI hg_diff hg_inj hg_per
  have hf_maps : MapsTo f unitDisc unitDisc := fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hne
    · simp [hf0]
    · have hp : z ∈ puncturedDisc := ⟨hz, hne⟩
      rw [← image_expTwoPiI_upperHalfPlaneSet] at hp
      obtain ⟨w, hw, rfl⟩ := hp; rw [← hf_eq w hw]
      exact expTwoPiI_mem_unitDisc_iff.mpr (hg_maps hw)
  refine ⟨⟨UnivalentMap.mkOfMapsTo hf_diff hf_maps hf_inj, Subtype.ext hf0⟩, fun w hw z hzw ↦ ?_⟩
  change f (expTwoPiI w) = expTwoPiI (koenigsFun φ (ψ.1 z))
  rw [← hf_eq w hw, hg_eq z, hzw]

private def parabAutQuotientUpper {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) : discCentralizer φ →* unitDiscFixZero where
  toFun ψ := (parabAutQuotientUpper_aux hφ haut hsign ψ).choose
  map_one' := by
    apply Subtype.ext; apply UnivalentMap.ext; intro z; apply Subtype.ext
    have hsp := (parabAutQuotientUpper_aux hφ haut hsign 1).choose_spec
    have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
    let q := (parabAutQuotientUpper_aux hφ haut hsign 1).choose.1
    have heq := eqOn_unitDisc_of_comp_expTwoPiI_eq (g := id)
      (f₁ := (q : UnivalentSelfMap unitDisc).toComplexFun) (f₂ := id)
      (by
        rw [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]
        exact congrArg Subtype.val ((parabAutQuotientUpper_aux hφ haut hsign 1).choose.2))
      rfl (fun w hw ↦ ?_) (fun _ _ ↦ rfl) z.2
    · rw [← UnivalentMap.toComplexFun_apply_of_mem _ z.2]
      exact heq
    · obtain ⟨u, hu⟩ : w ∈ koenigsDom φ := hdom ▸ hw
      change expTwoPiI w = (q : UnivalentSelfMap unitDisc).toComplexFun (expTwoPiI w)
      rw [UnivalentMap.toComplexFun_apply_of_mem _ (expTwoPiI_mem_unitDisc_iff.mpr hw),
        hsp w hw u hu]
      simp [hu]
  map_mul' ψ₁ ψ₂ := by
    classical
    apply Subtype.ext; apply UnivalentMap.ext; intro z; apply Subtype.ext
    let f₁ := (parabAutQuotientUpper_aux hφ haut hsign ψ₁).choose
    let f₂ := (parabAutQuotientUpper_aux hφ haut hsign ψ₂).choose
    let f₁₂ := (parabAutQuotientUpper_aux hφ haut hsign (ψ₁ * ψ₂)).choose
    have h1 := (parabAutQuotientUpper_aux hφ haut hsign ψ₁).choose_spec
    have h2 := (parabAutQuotientUpper_aux hφ haut hsign ψ₂).choose_spec
    have h12 := (parabAutQuotientUpper_aux hφ haut hsign (ψ₁ * ψ₂)).choose_spec
    have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
    let g : ℂ → ℂ := fun w ↦ if hw : w ∈ upperHalfPlaneSet then
      koenigsFun φ ((ψ₁ * ψ₂).1 (hdom ▸ hw).choose) else 0
    have heq := eqOn_unitDisc_of_comp_expTwoPiI_eq (g := g)
      (f₁ := (f₁₂.1 : UnivalentSelfMap unitDisc).toComplexFun)
      (f₂ := (f₁.1 * f₂.1 : UnivalentSelfMap unitDisc).toComplexFun)
      (by
        rw [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]
        exact congrArg Subtype.val f₁₂.2)
      (by
        rw [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]
        change ((f₁.1 * f₂.1) ⟨0, zero_mem_unitDisc⟩ : ℂ) = 0
        rw [UnivalentSelfMap.mul_apply, f₂.2, congrArg Subtype.val f₁.2])
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) z.2
    · rw [← UnivalentMap.toComplexFun_apply_of_mem _ z.2,
        ← UnivalentMap.toComplexFun_apply_of_mem _ z.2]
      exact heq
    · have hu := (hdom ▸ hw).choose_spec
      change expTwoPiI (g w) = (f₁₂.1 : UnivalentSelfMap unitDisc).toComplexFun (expTwoPiI w)
      dsimp only [g]
      rw [dite_eq_left hw, UnivalentMap.toComplexFun_apply_of_mem _
        (expTwoPiI_mem_unitDisc_iff.mpr hw), h12 w hw _ hu]
    · let u₀ := (hdom ▸ hw).choose
      have hu : koenigsFun φ u₀ = w := (hdom ▸ hw).choose_spec
      have hψ₂_mem : koenigsFun φ (ψ₂.1 u₀) ∈ upperHalfPlaneSet := by
        rw [← hdom]; exact ⟨ψ₂.1 u₀, rfl⟩
      change expTwoPiI (g w) =
        ((f₁.1 * f₂.1) : UnivalentSelfMap unitDisc).toComplexFun (expTwoPiI w)
      dsimp only [g]
      rw [dite_eq_left hw, UnivalentMap.toComplexFun_apply_of_mem _
        (expTwoPiI_mem_unitDisc_iff.mpr hw), UnivalentSelfMap.mul_apply]
      have hpt : f₂.1 ⟨expTwoPiI w, expTwoPiI_mem_unitDisc_iff.mpr hw⟩ =
          ⟨expTwoPiI (koenigsFun φ (ψ₂.1 u₀)), expTwoPiI_mem_unitDisc_iff.mpr hψ₂_mem⟩ :=
        Subtype.ext (h2 w hw _ hu)
      rw [hpt, h1 _ hψ₂_mem (ψ₂.1 u₀) rfl]; rfl

private lemma parabAutQuotientUpper_apply_expTwoPiI {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) (ψ : discCentralizer φ)
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) {z : unitDisc} (hzw : koenigsFun φ z = w) :
    ((parabAutQuotientUpper hφ haut hsign ψ).1
      ⟨expTwoPiI w, expTwoPiI_mem_unitDisc_iff.mpr (mem_upperHalfPlaneSet_iff.mp hw)⟩ : ℂ) =
      expTwoPiI (koenigsFun φ (ψ.1 z)) :=
  (parabAutQuotientUpper_aux hφ haut hsign ψ).choose_spec w hw z hzw

/-- **Example `\label{EX_parab-autom}` (quotient semigroup homomorphism)**: the natural monoid
homomorphism `parabAutQuotientMap : discCentralizer φ →* unitDiscFixZero`. When
`canonicalHalfPlaneSign φ = true`, `f_ψ(exp (2π i w)) = exp (2π i (h(ψ(h⁻¹ w))))` for
`w ∈ upperHalfPlaneSet` and `f_ψ(0) = 0`. -/
def parabAutQuotientMap {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism) :
    discCentralizer φ →* unitDiscFixZero :=
  if hsign : canonicalHalfPlaneSign φ = true then
    parabAutQuotientUpper hφ haut hsign
  else
    have hs := Bool.eq_false_iff.mpr hsign
    have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
    conjUnitDiscFixZeroHom.comp
      ((parabAutQuotientUpper (isParabolic_conj_iff.mpr hφ) (isAutomorphism_conj_of haut)
        (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).1).comp
          (conjCentHom φ))

lemma parabAutQuotientMap_coe_of_ne_true {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ ≠ true) (ψ : discCentralizer φ) :
    ((parabAutQuotientMap hφ haut ψ).1 : UnivalentSelfMap unitDisc) =
      conjUnivalentSelfMap
        ((parabAutQuotientMap (isParabolic_conj_iff.mpr hφ) (isAutomorphism_conj_of haut)
          ⟨conjUnivalentSelfMap ψ.1, mem_discCentralizer_conj_iff.mp ψ.2⟩).1 :
            UnivalentSelfMap unitDisc) := by
  have hs := Bool.eq_false_iff.mpr hsign
  have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
  have hsign_conj := (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).1
  have h1 : parabAutQuotientMap hφ haut =
      conjUnitDiscFixZeroHom.comp
        ((parabAutQuotientUpper (isParabolic_conj_iff.mpr hφ) (isAutomorphism_conj_of haut)
          hsign_conj).comp (conjCentHom φ)) := by
    dsimp only [parabAutQuotientMap]; rw [dite_eq_right hsign]
  have h2 : parabAutQuotientMap (isParabolic_conj_iff.mpr hφ) (isAutomorphism_conj_of haut) =
      parabAutQuotientUpper (isParabolic_conj_iff.mpr hφ) (isAutomorphism_conj_of haut)
        hsign_conj := by
    dsimp only [parabAutQuotientMap]; rw [dite_eq_left hsign_conj]
  rw [h1, h2]; rfl

/-- Explicit exponential intertwining formula for `parabAutQuotientMap` in the upper half-plane
case (`canonicalHalfPlaneSign φ = true`). -/
theorem parabAutQuotientMap_apply_expTwoPiI {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) (ψ : discCentralizer φ)
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) {z : unitDisc} (hzw : koenigsFun φ z = w) :
    ((parabAutQuotientMap hφ haut ψ).1 ⟨expTwoPiI w, expTwoPiI_mem_unitDisc_iff.mpr hw⟩ : ℂ) =
      expTwoPiI (koenigsFun φ (ψ.1 z)) := by
  have heq : parabAutQuotientMap hφ haut = parabAutQuotientUpper hφ haut hsign := by
    dsimp only [parabAutQuotientMap]; rw [dite_eq_left hsign]
  rw [heq]
  exact parabAutQuotientUpper_apply_expTwoPiI hφ haut hsign ψ hw hzw

private lemma starRingEnd_expTwoPiI (w : ℂ) :
    starRingEnd ℂ (expTwoPiI w) = expTwoPiI (-starRingEnd ℂ w) := by
  rw [expTwoPiI_apply, expTwoPiI_apply, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, map_ofNat, Complex.conj_I]; ring

/-- Explicit exponential intertwining formula for `parabAutQuotientMap` in the lower half-plane
case (`canonicalHalfPlaneSign φ = false`). -/
theorem parabAutQuotientMap_apply_expTwoPiI_lower {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = false) (ψ : discCentralizer φ)
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) {z : unitDisc} (hzw : koenigsFun φ z = -w) :
    ((parabAutQuotientMap hφ haut ψ).1 ⟨expTwoPiI w, expTwoPiI_mem_unitDisc_iff.mpr hw⟩ : ℂ) =
      expTwoPiI (-(koenigsFun φ (ψ.1 z))) := by
  have hf : ¬ canonicalHalfPlaneSign φ = true := by rw [hsign]; simp
  have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
  have hc := (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hsign).2
  have heq : parabAutQuotientMap hφ haut ψ =
      conjUnitDiscFixZeroHom (parabAutQuotientUpper (isParabolic_conj_iff.mpr hφ)
        (isAutomorphism_conj_of haut)
        (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hsign).1 (conjCentHom φ ψ))
          := by
    dsimp only [parabAutQuotientMap]; rw [dite_eq_right hf]; rfl
  rw [heq]
  dsimp only [conjUnitDiscFixZeroHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [conjUnivalentSelfMap_apply]
  let u : ℂ := -starRingEnd ℂ w
  have hu : u ∈ upperHalfPlaneSet := by change 0 < (-starRingEnd ℂ w).im; simpa using hw
  have hpt : (⟨starRingEnd ℂ (expTwoPiI w), conj_mem_unitDisc_iff.mpr
      (expTwoPiI_mem_unitDisc_iff.mpr hw)⟩ : unitDisc) =
      ⟨expTwoPiI u, expTwoPiI_mem_unitDisc_iff.mpr (mem_upperHalfPlaneSet_iff.mp hu)⟩ :=
    Subtype.ext (starRingEnd_expTwoPiI w)
  let z' : unitDisc := ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩
  have hkz' : koenigsFun (conjUnivalentSelfMap φ) z' = u := by
    rw [hc z']; simp [z', hzw, u]
  rw [hpt, parabAutQuotientUpper_apply_expTwoPiI (isParabolic_conj_iff.mpr hφ)
    (isAutomorphism_conj_of haut)
    (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hsign).1
    (conjCentHom φ ψ) hu hkz', hc, starRingEnd_expTwoPiI]
  congr 2; simp only [conjCentHom, MonoidHom.coe_mk, OneHom.coe_mk, conjUnivalentSelfMap_apply,
    z', Subtype.eta, conj_conj]

private lemma parabAutQuotientUpper_surjective {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) :
    Function.Surjective (parabAutQuotientUpper hφ haut hsign) := by
  intro f
  have hf0 : f.1.toComplexFun 0 = 0 := by
    rw [f.1.toComplexFun_apply_of_mem zero_mem_unitDisc, congrArg Subtype.val f.2]
  obtain ⟨F, hF_diff, hF_inj, hF_per, hF_eq, -⟩ :=
    exists_univalent_upperHalfPlane_periodic_of_unitDisc
      f.1.differentiableOn_toComplexFun f.1.injOn_toComplexFun hf0
  have hF_maps : MapsTo F upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦ by
    rw [mem_upperHalfPlaneSet_iff, ← expTwoPiI_mem_unitDisc_iff, ← hF_eq w hw]
    exact f.1.mapsTo_toComplexFun (expTwoPiI_mem_unitDisc_iff.mpr hw)
  have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
  let hC := discToComplexFun (koenigsFun φ)
  have hCm : MapsTo hC unitDisc (koenigsDom φ) :=
    fun z hz ↦ (koenigsDom_eq_image_discToComplexFun φ).symm ▸ ⟨z, hz, rfl⟩
  have himg {z} (hz : z ∈ unitDisc) : F (hC z) ∈ hC '' unitDisc :=
    koenigsDom_eq_image_discToComplexFun φ ▸ hdom ▸ hF_maps (hdom ▸ hCm hz)
  let ψ : UnivalentSelfMap unitDisc := UnivalentMap.mkOfMapsTo
    ((differentiableOn_invFunOn_koenigsFun φ).comp
      (hF_diff.comp (differentiableOn_discToComplexFun_koenigsFun φ)
        (fun _ hz ↦ hdom ▸ hCm hz)) fun _ hz ↦ hdom ▸ hF_maps (hdom ▸ hCm hz))
    (fun _ hz ↦ Function.invFunOn_mem (himg hz))
    (fun _ hz₁ _ hz₂ hEq ↦ injOn_discToComplexFun_koenigsFun φ hz₁ hz₂ <|
      hF_inj (hdom ▸ hCm hz₁) (hdom ▸ hCm hz₂) <|
        (Function.invFunOn_eq (himg hz₁)).symm.trans <|
          (congrArg hC hEq).trans (Function.invFunOn_eq (himg hz₂)))
  have hψ_koen : ∀ z : unitDisc, koenigsFun φ (ψ z) = F (koenigsFun φ z) := fun z ↦ by
    rw [← discToComplexFun_apply (koenigsFun φ)]
    exact (Function.invFunOn_eq (himg z.2)).trans (congrArg F (discToComplexFun_apply _ z))
  have hψ_cent : ψ ∈ discCentralizer φ := mem_discCentralizer_iff_forall.mpr fun z ↦
    koenigsFun_injective φ <| by
      rw [koenigsFun_intertwine_of_isNonElliptic hφ.1, hψ_koen z, hψ_koen (φ z),
        koenigsFun_intertwine_of_isNonElliptic hφ.1, hF_per _ (hdom ▸ ⟨z, rfl⟩)]
  refine ⟨⟨ψ, hψ_cent⟩, Subtype.ext <| UnivalentMap.ext fun z ↦ Subtype.ext ?_⟩
  have heq := eqOn_unitDisc_of_comp_expTwoPiI_eq (g := F)
    (f₁ := ((parabAutQuotientUpper hφ haut hsign ⟨ψ, hψ_cent⟩).1 :
      UnivalentSelfMap unitDisc).toComplexFun)
    (f₂ := f.1.toComplexFun)
    (by
      rw [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]
      exact congrArg Subtype.val (parabAutQuotientUpper hφ haut hsign ⟨ψ, hψ_cent⟩).2)
    hf0 (fun w hw ↦ ?_) (fun w hw ↦ (hF_eq w hw).symm) z.2
  · rw [← UnivalentMap.toComplexFun_apply_of_mem _ z.2,
      ← UnivalentMap.toComplexFun_apply_of_mem _ z.2]
    exact heq
  · obtain ⟨u, hu⟩ : w ∈ koenigsDom φ := hdom ▸ hw
    rw [UnivalentMap.toComplexFun_apply_of_mem _ (expTwoPiI_mem_unitDisc_iff.mpr hw),
      parabAutQuotientUpper_apply_expTwoPiI hφ haut hsign ⟨ψ, hψ_cent⟩ hw hu,
      hψ_koen u, hu]

/-- **Example `\label{EX_parab-autom}` (surjectivity)**: `parabAutQuotientMap` is surjective
onto `unitDiscFixZero`. -/
theorem parabAutQuotientMap_surjective {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism) :
    Function.Surjective (parabAutQuotientMap hφ haut) := by
  by_cases hsign : canonicalHalfPlaneSign φ = true
  · dsimp only [parabAutQuotientMap]; rw [dite_eq_left hsign]
    exact parabAutQuotientUpper_surjective hφ haut hsign
  · have hs := Bool.eq_false_iff.mpr hsign
    have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
    have heq : parabAutQuotientMap hφ haut =
        conjUnitDiscFixZeroHom.comp
          ((parabAutQuotientUpper (isParabolic_conj_iff.mpr hφ) (isAutomorphism_conj_of haut)
            (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).1).comp
              (conjCentHom φ)) := by
      dsimp only [parabAutQuotientMap]; rw [dite_eq_right hsign]
    rw [heq]; intro f
    obtain ⟨ψ', hψ'⟩ := parabAutQuotientUpper_surjective (isParabolic_conj_iff.mpr hφ)
      (isAutomorphism_conj_of haut)
      (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).1
      (conjUnitDiscFixZeroHom f)
    have hmem : conjUnivalentSelfMap ψ'.1 ∈ discCentralizer φ := by
      simpa [conjUnivalentSelfMap_conj] using mem_discCentralizer_conj_iff.mp ψ'.2
    refine ⟨⟨conjUnivalentSelfMap ψ'.1, hmem⟩, ?_⟩
    simp only [MonoidHom.comp_apply]
    have hc : conjCentHom φ ⟨conjUnivalentSelfMap ψ'.1, hmem⟩ = ψ' :=
      Subtype.ext (conjUnivalentSelfMap_conj ψ'.1)
    rw [hc, hψ', conjUnitDiscFixZeroHom_involutive f]

private lemma parabAutQuotientUpper_zpowAut {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) (k : ℤ) :
    parabAutQuotientUpper hφ haut hsign
      ⟨UnivalentSelfMap.zpowAut isOpen_unitDisc haut k, zpowAut_mem_discCentralizer haut k⟩ =
        1 := by
  apply Subtype.ext; apply UnivalentMap.ext; intro z; apply Subtype.ext
  have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
  let q := (parabAutQuotientUpper hφ haut hsign
    ⟨UnivalentSelfMap.zpowAut isOpen_unitDisc haut k, zpowAut_mem_discCentralizer haut k⟩).1
  have heq := eqOn_unitDisc_of_comp_expTwoPiI_eq (g := fun w ↦ w + (k : ℂ))
    (f₁ := (q : UnivalentSelfMap unitDisc).toComplexFun)
    (f₂ := (1 : UnivalentSelfMap unitDisc).toComplexFun)
    (by
      rw [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]
      exact congrArg Subtype.val (parabAutQuotientUpper hφ haut hsign
        ⟨UnivalentSelfMap.zpowAut isOpen_unitDisc haut k, zpowAut_mem_discCentralizer haut k⟩).2)
    ((1 : UnivalentSelfMap unitDisc).toComplexFun_apply_of_mem zero_mem_unitDisc)
    (fun w hw ↦ ?_) (fun w hw ↦ by
      rw [expTwoPiI_add_int, (1 : UnivalentSelfMap unitDisc).toComplexFun_apply_of_mem
        (expTwoPiI_mem_unitDisc_iff.mpr hw)]; rfl) z.2
  · rw [← UnivalentMap.toComplexFun_apply_of_mem _ z.2,
      ← UnivalentMap.toComplexFun_apply_of_mem _ z.2]
    exact heq
  · obtain ⟨u, hu⟩ : w ∈ koenigsDom φ := hdom ▸ hw
    rw [UnivalentMap.toComplexFun_apply_of_mem _ (expTwoPiI_mem_unitDisc_iff.mpr hw),
      parabAutQuotientUpper_apply_expTwoPiI hφ haut hsign _ hw hu]
    dsimp only
    rw [← tMap_intCast_of_isAutomorphism hφ.1 haut k, koenigsFun_tMap, hu]

private lemma parabAutQuotientUpper_eq_iff {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) (ψ₁ ψ₂ : discCentralizer φ) :
    parabAutQuotientUpper hφ haut hsign ψ₁ = parabAutQuotientUpper hφ haut hsign ψ₂ ↔
      ∃ k : ℤ, (ψ₁ : UnivalentSelfMap unitDisc) =
        UnivalentSelfMap.zpowAut isOpen_unitDisc haut k * (ψ₂ : UnivalentSelfMap unitDisc) := by
  have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
  have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
  constructor
  · intro heq
    obtain ⟨g₁, hg₁_d, _, _, _, _, hg₁_eq⟩ :=
      exists_uhp_map_of_mem_discCentralizer_upper hφ hpos hsign ψ₁.2
    obtain ⟨g₂, hg₂_d, _, _, _, _, hg₂_eq⟩ :=
      exists_uhp_map_of_mem_discCentralizer_upper hφ hpos hsign ψ₂.2
    have hexp_eq : ∀ w ∈ upperHalfPlaneSet, expTwoPiI (g₁ w) = expTwoPiI (g₂ w) := fun w hw ↦ by
      obtain ⟨z, hz⟩ : w ∈ koenigsDom φ := hdom ▸ hw
      rw [← hz, ← hg₁_eq z, ← hg₂_eq z]
      have h1 := parabAutQuotientUpper_apply_expTwoPiI hφ haut hsign ψ₁ hw hz
      have h2 := parabAutQuotientUpper_apply_expTwoPiI hφ haut hsign ψ₂ hw hz
      exact h1.symm.trans ((congrArg (fun f : unitDiscFixZero ↦
        (f.1 ⟨expTwoPiI w, expTwoPiI_mem_unitDisc_iff.mpr hw⟩ : ℂ)) heq).trans h2)
    obtain ⟨k, hk⟩ := exists_int_add_eqOn_upperHalfPlaneSet_of_expTwoPiI_eq
      (f := fun z ↦ ((parabAutQuotientUpper hφ haut hsign ψ₁).1 :
        UnivalentSelfMap unitDisc).toComplexFun z)
      hg₁_d.continuousOn hg₂_d.continuousOn
      (fun w hw ↦ by
        obtain ⟨z, hz⟩ : w ∈ koenigsDom φ := hdom ▸ hw
        rw [UnivalentMap.toComplexFun_apply_of_mem _ (expTwoPiI_mem_unitDisc_iff.mpr hw),
          parabAutQuotientUpper_apply_expTwoPiI hφ haut hsign ψ₁ hw hz, hg₁_eq z, hz])
      (fun w hw ↦ by
        rw [← hexp_eq w hw]
        obtain ⟨z, hz⟩ : w ∈ koenigsDom φ := hdom ▸ hw
        rw [UnivalentMap.toComplexFun_apply_of_mem _ (expTwoPiI_mem_unitDisc_iff.mpr hw),
          parabAutQuotientUpper_apply_expTwoPiI hφ haut hsign ψ₁ hw hz, hg₁_eq z, hz])
    refine ⟨k, UnivalentMap.ext fun z ↦ Subtype.ext <| congrArg Subtype.val <|
      koenigsFun_injective φ ?_⟩
    change koenigsFun φ (ψ₁.1 z) = koenigsFun φ ((UnivalentSelfMap.zpowAut isOpen_unitDisc haut k *
      ψ₂.1) z)
    rw [UnivalentSelfMap.mul_apply, ← tMap_intCast_of_isAutomorphism hφ.1 haut k, koenigsFun_tMap,
      hg₁_eq z, hk _ (hdom ▸ ⟨z, rfl⟩), hg₂_eq z]
  · rintro ⟨k, hk⟩
    have hmul : ψ₁ = ⟨UnivalentSelfMap.zpowAut isOpen_unitDisc haut k,
        zpowAut_mem_discCentralizer haut k⟩ * ψ₂ := Subtype.ext hk
    rw [hmul, map_mul, parabAutQuotientUpper_zpowAut, one_mul]

/-- Kernel / fiber equivalence for `parabAutQuotientMap` (both upper and lower half-plane
signs): `parabAutQuotientMap ψ₁ = parabAutQuotientMap ψ₂ ↔ ∃ k : ℤ, ψ₁ = φ^k * ψ₂`. -/
theorem parabAutQuotientMap_eq_iff {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (ψ₁ ψ₂ : discCentralizer φ) :
    parabAutQuotientMap hφ haut ψ₁ = parabAutQuotientMap hφ haut ψ₂ ↔
      ∃ k : ℤ, (ψ₁ : UnivalentSelfMap unitDisc) =
        UnivalentSelfMap.zpowAut isOpen_unitDisc haut k * (ψ₂ : UnivalentSelfMap unitDisc) := by
  by_cases hsign : canonicalHalfPlaneSign φ = true
  · dsimp only [parabAutQuotientMap]; rw [dite_eq_left hsign]
    exact parabAutQuotientUpper_eq_iff hφ haut hsign ψ₁ ψ₂
  · have hs := Bool.eq_false_iff.mpr hsign
    have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
    have heq : parabAutQuotientMap hφ haut =
        conjUnitDiscFixZeroHom.comp
          ((parabAutQuotientUpper (isParabolic_conj_iff.mpr hφ) (isAutomorphism_conj_of haut)
            (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).1).comp
              (conjCentHom φ)) := by
      dsimp only [parabAutQuotientMap]; rw [dite_eq_right hsign]
    rw [heq]; simp only [MonoidHom.comp_apply]
    rw [conjUnitDiscFixZeroHom_involutive.injective.eq_iff,
      parabAutQuotientUpper_eq_iff (isParabolic_conj_iff.mpr hφ) (isAutomorphism_conj_of haut)
        (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).1]
    constructor <;> rintro ⟨k, hk⟩
    · refine ⟨k, conjUnivalentSelfMap_involutive.injective ?_⟩
      rw [conjUnivalentSelfMap_mul, conjUnivalentSelfMap_zpowAut haut k]; exact hk
    · refine ⟨k, ?_⟩
      change conjUnivalentSelfMap ψ₁.1 =
        UnivalentSelfMap.zpowAut isOpen_unitDisc (isAutomorphism_conj_of haut) k *
          conjUnivalentSelfMap ψ₂.1
      rw [← conjUnivalentSelfMap_zpowAut haut k, ← conjUnivalentSelfMap_mul, hk]

/-- **Example `\label{EX_parab-autom}` (explicit fibers)**: for any representative `ψ₀` with
`parabAutQuotientMap hφ haut ψ₀ = f`, the fiber of `f` equals
`{zpowAut isOpen_unitDisc haut k * ψ₀ | k : ℤ}`. -/
theorem parabAutQuotientMap_fiber_eq {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    {f : unitDiscFixZero} {ψ₀ : discCentralizer φ} (hψ₀ : parabAutQuotientMap hφ haut ψ₀ = f) :
    {ψ : discCentralizer φ | parabAutQuotientMap hφ haut ψ = f} =
      Set.range (fun k : ℤ ↦ (⟨UnivalentSelfMap.zpowAut isOpen_unitDisc haut k * ψ₀.1,
        Submonoid.mul_mem _ (zpowAut_mem_discCentralizer haut k) ψ₀.2⟩ : discCentralizer φ)) := by
  ext ψ; simp only [mem_ofPred_eq, mem_range]
  rw [← hψ₀, parabAutQuotientMap_eq_iff hφ haut ψ ψ₀]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk.symm⟩⟩

/-- **Example `\label{EX_parab-autom}` (countable fibers)**: for every `f ∈ unitDiscFixZero`,
the preimage `{ψ : discCentralizer φ | parabAutQuotientMap hφ haut ψ = f}` is countable. -/
theorem countable_fiber_parabAutQuotientMap {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (f : unitDiscFixZero) :
    {ψ : discCentralizer φ | parabAutQuotientMap hφ haut ψ = f}.Countable := by
  obtain ⟨ψ₀, hψ₀⟩ := parabAutQuotientMap_surjective hφ haut f
  rw [parabAutQuotientMap_fiber_eq hφ haut hψ₀]
  exact Set.countable_range _

/-- **Remark `\label{RM_quotient}` (equivalence relation `~_φ`)**: `ψ₁ ~_φ ψ₂` iff
`ψ₁ = φ^k * ψ₂` for some `k : ℤ`. -/
@[expose] def parabAutRel {φ : UnivalentSelfMap unitDisc} (haut : φ.IsAutomorphism)
    (ψ₁ ψ₂ : discCentralizer φ) : Prop :=
  ∃ k : ℤ, (ψ₁ : UnivalentSelfMap unitDisc) =
    UnivalentSelfMap.zpowAut isOpen_unitDisc haut k * (ψ₂ : UnivalentSelfMap unitDisc)

/-- **Remark `\label{RM_quotient}` (monoid congruence)**: `parabAutRel haut` is a `Con`
(monoid congruence) on `discCentralizer φ`. -/
def parabAutCongr {φ : UnivalentSelfMap unitDisc} (haut : φ.IsAutomorphism) :
    Con (discCentralizer φ) where
  r := parabAutRel haut
  iseqv :=
    ⟨fun ψ ↦ ⟨0, by simp⟩,
     fun ⟨k, hk⟩ ↦ ⟨-k, by
       rw [hk, ← mul_assoc, ← UnivalentSelfMap.zpowAut_add, neg_add_cancel,
         UnivalentSelfMap.zpowAut_zero, one_mul]⟩,
     fun ⟨k, hk⟩ ⟨m, hm⟩ ↦ ⟨k + m, by
       rw [hk, hm, ← mul_assoc, ← UnivalentSelfMap.zpowAut_add]⟩⟩
  mul' := fun {_ ψ₂ _ _} h₁ h₂ ↦ by
    obtain ⟨k, hk⟩ := h₁; obtain ⟨m, hm⟩ := h₂
    refine ⟨k + m, ?_⟩
    change _ * _ = _
    rw [hk, hm, UnivalentSelfMap.zpowAut_add, mul_assoc (UnivalentSelfMap.zpowAut _ haut k),
      ← mul_assoc ψ₂.1, ← zpowAut_comm_of_mem_discCentralizer haut ψ₂.2 m, mul_assoc,
      ← mul_assoc (UnivalentSelfMap.zpowAut _ haut k)]
    rfl

@[simp] lemma parabAutCongr_iff {φ : UnivalentSelfMap unitDisc} (haut : φ.IsAutomorphism)
    (ψ₁ ψ₂ : discCentralizer φ) :
    parabAutCongr haut ψ₁ ψ₂ ↔ ∃ k : ℤ, (ψ₁ : UnivalentSelfMap unitDisc) =
      UnivalentSelfMap.zpowAut isOpen_unitDisc haut k * (ψ₂ : UnivalentSelfMap unitDisc) :=
  Iff.rfl

/-- `parabAutCongr haut` equals the kernel congruence of `parabAutQuotientMap hφ haut`. -/
theorem parabAutCongr_eq_ker {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism) :
    parabAutCongr haut = Con.ker (parabAutQuotientMap hφ haut) :=
  Con.ext fun ψ₁ ψ₂ ↦ (parabAutQuotientMap_eq_iff hφ haut ψ₁ ψ₂).symm

/-- **Remark `\label{RM_quotient}`**: the quotient monoid `discCentralizer φ / ~_φ` is
multiplicatively isomorphic to `unitDiscFixZero` (`U_0(𝔻)`). -/
def parabAutQuotientEquiv {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism) :
    (parabAutCongr haut).Quotient ≃* unitDiscFixZero :=
  (Con.congr (.refl _) (by simpa [Con.comap_eq] using parabAutCongr_eq_ker hφ haut)).trans
    (Con.quotientKerEquivOfSurjective (parabAutQuotientMap hφ haut)
      (parabAutQuotientMap_surjective hφ haut))

end QuotientHomomorphism

/-! ### Shift Semigroup `A_φ = A^*_φ = ±ℍ ∪ ℝ` and Zero-Step Maps in `Z(φ)` -/

section ShiftSemigroupAndZeroStep

/-- **Example `\label{EX_parab-autom}` (`A_φ = A^*_φ = ℍ ∪ ℝ`)**: for a parabolic
automorphism `φ` with `canonicalHalfPlaneSign φ = true`, `koenigsShiftSemigroup φ = {c | 0 ≤ c.im}`
and `Set.range (sMapParabolicPosStep φ) = koenigsShiftSemigroup φ`. -/
theorem koenigsShiftSemigroup_eq_upper_of_isParabolic_isAutomorphism
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (haut : φ.IsAutomorphism) (hsign : canonicalHalfPlaneSign φ = true) :
    koenigsShiftSemigroup φ = {c : ℂ | 0 ≤ c.im} ∧
      Set.range (sMapParabolicPosStep φ) = koenigsShiftSemigroup φ := by
  have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
  have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
  have hA : koenigsShiftSemigroup φ = {c : ℂ | 0 ≤ c.im} := by
    ext c; rw [mem_koenigsShiftSemigroup_iff, hdom]
    refine ⟨fun hc ↦ ?_, fun (hc : 0 ≤ c.im) w hw ↦ by
      rw [mem_upperHalfPlaneSet_iff, add_im]; linarith [mem_upperHalfPlaneSet_iff.mp hw]⟩
    by_contra hlt; change ¬ (0 ≤ c.im) at hlt; push Not at hlt
    have h1 := mem_upperHalfPlaneSet_iff.mp (hc (((-c.im / 2 : ℝ) : ℂ) * I) (by
      rw [mem_upperHalfPlaneSet_iff]; simp; linarith))
    simp at h1; linarith
  refine ⟨hA, Subset.antisymm ?_ (fun c hc ↦ ⟨tMap φ hφ.1 ⟨c, hc⟩,
    sMapParabolicPosStep_tMap hφ hpos ⟨c, hc⟩⟩)⟩
  rintro _ ⟨ψ, rfl⟩; rw [hA]; exact sMapParabolicPosStep_im_nonneg_of_upper hφ hpos hsign ψ

/-- **Example `\label{EX_parab-autom}` (`A_φ = A^*_φ = (-ℍ) ∪ ℝ`)**: for a parabolic
automorphism `φ` with `canonicalHalfPlaneSign φ = false`, `koenigsShiftSemigroup φ = {c | c.im ≤ 0}`
and `Set.range (sMapParabolicPosStep φ) = koenigsShiftSemigroup φ`. -/
theorem koenigsShiftSemigroup_eq_lower_of_isParabolic_isAutomorphism
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (haut : φ.IsAutomorphism) (hsign : canonicalHalfPlaneSign φ = false) :
    koenigsShiftSemigroup φ = {c : ℂ | c.im ≤ 0} ∧
      Set.range (sMapParabolicPosStep φ) = koenigsShiftSemigroup φ := by
  have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
  have hdom := koenigsDom_eq_lowerHalfPlaneSet_of_isAutomorphism hφ haut hsign
  have hA : koenigsShiftSemigroup φ = {c : ℂ | c.im ≤ 0} := by
    ext c; rw [mem_koenigsShiftSemigroup_iff, hdom]
    refine ⟨fun hc ↦ ?_, fun (hc : c.im ≤ 0) w hw ↦ by
      rw [mem_lowerHalfPlaneSet_iff, add_im]; linarith [mem_lowerHalfPlaneSet_iff.mp hw]⟩
    by_contra hgt; change ¬ (c.im ≤ 0) at hgt; push Not at hgt
    have h1 := mem_lowerHalfPlaneSet_iff.mp (hc (((-c.im / 2 : ℝ) : ℂ) * I) (by
      rw [mem_lowerHalfPlaneSet_iff]; simp; linarith))
    simp at h1; linarith
  refine ⟨hA, Subset.antisymm ?_ (fun c hc ↦ ⟨tMap φ hφ.1 ⟨c, hc⟩,
    sMapParabolicPosStep_tMap hφ hpos ⟨c, hc⟩⟩)⟩
  rintro _ ⟨ψ, rfl⟩; rw [hA]; exact sMapParabolicPosStep_im_nonpos_of_lower hφ hpos hsign ψ

/-- **Example `\label{EX_parab-autom}` (parabolic zero-step maps in `Z(φ)`, upper case)**:
when `canonicalHalfPlaneSign φ = true`, for every `c ∈ upperHalfPlaneSet`, `tMap φ hφ.1 ⟨c, hc⟩` is
parabolic of zero hyperbolic step. -/
theorem isParabolic_zeroStep_tMap_of_upperHalfPlane {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) {c : ℂ} (hc : c ∈ upperHalfPlaneSet) :
    let hcA : c ∈ koenigsShiftSemigroup φ :=
      (koenigsShiftSemigroup_eq_upper_of_isParabolic_isAutomorphism hφ haut hsign).1 ▸
        (mem_upperHalfPlaneSet_iff.mp hc).le
    HolSelfMap.IsParabolic (tMap φ hφ.1 ⟨c, hcA⟩ : UnivalentSelfMap unitDisc).toHolMap ∧
      HolSelfMap.IsZeroHyperbolicStep (tMap φ hφ.1 ⟨c,
        hcA⟩ : UnivalentSelfMap unitDisc).toHolMap := by
  intro hcA
  let ψ := (tMap φ hφ.1 ⟨c, hcA⟩ : UnivalentSelfMap unitDisc)
  have hc0 : c ≠ 0 := fun h0 ↦ (mem_upperHalfPlaneSet_iff.mp hc).ne' (by simp [h0])
  let H : unitDisc → ℂ := fun z ↦ c⁻¹ * koenigsFun φ z
  have hHd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := mdifferentiable_const.mul (koenigsFun_mdifferentiable φ)
  have hHi : Injective H :=
    fun _ _ heq ↦ koenigsFun_injective φ (mul_left_cancel₀ (inv_ne_zero hc0) heq)
  have hHint : ∀ z : unitDisc, H (ψ z) = H z + 1 := fun z ↦ by
    dsimp only [H, ψ]; rw [koenigsFun_tMap, mul_add, inv_mul_cancel₀ hc0]
  have hspan : abelSpan H 1 = Set.univ := eq_univ_of_forall fun w ↦ by
    have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
    obtain ⟨n, hn⟩ := exists_nat_gt (-(c * w).im / c.im)
    have hmul : 0 < (c * (w + (n : ℂ))).im := by
      have h1 := (div_lt_iff₀ (mem_upperHalfPlaneSet_iff.mp hc)).mp hn
      rw [Complex.mul_im] at h1
      simp only [mul_add, add_im, mul_im, natCast_im, natCast_re, mul_zero, zero_add]
      linarith
    obtain ⟨z, hz⟩ : c * (w + (n : ℂ)) ∈ koenigsDom φ := hdom ▸ hmul
    refine mem_abelSpan_iff.mpr ⟨n, z, ?_⟩
    dsimp only [H]; rw [hz, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul, mul_one]; ring
  exact (abelSpan_eq_univ_iff_isParabolic_zeroStep
    (isNonElliptic_of_intertwine_add one_ne_zero hHint) hHd hHi hHint).mpr hspan

/-- **Example `\label{EX_parab-autom}` (parabolic zero-step maps in `Z(φ)`, lower case)**:
when `canonicalHalfPlaneSign φ = false`, for every `c ∈ lowerHalfPlaneSet`, `tMap φ hφ.1 ⟨c, hc⟩` is
parabolic of zero hyperbolic step. -/
theorem isParabolic_zeroStep_tMap_of_lowerHalfPlane {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = false) {c : ℂ} (hc : c ∈ lowerHalfPlaneSet) :
    let hcA : c ∈ koenigsShiftSemigroup φ :=
      (koenigsShiftSemigroup_eq_lower_of_isParabolic_isAutomorphism hφ haut hsign).1 ▸
        (mem_lowerHalfPlaneSet_iff.mp hc).le
    HolSelfMap.IsParabolic (tMap φ hφ.1 ⟨c, hcA⟩ : UnivalentSelfMap unitDisc).toHolMap ∧
      HolSelfMap.IsZeroHyperbolicStep (tMap φ hφ.1 ⟨c,
        hcA⟩ : UnivalentSelfMap unitDisc).toHolMap := by
  intro hcA
  let ψ := (tMap φ hφ.1 ⟨c, hcA⟩ : UnivalentSelfMap unitDisc)
  have hc0 : c ≠ 0 := fun h0 ↦ (mem_lowerHalfPlaneSet_iff.mp hc).ne (by simp [h0])
  let H : unitDisc → ℂ := fun z ↦ c⁻¹ * koenigsFun φ z
  have hHd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := mdifferentiable_const.mul (koenigsFun_mdifferentiable φ)
  have hHi : Injective H :=
    fun _ _ heq ↦ koenigsFun_injective φ (mul_left_cancel₀ (inv_ne_zero hc0) heq)
  have hHint : ∀ z : unitDisc, H (ψ z) = H z + 1 := fun z ↦ by
    dsimp only [H, ψ]; rw [koenigsFun_tMap, mul_add, inv_mul_cancel₀ hc0]
  have hspan : abelSpan H 1 = Set.univ := eq_univ_of_forall fun w ↦ by
    have hdom := koenigsDom_eq_lowerHalfPlaneSet_of_isAutomorphism hφ haut hsign
    obtain ⟨n, hn⟩ := exists_nat_gt ((c * w).im / (-c.im))
    have hmul : (c * (w + (n : ℂ))).im < 0 := by
      have h1 := (div_lt_iff₀ (neg_pos.mpr (mem_lowerHalfPlaneSet_iff.mp hc))).mp hn
      rw [Complex.mul_im] at h1
      simp only [mul_add, add_im, mul_im, natCast_im, natCast_re, mul_zero, zero_add]
      linarith
    obtain ⟨z, hz⟩ : c * (w + (n : ℂ)) ∈ koenigsDom φ := hdom ▸ hmul
    refine mem_abelSpan_iff.mpr ⟨n, z, ?_⟩
    dsimp only [H]; rw [hz, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul, mul_one]; ring
  exact (abelSpan_eq_univ_iff_isParabolic_zeroStep
    (isNonElliptic_of_intertwine_add one_ne_zero hHint) hHd hHi hHint).mpr hspan

end ShiftSemigroupAndZeroStep

/-! ### Rigid Hyperbolic Centralizer (Ex. 8.3) and Non-Embeddable Example (`EX_non-non`) -/

section ExamplesRecall

/-- **Example 8.3** (`main.tex`, lines 1633–1635):
there exists a hyperbolic non-automorphism `φ : UnivalentSelfMap unitDisc` whose centralizer
coincides with `{φ ^ n | n : ℕ}`. -/
theorem ex_hyperbolic_rigid_centralizer :
    ∃ φ : UnivalentSelfMap unitDisc, HolSelfMap.IsHyperbolic φ.toHolMap ∧ ¬ φ.IsAutomorphism ∧
      (discCentralizer φ : Set (UnivalentSelfMap unitDisc)) = Set.range (fun n : ℕ ↦ φ ^ n) :=
  exists_isHyperbolic_rigid_centralizer

/-- **Example `\label{EX_non-non}`** (`main.tex`,
lines 1642–1647): there exists a non-embeddable parabolic self-map `φ` of zero hyperbolic step
with Koenigs domain `exNonNonDomain` and `koenigsShiftSemigroup φ = {k + i t : k ∈ ℤ, t ≥ -k}`
such that `discCentralizer φ` contains a nontrivial continuous one-parameter semigroup `(Φ_t)`
and `1` is an accumulation point of `discCentralizer φ`. -/
theorem ex_non_non :
    ∃ φ : UnivalentSelfMap unitDisc,
      HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap ∧
      koenigsDom φ = exNonNonDomain ∧
      koenigsShiftSemigroup φ =
        {c : ℂ | ∃ k : ℤ, ∃ t : ℝ, -(k : ℝ) ≤ t ∧ c = (k : ℂ) + (t : ℂ) * I} ∧
      (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
        (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΦ ht ∈ discCentralizer φ) ∧
        semigroupSelfMap hΦ zero_le_one ≠ 1) ∧
      AccPt (1 : UnivalentSelfMap unitDisc)
        (𝓟 (discCentralizer φ : Set (UnivalentSelfMap unitDisc))) ∧
      ¬ IsEmbeddable φ :=
  exists_ex_non_non

end ExamplesRecall

end Papers.arxiv_2311_04134

end
