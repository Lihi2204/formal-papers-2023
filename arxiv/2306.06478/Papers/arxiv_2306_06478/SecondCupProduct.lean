module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Macías-Virgós, Reihaneh Mehrabi,
   "Relative De Rham cohomology in diffeological spaces", arXiv:2306.06478,
   https://arxiv.org/abs/2306.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06478.SecondCupCocycle

/-!
# Second Relative Cup Product, Graded Commutativity, and Spanier Lemma

This module formalizes the two-map relative cup product on `SecondRelCohomology`, its graded
commutativity, Spanier's compatibility lemma, and the iterated cup-product vanishing theorem for
Mayer-Vietoris admissible generating families from Enrique Macías-Virgós and Reihaneh Mehrabi,
*Relative De Rham cohomology in diffeological spaces* (`arXiv:2306.06478v1`, Sections 11 and 12):

1. **Graded commutativity and right bilinearity of `twoCupMk`**: we prove `twoCupMk_comm` across
   `joinSwap` and `secondRelCohomCastDeg`, and deduce right linearity and coboundary invariance.
2. **Repaired two-map relative cup product**: under `HasMayerVietorisSurj α β`, we construct the
   bilinear cup product
   `secondRelCup : SecondRelCohomology r α hα →ₗ[ℝ] SecondRelCohomology s β hβ →ₗ[ℝ]
   SecondRelCohomology (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)`, prove Spanier's lemma
   (`secondRelCup_proj`), and establish graded commutativity (`secondRelCup_comm`).
3. **Iterated cup product and vanishing for MV-admissible generating families**: we define
   `HasIterMayerVietorisSurj`, `iterSecondRelCup`, prove the iterated Spanier lemma
   `secondRelProjCohom_iterSecondRelCup`, and deduce the vanishing of iterated positive-degree
   absolute cup products (`iterAbsCup_eq_zero_of_isGeneratingFamily_horizNull_mv`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06478.secondRelCup`,
  `Papers.arxiv_2306_06478.secondRelCup_mk_characterization`,
  `Papers.arxiv_2306_06478.secondRelCup_proj`, `Papers.arxiv_2306_06478.secondRelCup_comm`.
* `Papers.arxiv_2306_06478.HasIterMayerVietorisSurj`,
  `Papers.arxiv_2306_06478.iterSecondRelCup`,
  `Papers.arxiv_2306_06478.secondRelProjCohom_iterSecondRelCup`,
  `Papers.arxiv_2306_06478.iterAbsCup_eq_zero_of_isGeneratingFamily_horizNull_mv`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 11,
  Section 12.

## Formalization Notes

Requires `HasMayerVietorisSurj α β` (and `HasIterMayerVietorisSurj` in the iterated form) because
glue-free extension of horizontal forms across joins and Spanier's projection identity fail for
arbitrary generating families without Mayer-Vietoris surjectivity; see
`Papers/arxiv_2306_06478/README.md` (`## Formalization Notes`, §3–§4) and
`ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### Private swap and cast helper lemmas -/

section Helpers

private lemma horizCastDeg_zero {k l : ℕ} (h : k = l) {U X : Type*} [DiffeologicalSpace U]
    (α : U → X) : horizCastDeg h α 0 = 0 := by
  subst h; rfl

private lemma horizCastDeg_sub {k l : ℕ} (h : k = l) {U X : Type*} [DiffeologicalSpace U]
    (α : U → X) (θ₁ θ₂ : horizForms k α) :
    horizCastDeg h α (θ₁ - θ₂) = horizCastDeg h α θ₁ - horizCastDeg h α θ₂ := by
  subst h; rfl

private lemma horizCastDeg_smul {k l : ℕ} (h : k = l) {U X : Type*} [DiffeologicalSpace U]
    (α : U → X) (c : ℝ) (θ : horizForms k α) :
    horizCastDeg h α (c • θ) = c • horizCastDeg h α θ := by
  subst h; rfl

private lemma horizShiftCastDeg_eq_horizCastDeg {k l : ℕ} (h₁ : k + 1 = l + 1) (h₂ : k = l)
    {U X : Type*} [DiffeologicalSpace U] (α : U → X) (θ : horizForms k α) :
    horizShiftCastDeg h₁ α θ = horizCastDeg h₂ α θ :=
  horizShiftCastDeg_succ h₂ α θ

private lemma mem_secondRelExactForms_add_succ_iff {r s : ℕ} {U X : Type*} [DiffeologicalSpace U]
    [DiffeologicalSpace X] {α : U → X} {hα : DSmooth α} {x : SecondRelForms (r + (s + 1)) α} :
    x ∈ secondRelExactForms (r + (s + 1)) α hα ↔
      ∃ y : SecondRelForms (r + s) α, secondRelDiff (r + s) α hα y = x :=
  mem_secondRelExactForms_succ_iff (r := r + s)

private lemma neg_one_pow_two_mul (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_pow_two, one_pow]

private lemma mvJ_horizCastDeg {k l : ℕ} {U V X : Type*} [DiffeologicalSpace U]
    [DiffeologicalSpace V] (h : k = l) (α : U → X) (β : V → X)
    (ρ : horizForms k (joinMap α β)) :
    mvJ l α β (horizCastDeg h (joinMap α β) ρ) =
      (horizCastDeg h α (mvJ k α β ρ).1, horizCastDeg h β (mvJ k α β ρ).2) := by
  subst h; rfl

private lemma mvPi_horizCastDeg {k l : ℕ} {U V X : Type*} [DiffeologicalSpace U]
    [DiffeologicalSpace V] (h : k = l) (α : U → X) (β : V → X)
    (θ : horizForms k α) (τ : horizForms k β) :
    mvPi l α β (horizCastDeg h α θ, horizCastDeg h β τ) =
      horizCastDeg h (pbMap α β) (mvPi k α β (θ, τ)) := by
  subst h; rfl

private lemma mvJ_horizCastDeg_horizExtDeriv {k l : ℕ} {U V X : Type*} [DiffeologicalSpace U]
    [DiffeologicalSpace V] (h : k + 1 = l) (α : U → X) (β : V → X)
    (ρ : horizForms k (joinMap α β)) :
    mvJ l α β (horizCastDeg h (joinMap α β) (horizExtDeriv k (joinMap α β) ρ)) =
      (horizCastDeg h α (horizExtDeriv k α (mvJ k α β ρ).1),
        horizCastDeg h β (horizExtDeriv k β (mvJ k α β ρ).2)) := by
  rw [mvJ_horizCastDeg, mvJ_extDeriv]

private lemma mvJ_pullback_joinSwap (k : ℕ) {U V X : Type*}
    [DiffeologicalSpace U] [DiffeologicalSpace V] (α : U → X) (β : V → X)
    (ρ : horizForms k (joinMap β α)) :
    mvJ k α β (horizPullbackComp k (joinSwap α β).dSmooth (joinMap_comp_joinSwap α β) ρ) =
      ((mvJ k β α ρ).2, (mvJ k β α ρ).1) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp only [mvJ_apply_fst_coe, mvJ_apply_snd_coe, horizPullbackComp_coe,
      ← DifferentialForm.pullback_comp_apply] <;>
    rfl

end Helpers

/-! ### 1. Graded commutativity, right bilinearity, and Spanier lemma for `secondRelCup` -/

section TwoMapCup

universe u v w

variable {U : Type u} {V : Type v} {X : Type w}
variable [DiffeologicalSpace U] [DiffeologicalSpace V] [DiffeologicalSpace X]

private lemma twoCupMk_comm {r s : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s β hβ) :
    secondRelMapCohom (s + r) (joinSwap α β).dSmooth (dSmooth_joinMap hβ hα)
        (joinMap_comp_joinSwap α β)
        (twoCupMk s r hβ hα (hasMayerVietorisSurj_symm hmv) y x) =
      (-1 : ℝ) ^ (r * s) •
        secondRelCohomCastDeg (Nat.add_comm r s) (joinMap α β) (dSmooth_joinMap hα hβ)
          (twoCupMk r s hα hβ hmv x y) := by
  let hmv' := hasMayerVietorisSurj_symm hmv
  cases r with
  | zero =>
    cases s with
    | zero =>
      rw [zero_mul, pow_zero, one_smul, twoCupMk_def, twoCupMk_def, secondRelMapCohom_mk,
        secondRelCohomCastDeg_mk]
      congr 1; apply Subtype.ext; apply Prod.ext <;> dsimp only
      rw [secondRelMapForms_apply, secondRelCastDeg_fst, twoCupClosed_fst, twoCupClosed_fst]
      rw [DifferentialForm.wedge_comm y.1.1 x.1.1, zero_mul, pow_zero, one_smul]
    | succ s' =>
      rw [zero_mul, pow_zero, one_smul, twoCupMk_def, twoCupMk_def, secondRelMapCohom_mk,
        secondRelCohomCastDeg_mk]
      congr 1; apply Subtype.ext; apply Prod.ext <;> dsimp only
      · rw [secondRelMapForms_apply, secondRelCastDeg_fst, twoCupClosed_fst, twoCupClosed_fst]
        rw [DifferentialForm.wedge_comm y.1.1 x.1.1, mul_zero, pow_zero, one_smul]
      · rw [secondRelMapForms_apply, horizShiftPullbackComp_succ, secondRelCastDeg_snd,
          horizShiftCastDeg_eq_horizCastDeg _ (show 0 + s' = s' by omega)]
        apply mvJ_injective s' α β
        rw [mvJ_pullback_joinSwap, mvJ_horizCastDeg, mvJ_twoCupClosed_succ_zero_snd,
          mvJ_twoCupClosed_zero_succ_snd]
        apply Prod.ext (horizCastDeg_zero _ _).symm; apply Subtype.ext
        simp only [horizCastDeg_coe, horizWedge_coe, horizPullback_coe]
        rw [DifferentialForm.wedge_comm y.1.2.1 (DifferentialForm.pullback hβ x.1.1),
          mul_zero, pow_zero, one_smul]
  | succ r' =>
    cases s with
    | zero =>
      rw [mul_zero, pow_zero, one_smul, twoCupMk_def, twoCupMk_def, secondRelMapCohom_mk,
        secondRelCohomCastDeg_mk]
      congr 1; apply Subtype.ext; apply Prod.ext <;> dsimp only
      · rw [secondRelMapForms_apply, secondRelCastDeg_fst, twoCupClosed_fst, twoCupClosed_fst]
        rw [DifferentialForm.wedge_comm y.1.1 x.1.1, zero_mul, pow_zero, one_smul]
      · rw [secondRelMapForms_apply,
          show horizShiftPullbackComp (0 + (r' + 1)) (joinSwap α β).dSmooth
              (joinMap_comp_joinSwap α β) (twoCupClosed 0 (r' + 1) hβ hα hmv' y x).1.2 =
            horizPullbackComp (0 + r') (joinSwap α β).dSmooth (joinMap_comp_joinSwap α β)
              (twoCupClosed 0 (r' + 1) hβ hα hmv' y x).1.2 from rfl,
          secondRelCastDeg_snd,
          horizShiftCastDeg_eq_horizCastDeg _ (show r' = 0 + r' by omega)]
        apply mvJ_injective (0 + r') α β
        rw [mvJ_pullback_joinSwap, mvJ_horizCastDeg, mvJ_twoCupClosed_zero_succ_snd,
          mvJ_twoCupClosed_succ_zero_snd]
        apply Prod.ext _ (horizCastDeg_zero _ _).symm; apply Subtype.ext
        simp only [horizCastDeg_coe, horizWedge_coe, horizPullback_coe]
        rw [DifferentialForm.wedge_comm (DifferentialForm.pullback hα y.1.1) x.1.2.1,
          zero_mul, pow_zero, one_smul]
    | succ s' =>
      let sgn : ℝ := (-1 : ℝ) ^ ((r' + 1) * (s' + 1))
      obtain ⟨p_xy, huv_xy⟩ := hmv (r' + s') (twoCupCrossPiece r' s' α β x.1.2 y.1.2)
      obtain ⟨η_xy, hη_xy⟩ := (mv_exact (r' + 1 + s') α β).symm.le
        (LinearMap.mem_ker.mpr (twoCup_succ_succ_ker hα hβ x y huv_xy))
      obtain ⟨p_yx, huv_yx⟩ := hmv' (s' + r') (twoCupCrossPiece s' r' β α y.1.2 x.1.2)
      obtain ⟨η_yx, hη_yx⟩ := (mv_exact (s' + 1 + r') β α).symm.le
        (LinearMap.mem_ker.mpr (twoCup_succ_succ_ker hβ hα y x huv_yx))
      have hcross : horizPullbackComp (s' + r') (pullbackSwap α β).dSmooth
            (pbMap_comp_pullbackSwap α β) (twoCupCrossPiece s' r' β α y.1.2 x.1.2) +
          sgn • horizCastDeg (Nat.add_comm r' s') (pbMap α β)
            (twoCupCrossPiece r' s' α β x.1.2 y.1.2) = 0 := by
        apply Subtype.ext
        simp only [Submodule.coe_add, horizPullbackComp_coe, SetLike.val_smul, horizCastDeg_coe,
          twoCupCrossPiece_coe, map_smul, DifferentialForm.pullback_wedge, Submodule.coe_zero]
        have heq1 : DifferentialForm.pullback (pullbackSwap α β).dSmooth
            (DifferentialForm.pullback (dSmooth_pbFst (α := β) (β := α)) y.1.2.1) =
            DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := β)) y.1.2.1 := by
          rw [← DifferentialForm.pullback_comp_apply]; rfl
        have heq2 : DifferentialForm.pullback (pullbackSwap α β).dSmooth
            (DifferentialForm.pullback (dSmooth_pbSnd (α := β) (β := α)) x.1.2.1) =
            DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β)) x.1.2.1 := by
          rw [← DifferentialForm.pullback_comp_apply]; rfl
        rw [heq1, heq2, DifferentialForm.wedge_comm, smul_smul, smul_smul]
        have hpow : (-1 : ℝ) ^ s' * (-1 : ℝ) ^ (s' * r') = -(sgn * (-1 : ℝ) ^ r') := by
          dsimp only [sgn]
          rw [← pow_add, ← pow_add,
            show (r' + 1) * (s' + 1) + r' = (s' + s' * r') + (2 * r' + 1) by ring,
            pow_add (-1 : ℝ) (s' + s' * r') (2 * r' + 1), pow_add (-1 : ℝ) (2 * r') 1,
            neg_one_pow_two_mul, one_mul, pow_one, mul_neg_one, neg_neg]
        rw [hpow, neg_smul, neg_add_cancel]
      have hker : mvPi (s' + r') α β
          (p_yx.2 - sgn • horizCastDeg (Nat.add_comm r' s') α p_xy.1,
           p_yx.1 - sgn • horizCastDeg (Nat.add_comm r' s') β p_xy.2) = 0 := by
        have h1 : (p_yx.2 - sgn • horizCastDeg (Nat.add_comm r' s') α p_xy.1,
            p_yx.1 - sgn • horizCastDeg (Nat.add_comm r' s') β p_xy.2) =
            (p_yx.2, p_yx.1) - sgn • (horizCastDeg (Nat.add_comm r' s') α p_xy.1,
              horizCastDeg (Nat.add_comm r' s') β p_xy.2) := rfl
        rw [h1, map_sub, map_smul, mvPi_horizCastDeg, huv_xy,
          show mvPi (s' + r') α β (p_yx.2, p_yx.1) =
            -horizPullbackComp (s' + r') (pullbackSwap α β).dSmooth (pbMap_comp_pullbackSwap α β)
              (mvPi (s' + r') β α p_yx) from by rw [mvPi_pullbackSwap, neg_neg],
          huv_yx, neg_sub_left,
          add_comm (sgn • horizCastDeg (Nat.add_comm r' s') (pbMap α β) _), hcross, neg_zero]
      obtain ⟨ζ, hζ⟩ := (mv_exact (s' + r') α β).symm.le (LinearMap.mem_ker.mpr hker)
      rw [twoCupMk_succ_succ_eq_of_spec hα hβ hmv x y huv_xy hη_xy,
        twoCupMk_succ_succ_eq_of_spec hβ hα hmv' y x huv_yx hη_yx,
        secondRelMapCohom_mk, secondRelCohomCastDeg_mk, ← map_smul,
        secondRelCohomMk_eq_mk_iff, mem_secondRelExactForms_add_succ_iff]
      let ζ' : horizShift (s' + 1 + r') (joinMap α β) :=
        horizShiftCastDeg (show s' + r' + 1 = s' + 1 + r' by omega) (joinMap α β) ζ
      refine ⟨(0, ζ'), Prod.ext ?_ ?_⟩
      · rw [secondRelDiff_apply, Prod.fst_sub, SetLike.val_smul]
        change DifferentialForm.extDeriv (0 : RealDifferentialForm (s' + 1 + r') X) =
          (secondRelMapForms ((s' + 1) + (r' + 1)) (joinSwap α β).dSmooth
              (joinMap_comp_joinSwap α β)
              (DifferentialForm.wedge y.1.1 x.1.1, η_yx)).1 -
            sgn • (secondRelCastDeg (Nat.add_comm (r' + 1) (s' + 1)) (joinMap α β)
              (DifferentialForm.wedge x.1.1 y.1.1, η_xy)).1
        rw [secondRelMapForms_apply, secondRelCastDeg_fst]
        dsimp only
        rw [map_zero, DifferentialForm.wedge_comm y.1.1 x.1.1,
          show (s' + 1) * (r' + 1) = (r' + 1) * (s' + 1) by ring, sub_self]
      · rw [secondRelDiff_apply, Prod.snd_sub, SetLike.val_smul]
        change horizPullback (s' + 1 + r') (joinMap α β) (dSmooth_joinMap hα hβ) 0 -
            horizShiftExtDeriv (s' + 1 + r') (joinMap α β) ζ' =
          (secondRelMapForms ((s' + 1) + (r' + 1)) (joinSwap α β).dSmooth
              (joinMap_comp_joinSwap α β)
              (DifferentialForm.wedge y.1.1 x.1.1, η_yx)).2 -
            sgn • (secondRelCastDeg (Nat.add_comm (r' + 1) (s' + 1)) (joinMap α β)
              (DifferentialForm.wedge x.1.1 y.1.1, η_xy)).2
        rw [secondRelMapForms_apply, secondRelCastDeg_snd]
        dsimp only [ζ']
        have hpb :
            horizShiftPullbackComp ((s' + 1) + (r' + 1)) (joinSwap α β).dSmooth
              (joinMap_comp_joinSwap α β) η_yx =
            horizPullbackComp (s' + 1 + r') (joinSwap α β).dSmooth
              (joinMap_comp_joinSwap α β) η_yx :=
          horizShiftPullbackComp_succ (s' + 1 + r') _ _ η_yx
        rw [hpb, horizShiftCastDeg_eq_horizCastDeg _ (show r' + 1 + s' = s' + 1 + r' by omega),
          map_zero, zero_sub, horizShiftExtDeriv_castDeg, horizShiftExtDeriv_succ]
        have hAB₁ : twoCupRightPiece s' r' hα y.1.1 x.1.2 =
            sgn • horizCastDeg (show r' + 1 + s' = s' + 1 + r' by omega) α
              (twoCupLeftPiece r' s' hα x.1.2 y.1.1) := by
          apply Subtype.ext
          simp only [SetLike.val_smul, horizCastDeg_coe, twoCupRightPiece_coe, twoCupLeftPiece_coe]
          rw [DifferentialForm.wedge_comm (DifferentialForm.pullback hα y.1.1) x.1.2.1,
            DifferentialForm.castDeg_castDeg, smul_smul,
            show (-1 : ℝ) ^ (s' + 1) * (-1 : ℝ) ^ ((s' + 1) * r') = sgn by
              dsimp only [sgn]
              rw [← pow_add, show s' + 1 + (s' + 1) * r' = (r' + 1) * (s' + 1) by ring]]
        have hAB₂ : twoCupLeftPiece s' r' hβ y.1.2 x.1.1 =
            sgn • horizCastDeg (show r' + 1 + s' = s' + 1 + r' by omega) β
              (twoCupRightPiece r' s' hβ x.1.1 y.1.2) := by
          apply Subtype.ext
          simp only [SetLike.val_smul, horizCastDeg_coe, twoCupLeftPiece_coe, twoCupRightPiece_coe]
          rw [DifferentialForm.wedge_comm y.1.2.1 (DifferentialForm.pullback hβ x.1.1),
            map_smul, map_smul, DifferentialForm.castDeg_castDeg, smul_smul,
            show sgn * (-1 : ℝ) ^ (r' + 1) = (-1 : ℝ) ^ (s' * (r' + 1)) by
              dsimp only [sgn]
              rw [← pow_add, show (r' + 1) * (s' + 1) + (r' + 1) =
                  s' * (r' + 1) + 2 * (r' + 1) by ring,
                pow_add (-1 : ℝ) (s' * (r' + 1)) (2 * (r' + 1)), neg_one_pow_two_mul, mul_one]]
        apply mvJ_injective (s' + 1 + r') α β
        rw [LinearMap.map_neg, LinearMap.map_sub, LinearMap.map_smul,
          mvJ_horizCastDeg_horizExtDeriv, hζ, mvJ_pullback_joinSwap, hη_yx,
          mvJ_horizCastDeg, hη_xy]
        apply Prod.ext
        · simp only [Prod.fst_neg, Prod.fst_sub, Prod.smul_fst, twoCupLiftTarget_snd,
            twoCupLiftTarget_fst, LinearMap.map_sub, LinearMap.map_smul,
            horizExtDeriv_horizCastDeg, horizCastDeg_sub, horizCastDeg_smul,
            horizCastDeg_horizCastDeg, smul_sub, hAB₁]
          abel
        · simp only [Prod.snd_neg, Prod.snd_sub, Prod.smul_snd, twoCupLiftTarget_fst,
            twoCupLiftTarget_snd, LinearMap.map_sub, LinearMap.map_smul,
            horizExtDeriv_horizCastDeg, horizCastDeg_sub, horizCastDeg_smul,
            horizCastDeg_horizCastDeg, smul_sub, hAB₂]
          abel

private lemma twoCupMk_add_right (r s : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms r α hα) (y₁ y₂ : secondRelClosedForms s β hβ) :
    twoCupMk r s hα hβ hmv x (y₁ + y₂) =
      twoCupMk r s hα hβ hmv x y₁ + twoCupMk r s hα hβ hmv x y₂ := by
  have h1 := twoCupMk_comm hα hβ hmv x (y₁ + y₂)
  have h2 := twoCupMk_comm hα hβ hmv x y₁
  have h3 := twoCupMk_comm hα hβ hmv x y₂
  rw [twoCupMk_add_left s r hβ hα (hasMayerVietorisSurj_symm hmv) y₁ y₂ x, map_add, h2, h3,
    ← smul_add, ← map_add] at h1
  exact (secondRelCohomCastDeg (Nat.add_comm r s) (joinMap α β) (dSmooth_joinMap hα hβ)).injective
    (smul_right_injective _ (pow_ne_zero (r * s) (by norm_num)) h1.symm)

private lemma twoCupMk_smul_right (r s : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (c : ℝ) (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s β hβ) :
    twoCupMk r s hα hβ hmv x (c • y) = c • twoCupMk r s hα hβ hmv x y := by
  have h1 := twoCupMk_comm hα hβ hmv x (c • y)
  have h2 := twoCupMk_comm hα hβ hmv x y
  rw [twoCupMk_smul_left s r hβ hα (hasMayerVietorisSurj_symm hmv) c y x, map_smul, h2,
    smul_comm, ← map_smul] at h1
  exact (secondRelCohomCastDeg (Nat.add_comm r s) (joinMap α β) (dSmooth_joinMap hα hβ)).injective
    (smul_right_injective _ (pow_ne_zero (r * s) (by norm_num)) h1.symm)

private lemma twoCupMk_exact_right (r s : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms r α hα) {y : secondRelClosedForms s β hβ}
    (hy : y.1 ∈ secondRelExactForms s β hβ) :
    twoCupMk r s hα hβ hmv x y = 0 := by
  have hcomm := twoCupMk_comm hα hβ hmv x y
  rw [twoCupMk_exact_left s r hβ hα (hasMayerVietorisSurj_symm hmv) hy x, map_zero] at hcomm
  rw [← (secondRelCohomCastDeg (Nat.add_comm r s) (joinMap α β)
    (dSmooth_joinMap hα hβ)).map_eq_zero_iff]
  exact (smul_eq_zero_iff_right (pow_ne_zero (r * s) (by norm_num))).mp hcomm.symm

/-- **Repaired two-map relative cup product**: for smooth maps $\alpha : U \to X$ and
$\beta : V \to X$ satisfying `HasMayerVietorisSurj α β`, the bilinear map
$\smile : \mathcal{H}^r(X, \alpha) \to_{\mathbb{R}} \mathcal{H}^s(X, \beta) \to_{\mathbb{R}}
\mathcal{H}^{r+s}(X, \alpha * \beta)$. -/
def secondRelCup (r s : ℕ) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    (hmv : HasMayerVietorisSurj α β) :
    SecondRelCohomology r α hα →ₗ[ℝ] SecondRelCohomology s β hβ →ₗ[ℝ]
      SecondRelCohomology (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) :=
  Submodule.liftQ
    ((secondRelExactForms r α hα).comap (secondRelClosedForms r α hα).subtype)
    ({ toFun := fun x ↦
        Submodule.liftQ
          ((secondRelExactForms s β hβ).comap (secondRelClosedForms s β hβ).subtype)
          ({ toFun := fun y ↦ twoCupMk r s hα hβ hmv x y
             map_add' := twoCupMk_add_right r s hα hβ hmv x
             map_smul' := fun c y ↦ twoCupMk_smul_right r s hα hβ hmv c x y } :
            secondRelClosedForms s β hβ →ₗ[ℝ]
              SecondRelCohomology (r + s) (joinMap α β) (dSmooth_joinMap hα hβ))
          (fun _ hy ↦ by rw [LinearMap.mem_ker]; exact twoCupMk_exact_right r s hα hβ hmv x hy)
       map_add' := fun x₁ x₂ ↦ by
         apply LinearMap.ext
         refine (secondRelCohomMk_surjective s β hβ).forall.mpr fun y ↦ ?_
         exact twoCupMk_add_left r s hα hβ hmv x₁ x₂ y
       map_smul' := fun c x ↦ by
         apply LinearMap.ext
         refine (secondRelCohomMk_surjective s β hβ).forall.mpr fun y ↦ ?_
         exact twoCupMk_smul_left r s hα hβ hmv c x y } :
      secondRelClosedForms r α hα →ₗ[ℝ] SecondRelCohomology s β hβ →ₗ[ℝ]
        SecondRelCohomology (r + s) (joinMap α β) (dSmooth_joinMap hα hβ))
    (fun _ hx ↦ by
      rw [LinearMap.mem_ker]; apply LinearMap.ext
      refine (secondRelCohomMk_surjective s β hβ).forall.mpr fun y ↦ ?_
      exact twoCupMk_exact_left r s hα hβ hmv hx y)

private lemma secondRelCup_mk (r s : ℕ) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s β hβ) :
    secondRelCup r s hα hβ hmv (secondRelCohomMk r α hα x) (secondRelCohomMk s β hβ y) =
      twoCupMk r s hα hβ hmv x y :=
  rfl

/-- Characterization of `secondRelCup` on closed cocycles in positive degrees `r + 1` and
`s + 1` via any Mayer-Vietoris lift `(u, v)` and exact preimage `η`. -/
theorem secondRelCup_mk_characterization {r s : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms (r + 1) α hα) (y : secondRelClosedForms (s + 1) β hβ)
    {u : horizForms (r + s) α} {v : horizForms (r + s) β}
    (huv : mvPi (r + s) α β (u, v) = twoCupCrossPiece r s α β x.1.2 y.1.2)
    {η : horizForms (r + 1 + s) (joinMap α β)}
    (hη : mvJ (r + 1 + s) α β η = twoCupLiftTarget hα hβ x y u v) :
    secondRelCup (r + 1) (s + 1) hα hβ hmv
        (secondRelCohomMk (r + 1) α hα x) (secondRelCohomMk (s + 1) β hβ y) =
      secondRelCohomMk ((r + 1) + (s + 1)) (joinMap α β) (dSmooth_joinMap hα hβ)
        ⟨(DifferentialForm.wedge x.1.1 y.1.1, η), twoCup_succ_succ_closed hα hβ x y hη⟩ := by
  rw [secondRelCup_mk]
  exact twoCupMk_succ_succ_eq_of_spec hα hβ hmv x y huv hη

/-- **Spanier's compatibility lemma**: the projection `secondRelProjCohom`
intertwines `secondRelCup` with the absolute De Rham cup product `DeRhamCohomology.cup`. -/
theorem secondRelCup_proj {r s : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : SecondRelCohomology r α hα) (y : SecondRelCohomology s β hβ) :
    secondRelProjCohom (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)
        (secondRelCup r s hα hβ hmv x y) =
      DeRhamCohomology.cup (secondRelProjCohom r α hα x) (secondRelProjCohom s β hβ y) := by
  obtain ⟨a, rfl⟩ := secondRelCohomMk_surjective r α hα x
  obtain ⟨b, rfl⟩ := secondRelCohomMk_surjective s β hβ y
  rw [secondRelCup_mk, twoCupMk_def, secondRelProjCohom_mk, secondRelProjCohom_mk,
    secondRelProjCohom_mk, DeRhamCohomology.cup_mk]
  congr 1; apply Subtype.ext
  exact twoCupClosed_fst r s hα hβ hmv a b

/-- **Graded commutativity of the two-map relative cup product**:
$y \smile x = (-1)^{rs}\,(x \smile y)$ across `joinSwap` and `secondRelCohomCastDeg`. -/
theorem secondRelCup_comm {r s : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : SecondRelCohomology r α hα) (y : SecondRelCohomology s β hβ) :
    secondRelMapCohom (s + r) (joinSwap α β).dSmooth (dSmooth_joinMap hβ hα)
        (joinMap_comp_joinSwap α β)
        (secondRelCup s r hβ hα (hasMayerVietorisSurj_symm hmv) y x) =
      (-1 : ℝ) ^ (r * s) •
        secondRelCohomCastDeg (Nat.add_comm r s) (joinMap α β) (dSmooth_joinMap hα hβ)
          (secondRelCup r s hα hβ hmv x y) := by
  obtain ⟨a, rfl⟩ := secondRelCohomMk_surjective r α hα x
  obtain ⟨b, rfl⟩ := secondRelCohomMk_surjective s β hβ y
  rw [secondRelCup_mk, secondRelCup_mk]
  exact twoCupMk_comm hα hβ hmv a b

end TwoMapCup

end Papers.arxiv_2306_06478

end

end

/-! ### 2. Iterated relative cup product and vanishing for MV-admissible families -/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

section IteratedSecondCup

universe u v

/-- Iterated Mayer-Vietoris surjectivity predicate along the left-associated binary join tower of
a finite family of maps `α : ∀ i : Fin (n + 1), U i → X`. -/
@[expose] def HasIterMayerVietorisSurj {X : Type v} :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} [∀ i, DiffeologicalSpace (U i)],
      (∀ i, U i → X) → Prop
  | 0, _, _, _ => True
  | n + 1, _, _, α =>
      HasIterMayerVietorisSurj (fun i : Fin (n + 1) ↦ α i.castSucc) ∧
        HasMayerVietorisSurj (iterJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc))
          (α (Fin.last (n + 1)))

/-- For a single map (`n = 0`), `HasIterMayerVietorisSurj` holds trivially. -/
theorem hasIterMayerVietorisSurj_zero {X : Type v} {U : Fin 1 → Type u}
    [∀ i, DiffeologicalSpace (U i)] (α : ∀ i, U i → X) :
    HasIterMayerVietorisSurj α :=
  trivial

/-- For two maps (`n = 1`), `HasIterMayerVietorisSurj` reduces to binary `HasMayerVietorisSurj`. -/
theorem hasIterMayerVietorisSurj_two_iff {X : Type v} {U : Fin 2 → Type u}
    [∀ i, DiffeologicalSpace (U i)] (α : ∀ i, U i → X) :
    HasIterMayerVietorisSurj α ↔ HasMayerVietorisSurj (α 0) (α 1) :=
  (true_and _).to_iff

/-- Iterated left-associated second relative cup product of `n + 1` relative classes under
`HasIterMayerVietorisSurj α`, landing in `SecondRelCohomology` of `iterJoinMap α`. -/
@[expose] def iterSecondRelCup {X : Type v} [DiffeologicalSpace X] :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} [∀ i, DiffeologicalSpace (U i)]
      {α : ∀ i, U i → X} (hα : ∀ i, DSmooth (α i)),
      HasIterMayerVietorisSurj α → {deg : Fin (n + 1) → ℕ} →
      (∀ i, SecondRelCohomology (deg i) (α i) (hα i)) →
        SecondRelCohomology (iterDeg deg) (iterJoinMap α) (dSmooth_iterJoinMap hα)
  | 0, _, _, _, _, _, _, c => c 0
  | n + 1, _, _, _, hα, hmv, deg, c =>
      secondRelCup
        (iterDeg (fun i : Fin (n + 1) ↦ deg i.castSucc)) (deg (Fin.last (n + 1)))
        (dSmooth_iterJoinMap fun i ↦ hα i.castSucc) (hα (Fin.last (n + 1)))
        hmv.2
        (iterSecondRelCup (fun i ↦ hα i.castSucc) hmv.1 (fun i ↦ c i.castSucc))
        (c (Fin.last (n + 1)))

/-- **Iterated Spanier lemma**: `secondRelProjCohom` sends the iterated second relative cup product
to the iterated absolute De Rham cup product `iterAbsCup`. -/
theorem secondRelProjCohom_iterSecondRelCup {X : Type v} [DiffeologicalSpace X] :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} [∀ i, DiffeologicalSpace (U i)]
      {α : ∀ i, U i → X} (hα : ∀ i, DSmooth (α i)) (hmv : HasIterMayerVietorisSurj α)
      {deg : Fin (n + 1) → ℕ} (c : ∀ i, SecondRelCohomology (deg i) (α i) (hα i)),
      secondRelProjCohom (iterDeg deg) (iterJoinMap α) (dSmooth_iterJoinMap hα)
          (iterSecondRelCup hα hmv c) =
        iterAbsCup (fun i ↦ secondRelProjCohom (deg i) (α i) (hα i) (c i))
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, α, hα, hmv, deg, c =>
      (secondRelCup_proj
          (dSmooth_iterJoinMap fun i ↦ hα i.castSucc) (hα (Fin.last (n + 1)))
          hmv.2
          (iterSecondRelCup (fun i ↦ hα i.castSucc) hmv.1 (fun i ↦ c i.castSucc))
          (c (Fin.last (n + 1)))).trans (by
        rw [show iterAbsCup (fun i ↦ secondRelProjCohom (deg i) (α i) (hα i) (c i)) =
            DeRhamCohomology.cup
              (iterAbsCup (fun i : Fin (n + 1) ↦
                secondRelProjCohom (deg i.castSucc) (α i.castSucc) (hα i.castSucc)
                  (c i.castSucc)))
              (secondRelProjCohom (deg (Fin.last (n + 1))) (α (Fin.last (n + 1)))
                (hα (Fin.last (n + 1))) (c (Fin.last (n + 1)))) from rfl,
          secondRelProjCohom_iterSecondRelCup (fun i ↦ hα i.castSucc) hmv.1
            (fun i ↦ c i.castSucc)])

/-- **Cup-product vanishing for Mayer-Vietoris admissible generating families**: if
`α : Fin (n + 1) → OpenPlot X` is a generating family satisfying `HasIterMayerVietorisSurj` whose
positive-degree horizontal pullbacks vanish (`horizPullbackCohom (k + 1) = 0`), then every
iterated cup product of `n + 1` positive-degree De Rham cohomology classes on `X` vanishes. -/
theorem iterAbsCup_eq_zero_of_isGeneratingFamily_horizNull_mv {X : Type v}
    [DiffeologicalSpace X] {n : ℕ} (α : Fin (n + 1) → OpenPlot X)
    (hgen : IsGeneratingFamily α)
    (hmv : HasIterMayerVietorisSurj (fun i ↦ (α i).toFun))
    (hnull : ∀ i k, horizPullbackCohom (k + 1) (α i).toFun (α i).dSmooth_toFun = 0)
    {deg : Fin (n + 1) → ℕ} (hdeg : ∀ i, 0 < deg i)
    (c : ∀ i, RealDeRhamCohomology (deg i) X) :
    iterAbsCup c = 0 := by
  have hsurj : ∀ i : Fin (n + 1),
      Function.Surjective (secondRelProjCohom (deg i) (α i).toFun (α i).dSmooth_toFun) := by
    intro i
    apply secondRelProjCohom_surjective_of_horizPullbackCohom_eq_zero
    rw [← Nat.succ_pred_eq_of_pos (hdeg i)]
    exact hnull i _
  let J : ∀ i : Fin (n + 1), SecondRelCohomology (deg i) (α i).toFun (α i).dSmooth_toFun :=
    fun i ↦ (hsurj i (c i)).choose
  have hJ : ∀ i, secondRelProjCohom (deg i) (α i).toFun (α i).dSmooth_toFun (J i) = c i :=
    fun i ↦ (hsurj i (c i)).choose_spec
  have hcup_zero : iterSecondRelCup (fun i ↦ (α i).dSmooth_toFun) hmv J = 0 :=
    @Subsingleton.elim _
      (subsingleton_secondRelCohomology_iterJoin_of_isGeneratingFamily α hgen (iterDeg deg)) _ _
  calc iterAbsCup c
      = iterAbsCup (fun i ↦
          secondRelProjCohom (deg i) (α i).toFun (α i).dSmooth_toFun (J i)) := by
          congr 1; funext i; exact (hJ i).symm
    _ = secondRelProjCohom (iterDeg deg) (iterJoinMap fun i ↦ (α i).toFun)
          (dSmooth_iterJoinMap fun i ↦ (α i).dSmooth_toFun)
          (iterSecondRelCup (fun i ↦ (α i).dSmooth_toFun) hmv J) :=
          (secondRelProjCohom_iterSecondRelCup (fun i ↦ (α i).dSmooth_toFun) hmv J).symm
    _ = 0 := by rw [hcup_zero, map_zero]

end IteratedSecondCup

end Papers.arxiv_2306_06478
