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

public import Papers.arxiv_2306_06478.SingleCupProduct

/-!
# Two-Map Relative Cup Product Cocycle Construction

This module constructs the cocycle representative for the repaired two-map relative cup product
under `HasMayerVietorisSurj`, and establishes left `ℝ`-linearity and vanishing on left coboundaries
for Enrique Macías-Virgós and Reihaneh Mehrabi, *Relative De Rham cohomology in diffeological
spaces* (`arXiv:2306.06478v1`, Section 11):

1. **Mayer-Vietoris pullback and join lifts**: helpers `liftMvJ` and `liftMvPi`, boundary
   kernel identities, and degree-transport compatibility on `mvJ`/`mvPi`.
2. **Cocycle construction `twoCupClosed` and `twoCupMk`**: the bilinear cocycle pieces
   `twoCupLeftPiece`, `twoCupRightPiece`, `twoCupCrossPiece`, the key Mayer-Vietoris differential
   identity `twoCup_key_identity`, cocycle closedness `twoCup_succ_succ_closed`, and the
   choice-independent cohomology map `twoCupMk`.
3. **Left linearity and left coboundary invariance**: `twoCupMk_add_left`, `twoCupMk_smul_left`,
   and `twoCupMk_exact_left`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06478.liftMvJ`, `Papers.arxiv_2306_06478.liftMvPi`.
* `Papers.arxiv_2306_06478.twoCupCrossPiece`, `Papers.arxiv_2306_06478.twoCupLeftPiece`,
  `Papers.arxiv_2306_06478.twoCupRightPiece`, `Papers.arxiv_2306_06478.twoCupClosed`,
  `Papers.arxiv_2306_06478.twoCupMk`, `Papers.arxiv_2306_06478.twoCupMk_add_left`,
  `Papers.arxiv_2306_06478.twoCupMk_smul_left`, `Papers.arxiv_2306_06478.twoCupMk_exact_left`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 11 (`\label{DEF2-CUP}`, well-definedness of the two-map relative cup product).

## Formalization Notes

Constructs the cocycle for `DEF2-CUP` under `HasMayerVietorisSurj α β` because glue-free horizontal
extension across joins fails without partitions of unity; see
`Papers/arxiv_2306_06478/README.md` (`## Formalization Notes`, §3).
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### Private pullback, cast, and Mayer-Vietoris helper lemmas -/

section Helpers

private lemma pullback_congr {k : ℕ} {A B : Type*} [DiffeologicalSpace A] [DiffeologicalSpace B]
    {f g : A → B} (hf : DSmooth f) (hg : DSmooth g) (hfg : f = g)
    (ω : RealDifferentialForm k B) :
    DifferentialForm.pullback hf ω = DifferentialForm.pullback hg ω := by
  subst hfg; rfl

private lemma pullback_pullback_congr {k : ℕ} {P A B X : Type*}
    [DiffeologicalSpace P] [DiffeologicalSpace A] [DiffeologicalSpace B] [DiffeologicalSpace X]
    {f₁ : P → A} {g₁ : A → X} {f₂ : P → B} {g₂ : B → X}
    (hf₁ : DSmooth f₁) (hg₁ : DSmooth g₁) (hf₂ : DSmooth f₂) (hg₂ : DSmooth g₂)
    (h : g₁ ∘ f₁ = g₂ ∘ f₂) (ω : RealDifferentialForm k X) :
    DifferentialForm.pullback hf₁ (DifferentialForm.pullback hg₁ ω) =
      DifferentialForm.pullback hf₂ (DifferentialForm.pullback hg₂ ω) :=
  (DifferentialForm.pullback_comp_apply hf₁ hg₁ ω).symm.trans <|
    (pullback_congr (hg₁.comp hf₁) (hg₂.comp hf₂) h ω).trans
      (DifferentialForm.pullback_comp_apply hf₂ hg₂ ω)

private lemma castDeg_zero {k l : ℕ} (h : k = l) {X : Type*} [DiffeologicalSpace X] :
    DifferentialForm.castDeg h (0 : RealDifferentialForm k X) = 0 := by
  subst h; rfl

private lemma castDeg_eq_self {k : ℕ} (h : k = k) {X : Type*} [DiffeologicalSpace X]
    (ω : RealDifferentialForm k X) : DifferentialForm.castDeg h ω = ω := rfl

private lemma horizCastDeg_zero {k l : ℕ} (h : k = l) {U X : Type*} [DiffeologicalSpace U]
    (α : U → X) : horizCastDeg h α 0 = 0 := by
  subst h; rfl

private lemma horizShiftCastDeg_eq_horizCastDeg {k l : ℕ} (h₁ : k + 1 = l + 1) (h₂ : k = l)
    {U X : Type*} [DiffeologicalSpace U] (α : U → X) (θ : horizForms k α) :
    horizShiftCastDeg h₁ α θ = horizCastDeg h₂ α θ :=
  horizShiftCastDeg_succ h₂ α θ

private lemma horizShiftExtDeriv_add_succ (r s : ℕ) {U X : Type*} [DiffeologicalSpace U]
    (α : U → X) (θ : horizForms (r + s) α) :
    horizShiftExtDeriv (r + (s + 1)) α θ = horizExtDeriv (r + s) α θ :=
  rfl

private lemma mem_secondRelExactForms_add_succ_iff {r s : ℕ} {U X : Type*} [DiffeologicalSpace U]
    [DiffeologicalSpace X] {α : U → X} {hα : DSmooth α} {x : SecondRelForms (r + (s + 1)) α} :
    x ∈ secondRelExactForms (r + (s + 1)) α hα ↔
      ∃ y : SecondRelForms (r + s) α, secondRelDiff (r + s) α hα y = x :=
  mem_secondRelExactForms_succ_iff (r := r + s)

private lemma horizCastDeg_extDeriv_extDeriv {k l m : ℕ} (h₁ : k + 1 = l) (h₂ : l + 1 = m)
    {U X : Type*} [DiffeologicalSpace U] (α : U → X) (u : horizForms k α) :
    horizCastDeg h₂ α (horizExtDeriv l α (horizCastDeg h₁ α (horizExtDeriv k α u))) = 0 := by
  rw [horizExtDeriv_horizCastDeg, horizCastDeg_horizCastDeg, horizExtDeriv_horizExtDeriv,
    horizCastDeg_zero]

private lemma horizCastDeg_sub {k l : ℕ} (h : k = l) {U X : Type*} [DiffeologicalSpace U]
    (α : U → X) (θ₁ θ₂ : horizForms k α) :
    horizCastDeg h α (θ₁ - θ₂) = horizCastDeg h α θ₁ - horizCastDeg h α θ₂ := by
  subst h; rfl

private lemma horizCastDeg_neg {k l : ℕ} (h : k = l) {U X : Type*} [DiffeologicalSpace U]
    (α : U → X) (θ : horizForms k α) :
    horizCastDeg h α (-θ) = -horizCastDeg h α θ := by
  subst h; rfl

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

private lemma mvJ_horizPullback {k : ℕ} {U V X : Type*} [DiffeologicalSpace U]
    [DiffeologicalSpace V] [DiffeologicalSpace X] {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (ω : RealDifferentialForm k X) :
    mvJ k α β (horizPullback k (joinMap α β) (dSmooth_joinMap hα hβ) ω) =
      (horizPullback k α hα ω, horizPullback k β hβ ω) :=
  Prod.ext
    (horizPullbackComp_horizPullback k dSmooth_joinInl (dSmooth_joinMap hα hβ) hα
      joinMap_comp_joinInl ω)
    (horizPullbackComp_horizPullback k dSmooth_joinInr (dSmooth_joinMap hα hβ) hβ
      joinMap_comp_joinInr ω)

private lemma mvJ_horizExtDeriv_add_succ (r s : ℕ) {U V X : Type*} [DiffeologicalSpace U]
    [DiffeologicalSpace V] (α : U → X) (β : V → X) (ρ : horizForms (r + s) (joinMap α β)) :
    mvJ (r + (s + 1)) α β (horizExtDeriv (r + s) (joinMap α β) ρ) =
      (horizExtDeriv (r + s) α (mvJ (r + s) α β ρ).1,
        horizExtDeriv (r + s) β (mvJ (r + s) α β ρ).2) :=
  mvJ_extDeriv (r + s) α β ρ

private lemma mvJ_horizCastDeg_horizExtDeriv {k l : ℕ} {U V X : Type*} [DiffeologicalSpace U]
    [DiffeologicalSpace V] (h : k + 1 = l) (α : U → X) (β : V → X)
    (ρ : horizForms k (joinMap α β)) :
    mvJ l α β (horizCastDeg h (joinMap α β) (horizExtDeriv k (joinMap α β) ρ)) =
      (horizCastDeg h α (horizExtDeriv k α (mvJ k α β ρ).1),
        horizCastDeg h β (horizExtDeriv k β (mvJ k α β ρ).2)) := by
  rw [mvJ_horizCastDeg, mvJ_extDeriv]

private lemma neg_one_pow_add_one (r : ℕ) : (-1 : ℝ) ^ (r + 1) = -(-1 : ℝ) ^ r := by
  rw [pow_succ, mul_neg_one]

private lemma neg_one_pow_sq (r : ℕ) : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma neg_one_pow_two_mul (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_pow_two, one_pow]

private lemma extDeriv_wedge_zero_of_closed {r : ℕ} {X : Type*} [DiffeologicalSpace X]
    {α : RealDifferentialForm r X} {β : RealDifferentialForm 0 X}
    (hβ : DifferentialForm.extDeriv β = 0) :
    DifferentialForm.extDeriv (DifferentialForm.wedge α β) =
      DifferentialForm.wedge (DifferentialForm.extDeriv α) β := by
  have h := DifferentialForm.extDeriv_wedge α β
  rw [hβ, map_zero, castDeg_zero, smul_zero, add_zero (DifferentialForm.castDeg _ _)] at h
  exact (congrArg (DifferentialForm.castDeg (show r + 0 + 1 = (r + 1) + 0 by rfl)) h).trans
    (by rw [DifferentialForm.castDeg_castDeg]; rfl)

private lemma horizPullback_wedge_zero_right {r : ℕ} {U X : Type*} [DiffeologicalSpace U]
    [DiffeologicalSpace X] (α : U → X) (hα : DSmooth α)
    (ω₁ : RealDifferentialForm r X) (ω₂ : RealDifferentialForm 0 X) :
    horizPullback r α hα (DifferentialForm.wedge ω₁ ω₂) =
      horizWedge r 0 α (horizPullback r α hα ω₁) (horizPullback 0 α hα ω₂) :=
  Subtype.ext (DifferentialForm.pullback_wedge hα ω₁ ω₂)

private lemma horizExtDeriv_horizWedge_zero_of_closed {r : ℕ} {U X : Type*}
    [DiffeologicalSpace U] (α : U → X) (θ : horizForms r α)
    {τ : horizForms 0 α} (hτ : horizExtDeriv 0 α τ = 0) :
    horizExtDeriv r α (horizWedge r 0 α θ τ) =
      horizWedge (r + 1) 0 α (horizExtDeriv r α θ) τ := by
  have hτ' : DifferentialForm.extDeriv τ.1 = 0 := congrArg Subtype.val hτ
  apply Subtype.ext
  rw [horizExtDeriv_coe, horizWedge_coe, horizWedge_coe, extDeriv_wedge_zero_of_closed hτ',
    horizExtDeriv_coe]

private lemma horizExtDeriv_sub_castDeg_extDeriv {k l : ℕ} (h : k + 1 = l) {U X : Type*}
    [DiffeologicalSpace U] (α : U → X) (a : horizForms l α) (u : horizForms k α) :
    horizExtDeriv l α (a - horizCastDeg h α (horizExtDeriv k α u)) = horizExtDeriv l α a := by
  rw [map_sub, horizExtDeriv_horizCastDeg, horizExtDeriv_horizExtDeriv, horizCastDeg_zero,
    sub_zero]

end Helpers

/-! ### 1. Cocycle pieces, lifting, and closedness -/

section TwoMapCocycle

universe u v w

variable {U : Type u} {V : Type v} {X : Type w}
variable [DiffeologicalSpace U] [DiffeologicalSpace V]

/-- Chosen Mayer-Vietoris join preimage `η ∈ Ω^k(α * β)` of a pair `(θ, τ) ∈ ker(mvPi k α β)`. -/
def liftMvJ (k : ℕ) {α : U → X} {β : V → X}
    (p : horizForms k α × horizForms k β) (hp : mvPi k α β p = 0) :
    horizForms k (joinMap α β) :=
  ((mv_exact k α β).symm.le (LinearMap.mem_ker.mpr hp)).choose

/-- Specification of `liftMvJ`: `mvJ k α β (liftMvJ k p hp) = p`. -/
theorem mvJ_liftMvJ (k : ℕ) {α : U → X} {β : V → X}
    (p : horizForms k α × horizForms k β) (hp : mvPi k α β p = 0) :
    mvJ k α β (liftMvJ k p hp) = p :=
  ((mv_exact k α β).symm.le (LinearMap.mem_ker.mpr hp)).choose_spec

/-- Chosen Mayer-Vietoris surjectivity lift `(u, v) ∈ Ω^k(α) × Ω^k(β)` of `c ∈ Ω^k(p_X)`. -/
def liftMvPi (k : ℕ) {α : U → X} {β : V → X}
    (hmv : HasMayerVietorisSurj α β) (c : horizForms k (pbMap α β)) :
    horizForms k α × horizForms k β :=
  (hmv k c).choose

/-- Specification of `liftMvPi`: `mvPi k α β (liftMvPi k hmv c) = c`. -/
theorem mvPi_liftMvPi (k : ℕ) {α : U → X} {β : V → X}
    (hmv : HasMayerVietorisSurj α β) (c : horizForms k (pbMap α β)) :
    mvPi k α β (liftMvPi k hmv c) = c :=
  (hmv k c).choose_spec

/-- Cross term `(-1)^r' • (p_U* θ ∧ p_V* τ)` on the pullback `Pullback α β`. -/
@[expose] def twoCupCrossPiece (r' s' : ℕ) (α : U → X) (β : V → X)
    (θ : horizForms r' α) (τ : horizForms s' β) :
    horizForms (r' + s') (pbMap α β) :=
  (-1 : ℝ) ^ r' • horizWedge r' s' (pbMap α β)
    (horizPullbackComp r' (dSmooth_pbFst (α := α) (β := β)) pbMap_eq_left.symm θ)
    (horizPullbackComp s' (dSmooth_pbSnd (α := α) (β := β)) pbMap_eq_right.symm τ)

/-- Underlying differential form of `twoCupCrossPiece`. -/
theorem twoCupCrossPiece_coe (r' s' : ℕ) (α : U → X) (β : V → X)
    (θ : horizForms r' α) (τ : horizForms s' β) :
    ((twoCupCrossPiece r' s' α β θ τ : horizForms (r' + s') (pbMap α β)) :
        RealDifferentialForm (r' + s') (Pullback α β)) =
      (-1 : ℝ) ^ r' • DifferentialForm.wedge
        (DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β)) θ.1)
        (DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := β)) τ.1) :=
  rfl

variable [DiffeologicalSpace X]

private lemma mvPi_zero_snd_zero_left {k : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (ω : RealDifferentialForm 0 X)
    (hω : horizPullback 0 α hα ω = 0) (τ : horizForms k β) :
    mvPi (0 + k) α β (0, horizWedge 0 k β (horizPullback 0 β hβ ω) τ) = 0 := by
  apply Subtype.ext
  rw [mvPi_apply_coe]; dsimp only
  have hpb : DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := β))
      (DifferentialForm.pullback hβ ω) = 0 := by
    rw [pullback_pullback_congr dSmooth_pbSnd hβ dSmooth_pbFst hα
      (pbMap_eq_right.symm.trans pbMap_eq_left),
      show DifferentialForm.pullback hα ω = 0 from congrArg Subtype.val hω, map_zero]
  simp only [Submodule.coe_zero, map_zero, zero_sub, horizWedge_coe, horizPullback_coe]
  rw [DifferentialForm.pullback_wedge, hpb, map_zero, LinearMap.zero_apply, neg_zero]

private lemma mvPi_fst_zero_zero_right {k : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (θ : horizForms k α)
    (μ : RealDifferentialForm 0 X) (hμ : horizPullback 0 β hβ μ = 0) :
    mvPi (k + 0) α β (horizWedge k 0 α θ (horizPullback 0 α hα μ), 0) = 0 := by
  apply Subtype.ext
  rw [mvPi_apply_coe]; dsimp only
  have hpb : DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β))
      (DifferentialForm.pullback hα μ) = 0 := by
    rw [pullback_pullback_congr dSmooth_pbFst hα dSmooth_pbSnd hβ
      (pbMap_eq_left.symm.trans pbMap_eq_right),
      show DifferentialForm.pullback hβ μ = 0 from congrArg Subtype.val hμ, map_zero]
  simp only [Submodule.coe_zero, map_zero, sub_zero, horizWedge_coe, horizPullback_coe]
  rw [DifferentialForm.pullback_wedge, hpb, map_zero]

/-- Left chart component `θ ∧ α* μ` in the positive-degree two-map cup product. -/
@[expose] def twoCupLeftPiece (r' s' : ℕ) {α : U → X} (hα : DSmooth α)
    (θ : horizForms r' α) (μ : RealDifferentialForm (s' + 1) X) :
    horizForms (r' + 1 + s') α :=
  horizCastDeg (show r' + (s' + 1) = r' + 1 + s' by omega) α
    (horizWedge r' (s' + 1) α θ (horizPullback (s' + 1) α hα μ))

/-- Right chart component `(-1)^(r' + 1) • (β* ω ∧ τ)` in the positive-degree two-map cup
product. -/
@[expose] def twoCupRightPiece (r' s' : ℕ) {β : V → X} (hβ : DSmooth β)
    (ω : RealDifferentialForm (r' + 1) X) (τ : horizForms s' β) :
    horizForms (r' + 1 + s') β :=
  (-1 : ℝ) ^ (r' + 1) • horizWedge (r' + 1) s' β (horizPullback (r' + 1) β hβ ω) τ

/-- Gluing target pair `(θ ∧ α* μ - d u, (-1)^(r' + 1) • (β* ω ∧ τ) - d v)` in `Ω(α) × Ω(β)`. -/
@[expose] def twoCupLiftTarget {r' s' : ℕ} {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    (x : secondRelClosedForms (r' + 1) α hα) (y : secondRelClosedForms (s' + 1) β hβ)
    (u : horizForms (r' + s') α) (v : horizForms (r' + s') β) :
    horizForms (r' + 1 + s') α × horizForms (r' + 1 + s') β :=
  (twoCupLeftPiece r' s' hα x.1.2 y.1.1 -
      horizCastDeg (show r' + s' + 1 = r' + 1 + s' by omega) α (horizExtDeriv (r' + s') α u),
    twoCupRightPiece r' s' hβ x.1.1 y.1.2 -
      horizCastDeg (show r' + s' + 1 = r' + 1 + s' by omega) β (horizExtDeriv (r' + s') β v))

/-- Underlying differential form of `twoCupLeftPiece`. -/
theorem twoCupLeftPiece_coe (r' s' : ℕ) {α : U → X} (hα : DSmooth α)
    (θ : horizForms r' α) (μ : RealDifferentialForm (s' + 1) X) :
    ((twoCupLeftPiece r' s' hα θ μ : horizForms (r' + 1 + s') α) :
        RealDifferentialForm (r' + 1 + s') U) =
      DifferentialForm.castDeg (show r' + (s' + 1) = r' + 1 + s' by omega)
        (DifferentialForm.wedge θ.1 (DifferentialForm.pullback hα μ)) := by
  simp only [twoCupLeftPiece, horizCastDeg_coe, horizWedge_coe, horizPullback_coe]

/-- Underlying differential form of `twoCupRightPiece`. -/
theorem twoCupRightPiece_coe (r' s' : ℕ) {β : V → X} (hβ : DSmooth β)
    (ω : RealDifferentialForm (r' + 1) X) (τ : horizForms s' β) :
    ((twoCupRightPiece r' s' hβ ω τ : horizForms (r' + 1 + s') β) :
        RealDifferentialForm (r' + 1 + s') V) =
      (-1 : ℝ) ^ (r' + 1) • DifferentialForm.wedge (DifferentialForm.pullback hβ ω) τ.1 :=
  rfl

/-- First component of `twoCupLiftTarget`. -/
theorem twoCupLiftTarget_fst {r' s' : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β)
    (x : secondRelClosedForms (r' + 1) α hα) (y : secondRelClosedForms (s' + 1) β hβ)
    (u : horizForms (r' + s') α) (v : horizForms (r' + s') β) :
    (twoCupLiftTarget hα hβ x y u v).1 =
      twoCupLeftPiece r' s' hα x.1.2 y.1.1 -
        horizCastDeg (show r' + s' + 1 = r' + 1 + s' by omega) α (horizExtDeriv (r' + s') α u) :=
  rfl

/-- Second component of `twoCupLiftTarget`. -/
theorem twoCupLiftTarget_snd {r' s' : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β)
    (x : secondRelClosedForms (r' + 1) α hα) (y : secondRelClosedForms (s' + 1) β hβ)
    (u : horizForms (r' + s') α) (v : horizForms (r' + s') β) :
    (twoCupLiftTarget hα hβ x y u v).2 =
      twoCupRightPiece r' s' hβ x.1.1 y.1.2 -
        horizCastDeg (show r' + s' + 1 = r' + 1 + s' by omega) β (horizExtDeriv (r' + s') β v) :=
  rfl

private lemma twoCup_key_identity (r' s' : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β)
    (x : secondRelClosedForms (r' + 1) α hα) (y : secondRelClosedForms (s' + 1) β hβ) :
    mvPi (r' + 1 + s') α β
        (twoCupLeftPiece r' s' hα x.1.2 y.1.1, twoCupRightPiece r' s' hβ x.1.1 y.1.2) =
      horizCastDeg (show r' + s' + 1 = r' + 1 + s' by omega) (pbMap α β)
        (horizExtDeriv (r' + s') (pbMap α β)
          (twoCupCrossPiece r' s' α β x.1.2 y.1.2)) := by
  have hx := mem_secondRelClosedForms_iff_components.mp x.2
  have hy := mem_secondRelClosedForms_iff_components.mp y.2
  have hx_d : DifferentialForm.extDeriv x.1.2.1 = DifferentialForm.pullback hα x.1.1 :=
    congrArg Subtype.val ((horizShiftExtDeriv_succ r' α x.1.2).symm.trans hx.2.symm)
  have hy_d : DifferentialForm.extDeriv y.1.2.1 = DifferentialForm.pullback hβ y.1.1 :=
    congrArg Subtype.val ((horizShiftExtDeriv_succ s' β y.1.2).symm.trans hy.2.symm)
  have hpb_x : DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β))
        (DifferentialForm.extDeriv x.1.2.1) =
      DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := β))
        (DifferentialForm.pullback hβ x.1.1) := by
    rw [hx_d]
    exact pullback_pullback_congr dSmooth_pbFst hα dSmooth_pbSnd hβ
      (pbMap_eq_left.symm.trans pbMap_eq_right) x.1.1
  have hpb_y : DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := β))
        (DifferentialForm.extDeriv y.1.2.1) =
      DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β))
        (DifferentialForm.pullback hα y.1.1) := by
    rw [hy_d]
    exact pullback_pullback_congr dSmooth_pbSnd hβ dSmooth_pbFst hα
      (pbMap_eq_right.symm.trans pbMap_eq_left) y.1.1
  apply Subtype.ext; dsimp only [twoCupLeftPiece, twoCupRightPiece, twoCupCrossPiece]
  simp only [mvPi_apply_coe, horizCastDeg_coe, horizExtDeriv_coe, SetLike.val_smul,
    horizWedge_coe, horizPullback_coe, horizPullbackComp_coe]
  rw [map_smul, map_smul, map_smul, DifferentialForm.extDeriv_wedge, map_add, map_smul,
    DifferentialForm.castDeg_castDeg, DifferentialForm.castDeg_castDeg, smul_add, smul_smul,
    neg_one_pow_sq, one_smul, DifferentialForm.pullback_castDeg, DifferentialForm.pullback_wedge,
    DifferentialForm.pullback_wedge, ← DifferentialForm.pullback_extDeriv,
    ← DifferentialForm.pullback_extDeriv, hpb_x, hpb_y, sub_eq_add_neg, ← neg_smul,
    show -(-1 : ℝ) ^ (r' + 1) = (-1 : ℝ) ^ r' from neg_one_pow_add_one r' ▸ neg_neg _,
    add_comm (DifferentialForm.castDeg _ _)]
  rfl

/-- Compatibility kernel condition ensuring `twoCupLiftTarget hα hβ x y u v ∈ ker mvPi`. -/
theorem twoCup_succ_succ_ker {r' s' : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (x : secondRelClosedForms (r' + 1) α hα)
    (y : secondRelClosedForms (s' + 1) β hβ)
    {u : horizForms (r' + s') α} {v : horizForms (r' + s') β}
    (huv : mvPi (r' + s') α β (u, v) = twoCupCrossPiece r' s' α β x.1.2 y.1.2) :
    mvPi (r' + 1 + s') α β (twoCupLiftTarget hα hβ x y u v) = 0 := by
  have hsub : twoCupLiftTarget hα hβ x y u v =
      (twoCupLeftPiece r' s' hα x.1.2 y.1.1, twoCupRightPiece r' s' hβ x.1.1 y.1.2) -
        (horizCastDeg (show r' + s' + 1 = r' + 1 + s' by omega) α (horizExtDeriv (r' + s') α u),
          horizCastDeg (show r' + s' + 1 = r' + 1 + s' by omega) β
            (horizExtDeriv (r' + s') β v)) := rfl
  rw [hsub, map_sub, twoCup_key_identity, mvPi_horizCastDeg, mvPi_extDeriv (r' + s') α β (u, v),
    huv, sub_self]

/-- Cocycle closedness of `(x.1.1 ∧ y.1.1, η)` whenever `mvJ η = twoCupLiftTarget x y u v`. -/
theorem twoCup_succ_succ_closed {r' s' : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (x : secondRelClosedForms (r' + 1) α hα)
    (y : secondRelClosedForms (s' + 1) β hβ)
    {u : horizForms (r' + s') α} {v : horizForms (r' + s') β}
    {η : horizForms (r' + 1 + s') (joinMap α β)}
    (hη : mvJ (r' + 1 + s') α β η = twoCupLiftTarget hα hβ x y u v) :
    ((DifferentialForm.wedge x.1.1 y.1.1, η) :
        SecondRelForms ((r' + 1) + (s' + 1)) (joinMap α β)) ∈
      secondRelClosedForms ((r' + 1) + (s' + 1)) (joinMap α β) (dSmooth_joinMap hα hβ) := by
  have hx := mem_secondRelClosedForms_iff_components.mp x.2
  have hy := mem_secondRelClosedForms_iff_components.mp y.2
  have hx_d : DifferentialForm.extDeriv x.1.2.1 = DifferentialForm.pullback hα x.1.1 :=
    congrArg Subtype.val ((horizShiftExtDeriv_succ r' α x.1.2).symm.trans hx.2.symm)
  have hy_d : DifferentialForm.extDeriv y.1.2.1 = DifferentialForm.pullback hβ y.1.1 :=
    congrArg Subtype.val ((horizShiftExtDeriv_succ s' β y.1.2).symm.trans hy.2.symm)
  rw [mem_secondRelClosedForms_iff_components]
  refine ⟨DifferentialForm.wedge_mem_closedForms hx.1 hy.1, ?_⟩
  symm; apply mvJ_injective ((r' + 1) + (s' + 1)) α β; dsimp only
  rw [horizShiftExtDeriv_add_succ (r' + 1) s', mvJ_horizExtDeriv_add_succ (r' + 1) s', hη,
    mvJ_horizPullback hα hβ]
  apply Prod.ext <;> dsimp only [twoCupLiftTarget] <;>
    rw [horizExtDeriv_sub_castDeg_extDeriv] <;> apply Subtype.ext
  · simp only [twoCupLeftPiece, horizExtDeriv_coe, horizCastDeg_coe, horizWedge_coe,
      horizPullback_coe]
    rw [DifferentialForm.extDeriv_castDeg, DifferentialForm.extDeriv_wedge, hx_d,
      ← DifferentialForm.pullback_extDeriv, hy.1, map_zero, map_zero, castDeg_zero, smul_zero,
      add_zero (DifferentialForm.castDeg _ _), DifferentialForm.castDeg_castDeg,
      DifferentialForm.pullback_wedge]
    rfl
  · simp only [twoCupRightPiece, horizExtDeriv_coe, SetLike.val_smul, horizWedge_coe,
      horizPullback_coe]
    rw [map_smul, DifferentialForm.extDeriv_wedge, ← DifferentialForm.pullback_extDeriv, hx.1,
      map_zero, map_zero, LinearMap.zero_apply, castDeg_zero,
      zero_add ((-1 : ℝ) ^ (r' + 1) • DifferentialForm.castDeg _ _), smul_smul,
      neg_one_pow_sq, one_smul, hy_d, DifferentialForm.pullback_wedge]
    rfl

/-- Cocycle representative for the repaired two-map relative cup product under
`HasMayerVietorisSurj α β`. -/
def twoCupClosed (r s : ℕ) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s β hβ) :
    secondRelClosedForms (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) :=
  match r, s with
  | 0, 0 =>
    ⟨(DifferentialForm.wedge x.1.1 y.1.1, 0), by
      have hx := mem_secondRelClosedForms_iff_components.mp x.2
      have hy := mem_secondRelClosedForms_iff_components.mp y.2
      have hx0 : horizPullback 0 α hα x.1.1 = 0 := hx.2.trans (horizShiftExtDeriv_zero α x.1.2)
      have hy0 : horizPullback 0 β hβ y.1.1 = 0 := hy.2.trans (horizShiftExtDeriv_zero β y.1.2)
      rw [mem_secondRelClosedForms_iff_components]
      refine ⟨DifferentialForm.wedge_mem_closedForms hx.1 hy.1, ?_⟩
      rw [horizShiftExtDeriv_zero]
      apply mvJ_injective 0 α β; dsimp only
      rw [mvJ_horizPullback hα hβ, map_zero, horizPullback_wedge_zero_right,
        horizPullback_wedge_zero_right, hx0, hy0, map_zero, LinearMap.zero_apply, map_zero]
      rfl⟩
  | 0, s' + 1 =>
    let hx := mem_secondRelClosedForms_iff_components.mp x.2
    let hy := mem_secondRelClosedForms_iff_components.mp y.2
    let hx0 : horizPullback 0 α hα x.1.1 = 0 := hx.2.trans (horizShiftExtDeriv_zero α x.1.2)
    let b : horizForms (0 + s') β := horizWedge 0 s' β (horizPullback 0 β hβ x.1.1) y.1.2
    let η := liftMvJ (0 + s') (0, b) (mvPi_zero_snd_zero_left hα hβ x.1.1 hx0 y.1.2)
    ⟨(DifferentialForm.wedge x.1.1 y.1.1, η), by
      rw [mem_secondRelClosedForms_iff_components]
      refine ⟨DifferentialForm.wedge_mem_closedForms hx.1 hy.1, ?_⟩
      symm; apply mvJ_injective (0 + (s' + 1)) α β; dsimp only [η]
      rw [horizShiftExtDeriv_add_succ 0 s', mvJ_horizExtDeriv_add_succ 0 s', mvJ_liftMvJ (0 + s'),
        mvJ_horizPullback hα hβ]
      apply Prod.ext
      · rw [map_zero, horizPullback_wedge, hx0, map_zero, LinearMap.zero_apply]
      · dsimp only [b]
        rw [horizExtDeriv_horizWedge, ← horizPullback_extDeriv, hx.1, map_zero, map_zero,
          LinearMap.zero_apply, horizCastDeg_zero, zero_add (_ : horizForms (0 + s' + 1) β),
          pow_zero, one_smul,
          show horizExtDeriv s' β y.1.2 = horizPullback (s' + 1) β hβ y.1.1 from
            (horizShiftExtDeriv_succ s' β y.1.2).symm.trans hy.2.symm]
        apply Subtype.ext
        simp only [horizCastDeg_coe, horizWedge_coe, horizPullback_coe,
          DifferentialForm.pullback_wedge]
        rfl⟩
  | r' + 1, 0 =>
    let hx := mem_secondRelClosedForms_iff_components.mp x.2
    let hy := mem_secondRelClosedForms_iff_components.mp y.2
    let hy0 : horizPullback 0 β hβ y.1.1 = 0 := hy.2.trans (horizShiftExtDeriv_zero β y.1.2)
    let a : horizForms r' α := horizWedge r' 0 α x.1.2 (horizPullback 0 α hα y.1.1)
    let η := liftMvJ r' (a, 0) (mvPi_fst_zero_zero_right hα hβ x.1.2 y.1.1 hy0)
    ⟨(DifferentialForm.wedge x.1.1 y.1.1, η), by
      rw [mem_secondRelClosedForms_iff_components]
      refine ⟨DifferentialForm.wedge_mem_closedForms hx.1 hy.1, ?_⟩
      symm; apply mvJ_injective (r' + 1) α β; dsimp only [η]
      rw [horizShiftExtDeriv_succ r', mvJ_extDeriv, mvJ_liftMvJ r', mvJ_horizPullback hα hβ]
      apply Prod.ext <;> dsimp only
      · dsimp only [a]
        rw [horizExtDeriv_horizWedge_zero_of_closed _ _
            (by rw [← horizPullback_extDeriv, hy.1, map_zero]),
          show horizExtDeriv r' α x.1.2 = horizPullback (r' + 1) α hα x.1.1 from
            (horizShiftExtDeriv_succ r' α x.1.2).symm.trans hx.2.symm,
          horizPullback_wedge_zero_right]
      · rw [map_zero, horizPullback_wedge_zero_right, hy0, map_zero]⟩
  | r' + 1, s' + 1 =>
    let hp := mvPi_liftMvPi (r' + s') hmv (twoCupCrossPiece r' s' α β x.1.2 y.1.2)
    let η := liftMvJ (r' + 1 + s') _ (twoCup_succ_succ_ker hα hβ x y hp)
    ⟨(DifferentialForm.wedge x.1.1 y.1.1, η),
      twoCup_succ_succ_closed hα hβ x y (mvJ_liftMvJ (r' + 1 + s') _ _)⟩

/-- Relative cohomology class represented by `twoCupClosed`. -/
@[expose] def twoCupMk (r s : ℕ) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s β hβ) :
    SecondRelCohomology (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) :=
  secondRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ) (twoCupClosed r s hα hβ hmv x y)

/-- Evaluation characterization of `twoCupClosed` in degree `(0, s' + 1)`. -/
theorem twoCupClosed_zero_succ_eq_of_spec (s' : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms 0 α hα) (y : secondRelClosedForms (s' + 1) β hβ)
    {η : horizForms (0 + s') (joinMap α β)}
    (hη : mvJ (0 + s') α β η = (0, horizWedge 0 s' β (horizPullback 0 β hβ x.1.1) y.1.2)) :
    (twoCupClosed 0 (s' + 1) hα hβ hmv x y).1 = (DifferentialForm.wedge x.1.1 y.1.1, η) := by
  refine Prod.ext rfl (mvJ_injective (0 + s') α β ?_)
  dsimp only [twoCupClosed]; rw [mvJ_liftMvJ (0 + s'), hη]

/-- Evaluation characterization of `twoCupClosed` in degree `(r' + 1, 0)`. -/
theorem twoCupClosed_succ_zero_eq_of_spec (r' : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms (r' + 1) α hα) (y : secondRelClosedForms 0 β hβ)
    {η : horizForms r' (joinMap α β)}
    (hη : mvJ r' α β η = (horizWedge r' 0 α x.1.2 (horizPullback 0 α hα y.1.1), 0)) :
    (twoCupClosed (r' + 1) 0 hα hβ hmv x y).1 = (DifferentialForm.wedge x.1.1 y.1.1, η) := by
  refine Prod.ext rfl (mvJ_injective r' α β ?_)
  dsimp only [twoCupClosed]; rw [mvJ_liftMvJ r', hη]

/-- Definition equation for `twoCupMk`. -/
theorem twoCupMk_def (r s : ℕ) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s β hβ) :
    twoCupMk r s hα hβ hmv x y =
      secondRelCohomMk (r + s) (joinMap α β) (dSmooth_joinMap hα hβ)
        (twoCupClosed r s hα hβ hmv x y) :=
  rfl

/-- The first component of `twoCupClosed` is `x.1.1 ∧ y.1.1` in every bidegree. -/
theorem twoCupClosed_fst (r s : ℕ) {α : U → X} {β : V → X} (hα : DSmooth α) (hβ : DSmooth β)
    (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s β hβ) :
    (twoCupClosed r s hα hβ hmv x y).1.1 = DifferentialForm.wedge x.1.1 y.1.1 := by
  cases r <;> cases s <;> dsimp only [twoCupClosed]

/-- Characterization of `mvJ` on the second component of `twoCupClosed 0 (s' + 1)`. -/
theorem mvJ_twoCupClosed_zero_succ_snd (s' : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms 0 α hα) (y : secondRelClosedForms (s' + 1) β hβ) :
    mvJ (0 + s') α β (twoCupClosed 0 (s' + 1) hα hβ hmv x y).1.2 =
      (0, horizWedge 0 s' β (horizPullback 0 β hβ x.1.1) y.1.2) := by
  dsimp only [twoCupClosed]
  exact mvJ_liftMvJ (0 + s') _ _

/-- Characterization of `mvJ` on the second component of `twoCupClosed (r' + 1) 0`. -/
theorem mvJ_twoCupClosed_succ_zero_snd (r' : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms (r' + 1) α hα) (y : secondRelClosedForms 0 β hβ) :
    mvJ r' α β (twoCupClosed (r' + 1) 0 hα hβ hmv x y).1.2 =
      (horizWedge r' 0 α x.1.2 (horizPullback 0 α hα y.1.1), 0) := by
  dsimp only [twoCupClosed]
  exact mvJ_liftMvJ r' _ _

/-- Independence of choices: any Mayer-Vietoris lift `(u, v)` and join preimage `η` yield the same
class `twoCupMk (r' + 1) (s' + 1) hα hβ hmv x y`. -/
theorem twoCupMk_succ_succ_eq_of_spec {r' s' : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms (r' + 1) α hα) (y : secondRelClosedForms (s' + 1) β hβ)
    {u : horizForms (r' + s') α} {v : horizForms (r' + s') β}
    (huv : mvPi (r' + s') α β (u, v) = twoCupCrossPiece r' s' α β x.1.2 y.1.2)
    {η : horizForms (r' + 1 + s') (joinMap α β)}
    (hη : mvJ (r' + 1 + s') α β η = twoCupLiftTarget hα hβ x y u v) :
    twoCupMk (r' + 1) (s' + 1) hα hβ hmv x y =
      secondRelCohomMk ((r' + 1) + (s' + 1)) (joinMap α β) (dSmooth_joinMap hα hβ)
        ⟨(DifferentialForm.wedge x.1.1 y.1.1, η), twoCup_succ_succ_closed hα hβ x y hη⟩ := by
  rw [twoCupMk, secondRelCohomMk_eq_mk_iff, mem_secondRelExactForms_add_succ_iff]
  set p₀ := liftMvPi (r' + s') hmv (twoCupCrossPiece r' s' α β x.1.2 y.1.2)
  have huv₀ : mvPi (r' + s') α β p₀ = twoCupCrossPiece r' s' α β x.1.2 y.1.2 :=
    mvPi_liftMvPi (r' + s') hmv _
  have hdiff_pi : mvPi (r' + s') α β (p₀.1 - u, p₀.2 - v) = 0 := by
    change mvPi (r' + s') α β (p₀ - (u, v)) = 0
    rw [map_sub, huv₀, huv, sub_self]
  let ξ := liftMvJ (r' + s') (p₀.1 - u, p₀.2 - v) hdiff_pi
  let ξ' : horizShift (r' + 1 + s') (joinMap α β) :=
    horizShiftCastDeg (show r' + s' + 1 = r' + 1 + s' by omega) (joinMap α β) ξ
  refine ⟨(0, ξ'), Prod.ext ?_ ?_⟩
  · rw [secondRelDiff_apply, Prod.fst_sub]; dsimp only
    rw [map_zero, show (twoCupClosed (r' + 1) (s' + 1) hα hβ hmv x y).1.1 =
      DifferentialForm.wedge x.1.1 y.1.1 from rfl, sub_self]
  · rw [secondRelDiff_apply, Prod.snd_sub]; dsimp only
    rw [map_zero, zero_sub]
    apply mvJ_injective (r' + 1 + s') α β
    rw [map_neg, map_sub,
      show (twoCupClosed (r' + 1) (s' + 1) hα hβ hmv x y).1.2 =
        liftMvJ (r' + 1 + s') (twoCupLiftTarget hα hβ x y p₀.1 p₀.2)
          (twoCup_succ_succ_ker hα hβ x y huv₀) from rfl,
      mvJ_liftMvJ (r' + 1 + s')]
    dsimp only [ξ', ξ]
    rw [horizShiftExtDeriv_castDeg, horizShiftExtDeriv_succ, mvJ_horizCastDeg_horizExtDeriv,
      mvJ_liftMvJ (r' + s'), hη]
    apply Prod.ext <;> simp only [twoCupLiftTarget, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub,
      Prod.snd_sub, LinearMap.map_sub, horizCastDeg_sub, sub_sub_sub_cancel_left, neg_sub]

/-! ### 2. Left linearity and coboundary invariance -/

/-- Additivity in the left cocycle argument of `twoCupMk`. -/
theorem twoCupMk_add_left (r s : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x₁ x₂ : secondRelClosedForms r α hα) (y : secondRelClosedForms s β hβ) :
    twoCupMk r s hα hβ hmv (x₁ + x₂) y =
      twoCupMk r s hα hβ hmv x₁ y + twoCupMk r s hα hβ hmv x₂ y := by
  have hfst : (x₁ + x₂).1.1 = x₁.1.1 + x₂.1.1 := rfl
  have hsnd : (x₁ + x₂).1.2 = x₁.1.2 + x₂.1.2 := rfl
  cases r with
  | zero =>
    cases s with
    | zero =>
      rw [twoCupMk, twoCupMk, twoCupMk, ← map_add]; congr 1; apply Subtype.ext; apply Prod.ext
      · change DifferentialForm.wedge (x₁ + x₂).1.1 y.1.1 =
          DifferentialForm.wedge x₁.1.1 y.1.1 + DifferentialForm.wedge x₂.1.1 y.1.1
        rw [hfst, map_add, LinearMap.add_apply]
      · exact horizShift_zero_eq (joinMap α β) _ _
    | succ s' =>
      rw [twoCupMk, twoCupMk, twoCupMk, ← map_add]; congr 1; apply Subtype.ext
      rw [twoCupClosed_zero_succ_eq_of_spec s' hα hβ hmv (x₁ + x₂) y
        (η := (twoCupClosed 0 (s' + 1) hα hβ hmv x₁ y).1.2 +
          (twoCupClosed 0 (s' + 1) hα hβ hmv x₂ y).1.2) (by
        dsimp only [twoCupClosed]
        rw [map_add, mvJ_liftMvJ (0 + s'), mvJ_liftMvJ (0 + s'), Prod.mk_add_mk,
          add_zero (0 : horizForms (0 + s') α), hfst, map_add, map_add, LinearMap.add_apply])]
      refine Prod.ext ?_ rfl
      change DifferentialForm.wedge (x₁ + x₂).1.1 y.1.1 =
        DifferentialForm.wedge x₁.1.1 y.1.1 + DifferentialForm.wedge x₂.1.1 y.1.1
      rw [hfst, map_add, LinearMap.add_apply]
  | succ r' =>
    cases s with
    | zero =>
      rw [twoCupMk, twoCupMk, twoCupMk, ← map_add]; congr 1; apply Subtype.ext
      rw [twoCupClosed_succ_zero_eq_of_spec r' hα hβ hmv (x₁ + x₂) y
        (η := (twoCupClosed (r' + 1) 0 hα hβ hmv x₁ y).1.2 +
          (twoCupClosed (r' + 1) 0 hα hβ hmv x₂ y).1.2) (by
        dsimp only [twoCupClosed]
        rw [map_add, mvJ_liftMvJ r', mvJ_liftMvJ r', Prod.mk_add_mk, add_zero (0 : horizForms r' β),
          hsnd, map_add, LinearMap.add_apply])]
      refine Prod.ext ?_ rfl
      change DifferentialForm.wedge (x₁ + x₂).1.1 y.1.1 =
        DifferentialForm.wedge x₁.1.1 y.1.1 + DifferentialForm.wedge x₂.1.1 y.1.1
      rw [hfst, map_add, LinearMap.add_apply]
    | succ s' =>
      obtain ⟨p₁, hp₁⟩ := hmv (r' + s') (twoCupCrossPiece r' s' α β x₁.1.2 y.1.2)
      obtain ⟨p₂, hp₂⟩ := hmv (r' + s') (twoCupCrossPiece r' s' α β x₂.1.2 y.1.2)
      obtain ⟨η₁, hη₁⟩ := (mv_exact (r' + 1 + s') α β).symm.le
        (LinearMap.mem_ker.mpr (twoCup_succ_succ_ker hα hβ x₁ y hp₁))
      obtain ⟨η₂, hη₂⟩ := (mv_exact (r' + 1 + s') α β).symm.le
        (LinearMap.mem_ker.mpr (twoCup_succ_succ_ker hα hβ x₂ y hp₂))
      have huv12 : mvPi (r' + s') α β (p₁.1 + p₂.1, p₁.2 + p₂.2) =
          twoCupCrossPiece r' s' α β (x₁ + x₂).1.2 y.1.2 := by
        change mvPi (r' + s') α β (p₁ + p₂) = _
        rw [map_add, hp₁, hp₂]; dsimp only [twoCupCrossPiece]
        rw [hsnd, map_add, map_add, LinearMap.add_apply, smul_add]
      have hη12 : mvJ (r' + 1 + s') α β (η₁ + η₂) =
          twoCupLiftTarget hα hβ (x₁ + x₂) y (p₁.1 + p₂.1) (p₁.2 + p₂.2) := by
        rw [map_add, hη₁, hη₂, Prod.mk_add_mk]
        apply Prod.ext <;> dsimp only [twoCupLiftTarget, twoCupLeftPiece, twoCupRightPiece]
        · rw [hsnd, map_add, LinearMap.add_apply, map_add, map_add, map_add]; abel
        · rw [hfst, map_add, map_add, LinearMap.add_apply, smul_add, map_add, map_add]; abel
      rw [twoCupMk_succ_succ_eq_of_spec hα hβ hmv x₁ y hp₁ hη₁,
        twoCupMk_succ_succ_eq_of_spec hα hβ hmv x₂ y hp₂ hη₂,
        twoCupMk_succ_succ_eq_of_spec hα hβ hmv (x₁ + x₂) y huv12 hη12, ← map_add]
      congr 1; apply Subtype.ext; refine Prod.ext ?_ rfl
      change DifferentialForm.wedge (x₁ + x₂).1.1 y.1.1 =
        DifferentialForm.wedge x₁.1.1 y.1.1 + DifferentialForm.wedge x₂.1.1 y.1.1
      rw [hfst, map_add, LinearMap.add_apply]

/-- Scalar homogeneity in the left cocycle argument of `twoCupMk`. -/
theorem twoCupMk_smul_left (r s : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (c : ℝ) (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s β hβ) :
    twoCupMk r s hα hβ hmv (c • x) y = c • twoCupMk r s hα hβ hmv x y := by
  have hfst : (c • x).1.1 = c • x.1.1 := rfl
  have hsnd : (c • x).1.2 = c • x.1.2 := rfl
  cases r with
  | zero =>
    cases s with
    | zero =>
      rw [twoCupMk, twoCupMk, ← map_smul]; congr 1; apply Subtype.ext; apply Prod.ext
      · change DifferentialForm.wedge (c • x).1.1 y.1.1 = c • DifferentialForm.wedge x.1.1 y.1.1
        rw [hfst, map_smul, LinearMap.smul_apply]
      · exact horizShift_zero_eq (joinMap α β) _ _
    | succ s' =>
      rw [twoCupMk, twoCupMk, ← map_smul]; congr 1; apply Subtype.ext
      rw [twoCupClosed_zero_succ_eq_of_spec s' hα hβ hmv (c • x) y
        (η := c • (twoCupClosed 0 (s' + 1) hα hβ hmv x y).1.2) (by
        dsimp only [twoCupClosed]
        rw [map_smul, mvJ_liftMvJ (0 + s'), Prod.smul_mk, smul_zero, hfst, map_smul, map_smul,
          LinearMap.smul_apply])]
      refine Prod.ext ?_ rfl
      change DifferentialForm.wedge (c • x).1.1 y.1.1 = c • DifferentialForm.wedge x.1.1 y.1.1
      rw [hfst, map_smul, LinearMap.smul_apply]
  | succ r' =>
    cases s with
    | zero =>
      rw [twoCupMk, twoCupMk, ← map_smul]; congr 1; apply Subtype.ext
      rw [twoCupClosed_succ_zero_eq_of_spec r' hα hβ hmv (c • x) y
        (η := c • (twoCupClosed (r' + 1) 0 hα hβ hmv x y).1.2) (by
        dsimp only [twoCupClosed]
        rw [map_smul, mvJ_liftMvJ r', Prod.smul_mk, smul_zero, hsnd, map_smul,
          LinearMap.smul_apply])]
      refine Prod.ext ?_ rfl
      change DifferentialForm.wedge (c • x).1.1 y.1.1 = c • DifferentialForm.wedge x.1.1 y.1.1
      rw [hfst, map_smul, LinearMap.smul_apply]
    | succ s' =>
      obtain ⟨p₁, hp₁⟩ := hmv (r' + s') (twoCupCrossPiece r' s' α β x.1.2 y.1.2)
      obtain ⟨η₁, hη₁⟩ := (mv_exact (r' + 1 + s') α β).symm.le
        (LinearMap.mem_ker.mpr (twoCup_succ_succ_ker hα hβ x y hp₁))
      have huvc : mvPi (r' + s') α β (c • p₁.1, c • p₁.2) =
          twoCupCrossPiece r' s' α β (c • x).1.2 y.1.2 := by
        change mvPi (r' + s') α β (c • p₁) = _
        rw [map_smul, hp₁]; dsimp only [twoCupCrossPiece]
        rw [hsnd, map_smul, map_smul, LinearMap.smul_apply, smul_comm c]
      have hηc : mvJ (r' + 1 + s') α β (c • η₁) =
          twoCupLiftTarget hα hβ (c • x) y (c • p₁.1) (c • p₁.2) := by
        rw [map_smul, hη₁, Prod.smul_mk]
        apply Prod.ext <;> dsimp only [twoCupLiftTarget, twoCupLeftPiece, twoCupRightPiece]
        · rw [hsnd, map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul, smul_sub]
        · rw [hfst, map_smul, map_smul, LinearMap.smul_apply, smul_sub, smul_comm c, map_smul,
            map_smul]
      rw [twoCupMk_succ_succ_eq_of_spec hα hβ hmv x y hp₁ hη₁,
        twoCupMk_succ_succ_eq_of_spec hα hβ hmv (c • x) y huvc hηc, ← map_smul]
      congr 1; apply Subtype.ext; refine Prod.ext ?_ rfl
      change DifferentialForm.wedge (c • x).1.1 y.1.1 = c • DifferentialForm.wedge x.1.1 y.1.1
      rw [hfst, map_smul, LinearMap.smul_apply]

private lemma twoCup_succ_succ_exact_of_pullback {r' s' : ℕ} {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    (x : secondRelClosedForms (r' + 1) α hα) (y : secondRelClosedForms (s' + 1) β hβ)
    (hy1 : DifferentialForm.extDeriv y.1.1 = 0)
    (lam : RealDifferentialForm r' X) (hω : x.1.1 = DifferentialForm.extDeriv lam)
    {u : horizForms (r' + s') α} {v : horizForms (r' + s') β}
    (huv : mvPi (r' + s') α β (u, v) = twoCupCrossPiece r' s' α β x.1.2 y.1.2)
    {η : horizForms (r' + 1 + s') (joinMap α β)}
    (hη : mvJ (r' + 1 + s') α β η = twoCupLiftTarget hα hβ x y u v)
    (hpb : η = horizCastDeg (show r' + (s' + 1) = r' + 1 + s' by omega) (joinMap α β)
      (horizPullback (r' + (s' + 1)) (joinMap α β) (dSmooth_joinMap hα hβ)
        (DifferentialForm.wedge lam y.1.1))) :
    twoCupMk (r' + 1) (s' + 1) hα hβ hmv x y = 0 := by
  rw [twoCupMk_succ_succ_eq_of_spec hα hβ hmv x y huv hη, secondRelCohomMk_eq_zero_iff,
    mem_secondRelExactForms_add_succ_iff]
  refine ⟨(DifferentialForm.castDeg (show r' + (s' + 1) = r' + 1 + s' by omega)
    (DifferentialForm.wedge lam y.1.1), 0), Prod.ext ?_ ?_⟩
  · rw [secondRelDiff_apply]; dsimp only
    rw [DifferentialForm.extDeriv_castDeg, DifferentialForm.extDeriv_wedge, hy1, map_zero,
      castDeg_zero, smul_zero, add_zero (DifferentialForm.castDeg _ _), ← hω,
      DifferentialForm.castDeg_castDeg]
    rfl
  · rw [secondRelDiff_apply]; dsimp only; rw [map_zero, sub_zero, horizPullback_castDeg, hpb]

/-- Vanishing of `twoCupMk` on exact left cocycles (`secondRelExactForms r α hα`). -/
theorem twoCupMk_exact_left (r s : ℕ) {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) (hmv : HasMayerVietorisSurj α β)
    {x : secondRelClosedForms r α hα} (hx : x.1 ∈ secondRelExactForms r α hα)
    (y : secondRelClosedForms s β hβ) :
    twoCupMk r s hα hβ hmv x y = 0 := by
  have hy := mem_secondRelClosedForms_iff_components.mp y.2
  cases r with
  | zero =>
    have hx0 : x.1.1 = 0 := congrArg Prod.fst ((mem_secondRelExactForms_zero_iff).mp hx)
    rw [twoCupMk, secondRelCohomMk_eq_zero_iff]
    cases s with
    | zero =>
      have hres : (twoCupClosed 0 0 hα hβ hmv x y).1 = 0 :=
        Prod.ext (by dsimp only [twoCupClosed]; rw [hx0, map_zero, LinearMap.zero_apply]; rfl) rfl
      rw [hres]; exact Submodule.zero_mem _
    | succ s' =>
      have hη0 : (twoCupClosed 0 (s' + 1) hα hβ hmv x y).1.2 = 0 := by
        apply mvJ_injective (0 + s') α β; dsimp only [twoCupClosed]
        rw [mvJ_liftMvJ (0 + s'), map_zero, hx0, map_zero, map_zero, LinearMap.zero_apply]; rfl
      have hres : (twoCupClosed 0 (s' + 1) hα hβ hmv x y).1 = 0 :=
        Prod.ext (by dsimp only [twoCupClosed]; rw [hx0, map_zero, LinearMap.zero_apply]; rfl) hη0
      rw [hres]; exact Submodule.zero_mem _
  | succ r' =>
    obtain ⟨⟨lam, rho⟩, hlr⟩ := (mem_secondRelExactForms_succ_iff).mp hx
    have hω : x.1.1 = DifferentialForm.extDeriv lam := (congrArg Prod.fst hlr).symm
    have hθ : x.1.2 = horizPullback r' α hα lam - horizShiftExtDeriv r' α rho :=
      (congrArg Prod.snd hlr).symm
    cases s with
    | zero =>
      have hy0 : horizPullback 0 β hβ y.1.1 = 0 := hy.2.trans (horizShiftExtDeriv_zero β y.1.2)
      rw [twoCupMk, secondRelCohomMk_eq_zero_iff, mem_secondRelExactForms_succ_iff]
      cases r' with
      | zero =>
        rw [horizShiftExtDeriv_zero, sub_zero] at hθ
        refine ⟨(DifferentialForm.wedge lam y.1.1, 0), Prod.ext ?_ ?_⟩
        · rw [secondRelDiff_apply]; dsimp only [twoCupClosed]
          rw [extDeriv_wedge_zero_of_closed hy.1, ← hω]
        · rw [secondRelDiff_apply]; dsimp only
          rw [map_zero, sub_zero]; apply mvJ_injective 0 α β; dsimp only [twoCupClosed]
          rw [mvJ_liftMvJ 0, mvJ_horizPullback hα hβ, horizPullback_wedge_zero_right,
            horizPullback_wedge_zero_right, hθ, hy0, map_zero]
      | succ r'' =>
        rw [horizShiftExtDeriv_succ] at hθ
        let ζ := liftMvJ r'' (horizWedge r'' 0 α rho (horizPullback 0 α hα y.1.1), 0)
          (mvPi_fst_zero_zero_right hα hβ rho y.1.1 hy0)
        refine ⟨(DifferentialForm.wedge lam y.1.1, ζ), Prod.ext ?_ ?_⟩
        · rw [secondRelDiff_apply]; dsimp only [twoCupClosed]
          rw [extDeriv_wedge_zero_of_closed hy.1, ← hω]
        · rw [secondRelDiff_apply]; dsimp only
          apply mvJ_injective (r'' + 1) α β; dsimp only [twoCupClosed, ζ]
          rw [mvJ_liftMvJ (r'' + 1), map_sub, mvJ_horizPullback hα hβ, horizShiftExtDeriv_succ,
            mvJ_extDeriv, mvJ_liftMvJ r'', hθ]
          rw [Prod.mk_sub_mk]; apply Prod.ext <;> dsimp only
          · rw [horizExtDeriv_horizWedge_zero_of_closed _ _
                (by rw [← horizPullback_extDeriv, hy.1, map_zero]),
              horizPullback_wedge_zero_right, LinearMap.map_sub, LinearMap.sub_apply]
          · rw [horizPullback_wedge_zero_right β hβ lam y.1.1, hy0, LinearMap.map_zero,
              LinearMap.map_zero, sub_zero]
    | succ s' =>
      let hcastL' : r' + (s' + 1) = r' + 1 + s' := by omega
      let η : horizForms (r' + 1 + s') (joinMap α β) :=
        horizCastDeg hcastL' (joinMap α β)
          (horizPullback (r' + (s' + 1)) (joinMap α β) (dSmooth_joinMap hα hβ)
            (DifferentialForm.wedge lam y.1.1))
      cases r' with
      | zero =>
        rw [horizShiftExtDeriv_zero, sub_zero] at hθ
        let u : horizForms (0 + s') α := 0
        let v : horizForms (0 + s') β := -(horizWedge 0 s' β (horizPullback 0 β hβ lam) y.1.2)
        have huv : mvPi (0 + s') α β (u, v) = twoCupCrossPiece 0 s' α β x.1.2 y.1.2 := by
          apply Subtype.ext; dsimp only [u, v, twoCupCrossPiece]
          rw [mvPi_apply_coe]; dsimp only
          simp only [Submodule.coe_zero, map_zero, zero_sub, Submodule.coe_neg, map_neg, neg_neg,
            pow_zero, one_smul, horizWedge_coe, horizPullback_coe, horizPullbackComp_coe]
          rw [DifferentialForm.pullback_wedge,
            show DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β)) x.1.2.1 =
                DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := β))
                  (DifferentialForm.pullback hβ lam) by
              rw [show x.1.2.1 = DifferentialForm.pullback hα lam from congrArg Subtype.val hθ]
              exact pullback_pullback_congr dSmooth_pbFst hα dSmooth_pbSnd hβ
                (pbMap_eq_left.symm.trans pbMap_eq_right) lam]
        have hη : mvJ (0 + 1 + s') α β η = twoCupLiftTarget hα hβ x y u v := by
          dsimp only [twoCupLiftTarget, η, u, v, twoCupLeftPiece, twoCupRightPiece]
          rw [mvJ_horizCastDeg, mvJ_horizPullback hα hβ, map_zero, horizCastDeg_zero, sub_zero]
          apply Prod.ext <;> dsimp only <;> apply Subtype.ext
          · simp only [horizCastDeg_coe, horizPullback_coe, horizWedge_coe]
            rw [hθ]; simp only [horizPullback_coe, DifferentialForm.pullback_wedge]
          · simp only [Submodule.coe_sub, horizCastDeg_coe, horizPullback_coe, horizExtDeriv_coe,
              Submodule.coe_neg, horizWedge_coe, SetLike.val_smul]
            rw [DifferentialForm.pullback_wedge, map_neg, DifferentialForm.extDeriv_wedge,
              ← DifferentialForm.pullback_extDeriv, ← hω,
              show DifferentialForm.extDeriv y.1.2.1 = DifferentialForm.pullback hβ y.1.1 from
                congrArg Subtype.val ((horizShiftExtDeriv_succ s' β y.1.2).symm.trans hy.2.symm),
              pow_zero, one_smul, pow_one, DifferentialForm.castDeg_refl, LinearEquiv.refl_apply,
              map_neg, sub_neg_eq_add, map_add, DifferentialForm.castDeg_castDeg, castDeg_eq_self,
              neg_one_smul, neg_add_cancel_left]
        exact twoCup_succ_succ_exact_of_pullback hα hβ hmv x y hy.1 lam hω huv hη rfl
      | succ r'' =>
        rw [horizShiftExtDeriv_succ] at hθ
        let c0 : horizForms (r'' + s') (pbMap α β) :=
          (-1 : ℝ) ^ (r'' + 2) • horizWedge r'' s' (pbMap α β)
            (horizPullbackComp r'' dSmooth_pbFst pbMap_eq_left.symm rho)
            (horizPullbackComp s' dSmooth_pbSnd pbMap_eq_right.symm y.1.2)
        obtain ⟨⟨u₀, v₀⟩, huv₀⟩ := hmv (r'' + s') c0
        let hcastL : r'' + (s' + 1) = r'' + 1 + s' := by omega
        let u : horizForms (r'' + 1 + s') α :=
          -horizCastDeg hcastL α
              (horizWedge r'' (s' + 1) α rho (horizPullback (s' + 1) α hα y.1.1)) +
            horizCastDeg (show r'' + s' + 1 = r'' + 1 + s' by omega) α
              (horizExtDeriv (r'' + s') α u₀)
        let v : horizForms (r'' + 1 + s') β :=
          (-1 : ℝ) ^ (r'' + 2) •
              horizWedge (r'' + 1) s' β (horizPullback (r'' + 1) β hβ lam) y.1.2 +
            horizCastDeg (show r'' + s' + 1 = r'' + 1 + s' by omega) β
              (horizExtDeriv (r'' + s') β v₀)
        have huv : mvPi (r'' + 1 + s') α β (u, v) =
            twoCupCrossPiece (r'' + 1) s' α β x.1.2 y.1.2 := by
          have hadd : (u, v) =
              (-horizCastDeg hcastL α
                  (horizWedge r'' (s' + 1) α rho (horizPullback (s' + 1) α hα y.1.1)),
                (-1 : ℝ) ^ (r'' + 2) •
                  horizWedge (r'' + 1) s' β (horizPullback (r'' + 1) β hβ lam) y.1.2) +
              (horizCastDeg (show r'' + s' + 1 = r'' + 1 + s' by omega) α
                  (horizExtDeriv (r'' + s') α u₀),
                horizCastDeg (show r'' + s' + 1 = r'' + 1 + s' by omega) β
                  (horizExtDeriv (r'' + s') β v₀)) := rfl
          rw [hadd, map_add, mvPi_horizCastDeg, mvPi_extDeriv (r'' + s') α β (u₀, v₀), huv₀]
          apply Subtype.ext; dsimp only [c0, twoCupCrossPiece]
          rw [Submodule.coe_add, mvPi_apply_coe]; dsimp only
          simp only [horizCastDeg_coe, horizExtDeriv_coe, SetLike.val_smul, horizWedge_coe,
            horizPullbackComp_coe, horizPullback_coe, Submodule.coe_neg]
          have hl : DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β))
                (DifferentialForm.pullback hα lam) =
              DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := β))
                (DifferentialForm.pullback hβ lam) :=
            pullback_pullback_congr dSmooth_pbFst hα dSmooth_pbSnd hβ
              (pbMap_eq_left.symm.trans pbMap_eq_right) lam
          have hy_pb : DifferentialForm.extDeriv (DifferentialForm.pullback
                (dSmooth_pbSnd (α := α) (β := β)) y.1.2.1) =
              DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β))
                (DifferentialForm.pullback hα y.1.1) := by
            rw [← DifferentialForm.pullback_extDeriv,
              show DifferentialForm.extDeriv y.1.2.1 = DifferentialForm.pullback hβ y.1.1 from
                congrArg Subtype.val ((horizShiftExtDeriv_succ s' β y.1.2).symm.trans hy.2.symm)]
            exact pullback_pullback_congr dSmooth_pbSnd hβ dSmooth_pbFst hα
              (pbMap_eq_right.symm.trans pbMap_eq_left) y.1.1
          rw [map_neg, map_smul, map_smul, map_smul, DifferentialForm.pullback_castDeg,
            DifferentialForm.pullback_wedge, DifferentialForm.pullback_wedge,
            DifferentialForm.extDeriv_wedge,
            show x.1.2.1 = DifferentialForm.pullback hα lam - DifferentialForm.extDeriv rho.1 from
              congrArg Subtype.val hθ,
            map_sub, map_sub, LinearMap.sub_apply, smul_sub, hl,
            map_add, ← DifferentialForm.pullback_extDeriv, hy_pb, smul_add,
            map_smul, DifferentialForm.castDeg_castDeg, DifferentialForm.castDeg_castDeg,
            castDeg_eq_self, smul_smul,
            show (-1 : ℝ) ^ (r'' + 2) * (-1 : ℝ) ^ r'' = 1 by
              rw [show r'' + 2 = r'' + 2 * 1 by ring, pow_add, neg_one_pow_two_mul, mul_one,
                neg_one_pow_sq],
            one_smul,
            show (-1 : ℝ) ^ (r'' + 2) = -(-1 : ℝ) ^ (r'' + 1) from neg_one_pow_add_one (r'' + 1)]
          simp only [neg_smul, sub_neg_eq_add]
          abel
        have hη : mvJ (r'' + 1 + 1 + s') α β η =
            twoCupLiftTarget hα hβ x y u v := by
          dsimp only [twoCupLiftTarget, η, u, v, twoCupLeftPiece, twoCupRightPiece]
          rw [mvJ_horizCastDeg, mvJ_horizPullback hα hβ]
          apply Prod.ext <;> dsimp only
          · rw [LinearMap.map_add, horizExtDeriv_horizCastDeg, horizExtDeriv_horizExtDeriv,
              horizCastDeg_zero, add_zero,
              LinearMap.map_neg, horizExtDeriv_horizCastDeg, horizCastDeg_neg,
              horizCastDeg_horizCastDeg, horizExtDeriv_horizWedge,
              show horizExtDeriv (s' + 1) α (horizPullback (s' + 1) α hα y.1.1) = 0 by
                rw [← horizPullback_extDeriv, hy.1, map_zero],
              map_zero, horizCastDeg_zero, smul_zero, add_zero (_ : horizForms _ α)]
            apply Subtype.ext
            simp only [Submodule.coe_sub, Submodule.coe_neg, horizCastDeg_coe, horizPullback_coe,
              horizWedge_coe, horizExtDeriv_coe, DifferentialForm.castDeg_castDeg,
              DifferentialForm.pullback_wedge]
            rw [show x.1.2.1 = DifferentialForm.pullback hα lam - DifferentialForm.extDeriv rho.1
                from congrArg Subtype.val hθ,
              map_sub, LinearMap.sub_apply, map_sub, sub_neg_eq_add, sub_add_cancel]
          · rw [LinearMap.map_add, horizExtDeriv_horizCastDeg, horizExtDeriv_horizExtDeriv,
              horizCastDeg_zero, add_zero,
              LinearMap.map_smul, horizExtDeriv_horizWedge, ← horizPullback_extDeriv, ← hω,
              show horizExtDeriv s' β y.1.2 = horizPullback (s' + 1) β hβ y.1.1 from
                (horizShiftExtDeriv_succ s' β y.1.2).symm.trans hy.2.symm]
            apply Subtype.ext
            simp only [Submodule.coe_sub, horizCastDeg_coe, horizPullback_coe, SetLike.val_smul,
              horizWedge_coe, Submodule.coe_add, DifferentialForm.pullback_wedge]
            rw [map_smul, map_add, map_smul, DifferentialForm.castDeg_castDeg,
              DifferentialForm.castDeg_castDeg, smul_add, smul_smul,
              show (-1 : ℝ) ^ (r'' + 2) * (-1 : ℝ) ^ (r'' + 1) = -1 by
                rw [neg_one_pow_add_one (r'' + 1), neg_mul, neg_one_pow_sq],
              neg_one_smul, sub_add_eq_sub_sub, castDeg_eq_self, sub_self, zero_sub, neg_neg]
        exact twoCup_succ_succ_exact_of_pullback hα hβ hmv x y hy.1 lam hω huv hη rfl

end TwoMapCocycle

end Papers.arxiv_2306_06478
