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

public import Papers.arxiv_2306_06478.SecondRelative

/-!
# Single-Map Relative Cup Product and Pullback Symmetry

This module formalizes the single-map cup product on the second relative De Rham cohomology and
the symmetry of the pullback and Mayer-Vietoris surjectivity predicate from Enrique Macías-Virgós
and Reihaneh Mehrabi, *Relative De Rham cohomology in diffeological spaces* (`arXiv:2306.06478v1`,
Section 11):

1. **Single-map cup product on `SecondRelCohomology`**: for a smooth map $\alpha : U \to X$, we
   define the bilinear cup product
   `secondRelSingleCup : SecondRelCohomology r α hα →ₗ[ℝ] SecondRelCohomology s α hα →ₗ[ℝ]
   SecondRelCohomology (r + s) α hα` via
   $[(\omega, \theta)] \smile [(\mu, \tau)] = [(\omega \wedge \mu, \theta \wedge d\tau)]$, prove
   compatibility with `secondRelProjCohom`, graded commutativity (`secondRelSingleCup_comm`), and
   associativity (`secondRelSingleCup_assoc`).
2. **Symmetry of horizontal Mayer-Vietoris surjectivity**: we construct the diffeomorphism
   `pullbackSwap : Pullback α β ≃ᵈ Pullback β α`, compute its effect on `mvPi`, and prove
   `hasMayerVietorisSurj_symm`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06478.secondRelSingleCup`, `Papers.arxiv_2306_06478.secondRelSingleCup_mk`,
  `Papers.arxiv_2306_06478.secondRelProjCohom_secondRelSingleCup`,
  `Papers.arxiv_2306_06478.secondRelSingleCup_comm`,
  `Papers.arxiv_2306_06478.secondRelSingleCup_assoc`.
* `Papers.arxiv_2306_06478.pullbackSwap`, `Papers.arxiv_2306_06478.hasMayerVietorisSurj_symm`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 11 (`\label{CUP}`, lines 580–592, single-map relative cup product and pullback symmetry).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### Private degree-transport and sign helper lemmas -/

section Helpers

private lemma castDeg_zero {k l : ℕ} (h : k = l) {X : Type*} [DiffeologicalSpace X] :
    DifferentialForm.castDeg h (0 : RealDifferentialForm k X) = 0 := by
  subst h; rfl

private lemma horizCastDeg_zero {k l : ℕ} (h : k = l) {U X : Type*} [DiffeologicalSpace U]
    (α : U → X) : horizCastDeg h α 0 = 0 := by
  subst h; rfl

private lemma horizShiftCastDeg_zero {r s : ℕ} (h : r = s) {U X : Type*} [DiffeologicalSpace U]
    (α : U → X) : horizShiftCastDeg h α 0 = 0 := by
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

private lemma neg_one_pow_add_one (r : ℕ) : (-1 : ℝ) ^ (r + 1) = -(-1 : ℝ) ^ r := by
  rw [pow_succ, mul_neg_one]

private lemma neg_one_pow_sq (r : ℕ) : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma neg_one_pow_two_mul (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_pow_two, one_pow]

end Helpers

/-! ### 1. Single-map cup product on `SecondRelCohomology` -/

section SingleCup

universe u v

variable {U : Type u} {X : Type v} [DiffeologicalSpace U] [DiffeologicalSpace X]

private def singleCupClosed (r s : ℕ) (α : U → X) (hα : DSmooth α)
    (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s α hα) :
    secondRelClosedForms (r + s) α hα :=
  match r with
  | 0 =>
    ⟨(DifferentialForm.wedge x.1.1 y.1.1, 0), by
      rw [mem_secondRelClosedForms_iff_components]
      have hx := mem_secondRelClosedForms_iff_components.mp x.2
      have hy := mem_secondRelClosedForms_iff_components.mp y.2
      have hx0 : horizPullback 0 α hα x.1.1 = 0 := hx.2.trans (horizShiftExtDeriv_zero α x.1.2)
      refine ⟨DifferentialForm.wedge_mem_closedForms hx.1 hy.1, ?_⟩
      rw [map_zero, horizPullback_wedge, hx0, map_zero, LinearMap.zero_apply]⟩
  | r' + 1 =>
    let hdeg : r' + s + 1 = (r' + 1) + s := by omega
    ⟨(DifferentialForm.wedge x.1.1 y.1.1,
        horizShiftCastDeg hdeg α (horizWedge r' s α x.1.2 (horizPullback s α hα y.1.1))), by
      rw [mem_secondRelClosedForms_iff_components]
      have hx := mem_secondRelClosedForms_iff_components.mp x.2
      have hy := mem_secondRelClosedForms_iff_components.mp y.2
      have hx_d : DifferentialForm.extDeriv x.1.2.1 = DifferentialForm.pullback hα x.1.1 :=
        congrArg Subtype.val ((horizShiftExtDeriv_succ r' α x.1.2).symm.trans hx.2.symm)
      refine ⟨DifferentialForm.wedge_mem_closedForms hx.1 hy.1, ?_⟩
      rw [horizShiftExtDeriv_castDeg, horizShiftExtDeriv_succ]
      apply Subtype.ext
      simp only [horizPullback_coe, horizCastDeg_coe, horizExtDeriv_coe, horizWedge_coe]
      rw [DifferentialForm.pullback_wedge, DifferentialForm.extDeriv_wedge, hx_d,
        ← DifferentialForm.pullback_extDeriv, hy.1, map_zero, map_zero, map_zero, smul_zero,
        add_zero (DifferentialForm.castDeg _ _), DifferentialForm.castDeg_castDeg]
      rfl⟩

private lemma singleCupClosed_add_left (r s : ℕ) (α : U → X) (hα : DSmooth α)
    (x₁ x₂ : secondRelClosedForms r α hα) (y : secondRelClosedForms s α hα) :
    singleCupClosed r s α hα (x₁ + x₂) y =
      singleCupClosed r s α hα x₁ y + singleCupClosed r s α hα x₂ y := by
  have h1 : (x₁ + x₂).1.1 = x₁.1.1 + x₂.1.1 := rfl
  have h2 : (x₁ + x₂).1.2 = x₁.1.2 + x₂.1.2 := rfl
  apply Subtype.ext; apply Prod.ext
  · cases r <;> dsimp only [singleCupClosed] <;> rw [h1, map_add, LinearMap.add_apply] <;> rfl
  · cases r with
    | zero => exact (add_zero (0 : horizShift (0 + s) α)).symm
    | succ r' => dsimp only [singleCupClosed]; rw [h2, map_add, LinearMap.add_apply, map_add]; rfl

private lemma singleCupClosed_smul_left (r s : ℕ) (α : U → X) (hα : DSmooth α)
    (c : ℝ) (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s α hα) :
    singleCupClosed r s α hα (c • x) y = c • singleCupClosed r s α hα x y := by
  have h1 : (c • x).1.1 = c • x.1.1 := rfl
  have h2 : (c • x).1.2 = c • x.1.2 := rfl
  apply Subtype.ext; apply Prod.ext
  · cases r <;> dsimp only [singleCupClosed] <;> rw [h1, map_smul, LinearMap.smul_apply] <;> rfl
  · cases r with
    | zero => exact (smul_zero c).symm
    | succ r' =>
      dsimp only [singleCupClosed]; rw [h2, map_smul, LinearMap.smul_apply, map_smul]; rfl

private lemma singleCupClosed_add_right (r s : ℕ) (α : U → X) (hα : DSmooth α)
    (x : secondRelClosedForms r α hα) (y₁ y₂ : secondRelClosedForms s α hα) :
    singleCupClosed r s α hα x (y₁ + y₂) =
      singleCupClosed r s α hα x y₁ + singleCupClosed r s α hα x y₂ := by
  have h1 : (y₁ + y₂).1.1 = y₁.1.1 + y₂.1.1 := rfl
  apply Subtype.ext; apply Prod.ext
  · cases r <;> dsimp only [singleCupClosed] <;> rw [h1, map_add] <;> rfl
  · cases r with
    | zero => exact (add_zero (0 : horizShift (0 + s) α)).symm
    | succ r' => dsimp only [singleCupClosed]; rw [h1, map_add, map_add, map_add]; rfl

private lemma singleCupClosed_smul_right (r s : ℕ) (α : U → X) (hα : DSmooth α)
    (c : ℝ) (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s α hα) :
    singleCupClosed r s α hα x (c • y) = c • singleCupClosed r s α hα x y := by
  have h1 : (c • y).1.1 = c • y.1.1 := rfl
  apply Subtype.ext; apply Prod.ext
  · cases r <;> dsimp only [singleCupClosed] <;> rw [h1, map_smul] <;> rfl
  · cases r with
    | zero => exact (smul_zero c).symm
    | succ r' => dsimp only [singleCupClosed]; rw [h1, map_smul, map_smul, map_smul]; rfl

private lemma singleCupClosed_exact_left (r s : ℕ) (α : U → X) (hα : DSmooth α)
    {x : secondRelClosedForms r α hα} (hx : x.1 ∈ secondRelExactForms r α hα)
    (y : secondRelClosedForms s α hα) :
    (singleCupClosed r s α hα x y).1 ∈ secondRelExactForms (r + s) α hα := by
  have hy := mem_secondRelClosedForms_iff_components.mp y.2
  cases r with
  | zero =>
    have hx0 : x.1.1 = 0 := congrArg Prod.fst ((mem_secondRelExactForms_zero_iff).mp hx)
    have hres : (singleCupClosed 0 s α hα x y).1 = 0 :=
      Prod.ext (by dsimp only [singleCupClosed]; rw [hx0, map_zero, LinearMap.zero_apply]; rfl) rfl
    rw [hres]; exact Submodule.zero_mem _
  | succ r' =>
    obtain ⟨⟨lam, rho⟩, hlr⟩ := (mem_secondRelExactForms_succ_iff).mp hx
    have hω : x.1.1 = DifferentialForm.extDeriv lam := (congrArg Prod.fst hlr).symm
    have hθ : x.1.2 = horizPullback r' α hα lam - horizShiftExtDeriv r' α rho :=
      (congrArg Prod.snd hlr).symm
    have hdeg : (r' + s) + 1 = (r' + 1) + s := by omega
    rw [← secondRelCastDeg_mem_exactForms hdeg.symm, mem_secondRelExactForms_succ_iff]
    cases r' with
    | zero =>
      refine ⟨(DifferentialForm.wedge lam y.1.1, 0), ?_⟩
      rw [secondRelDiff_apply, secondRelCastDeg_apply]; dsimp only [singleCupClosed]
      apply Prod.ext <;> dsimp only
      · rw [DifferentialForm.extDeriv_wedge, hy.1, map_zero, castDeg_zero, smul_zero,
          add_zero (DifferentialForm.castDeg _ _), ← hω]
      · rw [horizShiftExtDeriv_zero, sub_zero] at hθ
        rw [map_zero, sub_zero, horizShiftCastDeg_horizShiftCastDeg, horizShiftCastDeg_refl,
          LinearEquiv.refl_apply, hθ, horizPullback_wedge]
    | succ r'' =>
      let ζ : horizShift ((r'' + 1) + s) α :=
        horizShiftCastDeg (show r'' + s + 1 = (r'' + 1) + s by omega) α
          (horizWedge r'' s α rho (horizPullback s α hα y.1.1))
      refine ⟨(DifferentialForm.wedge lam y.1.1, ζ), ?_⟩
      rw [secondRelDiff_apply, secondRelCastDeg_apply]; dsimp only [singleCupClosed]
      apply Prod.ext <;> dsimp only
      · rw [DifferentialForm.extDeriv_wedge, hy.1, map_zero, castDeg_zero, smul_zero,
          add_zero (DifferentialForm.castDeg _ _), ← hω]
      · rw [horizShiftCastDeg_horizShiftCastDeg, horizShiftCastDeg_refl, LinearEquiv.refl_apply]
        dsimp only [ζ]
        rw [horizShiftExtDeriv_castDeg, horizShiftExtDeriv_succ, horizExtDeriv_horizWedge,
          show horizExtDeriv s α (horizPullback s α hα y.1.1) = 0 by
            rw [← horizPullback_extDeriv, hy.1, map_zero],
          map_zero, horizCastDeg_zero, smul_zero, add_zero (_ : horizForms _ α)]
        rw [horizShiftExtDeriv_succ] at hθ
        rw [hθ, map_sub, LinearMap.sub_apply]; apply Subtype.ext
        simp only [Submodule.coe_sub, horizPullback_coe, horizCastDeg_coe, horizWedge_coe,
          horizExtDeriv_coe, DifferentialForm.pullback_wedge, DifferentialForm.castDeg_castDeg]
        rfl

private lemma singleCupClosed_exact_right (r s : ℕ) (α : U → X) (hα : DSmooth α)
    (x : secondRelClosedForms r α hα) {y : secondRelClosedForms s α hα}
    (hy : y.1 ∈ secondRelExactForms s α hα) :
    (singleCupClosed r s α hα x y).1 ∈ secondRelExactForms (r + s) α hα := by
  have hx := mem_secondRelClosedForms_iff_components.mp x.2
  cases s with
  | zero =>
    have hy0 : y.1.1 = 0 := congrArg Prod.fst ((mem_secondRelExactForms_zero_iff).mp hy)
    have hres : (singleCupClosed r 0 α hα x y).1 = 0 := by
      apply Prod.ext
      · cases r <;> dsimp only [singleCupClosed] <;> rw [hy0, map_zero] <;> rfl
      · cases r with
        | zero => exact horizShift_zero_eq α _ _
        | succ r' =>
          dsimp only [singleCupClosed]; rw [hy0, map_zero, map_zero, horizShiftCastDeg_zero]; rfl
    rw [hres]; exact Submodule.zero_mem _
  | succ s' =>
    obtain ⟨⟨xi, sigma⟩, hxs⟩ := (mem_secondRelExactForms_succ_iff).mp hy
    have hμ : y.1.1 = DifferentialForm.extDeriv xi := (congrArg Prod.fst hxs).symm
    rw [mem_secondRelExactForms_add_succ_iff]
    cases r with
    | zero =>
      have hx0 : horizPullback 0 α hα x.1.1 = 0 := hx.2.trans (horizShiftExtDeriv_zero α x.1.2)
      refine ⟨(DifferentialForm.wedge x.1.1 xi, 0), Prod.ext ?_ ?_⟩
      · rw [secondRelDiff_apply]; dsimp only [singleCupClosed]
        rw [DifferentialForm.extDeriv_wedge, hx.1, map_zero, LinearMap.zero_apply, castDeg_zero,
          zero_add ((-1 : ℝ) ^ 0 • DifferentialForm.castDeg _ _), pow_zero, one_smul, ← hμ]
        rfl
      · rw [secondRelDiff_apply]; dsimp only [singleCupClosed]
        rw [map_zero, sub_zero, horizPullback_wedge, hx0, map_zero, LinearMap.zero_apply]
    | succ r' =>
      let hdeg : r' + s' + 1 = (r' + 1) + s' := by omega
      refine ⟨(-1 : ℝ) ^ (r' + 1) • (DifferentialForm.wedge x.1.1 xi,
        horizShiftCastDeg hdeg α (horizWedge r' s' α x.1.2 (horizPullback s' α hα xi))), ?_⟩
      rw [map_smul, secondRelDiff_apply, Prod.smul_mk]; dsimp only [singleCupClosed]
      apply Prod.ext <;> dsimp only
      · rw [DifferentialForm.extDeriv_wedge, hx.1, map_zero, LinearMap.zero_apply, castDeg_zero,
          zero_add ((-1 : ℝ) ^ (r' + 1) • DifferentialForm.castDeg _ _), smul_smul,
          neg_one_pow_sq, one_smul, ← hμ]
        rfl
      · rw [horizShiftExtDeriv_castDeg, horizShiftExtDeriv_succ, horizExtDeriv_horizWedge,
          show horizExtDeriv r' α x.1.2 = horizPullback (r' + 1) α hα x.1.1 from
            (horizShiftExtDeriv_succ r' α x.1.2).symm.trans hx.2.symm,
          horizShiftCastDeg_eq_horizCastDeg _ (show r' + (s' + 1) = (r' + 1) + s' by omega)]
        apply Subtype.ext
        simp only [SetLike.val_smul, Submodule.coe_sub, Submodule.coe_add, horizPullback_coe,
          horizCastDeg_coe, horizWedge_coe, horizExtDeriv_coe]
        rw [DifferentialForm.pullback_wedge, map_add, map_smul, DifferentialForm.castDeg_castDeg,
          DifferentialForm.castDeg_castDeg, DifferentialForm.castDeg_refl, LinearEquiv.refl_apply,
          sub_add_eq_sub_sub, sub_self, zero_sub, smul_neg, smul_smul,
          show (-1 : ℝ) ^ (r' + 1) * (-1 : ℝ) ^ r' = -1 by
            rw [neg_one_pow_add_one, neg_mul, neg_one_pow_sq],
          neg_one_smul, neg_neg, ← DifferentialForm.pullback_extDeriv, ← hμ]

/-- **Single-map relative cup product**
$\smile : \mathcal{H}^r(X, \alpha) \to_{\mathbb{R}} \mathcal{H}^s(X, \alpha) \to_{\mathbb{R}}
\mathcal{H}^{r+s}(X, \alpha)$ on the second relative De Rham cohomology of a smooth map
$\alpha : U \to X$, induced on closed cocycles by
$[(\omega, \theta)] \smile [(\mu, \tau)] = [(\omega \wedge \mu, \theta \wedge d\tau)]$. -/
def secondRelSingleCup (r s : ℕ) (α : U → X) (hα : DSmooth α) :
    SecondRelCohomology r α hα →ₗ[ℝ] SecondRelCohomology s α hα →ₗ[ℝ]
      SecondRelCohomology (r + s) α hα :=
  Submodule.liftQ
    ((secondRelExactForms r α hα).comap (secondRelClosedForms r α hα).subtype)
    ({ toFun := fun x ↦
        Submodule.liftQ
          ((secondRelExactForms s α hα).comap (secondRelClosedForms s α hα).subtype)
          ((secondRelCohomMk (r + s) α hα).comp
            ({ toFun := fun y ↦ singleCupClosed r s α hα x y
               map_add' := singleCupClosed_add_right r s α hα x
               map_smul' := fun c y ↦ singleCupClosed_smul_right r s α hα c x y } :
              secondRelClosedForms s α hα →ₗ[ℝ] secondRelClosedForms (r + s) α hα))
          (fun _ hy ↦ by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, secondRelCohomMk_eq_zero_iff]
            exact singleCupClosed_exact_right r s α hα x hy)
       map_add' := fun x₁ x₂ ↦ by
         apply LinearMap.ext
         refine (secondRelCohomMk_surjective s α hα).forall.mpr fun y ↦ ?_
         change secondRelCohomMk (r + s) α hα (singleCupClosed r s α hα (x₁ + x₂) y) =
           secondRelCohomMk (r + s) α hα (singleCupClosed r s α hα x₁ y) +
             secondRelCohomMk (r + s) α hα (singleCupClosed r s α hα x₂ y)
         rw [← map_add, singleCupClosed_add_left]
       map_smul' := fun c x ↦ by
         apply LinearMap.ext
         refine (secondRelCohomMk_surjective s α hα).forall.mpr fun y ↦ ?_
         change secondRelCohomMk (r + s) α hα (singleCupClosed r s α hα (c • x) y) =
           c • secondRelCohomMk (r + s) α hα (singleCupClosed r s α hα x y)
         rw [← map_smul, singleCupClosed_smul_left] } :
      secondRelClosedForms r α hα →ₗ[ℝ] SecondRelCohomology s α hα →ₗ[ℝ]
        SecondRelCohomology (r + s) α hα)
    (fun _ hx ↦ by
      rw [LinearMap.mem_ker]; apply LinearMap.ext
      refine (secondRelCohomMk_surjective s α hα).forall.mpr fun y ↦ ?_
      change secondRelCohomMk (r + s) α hα (singleCupClosed r s α hα _ y) = 0
      rw [secondRelCohomMk_eq_zero_iff]; exact singleCupClosed_exact_left r s α hα hx y)

private lemma secondRelSingleCup_mk (r s : ℕ) (α : U → X) (hα : DSmooth α)
    (x : secondRelClosedForms r α hα) (y : secondRelClosedForms s α hα) :
    secondRelSingleCup r s α hα (secondRelCohomMk r α hα x) (secondRelCohomMk s α hα y) =
      secondRelCohomMk (r + s) α hα (singleCupClosed r s α hα x y) :=
  rfl

/-- Explicit cocycle formula for `secondRelSingleCup` in degree `0` on the left. -/
theorem secondRelSingleCup_mk_zero_left {s : ℕ} (α : U → X) (hα : DSmooth α)
    (x : secondRelClosedForms 0 α hα) (y : secondRelClosedForms s α hα) :
    secondRelSingleCup 0 s α hα (secondRelCohomMk 0 α hα x) (secondRelCohomMk s α hα y) =
      secondRelCohomMk (0 + s) α hα
        ⟨(DifferentialForm.wedge x.1.1 y.1.1, 0), by
          rw [mem_secondRelClosedForms_iff_components]
          have hx := mem_secondRelClosedForms_iff_components.mp x.2
          have hy := mem_secondRelClosedForms_iff_components.mp y.2
          have hx0 : horizPullback 0 α hα x.1.1 = 0 := hx.2.trans (horizShiftExtDeriv_zero α x.1.2)
          refine ⟨DifferentialForm.wedge_mem_closedForms hx.1 hy.1, ?_⟩
          rw [map_zero, horizPullback_wedge, hx0, map_zero, LinearMap.zero_apply]⟩ :=
  secondRelSingleCup_mk 0 s α hα x y

/-- Explicit cocycle formula for `secondRelSingleCup` in positive degrees `r + 1` and `s + 1`:
$[(\omega, \theta)] \smile [(\mu, \tau)] = [(\omega \wedge \mu, \theta \wedge d\tau)]$. -/
theorem secondRelSingleCup_mk_succ {r s : ℕ} (α : U → X) (hα : DSmooth α)
    (x : secondRelClosedForms (r + 1) α hα) (y : secondRelClosedForms (s + 1) α hα) :
    secondRelSingleCup (r + 1) (s + 1) α hα
        (secondRelCohomMk (r + 1) α hα x) (secondRelCohomMk (s + 1) α hα y) =
      secondRelCohomMk ((r + 1) + (s + 1)) α hα
        ⟨(DifferentialForm.wedge x.1.1 y.1.1,
            horizShiftCastDeg (show r + (s + 1) + 1 = (r + 1) + (s + 1) by omega) α
              (horizWedge r (s + 1) α x.1.2 (horizExtDeriv s α y.1.2))), by
          rw [mem_secondRelClosedForms_iff_components]
          have hx := mem_secondRelClosedForms_iff_components.mp x.2
          have hy := mem_secondRelClosedForms_iff_components.mp y.2
          have hx_d : DifferentialForm.extDeriv x.1.2.1 = DifferentialForm.pullback hα x.1.1 :=
            congrArg Subtype.val ((horizShiftExtDeriv_succ r α x.1.2).symm.trans hx.2.symm)
          have hy_d : DifferentialForm.extDeriv y.1.2.1 = DifferentialForm.pullback hα y.1.1 :=
            congrArg Subtype.val ((horizShiftExtDeriv_succ s α y.1.2).symm.trans hy.2.symm)
          refine ⟨DifferentialForm.wedge_mem_closedForms hx.1 hy.1, ?_⟩
          rw [horizShiftExtDeriv_castDeg, horizShiftExtDeriv_succ]; apply Subtype.ext
          simp only [horizPullback_coe, horizCastDeg_coe, horizExtDeriv_coe, horizWedge_coe]
          rw [DifferentialForm.pullback_wedge, DifferentialForm.extDeriv_wedge, hx_d,
            DifferentialForm.extDeriv_extDeriv, map_zero, LinearEquiv.map_zero, smul_zero,
            add_zero (DifferentialForm.castDeg _ _), DifferentialForm.castDeg_castDeg, hy_d]
          rfl⟩ := by
  have hy : horizPullback (s + 1) α hα y.1.1 = horizExtDeriv s α y.1.2 :=
    (mem_secondRelClosedForms_iff_components.mp y.2).2
  rw [secondRelSingleCup_mk (r + 1) (s + 1) α hα x y]
  congr 1; apply Subtype.ext; apply Prod.ext
  · rfl
  · simp only [singleCupClosed, hy]

/-- Compatibility of `secondRelSingleCup` with the canonical projection `secondRelProjCohom` into
absolute De Rham cohomology. -/
theorem secondRelProjCohom_secondRelSingleCup {r s : ℕ} (α : U → X) (hα : DSmooth α)
    (a : SecondRelCohomology r α hα) (b : SecondRelCohomology s α hα) :
    secondRelProjCohom (r + s) α hα (secondRelSingleCup r s α hα a b) =
      DeRhamCohomology.cup (secondRelProjCohom r α hα a) (secondRelProjCohom s α hα b) := by
  obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r α hα a
  obtain ⟨y, rfl⟩ := secondRelCohomMk_surjective s α hα b
  rw [secondRelSingleCup_mk, secondRelProjCohom_mk, secondRelProjCohom_mk, secondRelProjCohom_mk,
    DeRhamCohomology.cup_mk]
  cases r <;> rfl

/-- **Graded commutativity of the single-map relative cup product**:
$b \smile a = (-1)^{rs}\,(a \smile b)$ up to degree transport `secondRelCohomCastDeg`. -/
theorem secondRelSingleCup_comm {r s : ℕ} (α : U → X) (hα : DSmooth α)
    (a : SecondRelCohomology r α hα) (b : SecondRelCohomology s α hα) :
    secondRelSingleCup s r α hα b a =
      (-1 : ℝ) ^ (r * s) •
        secondRelCohomCastDeg (Nat.add_comm r s) α hα (secondRelSingleCup r s α hα a b) := by
  obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r α hα a
  obtain ⟨y, rfl⟩ := secondRelCohomMk_surjective s α hα b
  have hx := mem_secondRelClosedForms_iff_components.mp x.2
  have hy := mem_secondRelClosedForms_iff_components.mp y.2
  rw [secondRelSingleCup_mk, secondRelSingleCup_mk]
  cases r with
  | zero =>
    cases s with
    | zero =>
      rw [zero_mul, pow_zero, one_smul, secondRelCohomCastDeg_mk]
      congr 1; apply Subtype.ext; apply Prod.ext
      · rw [secondRelCastDeg_fst]; dsimp only [singleCupClosed]
        rw [DifferentialForm.wedge_comm y.1.1 x.1.1, zero_mul, pow_zero, one_smul]
      · exact horizShift_zero_eq α _ _
    | succ s' =>
      rw [zero_mul, pow_zero, one_smul, secondRelCohomCastDeg_mk]
      have hx0 : horizPullback 0 α hα x.1.1 = 0 := hx.2.trans (horizShiftExtDeriv_zero α x.1.2)
      congr 1; apply Subtype.ext; apply Prod.ext
      · rw [secondRelCastDeg_fst]; dsimp only [singleCupClosed]
        rw [DifferentialForm.wedge_comm y.1.1 x.1.1, mul_zero, pow_zero, one_smul]
      · rw [secondRelCastDeg_snd]; dsimp only [singleCupClosed]
        rw [hx0, map_zero, horizShiftCastDeg_zero, horizShiftCastDeg_zero]
  | succ r' =>
    cases s with
    | zero =>
      rw [mul_zero, pow_zero, one_smul, secondRelCohomCastDeg_mk]
      have hy0 : horizPullback 0 α hα y.1.1 = 0 := hy.2.trans (horizShiftExtDeriv_zero α y.1.2)
      congr 1; apply Subtype.ext; apply Prod.ext
      · rw [secondRelCastDeg_fst]; dsimp only [singleCupClosed]
        rw [DifferentialForm.wedge_comm y.1.1 x.1.1, zero_mul, pow_zero, one_smul]
      · rw [secondRelCastDeg_snd]; dsimp only [singleCupClosed]
        rw [hy0, map_zero, horizShiftCastDeg_zero, horizShiftCastDeg_zero]
    | succ s' =>
      rw [secondRelCohomCastDeg_mk, ← map_smul, secondRelCohomMk_eq_mk_iff,
        mem_secondRelExactForms_add_succ_iff]
      let sgn : ℝ := (-1 : ℝ) ^ ((r' + 1) * (s' + 1))
      let sgn2 : ℝ := sgn * (-1 : ℝ) ^ (r' + 1)
      let η : horizShift (s' + 1 + r') α :=
        (-sgn2) • horizShiftCastDeg (show r' + s' + 1 = s' + 1 + r' by omega) α
          (horizWedge r' s' α x.1.2 y.1.2)
      refine ⟨(0, η), Prod.ext ?_ ?_⟩
      · rw [secondRelDiff_apply, Prod.fst_sub, SetLike.val_smul]
        change DifferentialForm.extDeriv (0 : RealDifferentialForm (s' + 1 + r') X) =
          (singleCupClosed (s' + 1) (r' + 1) α hα y x).1.1 -
            sgn • (secondRelCastDeg (Nat.add_comm (r' + 1) (s' + 1)) α
              (singleCupClosed (r' + 1) (s' + 1) α hα x y).1).1
        rw [secondRelCastDeg_fst]
        dsimp only [singleCupClosed]
        rw [map_zero, DifferentialForm.wedge_comm y.1.1 x.1.1,
          show (s' + 1) * (r' + 1) = (r' + 1) * (s' + 1) by ring, sub_self]
      · rw [secondRelDiff_apply, Prod.snd_sub, SetLike.val_smul]
        change horizPullback (s' + 1 + r') α hα 0 - horizShiftExtDeriv (s' + 1 + r') α η =
          (singleCupClosed (s' + 1) (r' + 1) α hα y x).1.2 -
            sgn • (secondRelCastDeg (Nat.add_comm (r' + 1) (s' + 1)) α
              (singleCupClosed (r' + 1) (s' + 1) α hα x y).1).2
        rw [secondRelCastDeg_snd]
        dsimp only [singleCupClosed, η]
        rw [map_zero, zero_sub, map_smul, neg_smul, neg_neg, horizShiftExtDeriv_castDeg,
          horizShiftExtDeriv_succ, horizExtDeriv_horizWedge, horizShiftCastDeg_horizShiftCastDeg,
          horizShiftCastDeg_eq_horizCastDeg _ (show s' + (r' + 1) = s' + 1 + r' by omega),
          horizShiftCastDeg_eq_horizCastDeg _ (show r' + (s' + 1) = (s' + 1) + r' by omega),
          show horizExtDeriv r' α x.1.2 = horizPullback (r' + 1) α hα x.1.1 from
            (horizShiftExtDeriv_succ r' α x.1.2).symm.trans hx.2.symm,
          show horizExtDeriv s' α y.1.2 = horizPullback (s' + 1) α hα y.1.1 from
            (horizShiftExtDeriv_succ s' α y.1.2).symm.trans hy.2.symm]
        apply Subtype.ext
        simp only [SetLike.val_smul, Submodule.coe_sub, Submodule.coe_add, horizCastDeg_coe,
          horizWedge_coe, horizPullback_coe]
        have hpow1 : (-1 : ℝ) ^ (s' * (r' + 1)) = sgn2 := by
          dsimp only [sgn2, sgn]
          rw [← pow_add, show (r' + 1) * (s' + 1) + (r' + 1) = s' * (r' + 1) + 2 * (r' + 1) by
              ring, pow_add, neg_one_pow_two_mul, mul_one]
        have hpow2 : sgn2 * (-1 : ℝ) ^ r' = -sgn := by
          dsimp only [sgn2, sgn]
          rw [mul_assoc, ← pow_add, show r' + 1 + r' = 2 * r' + 1 by ring, pow_add,
            neg_one_pow_two_mul, one_mul, pow_one, mul_neg_one]
        rw [DifferentialForm.wedge_comm y.1.2.1 (DifferentialForm.pullback hα x.1.1),
          map_smul, DifferentialForm.castDeg_castDeg, hpow1, map_add, map_smul,
          DifferentialForm.castDeg_castDeg, DifferentialForm.castDeg_castDeg, smul_add, smul_smul,
          hpow2, neg_smul, ← sub_eq_add_neg]

/-- **Associativity of the single-map relative cup product**:
$(a \smile b) \smile c = a \smile (b \smile c)$ up to degree transport `secondRelCohomCastDeg`. -/
theorem secondRelSingleCup_assoc {r s t : ℕ} (α : U → X) (hα : DSmooth α)
    (a : SecondRelCohomology r α hα) (b : SecondRelCohomology s α hα)
    (c : SecondRelCohomology t α hα) :
    secondRelSingleCup (r + s) t α hα (secondRelSingleCup r s α hα a b) c =
      secondRelCohomCastDeg (Nat.add_assoc r s t).symm α hα
        (secondRelSingleCup r (s + t) α hα a (secondRelSingleCup s t α hα b c)) := by
  obtain ⟨x, rfl⟩ := secondRelCohomMk_surjective r α hα a
  obtain ⟨y, rfl⟩ := secondRelCohomMk_surjective s α hα b
  obtain ⟨z, rfl⟩ := secondRelCohomMk_surjective t α hα c
  have hy := mem_secondRelClosedForms_iff_components.mp y.2
  rw [secondRelSingleCup_mk, secondRelSingleCup_mk, secondRelSingleCup_mk,
    secondRelSingleCup_mk, secondRelCohomCastDeg_mk]
  congr 1; apply Subtype.ext; apply Prod.ext
  · rw [secondRelCastDeg_fst]
    cases r <;> cases s <;> exact DifferentialForm.wedge_assoc x.1.1 y.1.1 z.1.1
  · rw [secondRelCastDeg_snd]
    cases r with
    | zero =>
      cases s with
      | zero =>
        dsimp only [singleCupClosed]
        rw [horizShiftCastDeg_zero]
      | succ s' =>
        dsimp only [singleCupClosed]
        rw [horizShiftCastDeg_zero, map_zero, LinearMap.zero_apply, horizShiftCastDeg_zero]
    | succ r' =>
      cases s with
      | zero =>
        have hy0 : horizPullback 0 α hα y.1.1 = 0 := hy.2.trans (horizShiftExtDeriv_zero α y.1.2)
        have hL : horizWedge r' 0 α x.1.2 (horizPullback 0 α hα y.1.1) = 0 := by
          rw [hy0, map_zero]
        have hR : horizPullback (0 + t) α hα (DifferentialForm.wedge y.1.1 z.1.1) = 0 := by
          rw [horizPullback_wedge, hy0, map_zero, LinearMap.zero_apply]
        dsimp only [singleCupClosed]
        rw [hL, horizShiftCastDeg_zero, map_zero, LinearMap.zero_apply, horizShiftCastDeg_zero,
          hR, map_zero, horizShiftCastDeg_zero, horizShiftCastDeg_zero]
      | succ s' =>
        dsimp only [singleCupClosed]
        rw [horizShiftCastDeg_horizShiftCastDeg]
        have hL : ((r' + 1) + s') + t + 1 = (r' + 1) + (s' + 1) + t := by omega
        have hR : r' + ((s' + 1) + t) + 1 = ((r' + 1) + s') + t + 1 := by omega
        rw [← horizShiftCastDeg_horizShiftCastDeg hR hL]
        refine congrArg (horizShiftCastDeg hL α) ?_
        rw [horizShiftCastDeg_eq_horizCastDeg _ (show r' + (s' + 1) = (r' + 1) + s' by omega),
          horizShiftCastDeg_eq_horizCastDeg _
            (show r' + ((s' + 1) + t) = ((r' + 1) + s') + t by omega)]
        apply Subtype.ext
        simp only [horizCastDeg_coe, horizWedge_coe, horizPullback_coe]
        rw [DifferentialForm.pullback_wedge, DifferentialForm.wedge_castDeg_left,
          DifferentialForm.wedge_assoc, DifferentialForm.castDeg_castDeg]

end SingleCup

end Papers.arxiv_2306_06478

end

end

/-! ### 2. Symmetry of `HasMayerVietorisSurj` -/

@[expose] public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped Topology Diffeology

namespace Papers.arxiv_2306_06478

section PullbackSwap

universe u v w

variable {U : Type u} {V : Type v} {X : Type w}
variable [DiffeologicalSpace U] [DiffeologicalSpace V]

/-- Symmetry diffeomorphism `Pullback α β ≃ᵈ Pullback β α` swapping the two fiber-product
coordinates. -/
def pullbackSwap (α : U → X) (β : V → X) : Pullback α β ≃ᵈ Pullback β α where
  toFun := pullbackMk (pbSnd α β) (pbFst α β) (fun p ↦ p.2.symm)
  invFun := pullbackMk (pbSnd β α) (pbFst β α) (fun p ↦ p.2.symm)
  left_inv _ := rfl
  right_inv _ := rfl
  dSmooth_toFun := dSmooth_pullbackMk dSmooth_pbSnd dSmooth_pbFst (fun p ↦ p.2.symm)
  dSmooth_invFun := dSmooth_pullbackMk dSmooth_pbSnd dSmooth_pbFst (fun p ↦ p.2.symm)

/-- Evaluating `pullbackSwap α β` reverses the pair components. -/
@[simp] theorem pullbackSwap_apply (α : U → X) (β : V → X) (p : Pullback α β) :
    pullbackSwap α β p = ⟨(p.1.2, p.1.1), p.2.symm⟩ := rfl

/-- The inverse of `pullbackSwap α β` is `pullbackSwap β α`. -/
@[simp] theorem pullbackSwap_symm (α : U → X) (β : V → X) :
    (pullbackSwap α β).symm = pullbackSwap β α := rfl

/-- `pullbackSwap α β` intertwines `pbFst β α` with `pbSnd α β`. -/
theorem pbFst_comp_pullbackSwap (α : U → X) (β : V → X) :
    pbFst β α ∘ pullbackSwap α β = pbSnd α β := rfl

/-- `pullbackSwap α β` intertwines `pbSnd β α` with `pbFst α β`. -/
theorem pbSnd_comp_pullbackSwap (α : U → X) (β : V → X) :
    pbSnd β α ∘ pullbackSwap α β = pbFst α β := rfl

/-- `pullbackSwap α β` commutes with the canonical maps to `X`. -/
theorem pbMap_comp_pullbackSwap (α : U → X) (β : V → X) :
    pbMap β α ∘ pullbackSwap α β = pbMap α β :=
  funext fun p ↦ p.2.symm

/-- Pulling back `mvPi k β α p` along `pullbackSwap α β` negates and swaps the components of
`mvPi k α β`. -/
theorem mvPi_pullbackSwap (k : ℕ) (α : U → X) (β : V → X)
    (p : horizForms k β × horizForms k α) :
    horizPullbackComp k (pullbackSwap α β).dSmooth (pbMap_comp_pullbackSwap α β)
        (mvPi k β α p) =
      -mvPi k α β (p.2, p.1) := by
  apply Subtype.ext
  change DifferentialForm.pullback (pullbackSwap α β).dSmooth
      (DifferentialForm.pullback dSmooth_pbFst p.1.1 -
        DifferentialForm.pullback dSmooth_pbSnd p.2.1) =
    -(DifferentialForm.pullback dSmooth_pbFst p.2.1 -
      DifferentialForm.pullback dSmooth_pbSnd p.1.1)
  rw [map_sub, ← DifferentialForm.pullback_comp_apply, ← DifferentialForm.pullback_comp_apply]
  have h1 : DifferentialForm.pullback (dSmooth_pbFst.comp (pullbackSwap α β).dSmooth) p.1.1 =
      DifferentialForm.pullback (dSmooth_pbSnd (α := α) (β := β)) p.1.1 := rfl
  have h2 : DifferentialForm.pullback (dSmooth_pbSnd.comp (pullbackSwap α β).dSmooth) p.2.1 =
      DifferentialForm.pullback (dSmooth_pbFst (α := α) (β := β)) p.2.1 := rfl
  rw [h1, h2, neg_sub]

/-- **Symmetry of Mayer-Vietoris surjectivity**: if `HasMayerVietorisSurj α β` holds, then
`HasMayerVietorisSurj β α` also holds. -/
theorem hasMayerVietorisSurj_symm {α : U → X} {β : V → X} (h : HasMayerVietorisSurj α β) :
    HasMayerVietorisSurj β α := fun k c ↦ by
  let c' : horizForms k (pbMap α β) :=
    horizPullbackComp k (pullbackSwap α β).dSmooth (pbMap_comp_pullbackSwap α β) (-c)
  obtain ⟨⟨θ, τ⟩, hθτ⟩ := h k c'
  refine ⟨(τ, θ), ?_⟩
  apply Subtype.ext
  apply (pullbackSwap α β).differentialFormPullback.injective
  have hswap := congrArg Subtype.val (mvPi_pullbackSwap k α β (τ, θ))
  rw [horizPullbackComp_coe] at hswap
  change DifferentialForm.pullback (pullbackSwap α β).dSmooth (mvPi k β α (τ, θ)).1 =
    DifferentialForm.pullback (pullbackSwap α β).dSmooth c.1
  rw [hswap, hθτ]
  change -(horizPullbackComp k (pullbackSwap α β).dSmooth (pbMap_comp_pullbackSwap α β) (-c)).1 =
    DifferentialForm.pullback (pullbackSwap α β).dSmooth c.1
  simp only [horizPullbackComp_coe, Submodule.coe_neg, map_neg, neg_neg]

end PullbackSwap

end Papers.arxiv_2306_06478
