module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08449.LeftInverse

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Finite Irreducible Decomposition and Closure of $Z^1_{\mathrm{c,f}}(\mathcal{A}_K)$

Formalization of the second part of Section 3.6 (`main.tex` lines `2173–2193`): polar
partial-isometry decomposition, minimal projection refinement, Schur's lemma, finite direct-sum
decomposition into irreducibles, and closure of `HasFiniteStatistics` under unitary isomorphisms,
tensor products, finite direct sums, and subobjects of *Where Charged Sectors are Localizable: A
Viewpoint from Covariant Cohomology* (`arXiv:2306.08449`), under standard Lean axioms.

## Main declarations

* `Intertwiner.polarFactor`, `Intertwiner.supportProj`, `IsMinimalProjection`
* `isIrreducible_of_forall_isStarProjection`, `isIrreducible_of_splits_minimalProjection`
* `LeftInverse.restrictSubobject`, `LeftInverse.congrUnitaryIso`, `LeftInverse.tensor`,
  `LeftInverse.linearComb`
* `exists_irreducible_decomposition_of_hasFiniteStatistics`,
  `exists_irreducible_isDirectSum_of_hasFiniteStatistics`
* `CovariantCocycle.HasFiniteStatistics.of_unitaryIso`,
  `CovariantCocycle.HasFiniteStatistics.tensor`,
  `CovariantCocycle.HasFiniteStatistics.of_binaryDirectSum`,
  `hasFiniteStatistics_of_finiteDirectSum`, `CovariantCocycle.HasFiniteStatistics.of_isometry`
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Papers.arxiv_2306_08449 CStarAlgebra

universe uK uP uH

section DecompositionAndClosure
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

private theorem whiskerLeft_app (X : CovariantCocycle net) {Y Z : CovariantCocycle net}
    (f : Y ⟶ Z) (a : K) : (X ◁ f).app a = X.rhoAt a a (f.app a) := by
  change ((Intertwiner.id X).tensor f).app a = _; simp
private theorem whiskerRight_app {X Y : CovariantCocycle net} (f : X ⟶ Y)
    (Z : CovariantCocycle net) (a : K) : (f ▷ Z).app a = f.app a := by
  change (f.tensor (Intertwiner.id Z)).app a = _; simp
private theorem assoc_hom_app (X Y Z : CovariantCocycle net) (a : K) :
    (α_ X Y Z).hom.app a = 1 := eqToHom_app (tensor_assoc X Y Z) a
private theorem assoc_inv_app (X Y Z : CovariantCocycle net) (a : K) :
    (α_ X Y Z).inv.app a = 1 := eqToHom_app (tensor_assoc X Y Z).symm a
private theorem braidOp_tensor_right' (X Y Z : CovariantCocycle net) (a : K) :
    braidOp X (Y.tensor Z) a = Y.rhoAt a a (braidOp X Z a) * braidOp X Y a := by
  have h := congrArg (fun t => t.app a) (hexagon_forward X Y Z)
  simp only [category_comp_app, assoc_hom_app, whiskerLeft_app, whiskerRight_app,
    braidingIso_hom, braiding_app, one_mul, mul_one] at h
  exact h
private theorem braidOp_tensor_left' (X Y Z : CovariantCocycle net) (a : K) :
    braidOp (X.tensor Y) Z a = braidOp X Z a * X.rhoAt a a (braidOp Y Z a) := by
  have h := congrArg star (braidOp_tensor_right' Z X Y a)
  simpa only [braidOp_star, star_mul, ← X.rhoAt_star] using h

/-- Linear isometric equivalence induced by a unitary operator `U ∈ B(H)`. -/
noncomputable def unitaryCLMToLIE {U : H →L[ℂ] H}
    (h1 : Star.star U * U = 1) (h2 : U * Star.star U = 1) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv := LinearEquiv.ofLinearMap U.toLinearMap (Star.star U).toLinearMap
    (LinearMap.ext fun x => congrArg (· x) h2) (LinearMap.ext fun x => congrArg (· x) h1)
  norm_map' x := by
    have hle : ∀ {V : H →L[ℂ] H}, Star.star V * V = 1 → ∀ y : H, ‖V y‖ ≤ ‖y‖ :=
      fun {V} hV y => by
      have hsq : ‖V‖ ^ 2 ≤ 1 := by
        rw [sq, ← CStarRing.norm_star_mul_self, hV]
        exact ContinuousLinearMap.norm_id_le
      have hV1 : ‖V‖ ≤ 1 := by nlinarith [norm_nonneg V]
      calc ‖V y‖ ≤ ‖V‖ * ‖y‖ := ContinuousLinearMap.le_opNorm V y
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hV1 (norm_nonneg y)
        _ = ‖y‖ := one_mul _
    refine le_antisymm (hle h1 x) ?_
    have hux : Star.star U (U x) = x := by
      have h := congrArg (· x) h1
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
    conv_lhs => rw [← hux]
    exact hle (by simpa only [star_star] using h2) (U x)

/-- Polar partial-isometry intertwiner
`(t.\mathrm{polarFactor})_a := (t_a).\mathrm{polarFactor}`. -/
noncomputable def Intertwiner.polarFactor {X Y : CovariantCocycle net} (t : Intertwiner X Y) :
    Intertwiner X Y where
  app a := (t.app a).polarFactor
  mem_alg a := (net.alg a).polarFactor_mem (t.mem_alg a)
  intertwine g b := by
    let uX : H →L[ℂ] H := net.repOp g * X.op g b
    let uY : H →L[ℂ] H := net.repOp g * Y.op g b
    have huX1 : Star.star uX * uX = 1 := by
      simp only [uX, star_mul, mul_assoc]
      rw [← mul_assoc (Star.star (net.repOp g)), net.star_repOp_mul_self, one_mul,
        X.star_op_mul_op]
    have huX2 : uX * Star.star uX = 1 := by
      simp only [uX, star_mul, mul_assoc]
      rw [← mul_assoc (X.op g b), X.op_mul_star_op, one_mul, net.repOp_mul_star]
    have huY1 : Star.star uY * uY = 1 := by
      simp only [uY, star_mul, mul_assoc]
      rw [← mul_assoc (Star.star (net.repOp g)), net.star_repOp_mul_self, one_mul,
        Y.star_op_mul_op]
    have huY2 : uY * Star.star uY = 1 := by
      simp only [uY, star_mul, mul_assoc]
      rw [← mul_assoc (Y.op g b), Y.op_mul_star_op, one_mul, net.repOp_mul_star]
    let eX := unitaryCLMToLIE huX1 huX2
    let eY := unitaryCLMToLIE huY1 huY2
    have heY : (eY.symm : H →L[ℂ] H) = Star.star uY := by ext; rfl
    have heX : (eX.symm.symm : H →L[ℂ] H) = uX := by ext; rfl
    have ht_eq : t.app b.d1 = Star.star uY * t.app (g • b.d0) * uX := by
      have hint := t.intertwine g b; rw [ObservableNet.autInv_def] at hint
      calc t.app b.d1 = Star.star (Y.op g b) * (Y.op g b * t.app b.d1) := by
              rw [← mul_assoc, Y.star_op_mul_op, one_mul]
        _ = Star.star uY * t.app (g • b.d0) * uX := by
              rw [← hint]; simp only [uX, uY, star_mul, mul_assoc]
    have hpol := ContinuousLinearMap.polarFactor_conj eY.symm eX.symm (t.app (g • b.d0))
    rw [heY, heX, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc, ← ht_eq] at hpol
    rw [hpol, ObservableNet.autInv_def]
    symm
    calc Y.op g b * (Star.star uY * ((t.app (g • b.d0)).polarFactor * uX))
        = (Y.op g b * Star.star (Y.op g b)) * (Star.star (net.repOp g) *
            (t.app (g • b.d0)).polarFactor * net.repOp g * X.op g b) := by
            simp only [uX, uY, star_mul, mul_assoc]
      _ = Star.star (net.repOp g) * (t.app (g • b.d0)).polarFactor * net.repOp g * X.op g b := by
            rw [Y.op_mul_star_op, one_mul]

/-- Right support `*`-projection `u^* u` of an intertwiner `t ∈ (X, Y)`. -/
noncomputable def Intertwiner.supportProj {X Y : CovariantCocycle net} (t : Intertwiner X Y) :
    Intertwiner X X := t.polarFactor.star.comp t.polarFactor

@[simp] theorem Intertwiner.supportProj_app {X Y : CovariantCocycle net}
    (t : Intertwiner X Y) (a : K) : (t.supportProj).app a = (t.app a).kerᗮ.starProjection := by
  change Star.star (t.app a).polarFactor * (t.app a).polarFactor = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_polarFactor_comp_polarFactor]

theorem Intertwiner.isStarProjection_supportProj {X Y : CovariantCocycle net}
    (t : Intertwiner X Y) :
    (covariantCocycleCStarCategory net).IsStarProjection t.supportProj := by
  rw [isStarProjection_intertwiner_iff]
  refine ⟨Intertwiner.ext (funext fun a => ?_), by simp [Intertwiner.supportProj]⟩
  simp only [Intertwiner.comp_app, Intertwiner.supportProj_app]
  exact Submodule.isIdempotentElem_starProjection (K := (t.app a).kerᗮ)

@[simp] theorem Intertwiner.supportProj_eq_zero_iff {X Y : CovariantCocycle net}
    (t : Intertwiner X Y) : t.supportProj = 0 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hpol : t.polarFactor = 0 :=
      ((covariantCocycleCStarCategory net).star_comp_self_eq_zero_iff (x := X) (y := Y)).mp h
    let o : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at o ?_
    rw [← (t.app o).polarFactor_comp_modulus, show (t.app o).polarFactor = 0 from
      congrArg (fun s => s.app o) hpol, ContinuousLinearMap.zero_comp, Intertwiner.zero_app]
  · subst h
    refine Intertwiner.ext_at CausalPoset.nonempty.some ?_
    change Star.star (0 : H →L[ℂ] H).polarFactor * (0 : H →L[ℂ] H).polarFactor = 0
    rw [ContinuousLinearMap.polarFactor_zero, mul_zero]

theorem Intertwiner.eq_zero_of_supportProj_eq_id {X Y Z : CovariantCocycle net}
    {t : Intertwiner Y Z} (ht : t.supportProj = Intertwiner.id Y)
    {s : Intertwiner X Y} (hts : t.comp s = 0) : s = 0 := by
  let o : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at o ?_
  have hproj : (t.app o).kerᗮ.starProjection = 1 := by simpa using congrArg (fun r => r.app o) ht
  ext ξ
  have hker : s.app o ξ ∈ (t.app o).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact congrArg (· ξ) (congrArg (fun r => r.app o) hts)
  have h1 := Submodule.starProjection_orthogonal_val (K := (t.app o).ker) (s.app o ξ)
  rw [Submodule.starProjection_eq_self_iff.mpr hker, sub_self, hproj] at h1
  simpa using h1

/-- If every `*`-projection in `Intertwiner Y Y` is `0` or `1_Y`, then `Y` is irreducible. -/
theorem isIrreducible_of_forall_isStarProjection [Nontrivial H] {Y : CovariantCocycle net}
    (hproj : ∀ q : Intertwiner Y Y,
      (covariantCocycleCStarCategory net).IsStarProjection q → q = 0 ∨ q = Intertwiner.id Y) :
    Y.IsIrreducible := by
  have hsa : ∀ A : Intertwiner Y Y, IsSelfAdjoint A → ∃ r : ℝ, A = (r : ℂ) • Intertwiner.id Y :=
    fun A hA => by
    have hdichot : ∀ r : ℝ,
        A ≤ (r : ℂ) • Intertwiner.id Y ∨ (r : ℂ) • Intertwiner.id Y ≤ A := fun r => by
      let D : Intertwiner Y Y := A - (r : ℂ) • Intertwiner.id Y
      have hD_sa : IsSelfAdjoint D := by
        change D.star = D; dsimp only [D]
        have hAs : A.star = A := hA.star_eq
        rw [Intertwiner.star_sub, hAs, Intertwiner.star_smul, Complex.star_def,
          Complex.conj_ofReal, Intertwiner.star_id]
      have hsub_PN : D⁺ - D⁻ = D := CFC.posPart_sub_negPart D hD_sa
      rcases hproj (D⁺).supportProj (Intertwiner.isStarProjection_supportProj _) with hP0 | hP1
      · left; rw [← sub_nonpos]; change D ≤ 0
        rw [← hsub_PN, (Intertwiner.supportProj_eq_zero_iff _).mp hP0, zero_sub, neg_nonpos]
        exact CFC.negPart_nonneg D
      · right; rw [← sub_nonneg]; change 0 ≤ D
        rw [← hsub_PN, Intertwiner.eq_zero_of_supportProj_eq_id hP1 (CFC.posPart_mul_negPart D),
          sub_zero]
        exact CFC.posPart_nonneg D
    let S : Set ℝ := { r : ℝ | A ≤ (r : ℂ) • Intertwiner.id Y }
    have halg : ∀ r : ℝ, algebraMap ℝ (Intertwiner Y Y) r = (r : ℂ) • Intertwiner.id Y := fun r =>
      by rw [Algebra.algebraMap_eq_smul_one]; rfl
    have hS_ne : S.Nonempty := ⟨‖A‖, by
      dsimp only [S]; have h1 : A ≤ algebraMap ℝ (Intertwiner Y Y) ‖A‖ := hA.le_algebraMap_norm_self
      rwa [halg] at h1⟩
    have hS_bdd : BddBelow S := ⟨-‖A‖, fun r hr => by
      have h1 : -algebraMap ℝ (Intertwiner Y Y) ‖A‖ ≤ A := hA.neg_algebraMap_norm_le_self
      rw [← map_neg, halg] at h1
      have htr : ((-‖A‖ : ℝ) : ℂ) • Intertwiner.id Y ≤ (r : ℂ) • Intertwiner.id Y := h1.trans hr
      rw [← sub_nonneg] at htr
      have hs : ((r : ℂ) • Intertwiner.id Y) - (((-‖A‖ : ℝ) : ℂ) • Intertwiner.id Y) =
          ((r - -‖A‖ : ℝ) : ℂ) • Intertwiner.id Y := by rw [← sub_smul]; push_cast; rfl
      rw [hs] at htr
      linarith [(Intertwiner.ofReal_smul_id_isPositive_iff Y _).mp htr]⟩
    let c : ℝ := sInf S
    refine ⟨c, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun δ hδ => ?_) (norm_nonneg _)))⟩
    rw [zero_add]
    let ε : ℝ := δ / (3 * (‖Intertwiner.id Y‖ + 1))
    have hden : 0 < 3 * (‖Intertwiner.id Y‖ + 1) := by positivity
    have hε : 0 < ε := div_pos hδ hden
    obtain ⟨r₁, hr₁S, _⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right c hε)
    have h_up : A ≤ ((c + ε : ℝ) : ℂ) • Intertwiner.id Y := hr₁S.trans (by
      rw [← sub_nonneg]
      have hs : (((c + ε : ℝ) : ℂ) • Intertwiner.id Y) - ((r₁ : ℂ) • Intertwiner.id Y) =
          ((c + ε - r₁ : ℝ) : ℂ) • Intertwiner.id Y := by rw [← sub_smul]; push_cast; rfl
      rw [hs]
      exact Intertwiner.IsPositive.smul_of_nonneg (by linarith) (Intertwiner.isPositive_id Y))
    have h_low : ((c - ε : ℝ) : ℂ) • Intertwiner.id Y ≤ A :=
      (hdichot (c - ε)).resolve_left fun hm => by linarith [csInf_le hS_bdd hm]
    let W : Intertwiner Y Y := (A - (c : ℂ) • Intertwiner.id Y) + (ε : ℂ) • Intertwiner.id Y
    have hW0 : (0 : Intertwiner Y Y) ≤ W := by
      have heq : W = A - ((c - ε : ℝ) : ℂ) • Intertwiner.id Y := by
        dsimp only [W]; push_cast; rw [sub_smul]; abel
      rwa [heq, sub_nonneg]
    have hW2 : W ≤ ((2 * ε : ℝ) : ℂ) • Intertwiner.id Y := by
      rw [← sub_nonneg]
      have heq : (((2 * ε : ℝ) : ℂ) • Intertwiner.id Y) - W =
          (((c + ε : ℝ) : ℂ) • Intertwiner.id Y) - A := by
        dsimp only [W]; push_cast; rw [add_smul, two_mul, add_smul]; abel
      rwa [heq, sub_nonneg]
    have hWn : ‖W‖ ≤ 2 * ε * ‖Intertwiner.id Y‖ := by
      have h1 := Intertwiner.norm_le_norm_of_le hW0 hW2
      rwa [norm_smul, Complex.norm_of_nonneg (by linarith : 0 ≤ 2 * ε)] at h1
    calc ‖A - (c : ℂ) • Intertwiner.id Y‖ = ‖W - (ε : ℂ) • Intertwiner.id Y‖ := by
          dsimp [W]; rw [add_sub_cancel_right]
      _ ≤ ‖W‖ + ‖(ε : ℂ) • Intertwiner.id Y‖ := norm_sub_le _ _
      _ ≤ 2 * ε * ‖Intertwiner.id Y‖ + ε * ‖Intertwiner.id Y‖ := by
          rw [norm_smul, Complex.norm_of_nonneg hε.le]; linarith
      _ ≤ 3 * ε * (‖Intertwiner.id Y‖ + 1) := by nlinarith
      _ = δ := by dsimp [ε]; field_simp [hden.ne']
  intro t
  obtain ⟨x, hx, -, hx_eq⟩ := CStarAlgebra.exists_sum_four_nonneg t
  choose r hr using fun i : Fin 4 => hsa (x i) (IsSelfAdjoint.of_nonneg (hx i))
  refine ⟨∑ i : Fin 4, Complex.I ^ (i : ℕ) * (r i : ℂ), ?_⟩
  rw [hx_eq, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [hr i, smul_smul]

/-- A minimal nonzero `*`-projection in `Intertwiner X X`. -/
def IsMinimalProjection {X : CovariantCocycle net} (e : Intertwiner X X) : Prop :=
  (covariantCocycleCStarCategory net).IsStarProjection e ∧ e ≠ 0 ∧
    ∀ q : Intertwiner X X, (covariantCocycleCStarCategory net).IsStarProjection q →
      e.comp q = q → q = 0 ∨ q = e

theorem isIrreducible_of_splits_minimalProjection [Nontrivial H]
    {X S : CovariantCocycle net} {e : Intertwiner X X} (he : IsMinimalProjection e)
    {w : Intertwiner S X} (hw_iso : w.star.comp w = Intertwiner.id S)
    (hw_proj : w.comp w.star = e) : S.IsIrreducible := by
  refine isIrreducible_of_forall_isStarProjection fun q hq => ?_
  rcases (isStarProjection_intertwiner_iff q).mp hq with ⟨hq_idem, hq_star⟩
  let q' : Intertwiner X X := w.comp (q.comp w.star)
  have hq'_proj : (covariantCocycleCStarCategory net).IsStarProjection q' := by
    rw [isStarProjection_intertwiner_iff]
    refine ⟨?_, by dsimp only [q']; simp [hq_star, Intertwiner.comp_assoc]⟩
    dsimp only [q']
    calc (w.comp (q.comp w.star)).comp (w.comp (q.comp w.star))
        = w.comp ((q.comp ((w.star.comp w).comp q)).comp w.star) := by
            simp only [Intertwiner.comp_assoc]
      _ = w.comp (q.comp w.star) := by
            rw [hw_iso, Intertwiner.id_comp, hq_idem]
  have heq' : e.comp q' = q' := by
    dsimp only [q']; rw [← hw_proj, Intertwiner.comp_assoc,
      ← Intertwiner.comp_assoc w.star w (q.comp w.star), hw_iso, Intertwiner.id_comp]
  have hback : w.star.comp (q'.comp w) = q := by
    dsimp only [q']
    calc w.star.comp ((w.comp (q.comp w.star)).comp w)
        = (w.star.comp w).comp (q.comp (w.star.comp w)) := by simp only [Intertwiner.comp_assoc]
      _ = q := by rw [hw_iso, Intertwiner.id_comp, Intertwiner.comp_id]
  rcases he.2.2 q' hq'_proj heq' with h0 | he_eq
  · exact Or.inl (by rw [← hback, h0, Intertwiner.zero_comp, Intertwiner.comp_zero])
  · exact Or.inr (by
      rw [← hback, he_eq, ← hw_proj]
      calc w.star.comp ((w.comp w.star).comp w)
          = (w.star.comp w).comp (w.star.comp w) := by simp only [Intertwiner.comp_assoc]
        _ = Intertwiner.id S := by rw [hw_iso, Intertwiner.id_comp])

/-- Pairwise orthogonal list of nonzero `*`-projections in `Intertwiner X X`. -/
private def OrthogonalProjList {X : CovariantCocycle net} (L : List (Intertwiner X X)) : Prop :=
  (∀ p ∈ L, (covariantCocycleCStarCategory net).IsStarProjection p ∧ p ≠ 0) ∧
    L.Pairwise fun p₁ p₂ => p₁.comp p₂ = 0

private theorem pairwise_proj_orth_get {X : CovariantCocycle net} {L : List (Intertwiner X X)}
    (hstar : ∀ p ∈ L, p.star = p) (hpw : L.Pairwise fun p₁ p₂ => p₁.comp p₂ = 0)
    {i j : Fin L.length} (hij : i ≠ j) : (L.get i).comp (L.get j) = 0 := by
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact List.pairwise_iff_get.mp hpw i j hlt
  · exact absurd (Fin.ext heq) hij
  · have hsymm : (L.get j).comp (L.get i) = 0 := List.pairwise_iff_get.mp hpw j i hgt
    have hst := congrArg Intertwiner.star hsymm
    rw [Intertwiner.star_comp, Intertwiner.star_zero, hstar _ (List.get_mem L i),
      hstar _ (List.get_mem L j)] at hst
    exact hst

private theorem card_orthogonalProjList_le {X : CovariantCocycle net} {N : ℕ}
    (hbound : ∀ (k : ℕ) (f : Fin k → Intertwiner X X),
      (∀ i, (covariantCocycleCStarCategory net).IsStarProjection (f i)) →
      (∀ i, f i ≠ 0) → (∀ i j, i ≠ j → (f i).comp (f j) = 0) → k ≤ N)
    {L : List (Intertwiner X X)} (hL : OrthogonalProjList L) : L.length ≤ N :=
  hbound L.length L.get (fun i => (hL.1 _ (List.get_mem L i)).1)
    (fun i => (hL.1 _ (List.get_mem L i)).2) fun _ _ hij =>
      pairwise_proj_orth_get
        (fun p hp => ((isStarProjection_intertwiner_iff p).mp (hL.1 p hp).1).2) hL.2 hij

private theorem refine_projection_with_ctx {X : CovariantCocycle net} {N : ℕ}
    (hbound : ∀ (k : ℕ) (f : Fin k → Intertwiner X X),
      (∀ i, (covariantCocycleCStarCategory net).IsStarProjection (f i)) →
      (∀ i, f i ≠ 0) → (∀ i j, i ≠ j → (f i).comp (f j) = 0) → k ≤ N) :
    ∀ (fuel : ℕ) (p : Intertwiner X X) (ctx : List (Intertwiner X X)),
      N - ctx.length ≤ fuel → (covariantCocycleCStarCategory net).IsStarProjection p → p ≠ 0 →
      OrthogonalProjList ctx → (∀ r ∈ ctx, p.comp r = 0) →
      ∃ L : List (Intertwiner X X), L ≠ [] ∧ (∀ e ∈ L, IsMinimalProjection e ∧ p.comp e = e) ∧
        L.Pairwise (fun e₁ e₂ => e₁.comp e₂ = 0) ∧ L.sum = p
  | fuel, p, ctx, hfuel, hp_proj, hp_ne, hctx, hp_orth => by
    classical
    by_cases hmin : IsMinimalProjection p
    · exact ⟨[p], List.cons_ne_nil _ _, fun e he => by
          rcases List.mem_singleton.mp he with rfl
          exact ⟨hmin, ((isStarProjection_intertwiner_iff e).mp hp_proj).1⟩,
        List.pairwise_singleton _ _, add_zero p⟩
    · have hp_cons : OrthogonalProjList (p :: ctx) :=
        ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ ⟨hp_proj, hp_ne⟩) (hctx.1 x),
         List.Pairwise.cons hp_orth hctx.2⟩
      have hlen_lt : ctx.length < N := by simpa using card_orthogonalProjList_le hbound hp_cons
      rcases fuel with _ | fuel'
      · omega
      · have hnot : ∃ q : Intertwiner X X,
            (covariantCocycleCStarCategory net).IsStarProjection q ∧
              p.comp q = q ∧ q ≠ 0 ∧ q ≠ p := by
          by_contra hall; push Not at hall
          exact hmin ⟨hp_proj, hp_ne, fun q hq hpq =>
            if hq0 : q = 0 then Or.inl hq0 else Or.inr (hall q hq hpq hq0)⟩
        obtain ⟨q, hq_proj, hpq, hq_ne, hq_nep⟩ := hnot
        rcases (isStarProjection_intertwiner_iff p).mp hp_proj with ⟨hp_idem, hp_star⟩
        rcases (isStarProjection_intertwiner_iff q).mp hq_proj with ⟨hq_idem, hq_star⟩
        have hqp : q.comp p = q := by
          simpa [Intertwiner.star_comp, hp_star, hq_star] using congrArg Intertwiner.star hpq
        let q' : Intertwiner X X := p - q
        have hq'_proj : (covariantCocycleCStarCategory net).IsStarProjection q' := by
          rw [isStarProjection_intertwiner_iff]; dsimp only [q']
          exact ⟨by rw [Intertwiner.sub_comp, Intertwiner.comp_sub, Intertwiner.comp_sub, hp_idem,
              hpq, hqp, hq_idem, sub_self, sub_zero],
            by rw [Intertwiner.star_sub, hp_star, hq_star]⟩
        have hqq' : q.comp q' = 0 := by
          dsimp only [q']; rw [Intertwiner.comp_sub, hqp, hq_idem, sub_self]
        have hq'q : q'.comp q = 0 := by
          dsimp only [q']; rw [Intertwiner.sub_comp, hpq, hq_idem, sub_self]
        have hpq' : p.comp q' = q' := by dsimp only [q']; rw [Intertwiner.comp_sub, hp_idem, hpq]
        have hq_orth_ctx : ∀ r ∈ ctx, q.comp r = 0 := fun r hr => by
          rw [← hqp, Intertwiner.comp_assoc, hp_orth r hr, Intertwiner.comp_zero]
        have hq'_orth_ctx : ∀ r ∈ ctx, q'.comp r = 0 := fun r hr => by
          dsimp only [q']; rw [Intertwiner.sub_comp, hp_orth r hr, hq_orth_ctx r hr, sub_zero]
        have hctx1 : OrthogonalProjList (q' :: ctx) :=
          ⟨fun x hx => (List.mem_cons.mp hx).elim
            (· ▸ ⟨hq'_proj, sub_ne_zero.mpr hq_nep.symm⟩) (hctx.1 x),
           List.Pairwise.cons hq'_orth_ctx hctx.2⟩
        obtain ⟨L₁, hL₁_ne, hL₁_min, hL₁_pw, hL₁_sum⟩ :=
          refine_projection_with_ctx hbound fuel' q (q' :: ctx) (by simp; omega) hq_proj hq_ne
            hctx1 (fun r hr => (List.mem_cons.mp hr).elim (· ▸ hqq') (hq_orth_ctx r))
        have hL₁_pos : 0 < L₁.length := List.length_pos_iff.mpr hL₁_ne
        have hL₁_eq_q : ∀ e ∈ L₁, e.comp q = e := fun e he => by
          have hs_e := ((isStarProjection_intertwiner_iff e).mp (hL₁_min e he).1.1).2
          simpa [Intertwiner.star_comp, hs_e, hq_star] using
            congrArg Intertwiner.star (hL₁_min e he).2
        have hctx2 : OrthogonalProjList (L₁ ++ ctx) :=
          ⟨fun x hx => (List.mem_append.mp hx).elim
            (fun h1 => ⟨(hL₁_min x h1).1.1, (hL₁_min x h1).1.2.1⟩) (hctx.1 x),
           List.pairwise_append.mpr ⟨hL₁_pw, hctx.2, fun e he r hr => by
             rw [← hL₁_eq_q e he, Intertwiner.comp_assoc, hq_orth_ctx r hr, Intertwiner.comp_zero]⟩⟩
        obtain ⟨L₂, -, hL₂_min, hL₂_pw, hL₂_sum⟩ :=
          refine_projection_with_ctx hbound fuel' q' (L₁ ++ ctx) (by simp; omega) hq'_proj
            (sub_ne_zero.mpr hq_nep.symm) hctx2 fun r hr => (List.mem_append.mp hr).elim
              (fun h1 => by rw [← (hL₁_min r h1).2, ← Intertwiner.comp_assoc, hq'q,
                Intertwiner.zero_comp]) (hq'_orth_ctx r)
        refine ⟨L₁ ++ L₂, List.append_ne_nil_of_left_ne_nil hL₁_ne L₂,
          fun e he => (List.mem_append.mp he).elim
            (fun h1 => ⟨(hL₁_min e h1).1,
              by rw [← (hL₁_min e h1).2, ← Intertwiner.comp_assoc, hpq]⟩)
            (fun h2 => ⟨(hL₂_min e h2).1,
              by rw [← (hL₂_min e h2).2, ← Intertwiner.comp_assoc, hpq']⟩),
          List.pairwise_append.mpr ⟨hL₁_pw, hL₂_pw, fun e₁ he₁ e₂ he₂ => by
            rw [← hL₁_eq_q e₁ he₁, ← (hL₂_min e₂ he₂).2, Intertwiner.comp_assoc,
              ← Intertwiner.comp_assoc q, hqq', Intertwiner.zero_comp, Intertwiner.comp_zero]⟩,
          by rw [List.sum_append, hL₁_sum, hL₂_sum]; dsimp [q']; abel⟩

/-- Every `*`-projection below a finite orthogonal-projection bound decomposes into pairwise
orthogonal minimal nonzero `*`-projections. -/
theorem refine_projection_any {X : CovariantCocycle net} {N : ℕ}
    (hbound : ∀ (k : ℕ) (f : Fin k → Intertwiner X X),
      (∀ i, (covariantCocycleCStarCategory net).IsStarProjection (f i)) →
      (∀ i, f i ≠ 0) → (∀ i j, i ≠ j → (f i).comp (f j) = 0) → k ≤ N)
    (p : Intertwiner X X) (hp : (covariantCocycleCStarCategory net).IsStarProjection p) :
    ∃ L : List (Intertwiner X X),
      (∀ e ∈ L, IsMinimalProjection e ∧ p.comp e = e) ∧
      L.Pairwise (fun e₁ e₂ => e₁.comp e₂ = 0) ∧ L.sum = p := by
  classical
  by_cases hp0 : p = 0
  · subst hp0; exact ⟨[], by simp, List.Pairwise.nil, rfl⟩
  · obtain ⟨L, -, hmin, hpw, hsum⟩ := refine_projection_with_ctx hbound N p [] (by simp) hp hp0
      ⟨by simp, List.Pairwise.nil⟩ (by simp)
    exact ⟨L, hmin, hpw, hsum⟩

/-- Restricted left inverse on `S` along `w ∈ (S, X)` scaled by `μ⁻¹`. -/
noncomputable def LeftInverse.restrictSubobject {X S : CovariantCocycle net}
    (φ : LeftInverse X) (w : Intertwiner S X) (μ : ℝ) : LeftInverse S where
  map Z Y :=
    { toFun := fun t =>
        ((μ : ℂ)⁻¹) • φ.map Z Y
          ((w.tensor (Intertwiner.id Y)).comp (t.comp (w.star.tensor (Intertwiner.id Z))))
      map_add' := fun _ _ => by simp [Intertwiner.comp_add, Intertwiner.add_comp, smul_add]
      map_smul' := fun c _ => by
        simp [Intertwiner.comp_smul, Intertwiner.smul_comp, smul_comm ((μ : ℂ)⁻¹) c] }
  map_tensor_id {Z Y} W t := by
    have hinner : (eqToHom (tensor_assoc X Y W)).comp
        ((((w.tensor (Intertwiner.id Y)).comp
            (t.comp (w.star.tensor (Intertwiner.id Z)))).tensor (Intertwiner.id W)).comp
          (eqToHom (tensor_assoc X Z W).symm)) =
        (w.tensor (Intertwiner.id (Y.tensor W))).comp
          (((eqToHom (tensor_assoc S Y W)).comp
              ((t.tensor (Intertwiner.id W)).comp (eqToHom (tensor_assoc S Z W).symm))).comp
            (w.star.tensor (Intertwiner.id (Z.tensor W)))) := by
      let o : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at o ?_
      simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
        CovariantCocycle.rhoAt_one, eqToHom_app, one_mul, mul_one]
    dsimp; rw [← hinner, φ.map_tensor_id, Intertwiner.tensor_smul_left]
  map_bimodule {Z Y Z' Y'} s t r := by
    have hinner : (w.tensor (Intertwiner.id Y')).comp
        ((((Intertwiner.id S).tensor s).comp (t.comp ((Intertwiner.id S).tensor r))).comp
          (w.star.tensor (Intertwiner.id Z'))) =
        ((Intertwiner.id X).tensor s).comp
          (((w.tensor (Intertwiner.id Y)).comp (t.comp (w.star.tensor (Intertwiner.id Z)))).comp
            ((Intertwiner.id X).tensor r)) := by
      let o : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at o ?_
      simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
        Intertwiner.star_app, CovariantCocycle.rhoAt_one, one_mul, mul_one]
      have hws : w.app o * S.rhoAt o o (s.app o) = X.rhoAt o o (s.app o) * w.app o :=
        w.app_mul_rhoAt o (s.mem_alg o)
      have hwr : star (w.app o) * X.rhoAt o o (r.app o) =
          S.rhoAt o o (r.app o) * star (w.app o) := by
        simpa only [Intertwiner.star_app] using w.star.app_mul_rhoAt o (r.mem_alg o)
      calc w.app o * (S.rhoAt o o (s.app o) * (t.app o *
              (S.rhoAt o o (r.app o) * star (w.app o))))
          = (w.app o * S.rhoAt o o (s.app o)) * t.app o *
              (S.rhoAt o o (r.app o) * star (w.app o)) := by simp only [mul_assoc]
        _ = (X.rhoAt o o (s.app o) * w.app o) * t.app o *
              (star (w.app o) * X.rhoAt o o (r.app o)) := by rw [hws, hwr]
        _ = X.rhoAt o o (s.app o) * (w.app o * (t.app o *
              (star (w.app o) * X.rhoAt o o (r.app o)))) := by simp only [mul_assoc]
    dsimp; rw [hinner, φ.map_bimodule]
    simp only [Intertwiner.comp_smul, Intertwiner.smul_comp]

@[simp] theorem LeftInverse.restrictSubobject_map {X S : CovariantCocycle net}
    (φ : LeftInverse X) (w : Intertwiner S X) (μ : ℝ) {Z Y : CovariantCocycle net}
    (t : Intertwiner (S.tensor Z) (S.tensor Y)) :
    (φ.restrictSubobject w μ).map Z Y t =
      ((μ : ℂ)⁻¹) • φ.map Z Y
        ((w.tensor (Intertwiner.id Y)).comp (t.comp (w.star.tensor (Intertwiner.id Z)))) := rfl

theorem LeftInverse.restrictSubobject_isPositive {X S : CovariantCocycle net}
    {φ : LeftInverse X} (hpos : φ.IsPositive) (w : Intertwiner S X) {μ : ℝ} (hμ : 0 ≤ μ) :
    (φ.restrictSubobject w μ).IsPositive := fun Y t ht => by
  obtain ⟨a, rfl⟩ := (Intertwiner.isPositive_iff_exists_star_comp_self t).mp ht
  have hsq : (w.tensor (Intertwiner.id Y)).comp
      ((a.star.comp a).comp (w.star.tensor (Intertwiner.id Y))) =
      (a.comp (w.star.tensor (Intertwiner.id Y))).star.comp
        (a.comp (w.star.tensor (Intertwiner.id Y))) := by simp [Intertwiner.comp_assoc]
  change (((μ : ℂ)⁻¹) • φ.map Y Y _).IsPositive
  rw [hsq, ← Complex.ofReal_inv]
  exact Intertwiner.IsPositive.smul_of_nonneg (inv_nonneg.mpr hμ)
    (hpos Y (Intertwiner.isPositive_star_comp_self _))

theorem LeftInverse.restrictSubobject_isNormalized {X S : CovariantCocycle net}
    (φ : LeftInverse X) (w : Intertwiner S X) {μ : ℝ} (hμ : 0 < μ)
    (hmap : φ.map (unitCocycle net) (unitCocycle net)
      ((w.comp w.star).tensor (Intertwiner.id (unitCocycle net))) =
      (μ : ℂ) • Intertwiner.id (unitCocycle net)) :
    (φ.restrictSubobject w μ).IsNormalized := by
  change ((μ : ℂ)⁻¹) • φ.map (unitCocycle net) (unitCocycle net)
    ((w.tensor (Intertwiner.id (unitCocycle net))).comp
      ((Intertwiner.id (S.tensor (unitCocycle net))).comp
        (w.star.tensor (Intertwiner.id (unitCocycle net))))) =
    Intertwiner.id (unitCocycle net)
  have hinner : (w.tensor (Intertwiner.id (unitCocycle net))).comp
      ((Intertwiner.id (S.tensor (unitCocycle net))).comp
        (w.star.tensor (Intertwiner.id (unitCocycle net)))) =
      (w.comp w.star).tensor (Intertwiner.id (unitCocycle net)) := by
    rw [Intertwiner.id_comp, ← Intertwiner.tensor_comp, Intertwiner.id_comp]
  rw [hinner, hmap, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ.ne'), one_smul]

/-- **Proposition (`main.tex:2187–2193`, finite irreducible decomposition)**: every object of
`Z^1_{c,f}(𝒜_K)` is a finite direct sum of irreducible objects in `Z^1_{c,f}(𝒜_K)`. -/
theorem exists_irreducible_decomposition_of_hasFiniteStatistics [Nontrivial H]
    {X : CovariantCocycle net} (hX : X.HasFiniteStatistics) :
    ∃ (k : ℕ) (S : Fin k → CovariantCocycle net) (w : ∀ i, Intertwiner (S i) X),
      (∀ i, (S i).IsIrreducible ∧ (S i).HasFiniteStatistics) ∧
      (∀ i, (w i).star.comp (w i) = Intertwiner.id (S i)) ∧
      (∀ i j, i ≠ j → (w i).star.comp (w j) = 0) ∧
      (∑ i, (w i).comp (w i).star) = Intertwiner.id X := by
  obtain ⟨φ, hpos, hnorm, c, hc_pos, hR_sq⟩ := hX
  let R : Intertwiner X X := φ.map X X (braiding X X)
  have hR_star : R.star = R := by
    dsimp only [R]; rw [← hpos.map_star X (braiding X X), braiding_star]
  let s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc_pos
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq : (s : ℂ) ^ 2 = (c : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hc_pos.le]
  let U : Intertwiner X X := ((s : ℂ)⁻¹) • R
  have hU_star : U.star = U := by
    dsimp only [U]
    rw [Intertwiner.star_smul, hR_star, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hU_sq : U.comp U = Intertwiner.id X := by
    dsimp only [U]
    rw [Intertwiner.smul_comp, Intertwiner.comp_smul, hR_sq, smul_smul, smul_smul]
    have hmul : (s : ℂ)⁻¹ * ((s : ℂ)⁻¹ * (c : ℂ)) = 1 := by
      rw [← mul_assoc, ← sq, inv_pow, hs_sq,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
    rw [mul_assoc, hmul, one_smul]
  let Ppos : Intertwiner X X := (2 : ℂ)⁻¹ • (Intertwiner.id X + U)
  let Pneg : Intertwiner X X := (2 : ℂ)⁻¹ • (Intertwiner.id X - U)
  have hP_sum : Ppos + Pneg = Intertwiner.id X := by
    dsimp only [Ppos, Pneg]
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ (Intertwiner.id X), smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have h2star : Star.star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
  have hPpos_proj : (covariantCocycleCStarCategory net).IsStarProjection Ppos := by
    rw [isStarProjection_intertwiner_iff]
    refine ⟨?_, by dsimp only [Ppos]; rw [Intertwiner.star_smul, h2star, Intertwiner.star_add,
      Intertwiner.star_id, hU_star]⟩
    dsimp only [Ppos]
    simp only [Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.add_comp,
      Intertwiner.comp_add, Intertwiner.id_comp, Intertwiner.comp_id, hU_sq]
    rw [← smul_add, smul_smul]
    have htwo : (Intertwiner.id X + U) + (U + Intertwiner.id X) =
        (2 : ℂ) • (Intertwiner.id X + U) := by
      rw [two_smul]; abel
    have hhalf : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ) = (2 : ℂ)⁻¹ := by norm_num
    rw [htwo, smul_smul, hhalf]
  have hPneg_proj : (covariantCocycleCStarCategory net).IsStarProjection Pneg := by
    rw [isStarProjection_intertwiner_iff]
    refine ⟨?_, by dsimp only [Pneg]; rw [Intertwiner.star_smul, h2star, Intertwiner.star_sub,
      Intertwiner.star_id, hU_star]⟩
    dsimp only [Pneg]
    simp only [Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.sub_comp,
      Intertwiner.comp_sub, Intertwiner.id_comp, Intertwiner.comp_id, hU_sq]
    rw [← smul_sub, smul_smul]
    have htwo : (Intertwiner.id X - U) - (U - Intertwiner.id X) =
        (2 : ℂ) • (Intertwiner.id X - U) := by
      rw [two_smul]; abel
    have hhalf : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ) = (2 : ℂ)⁻¹ := by norm_num
    rw [htwo, smul_smul, hhalf]
  have hPpos_neg : Ppos.comp Pneg = 0 := by
    dsimp only [Ppos, Pneg]
    simp only [Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.add_comp,
      Intertwiner.comp_sub, Intertwiner.id_comp, Intertwiner.comp_id, hU_sq]
    rw [← smul_sub, add_comm U (Intertwiner.id X), sub_self, smul_zero, smul_zero]
  have hRU : R = (s : ℂ) • U := by dsimp only [U]; rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  have hR_Ppos : R.comp Ppos = (s : ℂ) • Ppos := by
    dsimp only [Ppos]
    rw [hRU, Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.comp_add,
      Intertwiner.comp_id, hU_sq, add_comm, smul_comm]
  have hR_Pneg : R.comp Pneg = (-(s : ℂ)) • Pneg := by
    calc R.comp Pneg = ((s : ℂ) * (2 : ℂ)⁻¹) • (U - Intertwiner.id X) := by
            dsimp only [Pneg]
            rw [hRU, Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.comp_sub,
              Intertwiner.comp_id, hU_sq, smul_smul]
      _ = (-(s : ℂ)) • Pneg := by
            dsimp only [Pneg]
            rw [smul_smul, neg_mul, neg_smul, ← smul_neg, neg_sub]
  have hbound : ∀ (k : ℕ) (f : Fin k → Intertwiner X X),
      (∀ i, (covariantCocycleCStarCategory net).IsStarProjection (f i)) →
      (∀ i, f i ≠ 0) → (∀ i j, i ≠ j → (f i).comp (f j) = 0) → k ≤ Nat.floor (1 / c) :=
    fun _ f hfp hfn hfo =>
      (LeftInverse.IsStandard.card_orthogonal_projections_le hpos hnorm hc_pos hR_sq f hfp hfn
        hfo).2
  obtain ⟨L₁, hL₁_min, hL₁_pw, hL₁_sum⟩ := refine_projection_any hbound Ppos hPpos_proj
  obtain ⟨L₂, hL₂_min, hL₂_pw, hL₂_sum⟩ := refine_projection_any hbound Pneg hPneg_proj
  let L : List (Intertwiner X X) := L₁ ++ L₂
  have hL_min : ∀ e ∈ L, IsMinimalProjection e ∧
      (R.comp e = (s : ℂ) • e ∨ R.comp e = (-(s : ℂ)) • e) := fun e he => by
    rcases List.mem_append.mp he with he₁ | he₂
    · exact ⟨(hL₁_min e he₁).1, Or.inl (by
        rw [← (hL₁_min e he₁).2, ← Intertwiner.comp_assoc, hR_Ppos, Intertwiner.smul_comp])⟩
    · exact ⟨(hL₂_min e he₂).1, Or.inr (by
        rw [← (hL₂_min e he₂).2, ← Intertwiner.comp_assoc, hR_Pneg, Intertwiner.smul_comp])⟩
  have hL_pw : L.Pairwise (fun e₁ e₂ => e₁.comp e₂ = 0) := by
    refine List.pairwise_append.mpr ⟨hL₁_pw, hL₂_pw, fun e₁ he₁ e₂ he₂ => ?_⟩
    have he₁p : e₁.comp Ppos = e₁ := by
      have hs1 := ((isStarProjection_intertwiner_iff e₁).mp (hL₁_min e₁ he₁).1.1).2
      have hsP := ((isStarProjection_intertwiner_iff Ppos).mp hPpos_proj).2
      simpa [Intertwiner.star_comp, hs1, hsP] using congrArg Intertwiner.star (hL₁_min e₁ he₁).2
    rw [← he₁p, ← (hL₂_min e₂ he₂).2, Intertwiner.comp_assoc, ← Intertwiner.comp_assoc Ppos,
      hPpos_neg, Intertwiner.zero_comp, Intertwiner.comp_zero]
  have hL_sum : L.sum = Intertwiner.id X := by
    dsimp only [L]; rw [List.sum_append, hL₁_sum, hL₂_sum, hP_sum]
  let k : ℕ := L.length
  choose S w hw_iso hw_proj using fun i : Fin k =>
    exists_subobject_of_isStarProjection (L.get i)
      (hL_min (L.get i) (List.get_mem L i)).1.1 (hL_min (L.get i) (List.get_mem L i)).1.2.1
  refine ⟨k, S, w, fun i => ?_, hw_iso, fun i j hij => ?_, ?_⟩
  · have hi := hL_min (L.get i) (List.get_mem L i)
    refine ⟨isIrreducible_of_splits_minimalProjection hi.1 (hw_iso i) (hw_proj i), ?_⟩
    obtain ⟨μ, hμ_ge, hμ_eq⟩ := LeftInverse.IsStandard.exists_proj_scalar_ge hpos hnorm hc_pos
      hR_sq hi.1.1 hi.1.2.1
    have hμ_pos : 0 < μ := lt_of_lt_of_le hc_pos hμ_ge
    let φi : LeftInverse (S i) := φ.restrictSubobject (w i) μ
    refine ⟨φi, φ.restrictSubobject_isPositive hpos (w i) hμ_pos.le,
      φ.restrictSubobject_isNormalized (w i) hμ_pos (hw_proj i ▸ hμ_eq),
      (s / μ) ^ 2, sq_pos_of_pos (div_pos hs_pos hμ_pos), ?_⟩
    have hmap_br : φi.map (S i) (S i) (braiding (S i) (S i)) =
        ((μ : ℂ)⁻¹) • ((w i).star.comp (R.comp (w i))) := by
      dsimp only [φi]
      rw [φ.restrictSubobject_map, φ.map_conj_braiding (w i)]
    have hew : (L.get i).comp (w i) = w i := by
      rw [← hw_proj i, Intertwiner.comp_assoc, hw_iso i, Intertwiner.comp_id]
    rw [hmap_br]
    rcases hi.2 with heig | heig
    · have hwR : (w i).star.comp (R.comp (w i)) = (s : ℂ) • Intertwiner.id (S i) := by
        nth_rw 2 [← hew]
        rw [← Intertwiner.comp_assoc R, heig, Intertwiner.smul_comp, hew, Intertwiner.comp_smul,
          hw_iso i]
      rw [hwR, smul_smul, Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.id_comp,
        smul_smul]; congr 1; push_cast; ring
    · have hwR : (w i).star.comp (R.comp (w i)) = (-(s : ℂ)) • Intertwiner.id (S i) := by
        nth_rw 2 [← hew]
        rw [← Intertwiner.comp_assoc R, heig, Intertwiner.smul_comp, hew, Intertwiner.comp_smul,
          hw_iso i]
      rw [hwR, smul_smul, Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.id_comp,
        smul_smul]; congr 1; push_cast; ring
  · have horth_ij : (L.get i).comp (L.get j) = 0 :=
      pairwise_proj_orth_get
        (fun p hp => ((isStarProjection_intertwiner_iff p).mp (hL_min p hp).1.1).2) hL_pw hij
    calc (w i).star.comp (w j)
        = ((w i).star.comp ((w i).comp (w i).star)).comp (((w j).comp (w j).star).comp (w j)) := by
            rw [← Intertwiner.comp_assoc (w i).star, hw_iso i, Intertwiner.id_comp,
              Intertwiner.comp_assoc (w j), hw_iso j, Intertwiner.comp_id]
      _ = (w i).star.comp (((L.get i).comp (L.get j)).comp (w j)) := by
            rw [hw_proj i, hw_proj j]; simp only [Intertwiner.comp_assoc]
      _ = 0 := by rw [horth_ij, Intertwiner.zero_comp, Intertwiner.comp_zero]
  · simp_rw [hw_proj]
    have hsum_fin : (∑ i : Fin k, L.get i) = L.sum := by
      rw [← List.sum_ofFn, List.ofFn_get]
    exact hsum_fin.trans hL_sum

/-- `CStarCategory.IsDirectSum` formulation of finite irreducible decomposition. -/
theorem exists_irreducible_isDirectSum_of_hasFiniteStatistics [Nontrivial H]
    {X : CovariantCocycle net} (hX : X.HasFiniteStatistics) :
    ∃ (k : ℕ) (S : Fin k → CovariantCocycle net)
      (ι : ∀ i : Fin (List.ofFn S).length,
        (covariantCocycleCStarCategory net).Hom ((List.ofFn S).get i) X),
      (∀ i, (S i).IsIrreducible ∧ (S i).HasFiniteStatistics) ∧
      (covariantCocycleCStarCategory net).IsDirectSum (List.ofFn S) X ι := by
  obtain ⟨k, S, w, hS, hw_iso, _, hw_sum⟩ :=
    exists_irreducible_decomposition_of_hasFiniteStatistics hX
  let e : Fin (List.ofFn S).length ≃ Fin k := finCongr (List.length_ofFn (f := S))
  let ι : ∀ i : Fin (List.ofFn S).length,
      (covariantCocycleCStarCategory net).Hom ((List.ofFn S).get i) X :=
    fun i => (w (e i)).comp (eqToHom (List.get_ofFn S i))
  refine ⟨k, S, ι, hS, ⟨fun i => ?_, ?_⟩⟩
  · change (ι i).star.comp (ι i) = Intertwiner.id ((List.ofFn S).get i)
    refine Intertwiner.ext_at CausalPoset.nonempty.some ?_
    have hi : ((w (e i)).comp (eqToHom (List.get_ofFn S i))).app CausalPoset.nonempty.some =
        (w (e i)).app CausalPoset.nonempty.some := by
      change (w (e i)).app CausalPoset.nonempty.some *
        (eqToHom (List.get_ofFn S i)).app CausalPoset.nonempty.some = _
      rw [eqToHom_app, mul_one]
    change star (((w (e i)).comp (eqToHom (List.get_ofFn S i))).app CausalPoset.nonempty.some) *
        ((w (e i)).comp (eqToHom (List.get_ofFn S i))).app CausalPoset.nonempty.some = 1
    rw [hi]
    exact congrArg (fun r => r.app CausalPoset.nonempty.some) (hw_iso (e i))
  · let o : K := CausalPoset.nonempty.some
    change (∑ i : Fin (List.ofFn S).length, (ι i).comp (ι i).star) = Intertwiner.id X
    refine Intertwiner.ext_at o ?_
    rw [Intertwiner.sum_app]
    have hterm : ∀ i : Fin (List.ofFn S).length,
        ((ι i).comp (ι i).star).app o = ((w (e i)).comp (w (e i)).star).app o :=
      fun i => by
        have hi : ((w (e i)).comp (eqToHom (List.get_ofFn S i))).app o = (w (e i)).app o := by
          change (w (e i)).app o * (eqToHom (List.get_ofFn S i)).app o = _
          rw [eqToHom_app, mul_one]
        change (((w (e i)).comp (eqToHom (List.get_ofFn S i))).app o) *
            star (((w (e i)).comp (eqToHom (List.get_ofFn S i))).app o) =
            (w (e i)).app o * star ((w (e i)).app o)
        rw [hi]
    simp_rw [hterm]
    rw [Equiv.sum_comp e fun j => ((w j).comp (w j).star).app o, ← Intertwiner.sum_app, hw_sum]

/-! ### Closure of `HasFiniteStatistics` under isomorphisms, tensors, direct sums, subobjects -/

/-- Transport of a left inverse along a unitary isomorphism `X ≅ Y`. -/
noncomputable def LeftInverse.congrUnitaryIso {X Y : CovariantCocycle net}
    (φ : LeftInverse X) (u : (covariantCocycleCStarCategory net).UnitaryIso X Y) :
    LeftInverse Y :=
  φ.restrictSubobject u.hom.star 1

theorem CovariantCocycle.HasFiniteStatistics.of_unitaryIso {X Y : CovariantCocycle net}
    (u : (covariantCocycleCStarCategory net).UnitaryIso X Y) (hX : X.HasFiniteStatistics) :
    Y.HasFiniteStatistics := by
  obtain ⟨φ, hpos, hnorm, c, hc_pos, hR_sq⟩ := hX
  let uh : Intertwiner X Y := u.hom
  have hu1 : uh.star.comp uh = Intertwiner.id X := u.starHom_comp_hom
  have hu2 : uh.comp uh.star = Intertwiner.id Y := u.hom_comp_starHom
  refine ⟨φ.congrUnitaryIso u, φ.restrictSubobject_isPositive hpos uh.star zero_le_one,
    φ.restrictSubobject_isNormalized uh.star zero_lt_one (by simpa [hu1] using hnorm),
    c, hc_pos, ?_⟩
  have hbr : (φ.congrUnitaryIso u).map Y Y (braiding Y Y) =
      uh.comp ((φ.map X X (braiding X X)).comp uh.star) := by
    dsimp only [LeftInverse.congrUnitaryIso]
    rw [φ.restrictSubobject_map, Complex.ofReal_one, inv_one, one_smul,
      φ.map_conj_braiding uh.star, Intertwiner.star_involutive]
  rw [hbr]
  calc (uh.comp ((φ.map X X (braiding X X)).comp uh.star)).comp
        (uh.comp ((φ.map X X (braiding X X)).comp uh.star))
      = uh.comp (((φ.map X X (braiding X X)).comp
          ((uh.star.comp uh).comp (φ.map X X (braiding X X)))).comp uh.star) := by
          simp only [Intertwiner.comp_assoc]
    _ = (c : ℂ) • Intertwiner.id Y := by
          rw [hu1, Intertwiner.id_comp, hR_sq, Intertwiner.smul_comp, Intertwiner.id_comp,
            Intertwiner.comp_smul, hu2]

/-- Composite left inverse `ψ₂ ∘ ψ₁` on `A ⊗ B`. -/
noncomputable def LeftInverse.tensor {A B : CovariantCocycle net}
    (ψ₁ : LeftInverse A) (ψ₂ : LeftInverse B) : LeftInverse (A.tensor B) where
  map Z Y :=
    { toFun := fun t =>
        ψ₂.map Z Y (ψ₁.map (B.tensor Z) (B.tensor Y)
          ((eqToHom (tensor_assoc A B Y)).comp (t.comp (eqToHom (tensor_assoc A B Z).symm))))
      map_add' := fun _ _ => by simp [Intertwiner.comp_add, Intertwiner.add_comp]
      map_smul' := fun _ _ => by simp }
  map_tensor_id {Z Y} W t := by
    have hinner : (eqToHom (tensor_assoc A B (Y.tensor W))).comp
        (((eqToHom (tensor_assoc (A.tensor B) Y W)).comp
            ((t.tensor (Intertwiner.id W)).comp
              (eqToHom (tensor_assoc (A.tensor B) Z W).symm))).comp
          (eqToHom (tensor_assoc A B (Z.tensor W)).symm)) =
        ((Intertwiner.id A).tensor (eqToHom (tensor_assoc B Y W))).comp
          (((eqToHom (tensor_assoc A (B.tensor Y) W)).comp
              ((((eqToHom (tensor_assoc A B Y)).comp
                  (t.comp (eqToHom (tensor_assoc A B Z).symm))).tensor (Intertwiner.id W)).comp
                (eqToHom (tensor_assoc A (B.tensor Z) W).symm))).comp
            ((Intertwiner.id A).tensor (eqToHom (tensor_assoc B Z W).symm))) :=
      Intertwiner.ext_at CausalPoset.nonempty.some (by simp)
    dsimp; rw [hinner, ψ₁.map_bimodule, ψ₁.map_tensor_id, ψ₂.map_tensor_id]
  map_bimodule {Z Y Z' Y'} s t r := by
    have hinner : (eqToHom (tensor_assoc A B Y')).comp
        ((((Intertwiner.id (A.tensor B)).tensor s).comp
            (t.comp ((Intertwiner.id (A.tensor B)).tensor r))).comp
          (eqToHom (tensor_assoc A B Z').symm)) =
        ((Intertwiner.id A).tensor ((Intertwiner.id B).tensor s)).comp
          (((eqToHom (tensor_assoc A B Y)).comp (t.comp (eqToHom (tensor_assoc A B Z).symm))).comp
            ((Intertwiner.id A).tensor ((Intertwiner.id B).tensor r))) := by
      let o : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at o ?_
      simp [rhoAt_tensor_eq A B le_rfl (s.mem_alg o), rhoAt_tensor_eq A B le_rfl (r.mem_alg o)]
    dsimp; rw [hinner, ψ₁.map_bimodule, ψ₂.map_bimodule]

theorem LeftInverse.tensor_isPositive {A B : CovariantCocycle net}
    {ψ₁ : LeftInverse A} {ψ₂ : LeftInverse B} (h₁ : ψ₁.IsPositive) (h₂ : ψ₂.IsPositive) :
    (ψ₁.tensor ψ₂).IsPositive := fun Y t ht => by
  have hconj : ((eqToHom (tensor_assoc A B Y)).comp
      (t.comp (eqToHom (tensor_assoc A B Y).symm))).IsPositive := by
    rw [Intertwiner.isPositive_iff_forall_app_nonneg] at ht ⊢
    exact fun o => by simpa using ht o
  exact h₂ Y (h₁ (B.tensor Y) hconj)

theorem LeftInverse.tensor_isNormalized {A B : CovariantCocycle net}
    {ψ₁ : LeftInverse A} {ψ₂ : LeftInverse B} (h₁ : ψ₁.IsNormalized) (h₂ : ψ₂.IsNormalized) :
    (ψ₁.tensor ψ₂).IsNormalized := by
  change ψ₂.map _ _ (ψ₁.map _ _ _) = _
  have hid : (eqToHom (tensor_assoc A B (unitCocycle net))).comp
      ((Intertwiner.id ((A.tensor B).tensor (unitCocycle net))).comp
        (eqToHom (tensor_assoc A B (unitCocycle net)).symm)) =
      Intertwiner.id (A.tensor (B.tensor (unitCocycle net))) :=
    Intertwiner.ext_at CausalPoset.nonempty.some (by simp)
  rw [hid, h₁.map_id, h₂]

/-- Product identity `(ψ₁ ⊗ ψ₂)(ε(A ⊗ B, A ⊗ B)) = ψ₁(ε(A, A)) ⊗ ψ₂(ε(B, B))`. -/
theorem LeftInverse.tensor_map_braiding {A B : CovariantCocycle net}
    (ψ₁ : LeftInverse A) (ψ₂ : LeftInverse B) :
    (ψ₁.tensor ψ₂).map (A.tensor B) (A.tensor B) (braiding (A.tensor B) (A.tensor B)) =
      (ψ₁.map A A (braiding A A)).tensor (ψ₂.map B B (braiding B B)) := by
  let F_left : Intertwiner (A.tensor (B.tensor B)) (B.tensor (A.tensor B)) :=
    (eqToHom (tensor_assoc B A B)).comp
      (((braiding A B).tensor (Intertwiner.id B)).comp (eqToHom (tensor_assoc A B B).symm))
  let F_right : Intertwiner (B.tensor (A.tensor B)) (A.tensor (B.tensor B)) :=
    (eqToHom (tensor_assoc A B B)).comp
      (((braiding B A).tensor (Intertwiner.id B)).comp (eqToHom (tensor_assoc B A B).symm))
  let F_BB : Intertwiner (A.tensor (B.tensor B)) (A.tensor (B.tensor B)) :=
    (Intertwiner.id A).tensor (braiding B B)
  let M_AA : Intertwiner (A.tensor (A.tensor (B.tensor B))) (A.tensor (A.tensor (B.tensor B))) :=
    (eqToHom (tensor_assoc A A (B.tensor B))).comp
      (((braiding A A).tensor (Intertwiner.id (B.tensor B))).comp
        (eqToHom (tensor_assoc A A (B.tensor B)).symm))
  have hstep1 : (eqToHom (tensor_assoc A B (A.tensor B))).comp
      ((braiding (A.tensor B) (A.tensor B)).comp (eqToHom (tensor_assoc A B (A.tensor B)).symm)) =
      ((Intertwiner.id A).tensor F_left).comp
        (M_AA.comp ((Intertwiner.id A).tensor (F_BB.comp F_right))) := by
    let o : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at o ?_
    have hr := braidOp_tensor_left' A B (A.tensor B) o
    have hfA' := braidOp_tensor_right' A A B o
    have hfB' := braidOp_tensor_right' B A B o
    dsimp only [F_left, F_right, F_BB, M_AA]
    simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
      CovariantCocycle.rhoAt_one, eqToHom_app, braiding_app, one_mul, mul_one, A.rhoAt_mul]
    rw [hr, hfA', hfB', A.rhoAt_mul]; simp only [mul_assoc]
  let RA : Intertwiner A A := ψ₁.map A A (braiding A A)
  let RA_ext : Intertwiner (A.tensor (B.tensor B)) (A.tensor (B.tensor B)) :=
    RA.tensor (Intertwiner.id (B.tensor B))
  let M_BB : Intertwiner (B.tensor (B.tensor A)) (B.tensor (B.tensor A)) :=
    (eqToHom (tensor_assoc B B A)).comp
      (((braiding B B).tensor (Intertwiner.id A)).comp (eqToHom (tensor_assoc B B A).symm))
  have hstep2 : F_left.comp (RA_ext.comp (F_BB.comp F_right)) =
      ((Intertwiner.id B).tensor ((RA.tensor (Intertwiner.id B)).comp (braiding B A))).comp
        (M_BB.comp ((Intertwiner.id B).tensor (braiding A B))) := by
    let o : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at o ?_
    have hnatRA : braidOp A B o * RA.app o = B.rhoAt o o (RA.app o) * braidOp A B o := by
      simpa [Intertwiner.tensor_app] using
        (congrArg (fun f => f.app o) (braiding_naturality RA (Intertwiner.id B))).symm
    have hfBA := braidOp_tensor_right' B A B o
    have hfBB := braidOp_tensor_right' B B A o
    have hnatAB : braidOp A B o * braidOp B (A.tensor B) o =
        braidOp B (B.tensor A) o * B.rhoAt o o (braidOp A B o) := by
      simpa [Intertwiner.tensor_app] using
        congrArg (fun f => f.app o) (braiding_naturality (Intertwiner.id B) (braiding A B))
    dsimp only [F_left, F_right, F_BB, RA_ext, M_BB]
    simp only [Intertwiner.comp_app, Intertwiner.tensor_app, Intertwiner.id_app,
      CovariantCocycle.rhoAt_one, eqToHom_app, braiding_app, one_mul, mul_one, B.rhoAt_mul]
    calc braidOp A B o * (RA.app o * (A.rhoAt o o (braidOp B B o) * braidOp B A o))
        = (braidOp A B o * RA.app o) * braidOp B (A.tensor B) o := by
            rw [← hfBA]; simp only [mul_assoc]
      _ = B.rhoAt o o (RA.app o) * (braidOp A B o * braidOp B (A.tensor B) o) := by
            rw [hnatRA, mul_assoc]
      _ = _ := by rw [hnatAB, hfBB]; simp only [mul_assoc]
  change ψ₂.map _ _ (ψ₁.map _ _ _) = _
  rw [hstep1, ψ₁.map_bimodule, ψ₁.map_tensor_id, hstep2, ψ₂.map_bimodule, ψ₂.map_tensor_id]
  let RB : Intertwiner B B := ψ₂.map B B (braiding B B)
  calc ((RA.tensor (Intertwiner.id B)).comp (braiding B A)).comp
        ((RB.tensor (Intertwiner.id A)).comp (braiding A B))
      = (RA.tensor (Intertwiner.id B)).comp
          (((braiding B A).comp (RB.tensor (Intertwiner.id A))).comp (braiding A B)) := by
          simp only [Intertwiner.comp_assoc]
    _ = (RA.tensor (Intertwiner.id B)).comp
          (((Intertwiner.id A).tensor RB).comp ((braiding B A).comp (braiding A B))) := by
          rw [← braiding_naturality RB (Intertwiner.id A), Intertwiner.comp_assoc]
    _ = RA.tensor RB := by
          rw [braiding_symmetry, Intertwiner.comp_id, ← Intertwiner.tensor_comp,
            Intertwiner.comp_id, Intertwiner.id_comp]

theorem CovariantCocycle.HasFiniteStatistics.tensor {A B : CovariantCocycle net}
    (hA : A.HasFiniteStatistics) (hB : B.HasFiniteStatistics) :
    (A.tensor B).HasFiniteStatistics := by
  obtain ⟨ψ₁, hp₁, hn₁, c₁, hc₁, hsq₁⟩ := hA
  obtain ⟨ψ₂, hp₂, hn₂, c₂, hc₂, hsq₂⟩ := hB
  refine ⟨ψ₁.tensor ψ₂, LeftInverse.tensor_isPositive hp₁ hp₂,
    LeftInverse.tensor_isNormalized hn₁ hn₂, c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
  rw [LeftInverse.tensor_map_braiding, ← Intertwiner.tensor_comp, hsq₁, hsq₂,
    Intertwiner.tensor_smul_left, Intertwiner.tensor_smul_right, Intertwiner.tensor_id,
    smul_smul, Complex.ofReal_mul]

/-- Linear combination of two left inverses on `Z`. -/
noncomputable def LeftInverse.linearComb {Z : CovariantCocycle net}
    (a : ℂ) (ψ₁ : LeftInverse Z) (b : ℂ) (ψ₂ : LeftInverse Z) : LeftInverse Z where
  map W Y := a • ψ₁.map W Y + b • ψ₂.map W Y
  map_tensor_id W t := by simp [ψ₁.map_tensor_id, ψ₂.map_tensor_id, Intertwiner.tensor_add_left]
  map_bimodule s t r := by simp [ψ₁.map_bimodule, ψ₂.map_bimodule]

theorem CovariantCocycle.HasFiniteStatistics.of_binaryDirectSum {X Y Z : CovariantCocycle net}
    {w : Intertwiner X Z} {v : Intertwiner Y Z}
    (hw : w.star.comp w = Intertwiner.id X) (hv : v.star.comp v = Intertwiner.id Y)
    (hsum : w.comp w.star + v.comp v.star = Intertwiner.id Z)
    (hX : X.HasFiniteStatistics) (hY : Y.HasFiniteStatistics) :
    Z.HasFiniteStatistics := by
  obtain ⟨φX, hpX, hnX, c₁, hc₁, hsqX⟩ := hX
  obtain ⟨φY, hpY, hnY, c₂, hc₂, hsqY⟩ := hY
  have hwv : w.star.comp v = 0 := by
    have h1 := congrArg (fun t => w.star.comp t) hsum
    rw [Intertwiner.comp_add, Intertwiner.comp_id, ← Intertwiner.comp_assoc, hw,
      Intertwiner.id_comp] at h1
    have h2 : w.star.comp (v.comp v.star) = 0 := add_eq_left.mp h1
    have h3 : (v.star.comp w).star.comp (v.star.comp w) = 0 := by
      rw [Intertwiner.star_comp, Intertwiner.star_involutive, Intertwiner.comp_assoc,
        ← Intertwiner.comp_assoc v v.star w, ← Intertwiner.comp_assoc w.star (v.comp v.star) w,
        h2, Intertwiner.zero_comp]
    have hvw : v.star.comp w = 0 := ((covariantCocycleCStarCategory net).star_comp_self_eq_zero_iff
      (x := X) (y := Y)).mp h3
    simpa only [Intertwiner.star_comp, Intertwiner.star_involutive, Intertwiner.star_zero] using
      congrArg Intertwiner.star hvw
  have hvw : v.star.comp w = 0 := by
    simpa only [Intertwiner.star_comp, Intertwiner.star_involutive, Intertwiner.star_zero] using
      congrArg Intertwiner.star hwv
  let s₁ := Real.sqrt c₁; let s₂ := Real.sqrt c₂
  have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr hc₁
  have hs₂ : 0 < s₂ := Real.sqrt_pos.mpr hc₂
  have hden : 0 < s₁ + s₂ := add_pos hs₁ hs₂
  let l₁ : ℝ := s₂ / (s₁ + s₂); let l₂ : ℝ := s₁ / (s₁ + s₂)
  let ψ₁ := φX.restrictSubobject w.star 1; let ψ₂ := φY.restrictSubobject v.star 1
  let ψ := LeftInverse.linearComb (l₁ : ℂ) ψ₁ (l₂ : ℂ) ψ₂
  have hψ_pos : ψ.IsPositive := fun W t ht =>
    Intertwiner.IsPositive.add
      (Intertwiner.IsPositive.smul_of_nonneg (div_nonneg hs₂.le hden.le)
        (φX.restrictSubobject_isPositive hpX w.star zero_le_one W ht))
      (Intertwiner.IsPositive.smul_of_nonneg (div_nonneg hs₁.le hden.le)
        (φY.restrictSubobject_isPositive hpY v.star zero_le_one W ht))
  have hψ_norm : ψ.IsNormalized := by
    have hn1 : ψ₁.IsNormalized := φX.restrictSubobject_isNormalized w.star zero_lt_one
      (by simpa [hw] using hnX)
    have hn2 : ψ₂.IsNormalized := φY.restrictSubobject_isNormalized v.star zero_lt_one
      (by simpa [hv] using hnY)
    change (l₁ : ℂ) • ψ₁.map _ _ _ + (l₂ : ℂ) • ψ₂.map _ _ _ = _
    rw [hn1, hn2, ← add_smul]
    have hl_sum : (l₁ : ℂ) + (l₂ : ℂ) = 1 := by
      dsimp [l₁, l₂]
      rw [← Complex.ofReal_add, ← add_div, add_comm s₂ s₁, div_self hden.ne',
        Complex.ofReal_one]
    rw [hl_sum, one_smul]
  refine ⟨ψ, hψ_pos, hψ_norm, c₁ * c₂ / (s₁ + s₂) ^ 2,
    div_pos (mul_pos hc₁ hc₂) (sq_pos_of_pos hden), ?_⟩
  let RX := φX.map X X (braiding X X); let RY := φY.map Y Y (braiding Y Y)
  have hbr : ψ.map Z Z (braiding Z Z) =
      (l₁ : ℂ) • w.comp (RX.comp w.star) + (l₂ : ℂ) • v.comp (RY.comp v.star) := by
    change (l₁ : ℂ) • ψ₁.map Z Z (braiding Z Z) + (l₂ : ℂ) • ψ₂.map Z Z (braiding Z Z) = _
    have h1 : ψ₁.map Z Z (braiding Z Z) = w.comp (RX.comp w.star) := by
      dsimp only [ψ₁]
      rw [φX.restrictSubobject_map, Complex.ofReal_one, inv_one, one_smul,
        φX.map_conj_braiding w.star, Intertwiner.star_involutive]
    have h2 : ψ₂.map Z Z (braiding Z Z) = v.comp (RY.comp v.star) := by
      dsimp only [ψ₂]
      rw [φY.restrictSubobject_map, Complex.ofReal_one, inv_one, one_smul,
        φY.map_conj_braiding v.star, Intertwiner.star_involutive]
    rw [h1, h2]
  have hXX : (w.comp (RX.comp w.star)).comp (w.comp (RX.comp w.star)) =
      (c₁ : ℂ) • w.comp w.star := by
    calc (w.comp (RX.comp w.star)).comp (w.comp (RX.comp w.star))
        = w.comp ((RX.comp ((w.star.comp w).comp RX)).comp w.star) := by
            simp only [Intertwiner.comp_assoc]
      _ = (c₁ : ℂ) • w.comp w.star := by
            rw [hw, Intertwiner.id_comp, hsqX, Intertwiner.smul_comp, Intertwiner.id_comp,
              Intertwiner.comp_smul]
  have hYY : (v.comp (RY.comp v.star)).comp (v.comp (RY.comp v.star)) =
      (c₂ : ℂ) • v.comp v.star := by
    calc (v.comp (RY.comp v.star)).comp (v.comp (RY.comp v.star))
        = v.comp ((RY.comp ((v.star.comp v).comp RY)).comp v.star) := by
            simp only [Intertwiner.comp_assoc]
      _ = (c₂ : ℂ) • v.comp v.star := by
            rw [hv, Intertwiner.id_comp, hsqY, Intertwiner.smul_comp, Intertwiner.id_comp,
              Intertwiner.comp_smul]
  have hXY : (w.comp (RX.comp w.star)).comp (v.comp (RY.comp v.star)) = 0 := by
    rw [Intertwiner.comp_assoc, Intertwiner.comp_assoc RX, ← Intertwiner.comp_assoc w.star v,
      hwv, Intertwiner.zero_comp, Intertwiner.comp_zero, Intertwiner.comp_zero]
  have hYX : (v.comp (RY.comp v.star)).comp (w.comp (RX.comp w.star)) = 0 := by
    rw [Intertwiner.comp_assoc, Intertwiner.comp_assoc RY, ← Intertwiner.comp_assoc v.star w,
      hvw, Intertwiner.zero_comp, Intertwiner.comp_zero, Intertwiner.comp_zero]
  rw [hbr, Intertwiner.add_comp, Intertwiner.comp_add, Intertwiner.comp_add]
  simp only [Intertwiner.smul_comp, Intertwiner.comp_smul, hXX, hYY, hXY, hYX, smul_zero,
    add_zero, zero_add, smul_smul]
  have hc₁_eq : (l₁ : ℂ) * ((l₁ : ℂ) * (c₁ : ℂ)) = ((c₁ * c₂ / (s₁ + s₂) ^ 2 : ℝ) : ℂ) := by
    dsimp [l₁]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; field_simp
    have hsq2 : s₂ ^ 2 = c₂ := by dsimp [s₂]; exact Real.sq_sqrt hc₂.le
    nlinarith [hsq2]
  have hc₂_eq : (l₂ : ℂ) * ((l₂ : ℂ) * (c₂ : ℂ)) = ((c₁ * c₂ / (s₁ + s₂) ^ 2 : ℝ) : ℂ) := by
    dsimp [l₂]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; field_simp
    have hsq1 : s₁ ^ 2 = c₁ := by dsimp [s₁]; exact Real.sq_sqrt hc₁.le
    nlinarith [hsq1]
  rw [hc₁_eq, hc₂_eq, ← smul_add, hsum]

theorem hasFiniteStatistics_of_finiteDirectSum [Nontrivial H] :
    ∀ (k : ℕ) {S : Fin k → CovariantCocycle net} {Z : CovariantCocycle net}
      {w : ∀ i, Intertwiner (S i) Z},
      (∀ i, (S i).HasFiniteStatistics) →
      (∀ i, (w i).star.comp (w i) = Intertwiner.id (S i)) →
      (∀ i j, i ≠ j → (w i).star.comp (w j) = 0) →
      (∑ i, (w i).comp (w i).star) = Intertwiner.id Z →
      Z.HasFiniteStatistics
  | 0, _, Z, _, _, _, _, hsum => absurd hsum.symm (Intertwiner.id_ne_zero Z)
  | 1, S, Z, w, hS, hw_iso, _, hsum => by
    rw [Fin.sum_univ_one] at hsum; exact (hS 0).of_unitaryIso ⟨w 0, hw_iso 0, hsum⟩
  | k + 2, S, Z, w, hS, hw_iso, horth, hsum => by
    let P_tail : Intertwiner Z Z := ∑ i : Fin (k + 1), (w i.succ).comp (w i.succ).star
    have hsum_split : (w 0).comp (w 0).star + P_tail = Intertwiner.id Z := by
      rw [← hsum, Fin.sum_univ_succ]
    have hP_proj : (covariantCocycleCStarCategory net).IsStarProjection P_tail := by
      rw [isStarProjection_intertwiner_iff]
      refine ⟨?_, ?_⟩
      · dsimp only [P_tail]; rw [Intertwiner.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Intertwiner.comp_sum, Finset.sum_eq_single i]
        · rw [Intertwiner.comp_assoc, ← Intertwiner.comp_assoc (w i.succ).star, hw_iso i.succ,
            Intertwiner.id_comp]
        · intro j _ hji
          rw [Intertwiner.comp_assoc, ← Intertwiner.comp_assoc (w i.succ).star,
            horth i.succ j.succ ((Fin.succ_injective _).ne hji.symm), Intertwiner.zero_comp,
            Intertwiner.comp_zero]
        · exact fun hi => absurd (Finset.mem_univ i) hi
      · dsimp only [P_tail]; rw [Intertwiner.star_sum]
        exact Finset.sum_congr rfl fun i _ => by simp
    have hP_ne : P_tail ≠ 0 := by
      intro h0
      have h1 : (w (Fin.succ 0)).star.comp P_tail = 0 := by rw [h0, Intertwiner.comp_zero]
      dsimp only [P_tail] at h1
      rw [Intertwiner.comp_sum, Finset.sum_eq_single 0] at h1
      · rw [← Intertwiner.comp_assoc, hw_iso (Fin.succ 0), Intertwiner.id_comp] at h1
        have h2 : Intertwiner.id (S (Fin.succ 0)) = 0 := by
          rw [← hw_iso (Fin.succ 0), h1, Intertwiner.zero_comp]
        exact Intertwiner.id_ne_zero _ h2
      · intro j _ hj0
        rw [← Intertwiner.comp_assoc,
          horth (Fin.succ 0) j.succ ((Fin.succ_injective _).ne hj0.symm), Intertwiner.zero_comp]
      · exact fun h => absurd (Finset.mem_univ 0) h
    obtain ⟨W, u, hu_iso, hu_proj⟩ := exists_subobject_of_isStarProjection P_tail hP_proj hP_ne
    let w' : ∀ i : Fin (k + 1), Intertwiner (S i.succ) W := fun i => u.star.comp (w i.succ)
    have hPw : ∀ i : Fin (k + 1), P_tail.comp (w i.succ) = w i.succ := fun i => by
      have h0w : ((w 0).comp (w 0).star).comp (w i.succ) = 0 := by
        rw [Intertwiner.comp_assoc, horth 0 i.succ (Fin.succ_ne_zero i).symm, Intertwiner.comp_zero]
      have h1 := congrArg (fun t => t.comp (w i.succ)) hsum_split
      rwa [Intertwiner.add_comp, h0w, zero_add, Intertwiner.id_comp] at h1
    have hw'_iso : ∀ i : Fin (k + 1), (w' i).star.comp (w' i) = Intertwiner.id (S i.succ) :=
      fun i => by
        dsimp only [w']
        rw [Intertwiner.star_comp, Intertwiner.star_involutive, Intertwiner.comp_assoc,
          ← Intertwiner.comp_assoc u u.star, hu_proj, hPw i, hw_iso i.succ]
    have hw'_orth : ∀ i j : Fin (k + 1), i ≠ j → (w' i).star.comp (w' j) = 0 := fun i j hij => by
      dsimp only [w']
      rw [Intertwiner.star_comp, Intertwiner.star_involutive, Intertwiner.comp_assoc,
        ← Intertwiner.comp_assoc u u.star, hu_proj, hPw j,
        horth i.succ j.succ ((Fin.succ_injective _).ne hij)]
    have hw'_sum : (∑ i : Fin (k + 1), (w' i).comp (w' i).star) = Intertwiner.id W := by
      have hterm : ∀ i : Fin (k + 1), (w' i).comp (w' i).star =
          u.star.comp (((w i.succ).comp (w i.succ).star).comp u) := fun i => by
        dsimp only [w']; simp [Intertwiner.comp_assoc]
      simp_rw [hterm]
      rw [← Intertwiner.comp_sum Finset.univ, ← Intertwiner.sum_comp Finset.univ]
      change u.star.comp (P_tail.comp u) = Intertwiner.id W
      rw [← hu_proj, Intertwiner.comp_assoc, hu_iso, Intertwiner.comp_id, hu_iso]
    have hW_fin : W.HasFiniteStatistics :=
      hasFiniteStatistics_of_finiteDirectSum (k + 1) (fun i => hS i.succ) hw'_iso hw'_orth hw'_sum
    exact CovariantCocycle.HasFiniteStatistics.of_binaryDirectSum (hw_iso 0) hu_iso
      (by rw [hu_proj, hsum_split]) (hS 0) hW_fin

/-- Schur's lemma: any nonzero intertwiner between irreducible covariant 1-cocycles yields a
unitary isomorphism. -/
theorem nonempty_unitaryIso_of_isIrreducible [Nontrivial H] {X Y : CovariantCocycle net}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) {f : Intertwiner X Y} (hf : f ≠ 0) :
    Nonempty ((covariantCocycleCStarCategory net).UnitaryIso X Y) := by
  obtain ⟨z, hz⟩ := hX (f.star.comp f)
  have hz_pos : (z • Intertwiner.id X).IsPositive := hz ▸ Intertwiner.isPositive_star_comp_self f
  have hz_sa : Star.star z = z := Intertwiner.smul_id_injective X (by
    simpa [Intertwiner.star_smul] using hz_pos.star_eq)
  let r : ℝ := z.re
  have hz_eq : z = (r : ℂ) := Complex.ext rfl (by
    have him := congrArg Complex.im hz_sa
    simp only [Complex.star_def, Complex.conj_im] at him; dsimp [r]; linarith)
  rw [hz_eq] at hz hz_pos
  have hr_nonneg : 0 ≤ r := (Intertwiner.ofReal_smul_id_isPositive_iff X r).mp hz_pos
  have hr_ne : r ≠ 0 := fun hr0 => hf
    (((covariantCocycleCStarCategory net).star_comp_self_eq_zero_iff (x := X) (y := Y)).mp
      (by change f.star.comp f = 0; rw [hz, hr0, Complex.ofReal_zero, zero_smul]))
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg hr_ne.symm
  let u : Intertwiner X Y := ((Real.sqrt r : ℂ)⁻¹) • f
  have hu1 : u.star.comp u = Intertwiner.id X := by
    dsimp only [u]
    rw [Intertwiner.star_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      Intertwiner.smul_comp, Intertwiner.comp_smul, hz, smul_smul, smul_smul]
    have hmul : (Real.sqrt r : ℂ)⁻¹ * ((Real.sqrt r : ℂ)⁻¹ * (r : ℂ)) = 1 := by
      rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr_pos.le,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_ne)]
    rw [mul_assoc, hmul, one_smul]
  obtain ⟨w, hw⟩ := hY (u.comp u.star)
  have huu_idem : (u.comp u.star).comp (u.comp u.star) = u.comp u.star := by
    calc (u.comp u.star).comp (u.comp u.star)
        = u.comp ((u.star.comp u).comp u.star) := by simp only [Intertwiner.comp_assoc]
      _ = u.comp u.star := by rw [hu1, Intertwiner.id_comp]
  have hw_sq : w * w = w := Intertwiner.smul_id_injective Y (by
    have h1 := huu_idem; rw [hw] at h1
    rwa [Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.id_comp, smul_smul] at h1)
  have hw_ne : w ≠ 0 := fun hw0 => by
    have hu0 : u = 0 := ((covariantCocycleCStarCategory net).comp_star_self_eq_zero_iff
      (x := X) (y := Y)).mp (by change u.comp u.star = 0; rw [hw, hw0, zero_smul])
    have hu1' : Intertwiner.id X = 0 := by rw [← hu1, hu0, Intertwiner.comp_zero]
    exact Intertwiner.id_ne_zero X hu1'
  have hw1 : w = 1 := mul_left_cancel₀ hw_ne (hw_sq.trans (mul_one w).symm)
  exact ⟨⟨u, hu1, by change u.comp u.star = Intertwiner.id Y; rw [hw, hw1, one_smul]⟩⟩

/-- **Subobject closure (`Prop. main.tex:2187–2193`)**: if `X` has finite statistics and
`w ∈ (Y, X)` is an isometry (`w^* w = 1_Y`), then `Y` has finite statistics. -/
theorem CovariantCocycle.HasFiniteStatistics.of_isometry [Nontrivial H]
    {X Y : CovariantCocycle net} {w : Intertwiner Y X} (hw : w.star.comp w = Intertwiner.id Y)
    (hX : X.HasFiniteStatistics) : Y.HasFiniteStatistics := by
  obtain ⟨k, S, wX, hS, _, _, hwX_sum⟩ := exists_irreducible_decomposition_of_hasFiniteStatistics hX
  obtain ⟨φ, hpos, hnorm, c, hc_pos, hR_sq⟩ := hX
  have hboundY : ∀ (m : ℕ) (f : Fin m → Intertwiner Y Y),
      (∀ i, (covariantCocycleCStarCategory net).IsStarProjection (f i)) →
      (∀ i, f i ≠ 0) → (∀ i j, i ≠ j → (f i).comp (f j) = 0) → m ≤ Nat.floor (1 / c) := by
    intro m f hfp hfn hfo
    let g : Fin m → Intertwiner X X := fun i => w.comp ((f i).comp w.star)
    have hgp : ∀ i, (covariantCocycleCStarCategory net).IsStarProjection (g i) := fun i => by
      rcases (isStarProjection_intertwiner_iff (f i)).mp (hfp i) with ⟨hi_idem, hi_star⟩
      rw [isStarProjection_intertwiner_iff]
      refine ⟨?_, by dsimp only [g]; simp [hi_star, Intertwiner.comp_assoc]⟩
      dsimp only [g]
      calc (w.comp ((f i).comp w.star)).comp (w.comp ((f i).comp w.star))
          = w.comp (((f i).comp ((w.star.comp w).comp (f i))).comp w.star) := by
              simp only [Intertwiner.comp_assoc]
        _ = w.comp ((f i).comp w.star) := by
              rw [hw, Intertwiner.id_comp, hi_idem]
    have hgn : ∀ i, g i ≠ 0 := fun i hg0 => hfn i (by
      have hback : w.star.comp ((g i).comp w) = f i := by
        dsimp only [g]
        calc w.star.comp ((w.comp ((f i).comp w.star)).comp w)
            = (w.star.comp w).comp ((f i).comp (w.star.comp w)) := by
                simp only [Intertwiner.comp_assoc]
          _ = f i := by rw [hw, Intertwiner.id_comp, Intertwiner.comp_id]
      rw [← hback, hg0, Intertwiner.zero_comp, Intertwiner.comp_zero])
    have hgo : ∀ i j, i ≠ j → (g i).comp (g j) = 0 := fun i j hij => by
      dsimp only [g]
      calc (w.comp ((f i).comp w.star)).comp (w.comp ((f j).comp w.star))
          = w.comp (((f i).comp ((w.star.comp w).comp (f j))).comp w.star) := by
              simp only [Intertwiner.comp_assoc]
        _ = 0 := by rw [hw, Intertwiner.id_comp, hfo i j hij, Intertwiner.zero_comp,
            Intertwiner.comp_zero]
    exact (LeftInverse.IsStandard.card_orthogonal_projections_le hpos hnorm hc_pos hR_sq g hgp
      hgn hgo).2
  have hidY : (covariantCocycleCStarCategory net).IsStarProjection (Intertwiner.id Y) :=
    (isStarProjection_intertwiner_iff _).mpr ⟨Intertwiner.id_comp _, Intertwiner.star_id Y⟩
  obtain ⟨LY, hLY_min, hLY_pw, hLY_sum⟩ := refine_projection_any hboundY (Intertwiner.id Y) hidY
  let m : ℕ := LY.length
  choose T u hu_iso hu_proj using fun j : Fin m =>
    exists_subobject_of_isStarProjection (LY.get j)
      (hLY_min (LY.get j) (List.get_mem LY j)).1.1 (hLY_min (LY.get j) (List.get_mem LY j)).1.2.1
  have hT_fin : ∀ j : Fin m, (T j).HasFiniteStatistics := fun j => by
    have hTj_irr : (T j).IsIrreducible :=
      isIrreducible_of_splits_minimalProjection
        (hLY_min (LY.get j) (List.get_mem LY j)).1 (hu_iso j) (hu_proj j)
    have hex : ∃ i : Fin k, (wX i).star.comp (w.comp (u j)) ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum0 : (∑ i : Fin k, ((wX i).star.comp (w.comp (u j))).star.comp
          ((wX i).star.comp (w.comp (u j)))) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hall i]
      have hsum1 : (∑ i : Fin k, ((wX i).star.comp (w.comp (u j))).star.comp
          ((wX i).star.comp (w.comp (u j)))) = Intertwiner.id (T j) := by
        have hterm : ∀ i : Fin k, ((wX i).star.comp (w.comp (u j))).star.comp
            ((wX i).star.comp (w.comp (u j))) =
            (u j).star.comp (w.star.comp (((wX i).comp (wX i).star).comp (w.comp (u j)))) :=
          fun i => by simp [Intertwiner.comp_assoc]
        simp_rw [hterm]
        rw [← Intertwiner.comp_sum Finset.univ, ← Intertwiner.comp_sum Finset.univ,
          ← Intertwiner.sum_comp Finset.univ, hwX_sum, Intertwiner.id_comp,
          ← Intertwiner.comp_assoc w.star w, hw, Intertwiner.id_comp, hu_iso j]
      exact Intertwiner.id_ne_zero (T j) (hsum1.symm.trans hsum0)
    obtain ⟨i, hi_ne⟩ := hex
    obtain ⟨iso⟩ := nonempty_unitaryIso_of_isIrreducible hTj_irr (hS i).1 hi_ne
    exact (hS i).2.of_unitaryIso iso.symm
  have hu_orth : ∀ i j : Fin m, i ≠ j → (u i).star.comp (u j) = 0 := fun i j hij => by
    have horth_ij : (LY.get i).comp (LY.get j) = 0 :=
      pairwise_proj_orth_get
        (fun p hp => ((isStarProjection_intertwiner_iff p).mp (hLY_min p hp).1.1).2) hLY_pw hij
    calc (u i).star.comp (u j)
        = ((u i).star.comp ((u i).comp (u i).star)).comp (((u j).comp (u j).star).comp (u j)) := by
            rw [← Intertwiner.comp_assoc (u i).star, hu_iso i, Intertwiner.id_comp,
              Intertwiner.comp_assoc (u j), hu_iso j, Intertwiner.comp_id]
      _ = (u i).star.comp (((LY.get i).comp (LY.get j)).comp (u j)) := by
            rw [hu_proj i, hu_proj j]; simp only [Intertwiner.comp_assoc]
      _ = 0 := by rw [horth_ij, Intertwiner.zero_comp, Intertwiner.comp_zero]
  have hu_sum : (∑ j : Fin m, (u j).comp (u j).star) = Intertwiner.id Y := by
    simp_rw [hu_proj]
    have h1 : (∑ j : Fin m, LY.get j) = LY.sum := by
      rw [← List.sum_ofFn, List.ofFn_get]
    exact h1.trans hLY_sum
  exact hasFiniteStatistics_of_finiteDirectSum m hT_fin hu_iso hu_orth hu_sum

end DecompositionAndClosure

end Papers.arxiv_2306_08449
