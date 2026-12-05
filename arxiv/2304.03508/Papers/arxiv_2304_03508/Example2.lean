module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03508.Morphisms

/-!
# Interval Inclusion Counterexample

Formalization of Example 3.3 of JuAe Song, *$\boldsymbol{T}$-algebra homomorphisms
between rational function semifields of tropical curves* (`arXiv:2304.03508`):

The natural inclusion $\iota : [0, 1] \hookrightarrow [0, 2]$ is a nonsurjective morphism of
tropical curves whose pullback $\iota^* : \mathrm{Rat}([0, 2]) \to \mathrm{Rat}([0, 1])$
is a surjective $\boldsymbol{T}$-algebra homomorphism that is not injective. This shows that the
converse of Proposition 3.1 does not hold without restricting to surjective
morphisms.

## Main declarations

- `intervalCurve`, `intervalInclusion`
- `not_surjective_intervalInclusion`
- `surjective_pullback_intervalInclusion`
- `not_injective_pullback_intervalInclusion`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`): `\label{ex2}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MetricGraph TropicalCurve

/-- The closed interval $[0, L]$ ($L > 0$) realized as a compact tropical curve with two vertices
and one bounded edge of length $L$. -/
noncomputable abbrev intervalCurve (L : ℝ) (hL : 0 < L) : TropicalCurve.{0} where
  V := Bool
  BEdge := Unit
  Ray := Empty
  graph := segmentGraph L hL
  connected := isConnected_segmentGraph L hL

private lemma zero_lt_two : (0 : ℝ) < 2 := by norm_num

/-- Natural inclusion $\iota : [0, 1] \hookrightarrow [0, 2]$ as a morphism of tropical curves
(`ex2`). -/
noncomputable def intervalInclusion :
    Morphism (intervalCurve 1 zero_lt_one) (intervalCurve 2 zero_lt_two) where
  toFun
    | .finite p => .finite ((segmentGraph 2 zero_lt_two).edgeMap ()
        (segmentCoord 1 zero_lt_one p))
    | .infty r => r.elim
  continuous_toFun := by
    rw [(intervalCurve 1 zero_lt_one).continuous_extPoint_iff_finite_and_ray]
    refine ⟨?_, fun r ↦ r.elim⟩
    have hcoord : Continuous (segmentCoord 1 zero_lt_one) :=
      continuous_subtype_val.comp (segmentGraphIccIsometryEquiv 1 zero_lt_one).continuous
    exact (intervalCurve 2 zero_lt_two).continuous_finitePoint.comp
      (((segmentGraph 2 zero_lt_two).continuous_edgeMap ()).comp hcoord)
  isMorphism_toFun := by
    let Γ₁ := intervalCurve 1 zero_lt_one
    let Γ₂ := intervalCurve 2 zero_lt_two
    have hcont : Continuous (fun x : Γ₁.ExtPoint ↦ match x with
        | .finite p => (.finite ((segmentGraph 2 zero_lt_two).edgeMap ()
            (segmentCoord 1 zero_lt_one p)) : Γ₂.ExtPoint)
        | .infty r => r.elim) := by
      rw [Γ₁.continuous_extPoint_iff_finite_and_ray]
      refine ⟨?_, fun r ↦ r.elim⟩
      have hcoord : Continuous (segmentCoord 1 zero_lt_one) :=
        continuous_subtype_val.comp (segmentGraphIccIsometryEquiv 1 zero_lt_one).continuous
      exact Γ₂.continuous_finitePoint.comp
        (((segmentGraph 2 zero_lt_two).continuous_edgeMap ()).comp hcoord)
    refine ⟨hcont, ?_⟩
    let domSub : Γ₁.Subdivision :=
      { model := Γ₁
        loopless := fun () h ↦ by cases h
        pointIso := IsometryEquiv.refl _
        rayEquiv := Equiv.refl _
        rayTail_compat := fun r ↦ r.elim }
    have ht₁ : (1 : ℝ) ∈ Set.Ioo 0 ((segmentGraph 2 zero_lt_two).edgeLen ()) :=
      ⟨zero_lt_one, by simp [segmentGraph_edgeLen]⟩
    let codSub : Γ₂.Subdivision :=
      { model := subdivideEdgeCurve Γ₂ () 1 ht₁
        loopless := fun e hb ↦ by
          rcases e with ⟨⟨⟩, hne⟩ | (false | true)
          · exact absurd rfl hne
          · cases hb
          · cases hb
        pointIso := subdivideEdgeCurveIsometryEquiv Γ₂ () 1 ht₁
        rayEquiv := Equiv.refl _
        rayTail_compat := fun r ↦ r.elim }
    refine ⟨domSub, codSub, fun v ↦ ?_, fun () ↦ ?_, fun r ↦ r.elim⟩
    · cases v
      · refine ⟨some false, ?_⟩
        apply codSub.extPointEquiv.injective
        dsimp only [Function.comp_apply]
        rw [codSub.extPointEquiv.apply_symm_apply, Subdivision.extPointEquiv_finite,
          Subdivision.extPointEquiv_finite]
        dsimp only
        refine congrArg ExtPoint.finite ?_
        dsimp only [domSub, codSub]
        rw [subdivideEdgeCurveIsometryEquiv_apply]
        dsimp only [subdivideEdgeCurve]
        rw [(segmentGraph 2 zero_lt_two).subdivideEdgeFun_vertex_some]
        change (segmentGraph 2 zero_lt_two).edgeMap ()
          (segmentCoord 1 zero_lt_one (.vertex false)) = .vertex false
        simp [(segmentGraph 2 zero_lt_two).edgeMap_zero]
      · refine ⟨none, ?_⟩
        apply codSub.extPointEquiv.injective
        dsimp only [Function.comp_apply]
        rw [codSub.extPointEquiv.apply_symm_apply, Subdivision.extPointEquiv_finite,
          Subdivision.extPointEquiv_finite]
        dsimp only
        refine congrArg ExtPoint.finite ?_
        dsimp only [domSub, codSub]
        rw [subdivideEdgeCurveIsometryEquiv_apply]
        dsimp only [subdivideEdgeCurve]
        rw [(segmentGraph 2 zero_lt_two).subdivideEdgeFun_vertex_none]
        change (segmentGraph 2 zero_lt_two).edgeMap ()
          (segmentCoord 1 zero_lt_one (.vertex true)) = .edge () ⟨1, ht₁⟩
        simp [(segmentGraph 2 zero_lt_two).edgeMap_of_mem_Ioo () ht₁]
    · refine Or.inr ⟨.inr false, 1, zero_lt_one, ?_, Or.inl fun t ht ↦ ?_⟩
      · simp [domSub, codSub, Γ₁, Γ₂, intervalCurve, subdivideEdgeCurve]
      · apply codSub.extPointEquiv.injective
        dsimp only [Function.comp_apply]
        rw [codSub.extPointEquiv.apply_symm_apply, Subdivision.extPointEquiv_finite,
          Subdivision.extPointEquiv_finite]
        dsimp only
        refine congrArg ExtPoint.finite ?_
        have ht' : t ∈ Set.Icc 0 1 := by
          simpa [domSub, Γ₁, intervalCurve, segmentGraph_edgeLen] using ht
        dsimp only [domSub, codSub]
        rw [subdivideEdgeCurveIsometryEquiv_apply]
        dsimp only [subdivideEdgeCurve, Γ₁, Γ₂, intervalCurve]
        simp only [Nat.cast_one, one_mul]
        rw [(segmentGraph 2 zero_lt_two).subdivideEdgeFun_edgeMap_left () 1 ht₁ ht']
        change (segmentGraph 2 zero_lt_two).edgeMap ()
          (segmentCoord 1 zero_lt_one ((segmentGraph 1 zero_lt_one).edgeMap () t)) =
          (segmentGraph 2 zero_lt_two).edgeMap () t
        rw [segmentCoord_edgeMap 1 zero_lt_one ht']

/-- Example 3.3: The natural inclusion $\iota : [0, 1] \hookrightarrow [0, 2]$ is
not surjective. -/
theorem not_surjective_intervalInclusion : ¬ Function.Surjective intervalInclusion := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (.finite (.vertex true))
  cases x with
  | infty r => exact r.elim
  | finite p =>
    dsimp only [intervalCurve] at p
    have hp := ExtPoint.finite.inj hx
    have hc := congrArg (segmentCoord 2 zero_lt_two) hp
    have hmem := segmentCoord_mem_Icc 1 zero_lt_one p
    have hlen2 : (segmentGraph 2 zero_lt_two).tgt () = true := rfl
    have he2 : (segmentGraph 2 zero_lt_two).edgeMap () 2 = .vertex true := by
      have h := (segmentGraph 2 zero_lt_two).edgeMap_edgeLen ()
      rw [segmentGraph_edgeLen, hlen2] at h
      exact h
    rw [segmentCoord_edgeMap 2 zero_lt_two ⟨hmem.1, hmem.2.trans (by norm_num)⟩,
      ← he2, segmentCoord_edgeMap 2 zero_lt_two ⟨by norm_num, le_rfl⟩] at hc
    linarith [hmem.2]

/-- Example 3.3: The pullback
$\iota^* : \mathrm{Rat}([0, 2]) \to \mathrm{Rat}([0, 1])$
is surjective (every rational function on $[0, 1]$ extends constantly on $[1, 2]$). -/
theorem surjective_pullback_intervalInclusion : Function.Surjective intervalInclusion.pullback := by
  intro g
  rcases g with ⟨_ | g'⟩
  · exact ⟨0, rfl⟩
  · let F : (segmentGraph 2 zero_lt_two).Point → ℝ := fun p ↦
      g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () (min (segmentCoord 2 zero_lt_two p) 1))
    have hF : (segmentGraph 2 zero_lt_two).IsPiecewiseIntegralAffine F := by
      have hcoord : ∀ t ∈ Set.Icc (0 : ℝ) 2,
          F ((segmentGraph 2 zero_lt_two).edgeMap () t) =
            g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () (min t 1)) := fun t ht ↦ by
        dsimp [F]; rw [segmentCoord_edgeMap 2 zero_lt_two ht]
      have h01 : IsPiecewiseAffineOnIcc 0 1
          (fun t ↦ g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () (min t 1))) :=
        (g'.piecewiseIntegralAffine.1.1 ()).congr fun t ht ↦ by
          have ht' : t ∈ Set.Icc 0 1 := by simpa [segmentGraph_edgeLen] using ht
          rw [min_eq_left ht'.2]
      have h12 : IsPiecewiseAffineOnIcc 1 2
          (fun t ↦ g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () (min t 1))) :=
        (isPiecewiseAffineOnIcc_const 1 2
          (g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () 1))).congr fun t ht ↦ by
          rw [min_eq_right ht.1]
      have hPA02 : IsPiecewiseAffineOnIcc 0 2
          (fun t ↦ F ((segmentGraph 2 zero_lt_two).edgeMap () t)) :=
        (MetricGraph.isPiecewiseAffineOnIcc_of_split ⟨zero_lt_one, by norm_num⟩ h01 h12).congr
          hcoord
      refine ⟨⟨fun () ↦ hPA02, fun r ↦ r.elim⟩, fun () t ht ↦ ?_, fun r ↦ r.elim⟩
      rw [segmentGraph_edgeLen] at ht ⊢
      rw [rightSlopeOnIcc_congr (hPA02.congr fun s hs ↦ (hcoord s hs).symm) hcoord ht.1 ht.2]
      rcases lt_or_ge t 1 with ht1 | ht1
      · obtain ⟨k, hk⟩ := g'.piecewiseIntegralAffine.2.1 () t ⟨ht.1, ht1⟩
        have hk' : (k : ℝ) = rightSlopeOnIcc 0 1
            (fun s ↦ g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () s)) t := by
          simpa [segmentGraph_edgeLen] using hk
        refine ⟨k, ?_⟩
        obtain ⟨ε, hε, hspec⟩ :=
          (g'.piecewiseIntegralAffine.1.1 ()).exists_right_affine ht.1 ht1
        let δ := min (1 - t) ε
        have hδ : 0 < δ := lt_min (sub_pos.mpr ht1) hε
        have h1 : rightSlopeOnIcc 0 2
            (fun s ↦ g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () (min s 1))) t =
            rightSlopeOnIcc 0 1
              (fun s ↦ g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () s)) t := by
          rw [rightSlopeOnIcc_eq_of_affine ht.1 ht.2 hδ (fun s hs ↦ by
                have hs1 : s ≤ 1 := by
                  linarith [hs.2.trans (min_le_right 2 (t + δ)), min_le_left (1 - t) ε]
                rw [min_eq_left hs1, min_eq_left ht1.le]
                exact hspec s ⟨hs.1, le_min hs1
                  (by linarith [hs.2.trans (min_le_right 2 (t + δ)), min_le_right (1 - t) ε])⟩),
              rightSlopeOnIcc_eq_of_affine ht.1 ht1 hδ (fun s hs ↦ hspec s ⟨hs.1,
                hs.2.trans (min_le_min le_rfl (by linarith [min_le_right (1 - t) ε]))⟩)]
        rw [h1, ← hk']
      · refine ⟨0, ?_⟩
        have ht1' : 1 ≤ t := ht1
        have h1 : rightSlopeOnIcc 0 2
            (fun s ↦ g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () (min s 1))) t = 0 :=
          rightSlopeOnIcc_eq_of_eq_mul_add (a := 0) (b := 2) (u := 1) (v := 2) (t := t)
            (m := 0) (c := g'.toFun ((segmentGraph 1 zero_lt_one).edgeMap () 1))
            zero_le_one le_rfl ht1' ht.2
            (fun s hs ↦ by rw [min_eq_right hs.1]; ring)
        rw [h1, Int.cast_zero]
    let g₂ : NonzeroRat (intervalCurve 2 zero_lt_two) :=
      { toFun := F, piecewiseIntegralAffine := hF }
    refine ⟨⟨some g₂⟩, ?_⟩
    apply Rat.ext_of_finite_eval
    intro p
    rw [Morphism.eval_pullback]
    have hfin : intervalInclusion (.finite p) =
        .finite ((segmentGraph 2 zero_lt_two).edgeMap () (segmentCoord 1 zero_lt_one p)) := rfl
    rw [hfin, Rat.eval_some, Rat.eval_some, NonzeroRat.eval_finite, NonzeroRat.eval_finite]
    dsimp [g₂, F]
    have hmem := segmentCoord_mem_Icc 1 zero_lt_one p
    rw [segmentCoord_edgeMap 2 zero_lt_two ⟨hmem.1, hmem.2.trans (by norm_num)⟩,
      min_eq_left hmem.2, segmentGraph_edgeMap_segmentCoord]

/-- Example 3.3: The pullback
$\iota^* : \mathrm{Rat}([0, 2]) \to \mathrm{Rat}([0, 1])$
is not injective. -/
theorem not_injective_pullback_intervalInclusion :
    ¬ Function.Injective intervalInclusion.pullback := by
  intro hinj
  let q : (segmentGraph 2 zero_lt_two).Point := (segmentGraph 2 zero_lt_two).edgeMap () (3 / 2)
  let f₁ : Rat (intervalCurve 2 zero_lt_two) :=
    cfPoint (intervalCurve 2 zero_lt_two) q (1 / 2) (by norm_num)
  let f₂ : Rat (intervalCurve 2 zero_lt_two) :=
    algebraMap TropicalSemifield (Rat (intervalCurve 2 zero_lt_two)) (ofReal (-1 / 2))
  have hpull : intervalInclusion.pullback f₁ = intervalInclusion.pullback f₂ := by
    apply Rat.ext_of_finite_eval
    intro p
    rw [Morphism.eval_pullback, Morphism.eval_pullback]
    have hfin : intervalInclusion (.finite p) =
        .finite ((segmentGraph 2 zero_lt_two).edgeMap () (segmentCoord 1 zero_lt_one p)) := rfl
    rw [hfin]
    change (cfPoint (intervalCurve 2 zero_lt_two) q (1 / 2) (by norm_num)).eval (.finite _) =
      (algebraMap TropicalSemifield (Rat (intervalCurve 2 zero_lt_two)) (ofReal (-1 / 2))).eval
        (.finite _)
    rw [eval_cfPoint_finite, Rat.eval_algebraMap_ofReal]
    have hmem := segmentCoord_mem_Icc 1 zero_lt_one p
    have hdist : (1 / 2 : ℝ) ≤ dist q ((segmentGraph 2 zero_lt_two).edgeMap ()
        (segmentCoord 1 zero_lt_one p)) := by
      dsimp [q]
      rw [dist_segmentGraph_edgeMap_eq_abs_sub 2 zero_lt_two
        (by constructor <;> norm_num) ⟨hmem.1, hmem.2.trans (by norm_num)⟩]
      rw [abs_of_nonpos (by linarith [hmem.2])]
      linarith [hmem.2]
    rw [min_eq_right hdist, EReal.coe_eq_coe_iff]
    norm_num
  have hf12 : f₁ = f₂ := hinj hpull
  have hev := congrArg (fun h : Rat (intervalCurve 2 zero_lt_two) ↦ h.eval (.finite q)) hf12
  change (cfPoint (intervalCurve 2 zero_lt_two) q (1 / 2) (by norm_num)).eval (.finite q) =
    (algebraMap TropicalSemifield (Rat (intervalCurve 2 zero_lt_two)) (ofReal (-1 / 2))).eval
      (.finite q) at hev
  rw [eval_cfPoint_finite, dist_self, min_eq_left (by norm_num), Rat.eval_algebraMap_ofReal,
    EReal.coe_eq_coe_iff] at hev
  norm_num at hev

end Papers.arxiv_2304_03508
