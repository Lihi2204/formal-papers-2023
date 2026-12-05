module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09660.CotangentSl2Subalgebras

/-!
# Repaired 4-Dimensional Classification and $k$-Symplectic Structures on
$T^*\mathfrak{sl}(2, \mathbb{R})$

This module completes the analysis of $T^*\mathfrak{sl}(2, \mathbb{R})$ from Section 3 of Ait Brik
and Boucetta (`arXiv:2302.09660v1`):

1. **Repaired 5-orbit classification of 4-dimensional degenerate Lie subalgebras**:
   `exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSl2`.
2. **Refutation of the terminal proposition on $T^*\mathfrak{sl}(2, \mathbb{R})$ and sharp
   $k$-symplectic classification**:
   explicit 2-symplectic structure `cotangentSl2TwoSymplectic`, non-vacuity witness
   `nonempty_twoSymplecticStructure_cotangentSl2`, public disproof
   `not_forall_isEmpty_kSymplecticStructure_cotangentSl2`, non-existence for $k = 1$ and $k = 5$,
   and the exact equivalence `nonempty_kSymplecticStructure_cotangentSl2_iff` ($k = 2$).

## Source correspondence

* Lemma `\ref{le3}`(2) (`main.tex:682-685, 707-764`).
* Unnumbered terminal proposition on $T^*\mathrm{sl}(\mathbb{R}, 2)$ (`main.tex:772-802`).

## Formalization Notes

* **Case 1 — Lemma `\ref{le3}`(2) (`main.tex:682-685`)**: Repaired 5-orbit classification
  `exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSl2` adding the elliptic orbit
  `sl2FourDegElliptic` and the twisted parabolic orbit `sl2FourDegTwisted` while replacing the
  non-subalgebra $\mathrm{span}\{e_1, e_3, e_1^*, e_2^*\}$.
* **Case 2 — Unnumbered terminal proposition (`main.tex:772-774`)**: Refuted for $k = 2$ by the
  explicit 2-symplectic structure `cotangentSl2TwoSymplectic` on `sl2FourDegSplit` (at
  `main.tex:799`, $D(e_1^*) \in \mathfrak{h}^\perp$ was imposed although
  $e_1^* \notin \mathfrak{h}$). See `not_forall_isEmpty_kSymplecticStructure_cotangentSl2` and
  `nonempty_kSymplecticStructure_cotangentSl2_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Matrix Module

section Sl2Cotangent

private lemma snd_inj_on_orth_of_finrank_four_comap_one
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdim : Module.finrank ℝ H = 4)
    (hK : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    {z : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)}
    (hz : z ∈ (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H.toSubmodule)
    (hsnd : z.snd = 0) : z = 0 := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  by_contra hz_ne
  have hfst_ne : z.fst ≠ 0 := fun hf0 ↦ hz_ne (CotangentLieAlgebra.ext hf0 hsnd)
  let ev : Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) →ₗ[ℝ] ℝ :=
    { toFun α := α z.fst, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let sndH : H →ₗ[ℝ] Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
    { toFun y := y.1.snd, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hrng_ker : LinearMap.range sndH ≤ LinearMap.ker ev := by
    rintro _ ⟨y, rfl⟩
    have hm := (M.mem_orthogonal_iff.mp hz) y.1 y.2
    dsimp only [sndH]
    simpa [M, ev, hsnd] using hm
  have hsurj_ev : LinearMap.range ev = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have hne_repr : ∃ i, sl2StdBasis.repr z.fst i ≠ 0 := by
      by_contra! hall
      exact hfst_ne (sl2StdBasis.repr.injective (by ext i; simp [hall i]))
    obtain ⟨i, hi⟩ := hne_repr
    refine ⟨(r / sl2StdBasis.repr z.fst i) • sl2DualStdBasis i, ?_⟩
    simp [ev, sl2DualStdBasis_def, div_mul_cancel₀ r hi]
  have hker_ev : Module.finrank ℝ (LinearMap.ker ev) = 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker ev
    rw [hsurj_ev, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq,
      finrank_sl2Real] at hr
    omega
  let eKer : (H.comap (CotangentLieAlgebra.inl (K := ℝ))) ≃ₗ[ℝ] LinearMap.ker sndH :=
    { toFun u := ⟨⟨CotangentLieAlgebra.inl u.1, u.2⟩, by simp [sndH]⟩
      map_add' u v := Subtype.ext (Subtype.ext (map_add _ u.1 v.1))
      map_smul' c u := Subtype.ext (Subtype.ext (map_smul _ c u.1))
      invFun y := ⟨y.1.1.fst, by
        have hy0 : y.1.1.snd = 0 := y.2
        have heq : CotangentLieAlgebra.inl y.1.1.fst = y.1.1 :=
          CotangentLieAlgebra.ext (by simp) (by simp [hy0])
        change CotangentLieAlgebra.inl y.1.1.fst ∈ H
        rw [heq]; exact y.1.2⟩
      left_inv u := Subtype.ext (by simp)
      right_inv y := Subtype.ext (Subtype.ext (CotangentLieAlgebra.ext (by simp)
        (by simp [show y.1.1.snd = 0 from y.2]))) }
  have hrk := LinearMap.finrank_range_add_finrank_ker sndH
  have hle_rng := Submodule.finrank_mono hrng_ker
  rw [hdim, ← eKer.finrank_eq, hK] at hrk
  omega

private lemma orth_four_props_sl2
    (S : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdimS : Module.finrank ℝ S = 4) :
    let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    Module.finrank ℝ (M.orthogonal S.toSubmodule) = 2 ∧
      (∀ u ∈ S, ∀ p ∈ M.orthogonal S.toSubmodule, ⁅u, p⁆ ∈ M.orthogonal S.toSubmodule) ∧
      S.toSubmodule = M.orthogonal (M.orthogonal S.toSubmodule) := by
  intro M
  have hM : IsQuadraticLieForm M := inferInstance
  have hdimG : Module.finrank ℝ
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) = 6 := by
    rw [CotangentLieAlgebra.finrank_eq, finrank_sl2Real]
  refine ⟨?_, fun u hu p hp ↦ ?_,
    (M.orthogonal_orthogonal hM.nondegenerate hM.isRefl S.toSubmodule).symm⟩
  · rw [M.finrank_orthogonal hM.nondegenerate, hdimG]
    change 6 - Module.finrank ℝ S = 2; omega
  · rw [M.mem_orthogonal_iff]
    intro y hy
    rw [hM.isSymm.eq y ⁅u, p⁆, hM.lieInvariant.apply_lie_cyclic hM.isSymm y u p]
    exact (M.mem_orthogonal_iff.mp hp) ⁅y, u⁆ (S.lie_mem hy hu)

private lemma eq_sl2FourDegSplit_of_borel_comap
    (H' : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdimH' : Module.finrank ℝ H' = 4)
    (hcomapH' : H'.comap (CotangentLieAlgebra.inl (K := ℝ)) = sl2BorelSubalg) :
    H' = sl2FourDegSplit := by
    let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    have hM : IsQuadraticLieForm M := inferInstance
    obtain ⟨hdimP, hP_stab, hH'_orthP⟩ := orth_four_props_sl2 H' hdimH'
    have he0_H' : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ H' := by
      change sl2StdBasis 0 ∈ H'.comap (CotangentLieAlgebra.inl (K := ℝ))
      rw [hcomapH']; change sl2StdBasis.repr (sl2StdBasis 0) 1 = 0; simp
    have he2_H' : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ H' := by
      change sl2StdBasis 2 ∈ H'.comap (CotangentLieAlgebra.inl (K := ℝ))
      rw [hcomapH']; change sl2StdBasis.repr (sl2StdBasis 2) 1 = 0; simp
    let P := M.orthogonal H'.toSubmodule
    let S₀ : Submodule ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :=
      Submodule.span ℝ
        {CotangentLieAlgebra.inl (sl2StdBasis 0), CotangentLieAlgebra.inr (sl2DualStdBasis 1)}
    have hP_le_S₀ : P ≤ S₀ := by
      intro w hw
      have hw_e0 : w.snd (sl2StdBasis 0) = 0 := by
        simpa [M] using (M.mem_orthogonal_iff.mp hw) _ he0_H'
      have hw_e2 : w.snd (sl2StdBasis 2) = 0 := by
        simpa [M] using (M.mem_orthogonal_iff.mp hw) _ he2_H'
      have hw_snd : w.snd = w.snd (sl2StdBasis 1) • sl2DualStdBasis 1 := by
        have hs := sl2Dual_eq_sum w.snd
        simpa [hw_e0, hw_e2] using hs
      let w₁ := ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w⁆
      have hw₁P : w₁ ∈ P := hP_stab _ he2_H' w hw
      let w₂ := ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₁⁆
      have hw₂P : w₂ ∈ P := hP_stab _ he2_H' w₁ hw₁P
      have hw₁_eq : w₁ = ⟨(2 * sl2StdBasis.repr w.fst 0) • sl2StdBasis 0 -
          (2 * sl2StdBasis.repr w.fst 1) • sl2StdBasis 1,
          (2 * w.snd (sl2StdBasis 1)) • sl2DualStdBasis 1⟩ := by
        refine CotangentLieAlgebra.ext ?_ ?_
        · rw [CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl]
          conv_lhs => rw [sl2_eq_sum_repr w.fst]
          simp only [lie_add, lie_smul, lie_self, lie_sl2_20, lie_sl2_21, smul_zero, add_zero,
            smul_neg, smul_smul]
          module
        · have hs : w₁.snd = ⁅sl2StdBasis 2, w.snd⁆ := by ext q; simp [w₁]
          rw [hs]
          conv_lhs => rw [hw_snd, lie_smul, lie_sl2_dual 2 1, smul_smul]
          module
      have hw₂_eq : w₂ = ⟨(4 * sl2StdBasis.repr w.fst 0) • sl2StdBasis 0 +
          (4 * sl2StdBasis.repr w.fst 1) • sl2StdBasis 1,
          (4 * w.snd (sl2StdBasis 1)) • sl2DualStdBasis 1⟩ := by
        refine CotangentLieAlgebra.ext ?_ ?_
        · rw [CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl, hw₁_eq]
          simp only [lie_sub, lie_smul, lie_sl2_20, lie_sl2_21, smul_neg, sub_neg_eq_add,
            smul_smul]
          module
        · have hs : w₂.snd = ⁅sl2StdBasis 2, w₁.snd⁆ := by ext q; simp [w₂]
          rw [hs]
          conv_lhs => rw [hw₁_eq]
          simp only [lie_smul, lie_sl2_dual 2 1, smul_smul]
          module
      have hc1_zero : sl2StdBasis.repr w.fst 1 = 0 := by
        by_contra hc1
        have hmem_e1 : (8 * sl2StdBasis.repr w.fst 1) • CotangentLieAlgebra.inl (sl2StdBasis 1) =
            w₂ - (2 : ℝ) • w₁ := by
          refine CotangentLieAlgebra.ext ?_ ?_
          · rw [hw₂_eq, hw₁_eq]
            simp only [CotangentLieAlgebra.fst_sub, CotangentLieAlgebra.fst_smul,
              CotangentLieAlgebra.fst_inl]
            module
          · ext q
            rw [hw₂_eq, hw₁_eq]
            simp only [CotangentLieAlgebra.snd_sub, CotangentLieAlgebra.snd_smul,
              CotangentLieAlgebra.snd_inl, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.zero_apply, smul_eq_mul]
            ring
        have he1P : CotangentLieAlgebra.inl (sl2StdBasis 1) ∈ P := by
          have hm : w₂ - (2 : ℝ) • w₁ ∈ P := sub_mem hw₂P (P.smul_mem 2 hw₁P)
          rw [← hmem_e1] at hm
          have hm' := P.smul_mem (8 * sl2StdBasis.repr w.fst 1)⁻¹ hm
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc1), one_smul] at hm'
        have he2P : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ P := by
          have hm := hP_stab _ he0_H' _ he1P
          rwa [← CotangentLieAlgebra.inl.map_lie, lie_sl2_01] at hm
        have he0P : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ P := by
          have hm := hP_stab _ he0_H' _ he2P
          rw [← CotangentLieAlgebra.inl.map_lie, lie_sl2_02] at hm
          have heq : CotangentLieAlgebra.inl (-((2 : ℝ) • sl2StdBasis 0)) =
              (-(2 : ℝ)) • CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0) :=
            CotangentLieAlgebra.ext (by simp) (by simp)
          rw [heq] at hm
          have hm' := P.smul_mem (-1 / 2 : ℝ) hm
          rw [smul_smul] at hm'; norm_num at hm'; exact hm'
        have hinl_le : LinearMap.range
            (CotangentLieAlgebra.inl (K := ℝ)
              (L := SpecialLinear.sl (Fin 2) ℝ)).toLinearMap ≤ P := by
          rintro _ ⟨u, rfl⟩
          rw [sl2_eq_sum_repr u]
          simp only [LieHom.coe_toLinearMap, map_add, map_smul]
          exact add_mem (add_mem (P.smul_mem _ he0P) (P.smul_mem _ he1P)) (P.smul_mem _ he2P)
        have hfin3 : Module.finrank ℝ (LinearMap.range
            (CotangentLieAlgebra.inl (K := ℝ)
              (L := SpecialLinear.sl (Fin 2) ℝ)).toLinearMap) = 3 := by
          rw [LinearMap.finrank_range_of_inj
            (fun a b h ↦ by simpa using congrArg CotangentLieAlgebra.fst h), finrank_sl2Real]
        have hle := Submodule.finrank_mono hinl_le
        change Module.finrank ℝ P = 2 at hdimP
        omega
      have hc2_zero : sl2StdBasis.repr w.fst 2 = 0 := by
        by_contra hc2
        have hmem_e2 : sl2StdBasis.repr w.fst 2 • CotangentLieAlgebra.inl (sl2StdBasis 2) =
            w - (1 / 2 : ℝ) • w₁ := by
          refine CotangentLieAlgebra.ext ?_ ?_
          · have hw₁_fst : w₁.fst = (2 * sl2StdBasis.repr w.fst 0) • sl2StdBasis 0 -
                (2 * sl2StdBasis.repr w.fst 1) • sl2StdBasis 1 :=
              congrArg CotangentLieAlgebra.fst hw₁_eq
            calc (sl2StdBasis.repr w.fst 2 • CotangentLieAlgebra.inl (sl2StdBasis 2)).fst
                = sl2StdBasis.repr w.fst 2 • sl2StdBasis 2 := by simp
              _ = (sl2StdBasis.repr w.fst 0 • sl2StdBasis 0 +
                    sl2StdBasis.repr w.fst 1 • sl2StdBasis 1 +
                    sl2StdBasis.repr w.fst 2 • sl2StdBasis 2) -
                  (1 / 2 : ℝ) • ((2 * sl2StdBasis.repr w.fst 0) • sl2StdBasis 0 -
                    (2 * sl2StdBasis.repr w.fst 1) • sl2StdBasis 1) := by
                  rw [hc1_zero]; module
              _ = w.fst - (1 / 2 : ℝ) • w₁.fst := by rw [← sl2_eq_sum_repr w.fst, ← hw₁_fst]
              _ = (w - (1 / 2 : ℝ) • w₁).fst := by simp
          · ext q
            simp only [CotangentLieAlgebra.snd_smul, CotangentLieAlgebra.snd_inl,
              CotangentLieAlgebra.snd_sub, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.zero_apply, smul_eq_mul]
            have hw₁_q : w₁.snd q = 2 * w.snd (sl2StdBasis 1) * sl2DualStdBasis 1 q := by
              rw [hw₁_eq]; simp [mul_assoc]
            have hw_q : w.snd q = w.snd (sl2StdBasis 1) * sl2DualStdBasis 1 q := by
              simpa using LinearMap.congr_fun hw_snd q
            rw [hw₁_q, hw_q]; ring
        have he2P : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ P := by
          have hm : w - (1 / 2 : ℝ) • w₁ ∈ P := sub_mem hw (P.smul_mem _ hw₁P)
          rw [← hmem_e2] at hm
          have hm' := P.smul_mem (sl2StdBasis.repr w.fst 2)⁻¹ hm
          rwa [smul_smul, inv_mul_cancel₀ hc2, one_smul] at hm'
        have he0P : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ P := by
          have hm := hP_stab _ he0_H' _ he2P
          rw [← CotangentLieAlgebra.inl.map_lie, lie_sl2_02] at hm
          have heq : CotangentLieAlgebra.inl (-((2 : ℝ) • sl2StdBasis 0)) =
              (-(2 : ℝ)) • CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0) :=
            CotangentLieAlgebra.ext (by simp) (by simp)
          rw [heq] at hm
          have hm' := P.smul_mem (-1 / 2 : ℝ) hm
          rw [smul_smul] at hm'; norm_num at hm'; exact hm'
        let S₂ : Submodule ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :=
          Submodule.span ℝ
            {CotangentLieAlgebra.inl (sl2StdBasis 0), CotangentLieAlgebra.inl (sl2StdBasis 2)}
        have hS₂_le : S₂ ≤ P := by
          rw [Submodule.span_le]
          rintro z (rfl | rfl)
          · exact he0P
          · exact he2P
        have hdimS₂ : Module.finrank ℝ S₂ = 2 := by
          let eS₂ : (Fin 2 → ℝ) ≃ₗ[ℝ] S₂ :=
            { toFun c := ⟨c 0 • CotangentLieAlgebra.inl (sl2StdBasis 0) +
                c 1 • CotangentLieAlgebra.inl (sl2StdBasis 2),
                add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
              map_add' a b := Subtype.ext (by simp [add_smul]; abel)
              map_smul' r a := Subtype.ext (by simp [smul_add, mul_smul])
              invFun z := ![sl2StdBasis.repr z.1.fst 0, sl2StdBasis.repr z.1.fst 2]
              left_inv c := by ext j; fin_cases j <;> simp
              right_inv z := by
                apply Subtype.ext
                refine Submodule.span_induction
                  (p := fun q _ ↦ sl2StdBasis.repr q.fst 0 •
                    CotangentLieAlgebra.inl (sl2StdBasis 0) +
                    sl2StdBasis.repr q.fst 2 • CotangentLieAlgebra.inl (sl2StdBasis 2) = q)
                  ?_ (by simp) (fun a b _ _ ha hb ↦ by
                    simp only [CotangentLieAlgebra.fst_add, map_add, Finsupp.add_apply, add_smul]
                    calc _ = (sl2StdBasis.repr a.fst 0 • CotangentLieAlgebra.inl (sl2StdBasis 0) +
                          sl2StdBasis.repr a.fst 2 • CotangentLieAlgebra.inl (sl2StdBasis 2)) +
                        (sl2StdBasis.repr b.fst 0 • CotangentLieAlgebra.inl (sl2StdBasis 0) +
                          sl2StdBasis.repr b.fst 2 • CotangentLieAlgebra.inl (sl2StdBasis 2)) := by
                          abel
                      _ = a + b := by rw [ha, hb])
                  (fun r a _ ha ↦ by
                    simp only [CotangentLieAlgebra.fst_smul, map_smul, Finsupp.smul_apply,
                      smul_eq_mul, mul_smul, ← smul_add, ha]) z.2
                rintro q (rfl | rfl) <;> simp }
          rw [← eS₂.finrank_eq, Module.finrank_fin_fun]
        have hP_eq_S₂ : P = S₂ :=
          (Submodule.eq_of_le_of_finrank_eq hS₂_le (hdimS₂.trans hdimP.symm)).symm
        have he1_H' : CotangentLieAlgebra.inl (sl2StdBasis 1) ∈ H'.toSubmodule := by
          rw [← M.orthogonal_orthogonal hM.nondegenerate hM.isRefl H'.toSubmodule]
          change CotangentLieAlgebra.inl (sl2StdBasis 1) ∈ M.orthogonal P
          rw [hP_eq_S₂, M.mem_orthogonal_iff]
          intro p hp
          rw [hM.isSymm.eq p _]
          refine Submodule.span_induction (p := fun p _ ↦
              M (CotangentLieAlgebra.inl (sl2StdBasis 1)) p = 0)
            ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
            (fun r a _ ha ↦ by simp [ha]) hp
          rintro p (rfl | rfl) <;> simp [M]
        have he1_borel : sl2StdBasis 1 ∈ H'.comap (CotangentLieAlgebra.inl (K := ℝ)) := he1_H'
        rw [hcomapH'] at he1_borel
        have hr1 : sl2StdBasis.repr (sl2StdBasis 1) 1 = 0 := he1_borel
        simp at hr1
      have hw_eq : w = sl2StdBasis.repr w.fst 0 • CotangentLieAlgebra.inl (sl2StdBasis 0) +
          w.snd (sl2StdBasis 1) • CotangentLieAlgebra.inr (sl2DualStdBasis 1) := by
        refine CotangentLieAlgebra.ext ?_ ?_
        · have hf := sl2_eq_sum_repr w.fst
          simpa [hc1_zero, hc2_zero] using hf
        · simpa using hw_snd
      rw [hw_eq]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hdimS₀ : Module.finrank ℝ S₀ = 2 := by
      let eS₀ : (Fin 2 → ℝ) ≃ₗ[ℝ] S₀ :=
        { toFun c := ⟨c 0 • CotangentLieAlgebra.inl (sl2StdBasis 0) +
            c 1 • CotangentLieAlgebra.inr (sl2DualStdBasis 1),
            add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
          map_add' a b := Subtype.ext (by simp [add_smul]; abel)
          map_smul' r a := Subtype.ext (by simp [smul_add, mul_smul])
          invFun z := ![sl2StdBasis.repr z.1.fst 0, z.1.snd (sl2StdBasis 1)]
          left_inv c := by ext j; fin_cases j <;> simp [sl2DualStdBasis_def]
          right_inv z := by
            apply Subtype.ext
            refine Submodule.span_induction
              (p := fun q _ ↦ sl2StdBasis.repr q.fst 0 •
                CotangentLieAlgebra.inl (sl2StdBasis 0) +
                q.snd (sl2StdBasis 1) • CotangentLieAlgebra.inr (sl2DualStdBasis 1) = q)
              ?_ (by simp) (fun a b _ _ ha hb ↦ by
                simp only [CotangentLieAlgebra.fst_add, CotangentLieAlgebra.snd_add, map_add,
                  Finsupp.add_apply, LinearMap.add_apply, add_smul]
                calc _ = (sl2StdBasis.repr a.fst 0 • CotangentLieAlgebra.inl (sl2StdBasis 0) +
                      a.snd (sl2StdBasis 1) • CotangentLieAlgebra.inr (sl2DualStdBasis 1)) +
                    (sl2StdBasis.repr b.fst 0 • CotangentLieAlgebra.inl (sl2StdBasis 0) +
                      b.snd (sl2StdBasis 1) • CotangentLieAlgebra.inr (sl2DualStdBasis 1)) := by
                      abel
                  _ = a + b := by rw [ha, hb])
              (fun r a _ ha ↦ by
                simp only [CotangentLieAlgebra.fst_smul, CotangentLieAlgebra.snd_smul, map_smul,
                  Finsupp.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_smul, ← smul_add, ha])
              z.2
            rintro q (rfl | rfl) <;> simp [sl2DualStdBasis_def] }
      rw [← eS₀.finrank_eq, Module.finrank_fin_fun]
    have hP_eq_S₀ : P = S₀ :=
      Submodule.eq_of_le_of_finrank_eq hP_le_S₀ (hdimP.trans hdimS₀.symm)
    have hH'_orth : H'.toSubmodule = M.orthogonal S₀ := by
      rw [← hP_eq_S₀]; exact hH'_orthP
    ext z
    change z ∈ H'.toSubmodule ↔ z ∈ sl2FourDegSplit
    rw [hH'_orth, M.mem_orthogonal_iff]
    constructor
    · intro hz
      have h1 := hz (CotangentLieAlgebra.inr (sl2DualStdBasis 1))
        (Submodule.subset_span (by simp))
      have h2 := hz (CotangentLieAlgebra.inl (sl2StdBasis 0))
        (Submodule.subset_span (by simp))
      exact ⟨by simpa [M, sl2DualStdBasis_def] using h1, by simpa [M] using h2⟩
    · rintro ⟨hz1, hz2⟩ p hp
      rw [hM.isSymm.eq p z]
      refine Submodule.span_induction (p := fun p _ ↦ M z p = 0) ?_ (by simp)
        (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hp
      rintro p (rfl | rfl)
      · simpa [M] using hz2
      · simpa [M, sl2DualStdBasis_def] using hz1

private def orth_proj_equiv_sl2
    (H₁ : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdimH₁ : Module.finrank ℝ H₁ = 4)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (hdimP₁ : Module.finrank ℝ
      ((CotangentLieAlgebra.metric ℝ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule) = 2)
    (proj : (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule →ₗ[ℝ] (Fin 2 → ℝ))
    (hker : ∀ p, proj p = 0 → p.1.snd (sl2StdBasis 0) = 0 ∧
      p.1.snd (sl2StdBasis 1) = 0 ∧ p.1.snd (sl2StdBasis 2) = 0) :
    (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  have hinj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro p hp
    obtain ⟨h0, h1, h2⟩ := hker p hp
    have hsnd0 : p.1.snd = 0 := by rw [sl2Dual_eq_sum p.1.snd, h0, h1, h2]; simp
    exact Subtype.ext (snd_inj_on_orth_of_finrank_four_comap_one H₁ hdimH₁ hdimK₁ p.2 hsnd0)
  LinearEquiv.ofBijective proj ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdimP₁.trans (Module.finrank_fin_fun (R := ℝ) (n := 2)).symm)).mp hinj⟩

private lemma orth_basis_of_e0_mem_sl2
    (H₁ : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdimH₁ : Module.finrank ℝ H₁ = 4)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (he0_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ H₁) :
    ∃ (b : ℝ) (w₁ w₂ : (CotangentLieAlgebra.metric ℝ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule),
      (∀ p ∈ (CotangentLieAlgebra.metric ℝ
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule,
        p = p.snd (sl2StdBasis 1) • w₁.1 + p.snd (sl2StdBasis 2) • w₂.1) ∧
      w₁.1 = CotangentLieAlgebra.inr (sl2DualStdBasis 1) ∧
      w₂.1 = ⟨b • sl2StdBasis 0, sl2DualStdBasis 2⟩ := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  let P₁ := M.orthogonal H₁.toSubmodule
  obtain ⟨hdimP₁, hP₁_stab, hH₁_orth⟩ := orth_four_props_sl2 H₁ hdimH₁
  let proj : P₁ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun p := ![p.1.snd (sl2StdBasis 1), p.1.snd (sl2StdBasis 2)]
      map_add' _ _ := by ext j; fin_cases j <;> simp
      map_smul' _ _ := by ext j; fin_cases j <;> simp }
  let eProj : P₁ ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    orth_proj_equiv_sl2 H₁ hdimH₁ hdimK₁ hdimP₁ proj fun p hp ↦
      ⟨by simpa [M] using (M.mem_orthogonal_iff.mp p.2) _ he0_H₁, congrFun hp 0, congrFun hp 1⟩
  have heProj : ∀ q : P₁, eProj q = proj q := fun _ ↦ rfl
  let w₁ := eProj.symm ![1, 0]
  let w₂ := eProj.symm ![0, 1]
  have hw₁_snd : w₁.1.snd = sl2DualStdBasis 1 := by
    have hp : eProj w₁ = ![1, 0] := eProj.apply_symm_apply ![1, 0]
    have hp0 : w₁.1.snd (sl2StdBasis 0) = 0 := by
      simpa [M] using (M.mem_orthogonal_iff.mp w₁.2) _ he0_H₁
    have hp1 : w₁.1.snd (sl2StdBasis 1) = 1 := congrFun hp 0
    have hp2 : w₁.1.snd (sl2StdBasis 2) = 0 := congrFun hp 1
    rw [sl2Dual_eq_sum w₁.1.snd, hp0, hp1, hp2]; simp
  have hw₂_snd : w₂.1.snd = sl2DualStdBasis 2 := by
    have hp : eProj w₂ = ![0, 1] := eProj.apply_symm_apply ![0, 1]
    have hp0 : w₂.1.snd (sl2StdBasis 0) = 0 := by
      simpa [M] using (M.mem_orthogonal_iff.mp w₂.2) _ he0_H₁
    have hp1 : w₂.1.snd (sl2StdBasis 1) = 0 := congrFun hp 0
    have hp2 : w₂.1.snd (sl2StdBasis 2) = 1 := congrFun hp 1
    rw [sl2Dual_eq_sum w₂.1.snd, hp0, hp1, hp2]; simp
  have hP₁_span : ∀ p ∈ P₁, p = p.snd (sl2StdBasis 1) • w₁.1 + p.snd (sl2StdBasis 2) • w₂.1 := by
    intro p hp
    suffices (⟨p, hp⟩ : P₁) = p.snd (sl2StdBasis 1) • w₁ + p.snd (sl2StdBasis 2) • w₂ from
      congrArg Subtype.val this
    apply eProj.injective
    rw [map_add, map_smul, map_smul, eProj.apply_symm_apply, eProj.apply_symm_apply, heProj]
    ext j; fin_cases j <;> simp [proj]
  have hbr_w₁ : ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0), w₁.1⁆ = 0 := by
    let bw₁ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0), w₁.1⁆,
      hP₁_stab _ he0_H₁ w₁.1 w₁.2⟩
    suffices bw₁ = 0 from congrArg Subtype.val this
    apply eProj.injective; rw [map_zero, heProj]
    have hs : bw₁.1.snd = ⁅sl2StdBasis 0, w₁.1.snd⁆ := by ext q; simp [bw₁]
    rw [hw₁_snd, lie_sl2_dual 0 1] at hs; ext j; fin_cases j <;> simp [proj, hs]
  have hbr_w₂ : ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0), w₂.1⁆ = -w₁.1 := by
    let bw₂ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0), w₂.1⁆,
      hP₁_stab _ he0_H₁ w₂.1 w₂.2⟩
    suffices bw₂ = -w₁ from congrArg Subtype.val this
    apply eProj.injective; rw [map_neg, eProj.apply_symm_apply, heProj]
    have hs : bw₂.1.snd = ⁅sl2StdBasis 0, w₂.1.snd⁆ := by ext q; simp [bw₂]
    rw [hw₂_snd, lie_sl2_dual 0 2] at hs
    ext j; fin_cases j <;> simp [proj, hs, sl2DualStdBasis_def]
  let a := sl2StdBasis.repr w₁.1.fst 0
  have hw₁_fst : w₁.1.fst = a • sl2StdBasis 0 := by
    have hf := congrArg CotangentLieAlgebra.fst hbr_w₁
    rw [CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl,
      CotangentLieAlgebra.fst_zero] at hf
    conv_lhs at hf => rw [sl2_eq_sum_repr w₁.1.fst]
    have hr0 := congrArg (fun u ↦ sl2StdBasis.repr u 0) hf
    have hr2 := congrArg (fun u ↦ sl2StdBasis.repr u 2) hf
    simp only [lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02, smul_zero, zero_add, smul_neg,
      map_add, map_smul, map_neg, map_zero, sl2StdBasis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.single_apply,
      smul_eq_mul] at hr0 hr2
    norm_num at hr0 hr2
    have hc1 : sl2StdBasis.repr w₁.1.fst 1 = 0 := by linarith
    have hc2 : sl2StdBasis.repr w₁.1.fst 2 = 0 := by linarith
    simpa [hc1, hc2] using sl2_eq_sum_repr w₁.1.fst
  let b := sl2StdBasis.repr w₂.1.fst 0
  have hw₂_fst : w₂.1.fst = b • sl2StdBasis 0 + (a / 2) • sl2StdBasis 2 := by
    have hf := congrArg CotangentLieAlgebra.fst hbr_w₂
    rw [CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl, CotangentLieAlgebra.fst_neg,
      hw₁_fst] at hf
    conv_lhs at hf => rw [sl2_eq_sum_repr w₂.1.fst]
    have hr0 := congrArg (fun u ↦ sl2StdBasis.repr u 0) hf
    have hr2 := congrArg (fun u ↦ sl2StdBasis.repr u 2) hf
    simp only [lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02, smul_zero, zero_add, smul_neg,
      map_add, map_smul, map_neg, sl2StdBasis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.neg_apply, Finsupp.single_apply, smul_eq_mul] at hr0 hr2
    norm_num at hr0 hr2
    have hc1 : sl2StdBasis.repr w₂.1.fst 1 = 0 := by linarith
    have hc2 : sl2StdBasis.repr w₂.1.fst 2 = a / 2 := by linarith
    have h := sl2_eq_sum_repr w₂.1.fst; rwa [hc1, hc2, zero_smul, add_zero] at h
  have ha0 : a = 0 := by
    let u₁ : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
      ⟨(-a) • sl2StdBasis 1 - b • sl2StdBasis 2, sl2DualStdBasis 0⟩
    let u₂ : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
      ⟨(-(a / 2)) • sl2StdBasis 2, sl2DualStdBasis 2⟩
    have hu₁_H₁ : u₁ ∈ H₁ := by
      change u₁ ∈ H₁.toSubmodule; rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
      rw [hP₁_span p hp]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have m1 : M w₁.1 u₁ = 0 := by simp [M, u₁, hw₁_fst, hw₁_snd, sl2DualStdBasis_def]
      have m2 : M w₂.1 u₁ = 0 := by simp [M, u₁, hw₂_fst, hw₂_snd, sl2DualStdBasis_def]
      rw [m1, m2]; ring
    have hu₂_H₁ : u₂ ∈ H₁ := by
      change u₂ ∈ H₁.toSubmodule; rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
      rw [hP₁_span p hp]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have m1 : M w₁.1 u₂ = 0 := by simp [M, u₂, hw₁_fst, hw₁_snd, sl2DualStdBasis_def]
      have m2 : M w₂.1 u₂ = 0 := by simp [M, u₂, hw₂_fst, hw₂_snd, sl2DualStdBasis_def]
      rw [m1, m2]; ring
    have hbr_mem : ⁅u₁, u₂⁆ ∈ H₁.toSubmodule := H₁.lie_mem hu₁_H₁ hu₂_H₁
    rw [hH₁_orth, M.mem_orthogonal_iff] at hbr_mem
    have hm := hbr_mem w₁.1 w₁.2
    have hfst_br : (⁅u₁, u₂⁆).fst = (a ^ 2) • sl2StdBasis 1 := by
      change ⁅(-a) • sl2StdBasis 1 - b • sl2StdBasis 2, (-(a / 2)) • sl2StdBasis 2⁆ = _
      simp only [sub_lie, smul_lie, lie_smul, lie_self, lie_sl2_12, smul_zero, sub_zero, smul_smul]
      module
    have hsnd_br : (⁅u₁, u₂⁆).snd (sl2StdBasis 0) = -2 * a := by
      rw [CotangentLieAlgebra.snd_lie_apply]
      simp only [u₁, u₂, sub_lie, smul_lie, lie_sl2_10, lie_sl2_20, smul_neg, map_sub, map_neg,
        map_smul, sl2DualStdBasis_def, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul]
      norm_num; ring
    rw [CotangentLieAlgebra.metric_apply, hfst_br, hw₁_fst, hw₁_snd, map_smul, map_smul,
      hsnd_br] at hm
    simp [sl2DualStdBasis_def] at hm; nlinarith
  exact ⟨b, w₁, w₂, hP₁_span,
    CotangentLieAlgebra.ext (by simp [hw₁_fst, ha0]) (by simp [hw₁_snd]),
    CotangentLieAlgebra.ext (by simp [hw₂_fst, ha0]) hw₂_snd⟩

private lemma exists_autLift_of_e0_mem_sl2
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (F₁ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    (hdim : Module.finrank ℝ H = 4)
    (hdimK₁ : Module.finrank ℝ
      ((H.map (CotangentLieAlgebra.autLift F₁).toLieHom).comap
        (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (he0_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈
      H.map (CotangentLieAlgebra.autLift F₁).toLieHom) :
    ∃ F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
      let H' := H.map (CotangentLieAlgebra.autLift F).toLieHom
      H' = sl2FourDegE1 ∨ H' = sl2FourDegTwisted := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  have hM : IsQuadraticLieForm M := inferInstance
  let H₁ := H.map (CotangentLieAlgebra.autLift F₁).toLieHom
  have hdimH₁ : Module.finrank ℝ H₁ = 4 := by
    change Module.finrank ℝ
      (H.toSubmodule.map (CotangentLieAlgebra.autLift F₁).toLinearEquiv.toLinearMap) = 4
    rw [LinearEquiv.finrank_map_eq]; exact hdim
  obtain ⟨_, _, hH₁_orth⟩ := orth_four_props_sl2 H₁ hdimH₁
  obtain ⟨b, w₁, w₂, hP₁_span, hw₁_eq, hw₂_eq⟩ :=
    orth_basis_of_e0_mem_sl2 H₁ hdimH₁ hdimK₁ he0_H₁
  by_cases hb0 : b = 0
  · refine ⟨F₁, Or.inl ?_⟩
    have hw₂_inr : w₂.1 = CotangentLieAlgebra.inr (sl2DualStdBasis 2) :=
      CotangentLieAlgebra.ext (by simp [hw₂_eq, hb0]) (by simp [hw₂_eq])
    ext z; change z ∈ H₁.toSubmodule ↔ z.fst ∈ ℝ ∙ sl2StdBasis 0
    rw [hH₁_orth, M.mem_orthogonal_iff]
    constructor
    · intro hz
      have hz1 : sl2StdBasis.repr z.fst 1 = 0 := by
        have h := hz w₁.1 w₁.2; rw [hw₁_eq] at h; simpa [M, sl2DualStdBasis_def] using h
      have hz2 : sl2StdBasis.repr z.fst 2 = 0 := by
        have h := hz w₂.1 w₂.2; rw [hw₂_inr] at h; simpa [M, sl2DualStdBasis_def] using h
      rw [Submodule.mem_span_singleton]
      exact ⟨sl2StdBasis.repr z.fst 0, by simpa [hz1, hz2] using (sl2_eq_sum_repr z.fst).symm⟩
    · intro hz p hp
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
      rw [hP₁_span p hp, hw₁_eq, hw₂_inr]; simp [M, ← ht, sl2DualStdBasis_def]
  · let P : Matrix (Fin 2) (Fin 2) ℝ := !![b⁻¹, 0; 0, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![b, 0; 0, 1]
    have hPQ : P * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, hb0]
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, hb0]
    let F₂ := sl2ConjAut P Q hPQ hQP
    refine ⟨F₁.trans F₂, Or.inr ?_⟩
    have hF₂_e0 : F₂.symm (sl2StdBasis 0) = b • sl2StdBasis 0 := by
      apply sl2_ext_entries <;>
        simp [F₂, val_symm_sl2ConjAut, P, Q, sl2StdBasis_def, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two]
    have hF₂_e1 : F₂.symm (sl2StdBasis 1) = b⁻¹ • sl2StdBasis 1 := by
      apply sl2_ext_entries <;>
        simp [F₂, val_symm_sl2ConjAut, P, Q, sl2StdBasis_def, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two]
    have hF₂_e2 : F₂.symm (sl2StdBasis 2) = sl2StdBasis 2 := by
      apply sl2_ext_entries <;>
        simp [F₂, val_symm_sl2ConjAut, P, Q, sl2StdBasis_def, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Fin.sum_univ_two, hb0]
    ext z
    have hmap_iff : z ∈ H.map (CotangentLieAlgebra.autLift (F₁.trans F₂)).toLieHom ↔
        (CotangentLieAlgebra.autLift F₂).symm z ∈ H₁.toSubmodule := by
      change z ∈ H.map (CotangentLieAlgebra.autLift (F₁.trans F₂)).toLieHom ↔
        (CotangentLieAlgebra.autLift F₂).symm z ∈ H₁
      rw [mem_map_lieSubalgebra, mem_map_lieSubalgebra]
      constructor
      · rintro ⟨x, hx, hxF⟩
        exact ⟨x, hx, by rw [← hxF]; exact CotangentLieAlgebra.ext (by simp) (by ext q; simp)⟩
      · rintro ⟨x, hx, hxF⟩
        have hz_eq := congrArg (CotangentLieAlgebra.autLift F₂) hxF
        rw [LieEquiv.apply_symm_apply] at hz_eq
        exact ⟨x, hx, by rw [← hz_eq]; exact CotangentLieAlgebra.ext (by simp) (by ext q; simp)⟩
    change z ∈ H.map (CotangentLieAlgebra.autLift (F₁.trans F₂)).toLieHom ↔ z ∈ sl2FourDegTwisted
    rw [hmap_iff, hH₁_orth, M.mem_orthogonal_iff]
    let z' := (CotangentLieAlgebra.autLift F₂).symm z
    have hz'_fst : z'.fst = b • sl2StdBasis.repr z.fst 0 • sl2StdBasis 0 +
        b⁻¹ • sl2StdBasis.repr z.fst 1 • sl2StdBasis 1 +
        sl2StdBasis.repr z.fst 2 • sl2StdBasis 2 := by
      simp only [z', CotangentLieAlgebra.symm_autLift, CotangentLieAlgebra.fst_autLift]
      conv_lhs => rw [sl2_eq_sum_repr z.fst]
      simp only [map_add, map_smul, hF₂_e0, hF₂_e1, hF₂_e2, smul_smul]; module
    have hz'_snd0 : z'.snd (sl2StdBasis 0) = b⁻¹ * z.snd (sl2StdBasis 0) := by
      simp only [z', CotangentLieAlgebra.symm_autLift, CotangentLieAlgebra.snd_autLift_apply,
        LieEquiv.symm_symm]
      have hF₂0 : F₂ (sl2StdBasis 0) = b⁻¹ • sl2StdBasis 0 := by
        apply F₂.symm.injective; change F₂.symm (F₂ _) = F₂.symm _
        rw [F₂.symm_apply_apply, map_smul, hF₂_e0, smul_smul, inv_mul_cancel₀ hb0, one_smul]
      rw [hF₂0, map_smul, smul_eq_mul]
    constructor
    · intro hz
      have hm1 := hz w₁.1 w₁.2; have hm2 := hz w₂.1 w₂.2
      rw [hw₁_eq] at hm1; rw [hw₂_eq] at hm2
      have h1 : sl2StdBasis.repr z.fst 1 = 0 := by
        change M (CotangentLieAlgebra.inr (sl2DualStdBasis 1)) z' = 0 at hm1
        rw [CotangentLieAlgebra.metric_apply, hz'_fst] at hm1
        simpa [sl2DualStdBasis_def, hb0] using hm1
      have h2 : sl2StdBasis.repr z.fst 2 + b * (b⁻¹ * z.snd (sl2StdBasis 0)) = 0 := by
        simp only [M, CotangentLieAlgebra.metric_apply] at hm2
        rw [map_smul, hz'_snd0, smul_eq_mul] at hm2
        have hd2 : sl2DualStdBasis 2 z'.fst = sl2StdBasis.repr z.fst 2 := by
          simp [hz'_fst, sl2DualStdBasis_def]
        linarith
      rw [mul_inv_cancel_left₀ hb0] at h2; exact ⟨h1, h2⟩
    · rintro ⟨hz1, hz2⟩ p hp
      rw [hM.isSymm.eq p z', hP₁_span p hp, hw₁_eq, hw₂_eq]
      simp only [map_add, map_smul, smul_eq_mul]
      have hm1 : M z' (CotangentLieAlgebra.inr (sl2DualStdBasis 1)) = 0 := by
        simp [M, hz'_fst, hz1, sl2DualStdBasis_def]
      have hm2 : M z' ⟨b • sl2StdBasis 0, sl2DualStdBasis 2⟩ = 0 := by
        simp only [M, CotangentLieAlgebra.metric_apply]
        rw [map_smul, hz'_snd0, smul_eq_mul, mul_inv_cancel_left₀ hb0]
        have hd2 : sl2DualStdBasis 2 z'.fst = sl2StdBasis.repr z.fst 2 := by
          simp [hz'_fst, sl2DualStdBasis_def]
        linarith
      rw [hm1, hm2]; ring

private lemma orth_basis_of_e2_mem_sl2
    (H₁ : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdimH₁ : Module.finrank ℝ H₁ = 4)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (he2_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ H₁) :
    ∃ (a b : ℝ) (w₁ w₂ : (CotangentLieAlgebra.metric ℝ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule),
      (∀ p ∈ (CotangentLieAlgebra.metric ℝ
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule,
        p = p.snd (sl2StdBasis 0) • w₁.1 + p.snd (sl2StdBasis 1) • w₂.1) ∧
      w₁.1.snd = sl2DualStdBasis 0 ∧ w₂.1.snd = sl2DualStdBasis 1 ∧
      w₁.1.fst = a • sl2StdBasis 1 ∧ w₂.1.fst = b • sl2StdBasis 0 := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  let P₁ := M.orthogonal H₁.toSubmodule
  obtain ⟨hdimP₁, hP₁_stab, _⟩ := orth_four_props_sl2 H₁ hdimH₁
  let proj : P₁ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun p := ![p.1.snd (sl2StdBasis 0), p.1.snd (sl2StdBasis 1)]
      map_add' _ _ := by ext j; fin_cases j <;> simp
      map_smul' _ _ := by ext j; fin_cases j <;> simp }
  let eProj : P₁ ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    orth_proj_equiv_sl2 H₁ hdimH₁ hdimK₁ hdimP₁ proj fun p hp ↦
      ⟨congrFun hp 0, congrFun hp 1, by simpa [M] using (M.mem_orthogonal_iff.mp p.2) _ he2_H₁⟩
  have heProj : ∀ q : P₁, eProj q = proj q := fun _ ↦ rfl
  let w₁ := eProj.symm ![1, 0]
  let w₂ := eProj.symm ![0, 1]
  have hw₁_snd : w₁.1.snd = sl2DualStdBasis 0 := by
    have hp : eProj w₁ = ![1, 0] := eProj.apply_symm_apply ![1, 0]
    have hp0 : w₁.1.snd (sl2StdBasis 0) = 1 := congrFun hp 0
    have hp1 : w₁.1.snd (sl2StdBasis 1) = 0 := congrFun hp 1
    have hp2 : w₁.1.snd (sl2StdBasis 2) = 0 := by
      simpa [M] using (M.mem_orthogonal_iff.mp w₁.2) _ he2_H₁
    rw [sl2Dual_eq_sum w₁.1.snd, hp0, hp1, hp2]; simp
  have hw₂_snd : w₂.1.snd = sl2DualStdBasis 1 := by
    have hp : eProj w₂ = ![0, 1] := eProj.apply_symm_apply ![0, 1]
    have hp0 : w₂.1.snd (sl2StdBasis 0) = 0 := congrFun hp 0
    have hp1 : w₂.1.snd (sl2StdBasis 1) = 1 := congrFun hp 1
    have hp2 : w₂.1.snd (sl2StdBasis 2) = 0 := by
      simpa [M] using (M.mem_orthogonal_iff.mp w₂.2) _ he2_H₁
    rw [sl2Dual_eq_sum w₂.1.snd, hp0, hp1, hp2]; simp
  have hP₁_span : ∀ p ∈ P₁, p = p.snd (sl2StdBasis 0) • w₁.1 + p.snd (sl2StdBasis 1) • w₂.1 := by
    intro p hp
    suffices (⟨p, hp⟩ : P₁) = p.snd (sl2StdBasis 0) • w₁ + p.snd (sl2StdBasis 1) • w₂ from
      congrArg Subtype.val this
    apply eProj.injective
    rw [map_add, map_smul, map_smul, eProj.apply_symm_apply, eProj.apply_symm_apply, heProj]
    ext j; fin_cases j <;> simp [proj]
  have hbr_w₁ : ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₁.1⁆ = -((2 : ℝ) • w₁.1) := by
    let bw₁ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₁.1⁆,
      hP₁_stab _ he2_H₁ w₁.1 w₁.2⟩
    suffices bw₁ = -((2 : ℝ) • w₁) from congrArg Subtype.val this
    apply eProj.injective; rw [map_neg, map_smul, eProj.apply_symm_apply, heProj]
    have hs : bw₁.1.snd = ⁅sl2StdBasis 2, w₁.1.snd⁆ := by ext q; simp [bw₁]
    rw [hw₁_snd, lie_sl2_dual 2 0] at hs
    ext j; fin_cases j <;> simp [proj, hs, sl2DualStdBasis_def]
  have hbr_w₂ : ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₂.1⁆ = (2 : ℝ) • w₂.1 := by
    let bw₂ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₂.1⁆,
      hP₁_stab _ he2_H₁ w₂.1 w₂.2⟩
    suffices bw₂ = (2 : ℝ) • w₂ from congrArg Subtype.val this
    apply eProj.injective; rw [map_smul, eProj.apply_symm_apply, heProj]
    have hs : bw₂.1.snd = ⁅sl2StdBasis 2, w₂.1.snd⁆ := by ext q; simp [bw₂]
    rw [hw₂_snd, lie_sl2_dual 2 1] at hs
    ext j; fin_cases j <;> simp [proj, hs, sl2DualStdBasis_def]
  let a := sl2StdBasis.repr w₁.1.fst 1
  have hw₁_fst : w₁.1.fst = a • sl2StdBasis 1 := by
    have hf := congrArg CotangentLieAlgebra.fst hbr_w₁
    rw [CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl,
      CotangentLieAlgebra.fst_neg, CotangentLieAlgebra.fst_smul] at hf
    conv_lhs at hf => rw [sl2_eq_sum_repr w₁.1.fst]
    conv_rhs at hf => rw [sl2_eq_sum_repr w₁.1.fst]
    have hr0 := congrArg (fun u ↦ sl2StdBasis.repr u 0) hf
    have hr2 := congrArg (fun u ↦ sl2StdBasis.repr u 2) hf
    simp only [lie_add, lie_smul, lie_self, lie_sl2_20, lie_sl2_21, smul_zero, add_zero, smul_neg,
      smul_add, smul_smul, map_add, map_smul, map_neg, sl2StdBasis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, smul_eq_mul] at hr0 hr2
    norm_num at hr0 hr2
    have hc0 : sl2StdBasis.repr w₁.1.fst 0 = 0 := by linarith
    have hc2 : sl2StdBasis.repr w₁.1.fst 2 = 0 := by linarith
    simpa [hc0, hc2] using sl2_eq_sum_repr w₁.1.fst
  let b := sl2StdBasis.repr w₂.1.fst 0
  have hw₂_fst : w₂.1.fst = b • sl2StdBasis 0 := by
    have hf := congrArg CotangentLieAlgebra.fst hbr_w₂
    rw [CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl,
      CotangentLieAlgebra.fst_smul] at hf
    conv_lhs at hf => rw [sl2_eq_sum_repr w₂.1.fst]
    conv_rhs at hf => rw [sl2_eq_sum_repr w₂.1.fst]
    have hr1 := congrArg (fun u ↦ sl2StdBasis.repr u 1) hf
    have hr2 := congrArg (fun u ↦ sl2StdBasis.repr u 2) hf
    simp only [lie_add, lie_smul, lie_self, lie_sl2_20, lie_sl2_21, smul_zero, add_zero, smul_neg,
      smul_add, smul_smul, map_add, map_smul, map_neg, sl2StdBasis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, smul_eq_mul] at hr1 hr2
    norm_num at hr1 hr2
    have hc1 : sl2StdBasis.repr w₂.1.fst 1 = 0 := by linarith
    have hc2 : sl2StdBasis.repr w₂.1.fst 2 = 0 := by linarith
    simpa [hc1, hc2] using sl2_eq_sum_repr w₂.1.fst
  exact ⟨a, b, w₁, w₂, hP₁_span, hw₁_snd, hw₂_snd, hw₁_fst, hw₂_fst⟩

private lemma eq_sl2FourDegE3_of_e2_mem_sl2
    (H₁ : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdimH₁ : Module.finrank ℝ H₁ = 4)
    (hdegH₁ : H₁.toSubmodule ⊓ (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule ≠ ⊥)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (he2_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ H₁) :
    H₁ = sl2FourDegE3 := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  have hM : IsQuadraticLieForm M := inferInstance
  obtain ⟨_, _, hH₁_orth⟩ := orth_four_props_sl2 H₁ hdimH₁
  obtain ⟨a, b, ⟨w₁, hw₁_mem⟩, ⟨w₂, hw₂_mem⟩, hP₁_span, hw₁_snd, hw₂_snd, hw₁_fst, hw₂_fst⟩ :=
    orth_basis_of_e2_mem_sl2 H₁ hdimH₁ hdimK₁ he2_H₁
  dsimp only at hP₁_span hw₁_snd hw₂_snd hw₁_fst hw₂_fst
  have hMw11 : M w₁ w₁ = 0 := by simp [M, hw₁_fst, hw₁_snd, sl2DualStdBasis_def]
  have hMw22 : M w₂ w₂ = 0 := by simp [M, hw₂_fst, hw₂_snd, sl2DualStdBasis_def]
  have hMw12 : M w₁ w₂ = a + b := by
    simp [M, hw₁_fst, hw₁_snd, hw₂_fst, hw₂_snd, sl2DualStdBasis_def]; ring
  have hab0 : a + b = 0 := by
    obtain ⟨z, ⟨hzH, hzP⟩, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdegH₁
    have hz_eq := hP₁_span z hzP
    have hne_c : z.snd (sl2StdBasis 0) ≠ 0 ∨ z.snd (sl2StdBasis 1) ≠ 0 := by
      by_contra! hall
      exact hz_ne (by rw [hz_eq, hall.1, hall.2, zero_smul, zero_smul, add_zero])
    have hm1 : M z w₁ = 0 := (M.mem_orthogonal_iff.mp hw₁_mem) z hzH
    have hm2 : M z w₂ = 0 := (M.mem_orthogonal_iff.mp hw₂_mem) z hzH
    rw [hz_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hM.isSymm.eq w₂ w₁, hMw11,
      hMw12, mul_zero, zero_add] at hm1
    rw [hz_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hMw12, hMw22, mul_zero, add_zero] at hm2
    rcases hne_c with hc0 | hc1
    · exact (mul_eq_zero.mp hm2).resolve_left hc0
    · exact (mul_eq_zero.mp hm1).resolve_left hc1
  have hb_eq : b = -a := by linarith
  have ha0 : a = 0 := by
    have hw₁_H₁ : w₁ ∈ H₁ := by
      change w₁ ∈ H₁.toSubmodule; rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
      rw [hP₁_span p hp, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hM.isSymm.eq w₂ w₁, hMw11, hMw12, hab0]
      simp
    have he3s_H₁ : CotangentLieAlgebra.inr (sl2DualStdBasis 2) ∈ H₁ := by
      change CotangentLieAlgebra.inr (sl2DualStdBasis 2) ∈ H₁.toSubmodule
      rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp; rw [hP₁_span p hp]
      simp [M, hw₁_fst, hw₂_fst, sl2DualStdBasis_def]
    have hbr_mem : ⁅CotangentLieAlgebra.inr (sl2DualStdBasis 2), w₁⁆ ∈ H₁.toSubmodule :=
      H₁.lie_mem he3s_H₁ hw₁_H₁
    rw [hH₁_orth, M.mem_orthogonal_iff] at hbr_mem
    have hm := hbr_mem w₂ hw₂_mem
    have hbr_eq : ⁅CotangentLieAlgebra.inr (sl2DualStdBasis 2), w₁⁆ =
        CotangentLieAlgebra.inr ((-a) • sl2DualStdBasis 0) := by
      refine CotangentLieAlgebra.ext (by simp) ?_
      have hs : (⁅CotangentLieAlgebra.inr (sl2DualStdBasis 2), w₁⁆).snd =
          -⁅w₁.fst, sl2DualStdBasis 2⁆ := by ext q; simp
      rw [hs, CotangentLieAlgebra.snd_inr, hw₁_fst, smul_lie, lie_sl2_dual 1 2]; module
    rw [hbr_eq] at hm; simp [M, hw₂_fst, hb_eq, sl2DualStdBasis_def] at hm; nlinarith
  have hw₁_eq : w₁ = CotangentLieAlgebra.inr (sl2DualStdBasis 0) :=
    CotangentLieAlgebra.ext (by simp [hw₁_fst, ha0]) (by simp [hw₁_snd])
  have hw₂_eq : w₂ = CotangentLieAlgebra.inr (sl2DualStdBasis 1) :=
    CotangentLieAlgebra.ext (by simp [hw₂_fst, hb_eq, ha0]) (by simp [hw₂_snd])
  ext z; change z ∈ H₁.toSubmodule ↔ z.fst ∈ ℝ ∙ sl2StdBasis 2
  rw [hH₁_orth, M.mem_orthogonal_iff]
  constructor
  · intro hz
    have hz0 : sl2StdBasis.repr z.fst 0 = 0 := by
      have h := hz w₁ hw₁_mem; rw [hw₁_eq] at h; simpa [M, sl2DualStdBasis_def] using h
    have hz1 : sl2StdBasis.repr z.fst 1 = 0 := by
      have h := hz w₂ hw₂_mem; rw [hw₂_eq] at h; simpa [M, sl2DualStdBasis_def] using h
    rw [Submodule.mem_span_singleton]
    exact ⟨sl2StdBasis.repr z.fst 2, by simpa [hz0, hz1] using (sl2_eq_sum_repr z.fst).symm⟩
  · intro hz p hp
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
    rw [hP₁_span p hp, hw₁_eq, hw₂_eq]; simp [M, ← ht, sl2DualStdBasis_def]

private lemma orth_basis_of_g0_mem_sl2
    (H₁ : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdimH₁ : Module.finrank ℝ H₁ = 4)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (hg₀_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0 - sl2StdBasis 1) ∈ H₁) :
    ∃ (p₀ q₀ : ℝ) (w₁ w₂ : (CotangentLieAlgebra.metric ℝ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule),
      (∀ p ∈ (CotangentLieAlgebra.metric ℝ
          (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule,
        p = p.snd (sl2StdBasis 0) • w₁.1 + p.snd (sl2StdBasis 2) • w₂.1) ∧
      w₁.1.snd = sl2DualStdBasis 0 + sl2DualStdBasis 1 ∧ w₂.1.snd = sl2DualStdBasis 2 ∧
      w₁.1.fst = p₀ • (sl2StdBasis 0 + sl2StdBasis 1) + q₀ • sl2StdBasis 2 ∧
      w₂.1.fst = (-(q₀ / 2)) • (sl2StdBasis 0 + sl2StdBasis 1) + (p₀ / 2) • sl2StdBasis 2 := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  let P₁ := M.orthogonal H₁.toSubmodule
  obtain ⟨hdimP₁, hP₁_stab, _⟩ := orth_four_props_sl2 H₁ hdimH₁
  let g₀ := sl2StdBasis 0 - sl2StdBasis 1
  let proj : P₁ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun p := ![p.1.snd (sl2StdBasis 0), p.1.snd (sl2StdBasis 2)]
      map_add' _ _ := by ext j; fin_cases j <;> simp
      map_smul' _ _ := by ext j; fin_cases j <;> simp }
  have hp_eq_01 : ∀ p ∈ P₁, p.snd (sl2StdBasis 1) = p.snd (sl2StdBasis 0) := by
    intro p hp; have hm := (M.mem_orthogonal_iff.mp hp) _ hg₀_H₁
    rw [CotangentLieAlgebra.metric_apply] at hm; simp at hm; linarith
  let eProj : P₁ ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    orth_proj_equiv_sl2 H₁ hdimH₁ hdimK₁ hdimP₁ proj fun p hp ↦
      ⟨congrFun hp 0, (hp_eq_01 p.1 p.2).trans (congrFun hp 0), congrFun hp 1⟩
  have heProj : ∀ q : P₁, eProj q = proj q := fun _ ↦ rfl
  let w₁ := eProj.symm ![1, 0]
  let w₂ := eProj.symm ![0, 1]
  have hw₁_snd : w₁.1.snd = sl2DualStdBasis 0 + sl2DualStdBasis 1 := by
    have hp : eProj w₁ = ![1, 0] := eProj.apply_symm_apply ![1, 0]
    have hp0 : w₁.1.snd (sl2StdBasis 0) = 1 := congrFun hp 0
    have hp1 : w₁.1.snd (sl2StdBasis 1) = 1 := (hp_eq_01 w₁.1 w₁.2).trans hp0
    have hp2 : w₁.1.snd (sl2StdBasis 2) = 0 := congrFun hp 1
    rw [sl2Dual_eq_sum w₁.1.snd, hp0, hp1, hp2]; simp
  have hw₂_snd : w₂.1.snd = sl2DualStdBasis 2 := by
    have hp : eProj w₂ = ![0, 1] := eProj.apply_symm_apply ![0, 1]
    have hp0 : w₂.1.snd (sl2StdBasis 0) = 0 := congrFun hp 0
    have hp1 : w₂.1.snd (sl2StdBasis 1) = 0 := (hp_eq_01 w₂.1 w₂.2).trans hp0
    have hp2 : w₂.1.snd (sl2StdBasis 2) = 1 := congrFun hp 1
    rw [sl2Dual_eq_sum w₂.1.snd, hp0, hp1, hp2]; simp
  have hP₁_span : ∀ p ∈ P₁, p = p.snd (sl2StdBasis 0) • w₁.1 + p.snd (sl2StdBasis 2) • w₂.1 := by
    intro p hp
    suffices (⟨p, hp⟩ : P₁) = p.snd (sl2StdBasis 0) • w₁ + p.snd (sl2StdBasis 2) • w₂ from
      congrArg Subtype.val this
    apply eProj.injective
    rw [map_add, map_smul, map_smul, eProj.apply_symm_apply, eProj.apply_symm_apply, heProj]
    ext j; fin_cases j <;> simp [proj]
  have hbr_w₁ : ⁅CotangentLieAlgebra.inl (K := ℝ) g₀, w₁.1⁆ = (4 : ℝ) • w₂.1 := by
    let bw₁ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) g₀, w₁.1⁆, hP₁_stab _ hg₀_H₁ w₁.1 w₁.2⟩
    suffices bw₁ = (4 : ℝ) • w₂ from congrArg Subtype.val this
    apply eProj.injective; rw [map_smul, eProj.apply_symm_apply, heProj]
    have hs : bw₁.1.snd = ⁅g₀, w₁.1.snd⁆ := by ext q; simp [bw₁]
    have hcalc : ⁅g₀, sl2DualStdBasis 0 + sl2DualStdBasis 1⁆ = (4 : ℝ) • sl2DualStdBasis 2 := by
      simp only [g₀, sub_lie, lie_add, lie_sl2_dual 0 0, lie_sl2_dual 0 1,
        lie_sl2_dual 1 0, lie_sl2_dual 1 1]; module
    rw [hw₁_snd, hcalc] at hs; ext j; fin_cases j <;> simp [proj, hs, sl2DualStdBasis_def]
  have hbr_w₂ : ⁅CotangentLieAlgebra.inl (K := ℝ) g₀, w₂.1⁆ = -w₁.1 := by
    let bw₂ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) g₀, w₂.1⁆, hP₁_stab _ hg₀_H₁ w₂.1 w₂.2⟩
    suffices bw₂ = -w₁ from congrArg Subtype.val this
    apply eProj.injective; rw [map_neg, eProj.apply_symm_apply, heProj]
    have hs : bw₂.1.snd = ⁅g₀, w₂.1.snd⁆ := by ext q; simp [bw₂]
    have hcalc : ⁅g₀, sl2DualStdBasis 2⁆ = -(sl2DualStdBasis 0 + sl2DualStdBasis 1) := by
      simp only [g₀, sub_lie, lie_sl2_dual 0 2, lie_sl2_dual 1 2]; module
    rw [hw₂_snd, hcalc] at hs; ext j; fin_cases j <;> simp [proj, hs, sl2DualStdBasis_def]
  let p₀ := sl2StdBasis.repr w₁.1.fst 0
  let q₀ := sl2StdBasis.repr w₁.1.fst 2
  have hfst_rel : sl2StdBasis.repr w₁.1.fst 1 = p₀ ∧
      w₂.1.fst = (-(q₀ / 2)) • (sl2StdBasis 0 + sl2StdBasis 1) + (p₀ / 2) • sl2StdBasis 2 := by
    have hf1 := congrArg CotangentLieAlgebra.fst hbr_w₁
    have hf2 := congrArg CotangentLieAlgebra.fst hbr_w₂
    rw [CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl,
      CotangentLieAlgebra.fst_smul] at hf1
    rw [CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl,
      CotangentLieAlgebra.fst_neg] at hf2
    have hw₂_from_1 : w₂.1.fst = (1 / 4 : ℝ) • ⁅g₀, w₁.1.fst⁆ := by rw [hf1, smul_smul]; norm_num
    have hg_w₁ : ⁅g₀, w₁.1.fst⁆ = (-2 * q₀) • (sl2StdBasis 0 + sl2StdBasis 1) +
        (p₀ + sl2StdBasis.repr w₁.1.fst 1) • sl2StdBasis 2 := by
      change ⁅sl2StdBasis 0 - sl2StdBasis 1, w₁.1.fst⁆ =
        (-2 * sl2StdBasis.repr w₁.1.fst 2) • (sl2StdBasis 0 + sl2StdBasis 1) +
        (sl2StdBasis.repr w₁.1.fst 0 + sl2StdBasis.repr w₁.1.fst 1) • sl2StdBasis 2
      conv_lhs => rw [sl2_eq_sum_repr w₁.1.fst]
      simp only [sub_lie, lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02, lie_sl2_10,
        lie_sl2_12]; module
    rw [hw₂_from_1, hg_w₁] at hf2
    have hr0 := congrArg (fun u ↦ sl2StdBasis.repr u 0) hf2
    have hr1 := congrArg (fun u ↦ sl2StdBasis.repr u 1) hf2
    simp only [g₀, sub_lie, lie_smul, lie_add, lie_self, lie_sl2_01, lie_sl2_02, lie_sl2_10,
      lie_sl2_12, map_sub, map_smul, map_add, map_neg, map_zero, sl2StdBasis.repr_self,
      Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, Finsupp.single_apply, smul_eq_mul] at hr0 hr1
    norm_num at hr0 hr1
    have hp_eq : sl2StdBasis.repr w₁.1.fst 1 = p₀ := by
      linarith [show p₀ = sl2StdBasis.repr w₁.1.fst 0 from rfl]
    exact ⟨hp_eq, by rw [hw₂_from_1, hg_w₁, hp_eq]; module⟩
  have hw₁_fst : w₁.1.fst = p₀ • (sl2StdBasis 0 + sl2StdBasis 1) + q₀ • sl2StdBasis 2 := by
    have h := sl2_eq_sum_repr w₁.1.fst; rw [hfst_rel.1] at h
    change w₁.1.fst = p₀ • sl2StdBasis 0 + p₀ • sl2StdBasis 1 + q₀ • sl2StdBasis 2 at h
    rw [h]; module
  exact ⟨p₀, q₀, w₁, w₂, hP₁_span, hw₁_snd, hw₂_snd, hw₁_fst, hfst_rel.2⟩

private lemma eq_sl2FourDegElliptic_of_g0_mem_sl2
    (H₁ : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdimH₁ : Module.finrank ℝ H₁ = 4)
    (hdegH₁ : H₁.toSubmodule ⊓ (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H₁.toSubmodule ≠ ⊥)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (hg₀_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0 - sl2StdBasis 1) ∈ H₁) :
    H₁ = sl2FourDegElliptic := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  have hM : IsQuadraticLieForm M := inferInstance
  let g₀ := sl2StdBasis 0 - sl2StdBasis 1
  obtain ⟨_, _, hH₁_orth⟩ := orth_four_props_sl2 H₁ hdimH₁
  obtain ⟨p₀, q₀, ⟨w₁, hw₁_mem⟩, ⟨w₂, hw₂_mem⟩, hP₁_span, hw₁_snd, hw₂_snd, hw₁_fst, hw₂_fst⟩ :=
    orth_basis_of_g0_mem_sl2 H₁ hdimH₁ hdimK₁ hg₀_H₁
  dsimp only at hP₁_span hw₁_snd hw₂_snd hw₁_fst hw₂_fst
  have hMw11 : M w₁ w₁ = 4 * p₀ := by
    simp [M, hw₁_fst, hw₁_snd, sl2DualStdBasis_def]; ring
  have hMw22 : M w₂ w₂ = p₀ := by
    simp [M, hw₂_fst, hw₂_snd, sl2DualStdBasis_def]
  have hMw12 : M w₁ w₂ = 0 := by
    simp [M, hw₁_fst, hw₁_snd, hw₂_fst, hw₂_snd, sl2DualStdBasis_def]; ring
  have hp0_zero : p₀ = 0 := by
    obtain ⟨z, ⟨hzH, hzP⟩, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdegH₁
    have hz_eq := hP₁_span z hzP
    have hne_c : z.snd (sl2StdBasis 0) ≠ 0 ∨ z.snd (sl2StdBasis 2) ≠ 0 := by
      by_contra! hall
      exact hz_ne (by rw [hz_eq, hall.1, hall.2, zero_smul, zero_smul, add_zero])
    have hm1 : M z w₁ = 0 := (M.mem_orthogonal_iff.mp hw₁_mem) z hzH
    have hm2 : M z w₂ = 0 := (M.mem_orthogonal_iff.mp hw₂_mem) z hzH
    rw [hz_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hM.isSymm.eq w₂ w₁, hMw11,
      hMw12, mul_zero, add_zero] at hm1
    rw [hz_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hMw12, hMw22, mul_zero, zero_add] at hm2
    rcases hne_c with hc0 | hc2
    · nlinarith [(mul_eq_zero.mp hm1).resolve_left hc0]
    · exact (mul_eq_zero.mp hm2).resolve_left hc2
  have hq0_zero : q₀ = 0 := by
    have hw₁_H₁ : w₁ ∈ H₁ := by
      change w₁ ∈ H₁.toSubmodule; rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
      rw [hP₁_span p hp, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hM.isSymm.eq w₂ w₁, hMw11, hMw12,
        hp0_zero]; simp
    let u₂ : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
      CotangentLieAlgebra.inr (sl2DualStdBasis 0 - sl2DualStdBasis 1)
    have hu₂_H₁ : u₂ ∈ H₁ := by
      change u₂ ∈ H₁.toSubmodule; rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
      rw [hP₁_span p hp]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have m1 : M w₁ u₂ = 0 := by simp [M, u₂, hw₁_fst, hp0_zero, sl2DualStdBasis_def]
      have m2 : M w₂ u₂ = 0 := by simp [M, u₂, hw₂_fst, hp0_zero, sl2DualStdBasis_def]
      rw [m1, m2]; ring
    have hbr_mem : ⁅u₂, w₁⁆ ∈ H₁.toSubmodule := H₁.lie_mem hu₂_H₁ hw₁_H₁
    rw [hH₁_orth, M.mem_orthogonal_iff] at hbr_mem
    have hm := hbr_mem w₂ hw₂_mem
    have hbr_eq : ⁅u₂, w₁⁆ =
        CotangentLieAlgebra.inr ((2 * q₀) • (sl2DualStdBasis 0 + sl2DualStdBasis 1)) := by
      refine CotangentLieAlgebra.ext (by simp [u₂]) ?_
      have hs : (⁅u₂, w₁⁆).snd = -⁅w₁.fst, sl2DualStdBasis 0 - sl2DualStdBasis 1⁆ := by
        ext q; simp [u₂]; ring
      rw [hs, CotangentLieAlgebra.snd_inr, hw₁_fst, hp0_zero, zero_smul, zero_add, smul_lie,
        lie_sub, lie_sl2_dual 2 0, lie_sl2_dual 2 1]; module
    rw [hbr_eq] at hm; simp [M, hw₂_fst, hp0_zero, sl2DualStdBasis_def] at hm; nlinarith
  have hw₁_eq : w₁ = CotangentLieAlgebra.inr (sl2DualStdBasis 0 + sl2DualStdBasis 1) :=
    CotangentLieAlgebra.ext (by simp [hw₁_fst, hp0_zero, hq0_zero]) (by simp [hw₁_snd])
  have hw₂_eq : w₂ = CotangentLieAlgebra.inr (sl2DualStdBasis 2) :=
    CotangentLieAlgebra.ext (by simp [hw₂_fst, hp0_zero, hq0_zero]) (by simp [hw₂_snd])
  ext z; change z ∈ H₁.toSubmodule ↔ z.fst ∈ ℝ ∙ g₀
  rw [hH₁_orth, M.mem_orthogonal_iff]
  constructor
  · intro hz
    have hz01 : sl2StdBasis.repr z.fst 0 + sl2StdBasis.repr z.fst 1 = 0 := by
      have h := hz w₁ hw₁_mem; rw [hw₁_eq] at h; simpa [M, sl2DualStdBasis_def] using h
    have hz2 : sl2StdBasis.repr z.fst 2 = 0 := by
      have h := hz w₂ hw₂_mem; rw [hw₂_eq] at h; simpa [M, sl2DualStdBasis_def] using h
    rw [Submodule.mem_span_singleton]
    refine ⟨sl2StdBasis.repr z.fst 0, ?_⟩
    have hz1 : sl2StdBasis.repr z.fst 1 = -(sl2StdBasis.repr z.fst 0) := by linarith
    have h := (sl2_eq_sum_repr z.fst).symm
    rw [hz1, hz2, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h; exact h
  · intro hz p hp
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
    rw [hP₁_span p hp, hw₁_eq, hw₂_eq]; simp [M, g₀, ← ht, sl2DualStdBasis_def]

/-- Repaired complete classification of 4-dimensional degenerate Lie subalgebras of `T*𝔰𝔩(2, ℝ)`:
every 4-dimensional degenerate Lie subalgebra `H` is mapped by `T*F` for some `F ∈ Aut(𝔰𝔩(2, ℝ))`
onto one of the five canonical subalgebras `sl2FourDegE1`, `sl2FourDegTwisted`, `sl2FourDegE3`,
`sl2FourDegElliptic`, or `sl2FourDegSplit`. -/
theorem exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSl2
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdim : Module.finrank ℝ H = 4)
    (hdeg : H.toSubmodule ⊓ (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H.toSubmodule ≠ ⊥) :
    ∃ F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
      let H' := H.map (CotangentLieAlgebra.autLift F).toLieHom
      H' = sl2FourDegE1 ∨ H' = sl2FourDegTwisted ∨ H' = sl2FourDegE3 ∨
        H' = sl2FourDegElliptic ∨ H' = sl2FourDegSplit := by
  let G := CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  let K₀ := H.comap (CotangentLieAlgebra.inl (K := ℝ))
  have hK₀_ne_top : K₀ ≠ ⊤ :=
    CotangentLieAlgebra.comap_inl_ne_top_of_finrank_between H
      (by rw [finrank_sl2Real, hdim]; decide) (by rw [finrank_sl2Real, hdim]; decide)
  have hdimK₀_lt : Module.finrank ℝ K₀ < 3 := by
    have hlt : K₀.toSubmodule < ⊤ := lt_top_iff_ne_top.mpr fun ht ↦
      hK₀_ne_top (by ext x; exact SetLike.ext_iff.mp ht x)
    have hf := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_top, finrank_sl2Real] at hf
  let sndRes : H →ₗ[ℝ] Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
    { toFun z := z.1.snd, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let eKer : K₀ ≃ₗ[ℝ] LinearMap.ker sndRes :=
    { toFun u := ⟨⟨CotangentLieAlgebra.inl u.1, u.2⟩, by simp [sndRes]⟩
      map_add' u v := Subtype.ext (Subtype.ext (map_add _ u.1 v.1))
      map_smul' c u := Subtype.ext (Subtype.ext (map_smul _ c u.1))
      invFun z := ⟨z.1.1.fst, by
        have hz0 : z.1.1.snd = 0 := z.2
        have heq : CotangentLieAlgebra.inl z.1.1.fst = z.1.1 :=
          CotangentLieAlgebra.ext (by simp) (by simp [hz0])
        change CotangentLieAlgebra.inl z.1.1.fst ∈ H
        rw [heq]; exact z.1.2⟩
      left_inv u := Subtype.ext (by simp)
      right_inv z := Subtype.ext (Subtype.ext (CotangentLieAlgebra.ext (by simp)
        (by simp [show z.1.1.snd = 0 from z.2]))) }
  have hrk := LinearMap.finrank_range_add_finrank_ker sndRes
  have hrng_le : Module.finrank ℝ (LinearMap.range sndRes) ≤ 3 :=
    (Submodule.finrank_le _).trans (by rw [Subspace.dual_finrank_eq, finrank_sl2Real])
  have hK₀_cases : Module.finrank ℝ K₀ = 2 ∨ Module.finrank ℝ K₀ = 1 := by
    have hk := eKer.finrank_eq
    omega
  rcases hK₀_cases with hdim2 | hdim1
  · obtain ⟨F, hF⟩ := exists_aut_sl2_two_dim_subalg K₀ hdim2
    refine ⟨F, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    let H' := H.map (CotangentLieAlgebra.autLift F).toLieHom
    have hdimH' : Module.finrank ℝ H' = 4 := by
      change Module.finrank ℝ
        (H.toSubmodule.map (CotangentLieAlgebra.autLift F).toLinearEquiv.toLinearMap) = 4
      rw [LinearEquiv.finrank_map_eq]; exact hdim
    have hcomapH' : H'.comap (CotangentLieAlgebra.inl (K := ℝ)) = sl2BorelSubalg := by
      rw [← hF]
      ext u
      change CotangentLieAlgebra.inl u ∈ H' ↔ u ∈ K₀.map F.toLieHom
      rw [mem_map_lieSubalgebra, mem_map_lieSubalgebra]
      constructor
      · rintro ⟨z, hz, hzF⟩
        have hz_snd : z.snd = 0 := by ext q; simpa using congrArg (fun p : G ↦ p.snd (F q)) hzF
        refine ⟨z.fst, ?_, by simpa using congrArg CotangentLieAlgebra.fst hzF⟩
        have heq : CotangentLieAlgebra.inl z.fst = z :=
          CotangentLieAlgebra.ext (by simp) (by simp [hz_snd])
        change CotangentLieAlgebra.inl z.fst ∈ H; rw [heq]; exact hz
      · rintro ⟨x, hx, hxF⟩
        exact ⟨CotangentLieAlgebra.inl x, hx,
          CotangentLieAlgebra.ext (by simpa using hxF) (by ext q; simp)⟩
    exact eq_sl2FourDegSplit_of_borel_comap H' hdimH' hcomapH'
  · let bK : Module.Basis (Fin 1) ℝ K₀ := (Module.finBasis ℝ K₀).reindex (finCongr hdim1)
    have hbK_ne : (bK 0).1 ≠ 0 := fun h ↦ bK.ne_zero 0 (Subtype.ext h)
    obtain ⟨F₁, c, hc, hF₁⟩ := exists_aut_sl2_one_dim hbK_ne
    let H₁ := H.map (CotangentLieAlgebra.autLift F₁).toLieHom
    have hdimH₁ : Module.finrank ℝ H₁ = 4 := by
      change Module.finrank ℝ
        (H.toSubmodule.map (CotangentLieAlgebra.autLift F₁).toLinearEquiv.toLinearMap) = 4
      rw [LinearEquiv.finrank_map_eq]; exact hdim
    have hdegH₁ : H₁.toSubmodule ⊓ M.orthogonal H₁.toSubmodule ≠ ⊥ :=
      (CotangentLieAlgebra.map_autLift_degenerate_iff F₁ H.toSubmodule).mpr hdeg
    have hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1 := by
      have heq : (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))).toSubmodule =
          K₀.toSubmodule.map F₁.toLinearEquiv.toLinearMap := by
        ext u
        change CotangentLieAlgebra.inl u ∈ H₁ ↔ u ∈ K₀.toSubmodule.map F₁.toLinearEquiv.toLinearMap
        rw [mem_map_lieSubalgebra, Submodule.mem_map]
        constructor
        · rintro ⟨z, hz, hzF⟩
          have hz_snd : z.snd = 0 := by ext q; simpa using congrArg (fun p : G ↦ p.snd (F₁ q)) hzF
          have heq' : CotangentLieAlgebra.inl z.fst = z :=
            CotangentLieAlgebra.ext (by simp) (by simp [hz_snd])
          exact ⟨z.fst, by change CotangentLieAlgebra.inl z.fst ∈ H; rwa [heq'],
            by simpa using congrArg CotangentLieAlgebra.fst hzF⟩
        · rintro ⟨x, hx, hxF⟩
          exact ⟨CotangentLieAlgebra.inl x, hx,
            CotangentLieAlgebra.ext (by simpa using hxF) (by ext q; simp)⟩
      change Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))).toSubmodule = 1
      rw [heq, LinearEquiv.finrank_map_eq]; exact hdim1
    have hFbK_mem : CotangentLieAlgebra.inl (F₁ (bK 0).1) ∈ H₁ :=
      (mem_map_lieSubalgebra _ _ _).mpr ⟨CotangentLieAlgebra.inl (bK 0).1, (bK 0).2,
        CotangentLieAlgebra.ext (by simp) (by ext q; simp)⟩
    rcases hF₁ with h_e0 | h_e2 | h_ell
    · have he0_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ H₁ := by
        rw [h_e0] at hFbK_mem
        simpa [← map_smul, smul_smul, inv_mul_cancel₀ hc] using H₁.smul_mem c⁻¹ hFbK_mem
      obtain ⟨F, hF_cases⟩ := exists_autLift_of_e0_mem_sl2 H F₁ hdim hdimK₁ he0_H₁
      exact ⟨F, hF_cases.elim Or.inl (Or.inr ∘ Or.inl)⟩
    · have he2_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ H₁ := by
        rw [h_e2] at hFbK_mem
        simpa [← map_smul, smul_smul, inv_mul_cancel₀ hc] using H₁.smul_mem c⁻¹ hFbK_mem
      exact ⟨F₁, Or.inr (Or.inr (Or.inl
        (eq_sl2FourDegE3_of_e2_mem_sl2 H₁ hdimH₁ hdegH₁ hdimK₁ he2_H₁)))⟩
    · have hg₀_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0 - sl2StdBasis 1) ∈ H₁ := by
        rw [h_ell] at hFbK_mem
        simpa [← map_smul, smul_smul, inv_mul_cancel₀ hc] using H₁.smul_mem c⁻¹ hFbK_mem
      exact ⟨F₁, Or.inr (Or.inr (Or.inr (Or.inl
        (eq_sl2FourDegElliptic_of_g0_mem_sl2 H₁ hdimH₁ hdegH₁ hdimK₁ hg₀_H₁))))⟩

/-! ### Explicit 2-symplectic structure, Case-2 disproof, and exact classification on
$T^*\mathfrak{sl}(2, \mathbb{R})$ -/

/-- Explicit 2-symplectic structure on `T*𝔰𝔩(2, ℝ)` with isotropic subalgebra
`sl2FourDegSplit = span{e₁, e₃, e₂*, e₃*}` and exact 2-cocycles
`θ₁ = exactBilinForm (-(ω₃ + ω₄))` and `θ₂ = exactBilinForm (-(ω₂ + ω₆))`. -/
def cotangentSl2TwoSymplectic :
    KSymplecticStructure 2 (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) := by
  let ξ₁ : Module.Dual ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :=
    { toFun z := sl2StdBasis.repr z.fst 2 + z.snd (sl2StdBasis 0)
      map_add' x y := by simp; ring
      map_smul' r x := by simp; ring }
  let ξ₂ : Module.Dual ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :=
    { toFun z := sl2StdBasis.repr z.fst 1 + z.snd (sl2StdBasis 2)
      map_add' x y := by simp; ring
      map_smul' r x := by simp; ring }
  let θ₁ := exactBilinForm (-ξ₁)
  let θ₂ := exactBilinForm (-ξ₂)
  have hdimG : Module.finrank ℝ
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) = 6 := by
    rw [CotangentLieAlgebra.finrank_eq, finrank_sl2Real]
  have hdimSub : Module.finrank ℝ sl2FourDegSplit = 4 := by
    let eSub : (Fin 4 → ℝ) ≃ₗ[ℝ] sl2FourDegSplit :=
      { toFun c := ⟨⟨c 0 • sl2StdBasis 0 + c 1 • sl2StdBasis 2,
            c 2 • sl2DualStdBasis 1 + c 3 • sl2DualStdBasis 2⟩,
          ⟨by simp, by simp [sl2DualStdBasis_def]⟩⟩
        map_add' a b := Subtype.ext (CotangentLieAlgebra.ext (by simp [add_smul]; abel)
          (by ext q; simp [add_smul]; abel))
        map_smul' r a := Subtype.ext (CotangentLieAlgebra.ext (by simp [smul_add, mul_smul])
          (by ext q; simp [smul_add, mul_smul]))
        invFun z := ![sl2StdBasis.repr z.1.fst 0, sl2StdBasis.repr z.1.fst 2,
          z.1.snd (sl2StdBasis 1), z.1.snd (sl2StdBasis 2)]
        left_inv c := by ext j; fin_cases j <;> simp [sl2DualStdBasis_def]
        right_inv z := by
          apply Subtype.ext; refine CotangentLieAlgebra.ext ?_ ?_
          · have hf := sl2_eq_sum_repr z.1.fst; rw [z.2.1, zero_smul, add_zero] at hf; exact hf.symm
          · have hs := sl2Dual_eq_sum z.1.snd
            rw [z.2.2, zero_smul, zero_add] at hs; exact hs.symm }
    rw [← eSub.finrank_eq, Module.finrank_fin_fun]
  refine
    { rankFactor := 2, hk := by decide, hrankFactor := by decide, finrank_eq := hdimG,
      subalg := sl2FourDegSplit, finrank_subalg := hdimSub, forms := ![θ₁, θ₂],
      isCocycle := fun i ↦ by fin_cases i <;> exact isLieTwoCocycle_exactBilinForm _,
      iInf_ker_eq_bot := by
        rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_iInf] at hx
        have h0 := LinearMap.mem_ker.mp (hx 0)
        have h1 := LinearMap.mem_ker.mp (hx 1)
        have hξ₁ : ∀ z, ξ₁ z = sl2StdBasis.repr z.fst 2 + z.snd (sl2StdBasis 0) := fun _ ↦ rfl
        have hξ₂ : ∀ z, ξ₂ z = sl2StdBasis.repr z.fst 1 + z.snd (sl2StdBasis 2) := fun _ ↦ rfl
        have ht1 : ∀ y : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ),
            ξ₁ ⁅x, y⁆ = 0 := fun y ↦ by simpa [θ₁] using LinearMap.congr_fun h0 y
        have ht2 : ∀ y : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ),
            ξ₂ ⁅x, y⁆ = 0 := fun y ↦ by simpa [θ₂] using LinearMap.congr_fun h1 y
        have hx1 : sl2StdBasis.repr x.fst 1 = 0 := by
          have h := ht1 (CotangentLieAlgebra.inl (sl2StdBasis 0))
          rw [hξ₁, CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl] at h
          conv_lhs at h => rw [sl2_eq_sum_repr x.fst]
          simp only [CotangentLieAlgebra.snd_lie_apply, CotangentLieAlgebra.fst_inl,
            CotangentLieAlgebra.snd_inl, lie_self, map_zero, neg_zero, LinearMap.zero_apply,
            add_zero, add_lie, smul_lie, lie_sl2_10, lie_sl2_20, smul_zero, zero_add, smul_neg,
            map_add, map_neg, map_smul, sl2StdBasis.repr_self, Finsupp.add_apply,
            Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h
          norm_num at h
          linarith
        have hx2 : sl2StdBasis.repr x.fst 2 = 0 := by
          have h := ht1 (CotangentLieAlgebra.inr (sl2DualStdBasis 0))
          rw [hξ₁, CotangentLieAlgebra.fst_lie] at h
          simp only [CotangentLieAlgebra.fst_inr, CotangentLieAlgebra.snd_lie_apply,
            CotangentLieAlgebra.snd_inr, lie_zero, zero_lie, map_zero, Finsupp.zero_apply,
            zero_add, add_zero, neg_eq_zero] at h
          rw [sl2_eq_sum_repr x.fst] at h
          simp [lie_sl2_10, lie_sl2_20, sl2DualStdBasis_def] at h
          linarith
        have hx0 : sl2StdBasis.repr x.fst 0 = 0 := by
          have h := ht2 (CotangentLieAlgebra.inr (sl2DualStdBasis 0))
          rw [hξ₂, CotangentLieAlgebra.fst_lie] at h
          simp only [CotangentLieAlgebra.fst_inr, CotangentLieAlgebra.snd_lie_apply,
            CotangentLieAlgebra.snd_inr, lie_zero, zero_lie, map_zero, Finsupp.zero_apply,
            zero_add, add_zero, neg_eq_zero] at h
          rw [sl2_eq_sum_repr x.fst] at h
          simp [lie_sl2_02, lie_sl2_12, sl2DualStdBasis_def] at h
          linarith
        have hx_fst0 : x.fst = 0 := by
          have hf := sl2_eq_sum_repr x.fst; rw [hx0, hx1, hx2] at hf; simpa using hf
        have hs0 : x.snd (sl2StdBasis 0) = 0 := by
          have h := ht1 (CotangentLieAlgebra.inl (sl2StdBasis 2))
          rw [hξ₁, CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl, hx_fst0] at h
          simp only [zero_lie, map_zero, Finsupp.zero_apply, zero_add,
            CotangentLieAlgebra.snd_lie_apply, CotangentLieAlgebra.fst_inl,
            CotangentLieAlgebra.snd_inl, LinearMap.zero_apply, neg_zero, lie_sl2_20,
            map_smul, smul_eq_mul] at h
          linarith
        have hs2 : x.snd (sl2StdBasis 2) = 0 := by
          have h := ht1 (CotangentLieAlgebra.inl (sl2StdBasis 1))
          rw [hξ₁, CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl, hx_fst0] at h
          simp only [zero_lie, map_zero, Finsupp.zero_apply, zero_add,
            CotangentLieAlgebra.snd_lie_apply, CotangentLieAlgebra.fst_inl,
            CotangentLieAlgebra.snd_inl, LinearMap.zero_apply, neg_zero, lie_sl2_10,
            map_neg] at h
          linarith
        have hs1 : x.snd (sl2StdBasis 1) = 0 := by
          have h := ht2 (CotangentLieAlgebra.inl (sl2StdBasis 1))
          rw [hξ₂, CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inl, hx_fst0] at h
          simp only [zero_lie, map_zero, Finsupp.zero_apply, zero_add,
            CotangentLieAlgebra.snd_lie_apply, CotangentLieAlgebra.fst_inl,
            CotangentLieAlgebra.snd_inl, LinearMap.zero_apply, neg_zero, lie_sl2_12,
            map_smul, smul_eq_mul] at h
          linarith
        refine CotangentLieAlgebra.ext hx_fst0 ?_
        rw [sl2Dual_eq_sum x.snd, hs0, hs1, hs2]; simp
      isotropic := fun i {u v} hu hv ↦ by
        have hξ₁ : ∀ z, ξ₁ z = sl2StdBasis.repr z.fst 2 + z.snd (sl2StdBasis 0) := fun _ ↦ rfl
        have hξ₂ : ∀ z, ξ₂ z = sl2StdBasis.repr z.fst 1 + z.snd (sl2StdBasis 2) := fun _ ↦ rfl
        have hu_fst : u.fst = sl2StdBasis.repr u.fst 0 • sl2StdBasis 0 +
            sl2StdBasis.repr u.fst 2 • sl2StdBasis 2 := by
          have h := sl2_eq_sum_repr u.fst; rwa [hu.1, zero_smul, add_zero] at h
        have hv_fst : v.fst = sl2StdBasis.repr v.fst 0 • sl2StdBasis 0 +
            sl2StdBasis.repr v.fst 2 • sl2StdBasis 2 := by
          have h := sl2_eq_sum_repr v.fst; rwa [hv.1, zero_smul, add_zero] at h
        have hfst_br : ⁅u.fst, v.fst⁆ =
            (2 * (sl2StdBasis.repr u.fst 2 * sl2StdBasis.repr v.fst 0 -
              sl2StdBasis.repr u.fst 0 * sl2StdBasis.repr v.fst 2)) • sl2StdBasis 0 := by
          conv_lhs => rw [hu_fst, hv_fst]
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, lie_sl2_02, lie_sl2_20,
            smul_zero, add_zero, zero_add, smul_neg, smul_smul]; module
        have hsnd0 : (⁅u, v⁆).snd (sl2StdBasis 0) = 0 := (sl2FourDegSplit.lie_mem hu hv).2
        have hsnd2 : (⁅u, v⁆).snd (sl2StdBasis 2) = 0 := by
          rw [CotangentLieAlgebra.snd_lie_apply]
          have h1 : ⁅u.fst, sl2StdBasis 2⁆ =
              (-2 * sl2StdBasis.repr u.fst 0) • sl2StdBasis 0 := by
            conv_lhs => rw [hu_fst]
            simp only [add_lie, smul_lie, lie_self, lie_sl2_02, smul_zero, add_zero, smul_neg,
              smul_smul]; module
          have h2 : ⁅v.fst, sl2StdBasis 2⁆ =
              (-2 * sl2StdBasis.repr v.fst 0) • sl2StdBasis 0 := by
            conv_lhs => rw [hv_fst]
            simp only [add_lie, smul_lie, lie_self, lie_sl2_02, smul_zero, add_zero, smul_neg,
              smul_smul]; module
          rw [h1, h2, map_smul, map_smul, hu.2, hv.2, smul_zero, smul_zero, neg_zero, add_zero]
        fin_cases i
        · dsimp only [Fin.zero_eta, Matrix.cons_val_zero]
          rw [exactBilinForm_apply, LinearMap.neg_apply, neg_neg, hξ₁,
            CotangentLieAlgebra.fst_lie, hfst_br, hsnd0]
          simp
        · dsimp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [exactBilinForm_apply, LinearMap.neg_apply, neg_neg, hξ₂,
            CotangentLieAlgebra.fst_lie, hfst_br, hsnd2]
          simp }

/-- Non-vacuity witness: `T*𝔰𝔩(2, ℝ)` carries a 2-symplectic structure. -/
theorem nonempty_twoSymplecticStructure_cotangentSl2 :
    Nonempty (KSymplecticStructure 2
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) :=
  ⟨cotangentSl2TwoSymplectic⟩

/-- Public refutation of the unnumbered terminal proposition on `T*𝔰𝔩(2, ℝ)` (`main.tex:772-774`):
it is not the case that `KSymplecticStructure k (T*𝔰𝔩(2, ℝ))` is empty for every `k`. -/
theorem not_forall_isEmpty_kSymplecticStructure_cotangentSl2 :
    ¬ ∀ k : ℕ, IsEmpty (KSymplecticStructure k
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) := by
  intro hall; exact (hall 2).false cotangentSl2TwoSymplectic

/-- `T*𝔰𝔩(2, ℝ)` admits no 1-symplectic (symplectic) structure. -/
theorem isEmpty_oneSymplecticStructure_cotangentSl2 :
    IsEmpty (KSymplecticStructure 1
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) := by
  refine ⟨fun S ↦ ?_⟩
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  have hnil : LieRing.IsNilpotent
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :=
    isNilpotent_of_symplecticStructure M S.toSymplecticStructure
  have hinj : Function.Injective
      (CotangentLieAlgebra.inl (K := ℝ) (L := LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :=
    fun u v h ↦ by simpa using congrArg CotangentLieAlgebra.fst h
  have hnil_sl2 : LieRing.IsNilpotent (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
    hinj.lieAlgebra_isNilpotent
  have hsolv : LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := inferInstance
  have hrad_top : LieAlgebra.radical ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) = ⊤ :=
    LieAlgebra.radical_eq_top_of_isSolvable ℝ _
  have hrad_bot : LieAlgebra.radical ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) = ⊥ :=
    LieAlgebra.HasTrivialRadical.radical_eq_bot
  have he0_mem : sl2StdBasis 0 ∈
      (⊥ : LieIdeal ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).toSubmodule := by
    change sl2StdBasis 0 ∈ (⊥ : LieIdeal ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))
    rw [← hrad_bot, hrad_top]; exact LieSubmodule.mem_top _
  rw [LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at he0_mem
  exact sl2StdBasis.ne_zero 0 he0_mem

/-- `T*𝔰𝔩(2, ℝ)` admits no 5-symplectic structure. -/
theorem isEmpty_fiveSymplecticStructure_cotangentSl2 :
    IsEmpty (KSymplecticStructure 5
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) := by
  refine ⟨fun S ↦ ?_⟩
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  have hdimG : Module.finrank ℝ
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) = 6 := by
    rw [CotangentLieAlgebra.finrank_eq, finrank_sl2Real]
  have hprod : S.rankFactor * 6 = 6 := S.finrank_eq.symm.trans hdimG
  have hrf : S.rankFactor = 1 := by omega
  have hdim_sub : Module.finrank ℝ S.subalg = 5 := by rw [S.finrank_subalg, hrf, one_mul]
  have hdeg := S.subalg_degenerate_of_subsingleton_h2 M
  obtain ⟨F, hF⟩ :=
    exists_autLift_map_eq_of_finrank_five_degenerate_cotangentSl2 S.subalg hdim_sub hdeg
  let S' : KSymplecticStructure 5
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :=
    S.map (CotangentLieAlgebra.autLift F)
  have hS'_sub : S'.subalg = sl2FiveDegSubalg := by simpa [S'] using hF
  have hinr1_ne : (CotangentLieAlgebra.inr (sl2DualStdBasis 1) :
      CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) ≠ 0 := by
    intro h0
    have h := congrArg (fun z : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ↦
      z.snd (sl2StdBasis 1)) h0
    simp [sl2DualStdBasis_def] at h
  have hinr1_ker : CotangentLieAlgebra.inr (sl2DualStdBasis 1) ∈
      ⨅ i, LinearMap.ker (S'.skewDerivation M i).1.toLinearMap := by
    rw [Submodule.mem_iInf]; intro i; rw [LinearMap.mem_ker]
    obtain ⟨X, hX⟩ := exists_eq_adSkewDerivation_of_subsingleton_h2 M (S'.skewDerivation M i)
    have hD_apply : ∀ z : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ),
        (S'.skewDerivation M i).1 z = ⁅X, z⁆ := fun z ↦ by
      rw [← hX]; exact coe_adSkewDerivationMap_apply M X z
    have he0_sub : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ S'.subalg := by
      rw [hS'_sub]; change sl2StdBasis.repr (CotangentLieAlgebra.inl _).fst 1 = 0; simp
    have he2_sub : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ S'.subalg := by
      rw [hS'_sub]; change sl2StdBasis.repr (CotangentLieAlgebra.inl _).fst 1 = 0; simp
    have hinr_sub : ∀ j : Fin 3, CotangentLieAlgebra.inr (sl2DualStdBasis j) ∈ S'.subalg :=
      fun j ↦ by
        rw [hS'_sub]
        change sl2StdBasis.repr (CotangentLieAlgebra.inr (sl2DualStdBasis j)).fst 1 = 0; simp
    have hx2 : sl2StdBasis.repr X.fst 2 = 0 := by
      have horth := S'.skewDerivation_mem_orthogonal M i (hinr_sub 0)
      have h := (M.mem_orthogonal_iff.mp horth) _ he0_sub; rw [hD_apply] at h
      simp only [M, CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.fst_inl,
        CotangentLieAlgebra.snd_inl, LinearMap.zero_apply, zero_add,
        CotangentLieAlgebra.snd_lie_apply, CotangentLieAlgebra.fst_inr,
        CotangentLieAlgebra.snd_inr, zero_lie] at h
      rw [sl2_eq_sum_repr X.fst] at h
      simp [lie_sl2_10, lie_sl2_20, sl2DualStdBasis_def] at h
      linarith
    have hx0 : sl2StdBasis.repr X.fst 0 = 0 := by
      have horth := S'.skewDerivation_mem_orthogonal M i (hinr_sub 0)
      have h := (M.mem_orthogonal_iff.mp horth) _ he2_sub; rw [hD_apply] at h
      simp only [M, CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.fst_inl,
        CotangentLieAlgebra.snd_inl, LinearMap.zero_apply, zero_add,
        CotangentLieAlgebra.snd_lie_apply, CotangentLieAlgebra.fst_inr,
        CotangentLieAlgebra.snd_inr, zero_lie] at h
      rw [sl2_eq_sum_repr X.fst] at h
      simp [lie_sl2_02, lie_sl2_12, sl2DualStdBasis_def] at h
      linarith
    have hx1 : sl2StdBasis.repr X.fst 1 = 0 := by
      have horth := S'.skewDerivation_mem_orthogonal M i (hinr_sub 1)
      have h := (M.mem_orthogonal_iff.mp horth) _ he2_sub; rw [hD_apply] at h
      simp only [M, CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.fst_inl,
        CotangentLieAlgebra.snd_inl, LinearMap.zero_apply, zero_add,
        CotangentLieAlgebra.snd_lie_apply, CotangentLieAlgebra.fst_inr,
        CotangentLieAlgebra.snd_inr, zero_lie] at h
      rw [sl2_eq_sum_repr X.fst] at h
      simp [lie_sl2_02, lie_sl2_12, sl2DualStdBasis_def] at h
      linarith
    have hX_fst0 : X.fst = 0 := by
      have hf := sl2_eq_sum_repr X.fst; rw [hx0, hx1, hx2] at hf; simpa using hf
    change (S'.skewDerivation M i).1 (CotangentLieAlgebra.inr (sl2DualStdBasis 1)) =
      (0 : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))
    rw [hD_apply]
    refine CotangentLieAlgebra.ext
      (by rw [CotangentLieAlgebra.fst_lie, CotangentLieAlgebra.fst_inr, lie_zero]; rfl) ?_
    ext q; simp [hX_fst0]
  rw [S'.iInf_ker_skewDerivation_eq_bot M, Submodule.mem_bot] at hinr1_ker
  exact hinr1_ne hinr1_ker

/-- Sharp classification of $k$-symplectic structures on `T*𝔰𝔩(2, ℝ)`: a $k$-symplectic structure
exists if and only if `k = 2`. -/
theorem nonempty_kSymplecticStructure_cotangentSl2_iff (k : ℕ) :
    Nonempty (KSymplecticStructure k
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) ↔ k = 2 := by
  constructor
  · rintro ⟨S⟩
    have hdimG : Module.finrank ℝ
        (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) = 6 := by
      rw [CotangentLieAlgebra.finrank_eq, finrank_sl2Real]
    have hprod : S.rankFactor * (k + 1) = 6 := S.finrank_eq.symm.trans hdimG
    have hk_pos : 0 < k := S.hk
    have hrf_pos : 0 < S.rankFactor := S.hrankFactor
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 5 := by
      generalize S.rankFactor = rf at hprod hrf_pos
      rcases rf with _ | _ | _ | _ | r
      · omega
      · right; right; omega
      · right; left; omega
      · left; omega
      · exfalso; nlinarith
    rcases hk_cases with rfl | rfl | rfl
    · exact False.elim (isEmpty_oneSymplecticStructure_cotangentSl2.false S)
    · rfl
    · exact False.elim (isEmpty_fiveSymplecticStructure_cotangentSl2.false S)
  · rintro rfl
    exact nonempty_twoSymplecticStructure_cotangentSl2

end Sl2Cotangent

end Papers.arxiv_2302_09660

end
