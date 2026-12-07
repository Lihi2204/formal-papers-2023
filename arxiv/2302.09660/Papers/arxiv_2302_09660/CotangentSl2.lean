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

Completes the analysis of $T^*\mathfrak{sl}(2, \mathbb{R})$ (`arXiv:2302.09660v1`, Section 3):
1. Repaired 5-orbit classification of 4-dimensional degenerate Lie subalgebras
   (`exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSl2`).
2. Refutation of Proposition 3.2 and exact $k$-symplectic classification (`k = 2`):
   `cotangentSl2TwoSymplectic`, `not_forall_isEmpty_kSymplecticStructure_cotangentSl2`,
   `isEmpty_oneSymplecticStructure_cotangentSl2`, `isEmpty_fiveSymplecticStructure_cotangentSl2`,
   and `nonempty_kSymplecticStructure_cotangentSl2_iff`.

## Source correspondence
* Lemma 3.3(2) (`main.tex:708-710, 733-789`).
* Proposition 3.2 on $T^*\mathrm{sl}(\mathbb{R}, 2)$ (`main.tex:798-828`).

## Formalization Notes
* **Lemma 3.3(2) (`main.tex:708-710`)**: Repaired 5-orbit classification adding `sl2FourDegElliptic`
  and `sl2FourDegTwisted` while replacing the non-subalgebra
  $\mathrm{span}\{e_1, e_3, e_1^*, e_2^*\}$.
* **Proposition 3.2 (`main.tex:798-800`)**: Refuted for $k = 2$ by `cotangentSl2TwoSymplectic` on
  `sl2FourDegSplit` (at `main.tex:825`, $D(e_1^*) \in \mathfrak{h}^\perp$ was imposed although
  $e_1^* \notin \mathfrak{h}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Matrix Module
open scoped Papers.arxiv_2302_09660

section Sl2Cotangent

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Sl2Cot := CotangentLieAlgebra ℝ (SpecialLinear.sl (Fin 2) ℝ)
private abbrev Sl2Orth (H : LieSubalgebra ℝ Sl2Cot) :=
  (CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)).orthogonal H.toSubmodule

private lemma val_sl2StdBasis_zero : (sl2StdBasis 0).val = !![0, 1; 0, 0] := by
  ext r s; rw [sl2StdBasis_def]; fin_cases r <;> fin_cases s <;> simp
private lemma val_sl2StdBasis_one : (sl2StdBasis 1).val = !![0, 0; 1, 0] := by
  ext r s; rw [sl2StdBasis_def]; fin_cases r <;> fin_cases s <;> simp
private lemma val_sl2StdBasis_two : (sl2StdBasis 2).val = !![1, 0; 0, -1] := by
  ext r s; rw [sl2StdBasis_def]; fin_cases r <;> fin_cases s <;> simp

private lemma sl2_metric_inr (i : Fin 3) (z : Sl2Cot) :
    CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
      (CotangentLieAlgebra.inr (sl2DualStdBasis i)) z = sl2StdBasis.repr z.act i := by
  rw [CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.act_inr, CotangentLieAlgebra.dual_inr,
    map_zero, add_zero, sl2DualStdBasis_def, Basis.coord_apply]

private lemma sl2_metric_inl (u : SpecialLinear.sl (Fin 2) ℝ) (z : Sl2Cot) :
    CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
      (CotangentLieAlgebra.inl u) z = z.dual u := by
  rw [CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.act_inl,
    CotangentLieAlgebra.dual_inl, LinearMap.zero_apply, zero_add]

private lemma sl2_cotMetric_span2_eq_zero {p w₁ w₂ u : Sl2Cot} {c₁ c₂ : ℝ}
    (hp : p = c₁ • w₁ + c₂ • w₂)
    (h₁ : CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ) w₁ u = 0)
    (h₂ : CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ) w₂ u = 0) :
    CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ) p u = 0 := by
  rw [hp, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h₁, h₂, smul_zero, smul_zero, add_zero]

private lemma sl2_cotMetric_span2_eval {p w₁ w₂ u : Sl2Cot} {c₁ c₂ : ℝ}
    (hp : p = c₁ • w₁ + c₂ • w₂) :
    CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ) p u =
      c₁ * CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ) w₁ u +
      c₂ * CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ) w₂ u := by
  rw [hp, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma repr_smul_sl2 (i j : Fin 3) (t : ℝ) :
    sl2StdBasis.repr (t • sl2StdBasis j) i = if j = i then t else 0 := by
  simp [Finsupp.single_apply]

private lemma sl2DualStdBasis_basis (i j : Fin 3) :
    sl2DualStdBasis i (sl2StdBasis j) = if i = j then 1 else 0 := by
  simp only [sl2DualStdBasis_apply, sl2StdBasis.repr_self, Finsupp.single_apply, eq_comm]

private lemma dual_lie_inl (u : SpecialLinear.sl (Fin 2) ℝ) (w : Sl2Cot) :
    (⁅CotangentLieAlgebra.inl (K := ℝ) u, w⁆).dual = ⁅u, w.dual⁆ := by ext q; simp

private lemma dual_lie_smul (u : SpecialLinear.sl (Fin 2) ℝ) (c : ℝ)
    (α : Module.Dual ℝ (SpecialLinear.sl (Fin 2) ℝ)) :
    ⁅u, c • α⁆ = c • ⁅u, α⁆ := by ext q; simp

private lemma finrank_span_pair_eq_two (v : Fin 2 → Sl2Cot) (hli : LinearIndependent ℝ v) :
    Module.finrank ℝ (Submodule.span ℝ ({v 0, v 1} : Set Sl2Cot)) = 2 := by
  have hset : Set.range v = {v 0, v 1} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two]; exact or_congr eq_comm eq_comm
  rw [← hset, finrank_span_eq_card hli, Fintype.card_fin]

private def sndDualMap (H : LieSubalgebra ℝ Sl2Cot) :
    H →ₗ[ℝ] Module.Dual ℝ (SpecialLinear.sl (Fin 2) ℝ) where
  toFun z := z.1.dual; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def comapInlEquivKerSnd (H : LieSubalgebra ℝ Sl2Cot) :
    (H.comap (CotangentLieAlgebra.inl (K := ℝ))) ≃ₗ[ℝ] LinearMap.ker (sndDualMap H) where
  toFun u := ⟨⟨CotangentLieAlgebra.inl u.1, u.2⟩, by
    change (CotangentLieAlgebra.inl (K := ℝ) u.1).dual = 0; simp⟩
  map_add' u v := Subtype.ext (Subtype.ext (map_add _ u.1 v.1))
  map_smul' c u := Subtype.ext (Subtype.ext (map_smul _ c u.1))
  invFun y := ⟨y.1.1.act, by
    have heq : CotangentLieAlgebra.inl y.1.1.act = y.1.1 :=
      CotangentLieAlgebra.ext (by simp) (by simp [show y.1.1.dual = 0 from y.2])
    change CotangentLieAlgebra.inl y.1.1.act ∈ H; rw [heq]; exact y.1.2⟩
  left_inv u := Subtype.ext (by simp)
  right_inv y := Subtype.ext (Subtype.ext (CotangentLieAlgebra.ext (by simp)
    (by simp [show y.1.1.dual = 0 from y.2])))

private lemma snd_inj_on_orth_of_finrank_four_comap_one
    (H : LieSubalgebra ℝ Sl2Cot) (hdim : Module.finrank ℝ H = 4)
    (hK : Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1) {z : Sl2Cot}
    (hz : z ∈ (CotangentLieAlgebra.metric ℝ
      (SpecialLinear.sl (Fin 2) ℝ)).orthogonal H.toSubmodule)
    (hdual : z.dual = 0) : z = 0 := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  by_contra hz_ne
  have hact_ne : z.act ≠ 0 := fun hf0 ↦ hz_ne (CotangentLieAlgebra.ext hf0 hdual)
  let ev : Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) →ₗ[ℝ] ℝ :=
    { toFun α := α z.act, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hrng_ker : LinearMap.range (sndDualMap H) ≤ LinearMap.ker ev := by
    rintro _ ⟨y, rfl⟩
    have hm := (M.mem_orthogonal_iff.mp hz) y.1 y.2
    change y.1.dual z.act = 0; simpa [M, hdual] using hm
  have hsurj_ev : LinearMap.range ev = ⊤ := by
    rw [eq_top_iff]; intro r _
    have hne_repr : ∃ i, sl2StdBasis.repr z.act i ≠ 0 := by
      by_contra! hall; exact hact_ne (sl2StdBasis.repr.injective (by ext i; simp [hall i]))
    obtain ⟨i, hi⟩ := hne_repr
    refine ⟨(r / sl2StdBasis.repr z.act i) • sl2DualStdBasis i, ?_⟩
    simp [ev, sl2DualStdBasis_def, div_mul_cancel₀ r hi]
  have hker_ev : Module.finrank ℝ (LinearMap.ker ev) = 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker ev
    rw [hsurj_ev, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq, finrank_sl2Real]
      at hr
    omega
  have hrk := LinearMap.finrank_range_add_finrank_ker (sndDualMap H)
  have hle_rng := Submodule.finrank_mono hrng_ker
  rw [hdim, ← (comapInlEquivKerSnd H).finrank_eq, hK] at hrk; omega

private lemma orth_four_props_sl2 (S : LieSubalgebra ℝ Sl2Cot)
    (hdimS : Module.finrank ℝ S = 4) :
    let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    Module.finrank ℝ (M.orthogonal S.toSubmodule) = 2 ∧
      (∀ u ∈ S, ∀ p ∈ M.orthogonal S.toSubmodule,
        ⁅u, p⁆ ∈ M.orthogonal S.toSubmodule) ∧
      S.toSubmodule = M.orthogonal (M.orthogonal S.toSubmodule) := by
  intro M
  have hM : IsQuadraticLieForm M := inferInstance
  have hdimG : Module.finrank ℝ
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) = 6 := by
    rw [CotangentLieAlgebra.finrank_eq, finrank_sl2Real]
  refine ⟨?_, fun u hu p hp ↦ ?_,
    (M.orthogonal_orthogonal hM.nondegenerate hM.isRefl S.toSubmodule).symm⟩
  · rw [M.finrank_orthogonal hM.nondegenerate, hdimG]; change 6 - Module.finrank ℝ S = 2; omega
  · rw [M.mem_orthogonal_iff]; intro y hy
    rw [hM.isSymm.eq y ⁅u, p⁆, hM.lieInvariant.apply_lie_cyclic hM.isSymm y u p]
    exact (M.mem_orthogonal_iff.mp hp) ⁅y, u⁆ (S.lie_mem hy hu)

private lemma borel_he0P (H' : LieSubalgebra ℝ Sl2Cot)
    (hP_stab : ∀ u ∈ H', ∀ p ∈ Sl2Orth H', ⁅u, p⁆ ∈ Sl2Orth H')
    (he0_H' : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ H')
    (he2P : CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2) ∈ Sl2Orth H') :
    CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0) ∈ Sl2Orth H' := by
  let P := Sl2Orth H'
  have hm := hP_stab _ he0_H' _ he2P
  rw [← CotangentLieAlgebra.inl.map_lie, lie_sl2_02,
    show CotangentLieAlgebra.inl (-((2 : ℝ) • sl2StdBasis 0)) =
      (-(2 : ℝ)) • CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0) from
      CotangentLieAlgebra.ext (by simp) (by simp)] at hm
  have hm' := P.smul_mem (-1 / 2 : ℝ) hm; rw [smul_smul] at hm'; norm_num at hm'; exact hm'

private lemma borel_orth_c1_zero (H' : LieSubalgebra ℝ Sl2Cot)
    (hdimP : Module.finrank ℝ (Sl2Orth H') = 2)
    (hP_stab : ∀ u ∈ H', ∀ p ∈ Sl2Orth H', ⁅u, p⁆ ∈ Sl2Orth H')
    (he0_H' : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ H')
    {w w₁ w₂ : Sl2Cot} (hw₁P : w₁ ∈ Sl2Orth H') (hw₂P : w₂ ∈ Sl2Orth H')
    (hw₁_eq : w₁ = CotangentLieAlgebra.mk ((2 * sl2StdBasis.repr w.act 0) • sl2StdBasis 0 -
      (2 * sl2StdBasis.repr w.act 1) • sl2StdBasis 1)
      ((2 * w.dual (sl2StdBasis 1)) • sl2DualStdBasis 1))
    (hw₂_eq : w₂ = CotangentLieAlgebra.mk ((4 * sl2StdBasis.repr w.act 0) • sl2StdBasis 0 +
      (4 * sl2StdBasis.repr w.act 1) • sl2StdBasis 1)
      ((4 * w.dual (sl2StdBasis 1)) • sl2DualStdBasis 1)) :
    sl2StdBasis.repr w.act 1 = 0 := by
  let P := Sl2Orth H'
  by_contra hc1
  have hmem_e1 : (8 * sl2StdBasis.repr w.act 1) •
      CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 1) = w₂ - (2 : ℝ) • w₁ := by
    refine CotangentLieAlgebra.ext ?_ ?_
    · rw [hw₂_eq, hw₁_eq]
      simp only [LieAlgebra.DoubleExtension.sub_act, LieAlgebra.DoubleExtension.smul_act,
        CotangentLieAlgebra.act_inl, CotangentLieAlgebra.act_mk]; module
    · ext q; rw [hw₂_eq, hw₁_eq]
      simp only [LieAlgebra.DoubleExtension.sub_dual, LieAlgebra.DoubleExtension.smul_dual,
        CotangentLieAlgebra.dual_inl, CotangentLieAlgebra.dual_mk, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]; ring
  have he1P : CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 1) ∈ P := by
    have hm := P.smul_mem (8 * sl2StdBasis.repr w.act 1)⁻¹
      (hmem_e1 ▸ sub_mem hw₂P (P.smul_mem 2 hw₁P))
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc1), one_smul] at hm
  have he2P : CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2) ∈ P := by
    have hm := hP_stab _ he0_H' _ he1P; rwa [← CotangentLieAlgebra.inl.map_lie, lie_sl2_01] at hm
  have he0P := borel_he0P H' hP_stab he0_H' he2P
  have hinl_le : LinearMap.range (CotangentLieAlgebra.inl (K := ℝ)
      (L := SpecialLinear.sl (Fin 2) ℝ)).toLinearMap ≤ P := by
    rintro _ ⟨u, rfl⟩; rw [sl2_eq_sum_repr u]
    simp only [LieHom.coe_toLinearMap, map_add, map_smul]
    exact add_mem (add_mem (P.smul_mem _ he0P) (P.smul_mem _ he1P)) (P.smul_mem _ he2P)
  have hfin3 : Module.finrank ℝ (LinearMap.range (CotangentLieAlgebra.inl (K := ℝ)
      (L := SpecialLinear.sl (Fin 2) ℝ)).toLinearMap) = 3 := by
    rw [LinearMap.finrank_range_of_inj
      (fun a b h ↦ by simpa using congrArg LieAlgebra.DoubleExtension.act h), finrank_sl2Real]
  have hle := Submodule.finrank_mono hinl_le; change Module.finrank ℝ P = 2 at hdimP; omega

private lemma borel_orth_c2_zero (H' : LieSubalgebra ℝ Sl2Cot)
    (hdimP : Module.finrank ℝ (Sl2Orth H') = 2)
    (hP_stab : ∀ u ∈ H', ∀ p ∈ Sl2Orth H', ⁅u, p⁆ ∈ Sl2Orth H')
    (hH'_orthP : H'.toSubmodule = (CotangentLieAlgebra.metric ℝ
      (SpecialLinear.sl (Fin 2) ℝ)).orthogonal (Sl2Orth H'))
    (hcomapH' : H'.comap (CotangentLieAlgebra.inl (K := ℝ)) = sl2BorelSubalg)
    (he0_H' : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ H')
    {w w₁ : Sl2Cot} (hw : w ∈ Sl2Orth H')
    (hw_dual : w.dual = w.dual (sl2StdBasis 1) • sl2DualStdBasis 1) (hw₁P : w₁ ∈ Sl2Orth H')
    (hw₁_eq : w₁ = CotangentLieAlgebra.mk ((2 * sl2StdBasis.repr w.act 0) • sl2StdBasis 0 -
      (2 * sl2StdBasis.repr w.act 1) • sl2StdBasis 1)
      ((2 * w.dual (sl2StdBasis 1)) • sl2DualStdBasis 1))
    (hc1_zero : sl2StdBasis.repr w.act 1 = 0) :
    sl2StdBasis.repr w.act 2 = 0 := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  let P := Sl2Orth H'
  by_contra hc2
  have hmem_e2 : sl2StdBasis.repr w.act 2 •
      CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2) = w - (1 / 2 : ℝ) • w₁ := by
    refine CotangentLieAlgebra.ext ?_ ?_
    · have hw_act := sl2_eq_sum_repr w.act; rw [hc1_zero, zero_smul, add_zero] at hw_act
      rw [LieAlgebra.DoubleExtension.smul_act, CotangentLieAlgebra.act_inl,
        LieAlgebra.DoubleExtension.sub_act, LieAlgebra.DoubleExtension.smul_act, hw₁_eq,
        CotangentLieAlgebra.act_mk, hc1_zero, mul_zero, zero_smul, sub_zero]
      conv_rhs => lhs; rw [hw_act]
      module
    · ext q
      simp only [LieAlgebra.DoubleExtension.smul_dual, CotangentLieAlgebra.dual_inl,
        LieAlgebra.DoubleExtension.sub_dual, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul]
      have hw₁_q : w₁.dual q = 2 * w.dual (sl2StdBasis 1) * sl2DualStdBasis 1 q := by
        rw [hw₁_eq]; simp [mul_assoc]
      have hw_q : w.dual q = w.dual (sl2StdBasis 1) * sl2DualStdBasis 1 q := by
        simpa using LinearMap.congr_fun hw_dual q
      rw [hw₁_q, hw_q]; ring
  have he2P : CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2) ∈ P := by
    have hm := P.smul_mem (sl2StdBasis.repr w.act 2)⁻¹
      (hmem_e2 ▸ sub_mem hw (P.smul_mem _ hw₁P))
    rwa [smul_smul, inv_mul_cancel₀ hc2, one_smul] at hm
  have he0P := borel_he0P H' hP_stab he0_H' he2P
  let S₂ : Submodule ℝ Sl2Cot := Submodule.span ℝ
    {CotangentLieAlgebra.inl (sl2StdBasis 0), CotangentLieAlgebra.inl (sl2StdBasis 2)}
  have hS₂_le : S₂ ≤ P := Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption)
  have hdimS₂ : Module.finrank ℝ S₂ = 2 := by
    refine finrank_span_pair_eq_two
      ![CotangentLieAlgebra.inl (sl2StdBasis 0), CotangentLieAlgebra.inl (sl2StdBasis 2)]
      (Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_)
    fin_cases i
    · simpa using congrArg (fun z : Sl2Cot ↦ sl2StdBasis.repr z.act 0) hc
    · simpa using congrArg (fun z : Sl2Cot ↦ sl2StdBasis.repr z.act 2) hc
  have hP_eq_S₂ : P = S₂ :=
    (Submodule.eq_of_le_of_finrank_eq hS₂_le (hdimS₂.trans hdimP.symm)).symm
  have he1_H' : CotangentLieAlgebra.inl (sl2StdBasis 1) ∈ H'.toSubmodule := by
    rw [hH'_orthP]; change CotangentLieAlgebra.inl (sl2StdBasis 1) ∈ M.orthogonal P
    rw [hP_eq_S₂, M.mem_orthogonal_iff]; intro p hp
    have hM : IsQuadraticLieForm M := inferInstance; rw [hM.isSymm.eq p _]
    refine Submodule.span_induction
      (p := fun p _ ↦ M (CotangentLieAlgebra.inl (sl2StdBasis 1)) p = 0)
      ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hp
    rintro p (rfl | rfl) <;> simp [M]
  have he1_borel : sl2StdBasis 1 ∈ H'.comap (CotangentLieAlgebra.inl (K := ℝ)) := he1_H'
  rw [hcomapH'] at he1_borel
  have hr1 : sl2StdBasis.repr (sl2StdBasis 1) 1 = 0 := he1_borel; simp at hr1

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
    have hw_dual : w.dual = w.dual (sl2StdBasis 1) • sl2DualStdBasis 1 := by
      have hd {u} (hu : CotangentLieAlgebra.inl (K := ℝ) u ∈ H') : w.dual u = 0 := by
        have h := (M.mem_orthogonal_iff.mp hw) _ hu; dsimp only [M] at h; rwa [sl2_metric_inl] at h
      simpa [hd he0_H', hd he2_H'] using sl2Dual_eq_sum w.dual
    let w₁ := ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w⁆
    have hw₁P : w₁ ∈ P := hP_stab _ he2_H' w hw
    let w₂ := ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₁⁆
    have hw₂P : w₂ ∈ P := hP_stab _ he2_H' w₁ hw₁P
    have hw₁_eq : w₁ = CotangentLieAlgebra.mk
        ((2 * sl2StdBasis.repr w.act 0) • sl2StdBasis 0 -
          (2 * sl2StdBasis.repr w.act 1) • sl2StdBasis 1)
        ((2 * w.dual (sl2StdBasis 1)) • sl2DualStdBasis 1) := by
      refine CotangentLieAlgebra.ext ?_ ?_
      · rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl]
        conv_lhs => rw [sl2_eq_sum_repr w.act]
        simp only [lie_add, lie_smul, lie_self, lie_sl2_20, lie_sl2_21, smul_zero, add_zero,
          smul_neg, smul_smul, CotangentLieAlgebra.act_mk]; module
      · have hs : w₁.dual = ⁅sl2StdBasis 2, w.dual⁆ := dual_lie_inl _ _
        conv_lhs => rw [hs, hw_dual, dual_lie_smul, lie_sl2_dual 2 1, smul_smul]
        conv_rhs => rw [CotangentLieAlgebra.dual_mk]
        module
    have hw₂_eq : w₂ = CotangentLieAlgebra.mk
        ((4 * sl2StdBasis.repr w.act 0) • sl2StdBasis 0 +
          (4 * sl2StdBasis.repr w.act 1) • sl2StdBasis 1)
        ((4 * w.dual (sl2StdBasis 1)) • sl2DualStdBasis 1) := by
      refine CotangentLieAlgebra.ext ?_ ?_
      · rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl, hw₁_eq]
        simp only [CotangentLieAlgebra.act_mk, lie_sub, lie_smul, lie_sl2_20, lie_sl2_21,
          smul_neg, sub_neg_eq_add, smul_smul]; module
      · have hs : w₂.dual = ⁅sl2StdBasis 2, w₁.dual⁆ := dual_lie_inl _ _
        conv_lhs => rw [hs, hw₁_eq, CotangentLieAlgebra.dual_mk, dual_lie_smul,
          lie_sl2_dual 2 1, smul_smul]
        conv_rhs => rw [CotangentLieAlgebra.dual_mk]
        module
    have hc1_zero : sl2StdBasis.repr w.act 1 = 0 :=
      borel_orth_c1_zero H' hdimP hP_stab he0_H' hw₁P hw₂P hw₁_eq hw₂_eq
    have hc2_zero : sl2StdBasis.repr w.act 2 = 0 :=
      borel_orth_c2_zero H' hdimP hP_stab hH'_orthP hcomapH' he0_H' hw hw_dual hw₁P hw₁_eq
        hc1_zero
    have hw_eq : w = sl2StdBasis.repr w.act 0 • CotangentLieAlgebra.inl (sl2StdBasis 0) +
        w.dual (sl2StdBasis 1) • CotangentLieAlgebra.inr (sl2DualStdBasis 1) :=
      CotangentLieAlgebra.ext (by simpa [hc1_zero, hc2_zero] using sl2_eq_sum_repr w.act)
        (by simpa using hw_dual)
    rw [hw_eq]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hdimS₀ : Module.finrank ℝ S₀ = 2 := by
    refine finrank_span_pair_eq_two
      ![CotangentLieAlgebra.inl (sl2StdBasis 0), CotangentLieAlgebra.inr (sl2DualStdBasis 1)]
      (Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_)
    fin_cases i
    · simpa using congrArg (fun z : CotangentLieAlgebra ℝ _ ↦ sl2StdBasis.repr z.act 0) hc
    · simpa [sl2DualStdBasis_def] using
        congrArg (fun z : CotangentLieAlgebra ℝ _ ↦ z.dual (sl2StdBasis 1)) hc
  have hP_eq_S₀ : P = S₀ :=
    Submodule.eq_of_le_of_finrank_eq hP_le_S₀ (hdimP.trans hdimS₀.symm)
  have hH'_orth : H'.toSubmodule = M.orthogonal S₀ := by rw [← hP_eq_S₀]; exact hH'_orthP
  ext z; change z ∈ H'.toSubmodule ↔ z ∈ sl2FourDegSplit; rw [hH'_orth, M.mem_orthogonal_iff]
  constructor
  · intro hz
    have h1 := hz (CotangentLieAlgebra.inr (sl2DualStdBasis 1)) (Submodule.subset_span (by simp))
    have h2 := hz (CotangentLieAlgebra.inl (sl2StdBasis 0)) (Submodule.subset_span (by simp))
    exact ⟨by simpa [M, sl2DualStdBasis_def] using h1, by simpa [M] using h2⟩
  · rintro ⟨hz1, hz2⟩ p hp; rw [hM.isSymm.eq p z]
    refine Submodule.span_induction (p := fun p _ ↦ M z p = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hp
    rintro p (rfl | rfl) <;> [simpa [M] using hz2; simpa [M, sl2DualStdBasis_def] using hz1]

private lemma exists_orth_basis_of_proj
    (P₁ : Submodule ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hinj_dual : ∀ z ∈ P₁, z.dual = 0 → z = 0)
    (hdimP₁ : Module.finrank ℝ P₁ = 2)
    (proj : P₁ →ₗ[ℝ] (Fin 2 → ℝ))
    (hker : ∀ p, proj p = 0 → p.1.dual (sl2StdBasis 0) = 0 ∧
      p.1.dual (sl2StdBasis 1) = 0 ∧ p.1.dual (sl2StdBasis 2) = 0) :
    ∃ w₁ w₂ : P₁, proj w₁ = ![1, 0] ∧ proj w₂ = ![0, 1] ∧
      (∀ q, q = proj q 0 • w₁ + proj q 1 • w₂) ∧ Function.Injective proj := by
  have hinj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro p hp
    have h0 := (hker p hp).1; have h1 := (hker p hp).2.1; have h2 := (hker p hp).2.2
    have hdual0 : p.1.dual = 0 := by
      rw [sl2Dual_eq_sum p.1.dual, h0, h1, h2]; simp only [zero_smul, add_zero]
    exact Subtype.ext (hinj_dual p.1 p.2 hdual0)
  have hsurj : Function.Surjective proj :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdimP₁.trans (Module.finrank_fin_fun (R := ℝ) (n := 2)).symm)).mp hinj
  exact Exists.elim (hsurj ![1, 0]) fun w₁ hw₁ ↦
    Exists.elim (hsurj ![0, 1]) fun w₂ hw₂ ↦
    ⟨w₁, w₂, hw₁, hw₂, fun q ↦ by
      apply hinj; rw [proj.map_add, proj.map_smul, proj.map_smul, hw₁, hw₂]
      ext j; fin_cases j
      · change proj q 0 = proj q 0 * ![1, 0] 0 + proj q 1 * ![0, 1] 0; norm_num
      · change proj q 1 = proj q 0 * ![1, 0] 1 + proj q 1 * ![0, 1] 1; norm_num, hinj⟩

private lemma orth_e0_a_zero (H₁ : LieSubalgebra ℝ Sl2Cot)
    (hH₁_orth : H₁.toSubmodule = (CotangentLieAlgebra.metric ℝ
      (SpecialLinear.sl (Fin 2) ℝ)).orthogonal (Sl2Orth H₁))
    {a b : ℝ} {w₁ w₂ : Sl2Orth H₁}
    (hP₁_span : ∀ p ∈ Sl2Orth H₁,
      p = p.dual (sl2StdBasis 1) • w₁.1 + p.dual (sl2StdBasis 2) • w₂.1)
    (hw₁_act : w₁.1.act = a • sl2StdBasis 0) (hw₁_dual : w₁.1.dual = sl2DualStdBasis 1)
    (hw₂_act : w₂.1.act = b • sl2StdBasis 0 + (a / 2) • sl2StdBasis 2)
    (hw₂_dual : w₂.1.dual = sl2DualStdBasis 2) : a = 0 := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  let u₁ : Sl2Cot :=
    CotangentLieAlgebra.mk ((-a) • sl2StdBasis 1 - b • sl2StdBasis 2) (sl2DualStdBasis 0)
  let u₂ : Sl2Cot := CotangentLieAlgebra.mk ((-(a / 2)) • sl2StdBasis 2) (sl2DualStdBasis 2)
  have hmem_H : ∀ u, M w₁.1 u = 0 → M w₂.1 u = 0 → u ∈ H₁ := fun u m1 m2 ↦ by
    change u ∈ H₁.toSubmodule; rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
    exact sl2_cotMetric_span2_eq_zero (hP₁_span p hp) m1 m2
  have hu₁_H₁ : u₁ ∈ H₁ := hmem_H u₁
    (by dsimp only [M, u₁]; rw [CotangentLieAlgebra.metric_apply, hw₁_act, hw₁_dual]
        simp only [CotangentLieAlgebra.act_mk, CotangentLieAlgebra.dual_mk, map_sub, map_smul,
          sl2DualStdBasis_basis]; norm_num)
    (by dsimp only [M, u₁]; rw [CotangentLieAlgebra.metric_apply, hw₂_act, hw₂_dual]
        simp only [CotangentLieAlgebra.act_mk, CotangentLieAlgebra.dual_mk, map_add, map_sub,
          map_smul, sl2DualStdBasis_basis]; norm_num)
  have hu₂_H₁ : u₂ ∈ H₁ := hmem_H u₂
    (by dsimp only [M, u₂]; rw [CotangentLieAlgebra.metric_apply, hw₁_act, hw₁_dual]
        simp only [CotangentLieAlgebra.act_mk, CotangentLieAlgebra.dual_mk, map_smul,
          sl2DualStdBasis_basis]; norm_num)
    (by dsimp only [M, u₂]; rw [CotangentLieAlgebra.metric_apply, hw₂_act, hw₂_dual]
        simp only [CotangentLieAlgebra.act_mk, CotangentLieAlgebra.dual_mk, map_add, map_smul,
          sl2DualStdBasis_basis]; norm_num)
  have hbr_mem : ⁅u₁, u₂⁆ ∈ H₁.toSubmodule := H₁.lie_mem hu₁_H₁ hu₂_H₁
  rw [hH₁_orth, M.mem_orthogonal_iff] at hbr_mem
  have hm := hbr_mem w₁.1 w₁.2
  have hact_br : (⁅u₁, u₂⁆).act = (a ^ 2) • sl2StdBasis 1 := by
    rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_mk, CotangentLieAlgebra.act_mk]
    simp only [sub_lie, smul_lie, lie_smul, lie_self, lie_sl2_12, smul_zero, sub_zero, smul_smul]
    module
  have hdual_br : (⁅u₁, u₂⁆).dual (sl2StdBasis 0) = -2 * a := by
    rw [CotangentLieAlgebra.dual_lie_apply]
    simp only [u₁, u₂, CotangentLieAlgebra.act_mk, CotangentLieAlgebra.dual_mk, sub_lie,
      smul_lie, lie_sl2_10, lie_sl2_20, smul_neg, map_sub, map_neg, map_smul,
      sl2DualStdBasis_basis]; norm_num; ring
  rw [CotangentLieAlgebra.metric_apply, hact_br, hw₁_act, hw₁_dual, map_smul, map_smul,
    hdual_br] at hm
  simp only [sl2DualStdBasis_basis, smul_eq_mul] at hm; norm_num at hm; nlinarith

private lemma orth_basis_of_e0_mem_sl2 (H₁ : LieSubalgebra ℝ Sl2Cot)
    (hdimH₁ : Module.finrank ℝ H₁ = 4)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (he0_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ H₁) :
    ∃ (b : ℝ) (w₁ w₂ : Sl2Orth H₁),
      (∀ p ∈ Sl2Orth H₁,
        p = p.dual (sl2StdBasis 1) • w₁.1 + p.dual (sl2StdBasis 2) • w₂.1) ∧
      w₁.1 = CotangentLieAlgebra.inr (sl2DualStdBasis 1) ∧
      w₂.1 = CotangentLieAlgebra.mk (b • sl2StdBasis 0) (sl2DualStdBasis 2) := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  let P₁ := M.orthogonal H₁.toSubmodule
  have hprops := orth_four_props_sl2 H₁ hdimH₁
  have hdimP₁ : Module.finrank ℝ P₁ = 2 := hprops.1
  have hP₁_stab := hprops.2.1; have hH₁_orth := hprops.2.2
  let proj : P₁ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun p := ![p.1.dual (sl2StdBasis 1), p.1.dual (sl2StdBasis 2)]
      map_add' _ _ := by ext j; fin_cases j <;> rfl
      map_smul' _ _ := by ext j; fin_cases j <;> rfl }
  have hdual0 (w : P₁) : w.1.dual (sl2StdBasis 0) = 0 := by
    have h := (M.mem_orthogonal_iff.mp w.2) _ he0_H₁
    dsimp only [M] at h; rwa [sl2_metric_inl] at h
  have hex := exists_orth_basis_of_proj P₁
    (fun _ hz hd ↦ snd_inj_on_orth_of_finrank_four_comap_one H₁ hdimH₁ hdimK₁ hz hd)
    hdimP₁ proj fun p hp ↦ ⟨hdual0 p, congrFun hp 0, congrFun hp 1⟩
  let w₁ := hex.choose; let w₂ := hex.choose_spec.choose
  obtain ⟨hw₁_p, hw₂_p, hspan, hinj⟩ := hex.choose_spec.choose_spec
  have hw₁_dual : w₁.1.dual = sl2DualStdBasis 1 := by
    rw [sl2Dual_eq_sum w₁.1.dual, hdual0 w₁,
      show w₁.1.dual (sl2StdBasis 1) = 1 from congrFun hw₁_p 0,
      show w₁.1.dual (sl2StdBasis 2) = 0 from congrFun hw₁_p 1]
    simp only [zero_smul, one_smul, zero_add, add_zero]
  have hw₂_dual : w₂.1.dual = sl2DualStdBasis 2 := by
    rw [sl2Dual_eq_sum w₂.1.dual, hdual0 w₂,
      show w₂.1.dual (sl2StdBasis 1) = 0 from congrFun hw₂_p 0,
      show w₂.1.dual (sl2StdBasis 2) = 1 from congrFun hw₂_p 1]
    simp only [zero_smul, one_smul, zero_add]
  have hP₁_span : ∀ p ∈ P₁,
      p = p.dual (sl2StdBasis 1) • w₁.1 + p.dual (sl2StdBasis 2) • w₂.1 :=
    fun p hp ↦ congrArg Subtype.val (hspan ⟨p, hp⟩)
  have hbr_w₁ : ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0), w₁.1⁆ = 0 := by
    let bw₁ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0), w₁.1⁆,
      hP₁_stab _ he0_H₁ w₁.1 w₁.2⟩
    suffices bw₁ = 0 from congrArg Subtype.val this
    apply hinj; rw [proj.map_zero]
    have hs : bw₁.1.dual = ⁅sl2StdBasis 0, w₁.1.dual⁆ := dual_lie_inl _ _
    rw [hw₁_dual, lie_sl2_dual 0 1] at hs
    ext j; fin_cases j <;> (change bw₁.1.dual _ = 0; rw [hs]; rfl)
  have hbr_w₂ : ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0), w₂.1⁆ = -w₁.1 := by
    let bw₂ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 0), w₂.1⁆,
      hP₁_stab _ he0_H₁ w₂.1 w₂.2⟩
    suffices bw₂ = -w₁ from congrArg Subtype.val this
    apply hinj; rw [proj.map_neg, hw₁_p]
    have hs : bw₂.1.dual = ⁅sl2StdBasis 0, w₂.1.dual⁆ := dual_lie_inl _ _
    rw [hw₂_dual, lie_sl2_dual 0 2] at hs
    ext j; fin_cases j
    · change bw₂.1.dual (sl2StdBasis 1) = -1; rw [hs]
      simp only [LinearMap.neg_apply, sl2DualStdBasis_basis]; norm_num
    · change bw₂.1.dual (sl2StdBasis 2) = -0; rw [hs]
      simp only [LinearMap.neg_apply, sl2DualStdBasis_basis]; norm_num
  let a := sl2StdBasis.repr w₁.1.act 0
  have hw₁_act : w₁.1.act = a • sl2StdBasis 0 := by
    have hf := congrArg LieAlgebra.DoubleExtension.act hbr_w₁
    rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl,
      LieAlgebra.DoubleExtension.zero_act] at hf
    conv_lhs at hf => rw [sl2_eq_sum_repr w₁.1.act]
    have hr0 := congrArg (fun u ↦ sl2StdBasis.repr u 0) hf
    have hr2 := congrArg (fun u ↦ sl2StdBasis.repr u 2) hf
    simp only [lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02, smul_zero, zero_add, smul_neg,
      map_add, map_smul, map_neg, map_zero, sl2StdBasis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.single_apply,
      smul_eq_mul] at hr0 hr2; norm_num at hr0 hr2
    have hc1 : sl2StdBasis.repr w₁.1.act 1 = 0 := by linarith
    have hc2 : sl2StdBasis.repr w₁.1.act 2 = 0 := by linarith
    have h := sl2_eq_sum_repr w₁.1.act
    rwa [hc1, hc2, zero_smul, add_zero, zero_smul, add_zero] at h
  let b := sl2StdBasis.repr w₂.1.act 0
  have hw₂_act : w₂.1.act = b • sl2StdBasis 0 + (a / 2) • sl2StdBasis 2 := by
    have hf := congrArg LieAlgebra.DoubleExtension.act hbr_w₂
    rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl,
      LieAlgebra.DoubleExtension.neg_act, hw₁_act] at hf
    conv_lhs at hf => rw [sl2_eq_sum_repr w₂.1.act]
    have hr0 := congrArg (fun u ↦ sl2StdBasis.repr u 0) hf
    have hr2 := congrArg (fun u ↦ sl2StdBasis.repr u 2) hf
    simp only [lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02, smul_zero, zero_add, smul_neg,
      map_add, map_smul, map_neg, sl2StdBasis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, smul_eq_mul] at hr0 hr2
    norm_num at hr0 hr2
    have hc1 : sl2StdBasis.repr w₂.1.act 1 = 0 := by linarith
    have hc2 : sl2StdBasis.repr w₂.1.act 2 = a / 2 := by linarith
    have h := sl2_eq_sum_repr w₂.1.act; rwa [hc1, hc2, zero_smul, add_zero] at h
  have ha0 : a = 0 :=
    orth_e0_a_zero H₁ hH₁_orth hP₁_span hw₁_act hw₁_dual hw₂_act hw₂_dual
  exact ⟨b, w₁, w₂, hP₁_span,
    CotangentLieAlgebra.ext (by simp [hw₁_act, ha0]) (by simp [hw₁_dual]),
    CotangentLieAlgebra.ext (by simp [hw₂_act, ha0]) (by simp [hw₂_dual])⟩

private lemma exists_autLift_twisted_of_e0_mem_sl2 (H₁ : LieSubalgebra ℝ Sl2Cot)
    (hH₁_orth : H₁.toSubmodule = (CotangentLieAlgebra.metric ℝ
      (SpecialLinear.sl (Fin 2) ℝ)).orthogonal (Sl2Orth H₁))
    {b : ℝ} (hb0 : b ≠ 0) (w₁ w₂ : Sl2Orth H₁)
    (hP₁_span : ∀ p ∈ Sl2Orth H₁,
      p = p.dual (sl2StdBasis 1) • w₁.1 + p.dual (sl2StdBasis 2) • w₂.1)
    (hw₁_eq : w₁.1 = CotangentLieAlgebra.inr (sl2DualStdBasis 1))
    (hw₂_eq : w₂.1 = CotangentLieAlgebra.mk (b • sl2StdBasis 0) (sl2DualStdBasis 2)) :
    ∃ F₂ : SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin 2) ℝ,
      H₁.map (CotangentLieAlgebra.autLift F₂).toLieHom = sl2FourDegTwisted := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![b⁻¹, 0; 0, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![b, 0; 0, 1]
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, hb0]
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, hb0]
  let F₂ := sl2ConjAut P Q hPQ hQP
  refine ⟨F₂, ?_⟩
  have hF₂_e0 : F₂.symm (sl2StdBasis 0) = b • sl2StdBasis 0 := by
    apply sl2_ext_entries <;> (simp only [F₂, val_symm_sl2ConjAut, P, Q, val_sl2StdBasis_zero,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; ring)
  have hF₂_e1 : F₂.symm (sl2StdBasis 1) = b⁻¹ • sl2StdBasis 1 := by
    apply sl2_ext_entries <;> (simp only [F₂, val_symm_sl2ConjAut, P, Q, val_sl2StdBasis_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; ring)
  have hF₂_e2 : F₂.symm (sl2StdBasis 2) = sl2StdBasis 2 := by
    apply sl2_ext_entries <;> simp only [F₂, val_symm_sl2ConjAut, P, Q, val_sl2StdBasis_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> simp [hb0]
  ext z
  have hmap_iff : z ∈ H₁.map (CotangentLieAlgebra.autLift F₂).toLieHom ↔
      (CotangentLieAlgebra.autLift F₂).symm z ∈ H₁.toSubmodule := by
    change z ∈ H₁.map (CotangentLieAlgebra.autLift F₂).toLieHom ↔
      (CotangentLieAlgebra.autLift F₂).symm z ∈ H₁
    rw [mem_map_lieSubalgebra]
    exact ⟨by rintro ⟨x, hx, rfl⟩
              simpa only [LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply] using hx,
      fun hz' ↦ ⟨_, hz', (CotangentLieAlgebra.autLift F₂).apply_symm_apply z⟩⟩
  change z ∈ H₁.map (CotangentLieAlgebra.autLift F₂).toLieHom ↔ z ∈ sl2FourDegTwisted
  rw [hmap_iff, hH₁_orth, M.mem_orthogonal_iff]
  let z' := (CotangentLieAlgebra.autLift F₂).symm z
  have hz'_act : z'.act = b • sl2StdBasis.repr z.act 0 • sl2StdBasis 0 +
      b⁻¹ • sl2StdBasis.repr z.act 1 • sl2StdBasis 1 +
      sl2StdBasis.repr z.act 2 • sl2StdBasis 2 := by
    simp only [z', CotangentLieAlgebra.symm_autLift, CotangentLieAlgebra.act_autLift]
    conv_lhs => rw [sl2_eq_sum_repr z.act]
    simp only [map_add, map_smul, hF₂_e0, hF₂_e1, hF₂_e2, smul_smul]; module
  have hz'_dual0 : z'.dual (sl2StdBasis 0) = b⁻¹ * z.dual (sl2StdBasis 0) := by
    simp only [z', CotangentLieAlgebra.symm_autLift, CotangentLieAlgebra.dual_autLift_apply,
      LieEquiv.symm_symm]
    have hF₂0 : F₂ (sl2StdBasis 0) = b⁻¹ • sl2StdBasis 0 := by
      apply F₂.symm.injective; change F₂.symm (F₂ _) = F₂.symm _
      rw [F₂.symm_apply_apply, map_smul, hF₂_e0, smul_smul, inv_mul_cancel₀ hb0, one_smul]
    rw [hF₂0, map_smul, smul_eq_mul]
  constructor
  · intro hz
    have hm1 : M (CotangentLieAlgebra.inr (sl2DualStdBasis 1)) z' = 0 :=
      hw₁_eq ▸ hz w₁.1 w₁.2
    have hm2 : M (CotangentLieAlgebra.mk (b • sl2StdBasis 0) (sl2DualStdBasis 2)) z' = 0 :=
      hw₂_eq ▸ hz w₂.1 w₂.2
    have h1 : sl2StdBasis.repr z.act 1 = 0 := by
      dsimp only [M] at hm1; rw [sl2_metric_inr, hz'_act] at hm1; simpa [hb0] using hm1
    have h2 : sl2StdBasis.repr z.act 2 + b * (b⁻¹ * z.dual (sl2StdBasis 0)) = 0 := by
      dsimp only [M] at hm2; rw [CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.dual_mk,
        CotangentLieAlgebra.act_mk, map_smul, hz'_dual0, smul_eq_mul] at hm2
      have hd2 : sl2DualStdBasis 2 z'.act = sl2StdBasis.repr z.act 2 := by
        simp [hz'_act, sl2DualStdBasis_def]
      linarith only [hm2, hd2]
    rw [mul_inv_cancel_left₀ hb0] at h2; exact ⟨h1, h2⟩
  · rintro ⟨hz1, hz2⟩ p hp
    have hm1 : M w₁.1 z' = 0 := by
      rw [hw₁_eq]; dsimp only [M]; rw [sl2_metric_inr, hz'_act]; simp [hz1]
    have hm2 : M w₂.1 z' = 0 := by
      rw [hw₂_eq]; dsimp only [M]; rw [CotangentLieAlgebra.metric_apply,
        CotangentLieAlgebra.act_mk, CotangentLieAlgebra.dual_mk, map_smul, hz'_dual0,
        smul_eq_mul, mul_inv_cancel_left₀ hb0]
      have hd2 : sl2DualStdBasis 2 z'.act = sl2StdBasis.repr z.act 2 := by
        simp [hz'_act, sl2DualStdBasis_def]
      linarith only [hd2, hz2]
    exact sl2_cotMetric_span2_eq_zero (hP₁_span p hp) hm1 hm2

private lemma exists_autLift_of_e0_mem_sl2
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (F₁ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    (hdim : Module.finrank ℝ H = 4)
    (hdimK₁ : Module.finrank ℝ
      ((H.map (CotangentLieAlgebra.autLift F₁).toLieHom).comap
        (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (he0_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈
      H.map (CotangentLieAlgebra.autLift F₁).toLieHom) :
    ∃ F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆
        LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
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
    ext z; change z ∈ H₁.toSubmodule ↔ z.act ∈ ℝ ∙ sl2StdBasis 0
    rw [hH₁_orth, M.mem_orthogonal_iff]
    constructor
    · intro hz
      have hz1 : sl2StdBasis.repr z.act 1 = 0 := by
        have h := hz w₁.1 w₁.2; rw [hw₁_eq] at h
        dsimp only [M] at h; rwa [sl2_metric_inr] at h
      have hz2 : sl2StdBasis.repr z.act 2 = 0 := by
        have h := hz w₂.1 w₂.2; rw [hw₂_inr] at h
        dsimp only [M] at h; rwa [sl2_metric_inr] at h
      rw [Submodule.mem_span_singleton]
      exact ⟨sl2StdBasis.repr z.act 0, by simpa [hz1, hz2] using (sl2_eq_sum_repr z.act).symm⟩
    · intro hz p hp; obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
      have hm1 : M w₁.1 z = 0 := by
        rw [hw₁_eq]; dsimp only [M]; rw [sl2_metric_inr, ← ht, repr_smul_sl2]; norm_num
      have hm2 : M w₂.1 z = 0 := by
        rw [hw₂_inr]; dsimp only [M]; rw [sl2_metric_inr, ← ht, repr_smul_sl2]; norm_num
      exact sl2_cotMetric_span2_eq_zero (hP₁_span p hp) hm1 hm2
  · obtain ⟨F₂, hF₂⟩ := exists_autLift_twisted_of_e0_mem_sl2 H₁ hH₁_orth hb0 w₁ w₂
      hP₁_span hw₁_eq hw₂_eq
    refine ⟨F₁.trans F₂, Or.inr ?_⟩
    rw [← hF₂]; ext z; simp only [mem_map_lieSubalgebra]
    exact ⟨by rintro ⟨x, hx, rfl⟩
              exact ⟨(CotangentLieAlgebra.autLift F₁) x, ⟨x, hx, rfl⟩,
                CotangentLieAlgebra.ext (by simp) (by ext q; simp)⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
         exact ⟨x, hx, CotangentLieAlgebra.ext (by simp) (by ext q; simp)⟩⟩

private lemma sl2_e2_eig_neg2 {v : SpecialLinear.sl (Fin 2) ℝ}
    (hf : ⁅sl2StdBasis 2, v⁆ = -((2 : ℝ) • v)) :
    v = sl2StdBasis.repr v 1 • sl2StdBasis 1 := by
  conv_lhs at hf => rw [sl2_eq_sum_repr v]
  conv_rhs at hf => rw [sl2_eq_sum_repr v]
  have hr0 := congrArg (fun u ↦ sl2StdBasis.repr u 0) hf
  have hr2 := congrArg (fun u ↦ sl2StdBasis.repr u 2) hf
  simp only [lie_add, lie_smul, lie_self, lie_sl2_20, lie_sl2_21, smul_zero, add_zero, smul_neg,
    smul_add, smul_smul, map_add, map_neg, map_smul, sl2StdBasis.repr_self, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, smul_eq_mul] at hr0 hr2
  norm_num at hr0 hr2
  have hc0 : sl2StdBasis.repr v 0 = 0 := by linarith
  have hc2 : sl2StdBasis.repr v 2 = 0 := by linarith
  have h := sl2_eq_sum_repr v; rwa [hc0, hc2, zero_smul, zero_add, zero_smul, add_zero] at h

private lemma sl2_e2_eig_pos2 {v : SpecialLinear.sl (Fin 2) ℝ}
    (hf : ⁅sl2StdBasis 2, v⁆ = (2 : ℝ) • v) :
    v = sl2StdBasis.repr v 0 • sl2StdBasis 0 := by
  conv_lhs at hf => rw [sl2_eq_sum_repr v]
  conv_rhs at hf => rw [sl2_eq_sum_repr v]
  have hr1 := congrArg (fun u ↦ sl2StdBasis.repr u 1) hf
  have hr2 := congrArg (fun u ↦ sl2StdBasis.repr u 2) hf
  simp only [lie_add, lie_smul, lie_self, lie_sl2_20, lie_sl2_21, smul_zero, add_zero, smul_neg,
    smul_add, smul_smul, map_add, map_neg, map_smul, sl2StdBasis.repr_self, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, smul_eq_mul] at hr1 hr2
  norm_num at hr1 hr2
  have hc1 : sl2StdBasis.repr v 1 = 0 := by linarith
  have hc2 : sl2StdBasis.repr v 2 = 0 := by linarith
  have h := sl2_eq_sum_repr v; rwa [hc1, hc2, zero_smul, add_zero, zero_smul, add_zero] at h

private lemma orth_basis_of_e2_mem_sl2 (H₁ : LieSubalgebra ℝ Sl2Cot)
    (hdimH₁ : Module.finrank ℝ H₁ = 4)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (he2_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ H₁) :
    ∃ (a b : ℝ) (w₁ w₂ : Sl2Orth H₁),
      (∀ p ∈ Sl2Orth H₁,
        p = p.dual (sl2StdBasis 0) • w₁.1 + p.dual (sl2StdBasis 1) • w₂.1) ∧
      w₁.1.dual = sl2DualStdBasis 0 ∧ w₂.1.dual = sl2DualStdBasis 1 ∧
      w₁.1.act = a • sl2StdBasis 1 ∧ w₂.1.act = b • sl2StdBasis 0 := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  let P₁ := M.orthogonal H₁.toSubmodule
  have hprops := orth_four_props_sl2 H₁ hdimH₁
  have hdimP₁ : Module.finrank ℝ P₁ = 2 := hprops.1
  have hP₁_stab := hprops.2.1
  let proj : P₁ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun p := ![p.1.dual (sl2StdBasis 0), p.1.dual (sl2StdBasis 1)]
      map_add' _ _ := by ext j; fin_cases j <;> rfl
      map_smul' _ _ := by ext j; fin_cases j <;> rfl }
  have hdual2 (w : P₁) : w.1.dual (sl2StdBasis 2) = 0 := by
    have h := (M.mem_orthogonal_iff.mp w.2) _ he2_H₁
    dsimp only [M] at h; rwa [sl2_metric_inl] at h
  have hex := exists_orth_basis_of_proj P₁
    (fun _ hz hd ↦ snd_inj_on_orth_of_finrank_four_comap_one H₁ hdimH₁ hdimK₁ hz hd)
    hdimP₁ proj fun p hp ↦ ⟨congrFun hp 0, congrFun hp 1, hdual2 p⟩
  let w₁ := hex.choose; let w₂ := hex.choose_spec.choose
  obtain ⟨hw₁_p, hw₂_p, hspan, hinj⟩ := hex.choose_spec.choose_spec
  have hw₁_dual : w₁.1.dual = sl2DualStdBasis 0 := by
    rw [sl2Dual_eq_sum w₁.1.dual, show w₁.1.dual (sl2StdBasis 0) = 1 from congrFun hw₁_p 0,
      show w₁.1.dual (sl2StdBasis 1) = 0 from congrFun hw₁_p 1, hdual2 w₁]
    simp only [one_smul, zero_smul, add_zero]
  have hw₂_dual : w₂.1.dual = sl2DualStdBasis 1 := by
    rw [sl2Dual_eq_sum w₂.1.dual, show w₂.1.dual (sl2StdBasis 0) = 0 from congrFun hw₂_p 0,
      show w₂.1.dual (sl2StdBasis 1) = 1 from congrFun hw₂_p 1, hdual2 w₂]
    simp only [zero_smul, one_smul, zero_add, add_zero]
  have hP₁_span : ∀ p ∈ P₁,
      p = p.dual (sl2StdBasis 0) • w₁.1 + p.dual (sl2StdBasis 1) • w₂.1 :=
    fun p hp ↦ congrArg Subtype.val (hspan ⟨p, hp⟩)
  have hbr_w₁ : ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₁.1⁆ =
      -((2 : ℝ) • w₁.1) := by
    let bw₁ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₁.1⁆,
      hP₁_stab _ he2_H₁ w₁.1 w₁.2⟩
    suffices bw₁ = -((2 : ℝ) • w₁) from congrArg Subtype.val this
    apply hinj; rw [proj.map_neg, proj.map_smul, hw₁_p]
    have hs : bw₁.1.dual = ⁅sl2StdBasis 2, w₁.1.dual⁆ := dual_lie_inl _ _
    rw [hw₁_dual, lie_sl2_dual 2 0] at hs; ext j; fin_cases j
    · change bw₁.1.dual (sl2StdBasis 0) = -(2 * 1); rw [hs]
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, sl2DualStdBasis_basis]; norm_num
    · change bw₁.1.dual (sl2StdBasis 1) = -(2 * 0); rw [hs]
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, sl2DualStdBasis_basis]; norm_num
  have hbr_w₂ :
      ⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₂.1⁆ = (2 : ℝ) • w₂.1 := by
    let bw₂ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w₂.1⁆,
      hP₁_stab _ he2_H₁ w₂.1 w₂.2⟩
    suffices bw₂ = (2 : ℝ) • w₂ from congrArg Subtype.val this
    apply hinj; rw [proj.map_smul, hw₂_p]
    have hs : bw₂.1.dual = ⁅sl2StdBasis 2, w₂.1.dual⁆ := dual_lie_inl _ _
    rw [hw₂_dual, lie_sl2_dual 2 1] at hs; ext j; fin_cases j
    · change bw₂.1.dual (sl2StdBasis 0) = 2 * 0; rw [hs]
      simp only [LinearMap.smul_apply, sl2DualStdBasis_basis]; norm_num
    · change bw₂.1.dual (sl2StdBasis 1) = 2 * 1; rw [hs]
      simp only [LinearMap.smul_apply, sl2DualStdBasis_basis]; norm_num
  have hw₁_act : w₁.1.act = sl2StdBasis.repr w₁.1.act 1 • sl2StdBasis 1 := by
    have hf := congrArg LieAlgebra.DoubleExtension.act hbr_w₁
    rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl,
      LieAlgebra.DoubleExtension.neg_act, LieAlgebra.DoubleExtension.smul_act] at hf
    exact sl2_e2_eig_neg2 hf
  have hw₂_act : w₂.1.act = sl2StdBasis.repr w₂.1.act 0 • sl2StdBasis 0 := by
    have hf := congrArg LieAlgebra.DoubleExtension.act hbr_w₂
    rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl,
      LieAlgebra.DoubleExtension.smul_act] at hf
    exact sl2_e2_eig_pos2 hf
  exact ⟨_, _, w₁, w₂, hP₁_span, hw₁_dual, hw₂_dual, hw₁_act, hw₂_act⟩

private lemma eq_sl2FourDegE3_of_e2_mem_sl2 (H₁ : LieSubalgebra ℝ Sl2Cot)
    (hdimH₁ : Module.finrank ℝ H₁ = 4) (hdegH₁ : H₁.toSubmodule ⊓ Sl2Orth H₁ ≠ ⊥)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (he2_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ H₁) :
    H₁ = sl2FourDegE3 := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  have hM : IsQuadraticLieForm M := inferInstance
  obtain ⟨_, _, hH₁_orth⟩ := orth_four_props_sl2 H₁ hdimH₁
  obtain ⟨a, b, ⟨w₁, hw₁_mem⟩, ⟨w₂, hw₂_mem⟩, hP₁_span, hw₁_dual, hw₂_dual,
    hw₁_act, hw₂_act⟩ := orth_basis_of_e2_mem_sl2 H₁ hdimH₁ hdimK₁ he2_H₁
  dsimp only at hP₁_span hw₁_dual hw₂_dual hw₁_act hw₂_act
  have hMw11 : M w₁ w₁ = 0 := by
    dsimp only [M]; rw [CotangentLieAlgebra.metric_apply, hw₁_act, hw₁_dual]
    simp only [map_smul, sl2DualStdBasis_basis, smul_eq_mul]; norm_num
  have hMw22 : M w₂ w₂ = 0 := by
    dsimp only [M]; rw [CotangentLieAlgebra.metric_apply, hw₂_act, hw₂_dual]
    simp only [map_smul, sl2DualStdBasis_basis, smul_eq_mul]; norm_num
  have hMw12 : M w₁ w₂ = a + b := by
    dsimp only [M]
    rw [CotangentLieAlgebra.metric_apply, hw₁_act, hw₁_dual, hw₂_act, hw₂_dual]
    simp only [map_smul, sl2DualStdBasis_basis, smul_eq_mul]; norm_num; ring
  have hab0 : a + b = 0 := by
    obtain ⟨z, ⟨hzH, hzP⟩, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdegH₁
    have hz_eq := hP₁_span z hzP
    have hne_c : z.dual (sl2StdBasis 0) ≠ 0 ∨ z.dual (sl2StdBasis 1) ≠ 0 := by
      by_contra! hall; exact hz_ne (by rw [hz_eq, hall.1, hall.2, zero_smul, zero_smul, add_zero])
    have hm1 : M z w₁ = 0 := (M.mem_orthogonal_iff.mp hw₁_mem) z hzH
    have hm2 : M z w₂ = 0 := (M.mem_orthogonal_iff.mp hw₂_mem) z hzH
    dsimp only [M] at hm1 hm2
    rw [sl2_cotMetric_span2_eval hz_eq, hM.isSymm.eq w₂ w₁, hMw11, hMw12] at hm1
    rw [sl2_cotMetric_span2_eval hz_eq, hMw12, hMw22] at hm2
    rcases hne_c with hc0 | hc1
    · exact (mul_eq_zero.mp (by simpa using hm2)).resolve_left hc0
    · exact (mul_eq_zero.mp (by simpa using hm1)).resolve_left hc1
  have hb_eq : b = -a := by linarith
  have ha0 : a = 0 := by
    have hw₁_H₁ : w₁ ∈ H₁ := by
      change w₁ ∈ H₁.toSubmodule; rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
      dsimp only [M]; rw [sl2_cotMetric_span2_eval (hP₁_span p hp), hM.isSymm.eq w₂ w₁,
        hMw11, hMw12, hab0]; ring
    have he3s_H₁ : CotangentLieAlgebra.inr (sl2DualStdBasis 2) ∈ H₁ := by
      change CotangentLieAlgebra.inr (sl2DualStdBasis 2) ∈ H₁.toSubmodule
      have m1 : M w₁ (CotangentLieAlgebra.inr (sl2DualStdBasis 2)) = 0 := by
        rw [hM.isSymm.eq w₁ _]; dsimp only [M]
        rw [sl2_metric_inr, hw₁_act, repr_smul_sl2]; norm_num
      have m2 : M w₂ (CotangentLieAlgebra.inr (sl2DualStdBasis 2)) = 0 := by
        rw [hM.isSymm.eq w₂ _]; dsimp only [M]
        rw [sl2_metric_inr, hw₂_act, repr_smul_sl2]; norm_num
      rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
      exact sl2_cotMetric_span2_eq_zero (hP₁_span p hp) m1 m2
    have hbr_mem : ⁅CotangentLieAlgebra.inr (sl2DualStdBasis 2), w₁⁆ ∈ H₁.toSubmodule :=
      H₁.lie_mem he3s_H₁ hw₁_H₁
    rw [hH₁_orth, M.mem_orthogonal_iff] at hbr_mem; have hm := hbr_mem w₂ hw₂_mem
    have hbr_eq : ⁅CotangentLieAlgebra.inr (sl2DualStdBasis 2), w₁⁆ =
        CotangentLieAlgebra.inr ((-a) • sl2DualStdBasis 0) := by
      refine CotangentLieAlgebra.ext (by simp) ?_
      have hs : (⁅CotangentLieAlgebra.inr (sl2DualStdBasis 2), w₁⁆).dual =
          -⁅w₁.act, sl2DualStdBasis 2⁆ := by ext q; simp
      rw [hs, CotangentLieAlgebra.dual_inr, hw₁_act, smul_lie, lie_sl2_dual 1 2]; module
    rw [hbr_eq] at hm; dsimp only [M] at hm
    rw [hM.isSymm.eq w₂ _, map_smul, map_smul, LinearMap.smul_apply, sl2_metric_inr, hw₂_act,
      hb_eq, repr_smul_sl2] at hm
    norm_num at hm; exact hm
  have hw₁_eq : w₁ = CotangentLieAlgebra.inr (sl2DualStdBasis 0) :=
    CotangentLieAlgebra.ext (by simp [hw₁_act, ha0]) (by simp [hw₁_dual])
  have hw₂_eq : w₂ = CotangentLieAlgebra.inr (sl2DualStdBasis 1) :=
    CotangentLieAlgebra.ext (by simp [hw₂_act, hb_eq, ha0]) (by simp [hw₂_dual])
  ext z; change z ∈ H₁.toSubmodule ↔ z.act ∈ ℝ ∙ sl2StdBasis 2
  rw [hH₁_orth, M.mem_orthogonal_iff]
  constructor
  · intro hz
    have hz0 : sl2StdBasis.repr z.act 0 = 0 := by
      have h := hz w₁ hw₁_mem; rw [hw₁_eq] at h
      dsimp only [M] at h; rwa [sl2_metric_inr] at h
    have hz1 : sl2StdBasis.repr z.act 1 = 0 := by
      have h := hz w₂ hw₂_mem; rw [hw₂_eq] at h
      dsimp only [M] at h; rwa [sl2_metric_inr] at h
    rw [Submodule.mem_span_singleton]
    exact ⟨sl2StdBasis.repr z.act 2, by simpa [hz0, hz1] using (sl2_eq_sum_repr z.act).symm⟩
  · intro hz p hp; obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
    have hm1 : M w₁ z = 0 := by
      rw [hw₁_eq]; dsimp only [M]; rw [sl2_metric_inr, ← ht, repr_smul_sl2]; norm_num
    have hm2 : M w₂ z = 0 := by
      rw [hw₂_eq]; dsimp only [M]; rw [sl2_metric_inr, ← ht, repr_smul_sl2]; norm_num
    exact sl2_cotMetric_span2_eq_zero (hP₁_span p hp) hm1 hm2

private lemma orth_basis_of_g0_mem_sl2 (H₁ : LieSubalgebra ℝ Sl2Cot)
    (hdimH₁ : Module.finrank ℝ H₁ = 4)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (hg₀_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0 - sl2StdBasis 1) ∈ H₁) :
    ∃ (p₀ q₀ : ℝ) (w₁ w₂ : Sl2Orth H₁),
      (∀ p ∈ Sl2Orth H₁,
        p = p.dual (sl2StdBasis 0) • w₁.1 + p.dual (sl2StdBasis 2) • w₂.1) ∧
      w₁.1.dual = sl2DualStdBasis 0 + sl2DualStdBasis 1 ∧ w₂.1.dual = sl2DualStdBasis 2 ∧
      w₁.1.act = p₀ • (sl2StdBasis 0 + sl2StdBasis 1) + q₀ • sl2StdBasis 2 ∧
      w₂.1.act =
        (-(q₀ / 2)) • (sl2StdBasis 0 + sl2StdBasis 1) + (p₀ / 2) • sl2StdBasis 2 := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  let P₁ := M.orthogonal H₁.toSubmodule
  have hprops := orth_four_props_sl2 H₁ hdimH₁
  have hdimP₁ : Module.finrank ℝ P₁ = 2 := hprops.1
  have hP₁_stab := hprops.2.1
  let g₀ := sl2StdBasis 0 - sl2StdBasis 1
  let proj : P₁ →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun p := ![p.1.dual (sl2StdBasis 0), p.1.dual (sl2StdBasis 2)]
      map_add' _ _ := by ext j; fin_cases j <;> rfl
      map_smul' _ _ := by ext j; fin_cases j <;> rfl }
  have hp_eq_01 : ∀ p ∈ P₁, p.dual (sl2StdBasis 1) = p.dual (sl2StdBasis 0) := by
    intro p hp; have hm := (M.mem_orthogonal_iff.mp hp) _ hg₀_H₁; dsimp only [M, g₀] at hm
    rw [sl2_metric_inl, map_sub] at hm; linarith
  have hex := exists_orth_basis_of_proj P₁
    (fun _ hz hd ↦ snd_inj_on_orth_of_finrank_four_comap_one H₁ hdimH₁ hdimK₁ hz hd)
    hdimP₁ proj fun p hp ↦
      ⟨congrFun hp 0, (hp_eq_01 p.1 p.2).trans (congrFun hp 0), congrFun hp 1⟩
  let w₁ := hex.choose; let w₂ := hex.choose_spec.choose
  obtain ⟨hw₁_p, hw₂_p, hspan, hinj⟩ := hex.choose_spec.choose_spec
  have hw₁_dual : w₁.1.dual = sl2DualStdBasis 0 + sl2DualStdBasis 1 := by
    have hp0 : w₁.1.dual (sl2StdBasis 0) = 1 := congrFun hw₁_p 0
    rw [sl2Dual_eq_sum w₁.1.dual, hp0, (hp_eq_01 w₁.1 w₁.2).trans hp0,
      show w₁.1.dual (sl2StdBasis 2) = 0 from congrFun hw₁_p 1]
    simp only [one_smul, zero_smul, add_zero]
  have hw₂_dual : w₂.1.dual = sl2DualStdBasis 2 := by
    have hp0 : w₂.1.dual (sl2StdBasis 0) = 0 := congrFun hw₂_p 0
    rw [sl2Dual_eq_sum w₂.1.dual, hp0, (hp_eq_01 w₂.1 w₂.2).trans hp0,
      show w₂.1.dual (sl2StdBasis 2) = 1 from congrFun hw₂_p 1]
    simp only [zero_smul, one_smul, zero_add]
  have hP₁_span : ∀ p ∈ P₁,
      p = p.dual (sl2StdBasis 0) • w₁.1 + p.dual (sl2StdBasis 2) • w₂.1 :=
    fun p hp ↦ congrArg Subtype.val (hspan ⟨p, hp⟩)
  have hbr_w₁ : ⁅CotangentLieAlgebra.inl (K := ℝ) g₀, w₁.1⁆ = (4 : ℝ) • w₂.1 := by
    let bw₁ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) g₀, w₁.1⁆,
      hP₁_stab _ hg₀_H₁ w₁.1 w₁.2⟩
    suffices bw₁ = (4 : ℝ) • w₂ from congrArg Subtype.val this
    apply hinj; rw [proj.map_smul, hw₂_p]
    have hs : bw₁.1.dual = ⁅g₀, w₁.1.dual⁆ := dual_lie_inl _ _
    have hcalc :
        ⁅g₀, sl2DualStdBasis 0 + sl2DualStdBasis 1⁆ = (4 : ℝ) • sl2DualStdBasis 2 := by
      simp only [g₀, sub_lie, lie_add, lie_sl2_dual 0 0, lie_sl2_dual 0 1,
        lie_sl2_dual 1 0, lie_sl2_dual 1 1]; module
    rw [hw₁_dual, hcalc] at hs; ext j; fin_cases j
    · change bw₁.1.dual (sl2StdBasis 0) = 4 * 0; rw [hs]
      simp only [LinearMap.smul_apply, sl2DualStdBasis_basis]; norm_num
    · change bw₁.1.dual (sl2StdBasis 2) = 4 * 1; rw [hs]
      simp only [LinearMap.smul_apply, sl2DualStdBasis_basis]; norm_num
  have hbr_w₂ : ⁅CotangentLieAlgebra.inl (K := ℝ) g₀, w₂.1⁆ = -w₁.1 := by
    let bw₂ : P₁ := ⟨⁅CotangentLieAlgebra.inl (K := ℝ) g₀, w₂.1⁆,
      hP₁_stab _ hg₀_H₁ w₂.1 w₂.2⟩
    suffices bw₂ = -w₁ from congrArg Subtype.val this
    apply hinj; rw [proj.map_neg, hw₁_p]
    have hs : bw₂.1.dual = ⁅g₀, w₂.1.dual⁆ := dual_lie_inl _ _
    have hcalc : ⁅g₀, sl2DualStdBasis 2⁆ = -(sl2DualStdBasis 0 + sl2DualStdBasis 1) := by
      simp only [g₀, sub_lie, lie_sl2_dual 0 2, lie_sl2_dual 1 2]; module
    rw [hw₂_dual, hcalc] at hs; ext j; fin_cases j
    · change bw₂.1.dual (sl2StdBasis 0) = -1; rw [hs]
      simp only [LinearMap.neg_apply, LinearMap.add_apply, sl2DualStdBasis_basis]; norm_num
    · change bw₂.1.dual (sl2StdBasis 2) = -0; rw [hs]
      simp only [LinearMap.neg_apply, LinearMap.add_apply, sl2DualStdBasis_basis]; norm_num
  let p₀ := sl2StdBasis.repr w₁.1.act 0; let q₀ := sl2StdBasis.repr w₁.1.act 2
  have hact_rel : sl2StdBasis.repr w₁.1.act 1 = p₀ ∧
      w₂.1.act = (-(q₀ / 2)) • (sl2StdBasis 0 + sl2StdBasis 1) +
        (p₀ / 2) • sl2StdBasis 2 := by
    have hf1 := congrArg LieAlgebra.DoubleExtension.act hbr_w₁
    have hf2 := congrArg LieAlgebra.DoubleExtension.act hbr_w₂
    rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl,
      LieAlgebra.DoubleExtension.smul_act] at hf1
    rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl,
      LieAlgebra.DoubleExtension.neg_act] at hf2
    have hw₂_from_1 : w₂.1.act = (1 / 4 : ℝ) • ⁅g₀, w₁.1.act⁆ := by
      rw [hf1, smul_smul]; norm_num
    have hg_w₁ : ⁅g₀, w₁.1.act⁆ = (-2 * q₀) • (sl2StdBasis 0 + sl2StdBasis 1) +
        (p₀ + sl2StdBasis.repr w₁.1.act 1) • sl2StdBasis 2 := by
      change ⁅sl2StdBasis 0 - sl2StdBasis 1, w₁.1.act⁆ =
        (-2 * sl2StdBasis.repr w₁.1.act 2) • (sl2StdBasis 0 + sl2StdBasis 1) +
        (sl2StdBasis.repr w₁.1.act 0 + sl2StdBasis.repr w₁.1.act 1) • sl2StdBasis 2
      conv_lhs => rw [sl2_eq_sum_repr w₁.1.act]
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
    have hp_eq : sl2StdBasis.repr w₁.1.act 1 = p₀ := by
      linarith [show p₀ = sl2StdBasis.repr w₁.1.act 0 from rfl]
    exact ⟨hp_eq, by rw [hw₂_from_1, hg_w₁, hp_eq]; module⟩
  have hw₁_act :
      w₁.1.act = p₀ • (sl2StdBasis 0 + sl2StdBasis 1) + q₀ • sl2StdBasis 2 := by
    have h := sl2_eq_sum_repr w₁.1.act; rw [hact_rel.1] at h; rw [h]; module
  exact ⟨p₀, q₀, w₁, w₂, hP₁_span, hw₁_dual, hw₂_dual, hw₁_act, hact_rel.2⟩

private lemma ell_q0_zero (H₁ : LieSubalgebra ℝ Sl2Cot)
    (hH₁_orth : H₁.toSubmodule = (CotangentLieAlgebra.metric ℝ
      (SpecialLinear.sl (Fin 2) ℝ)).orthogonal (Sl2Orth H₁))
    {q₀ : ℝ} {w₁ w₂ : Sl2Orth H₁}
    (hP₁_span : ∀ p ∈ Sl2Orth H₁,
      p = p.dual (sl2StdBasis 0) • w₁.1 + p.dual (sl2StdBasis 2) • w₂.1)
    (hw₁_act : w₁.1.act = q₀ • sl2StdBasis 2)
    (hw₂_act : w₂.1.act = (-(q₀ / 2)) • (sl2StdBasis 0 + sl2StdBasis 1))
    (hw₁_H₁ : w₁.1 ∈ H₁) : q₀ = 0 := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  have hM : IsQuadraticLieForm M := inferInstance
  let u₂ : Sl2Cot := CotangentLieAlgebra.inr (sl2DualStdBasis 0 - sl2DualStdBasis 1)
  have hu₂_H₁ : u₂ ∈ H₁ := by
    change u₂ ∈ H₁.toSubmodule; rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
    have m1 : M w₁.1 u₂ = 0 := by
      rw [hM.isSymm.eq w₁.1 u₂]; dsimp only [M, u₂]
      rw [CotangentLieAlgebra.metric_apply, hw₁_act]
      simp only [map_sub, map_smul, smul_eq_mul]; norm_num
    have m2 : M w₂.1 u₂ = 0 := by
      rw [hM.isSymm.eq w₂.1 u₂]; dsimp only [M, u₂]
      rw [CotangentLieAlgebra.metric_apply, hw₂_act]
      simp only [map_sub, map_add, map_smul, smul_eq_mul]; norm_num
    exact sl2_cotMetric_span2_eq_zero (hP₁_span p hp) m1 m2
  have hbr_mem : ⁅u₂, w₁.1⁆ ∈ H₁.toSubmodule := H₁.lie_mem hu₂_H₁ hw₁_H₁
  rw [hH₁_orth, M.mem_orthogonal_iff] at hbr_mem
  have hm := hbr_mem w₂.1 w₂.2
  have hbr_eq : ⁅u₂, w₁.1⁆ =
      CotangentLieAlgebra.inr ((2 * q₀) • (sl2DualStdBasis 0 + sl2DualStdBasis 1)) := by
    refine CotangentLieAlgebra.ext (by simp [u₂]) ?_
    have hs : (⁅u₂, w₁.1⁆).dual =
        -⁅w₁.1.act, sl2DualStdBasis 0 - sl2DualStdBasis 1⁆ := by ext q; simp [u₂]; ring
    rw [hs, CotangentLieAlgebra.dual_inr, hw₁_act, smul_lie, lie_sub,
      lie_sl2_dual 2 0, lie_sl2_dual 2 1]; module
  rw [hbr_eq] at hm; dsimp only [M] at hm
  rw [hM.isSymm.eq w₂.1 _, CotangentLieAlgebra.metric_apply, hw₂_act] at hm
  simp only [map_smul, map_add, smul_eq_mul] at hm
  norm_num at hm; linarith only [hm]

private lemma eq_sl2FourDegElliptic_p0_q0_zero (H₁ : LieSubalgebra ℝ Sl2Cot)
    (hdegH₁ : H₁.toSubmodule ⊓ Sl2Orth H₁ ≠ ⊥)
    (hH₁_orth : H₁.toSubmodule = (CotangentLieAlgebra.metric ℝ
      (SpecialLinear.sl (Fin 2) ℝ)).orthogonal (Sl2Orth H₁))
    {p₀ q₀ : ℝ} {w₁ w₂ : Sl2Orth H₁}
    (hP₁_span : ∀ p ∈ Sl2Orth H₁,
      p = p.dual (sl2StdBasis 0) • w₁.1 + p.dual (sl2StdBasis 2) • w₂.1)
    (hw₁_dual : w₁.1.dual = sl2DualStdBasis 0 + sl2DualStdBasis 1)
    (hw₂_dual : w₂.1.dual = sl2DualStdBasis 2)
    (hw₁_act : w₁.1.act = p₀ • (sl2StdBasis 0 + sl2StdBasis 1) + q₀ • sl2StdBasis 2)
    (hw₂_act : w₂.1.act =
      (-(q₀ / 2)) • (sl2StdBasis 0 + sl2StdBasis 1) + (p₀ / 2) • sl2StdBasis 2) :
    p₀ = 0 ∧ q₀ = 0 := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  have hM : IsQuadraticLieForm M := inferInstance
  have hMw11 : M w₁.1 w₁.1 = 4 * p₀ := by
    dsimp only [M]; rw [CotangentLieAlgebra.metric_apply, hw₁_act, hw₁_dual]
    simp only [LinearMap.add_apply, map_add, map_smul, sl2DualStdBasis_basis, smul_eq_mul]
    norm_num; ring
  have hMw22 : M w₂.1 w₂.1 = p₀ := by
    dsimp only [M]; rw [CotangentLieAlgebra.metric_apply, hw₂_act, hw₂_dual]
    simp only [map_add, map_smul, sl2DualStdBasis_basis, smul_eq_mul]; norm_num
  have hMw12 : M w₁.1 w₂.1 = 0 := by
    dsimp only [M]
    rw [CotangentLieAlgebra.metric_apply, hw₁_act, hw₂_act, hw₁_dual, hw₂_dual]
    simp only [LinearMap.add_apply, map_add, map_smul, sl2DualStdBasis_basis, smul_eq_mul]
    norm_num
  have hp0_zero : p₀ = 0 := by
    have hz_ex := Submodule.exists_mem_ne_zero_of_ne_bot hdegH₁
    let z := hz_ex.choose
    have hzH : z ∈ H₁.toSubmodule := hz_ex.choose_spec.1.1
    have hzP : z ∈ M.orthogonal H₁.toSubmodule := hz_ex.choose_spec.1.2
    have hz_ne : z ≠ 0 := hz_ex.choose_spec.2
    have hz_eq := hP₁_span z hzP
    have hne_c : z.dual (sl2StdBasis 0) ≠ 0 ∨ z.dual (sl2StdBasis 2) ≠ 0 := by
      by_contra! hall
      exact hz_ne (by rw [hz_eq, hall.1, hall.2, zero_smul, zero_smul, add_zero])
    have hm1 : M z w₁.1 = 0 := (M.mem_orthogonal_iff.mp w₁.2) z hzH
    have hm2 : M z w₂.1 = 0 := (M.mem_orthogonal_iff.mp w₂.2) z hzH
    dsimp only [M] at hm1 hm2
    rw [sl2_cotMetric_span2_eval hz_eq, hM.isSymm.eq w₂.1 w₁.1, hMw11, hMw12] at hm1
    rw [sl2_cotMetric_span2_eval hz_eq, hMw12, hMw22] at hm2
    rcases hne_c with hc0 | hc2
    · linarith only [(mul_eq_zero.mp (by simpa using hm1)).resolve_left hc0]
    · exact (mul_eq_zero.mp (by simpa using hm2)).resolve_left hc2
  have hw₁_H₁ : w₁.1 ∈ H₁ := by
    change w₁.1 ∈ H₁.toSubmodule; rw [hH₁_orth, M.mem_orthogonal_iff]; intro p hp
    dsimp only [M]; rw [sl2_cotMetric_span2_eval (hP₁_span p hp), hM.isSymm.eq w₂.1 w₁.1,
      hMw11, hMw12, hp0_zero]; ring
  have hw₁_act' : w₁.1.act = q₀ • sl2StdBasis 2 := by
    rw [hw₁_act, hp0_zero, zero_smul, zero_add]
  have hw₂_act' : w₂.1.act = (-(q₀ / 2)) • (sl2StdBasis 0 + sl2StdBasis 1) := by
    rw [hw₂_act, hp0_zero, zero_div, zero_smul, add_zero]
  exact ⟨hp0_zero, ell_q0_zero H₁ hH₁_orth hP₁_span hw₁_act' hw₂_act' hw₁_H₁⟩

private lemma eq_sl2FourDegElliptic_of_g0_mem_sl2 (H₁ : LieSubalgebra ℝ Sl2Cot)
    (hdimH₁ : Module.finrank ℝ H₁ = 4) (hdegH₁ : H₁.toSubmodule ⊓ Sl2Orth H₁ ≠ ⊥)
    (hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1)
    (hg₀_H₁ : CotangentLieAlgebra.inl (sl2StdBasis 0 - sl2StdBasis 1) ∈ H₁) :
    H₁ = sl2FourDegElliptic := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  let g₀ := sl2StdBasis 0 - sl2StdBasis 1
  obtain ⟨_, _, hH₁_orth⟩ := orth_four_props_sl2 H₁ hdimH₁
  obtain ⟨p₀, q₀, w₁, w₂, hP₁_span, hw₁_dual, hw₂_dual, hw₁_act, hw₂_act⟩ :=
    orth_basis_of_g0_mem_sl2 H₁ hdimH₁ hdimK₁ hg₀_H₁
  obtain ⟨hp0_zero, hq0_zero⟩ := eq_sl2FourDegElliptic_p0_q0_zero H₁ hdegH₁ hH₁_orth
    hP₁_span hw₁_dual hw₂_dual hw₁_act hw₂_act
  have hw₁_eq : w₁.1 = CotangentLieAlgebra.inr (sl2DualStdBasis 0) +
      CotangentLieAlgebra.inr (sl2DualStdBasis 1) := by
    rw [← map_add]
    exact CotangentLieAlgebra.ext (by simp [hw₁_act, hp0_zero, hq0_zero]) (by simp [hw₁_dual])
  have hw₂_eq : w₂.1 = CotangentLieAlgebra.inr (sl2DualStdBasis 2) :=
    CotangentLieAlgebra.ext (by simp [hw₂_act, hp0_zero, hq0_zero]) (by simp [hw₂_dual])
  ext z; change z ∈ H₁.toSubmodule ↔ z.act ∈ ℝ ∙ g₀
  rw [hH₁_orth, M.mem_orthogonal_iff]
  constructor
  · intro hz
    have hz01 : sl2StdBasis.repr z.act 0 + sl2StdBasis.repr z.act 1 = 0 := by
      have h := hz w₁.1 w₁.2; rw [hw₁_eq] at h; dsimp only [M] at h
      rwa [map_add, LinearMap.add_apply, sl2_metric_inr, sl2_metric_inr] at h
    have hz2 : sl2StdBasis.repr z.act 2 = 0 := by
      have h := hz w₂.1 w₂.2; rw [hw₂_eq] at h; dsimp only [M] at h; rwa [sl2_metric_inr] at h
    rw [Submodule.mem_span_singleton]; refine ⟨sl2StdBasis.repr z.act 0, ?_⟩
    have hz1 : sl2StdBasis.repr z.act 1 = -(sl2StdBasis.repr z.act 0) := by linarith
    have h := (sl2_eq_sum_repr z.act).symm
    rw [hz1, hz2, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h; exact h
  · intro hz p hp; obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
    have hm1 : M w₁.1 z = 0 := by
      rw [hw₁_eq]; dsimp only [M]
      rw [map_add, LinearMap.add_apply, sl2_metric_inr, sl2_metric_inr, ← ht]
      simp only [g₀, smul_sub, map_sub, Finsupp.sub_apply, repr_smul_sl2]; norm_num
    have hm2 : M w₂.1 z = 0 := by
      rw [hw₂_eq]; dsimp only [M]; rw [sl2_metric_inr, ← ht]
      simp only [g₀, smul_sub, map_sub, Finsupp.sub_apply, repr_smul_sl2]; norm_num
    exact sl2_cotMetric_span2_eq_zero (hP₁_span p hp) hm1 hm2

private lemma sl2_comap_inl_map_autLift (H : LieSubalgebra ℝ Sl2Cot)
    (F : SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin 2) ℝ) :
    (H.map (CotangentLieAlgebra.autLift F).toLieHom).comap (CotangentLieAlgebra.inl (K := ℝ)) =
      (H.comap (CotangentLieAlgebra.inl (K := ℝ))).map F.toLieHom := by
  ext u
  change CotangentLieAlgebra.inl u ∈ H.map (CotangentLieAlgebra.autLift F).toLieHom ↔
    u ∈ (H.comap (CotangentLieAlgebra.inl (K := ℝ))).map F.toLieHom
  rw [mem_map_lieSubalgebra, mem_map_lieSubalgebra]
  constructor
  · rintro ⟨z, hz, hzF⟩
    have hz_dual : z.dual = 0 := by
      ext q; simpa using congrArg
        (fun p : CotangentLieAlgebra ℝ (SpecialLinear.sl (Fin 2) ℝ) ↦ p.dual (F q)) hzF
    refine ⟨z.act, ?_, by simpa using congrArg LieAlgebra.DoubleExtension.act hzF⟩
    have heq : CotangentLieAlgebra.inl z.act = z :=
      CotangentLieAlgebra.ext (by simp) (by simp [hz_dual])
    change CotangentLieAlgebra.inl z.act ∈ H; rw [heq]; exact hz
  · rintro ⟨x, hx, hxF⟩
    exact ⟨CotangentLieAlgebra.inl x, hx,
      CotangentLieAlgebra.ext (by simpa using hxF) (by ext q; simp)⟩

/-- Repaired complete classification of 4-dimensional degenerate Lie subalgebras of
`T*𝔰𝔩(2, ℝ)`: every 4-dimensional degenerate Lie subalgebra `H` is mapped by `T*F` for some
`F ∈ Aut(𝔰𝔩(2, ℝ))` onto one of the five canonical subalgebras `sl2FourDegE1`,
`sl2FourDegTwisted`, `sl2FourDegE3`, `sl2FourDegElliptic`, or `sl2FourDegSplit`. -/
theorem exists_autLift_map_eq_of_finrank_four_degenerate_cotangentSl2
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdim : Module.finrank ℝ H = 4)
    (hdeg : H.toSubmodule ⊓ (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H.toSubmodule ≠ ⊥) :
    ∃ F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆
        LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
      let H' := H.map (CotangentLieAlgebra.autLift F).toLieHom
      H' = sl2FourDegE1 ∨ H' = sl2FourDegTwisted ∨ H' = sl2FourDegE3 ∨
        H' = sl2FourDegElliptic ∨ H' = sl2FourDegSplit := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  let K₀ := H.comap (CotangentLieAlgebra.inl (K := ℝ))
  have hK₀_ne_top : K₀ ≠ ⊤ :=
    CotangentLieAlgebra.comap_inl_ne_top_of_finrank_between H
      (by rw [finrank_sl2Real, hdim]; decide) (by rw [finrank_sl2Real, hdim]; decide)
  have hdimK₀_lt : Module.finrank ℝ K₀ < 3 := by
    have hlt : K₀.toSubmodule < ⊤ := lt_top_iff_ne_top.mpr fun ht ↦
      hK₀_ne_top (by ext x; exact SetLike.ext_iff.mp ht x)
    have hf := Submodule.finrank_lt_finrank_of_lt hlt; rwa [finrank_top, finrank_sl2Real] at hf
  have hrk := LinearMap.finrank_range_add_finrank_ker (sndDualMap H)
  have hrng_le : Module.finrank ℝ (LinearMap.range (sndDualMap H)) ≤ 3 :=
    (Submodule.finrank_le _).trans (by rw [Subspace.dual_finrank_eq, finrank_sl2Real])
  have hK₀_cases : Module.finrank ℝ K₀ = 2 ∨ Module.finrank ℝ K₀ = 1 := by
    have hk := (comapInlEquivKerSnd H).finrank_eq
    change Module.finrank ℝ K₀ = _ at hk
    rw [hdim, ← hk] at hrk; omega
  have hfin_aut (F : SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin 2) ℝ) :
      Module.finrank ℝ (H.map (CotangentLieAlgebra.autLift F).toLieHom) = 4 := by
    change Module.finrank ℝ
      (H.toSubmodule.map (CotangentLieAlgebra.autLift F).toLinearEquiv.toLinearMap) = 4
    rw [LinearEquiv.finrank_map_eq]; exact hdim
  rcases hK₀_cases with hdim2 | hdim1
  · obtain ⟨F, hF⟩ := exists_aut_sl2_two_dim_subalg K₀ hdim2
    refine ⟨F, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    exact eq_sl2FourDegSplit_of_borel_comap _ (hfin_aut F)
      ((sl2_comap_inl_map_autLift H F).trans hF)
  · let bK : Module.Basis (Fin 1) ℝ K₀ := (Module.finBasis ℝ K₀).reindex (finCongr hdim1)
    have hbK_ne : (bK 0).1 ≠ 0 := fun h ↦ bK.ne_zero 0 (Subtype.ext h)
    obtain ⟨F₁, c, hc, hF₁⟩ := exists_aut_sl2_one_dim hbK_ne
    let H₁ := H.map (CotangentLieAlgebra.autLift F₁).toLieHom
    have hdegH₁ : H₁.toSubmodule ⊓ M.orthogonal H₁.toSubmodule ≠ ⊥ :=
      (CotangentLieAlgebra.map_autLift_degenerate_iff F₁ H.toSubmodule).mpr hdeg
    have hdimK₁ : Module.finrank ℝ (H₁.comap (CotangentLieAlgebra.inl (K := ℝ))) = 1 := by
      rw [sl2_comap_inl_map_autLift]
      change Module.finrank ℝ (K₀.toSubmodule.map F₁.toLinearEquiv.toLinearMap) = 1
      rw [LinearEquiv.finrank_map_eq]; exact hdim1
    have hmem_scaled : ∀ {w : SpecialLinear.sl (Fin 2) ℝ},
        F₁ (bK 0).1 = c • w → CotangentLieAlgebra.inl w ∈ H₁ := fun {w} hw ↦ by
      have hm : CotangentLieAlgebra.inl (F₁ (bK 0).1) ∈ H₁ :=
        (mem_map_lieSubalgebra _ _ _).mpr ⟨CotangentLieAlgebra.inl (bK 0).1, (bK 0).2,
          CotangentLieAlgebra.ext (by simp) (by ext q; simp)⟩
      rw [hw] at hm
      simpa [← map_smul, smul_smul, inv_mul_cancel₀ hc] using H₁.smul_mem c⁻¹ hm
    rcases hF₁ with h_e0 | h_e2 | h_ell
    · obtain ⟨F, hF⟩ := exists_autLift_of_e0_mem_sl2 H F₁ hdim hdimK₁ (hmem_scaled h_e0)
      exact ⟨F, hF.elim Or.inl (Or.inr ∘ Or.inl)⟩
    · exact ⟨F₁, Or.inr (Or.inr (Or.inl (eq_sl2FourDegE3_of_e2_mem_sl2 H₁ (hfin_aut F₁)
        hdegH₁ hdimK₁ (hmem_scaled h_e2))))⟩
    · exact ⟨F₁, Or.inr (Or.inr (Or.inr (Or.inl (eq_sl2FourDegElliptic_of_g0_mem_sl2 H₁
        (hfin_aut F₁) hdegH₁ hdimK₁ (hmem_scaled h_ell)))))⟩

/-! ### Explicit 2-symplectic structure, refutation of Proposition 3.2, and exact classification on
$T^*\mathfrak{sl}(2, \mathbb{R})$ -/

private def cotSl2Xi (i j : Fin 3) :
    Module.Dual ℝ (CotangentLieAlgebra ℝ (SpecialLinear.sl (Fin 2) ℝ)) where
  toFun z := sl2StdBasis.repr z.act i + z.dual (sl2StdBasis j)
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

private lemma cotSl2Xi_apply (i j : Fin 3)
    (z : CotangentLieAlgebra ℝ (SpecialLinear.sl (Fin 2) ℝ)) :
    cotSl2Xi i j z = sl2StdBasis.repr z.act i + z.dual (sl2StdBasis j) := rfl

private abbrev cotSl2Xi1 := cotSl2Xi 2 0
private abbrev cotSl2Xi2 := cotSl2Xi 1 2

private lemma finrank_sl2FourDegSplit : Module.finrank ℝ sl2FourDegSplit = 4 := by
  let eSub : (Fin 4 → ℝ) ≃ₗ[ℝ] sl2FourDegSplit :=
    { toFun c := ⟨CotangentLieAlgebra.mk (c 0 • sl2StdBasis 0 + c 1 • sl2StdBasis 2)
          (c 2 • sl2DualStdBasis 1 + c 3 • sl2DualStdBasis 2),
        ⟨by simp, by simp [sl2DualStdBasis_def]⟩⟩
      map_add' a b := Subtype.ext (CotangentLieAlgebra.ext (by simp [add_smul]; abel)
        (by ext q; simp [add_smul]; abel))
      map_smul' r a := Subtype.ext (CotangentLieAlgebra.ext (by simp [smul_add, mul_smul])
        (by ext q; simp [smul_add, mul_smul]))
      invFun z := ![sl2StdBasis.repr z.1.act 0, sl2StdBasis.repr z.1.act 2,
        z.1.dual (sl2StdBasis 1), z.1.dual (sl2StdBasis 2)]
      left_inv c := by ext j; fin_cases j <;> simp [sl2DualStdBasis_def]
      right_inv z := Subtype.ext (CotangentLieAlgebra.ext
        (by have hf := sl2_eq_sum_repr z.1.act
            rw [z.2.1, zero_smul, add_zero] at hf; exact hf.symm)
        (by have hs := sl2Dual_eq_sum z.1.dual
            rw [z.2.2, zero_smul, zero_add] at hs; exact hs.symm)) }
  rw [← eSub.finrank_eq, Module.finrank_fin_fun]

private lemma cotSl2TwoSymplectic_ker :
    (⨅ i : Fin 2, LinearMap.ker
      ((![exactBilinForm (-cotSl2Xi1), exactBilinForm (-cotSl2Xi2)] : Fin 2 →
        LinearMap.BilinForm ℝ
          (CotangentLieAlgebra ℝ (SpecialLinear.sl (Fin 2) ℝ))) i)) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_iInf] at hx
  have ht1 (y) : cotSl2Xi 2 0 ⁅x, y⁆ = 0 := by
    simpa [exactBilinForm_apply] using LinearMap.congr_fun (LinearMap.mem_ker.mp (hx 0)) y
  have ht2 (y) : cotSl2Xi 1 2 ⁅x, y⁆ = 0 := by
    simpa [exactBilinForm_apply] using LinearMap.congr_fun (LinearMap.mem_ker.mp (hx 1)) y
  have hx1 : sl2StdBasis.repr x.act 1 = 0 := by
    have h := ht1 (CotangentLieAlgebra.inl (sl2StdBasis 0))
    rw [cotSl2Xi_apply, LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl] at h
    conv_lhs at h => rw [sl2_eq_sum_repr x.act]
    simp only [CotangentLieAlgebra.dual_lie_apply, CotangentLieAlgebra.act_inl,
      CotangentLieAlgebra.dual_inl, lie_self, map_zero, neg_zero, LinearMap.zero_apply,
      add_zero, add_lie, smul_lie, lie_sl2_10, lie_sl2_20, smul_zero, zero_add, smul_neg,
      map_add, map_neg, map_smul, sl2StdBasis.repr_self, Finsupp.add_apply,
      Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h
    norm_num at h; linarith
  have h_inr0 (q : SpecialLinear.sl (Fin 2) ℝ) :
      ⁅x, CotangentLieAlgebra.inr (sl2DualStdBasis 0)⁆.act = 0 ∧
      ⁅x, CotangentLieAlgebra.inr (sl2DualStdBasis 0)⁆.dual q =
        -sl2DualStdBasis 0 ⁅x.act, q⁆ :=
    ⟨by rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inr, lie_zero], by simp⟩
  have hx2 : sl2StdBasis.repr x.act 2 = 0 := by
    have h := ht1 (CotangentLieAlgebra.inr (sl2DualStdBasis 0))
    have ⟨ha, hd⟩ := h_inr0 (sl2StdBasis 0)
    rw [cotSl2Xi_apply, ha, map_zero, Finsupp.zero_apply, zero_add, hd, neg_eq_zero,
      sl2_eq_sum_repr x.act] at h
    simp only [add_lie, smul_lie, lie_self, lie_sl2_10, lie_sl2_20, smul_zero, zero_add,
      smul_neg, map_add, map_neg, map_smul, sl2DualStdBasis_def, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at h; norm_num at h; linarith only [h]
  have hx0 : sl2StdBasis.repr x.act 0 = 0 := by
    have h := ht2 (CotangentLieAlgebra.inr (sl2DualStdBasis 0))
    have ⟨ha, hd⟩ := h_inr0 (sl2StdBasis 2)
    rw [cotSl2Xi_apply, ha, map_zero, Finsupp.zero_apply, zero_add, hd, neg_eq_zero,
      sl2_eq_sum_repr x.act] at h
    simp only [add_lie, smul_lie, lie_self, lie_sl2_02, lie_sl2_12, smul_zero, add_zero,
      smul_neg, map_add, map_neg, map_smul, sl2DualStdBasis_def, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at h; norm_num at h; linarith only [h]
  have hx_act0 : x.act = 0 := by
    have hf := sl2_eq_sum_repr x.act; rw [hx0, hx1, hx2] at hf; simpa using hf
  have h1_act (u : SpecialLinear.sl (Fin 2) ℝ) :
      ⁅x, CotangentLieAlgebra.inl (K := ℝ) u⁆.act = 0 := by
    rw [LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl, hx_act0, zero_lie]
  have h1_dual (u w : SpecialLinear.sl (Fin 2) ℝ) :
      ⁅x, CotangentLieAlgebra.inl (K := ℝ) u⁆.dual w = x.dual ⁅u, w⁆ := by
    rw [CotangentLieAlgebra.dual_lie_apply, CotangentLieAlgebra.act_inl,
      CotangentLieAlgebra.dual_inl, LinearMap.zero_apply, neg_zero, zero_add]
  have hs0 : x.dual (sl2StdBasis 0) = 0 := by
    have h := ht1 (CotangentLieAlgebra.inl (sl2StdBasis 2))
    rw [cotSl2Xi_apply, h1_act _, map_zero, Finsupp.zero_apply, zero_add, h1_dual _ _,
      lie_sl2_20, map_smul, smul_eq_mul] at h; linarith only [h]
  have hs2 : x.dual (sl2StdBasis 2) = 0 := by
    have h := ht1 (CotangentLieAlgebra.inl (sl2StdBasis 1))
    rw [cotSl2Xi_apply, h1_act _, map_zero, Finsupp.zero_apply, zero_add, h1_dual _ _,
      lie_sl2_10, map_neg] at h; linarith only [h]
  have hs1 : x.dual (sl2StdBasis 1) = 0 := by
    have h := ht2 (CotangentLieAlgebra.inl (sl2StdBasis 1))
    rw [cotSl2Xi_apply, h1_act _, map_zero, Finsupp.zero_apply, zero_add, h1_dual _ _,
      lie_sl2_12, map_smul, smul_eq_mul] at h; linarith only [h]
  refine CotangentLieAlgebra.ext hx_act0 ?_; rw [sl2Dual_eq_sum x.dual, hs0, hs1, hs2]; simp

/-- Explicit 2-symplectic structure on `T*𝔰𝔩(2, ℝ)` with isotropic subalgebra
`sl2FourDegSplit = span{e₁, e₃, e₂*, e₃*}` and exact 2-cocycles
`θ₁ = exactBilinForm (-(ω₃ + ω₄))` and `θ₂ = exactBilinForm (-(ω₂ + ω₆))`. -/
def cotangentSl2TwoSymplectic :
    KSymplecticStructure 2 (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :=
  { rankFactor := 2, hk := by decide, hrankFactor := by decide
    finrank_eq := by rw [CotangentLieAlgebra.finrank_eq, finrank_sl2Real]
    subalg := sl2FourDegSplit, finrank_subalg := finrank_sl2FourDegSplit
    forms := ![exactBilinForm (-cotSl2Xi1), exactBilinForm (-cotSl2Xi2)]
    isCocycle := fun i ↦ by fin_cases i <;> exact isLieTwoCocycle_exactBilinForm _
    iInf_ker_eq_bot := cotSl2TwoSymplectic_ker
    isotropic := fun i {u v} hu hv ↦ by
      have hact {w : CotangentLieAlgebra ℝ (SpecialLinear.sl (Fin 2) ℝ)}
          (hw : w ∈ sl2FourDegSplit) : w.act = sl2StdBasis.repr w.act 0 • sl2StdBasis 0 +
            sl2StdBasis.repr w.act 2 • sl2StdBasis 2 := by
        have h := sl2_eq_sum_repr w.act; rwa [hw.1, zero_smul, add_zero] at h
      have hact_br : ⁅u.act, v.act⁆ =
          (2 * (sl2StdBasis.repr u.act 2 * sl2StdBasis.repr v.act 0 -
            sl2StdBasis.repr u.act 0 * sl2StdBasis.repr v.act 2)) • sl2StdBasis 0 := by
        conv_lhs => rw [hact hu, hact hv]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, lie_sl2_02, lie_sl2_20,
          smul_zero, add_zero, zero_add, smul_neg, smul_smul]; module
      have hdual0 : (⁅u, v⁆).dual (sl2StdBasis 0) = 0 := (sl2FourDegSplit.lie_mem hu hv).2
      have hdual2 : (⁅u, v⁆).dual (sl2StdBasis 2) = 0 := by
        have hb {w : CotangentLieAlgebra ℝ (SpecialLinear.sl (Fin 2) ℝ)}
            (hw : w ∈ sl2FourDegSplit) :
            ⁅w.act, sl2StdBasis 2⁆ = (-2 * sl2StdBasis.repr w.act 0) • sl2StdBasis 0 := by
          conv_lhs => rw [hact hw]
          rw [add_lie, smul_lie, smul_lie, lie_self, lie_sl2_02]; module
        rw [CotangentLieAlgebra.dual_lie_apply, hb hu, hb hv, map_smul, map_smul, hu.2, hv.2]
        simp
      fin_cases i <;> dsimp
      · rw [exactBilinForm_apply, LinearMap.neg_apply, neg_neg]
        change sl2StdBasis.repr (⁅u, v⁆).act 2 + (⁅u, v⁆).dual (sl2StdBasis 0) = 0
        rw [LieAlgebra.DoubleExtension.lie_act, hact_br, hdual0]; simp
      · rw [exactBilinForm_apply, LinearMap.neg_apply, neg_neg]
        change sl2StdBasis.repr (⁅u, v⁆).act 1 + (⁅u, v⁆).dual (sl2StdBasis 2) = 0
        rw [LieAlgebra.DoubleExtension.lie_act, hact_br, hdual2]; simp }

/-- Non-vacuity witness: `T*𝔰𝔩(2, ℝ)` carries a 2-symplectic structure. -/
theorem nonempty_twoSymplecticStructure_cotangentSl2 :
    Nonempty (KSymplecticStructure 2
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) :=
  ⟨cotangentSl2TwoSymplectic⟩

/-- Public refutation of Proposition 3.2 on `T*𝔰𝔩(2, ℝ)` (`main.tex:798-800`):
it is not the case that `KSymplecticStructure k (T*𝔰𝔩(2, ℝ))` is empty for every `k`. -/
theorem not_forall_isEmpty_kSymplecticStructure_cotangentSl2 :
    ¬ ∀ k : ℕ, IsEmpty (KSymplecticStructure k
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) :=
  fun hall ↦ (hall 2).false cotangentSl2TwoSymplectic

/-- `T*𝔰𝔩(2, ℝ)` admits no 1-symplectic (symplectic) structure. -/
theorem isEmpty_oneSymplecticStructure_cotangentSl2 :
    IsEmpty (KSymplecticStructure 1
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) := by
  refine ⟨fun S ↦ ?_⟩
  have _ := isNilpotent_of_symplecticStructure
    (CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)) S.toSymplecticStructure
  have hinj : Function.Injective (CotangentLieAlgebra.inl (K := ℝ)
      (L := SpecialLinear.sl (Fin 2) ℝ)) :=
    fun _ _ h ↦ by simpa using congrArg LieAlgebra.DoubleExtension.act h
  have _ : LieRing.IsNilpotent (SpecialLinear.sl (Fin 2) ℝ) := hinj.lieAlgebra_isNilpotent
  have he0_mem :
      sl2StdBasis 0 ∈ (⊥ : LieIdeal ℝ (SpecialLinear.sl (Fin 2) ℝ)).toSubmodule := by
    change sl2StdBasis 0 ∈ (⊥ : LieIdeal ℝ (SpecialLinear.sl (Fin 2) ℝ))
    rw [← LieAlgebra.HasTrivialRadical.radical_eq_bot (R := ℝ)
        (L := SpecialLinear.sl (Fin 2) ℝ), LieAlgebra.radical_eq_top_of_isSolvable ℝ _]
    exact LieSubmodule.mem_top _
  rw [LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at he0_mem
  exact sl2StdBasis.ne_zero 0 he0_mem

private lemma sl2_five_deg_skewDeriv_inr1_eq_zero
    (D : skewDerivations (CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)))
    (hD0 : D.1 (CotangentLieAlgebra.inr (sl2DualStdBasis 0)) ∈
      (CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)).orthogonal
        sl2FiveDegSubalg.toSubmodule)
    (hD1 : D.1 (CotangentLieAlgebra.inr (sl2DualStdBasis 1)) ∈
      (CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)).orthogonal
        sl2FiveDegSubalg.toSubmodule) :
    D.1 (CotangentLieAlgebra.inr (sl2DualStdBasis 1)) = 0 := by
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  obtain ⟨X, hX⟩ := exists_eq_adSkewDerivation_of_subsingleton_h2 M D
  have hD_apply (z) : D.1 z = ⁅X, z⁆ := hX ▸ coe_adSkewDerivationMap_apply M X z
  have hbr_inl : ∀ {i j : Fin 3},
      ⁅X, CotangentLieAlgebra.inr (sl2DualStdBasis i)⁆ ∈
        M.orthogonal sl2FiveDegSubalg.toSubmodule →
      j ≠ 1 → sl2DualStdBasis i ⁅X.act, sl2StdBasis j⁆ = 0 := fun {i j} hD hj ↦ by
    have hj_sub : CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis j) ∈ sl2FiveDegSubalg := by
      change sl2StdBasis.repr (CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis j)).act 1 = 0
      simp [hj]
    have h := (M.mem_orthogonal_iff.mp hD) _ hj_sub; dsimp only [M] at h
    rw [sl2_metric_inl, CotangentLieAlgebra.dual_lie_apply, CotangentLieAlgebra.act_inr,
      CotangentLieAlgebra.dual_inr, zero_lie, map_zero X.dual, add_zero] at h
    exact neg_eq_zero.mp h
  have hx2 : sl2StdBasis.repr X.act 2 = 0 := by
    have h := hbr_inl (i := 0) (j := 0) (hD_apply _ ▸ hD0) (by decide)
    rw [sl2_eq_sum_repr X.act] at h
    simp only [add_lie, smul_lie, lie_self, lie_sl2_10, lie_sl2_20, smul_zero, zero_add, smul_neg,
      map_add, map_neg, map_smul, sl2DualStdBasis_def, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] at h; norm_num at h; linarith only [h]
  have hbr_inl2 : ∀ {i : Fin 3},
      ⁅X, CotangentLieAlgebra.inr (sl2DualStdBasis i)⁆ ∈
        M.orthogonal sl2FiveDegSubalg.toSubmodule →
      (i = 0 → sl2StdBasis.repr X.act 0 = 0) ∧ (i = 1 → sl2StdBasis.repr X.act 1 = 0) := by
    intro i hi
    have h := hbr_inl (i := i) (j := 2) hi (by decide); rw [sl2_eq_sum_repr X.act] at h
    simp only [add_lie, smul_lie, lie_self, lie_sl2_02, lie_sl2_12, smul_zero, add_zero, smul_neg,
      map_add, map_neg, map_smul, sl2DualStdBasis_def, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] at h; norm_num at h
    exact ⟨fun hi0 ↦ by subst hi0; simp at h; linarith only [h],
           fun hi1 ↦ by subst hi1; simp at h; linarith only [h]⟩
  have hX_act0 : X.act = 0 := by
    have hf := sl2_eq_sum_repr X.act
    rw [(hbr_inl2 (hD_apply _ ▸ hD0)).1 rfl, (hbr_inl2 (hD_apply _ ▸ hD1)).2 rfl, hx2] at hf
    simpa using hf
  rw [hD_apply]; refine CotangentLieAlgebra.ext (by simp) ?_; ext q; simp [hX_act0]

/-- `T*𝔰𝔩(2, ℝ)` admits no 5-symplectic structure. -/
theorem isEmpty_fiveSymplecticStructure_cotangentSl2 :
    IsEmpty (KSymplecticStructure 5
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) := by
  refine ⟨fun S ↦ ?_⟩
  let M := CotangentLieAlgebra.metric ℝ (SpecialLinear.sl (Fin 2) ℝ)
  have hrf : S.rankFactor = 1 := by
    have h := S.finrank_eq.symm.trans (by rw [CotangentLieAlgebra.finrank_eq, finrank_sl2Real])
    omega
  have hdim_sub : Module.finrank ℝ S.subalg = 5 := by rw [S.finrank_subalg, hrf, one_mul]
  obtain ⟨F, hF⟩ := exists_autLift_map_eq_of_finrank_five_degenerate_cotangentSl2
    S.subalg hdim_sub (S.subalg_degenerate_of_subsingleton_h2 M)
  obtain ⟨S', hS'_sub⟩ :
      ∃ S' : KSymplecticStructure 5 (CotangentLieAlgebra ℝ (SpecialLinear.sl (Fin 2) ℝ)),
        S'.subalg = sl2FiveDegSubalg :=
    ⟨S.map (CotangentLieAlgebra.autLift F), by simpa using hF⟩
  have hinr1_ne : (CotangentLieAlgebra.inr (sl2DualStdBasis 1) :
      CotangentLieAlgebra ℝ (SpecialLinear.sl (Fin 2) ℝ)) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : CotangentLieAlgebra ℝ _ ↦ z.dual (sl2StdBasis 1)) h0
    simp [sl2DualStdBasis_def] at h
  have hinr_sub (j : Fin 3) : CotangentLieAlgebra.inr (sl2DualStdBasis j) ∈ S'.subalg := by
    rw [hS'_sub]
    change sl2StdBasis.repr (CotangentLieAlgebra.inr (sl2DualStdBasis j)).act 1 = 0; simp
  have hinr1_ker : CotangentLieAlgebra.inr (sl2DualStdBasis 1) ∈
      ⨅ i, LinearMap.ker (S'.skewDerivation M i).1.toLinearMap := by
    rw [Submodule.mem_iInf]; intro i; rw [LinearMap.mem_ker]
    exact sl2_five_deg_skewDeriv_inr1_eq_zero (S'.skewDerivation M i)
      (hS'_sub ▸ S'.skewDerivation_mem_orthogonal M i (hinr_sub 0))
      (hS'_sub ▸ S'.skewDerivation_mem_orthogonal M i (hinr_sub 1))
  rw [S'.iInf_ker_skewDerivation_eq_bot M, Submodule.mem_bot] at hinr1_ker; exact hinr1_ne hinr1_ker

/-- Sharp classification of $k$-symplectic structures on `T*𝔰𝔩(2, ℝ)`: a $k$-symplectic
structure exists if and only if `k = 2`. -/
theorem nonempty_kSymplecticStructure_cotangentSl2_iff (k : ℕ) :
    Nonempty (KSymplecticStructure k
      (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))) ↔ k = 2 := by
  refine ⟨fun ⟨S⟩ ↦ ?_, fun h ↦ h ▸ nonempty_twoSymplecticStructure_cotangentSl2⟩
  have hprod : S.rankFactor * (k + 1) = 6 :=
    S.finrank_eq.symm.trans (by rw [CotangentLieAlgebra.finrank_eq, finrank_sl2Real])
  have hk_pos : 0 < k := S.hk; have hrf_pos : 0 < S.rankFactor := S.hrankFactor
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 5 := by
    generalize S.rankFactor = rf at hprod hrf_pos
    rcases rf with _ | _ | _ | _ | r <;> first | omega | (exfalso; nlinarith)
  rcases hk_cases with rfl | rfl | rfl <;>
    first | rfl | exact False.elim (isEmpty_oneSymplecticStructure_cotangentSl2.false S) |
      exact False.elim (isEmpty_fiveSymplecticStructure_cotangentSl2.false S)

end Sl2Cotangent

end Papers.arxiv_2302_09660

end
