module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heide Gluesing-Luerssen, Benjamin Jany,
   "Decompositions of \(q\)-Matroids Using Cyclic Flats", arXiv:2302.02260,
   https://arxiv.org/abs/2302.02260, DOI: https://doi.org/10.1137/23m156358x. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Basic
public import PaperLib.Combinatorics.QMatroid.CyclicFlat
public import PaperLib.Combinatorics.QMatroid.Decomposition
public import PaperLib.Combinatorics.QMatroid.DirectSum
public import PaperLib.Combinatorics.QMatroid.Duality
public import PaperLib.Combinatorics.QMatroid.Irreducible
public import PaperLib.Combinatorics.QMatroid.PartialSpread
public import PaperLib.Combinatorics.QMatroid.Representable
public import PaperLib.Combinatorics.QMatroid.Union
public import Papers.arxiv_2302_02260.CyclicFlatExamples
public import Papers.arxiv_2302_02260.RepresentableDirectSum
public import Papers.arxiv_2302_02260.LowDimClassification

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Coloop Form Dependence, Pentagon Irreducibility, and Irreducible Decompositions

This module formalizes the remaining Section 7 paper-specific results from Gluesing-Luerssen and
Jany (2023):

1. **Coloop dependence on the nondegenerate symmetric bilinear form**: over any field `F`
   (including characteristic `2`), `(M.dual B hnd hsymm).closure ⊥ = B.orthogonal (M.cyc ⊤)`,
   hence `(M.dual B hnd hsymm).closure ⊥ ≠ ⊥ ↔ M.cyc ⊤ ≠ ⊤`, and whenever `M.cyc ⊤ ≠ ⊤`, every
   nonzero vector `x : E` becomes a dual loop (`x ∈ (M.dual B hnd hsymm).closure ⊥`) for a
   suitable nondegenerate symmetric bilinear form `B`.
2. **Irreducibility of the pentagon $q$-matroid**: the five-cyclic-flat $q$-matroid
   `pentagonQMatroid` on $\mathbb{F}_2^8$ is full and irreducible.
3. **Complete irreducible decompositions for the $\mathbb{F}_2^7$ representable / direct-sum
   example**:
   - Cyclic-flat cardinalities `2`, `5`, and `10` for `f27_M1`, `f27_M2`, and `f27_M`.
   - Fullness and irreducibility of `f27_M2`.
   - Non-fullness of `f27_M1`, identification of `f27_M1.restrict (f27_M1.cyc ⊤)` with
     $\mathcal{U}_{1,2}$, and the 2-factor irreducible decomposition of `f27_M1`.
   - 3-factor irreducible decomposition
     `f27_M ≈ U_{1,1} ⊕ U_{1,2} ⊕ f27_M2` (in both `piDirectSum` and binary direct-sum forms).
   - Full component `f27NFull := f27_N.restrict f27_H6` of rank `3`, representable over `GF8`,
     with `f27_N ≈ U_{1,1} ⊕ f27NFull`, equal cyclic-flat cardinality, algebraic proof that
     `f27NFull` is irreducible, 2-factor irreducible decomposition of `f27_N`, and proof that
     `¬ f27_N.IsEquiv f27_M` by uniqueness of the number of irreducible summands (`2 ≠ 3`).

## Main declarations

- Coloop bilinear-form dependence: `dual_closure_bot_eq_orthogonal_cyc_top`,
  `dual_closure_bot_ne_bot_iff_cyc_top_ne_top`, `exists_bilinForm_mem_dual_closure_bot`,
  `exists_bilinForm_dual_loop`.
- Pentagon irreducibility: `pentagonQMatroid_isFull`, `pentagonQMatroid_isIrreducible`.
- Cyclic-flat cardinalities: `f27_M1_card_cyclicFlat`, `f27_M2_card_cyclicFlat`,
  `f27_M_card_cyclicFlat`.
- Irreducible decompositions for the $\mathbb{F}_2^7$ example: `f27_M2_isFull`,
  `f27_M2_isIrreducible`, `f27_M1_not_isFull`, `f27_M1_restrict_cyc_top_eq_uniform`,
  `f27_M1_restrict_cyc_top_isEquiv_uniform`, `f27M1DecompSpaces`, `f27M1DecompFactors`,
  `f27M1DecompFactors_isIrreducible`, `f27_M1_isEquiv_piDirectSum`, `f27_M1_irreducible_decomp`,
  `f27MDecompSpaces`, `f27MDecompFactors`, `f27MDecompFactors_isIrreducible`,
  `f27_M_isEquiv_piDirectSum`, `f27_M_irreducible_decomp`, `f27NFull`, `f27NFull_def`,
  `f27NFull_rank`, `f27NFull_isFull`, `f27NFull_isRepresentable_GF8`,
  `f27_N_isEquiv_free_directSum_full`, `f27_N_card_cyclicFlat_eq_full`,
  `f27NFull_isIrreducible`, `f27NDecompSpaces`, `f27NDecompFactors`,
  `f27NDecompFactors_isIrreducible`, `f27_N_isEquiv_piDirectSum`, `f27_N_irreducible_decomp`,
  `f27_N_not_isEquiv_M`.

## Source correspondence

In `DirectSumCyclicFlats1.tex`:
- `\label{R-Coloop}` (lines 1702–1712): `dual_closure_bot_eq_orthogonal_cyc_top`,
  `dual_closure_bot_ne_bot_iff_cyc_top_ne_top`, `exists_bilinForm_mem_dual_closure_bot`,
  `exists_bilinForm_dual_loop`.
- Irreducibility remark for `\label{E-CycFlatsStart}` (line 1881): `pentagonQMatroid_isFull`,
  `pentagonQMatroid_isIrreducible`.
- `\label{E-F27}` (lines 1419–1449): `f27_M1_card_cyclicFlat`, `f27_M2_card_cyclicFlat`,
  `f27_M_card_cyclicFlat`.
- `\label{E-F27Cont}` (1)–(4) (lines 1884–1925): `f27_M2_isFull`, `f27_M2_isIrreducible`,
  `f27_M1_not_isFull`, `f27_M1_restrict_cyc_top_eq_uniform`, `f27_M1_irreducible_decomp`,
  `f27MDecompSpaces`, `f27MDecompFactors`, `f27MDecompFactors_isIrreducible`,
  `f27_M_isEquiv_piDirectSum`, `f27_M_irreducible_decomp`, `f27NFull`, `f27NFull_rank`,
  `f27NFull_isFull`, `f27NFull_isRepresentable_GF8`, `f27_N_isEquiv_free_directSum_full`,
  `f27_N_card_cyclicFlat_eq_full`, `f27NFull_isIrreducible`, `f27NDecompSpaces`,
  `f27NDecompFactors`, `f27NDecompFactors_isIrreducible`, `f27_N_isEquiv_piDirectSum`,
  `f27_N_irreducible_decomp`, `f27_N_not_isEquiv_M`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02260

open Submodule

/-! ### 1. Coloop Dependence on the Nondegenerate Symmetric Bilinear Form -/

section ColoopFormDependence

private def hyperbolicBilinForm (F : Type*) [Field F] : LinearMap.BilinForm F (Fin 2 → F) :=
  LinearMap.mk₂ F (fun u v : Fin 2 → F ↦ u 0 * v 1 + u 1 * v 0)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma hyperbolicBilinForm_isSymm (F : Type*) [Field F] :
    (hyperbolicBilinForm F).IsSymm :=
  ⟨fun u v ↦ by change u 0 * v 1 + u 1 * v 0 = v 0 * u 1 + v 1 * u 0; ring⟩

private lemma hyperbolicBilinForm_nondegenerate (F : Type*) [Field F] :
    (hyperbolicBilinForm F).Nondegenerate := by
  have hL : (hyperbolicBilinForm F).SeparatingLeft := by
    intro u hu
    have h0 : u 0 = 0 := by simpa [hyperbolicBilinForm] using hu ![0, 1]
    have h1 : u 1 = 0 := by simpa [hyperbolicBilinForm] using hu ![1, 0]
    ext i; fin_cases i <;> assumption
  exact ⟨hL, fun v hv ↦ hL v fun u ↦ (hyperbolicBilinForm_isSymm F).eq v u ▸ hv u⟩

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

omit [FiniteDimensional F E] in
private lemma bilinForm_orthogonal_top_eq_bot (B : LinearMap.BilinForm F E)
    (hnd : B.Nondegenerate) : B.orthogonal ⊤ = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ hnd.2 x fun y ↦ hx y Submodule.mem_top

/-- The loop space of the dual $q$-matroid `M.dual B hnd hsymm` equals the orthogonal complement
of the top cyclic core `M.cyc ⊤`. -/
theorem dual_closure_bot_eq_orthogonal_cyc_top (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hnd : B.Nondegenerate) (hsymm : B.IsSymm) :
    (M.dual B hnd hsymm).closure ⊥ = B.orthogonal (M.cyc ⊤) := by
  have h := M.orthogonal_cyc_eq_dual_closure B hnd hsymm ⊤
  rw [bilinForm_orthogonal_top_eq_bot B hnd] at h
  exact h.symm

/-- The dual $q$-matroid `M.dual B hnd hsymm` has a nontrivial loop space iff `M.cyc ⊤ ≠ ⊤`. -/
theorem dual_closure_bot_ne_bot_iff_cyc_top_ne_top (M : QMatroid F E)
    (B : LinearMap.BilinForm F E) (hnd : B.Nondegenerate) (hsymm : B.IsSymm) :
    (M.dual B hnd hsymm).closure ⊥ ≠ ⊥ ↔ M.cyc ⊤ ≠ ⊤ := by
  rw [dual_closure_bot_eq_orthogonal_cyc_top, ← bilinForm_orthogonal_top_eq_bot B hnd]
  exact not_congr (B.orthogonal_eq_orthogonal_iff hnd hsymm)

private lemma exists_bilinForm_mem_orthogonal_of_ne_top {V : Submodule F E} (hV : V ≠ ⊤)
    {x : E} (hx : x ≠ 0) :
    ∃ (B : LinearMap.BilinForm F E), B.Nondegenerate ∧ B.IsSymm ∧ x ∈ B.orthogonal V := by
  by_cases hxV : x ∈ V
  · have hnotle : ¬ (⊤ : Submodule F E) ≤ V := fun h ↦ hV (top_unique h)
    obtain ⟨z, -, hzV⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl ((F ∙ x).comap V.subtype)
    let U : Submodule F E := U'.map V.subtype
    have hUV : U ≤ V := Submodule.map_subtype_le V U'
    have hxU_sup : (F ∙ x) ⊔ U = V := by
      refine le_antisymm (sup_le (span_le.mpr (Set.singleton_subset_iff.mpr hxV)) hUV)
        fun v hv ↦ ?_
      have hv_mem : (⟨v, hv⟩ : V) ∈ (F ∙ x).comap V.subtype ⊔ U' :=
        hU'.sup_eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hv_mem with ⟨⟨a, _⟩, ha, ⟨u, _⟩, hu, hsum⟩
      have hval : a + u = v := congrArg Subtype.val hsum
      exact hval ▸ add_mem (mem_sup_left ha) (mem_sup_right ⟨⟨u, _⟩, hu, rfl⟩)
    have hxU_inf : (F ∙ x) ⊓ U = ⊥ := by
      refine eq_bot_iff.mpr fun y ⟨hyx, hyU⟩ ↦ ?_
      rcases hyU with ⟨u, huU', rfl⟩
      have hmem : u ∈ (F ∙ x).comap V.subtype ⊓ U' := ⟨hyx, huU'⟩
      rw [hU'.inf_eq_bot, Submodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (V ⊔ F ∙ z)
    let P : Submodule F E := (F ∙ x) ⊔ (F ∙ z)
    let Q : Submodule F E := U ⊔ W
    have hPQ_sup : P ⊔ Q = ⊤ := by
      calc P ⊔ Q = ((F ∙ x ⊔ U) ⊔ F ∙ z) ⊔ W := by dsimp only [P, Q]; ac_rfl
        _ = (V ⊔ F ∙ z) ⊔ W := by rw [hxU_sup]
        _ = ⊤ := hW.sup_eq_top
    have hPQ_inf : P ⊓ Q = ⊥ := by
      refine eq_bot_iff.mpr fun y ⟨hyP, hyQ⟩ ↦ ?_
      rcases Submodule.mem_sup.mp hyP with ⟨px, hpx, pz, hpz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hpx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hpz with ⟨b, rfl⟩
      rcases Submodule.mem_sup.mp hyQ with ⟨u, huU, w, hwW, hsum⟩
      have hw_mem : w ∈ V ⊔ F ∙ z := by
        have hw_eq : w = (a • x - u) + b • z := by
          have := eq_sub_of_add_eq' hsum
          rw [this]; abel
        rw [hw_eq]
        exact add_mem (mem_sup_left (sub_mem (V.smul_mem a hxV) (hUV huU)))
          (mem_sup_right (Submodule.mem_span_singleton.mpr ⟨b, rfl⟩))
      have hw0 : w = 0 := by
        have hm : w ∈ (V ⊔ F ∙ z) ⊓ W := ⟨hw_mem, hwW⟩
        rwa [hW.inf_eq_bot, Submodule.mem_bot] at hm
      subst hw0; rw [add_zero] at hsum
      have hb0 : b = 0 := by
        by_contra hb
        have hbz : b • z ∈ V := by
          have : b • z = u - a • x := eq_sub_of_add_eq' hsum.symm
          rw [this]; exact sub_mem (hUV huU) (V.smul_mem a hxV)
        have hz_in : z ∈ V := by
          have hsmul := V.smul_mem b⁻¹ hbz
          rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at hsmul
        exact hzV hz_in
      subst hb0; rw [zero_smul, add_zero] at hsum ⊢
      have hm : a • x ∈ (F ∙ x) ⊓ U :=
        ⟨Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, hsum ▸ huU⟩
      rwa [hxU_inf, Submodule.mem_bot] at hm
    have hPQ : IsCompl P Q := IsCompl.of_eq hPQ_inf hPQ_sup
    have hxP : x ∈ P := mem_sup_left (mem_span_singleton_self x)
    have hzP : z ∈ P := mem_sup_right (mem_span_singleton_self z)
    let fP : (Fin 2 → F) →ₗ[F] P :=
      { toFun := fun c ↦ c 0 • ⟨x, hxP⟩ + c 1 • ⟨z, hzP⟩
        map_add' := fun c d ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun r c ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul] }
    have hfP_bij : Function.Bijective fP := by
      refine ⟨fun c d hcd ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
      · have hval : (c 0 - d 0) • x + (c 1 - d 1) • z = 0 := by
          have h := congrArg Subtype.val hcd
          simp only [fP, LinearMap.coe_mk, AddHom.coe_mk] at h
          rw [sub_smul, sub_smul]
          calc c 0 • x - d 0 • x + (c 1 • z - d 1 • z)
            _ = (c 0 • x + c 1 • z) - (d 0 • x + d 1 • z) := by abel
            _ = 0 := sub_eq_zero.mpr h
        have h1 : c 1 - d 1 = 0 := by
          by_contra hne
          have hmem : (c 1 - d 1) • z ∈ V := by
            have heq : (c 1 - d 1) • z = -((c 0 - d 0) • x) := eq_neg_of_add_eq_zero_right hval
            rw [heq]; exact V.neg_mem (V.smul_mem _ hxV)
          have hz_in : z ∈ V := by
            have hsmul := V.smul_mem (c 1 - d 1)⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
          exact hzV hz_in
        rw [h1, zero_smul, add_zero] at hval
        have h0 : c 0 - d 0 = 0 := (smul_eq_zero.mp hval).resolve_right hx
        ext i; fin_cases i
        · exact sub_eq_zero.mp h0
        · exact sub_eq_zero.mp h1
      · rcases Submodule.mem_sup.mp hp with ⟨px, hpx, pz, hpz, rfl⟩
        rcases Submodule.mem_span_singleton.mp hpx with ⟨a, rfl⟩
        rcases Submodule.mem_span_singleton.mp hpz with ⟨b, rfl⟩
        exact ⟨![a, b], Subtype.ext (by simp [fP])⟩
    let eP : (Fin 2 → F) ≃ₗ[F] P := LinearEquiv.ofBijective fP hfP_bij
    let HP : LinearMap.BilinForm F P := (hyperbolicBilinForm F).congr eP
    have hHP_nd : HP.Nondegenerate := (hyperbolicBilinForm_nondegenerate F).congr eP
    have hHP_symm : HP.IsSymm :=
      ⟨fun u v ↦ by simpa only [HP, LinearMap.BilinForm.congr_apply] using
        (hyperbolicBilinForm_isSymm F).eq _ _⟩
    have hHP_xx : HP ⟨x, hxP⟩ ⟨x, hxP⟩ = 0 := by
      have he10 : eP ![1, 0] = ⟨x, hxP⟩ := Subtype.ext (by simp [eP, fP])
      have hsym : eP.symm ⟨x, hxP⟩ = ![1, 0] := (LinearEquiv.symm_apply_eq eP).mpr he10.symm
      simp [HP, LinearMap.BilinForm.congr_apply, hsym, hyperbolicBilinForm]
    obtain ⟨BQ, hBQ_nd, hBQ_symm⟩ := QMatroid.exists_nondegenerate_isSymm_bilinForm F Q
    let e : (↥P × ↥Q) ≃ₗ[F] E := Submodule.prodEquivOfIsCompl P Q hPQ
    let B : LinearMap.BilinForm F E := (QMatroid.directSumBilinForm HP BQ).congr e
    refine ⟨B, (QMatroid.directSumBilinForm_nondegenerate hHP_nd hBQ_nd).congr e,
      ⟨fun u v ↦ by simpa only [B, LinearMap.BilinForm.congr_apply] using
        (QMatroid.directSumBilinForm_isSymm hHP_symm hBQ_symm).eq _ _⟩, ?_⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hvV
    rw [← hxU_sup] at hvV
    rcases Submodule.mem_sup.mp hvV with ⟨vx, hvx, u, huU, rfl⟩
    rcases Submodule.mem_span_singleton.mp hvx with ⟨a, rfl⟩
    have huQ : u ∈ Q := mem_sup_left huU
    have he_v : e (a • ⟨x, hxP⟩, ⟨u, huQ⟩) = a • x + u := by
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    have he_x : e (⟨x, hxP⟩, 0) = x := by simp [e, Submodule.coe_prodEquivOfIsCompl']
    have hv_sym : e.symm (a • x + u) = (a • ⟨x, hxP⟩, ⟨u, huQ⟩) :=
      (LinearEquiv.symm_apply_eq e).mpr he_v.symm
    have hx_sym : e.symm x = (⟨x, hxP⟩, 0) :=
      (LinearEquiv.symm_apply_eq e).mpr he_x.symm
    rw [show B (a • x + u) x =
        QMatroid.directSumBilinForm HP BQ (e.symm (a • x + u)) (e.symm x) from
      LinearMap.BilinForm.congr_apply e _ _ _,
      hv_sym, hx_sym, QMatroid.directSumBilinForm_apply, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul, hHP_xx, mul_zero, LinearMap.map_zero, add_zero]
  · obtain ⟨D, hD⟩ := Submodule.exists_isCompl (V ⊔ F ∙ x)
    let C : Submodule F E := (F ∙ x) ⊔ D
    have hVC_sup : V ⊔ C = ⊤ := by
      calc V ⊔ C = (V ⊔ F ∙ x) ⊔ D := by rw [sup_assoc]
        _ = ⊤ := hD.sup_eq_top
    have hVC_inf : V ⊓ C = ⊥ := by
      refine eq_bot_iff.mpr fun y ⟨hyV, hyC⟩ ↦ ?_
      rcases Submodule.mem_sup.mp hyC with ⟨px, hpx, d, hdD, rfl⟩
      rcases Submodule.mem_span_singleton.mp hpx with ⟨a, rfl⟩
      have hd_mem : d ∈ V ⊔ F ∙ x := by
        have hd_eq : d = (a • x + d) - a • x := by abel
        rw [hd_eq]
        exact sub_mem (mem_sup_left hyV)
          (mem_sup_right (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩))
      have hd0 : d = 0 := by
        have hm : d ∈ (V ⊔ F ∙ x) ⊓ D := ⟨hd_mem, hdD⟩
        rwa [hD.inf_eq_bot, Submodule.mem_bot] at hm
      subst hd0; rw [add_zero] at hyV ⊢
      have ha0 : a = 0 := by
        by_contra ha
        have hx_in : x ∈ V := by
          have hsmul := V.smul_mem a⁻¹ hyV
          rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hsmul
        exact hxV hx_in
      rw [ha0, zero_smul]; exact Submodule.zero_mem ⊥
    have hVC : IsCompl V C := IsCompl.of_eq hVC_inf hVC_sup
    obtain ⟨B₁, hB₁_nd, hB₁_symm⟩ := QMatroid.exists_nondegenerate_isSymm_bilinForm F V
    obtain ⟨B₂, hB₂_nd, hB₂_symm⟩ := QMatroid.exists_nondegenerate_isSymm_bilinForm F C
    let e : (↥V × ↥C) ≃ₗ[F] E := Submodule.prodEquivOfIsCompl V C hVC
    let B : LinearMap.BilinForm F E := (QMatroid.directSumBilinForm B₁ B₂).congr e
    refine ⟨B, (QMatroid.directSumBilinForm_nondegenerate hB₁_nd hB₂_nd).congr e,
      ⟨fun u v ↦ by simpa only [B, LinearMap.BilinForm.congr_apply] using
        (QMatroid.directSumBilinForm_isSymm hB₁_symm hB₂_symm).eq _ _⟩, ?_⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hvV
    have hxC : x ∈ C := mem_sup_left (mem_span_singleton_self x)
    have hv_sym : e.symm v = (⟨v, hvV⟩, 0) :=
      (LinearEquiv.symm_apply_eq e).mpr (by simp [e, Submodule.coe_prodEquivOfIsCompl'])
    have hx_sym : e.symm x = (0, ⟨x, hxC⟩) :=
      (LinearEquiv.symm_apply_eq e).mpr (by simp [e, Submodule.coe_prodEquivOfIsCompl'])
    rw [show B v x = QMatroid.directSumBilinForm B₁ B₂ (e.symm v) (e.symm x) from
      LinearMap.BilinForm.congr_apply e _ _ _,
      hv_sym, hx_sym, QMatroid.directSumBilinForm_apply, LinearMap.map_zero,
      LinearMap.BilinForm.zero_left, add_zero]

/-- Whenever `M.cyc ⊤ ≠ ⊤`, every nonzero vector `x : E` lies in the dual loop space
`(M.dual B hnd hsymm).closure ⊥` for a suitable nondegenerate symmetric bilinear form `B` over
any field `F` (including characteristic `2`). -/
theorem exists_bilinForm_mem_dual_closure_bot (M : QMatroid F E)
    (hcyc : M.cyc ⊤ ≠ ⊤) {x : E} (hx : x ≠ 0) :
    ∃ (B : LinearMap.BilinForm F E) (hnd : B.Nondegenerate) (hsymm : B.IsSymm),
      x ∈ (M.dual B hnd hsymm).closure ⊥ := by
  obtain ⟨B, hnd, hsymm, hx_orth⟩ := exists_bilinForm_mem_orthogonal_of_ne_top hcyc hx
  exact ⟨B, hnd, hsymm,
    (dual_closure_bot_eq_orthogonal_cyc_top M B hnd hsymm).symm ▸ hx_orth⟩

/-- Strengthened dual-loop form: whenever `M.cyc ⊤ ≠ ⊤`, any nonzero `x : E` generates a loop
`F ∙ x` of `M.dual B hnd hsymm` (equivalently `x ∈ closure ⊥`, `F ∙ x ≤ closure ⊥`, and
`rk (F ∙ x) = 0`) for a suitable nondegenerate symmetric bilinear form `B`. -/
theorem exists_bilinForm_dual_loop (M : QMatroid F E)
    (hcyc : M.cyc ⊤ ≠ ⊤) {x : E} (hx : x ≠ 0) :
    ∃ (B : LinearMap.BilinForm F E) (hnd : B.Nondegenerate) (hsymm : B.IsSymm),
      x ∈ (M.dual B hnd hsymm).closure ⊥ ∧
        F ∙ x ≤ (M.dual B hnd hsymm).closure ⊥ ∧
        (M.dual B hnd hsymm).rk (F ∙ x) = 0 := by
  obtain ⟨B, hnd, hsymm, hmem⟩ := exists_bilinForm_mem_dual_closure_bot M hcyc hx
  refine ⟨B, hnd, hsymm, hmem, span_le.mpr (Set.singleton_subset_iff.mpr hmem), ?_⟩
  exact ((M.dual B hnd hsymm).mem_closure_bot_iff_rk_span_singleton x).mp hmem

end ColoopFormDependence

/-! ### 2. Irreducibility of the Pentagon Q-Matroid -/

section PentagonIrreducible

/-- The pentagon $q$-matroid `pentagonQMatroid` on $\mathbb{F}_2^8$ is full. -/
theorem pentagonQMatroid_isFull : pentagonQMatroid.IsFull :=
  (QMatroid.isFull_iff_isCyclicFlat_bot_and_top pentagonQMatroid).mpr
    ⟨pentagonZ_zero ▸ pentagonQMatroid_isCyclicFlat 0,
      pentagonZ_four ▸ pentagonQMatroid_isCyclicFlat 4⟩

private lemma pentagonZ_one_sup_three_ne_top : pentagonZ 1 ⊔ pentagonZ 3 ≠ ⊤ := by
  have hle : pentagonZ 1 ⊔ pentagonZ 3 ≤
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 8 ↦ ZMod 2) 2) := by
    refine sup_le ?_ ?_
    · rw [pentagonZ_one, span_le]
      rintro x (rfl | rfl) <;> simp [LinearMap.mem_ker]
    · rw [pentagonZ_three, span_le]
      rintro x (rfl | rfl | rfl | rfl) <;> simp [LinearMap.mem_ker]
  intro htop
  have hmem : (Pi.single 2 (1 : ZMod 2) : Fin 8 → ZMod 2) ∈ pentagonZ 1 ⊔ pentagonZ 3 :=
    htop.symm ▸ Submodule.mem_top
  have h0 : (Pi.single 2 (1 : ZMod 2) : Fin 8 → ZMod 2) 2 = 0 := hle hmem
  simp at h0

/-- The pentagon $q$-matroid `pentagonQMatroid` on $\mathbb{F}_2^8$ is irreducible. -/
theorem pentagonQMatroid_isIrreducible : pentagonQMatroid.IsIrreducible := by
  rw [QMatroid.isIrreducible_iff_isFull_and_not_exists_splitting
    (by rw [Module.finrank_fin_fun]; decide)]
  refine ⟨pentagonQMatroid_isFull, ?_⟩
  rintro ⟨Z₁, Z₂, hZ₁ne, hZ₂ne, hZ₁cf, hZ₂cf, hcompl, hrk, -⟩
  obtain ⟨i, rfl⟩ := (pentagonQMatroid_isCyclicFlat_iff Z₁).mp hZ₁cf
  obtain ⟨j, rfl⟩ := (pentagonQMatroid_isCyclicFlat_iff Z₂).mp hZ₂cf
  have hrank : pentagonQMatroid.rank = 4 := by
    rw [QMatroid.rank_def, ← pentagonZ_four, pentagonQMatroid_rk_pentagonZ 4]; rfl
  rw [pentagonQMatroid_rk_pentagonZ i, pentagonQMatroid_rk_pentagonZ j, hrank] at hrk
  have hi0 : i ≠ 0 := fun h ↦ hZ₁ne (h ▸ pentagonZ_zero)
  have hj0 : j ≠ 0 := fun h ↦ hZ₂ne (h ▸ pentagonZ_zero)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hi0
    | exact absurd rfl hj0
    | (dsimp only at hrk; omega)
    | (exact pentagonZ_one_sup_three_ne_top hcompl.sup_eq_top)
    | (exact pentagonZ_one_sup_three_ne_top hcompl.symm.sup_eq_top)
    | (exact hZ₁ne (by simpa using hcompl.inf_eq_bot))

end PentagonIrreducible

/-! ### 3. Irreducible Decompositions for the $\mathbb{F}_2^7$ Example -/

section F27Decompositions

/-! #### General `piDirectSum` Helpers for Lengths `2` and `3` -/

private lemma uniform_isEquiv_of_finrank_eq {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (k : ℕ) (h : Module.finrank F E₁ = Module.finrank F E₂) :
    (QMatroid.uniform F E₁ k).IsEquiv (QMatroid.uniform F E₂ k) := by
  let e : E₁ ≃ₗ[F] E₂ :=
    ((Module.finBasis F E₁).equivFun.trans
      (LinearEquiv.funCongrLeft F F (finCongr h.symm))).trans
      (Module.finBasis F E₂).equivFun.symm
  exact ⟨{
    toLinearEquiv := e
    map_rk' := fun V ↦ by
      rw [QMatroid.uniform_rk_apply, QMatroid.uniform_rk_apply,
        (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq] }⟩

private lemma piDirectSum_finTwo_isEquiv {F : Type*} [DivisionRing F]
    {E : Fin 2 → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    [∀ i, FiniteDimensional F (E i)] (M : ∀ i : Fin 2, QMatroid F (E i)) :
    (QMatroid.piDirectSum M).IsEquiv ((M 0).directSum (M 1)) := by
  have hsucc : ((QMatroid.piDirectSum (fun i : Fin 1 ↦ M i.castSucc)).directSum
      (M (Fin.last 1))).IsEquiv (QMatroid.piDirectSum M) :=
    ⟨QMatroid.piDirectSumSuccEquiv M⟩
  have h1 : (QMatroid.piDirectSum (fun i : Fin 1 ↦ M i.castSucc)).IsEquiv (M 0) :=
    QMatroid.piDirectSum_finOne_isEquiv (fun i : Fin 1 ↦ M i.castSucc)
  exact hsucc.symm.trans (h1.directSum (QMatroid.isEquiv_refl (M 1)))

private lemma piDirectSum_finThree_isEquiv {F : Type*} [DivisionRing F]
    {E : Fin 3 → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    [∀ i, FiniteDimensional F (E i)] (M : ∀ i : Fin 3, QMatroid F (E i)) :
    (QMatroid.piDirectSum M).IsEquiv (((M 0).directSum (M 1)).directSum (M 2)) := by
  have hsucc : ((QMatroid.piDirectSum (fun i : Fin 2 ↦ M i.castSucc)).directSum
      (M (Fin.last 2))).IsEquiv (QMatroid.piDirectSum M) :=
    ⟨QMatroid.piDirectSumSuccEquiv M⟩
  have h2 : (QMatroid.piDirectSum (fun i : Fin 2 ↦ M i.castSucc)).IsEquiv
      ((M 0).directSum (M 1)) :=
    piDirectSum_finTwo_isEquiv (fun i : Fin 2 ↦ M i.castSucc)
  exact hsucc.symm.trans (h2.directSum (QMatroid.isEquiv_refl (M 2)))

/-! #### Cyclic-Flat Cardinalities -/

/-- `f27_M1` has exactly `2` cyclic flats (`⊥` and `f27_Z1`). -/
theorem f27_M1_card_cyclicFlat : Nat.card f27_M1.CyclicFlat = 2 := by
  classical
  have hne : (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ≠ f27_Z1 := fun h ↦ by
    have hd := congrArg (fun S : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) S) h
    rw [finrank_bot, f27_Z1_finrank] at hd; omega
  let e : Bool ≃ f27_M1.CyclicFlat :=
    { toFun := fun b ↦
        if b then ⟨f27_Z1, f27_M1_isCyclicFlat_Z1⟩
        else ⟨⊥, (f27_M1_isCyclicFlat_iff ⊥).mpr (Or.inl rfl)⟩
      invFun := fun z ↦ decide (z.carrier = f27_Z1)
      left_inv := fun b ↦ by cases b <;> simp [hne]
      right_inv := fun z ↦ by
        rcases (f27_M1_isCyclicFlat_iff z.carrier).mp z.isCyclicFlat with h | h
        · exact QMatroid.CyclicFlat.carrier_injective (by simp [h, hne])
        · exact QMatroid.CyclicFlat.carrier_injective (by simp [h]) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `f27_M2` has exactly `5` cyclic flats (`⊥`, `⊤`, and the three planes in `f27_spread`). -/
theorem f27_M2_card_cyclicFlat : Nat.card f27_M2.CyclicFlat = 5 := by
  rw [f27_M2_eq_ofPartialTwoSpread,
    ofPartialTwoSpread_card_cyclicFlat _ f27_spread_isPartialSpread (Set.toFinite f27_spread),
    f27_spread_ncard]

/-- `f27_M = f27_M1.directSum f27_M2` has exactly `10` cyclic flats (`2 * 5`). -/
theorem f27_M_card_cyclicFlat : Nat.card f27_M.CyclicFlat = 10 := by
  rw [f27_M_def, Nat.card_congr (QMatroid.CyclicFlat.directSumOrderIso f27_M1 f27_M2).toEquiv,
    Nat.card_prod, f27_M1_card_cyclicFlat, f27_M2_card_cyclicFlat]

/-! #### Part (1): Fullness and Irreducibility of `f27_M2` -/

/-- `f27_M2` is full. -/
theorem f27_M2_isFull : f27_M2.IsFull :=
  ⟨f27_M2_closure_bot, f27_M2_cyc_top⟩

/-- `f27_M2` is irreducible (its partial 2-spread has cardinality `3 ≠ 2`). -/
theorem f27_M2_isIrreducible : f27_M2.IsIrreducible := by
  rw [f27_M2_eq_ofPartialTwoSpread,
    ofPartialTwoSpread_isIrreducible_iff_ncard_ne_two _ f27_spread_isPartialSpread
      (Set.toFinite f27_spread), f27_spread_ncard]
  decide

/-! #### Part (2): Non-Fullness and Irreducible Decomposition of `f27_M1` -/

/-- `f27_M1` is not full (`f27_M1.cyc ⊤ = f27_Z1 ≠ ⊤`). -/
theorem f27_M1_not_isFull : ¬ f27_M1.IsFull := by
  intro hfull
  have htop : f27_Z1 = ⊤ := f27_M1_cyc_top.symm.trans hfull.cyc_top
  have hdim := congrArg (fun S : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦
    Module.finrank (ZMod 2) S) htop
  rw [f27_Z1_finrank, finrank_top, Module.finrank_fin_fun] at hdim
  omega

/-- Restricting `f27_M1` to its cyclic core `f27_M1.cyc ⊤` yields the rank-`1` uniform
$q$-matroid on `f27_M1.cyc ⊤`. -/
theorem f27_M1_restrict_cyc_top_eq_uniform :
    f27_M1.restrict (f27_M1.cyc ⊤) = QMatroid.uniform (ZMod 2) (f27_M1.cyc ⊤) 1 := by
  have hdim : Module.finrank (ZMod 2) (f27_M1.cyc ⊤) = 2 := by
    rw [f27_M1_cyc_top, f27_Z1_finrank]
  refine (dim_two_isFull_iff_eq_uniform_one hdim).mp ?_
  rw [QMatroid.isFull_iff_isCyclicFlat_bot_and_top,
    f27_M1.restrict_cyc_top_isCyclicFlat_iff, f27_M1.restrict_cyc_top_isCyclicFlat_iff,
    Submodule.map_bot, Submodule.map_top, Submodule.range_subtype, f27_M1_cyc_top]
  exact ⟨(f27_M1_isCyclicFlat_iff ⊥).mpr (Or.inl rfl), f27_M1_isCyclicFlat_Z1⟩

/-- Restricting `f27_M1` to its cyclic core is linearly equivalent to `U_{1,2}` over `ZMod 2`. -/
theorem f27_M1_restrict_cyc_top_isEquiv_uniform :
    (f27_M1.restrict (f27_M1.cyc ⊤)).IsEquiv (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1) := by
  rw [f27_M1_restrict_cyc_top_eq_uniform]
  exact uniform_isEquiv_of_finrank_eq 1
    (by rw [f27_M1_cyc_top, f27_Z1_finrank, Module.finrank_fin_fun])

/-- Ground spaces for the 2-factor irreducible decomposition of `f27_M1`. -/
abbrev f27M1DecompSpaces : Fin 2 → Type
  | 0 => Fin 1 → ZMod 2
  | 1 => Fin 2 → ZMod 2

/-- Unfolded ground spaces of `f27M1DecompSpaces`. -/
theorem f27M1DecompSpaces_def :
    f27M1DecompSpaces 0 = (Fin 1 → ZMod 2) ∧ f27M1DecompSpaces 1 = (Fin 2 → ZMod 2) :=
  ⟨rfl, rfl⟩

/-- Additive commutative group instance on `f27M1DecompSpaces i`. -/
@[reducible] instance instAddCommGroupF27M1DecompSpaces :
    ∀ i : Fin 2, AddCommGroup (f27M1DecompSpaces i)
  | 0 => inferInstance
  | 1 => inferInstance

/-- `ZMod 2`-module instance on `f27M1DecompSpaces i`. -/
@[reducible] instance instModuleF27M1DecompSpaces :
    ∀ i : Fin 2, Module (ZMod 2) (f27M1DecompSpaces i)
  | 0 => inferInstance
  | 1 => inferInstance

/-- Finite-dimensionality instance on `f27M1DecompSpaces i`. -/
instance instFiniteDimensionalF27M1DecompSpaces :
    ∀ i : Fin 2, FiniteDimensional (ZMod 2) (f27M1DecompSpaces i)
  | 0 => inferInstance
  | 1 => inferInstance

/-- The 2-factor irreducible family `[U_{1,1}, U_{1,2}]` decomposing `f27_M1`. -/
noncomputable def f27M1DecompFactors : ∀ i : Fin 2, QMatroid (ZMod 2) (f27M1DecompSpaces i)
  | 0 => QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1
  | 1 => QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1

/-- Unfolded factors of `f27M1DecompFactors`. -/
theorem f27M1DecompFactors_def :
    f27M1DecompFactors 0 = QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1 ∧
      f27M1DecompFactors 1 = QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1 :=
  ⟨rfl, rfl⟩

/-- Both summands in `f27M1DecompFactors` are irreducible. -/
theorem f27M1DecompFactors_isIrreducible : ∀ i : Fin 2, (f27M1DecompFactors i).IsIrreducible
  | 0 => QMatroid.isIrreducible_of_finrank_eq_one (by rw [Module.finrank_fin_fun])
  | 1 => QMatroid.uniform_isIrreducible 1 Nat.one_pos (by rw [Module.finrank_fin_fun]; decide)

/-- `f27_M1` is linearly equivalent to `QMatroid.piDirectSum f27M1DecompFactors`. -/
theorem f27_M1_isEquiv_piDirectSum :
    f27_M1.IsEquiv (QMatroid.piDirectSum f27M1DecompFactors) :=
  f27_M1_isEquiv_uniform_directSum.trans (piDirectSum_finTwo_isEquiv f27M1DecompFactors).symm

/-- Complete irreducible decomposition of `f27_M1`: both `U_{1,1}` and `U_{1,2}` are irreducible,
and `f27_M1` is linearly equivalent to their binary direct sum and 2-fold `piDirectSum`. -/
theorem f27_M1_irreducible_decomp :
    (QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1).IsIrreducible ∧
      (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1).IsIrreducible ∧
      f27_M1.IsEquiv ((QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1).directSum
        (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)) ∧
      f27_M1.IsEquiv (QMatroid.piDirectSum f27M1DecompFactors) :=
  ⟨f27M1DecompFactors_isIrreducible 0, f27M1DecompFactors_isIrreducible 1,
    f27_M1_isEquiv_uniform_directSum, f27_M1_isEquiv_piDirectSum⟩

/-! #### Part (3): 3-Summand Irreducible Decomposition of `f27_M` -/

/-- Ground spaces `[𝔽₂¹, 𝔽₂², 𝔽₂⁴]` for the 3-factor irreducible decomposition of `f27_M`. -/
abbrev f27MDecompSpaces : Fin 3 → Type
  | 0 => Fin 1 → ZMod 2
  | 1 => Fin 2 → ZMod 2
  | 2 => Fin 4 → ZMod 2

/-- Unfolded ground spaces of `f27MDecompSpaces`. -/
theorem f27MDecompSpaces_def :
    f27MDecompSpaces 0 = (Fin 1 → ZMod 2) ∧
      f27MDecompSpaces 1 = (Fin 2 → ZMod 2) ∧
      f27MDecompSpaces 2 = (Fin 4 → ZMod 2) :=
  ⟨rfl, rfl, rfl⟩

/-- Additive commutative group instance on `f27MDecompSpaces i`. -/
@[reducible] instance instAddCommGroupF27MDecompSpaces :
    ∀ i : Fin 3, AddCommGroup (f27MDecompSpaces i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance

/-- `ZMod 2`-module instance on `f27MDecompSpaces i`. -/
@[reducible] instance instModuleF27MDecompSpaces :
    ∀ i : Fin 3, Module (ZMod 2) (f27MDecompSpaces i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance

/-- Finite-dimensionality instance on `f27MDecompSpaces i`. -/
instance instFiniteDimensionalF27MDecompSpaces :
    ∀ i : Fin 3, FiniteDimensional (ZMod 2) (f27MDecompSpaces i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance

/-- The 3-factor irreducible family `[U_{1,1}, U_{1,2}, f27_M2]` decomposing `f27_M`. -/
noncomputable def f27MDecompFactors : ∀ i : Fin 3, QMatroid (ZMod 2) (f27MDecompSpaces i)
  | 0 => QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1
  | 1 => QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1
  | 2 => f27_M2

/-- Unfolded factors of `f27MDecompFactors`. -/
theorem f27MDecompFactors_def :
    f27MDecompFactors 0 = QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1 ∧
      f27MDecompFactors 1 = QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1 ∧
      f27MDecompFactors 2 = f27_M2 :=
  ⟨rfl, rfl, rfl⟩

/-- All three summands in `f27MDecompFactors` are irreducible. -/
theorem f27MDecompFactors_isIrreducible : ∀ i : Fin 3, (f27MDecompFactors i).IsIrreducible
  | 0 => QMatroid.isIrreducible_of_finrank_eq_one (by rw [Module.finrank_fin_fun])
  | 1 => QMatroid.uniform_isIrreducible 1 Nat.one_pos (by rw [Module.finrank_fin_fun]; decide)
  | 2 => f27_M2_isIrreducible

/-- `f27_M` is linearly equivalent to the 3-fold `piDirectSum` of `f27MDecompFactors`. -/
theorem f27_M_isEquiv_piDirectSum :
    f27_M.IsEquiv (QMatroid.piDirectSum f27MDecompFactors) :=
  f27_M_isEquiv_irreducible_directSum.trans (piDirectSum_finThree_isEquiv f27MDecompFactors).symm

/-- Complete 3-summand irreducible decomposition of `f27_M` in both `piDirectSum` and nested binary
direct-sum forms. -/
theorem f27_M_irreducible_decomp :
    (∀ i : Fin 3, (f27MDecompFactors i).IsIrreducible) ∧
      f27_M.IsEquiv (QMatroid.piDirectSum f27MDecompFactors) ∧
      f27_M.IsEquiv (((QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1).directSum
        (QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1)).directSum f27_M2) :=
  ⟨f27MDecompFactors_isIrreducible, f27_M_isEquiv_piDirectSum,
    f27_M_isEquiv_irreducible_directSum⟩

/-! #### Part (4): Full Component `f27NFull`, Irreducibility, and Non-Equivalence with `f27_M` -/

/-- The 6-dimensional full component `f27_N.restrict f27_H6` of `f27_N`. -/
noncomputable def f27NFull : QMatroid (ZMod 2) f27_H6 := f27_N.restrict f27_H6

/-- Unfolded definition of `f27NFull`. -/
theorem f27NFull_def : f27NFull = f27_N.restrict f27_H6 := rfl

/-- `f27NFull` has rank `3`. -/
theorem f27NFull_rank : f27NFull.rank = 3 := by
  rw [f27NFull_def, QMatroid.restrict_rank, f27_N_rk_H6]

/-- `f27NFull` is full. -/
theorem f27NFull_isFull : f27NFull.IsFull := by
  rw [QMatroid.isFull_iff_isCyclicFlat_bot_and_top, f27NFull_def,
    QMatroid.restrict_isCyclicFlat_iff f27_N_isCyclicFlat_H6,
    QMatroid.restrict_isCyclicFlat_iff f27_N_isCyclicFlat_H6,
    Submodule.map_bot, Submodule.map_top, Submodule.range_subtype]
  refine ⟨⟨?_, f27_N.isOpen_bot⟩, f27_N_isCyclicFlat_H6⟩
  rw [← f27_N_closure_bot]; exact f27_N.isFlat_closure ⊥

/-- `f27NFull` is representable over `GF8`. -/
theorem f27NFull_isRepresentable_GF8 : f27NFull.IsRepresentable GF8 := by
  have hN : f27_N.IsRepresentable GF8 := f27_N_def ▸ QMatroid.isRepresentable_ofMatrix f27_G
  exact hN.restrict f27_H6

private lemma restrict_isEquiv_of_eq {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M : QMatroid F E) {X Y : Submodule F E} (h : X = Y) :
    (M.restrict X).IsEquiv (M.restrict Y) :=
  h ▸ QMatroid.isEquiv_refl (M.restrict X)

/-- `f27_N` splits as the direct sum of the free rank-`1` $q$-matroid `U_{1,1}` and `f27NFull`. -/
theorem f27_N_isEquiv_free_directSum_full :
    f27_N.IsEquiv ((QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1).directSum f27NFull) := by
  obtain ⟨E₂, hcompl⟩ := Submodule.exists_isCompl (f27_N.cyc ⊤)
  have hsplit := f27_N.restrict_cyc_top_directSum_isEquiv hcompl
  have hE₂_free : f27_N.restrict E₂ = QMatroid.free (ZMod 2) E₂ :=
    f27_N.restrict_compl_cyc_top_eq_free hcompl
  have hE₂_dim : Module.finrank (ZMod 2) E₂ = 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (f27_N.cyc ⊤) E₂
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, f27_N_finrank_cyc_top] at hmod
    omega
  have hE₂_eqv : (f27_N.restrict E₂).IsEquiv (QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1) := by
    rw [hE₂_free, QMatroid.free_def, hE₂_dim]
    exact uniform_isEquiv_of_finrank_eq 1 (by rw [hE₂_dim, Module.finrank_fin_fun])
  have hcyc_eqv : (f27_N.restrict (f27_N.cyc ⊤)).IsEquiv f27NFull :=
    restrict_isEquiv_of_eq f27_N f27_N_cyc_top
  exact hsplit.symm.trans ((QMatroid.directSum_comm_isEquiv _ _).trans
    (hE₂_eqv.directSum hcyc_eqv))

/-- `f27_N` and `f27NFull` have the same number of cyclic flats. -/
theorem f27_N_card_cyclicFlat_eq_full :
    Nat.card f27_N.CyclicFlat = Nat.card f27NFull.CyclicFlat := by
  let e : f27_N.CyclicFlat ≃ f27NFull.CyclicFlat :=
    { toFun := fun z ↦
        ⟨z.carrier.comap f27_H6.subtype, by
          rw [f27NFull_def, QMatroid.restrict_isCyclicFlat_iff f27_N_isCyclicFlat_H6,
            Submodule.map_comap_subtype,
            inf_eq_right.mpr (f27_N_cyc_top ▸ z.isCyclicFlat.isOpen.le_cyc le_top)]
          exact z.isCyclicFlat⟩
      invFun := fun u ↦
        ⟨u.carrier.map f27_H6.subtype,
          (QMatroid.restrict_isCyclicFlat_iff f27_N_isCyclicFlat_H6 u.carrier).mp u.isCyclicFlat⟩
      left_inv := fun z ↦ QMatroid.CyclicFlat.carrier_injective (by
        change (z.carrier.comap f27_H6.subtype).map f27_H6.subtype = z.carrier
        rw [Submodule.map_comap_subtype,
          inf_eq_right.mpr (f27_N_cyc_top ▸ z.isCyclicFlat.isOpen.le_cyc le_top)])
      right_inv := fun u ↦ QMatroid.CyclicFlat.carrier_injective (by
        change (u.carrier.map f27_H6.subtype).comap f27_H6.subtype = u.carrier
        exact Submodule.comap_map_eq_of_injective f27_H6.injective_subtype u.carrier) }
  exact Nat.card_congr e

/-! ##### Algebraic Proof of `f27NFull_isIrreducible` -/

private lemma gf8_one_add_one : (1 : GF8) + 1 = 0 := by
  have h := congrArg (algebraMap (ZMod 2) GF8) (by decide : (1 : ZMod 2) + 1 = 0)
  simpa only [map_add, map_one, map_zero] using h

private lemma ω8_ne_zero : ω8 ≠ 0 := by
  intro h
  have h1 := ω8_cube
  rw [h, zero_pow (by decide), zero_add] at h1
  exact zero_ne_one h1

private lemma ω8_add_one_ne_zero : ω8 + 1 ≠ 0 := by
  intro h
  have h1 := ω8_cube
  rw [h] at h1
  have h2 : ω8 * (ω8 * ω8) = 0 := by simpa [pow_succ, pow_one, mul_assoc] using h1
  rcases mul_eq_zero.mp h2 with h0 | h2'
  · exact ω8_ne_zero h0
  · rcases mul_eq_zero.mp h2' with h0 | h0 <;> exact ω8_ne_zero h0

private lemma mem_f27_H6_iff (x : Fin 7 → ZMod 2) : x ∈ f27_H6 ↔ x 2 = x 0 + x 1 := by
  constructor
  · intro hx
    rw [f27_H6_def] at hx
    rcases Submodule.mem_map.mp hx with ⟨⟨p₁, p₂⟩, ⟨hp₁, -⟩, hp_eq⟩
    simp only [LinearEquiv.coe_coe] at hp_eq
    have h1 : p₁ ∈ f27_Z1 := hp₁
    rw [f27_Z1_def, Submodule.span_insert, Submodule.mem_sup] at h1
    rcases h1 with ⟨_, ha, _, hb, rfl⟩
    rcases Submodule.mem_span_singleton.mp ha with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hb with ⟨b, rfl⟩
    have hx0 : x 0 = a := by
      have h := congrFun hp_eq (Fin.castAdd 4 0)
      rw [sumProdFinEquiv_apply_castAdd] at h; simpa using h.symm
    have hx1 : x 1 = b := by
      have h := congrFun hp_eq (Fin.castAdd 4 1)
      rw [sumProdFinEquiv_apply_castAdd] at h; simpa using h.symm
    have hx2 : x 2 = a + b := by
      have h := congrFun hp_eq (Fin.castAdd 4 2)
      rw [sumProdFinEquiv_apply_castAdd] at h; simpa [Matrix.cons_val_two] using h.symm
    rw [hx0, hx1, hx2]
  · intro hx2
    rw [f27_H6_def]
    let p₁ : Fin 3 → ZMod 2 := ![x 0, x 1, x 2]
    let p₂ : Fin 4 → ZMod 2 := fun j ↦ x (Fin.natAdd 3 j)
    refine ⟨(p₁, p₂), ⟨?_, Submodule.mem_top⟩, ?_⟩
    · have hp₁ : p₁ = x 0 • (![1, 0, 1] : Fin 3 → ZMod 2) + x 1 • ![0, 1, 1] := by
        ext i; fin_cases i <;> simp [p₁, hx2, Matrix.cons_val_two]
      rw [hp₁, f27_Z1_def]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · change sumProdFinEquiv (ZMod 2) 3 4 (p₁, p₂) = x
      ext k; obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 3) (n := 4)).surjective k
      cases s with
      | inl i =>
          rw [finSumFinEquiv_apply_left, sumProdFinEquiv_apply_castAdd]
          fin_cases i <;> rfl
      | inr j =>
          rw [finSumFinEquiv_apply_right, sumProdFinEquiv_apply_natAdd]

private lemma f27_G_apply_zero (x : Fin 7 → ZMod 2) :
    QMatroid.matrixToLinearMap (ZMod 2) f27_G x 0 =
      algebraMap (ZMod 2) GF8 (x 0) + algebraMap (ZMod 2) GF8 (x 2) * ω8 ^ 3 := by
  have h0 : (0 : Fin 4) = Fin.castAdd 2 0 := rfl
  rw [h0, QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, f27_G_def]
  change ∑ i : Fin (3 + 4),
      blockDiagMatrix f27_G1 f27_G2 (Fin.castAdd 2 0) i * algebraMap (ZMod 2) GF8 (x i) = _
  rw [Fin.sum_univ_add]
  simp only [blockDiagMatrix_apply_castAdd_castAdd, blockDiagMatrix_apply_castAdd_natAdd,
    zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_three, f27_G1_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul]
  change algebraMap (ZMod 2) GF8 (x 0) + ω8 ^ 3 * algebraMap (ZMod 2) GF8 (x 2) = _
  ring

private lemma f27_H6_first_three_zero_of_G_apply_zero {x : Fin 7 → ZMod 2}
    (hx : x ∈ f27_H6) (hG0 : QMatroid.matrixToLinearMap (ZMod 2) f27_G x 0 = 0) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  have hx2 : x 2 = x 0 + x 1 := (mem_f27_H6_iff x).mp hx
  rw [f27_G_apply_zero, hx2] at hG0
  have hz0 : x 0 = 0 ∨ x 0 = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x 0)
  have hz1 : x 1 = 0 ∨ x 1 = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x 1)
  rcases hz0 with h0 | h0 <;> rcases hz1 with h1 | h1
  · exact ⟨h0, h1, by simp [hx2, h0, h1]⟩
  · exfalso
    rw [h0, h1, zero_add, map_zero, map_one, zero_add, one_mul, ω8_cube] at hG0
    exact ω8_add_one_ne_zero hG0
  · exfalso
    rw [h0, h1, add_zero, map_one, one_mul, ω8_cube] at hG0
    have hω : ω8 = 0 := by
      calc ω8 = 0 + ω8 := (zero_add ω8).symm
        _ = (1 + 1) + ω8 := by rw [gf8_one_add_one]
        _ = 1 + (ω8 + 1) := by ring
        _ = 0 := hG0
    exact ω8_ne_zero hω
  · exfalso
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h0, h1, h11, map_one, map_zero, zero_mul, add_zero] at hG0
    exact one_ne_zero hG0

private lemma f27_G_injective : Function.Injective (QMatroid.matrixToLinearMap (ZMod 2) f27_G) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hrk : f27_N.rk ((ZMod 2) ∙ x) = 0 := by
    rw [f27_N_def, QMatroid.ofMatrix_def, QMatroid.ofLinearMap_rk_apply]
    have hspan : Submodule.span GF8
        (QMatroid.matrixToLinearMap (ZMod 2) f27_G '' (((ZMod 2) ∙ x : Submodule _ _) : Set _)) =
        ⊥ := by
      refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
      rintro _ ⟨y, hy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [LinearMap.map_smul, hx, smul_zero]; exact Submodule.zero_mem ⊥
    rw [hspan, finrank_bot]
  have hmem : x ∈ f27_N.closure ⊥ := (f27_N.mem_closure_bot_iff_rk_span_singleton x).mpr hrk
  rwa [f27_N_closure_bot] at hmem

private def projLeft3 : (Fin 7 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x i := x (Fin.castAdd 4 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projRight4 : (Fin 7 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x j := x (Fin.natAdd 3 j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma f27_N_finrank_le_two_of_le_H6_of_rk_le_one
    {V : Submodule (ZMod 2) (Fin 7 → ZMod 2)} (hVH6 : V ≤ f27_H6) (hrk : f27_N.rk V ≤ 1) :
    Module.finrank (ZMod 2) V ≤ 2 := by
  let φ := QMatroid.matrixToLinearMap (ZMod 2) f27_G
  let S : Submodule GF8 (Fin 4 → GF8) := Submodule.span GF8 (φ '' (V : Set (Fin 7 → ZMod 2)))
  have hSdim : Module.finrank GF8 S ≤ 1 := by
    rw [f27_N_def, QMatroid.ofMatrix_def, QMatroid.ofLinearMap_rk_apply] at hrk
    exact hrk
  have hex_w : ∃ w : Fin 4 → GF8, S ≤ GF8 ∙ w := by
    by_cases h0 : Module.finrank GF8 S = 0
    · exact ⟨0, by rw [finrank_eq_zero.mp h0]; exact bot_le⟩
    · have hS1 : Module.finrank GF8 S = 1 := by omega
      have hSne : S ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hS1; omega
      obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
      have heq : GF8 ∙ w = S := Submodule.eq_of_le_of_finrank_eq
        (span_le.mpr (Set.singleton_subset_iff.mpr hwS)) (by rw [finrank_span_singleton hw0, hS1])
      exact ⟨w, heq.symm.le⟩
  obtain ⟨w, hwS⟩ := hex_w
  have hmul : ∀ x ∈ V, ∃ c : GF8, φ x = c • w := fun x hxV ↦ by
    have hmem : φ x ∈ GF8 ∙ w := hwS (Submodule.subset_span ⟨x, hxV, rfl⟩)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  by_cases hw0 : w 0 = 0
  · have hleft0 : ∀ x ∈ V, x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := fun x hxV ↦ by
      obtain ⟨c, hc⟩ := hmul x hxV
      have hG0 : φ x 0 = 0 := by rw [hc, Pi.smul_apply, smul_eq_mul, hw0, mul_zero]
      exact f27_H6_first_three_zero_of_G_apply_zero (hVH6 hxV) hG0
    have hVeq : V = ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod (V.map projRight4)).map
        (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap := by
      ext x; simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_bot,
        LinearEquiv.coe_coe]
      constructor
      · intro hxV
        refine ⟨(0, projRight4 x), ⟨rfl, ⟨x, hxV, rfl⟩⟩, ?_⟩
        obtain ⟨h0, h1, h2⟩ := hleft0 x hxV
        ext k; obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 3) (n := 4)).surjective k
        cases s with
        | inl i =>
            rw [finSumFinEquiv_apply_left, sumProdFinEquiv_apply_castAdd]
            fin_cases i <;> simp [h0, h1, h2]
        | inr j =>
            rw [finSumFinEquiv_apply_right, sumProdFinEquiv_apply_natAdd]; rfl
      · rintro ⟨⟨p₁, p₂⟩, ⟨rfl, ⟨y, hyV, rfl⟩⟩, rfl⟩
        obtain ⟨h0, h1, h2⟩ := hleft0 y hyV
        have heq : sumProdFinEquiv (ZMod 2) 3 4 (0, projRight4 y) = y := by
          ext k; obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 3) (n := 4)).surjective k
          cases s with
          | inl i =>
              rw [finSumFinEquiv_apply_left, sumProdFinEquiv_apply_castAdd]
              fin_cases i <;> simp [h0, h1, h2]
          | inr j =>
              rw [finSumFinEquiv_apply_right, sumProdFinEquiv_apply_natAdd]; rfl
        rwa [heq]
    have hdimV : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (V.map projRight4) := by
      conv_lhs => rw [hVeq]
      rw [← (Submodule.equivMapOfInjective (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap
          (sumProdFinEquiv (ZMod 2) 3 4).injective _).finrank_eq,
        ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prodEquiv (V.map projRight4)).finrank_eq,
        Module.finrank_prod, finrank_bot, zero_add]
    have hrk2 : f27_M2.rk (V.map projRight4) ≤ 1 := by
      have h1 : f27_N.rk V = f27_M2.rk (V.map projRight4) := by
        conv_lhs => rw [hVeq, f27_N_def, f27_G_def]
        rw [blockDiag_rk_map_prod, ← f27_M1_def, ← f27_M2_def, f27_M1.rk_bot, zero_add]
      omega
    rw [hdimV]
    by_contra hgt
    obtain ⟨H, hHV, hH3⟩ := Submodule.exists_le_and_finrank_eq (V.map projRight4) (by omega : 3 ≤ _)
    have hHrk : f27_M2.rk H = 2 := by
      have hcod := (QMatroid.cyc_top_eq_top_iff f27_M2).mp f27_M2_cyc_top H
        (by rw [hH3, Module.finrank_fin_fun])
      rw [f27_M2_rank] at hcod; exact hcod
    have hle := f27_M2.rk_mono hHV
    omega
  · let f : V →ₗ[ZMod 2] (Fin 3 → ZMod 2) := projLeft3.comp V.subtype
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x, hxV⟩ hxker
      rw [LinearMap.mem_ker] at hxker
      have hx0 : x 0 = 0 := congrFun hxker 0
      have hx2 : x 2 = 0 := congrFun hxker 2
      have hG0 : φ x 0 = 0 := by rw [f27_G_apply_zero, hx0, hx2, map_zero, zero_mul, add_zero]
      obtain ⟨c, hc⟩ := hmul x hxV
      have hc0 : c = 0 := by
        have hcw : c * w 0 = 0 := by simpa [hc] using hG0
        exact (mul_eq_zero.mp hcw).resolve_right hw0
      have hφx : φ x = 0 := by rw [hc, hc0, zero_smul]
      exact Subtype.ext (f27_G_injective (hφx.trans (map_zero φ).symm))
    have hf_range : LinearMap.range f ≤ f27_Z1 := by
      rintro _ ⟨⟨x, hxV⟩, rfl⟩
      have hx2 : x 2 = x 0 + x 1 := (mem_f27_H6_iff x).mp (hVH6 hxV)
      have heq : f ⟨x, hxV⟩ = x 0 • (![1, 0, 1] : Fin 3 → ZMod 2) + x 1 • ![0, 1, 1] := by
        ext i; fin_cases i
        · simp [f, projLeft3]
        · simp [f, projLeft3]
        · simp [f, projLeft3, Matrix.cons_val_two, hx2]
      rw [heq, f27_Z1_def]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    calc Module.finrank (ZMod 2) V
      _ = Module.finrank (ZMod 2) (LinearMap.range f) :=
          (LinearMap.finrank_range_of_inj hf_inj).symm
      _ ≤ Module.finrank (ZMod 2) f27_Z1 := Submodule.finrank_mono hf_range
      _ = 2 := f27_Z1_finrank

private lemma f27NFull_isCyclicFlat_of_finrank_two_rk_one
    {U : Submodule (ZMod 2) (Fin 7 → ZMod 2)} (hUle : U ≤ f27_H6)
    (hUdim : Module.finrank (ZMod 2) U = 2) (hUrk : f27_N.rk U = 1) :
    f27NFull.IsCyclicFlat (U.comap f27_H6.subtype) := by
  let U' : Submodule (ZMod 2) f27_H6 := U.comap f27_H6.subtype
  have hU'map : U'.map f27_H6.subtype = U := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hUle]
  have hU'dim : Module.finrank (ZMod 2) U' = 2 := by
    rw [(Submodule.equivMapOfInjective f27_H6.subtype f27_H6.injective_subtype U').finrank_eq,
      hU'map, hUdim]
  have hU'rk : f27NFull.rk U' = 1 := by
    rw [f27NFull_def, QMatroid.restrict_rk_apply, hU'map, hUrk]
  rw [QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic, QMatroid.isFlat_def,
    QMatroid.isCyclic_iff_forall_codim_one]
  refine ⟨fun x hx ↦ ?_, fun W hWU hWdim ↦ ?_⟩
  · have hxU : (x : Fin 7 → ZMod 2) ∉ U := hx
    have hmap_sup :
        (U' ⊔ (ZMod 2) ∙ x).map f27_H6.subtype = U ⊔ (ZMod 2) ∙ (x : Fin 7 → ZMod 2) := by
      rw [Submodule.map_sup, hU'map, Submodule.map_span, Set.image_singleton, Submodule.coe_subtype]
    have hsup_le : U ⊔ (ZMod 2) ∙ (x : Fin 7 → ZMod 2) ≤ f27_H6 :=
      sup_le hUle (span_le.mpr (Set.singleton_subset_iff.mpr x.2))
    have hsup_dim : Module.finrank (ZMod 2) ↥(U ⊔ (ZMod 2) ∙ (x : Fin 7 → ZMod 2)) = 3 := by
      rw [Submodule.finrank_sup_span_singleton hxU, hUdim]
    rw [hU'rk, f27NFull_def, QMatroid.restrict_rk_apply, hmap_sup]
    by_contra hle1
    have := f27_N_finrank_le_two_of_le_H6_of_rk_le_one hsup_le (by omega)
    omega
  · rw [hU'dim] at hWdim
    have hW1 : Module.finrank (ZMod 2) W = 1 := by omega
    have hWmap1 : Module.finrank (ZMod 2) (W.map f27_H6.subtype) = 1 := by
      rw [← (Submodule.equivMapOfInjective f27_H6.subtype f27_H6.injective_subtype W).finrank_eq,
        hW1]
    rw [hU'rk, f27NFull_def, QMatroid.restrict_rk_apply]
    exact (QMatroid.closure_bot_eq_bot_iff f27_N).mp f27_N_closure_bot _ hWmap1

private def f27NPlaneU0 : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  (f27_Z1.prod (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2))).map
    (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap

private def f27NPlaneU1 : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod f27_W1).map
    (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap

private def f27NPlaneU2 : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod f27_W2).map
    (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap

private def f27NPlaneU3 : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod f27_W3).map
    (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap

private def f27NRight4 : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod
    (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2))).map
    (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap

private lemma f27NPlaneU0_props :
    f27NPlaneU0 ≤ f27_H6 ∧ Module.finrank (ZMod 2) f27NPlaneU0 = 2 ∧ f27_N.rk f27NPlaneU0 = 1 := by
  refine ⟨Submodule.map_mono (Submodule.prod_mono le_rfl le_top), ?_, ?_⟩
  · rw [f27NPlaneU0,
      ← (Submodule.equivMapOfInjective (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap
        (sumProdFinEquiv (ZMod 2) 3 4).injective _).finrank_eq,
      (f27_Z1.prodEquiv (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2))).finrank_eq,
      Module.finrank_prod, f27_Z1_finrank, finrank_bot]
  · rw [f27NPlaneU0, f27_N_def, f27_G_def, blockDiag_rk_map_prod, ← f27_M1_def, ← f27_M2_def,
      f27_M1_rk_Z1, f27_M2.rk_bot]

private lemma f27NPlaneRight_props {W : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hWdim : Module.finrank (ZMod 2) W = 2) (hWrk : f27_M2.rk W = 1) :
    let U := ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod W).map
      (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap
    U ≤ f27_H6 ∧ Module.finrank (ZMod 2) U = 2 ∧ f27_N.rk U = 1 := by
  refine ⟨Submodule.map_mono (Submodule.prod_mono bot_le le_top), ?_, ?_⟩
  · rw [← (Submodule.equivMapOfInjective (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap
        (sumProdFinEquiv (ZMod 2) 3 4).injective _).finrank_eq,
      ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prodEquiv W).finrank_eq,
      Module.finrank_prod, finrank_bot, zero_add, hWdim]
  · rw [f27_N_def, f27_G_def, blockDiag_rk_map_prod, ← f27_M1_def, ← f27_M2_def,
      f27_M1.rk_bot, zero_add, hWrk]

private lemma f27_sepPlane_props :
    f27_sepPlane ≤ f27_H6 ∧ Module.finrank (ZMod 2) f27_sepPlane = 2 ∧
      f27_N.rk f27_sepPlane = 1 := by
  have hle : f27_sepPlane ≤ f27_H6 := by
    rw [f27_sepPlane_def, span_le]
    rintro z (rfl | rfl) <;> rw [SetLike.mem_coe, mem_f27_H6_iff] <;> decide
  have hdim : Module.finrank (ZMod 2) f27_sepPlane = 2 := by
    have hsp : f27_sepPlane =
        ((ZMod 2) ∙ (![1, 0, 1, 0, 0, 0, 1] : Fin 7 → ZMod 2)) ⊔
          ((ZMod 2) ∙ (![1, 1, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2)) := by
      rw [f27_sepPlane_def, Submodule.span_insert, sup_comm]
    have hu0 : (![1, 0, 1, 0, 0, 0, 1] : Fin 7 → ZMod 2) ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    have hnot : (![1, 1, 0, 0, 0, 1, 1] : Fin 7 → ZMod 2) ∉
        ((ZMod 2) ∙ (![1, 0, 1, 0, 0, 0, 1] : Fin 7 → ZMod 2)) := fun hm ↦ by
      rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
      have h1 := congrFun hc 1; simp at h1
    rw [hsp, Submodule.finrank_sup_span_singleton hnot, finrank_span_singleton hu0]
  have hrk : f27_N.rk f27_sepPlane = 1 := by
    have hne2 : f27_N.rk f27_sepPlane ≠ 2 := by
      have hnot := f27_sepPlane_not_isIndep_N
      rw [QMatroid.isIndep_def, hdim] at hnot
      exact hnot
    have hle2 : f27_N.rk f27_sepPlane ≤ 2 := (f27_N.rk_le_finrank f27_sepPlane).trans_eq hdim
    obtain ⟨L, hLle, hL1⟩ := Submodule.exists_le_and_finrank_eq f27_sepPlane (by omega : 1 ≤ _)
    have hLrk : f27_N.rk L = 1 := (QMatroid.closure_bot_eq_bot_iff f27_N).mp f27_N_closure_bot L hL1
    have hge1 : 1 ≤ f27_N.rk f27_sepPlane := hLrk ▸ f27_N.rk_mono hLle
    omega
  exact ⟨hle, hdim, hrk⟩

private lemma f27NRight4_sup_of_spread {A B : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hA : A ∈ f27_spread) (hB : B ∈ f27_spread) (hne : A ≠ B) :
    ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod A).map
        (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap ⊔
      ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod B).map
        (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap = f27NRight4 := by
  have hAB : A ⊔ B = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [f27_spread_isPartialSpread.inf_eq_bot hA hB hne, finrank_bot, add_zero,
      f27_spread_isPartialSpread.finrank_eq hA, f27_spread_isPartialSpread.finrank_eq hB] at hmod
    rw [Module.finrank_fin_fun]; omega
  rw [f27NRight4, ← Submodule.map_sup]
  congr 1
  ext ⟨x, y⟩
  simp only [Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true]
  constructor
  · rintro ⟨⟨x₁, y₁⟩, ⟨rfl, _⟩, ⟨x₂, y₂⟩, ⟨rfl, _⟩, h⟩
    have := congrArg Prod.fst h; simpa using this.symm
  · rintro rfl
    have hy : y ∈ A ⊔ B := hAB.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact ⟨(0, y₁), ⟨rfl, hy₁⟩, (0, y₂), ⟨rfl, hy₂⟩, by simp⟩

private lemma f27NPlaneU0_sup_Right4 : f27NPlaneU0 ⊔ f27NRight4 = f27_H6 := by
  rw [f27NPlaneU0, f27NRight4, f27_H6_def, ← Submodule.map_sup]
  congr 1
  ext ⟨x, y⟩
  simp only [Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true]
  constructor
  · rintro ⟨⟨x₁, y₁⟩, ⟨hx₁, rfl⟩, ⟨x₂, y₂⟩, rfl, h⟩
    have hfst : x₁ = x := by simpa using congrArg Prod.fst h
    exact hfst ▸ hx₁
  · intro hx
    exact ⟨(x, 0), ⟨hx, rfl⟩, (0, y), rfl, by simp⟩

private lemma f27NRight4_finrank : Module.finrank (ZMod 2) f27NRight4 = 4 := by
  rw [f27NRight4,
    ← (Submodule.equivMapOfInjective (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap
      (sumProdFinEquiv (ZMod 2) 3 4).injective _).finrank_eq,
    ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prodEquiv
      (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2))).finrank_eq,
    Module.finrank_prod, finrank_bot, zero_add, finrank_top, Module.finrank_fin_fun]

private lemma f27_sepPlane_not_le_Right4 : ¬ f27_sepPlane ≤ f27NRight4 := by
  intro hle
  have hmem : (![1, 0, 1, 0, 0, 0, 1] : Fin 7 → ZMod 2) ∈ f27NRight4 :=
    hle (by rw [f27_sepPlane_def]; exact Submodule.subset_span (by simp))
  rcases Submodule.mem_map.mp hmem with ⟨⟨p₁, p₂⟩, ⟨hp₁, -⟩, hp_eq⟩
  have hp₁0 : p₁ = 0 := hp₁
  subst hp₁0
  have h0 := congrFun hp_eq (Fin.castAdd 4 0)
  simp only [LinearEquiv.coe_coe, sumProdFinEquiv_apply_castAdd, Pi.zero_apply] at h0
  exact zero_ne_one h0

private lemma f27_W1_ne_W2 : f27_W1 ≠ f27_W2 := fun h ↦ by
  have hmem : (![0, 1, 0, 0] : Fin 4 → ZMod 2) ∈ f27_W1 :=
    h ▸ (by rw [f27_W2_def]; exact Submodule.subset_span (by simp))
  rw [f27_W1_def, Submodule.span_insert, Submodule.mem_sup] at hmem
  rcases hmem with ⟨_, ha, _, hb, hsum⟩
  rcases Submodule.mem_span_singleton.mp ha with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hb with ⟨b, rfl⟩
  have h0 : a = 0 := by simpa using congrFun hsum 0
  have h1 : b = 1 := by simpa using congrFun hsum 1
  have h3 : b = 0 := by simpa [Matrix.cons_val_three] using congrFun hsum 3
  rw [h1] at h3; exact one_ne_zero h3

private lemma f27_W1_ne_W3 : f27_W1 ≠ f27_W3 := fun h ↦ by
  have hmem : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ∈ f27_W3 :=
    h ▸ (by rw [f27_W1_def]; exact Submodule.subset_span (by simp))
  rw [f27_W3_def, Submodule.span_insert, Submodule.mem_sup] at hmem
  rcases hmem with ⟨_, ha, _, hb, hsum⟩
  rcases Submodule.mem_span_singleton.mp ha with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hb with ⟨b, rfl⟩
  have h0 := congrFun hsum 0; simp at h0

private lemma f27_W2_ne_W3 : f27_W2 ≠ f27_W3 := fun h ↦ by
  have hmem : (![0, 1, 0, 0] : Fin 4 → ZMod 2) ∈ f27_W3 :=
    h ▸ (by rw [f27_W2_def]; exact Submodule.subset_span (by simp))
  rw [f27_W3_def, Submodule.span_insert, Submodule.mem_sup] at hmem
  rcases hmem with ⟨_, ha, _, hb, hsum⟩
  rcases Submodule.mem_span_singleton.mp ha with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hb with ⟨b, rfl⟩
  have h1 := congrFun hsum 1; simp at h1

private lemma f27NPlaneRight_inj {A B : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (h : ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod A).map
        (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap =
      ((⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)).prod B).map
        (sumProdFinEquiv (ZMod 2) 3 4).toLinearMap) : A = B := by
  have hp := Submodule.map_injective_of_injective (sumProdFinEquiv (ZMod 2) 3 4).injective h
  ext y
  have hy := SetLike.ext_iff.mp hp (0, y)
  simpa using hy

private lemma f27NPlaneU0_ne_sepPlane : f27NPlaneU0 ≠ f27_sepPlane := by
  intro heq
  have hmem : (![1, 0, 1, 0, 0, 0, 1] : Fin 7 → ZMod 2) ∈ f27NPlaneU0 := by
    rw [heq, f27_sepPlane_def]; exact Submodule.subset_span (by simp)
  rcases Submodule.mem_map.mp hmem with ⟨⟨p₁, p₂⟩, ⟨-, hp₂⟩, hp_eq⟩
  have hp₂0 : p₂ = 0 := hp₂
  subst hp₂0
  have h6 := congrFun hp_eq (Fin.natAdd 3 (3 : Fin 4))
  simp only [LinearEquiv.coe_coe, sumProdFinEquiv_apply_natAdd, Pi.zero_apply] at h6
  exact zero_ne_one h6

private lemma f27NFull_no_splitting_rk_one_two
    {Z₁ Z₂ : Submodule (ZMod 2) f27_H6}
    (hZ₁ne : Z₁ ≠ ⊥) (_hZ₂ne : Z₂ ≠ ⊥)
    (_hZ₁cf : f27NFull.IsCyclicFlat Z₁) (_hZ₂cf : f27NFull.IsCyclicFlat Z₂)
    (hcompl : IsCompl Z₁ Z₂)
    (hrk1 : f27NFull.rk Z₁ = 1) (_hrk2 : f27NFull.rk Z₂ = 2)
    (hsplit : ∀ Z : Submodule (ZMod 2) f27_H6, f27NFull.IsCyclicFlat Z ↔
      ∃ Y₁ Y₂ : Submodule (ZMod 2) f27_H6,
        Y₁ ≤ Z₁ ∧ f27NFull.IsCyclicFlat Y₁ ∧ Y₂ ≤ Z₂ ∧ f27NFull.IsCyclicFlat Y₂ ∧ Z = Y₁ ⊔ Y₂) :
    False := by
  have hcf_dim_ge_two : ∀ {Y : Submodule (ZMod 2) f27_H6},
      f27NFull.IsCyclicFlat Y → Y ≠ ⊥ → 2 ≤ Module.finrank (ZMod 2) Y := by
    intro Y hYcf hYne
    have hYrk_ne : f27NFull.rk Y ≠ 0 :=
      fun h ↦ hYne ((f27NFull_isFull.rk_eq_zero_iff Y).mp h)
    have hYdim_pos : 0 < Module.finrank (ZMod 2) Y := by
      by_contra h0; exact hYne (finrank_eq_zero.mp (by omega))
    by_contra hlt
    have hY1 : Module.finrank (ZMod 2) Y = 1 := by omega
    have hbot := (f27NFull.isOpen_iff_forall_codim_one Y).mp hYcf.isOpen ⊥ bot_le
      (by rw [finrank_bot, hY1])
    rw [f27NFull.rk_bot] at hbot
    exact hYrk_ne hbot.symm
  have hZ₁_dim : Module.finrank (ZMod 2) Z₁ = 2 := by
    have hge := hcf_dim_ge_two _hZ₁cf hZ₁ne
    have hle : Module.finrank (ZMod 2) (Z₁.map f27_H6.subtype) ≤ 2 :=
      f27_N_finrank_le_two_of_le_H6_of_rk_le_one (Submodule.map_subtype_le f27_H6 Z₁)
        (by rw [← QMatroid.restrict_rk_apply, ← f27NFull_def, hrk1])
    rw [← (Submodule.equivMapOfInjective f27_H6.subtype f27_H6.injective_subtype Z₁).finrank_eq]
      at hle
    omega
  have hZ₂_dim : Module.finrank (ZMod 2) Z₂ = 4 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Z₁ Z₂
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      f27_H6_finrank, hZ₁_dim] at hmod
    omega
  let M₁ : Submodule (ZMod 2) (Fin 7 → ZMod 2) := Z₁.map f27_H6.subtype
  let M₂ : Submodule (ZMod 2) (Fin 7 → ZMod 2) := Z₂.map f27_H6.subtype
  have hM₂_dim : Module.finrank (ZMod 2) M₂ = 4 := by
    rw [← (Submodule.equivMapOfInjective f27_H6.subtype f27_H6.injective_subtype Z₂).finrank_eq,
      hZ₂_dim]
  have hplane_le_M₂ : ∀ {U : Submodule (ZMod 2) (Fin 7 → ZMod 2)},
      U ≤ f27_H6 → Module.finrank (ZMod 2) U = 2 → f27_N.rk U = 1 → U ≠ M₁ → U ≤ M₂ := by
    intro U hUle hUdim hUrk hUne
    let U' : Submodule (ZMod 2) f27_H6 := U.comap f27_H6.subtype
    have hU'map : U'.map f27_H6.subtype = U := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hUle]
    have hU'dim : Module.finrank (ZMod 2) U' = 2 := by
      rw [(Submodule.equivMapOfInjective f27_H6.subtype f27_H6.injective_subtype U').finrank_eq,
        hU'map, hUdim]
    have hU'ne : U' ≠ Z₁ := fun h ↦ hUne (by rw [← hU'map, h])
    have hU'cf : f27NFull.IsCyclicFlat U' :=
      f27NFull_isCyclicFlat_of_finrank_two_rk_one hUle hUdim hUrk
    obtain ⟨Y₁, Y₂, hY₁le, hY₁cf, hY₂le, _, hU'eq⟩ := (hsplit U').mp hU'cf
    have hY₁bot : Y₁ = ⊥ := by
      by_contra hY₁ne
      have hY₁ge := hcf_dim_ge_two hY₁cf hY₁ne
      have hY₁le_Z₁ := Submodule.finrank_mono hY₁le
      have hY₁eq_Z₁ : Y₁ = Z₁ := Submodule.eq_of_le_of_finrank_eq hY₁le (by omega)
      have hY₁le_U' : Y₁ ≤ U' := hU'eq ▸ le_sup_left
      have hY₁eq_U' : Y₁ = U' := Submodule.eq_of_le_of_finrank_eq hY₁le_U' (by omega)
      exact hU'ne (hY₁eq_U'.symm.trans hY₁eq_Z₁)
    have hU'le : U' ≤ Z₂ := by rw [hU'eq, hY₁bot, bot_sup_eq]; exact hY₂le
    rw [← hU'map]
    exact Submodule.map_mono hU'le
  have hU0 := f27NPlaneU0_props
  have hU1 := f27NPlaneRight_props f27_W1_finrank f27_M2_rk_W1
  have hU2 := f27NPlaneRight_props f27_W2_finrank f27_M2_rk_W2
  have hU3 := f27NPlaneRight_props f27_W3_finrank f27_M2_rk_W3
  have hU4 := f27_sepPlane_props
  have h12 : f27NPlaneU1 ≠ f27NPlaneU2 := fun h ↦ f27_W1_ne_W2 (f27NPlaneRight_inj h)
  have h13 : f27NPlaneU1 ≠ f27NPlaneU3 := fun h ↦ f27_W1_ne_W3 (f27NPlaneRight_inj h)
  have h23 : f27NPlaneU2 ≠ f27NPlaneU3 := fun h ↦ f27_W2_ne_W3 (f27NPlaneRight_inj h)
  have hR4_le : f27NRight4 ≤ M₂ := by
    by_cases hM1 : M₁ = f27NPlaneU1
    · have hle2 : f27NPlaneU2 ≤ M₂ :=
        hplane_le_M₂ hU2.1 hU2.2.1 hU2.2.2 (hM1 ▸ h12.symm)
      have hle3 : f27NPlaneU3 ≤ M₂ :=
        hplane_le_M₂ hU3.1 hU3.2.1 hU3.2.2 (hM1 ▸ h13.symm)
      rw [← f27NRight4_sup_of_spread (by rw [f27_spread_def]; simp)
        (by rw [f27_spread_def]; simp) f27_W2_ne_W3]
      exact sup_le hle2 hle3
    · have hle1 : f27NPlaneU1 ≤ M₂ :=
        hplane_le_M₂ hU1.1 hU1.2.1 hU1.2.2 (Ne.symm hM1)
      by_cases hM2 : M₁ = f27NPlaneU2
      · have hle3 : f27NPlaneU3 ≤ M₂ :=
          hplane_le_M₂ hU3.1 hU3.2.1 hU3.2.2 (hM2 ▸ h23.symm)
        rw [← f27NRight4_sup_of_spread (by rw [f27_spread_def]; simp)
          (by rw [f27_spread_def]; simp) f27_W1_ne_W3]
        exact sup_le hle1 hle3
      · have hle2 : f27NPlaneU2 ≤ M₂ :=
          hplane_le_M₂ hU2.1 hU2.2.1 hU2.2.2 (Ne.symm hM2)
        rw [← f27NRight4_sup_of_spread (by rw [f27_spread_def]; simp)
          (by rw [f27_spread_def]; simp) f27_W1_ne_W2]
        exact sup_le hle1 hle2
  by_cases hM0 : M₁ = f27NPlaneU0
  · have hle4 : f27_sepPlane ≤ M₂ :=
      hplane_le_M₂ hU4.1 hU4.2.1 hU4.2.2 (hM0 ▸ f27NPlaneU0_ne_sepPlane.symm)
    have hlt : f27NRight4 < f27NRight4 ⊔ f27_sepPlane :=
      lt_of_le_of_ne le_sup_left fun h ↦ f27_sepPlane_not_le_Right4 (h ▸ le_sup_right)
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have hdim_le := Submodule.finrank_mono (sup_le hR4_le hle4)
    rw [f27NRight4_finrank] at hdim_lt
    rw [hM₂_dim] at hdim_le
    omega
  · have hle0 : f27NPlaneU0 ≤ M₂ :=
      hplane_le_M₂ hU0.1 hU0.2.1 hU0.2.2 (Ne.symm hM0)
    have hH6_le : f27_H6 ≤ M₂ := f27NPlaneU0_sup_Right4 ▸ sup_le hle0 hR4_le
    have hdim_le := Submodule.finrank_mono hH6_le
    rw [f27_H6_finrank, hM₂_dim] at hdim_le
    omega

/-- The 6-dimensional full component `f27NFull` of `f27_N` is irreducible. -/
theorem f27NFull_isIrreducible : f27NFull.IsIrreducible := by
  rw [QMatroid.isIrreducible_iff_isFull_and_not_exists_splitting
    (by rw [f27_H6_finrank]; decide)]
  refine ⟨f27NFull_isFull, ?_⟩
  rintro ⟨Z₁, Z₂, hZ₁ne, hZ₂ne, hZ₁cf, hZ₂cf, hcompl, hrk, hsplit⟩
  rw [f27NFull_rank] at hrk
  have hrk1_pos : 1 ≤ f27NFull.rk Z₁ := by
    have hne0 : f27NFull.rk Z₁ ≠ 0 :=
      fun h ↦ hZ₁ne ((f27NFull_isFull.rk_eq_zero_iff Z₁).mp h)
    omega
  have hrk2_pos : 1 ≤ f27NFull.rk Z₂ := by
    have hne0 : f27NFull.rk Z₂ ≠ 0 :=
      fun h ↦ hZ₂ne ((f27NFull_isFull.rk_eq_zero_iff Z₂).mp h)
    omega
  have hcases : (f27NFull.rk Z₁ = 1 ∧ f27NFull.rk Z₂ = 2) ∨
      (f27NFull.rk Z₁ = 2 ∧ f27NFull.rk Z₂ = 1) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact f27NFull_no_splitting_rk_one_two hZ₁ne hZ₂ne hZ₁cf hZ₂cf hcompl h1 h2 hsplit
  · refine f27NFull_no_splitting_rk_one_two hZ₂ne hZ₁ne hZ₂cf hZ₁cf hcompl.symm h2 h1 fun Z ↦ ?_
    rw [hsplit Z]
    constructor
    · rintro ⟨Y₁, Y₂, hY₁, hY₁cf, hY₂, hY₂cf, hEq⟩
      exact ⟨Y₂, Y₁, hY₂, hY₂cf, hY₁, hY₁cf, hEq.trans (sup_comm Y₁ Y₂)⟩
    · rintro ⟨Y₂, Y₁, hY₂, hY₂cf, hY₁, hY₁cf, hEq⟩
      exact ⟨Y₁, Y₂, hY₁, hY₁cf, hY₂, hY₂cf, hEq.trans (sup_comm Y₂ Y₁)⟩

/-- Ground spaces `[𝔽₂¹, f27_H6]` for the 2-factor irreducible decomposition of `f27_N`. -/
abbrev f27NDecompSpaces : Fin 2 → Type
  | 0 => Fin 1 → ZMod 2
  | 1 => f27_H6

/-- Unfolded ground spaces of `f27NDecompSpaces`. -/
theorem f27NDecompSpaces_def :
    f27NDecompSpaces 0 = (Fin 1 → ZMod 2) ∧ f27NDecompSpaces 1 = f27_H6 :=
  ⟨rfl, rfl⟩

/-- Additive commutative group instance on `f27NDecompSpaces i`. -/
@[reducible] instance instAddCommGroupF27NDecompSpaces :
    ∀ i : Fin 2, AddCommGroup (f27NDecompSpaces i)
  | 0 => inferInstance
  | 1 => inferInstance

/-- `ZMod 2`-module instance on `f27NDecompSpaces i`. -/
@[reducible] instance instModuleF27NDecompSpaces :
    ∀ i : Fin 2, Module (ZMod 2) (f27NDecompSpaces i)
  | 0 => inferInstance
  | 1 => inferInstance

/-- Finite-dimensionality instance on `f27NDecompSpaces i`. -/
instance instFiniteDimensionalF27NDecompSpaces :
    ∀ i : Fin 2, FiniteDimensional (ZMod 2) (f27NDecompSpaces i)
  | 0 => inferInstance
  | 1 => inferInstance

/-- The 2-factor irreducible family `[U_{1,1}, f27NFull]` decomposing `f27_N`. -/
noncomputable def f27NDecompFactors : ∀ i : Fin 2, QMatroid (ZMod 2) (f27NDecompSpaces i)
  | 0 => QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1
  | 1 => f27NFull

/-- Unfolded factors of `f27NDecompFactors`. -/
theorem f27NDecompFactors_def :
    f27NDecompFactors 0 = QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1 ∧
      f27NDecompFactors 1 = f27NFull :=
  ⟨rfl, rfl⟩

/-- Both summands in `f27NDecompFactors` are irreducible. -/
theorem f27NDecompFactors_isIrreducible : ∀ i : Fin 2, (f27NDecompFactors i).IsIrreducible
  | 0 => QMatroid.isIrreducible_of_finrank_eq_one (by rw [Module.finrank_fin_fun])
  | 1 => f27NFull_isIrreducible

/-- `f27_N` is linearly equivalent to the 2-fold `piDirectSum` of `f27NDecompFactors`. -/
theorem f27_N_isEquiv_piDirectSum :
    f27_N.IsEquiv (QMatroid.piDirectSum f27NDecompFactors) :=
  f27_N_isEquiv_free_directSum_full.trans (piDirectSum_finTwo_isEquiv f27NDecompFactors).symm

/-- Complete 2-summand irreducible decomposition of `f27_N`. -/
theorem f27_N_irreducible_decomp :
    (∀ i : Fin 2, (f27NDecompFactors i).IsIrreducible) ∧
      f27_N.IsEquiv (QMatroid.piDirectSum f27NDecompFactors) ∧
      f27_N.IsEquiv ((QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 1).directSum f27NFull) :=
  ⟨f27NDecompFactors_isIrreducible, f27_N_isEquiv_piDirectSum, f27_N_isEquiv_free_directSum_full⟩

/-- `f27_N` and `f27_M` are not linearly equivalent, since their irreducible direct-sum
decompositions have `2` and `3` summands respectively. -/
theorem f27_N_not_isEquiv_M : ¬ f27_N.IsEquiv f27_M := by
  intro hNM
  have hpi : (QMatroid.piDirectSum f27NDecompFactors).IsEquiv
      (QMatroid.piDirectSum f27MDecompFactors) :=
    f27_N_isEquiv_piDirectSum.symm.trans (hNM.trans f27_M_isEquiv_piDirectSum)
  have hcard := QMatroid.unique_isIrreducible_piDirectSum_card
    f27NDecompFactors_isIrreducible f27MDecompFactors_isIrreducible hpi
  omega

end F27Decompositions

end Papers.arxiv_2302_02260
