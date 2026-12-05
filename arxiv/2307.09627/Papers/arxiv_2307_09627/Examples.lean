module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maritza Sirvent, Tatyana Sorokina, Nelly
   Villamizar, Beihui Yuan, "Multivariate polynomial splines on generalized oranges",
   arXiv:2307.09627, https://arxiv.org/abs/2307.09627v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09627.BernsteinBezier
public import Papers.arxiv_2307_09627.HereditaryCofactors

/-!
# Figure 2 Example (`twoTriangleOrange`) and Theorem 5.2 Counterexample

Formalizes the univariate projected spline dimensions on `C = [-1, 0] ∪ [0, 1]`, the Figure 2
`(2, 1)`-orange example (`\label{twotriangles}`, `oranges.tex:618-634, 732-733`), and the
literal-text counterexample to Theorem 5.2 (`oranges.tex:745`) from Maritza Sirvent, Tatyana
Sorokina, Nelly Villamizar, and Beihui Yuan, *Multivariate polynomial splines on generalized
oranges* (`arXiv:2307.09627v1`), proved under standard Lean axioms:

1. **Univariate two-interval projected orange `C = [-1, 0] ∪ [0, 1]`**: exact spline dimension
   `dim S^r_j(C) = if j ≤ r then j + 1 else 2 * j + 1 - r` for all `r, j : ℕ`.
2. **Figure 2**: `twoTriangleOrange` equals its standard lifted orange
   `O' = C * τ`, satisfies `dim S^r_3(O') = ∑_{j=0}^3 dim S^r_j(C)`, `dim S^0_3(O') = 16`,
   `dim S^1_3(O') = 13`, and has `16` degree-`3` domain points.
3. **Theorem 5.2 literal-text counterexample (`oranges.tex:745`)**: on `twoTriangleOrange` at
   `r = 0, d = 1`, Eq. `\label{card}` equals `dim S^0_1(O') = 4`, refuting the literally printed
   left-hand side `dim S^0_j(C_j) ∈ {1, 3}` for every `j ≤ 1`.

## Main declarations

- `Papers.arxiv_2307_09627.finrank_projected_twoTriangleOrange_splineSpace`,
  `Papers.arxiv_2307_09627.finrank_twoTriangleOrange_splineSpace`,
  `Papers.arxiv_2307_09627.twoTriangleOrange_finrank_three`,
  `Papers.arxiv_2307_09627.twoTriangleOrange_finrank_zero_three`,
  `Papers.arxiv_2307_09627.twoTriangleOrange_finrank_one_three`: exact spline dimensions on
  `C = [-1, 0] ∪ [0, 1]` and Figure 2's `twoTriangleOrange`.
- `Papers.arxiv_2307_09627.twoTriangleOrange_liftedOrange_eq`,
  `Papers.arxiv_2307_09627.twoTriangleOrange_card_domainPoints_three`: standard lifted
  identification and degree-`3` domain-point count (`16`).
- `Papers.arxiv_2307_09627.twoTriangleOrange_thm52_literal_text_counterexample`: refutation of
  the literally printed left-hand side `dim S^r_j(C_j)` in Theorem 5.2.

## Source correspondence

- `\label{twotriangles}` (`arXiv:2307.09627v1`, Fig. 2, `oranges.tex:618-634, 732-733`) —
  `finrank_projected_twoTriangleOrange_splineSpace`, `finrank_twoTriangleOrange_splineSpace`,
  `twoTriangleOrange_finrank_three`, `twoTriangleOrange_finrank_zero_three`,
  `twoTriangleOrange_finrank_one_three`, `twoTriangleOrange_liftedOrange_eq`,
  `twoTriangleOrange_card_domainPoints_three`
- `\label{mds}`, `\label{card}` literal text (`oranges.tex:745`) —
  `twoTriangleOrange_thm52_literal_text_counterexample`

## Formalization Notes

In Theorem 5.2 (`arXiv:2307.09627v1`, `oranges.tex:745`), the second sentence prints
"the dimension of $S^r_j(\mathcal{C}_j)$ can be computed by adding the corresponding cardinalities"
for Eq. `\label{card}`; `twoTriangleOrange_thm52_literal_text_counterexample` proves that Eq.
`\label{card}` equals `dim S^0_1(O') = 4`, whereas `dim S^0_j(C_j) ∈ {1, 3}` for every `j ≤ 1`.
-/

public section

namespace Papers.arxiv_2307_09627

open Finset Set Geometry Geometry.SimplicialComplex SimplexSpline

section Figure2Examples

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private lemma e1_eq_coord_smul (y : E₁) : y = y 0 • WithLp.toLp 2 ![(1 : ℝ)] := by
  ext j; fin_cases j; simp

private lemma mul_coord_pow_mem_polyFunSubmodule {k m : ℕ} {q : E₁ → ℝ}
    (hq : q ∈ Module.polyFunSubmodule E₁ k) :
    (fun y : E₁ ↦ q y * (y 0) ^ m) ∈ Module.polyFunSubmodule E₁ (k + m) := by
  obtain ⟨Q, hQ, hqQ⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  rw [MvPolynomial.mem_restrictTotalDegree] at hQ
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨Q * (MvPolynomial.X 0) ^ m, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ?_, fun y ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hQ ?_)
    calc
      ((MvPolynomial.X (R := ℝ) (0 : Fin 1)) ^ m).totalDegree
          ≤ m * (MvPolynomial.X (R := ℝ) (0 : Fin 1)).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
      _ = m := by rw [MvPolynomial.totalDegree_X, mul_one]
  · simp [hqQ y]

private lemma eq_zero_of_mul_coord_pow_eq_zero {k s : ℕ} {c : E₁ → ℝ}
    (hc : c ∈ Module.polyFunSubmodule E₁ k) (hzero : ∀ y : E₁, c y * (y 0) ^ s = 0) :
    c = 0 := by
  let U : Set E₁ := {y : E₁ | y 0 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (EuclideanSpace.proj 0).continuous
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 ![1], by simp [U]⟩
  exact Module.eq_zero_of_mem_polyFunSubmodule_of_eqOn_open hU_open hU_ne hc fun y hy ↦
    mul_right_cancel₀ (pow_ne_zero s hy) ((hzero y).trans (zero_mul _).symm)

private lemma affineMap_factor_e1 (ℓ : E₁ →ᵃ[ℝ] ℝ) (h0 : ℓ 0 = 0) :
    ∀ y : E₁, ℓ y = ℓ.linear (WithLp.toLp 2 ![1]) * y 0 := fun y ↦ by
  have hdiff := ℓ.map_vadd 0 y
  simp only [vadd_eq_add, add_zero, h0] at hdiff
  conv_lhs => rw [hdiff, e1_eq_coord_smul y, map_smul, smul_eq_mul, mul_comm]

private lemma facets_eq_of_two {α : Type*} {s : Set α} {a b : α} (hs : s = {a, b}) (x : s) :
    x.1 = a ∨ x.1 = b := by
  have hx : x.1 ∈ ({a, b} : Set α) := hs ▸ x.2
  simpa using hx

private lemma eq_of_facets_eq_of_isPure {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Δ₁ Δ₂ : SimplicialComplex ℝ E} {k₁ k₂ : ℕ}
    (hp₁ : Δ₁.toPreAbstractSimplicialComplex.IsPure k₁)
    (hp₂ : Δ₂.toPreAbstractSimplicialComplex.IsPure k₂)
    (hfac : Δ₁.facets = Δ₂.facets) : Δ₁ = Δ₂ := by
  ext s
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨σ, hσ, hsσ⟩ := Δ₁.exists_facet_superset hp₁ hs
    rw [hfac] at hσ
    exact Δ₂.down_closed (Δ₂.facets_subset hσ) hsσ (Δ₁.nonempty_of_mem_faces hs)
  · obtain ⟨σ, hσ, hsσ⟩ := Δ₂.exists_facet_superset hp₂ hs
    rw [← hfac] at hσ
    exact Δ₁.down_closed (Δ₁.facets_subset hσ) hsσ (Δ₂.nonempty_of_mem_faces hs)

private lemma twoTriangleOrange_projected_finrank_aux (r j : ℕ) :
    Module.finrank ℝ (isMedialAligned_twoTriangleOrange.projectedOrange.splineSpace r j) =
      if j ≤ r then j + 1 else 2 * j + 1 - r := by
  let C := isMedialAligned_twoTriangleOrange.projectedOrange
  let e0 : E₁ := 0
  let ePos : E₁ := WithLp.toLp 2 ![1]
  let eNeg : E₁ := WithLp.toLp 2 ![-1]
  have hC_facets : C.facets = {{e0, ePos}, {e0, eNeg}} := facets_projectedOrange_twoTriangleOrange
  have hC_fin := isMedialAligned_twoTriangleOrange.isOrange_projectedOrange.faces_finite
  have hC_pure := isMedialAligned_twoTriangleOrange.isPure_projectedOrange
  have hC_hered : C.IsHereditary 1 :=
    isMedialAligned_twoTriangleOrange.isHereditary_iff_projectedOrange.mp
      isHereditary_twoTriangleOrange
  have hdim_1 : Module.finrank ℝ E₁ = 1 := finrank_euclideanSpace_fin
  have hmemP : ({e0, ePos} : Finset E₁) ∈ C.facets := by rw [hC_facets]; exact Set.mem_insert _ _
  have hmemN : ({e0, eNeg} : Finset E₁) ∈ C.facets := by
    rw [hC_facets]; exact Set.mem_insert_of_mem _ rfl
  let ωP : C.facets := ⟨{e0, ePos}, hmemP⟩
  let ωN : C.facets := ⟨{e0, eNeg}, hmemN⟩
  have hPos_ne_0 : ePos ≠ e0 := fun h ↦ by
    have := congrArg (fun v : E₁ ↦ v 0) h; simp [ePos, e0] at this
  have hNeg_ne_0 : eNeg ≠ e0 := fun h ↦ by
    have := congrArg (fun v : E₁ ↦ v 0) h; simp [eNeg, e0] at this
  have hPos_ne_Neg : ePos ≠ eNeg := fun h ↦ by
    have := congrArg (fun v : E₁ ↦ v 0) h; simp [ePos, eNeg] at this; norm_num at this
  have hωP_ne_ωN : ωP ≠ ωN := fun h ↦ by
    have hmem : ePos ∈ ωP.1 := by simp [ωP]
    rw [h] at hmem; simp only [ωN, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    exacts [hPos_ne_0 h1, hPos_ne_Neg h1]
  have hfacets_cases : ∀ σ : C.facets, σ = ωP ∨ σ = ωN := fun σ ↦ by
    rcases facets_eq_of_two hC_facets σ with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  have hinter_eq : (ωP.1 : Set E₁) ∩ (ωN.1 : Set E₁) = {e0} := by
    ext y; simp only [ωP, ωN, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hL, hR⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
    rcases hL with rfl | rfl
    · rfl
    · rcases hR with h | h
      · exact absurd h hPos_ne_0
      · exact absurd h hPos_ne_Neg
  have hridge_PN : ((ωP.1 : Set E₁) ∩ (ωN.1 : Set E₁)).ncard = 1 := by
    rw [hinter_eq, Set.ncard_singleton]
  have hself_ncard : ∀ σ : C.facets, ((σ.1 : Set E₁) ∩ (σ.1 : Set E₁)).ncard = 2 := fun σ ↦ by
    rw [Set.inter_self, Set.ncard_coe_finset]
    exact C.card_of_mem_facets hC_pure σ.2
  let ℓ₀ : E₁ →ᵃ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap.toAffineMap
  have hℓ₀_ne : ℓ₀.linear ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h ePos; simp [ℓ₀, ePos] at this
  have hℓ₀_0 : ∀ v ∈ (ωP.1 : Set E₁) ∩ (ωN.1 : Set E₁), ℓ₀ v = 0 := fun v hv ↦ by
    rw [hinter_eq, Set.mem_singleton_iff] at hv; subst hv; simp [ℓ₀, e0]
  have hℓ_nonzero : ∀ ℓ : E₁ →ᵃ[ℝ] ℝ, ℓ.linear ≠ 0 → ℓ.linear ePos ≠ 0 := fun ℓ hne h0 ↦
    hne (LinearMap.ext fun y ↦ by rw [e1_eq_coord_smul y, map_smul, h0, smul_zero]; rfl)
  by_cases hjr : j ≤ r
  · simp only [hjr, ↓reduceIte]
    let toP : C.splineSpace r j →ₗ[ℝ] Module.polyFunSubmodule E₁ j :=
      { toFun := fun f ↦ C.facetPoly hC_pure hdim_1 f ωP
        map_add' := fun f g ↦ C.facetPoly_add hC_pure hdim_1 f g ωP
        map_smul' := fun a f ↦ C.facetPoly_smul hC_pure hdim_1 a f ωP }
    have htoP_bij : Function.Bijective toP := by
      refine ⟨fun f₁ f₂ h12 ↦ ?_, fun p ↦ ?_⟩
      · suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
        have hp_zero : C.facetPoly hC_pure hdim_1 (f₁ - f₂) ωP = 0 := by
          change toP (f₁ - f₂) = 0; rw [map_sub, h12, sub_self]
        obtain ⟨c, ⟨_, hc_z, hc_eq⟩, _⟩ := C.exists_ridge_cofactor_of_mem_splineSpace
          hC_pure hdim_1 le_rfl (f₁ - f₂) ωP.2 ωN.2 hridge_PN hℓ₀_ne hℓ₀_0
        have hPN : C.facetPoly hC_pure hdim_1 (f₁ - f₂) ωN = 0 := Subtype.ext <| funext fun y ↦ by
          have := hc_eq y
          rw [Subtype.coe_eta, Subtype.coe_eta, hp_zero, hc_z hjr] at this
          simp only [ZeroMemClass.coe_zero, Pi.zero_apply, zero_mul, zero_sub, neg_eq_zero] at this
          exact this
        apply C.facetPolyLM_injective hC_pure hdim_1 r j; rw [map_zero]; ext σ : 1
        rcases hfacets_cases σ with rfl | rfl
        exacts [by simpa [C.facetPolyLM_apply] using hp_zero,
          by simpa [C.facetPolyLM_apply] using hPN]
      · have hp_mem : (fun _ : C.facets ↦ p) ∈
            LinearMap.range (C.facetPolyLM hC_pure hdim_1 r j) := by
          rw [C.mem_range_facetPolyLM_iff_ridge_cofactor hC_fin hC_pure hdim_1 hC_hered r j]
          intro σ σ' _ _ _ _
          exact ⟨0, Submodule.zero_mem _, fun _ ↦ rfl, fun x ↦ by simp⟩
        obtain ⟨f, hf⟩ := hp_mem
        refine ⟨f, ?_⟩
        change C.facetPoly hC_pure hdim_1 f ωP = p
        simpa [C.facetPolyLM_apply] using congrFun hf ωP
    have heq := (LinearEquiv.ofBijective toP htoP_bij).finrank_eq
    rw [heq, Module.finrank_polyFunSubmodule, hdim_1, Nat.add_comm 1 j, Nat.choose_succ_self_right]
  · simp only [hjr, ↓reduceIte]
    have hrj : r + 1 ≤ j := by omega
    have hpow_mem : ∀ c : Module.polyFunSubmodule E₁ (j - (r + 1)),
        (fun y : E₁ ↦ c.1 y * (y 0) ^ (r + 1)) ∈ Module.polyFunSubmodule E₁ j := fun c ↦ by
      have hm := mul_coord_pow_mem_polyFunSubmodule (m := r + 1) c.2
      rwa [Nat.sub_add_cancel hrj] at hm
    let pairToSpline :
        Module.polyFunSubmodule E₁ j × Module.polyFunSubmodule E₁ (j - (r + 1)) →ₗ[ℝ]
          (C.facets → Module.polyFunSubmodule E₁ j) :=
      { toFun := fun pc σ ↦ if σ = ωP then pc.1 else
          ⟨fun y ↦ pc.1.1 y - pc.2.1 y * (y 0) ^ (r + 1),
            Submodule.sub_mem _ pc.1.2 (hpow_mem pc.2)⟩
        map_add' := fun pc₁ pc₂ ↦ funext fun σ ↦ by
          dsimp only [Pi.add_apply]
          by_cases hσ : σ = ωP
          · simp only [hσ, ↓reduceIte, Prod.fst_add]
          · simp only [hσ, ↓reduceIte]
            apply Subtype.ext; funext y
            simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
        map_smul' := fun a pc ↦ funext fun σ ↦ by
          dsimp only [Pi.smul_apply, RingHom.id_apply]
          by_cases hσ : σ = ωP
          · simp only [hσ, ↓reduceIte, Prod.smul_fst]
          · simp only [hσ, ↓reduceIte]
            apply Subtype.ext; funext y
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Prod.smul_fst,
              Prod.smul_snd]; ring }
    have hinj_pair : Function.Injective pairToSpline := by
      rw [injective_iff_map_eq_zero]; rintro ⟨p, c⟩ hpc
      have hp0 : p = 0 := by
        simpa [pairToSpline] using congrFun hpc ωP
      have hc0_fn : ∀ y : E₁, c.1 y * (y 0) ^ (r + 1) = 0 := fun y ↦ by
        have hN := congrFun hpc ωN
        simp only [pairToSpline, LinearMap.coe_mk, AddHom.coe_mk, hωP_ne_ωN.symm, ↓reduceIte,
          Pi.zero_apply] at hN
        have hval := congrFun (congrArg Subtype.val hN) y
        rw [hp0] at hval; simpa using hval
      have hc0 : c = 0 := Subtype.ext (eq_zero_of_mul_coord_pow_eq_zero c.2 hc0_fn)
      exact Prod.ext hp0 hc0
    have hrange_pair : ∀ pc, pairToSpline pc ∈
        LinearMap.range (C.facetPolyLM hC_pure hdim_1 r j) := fun ⟨p, c⟩ ↦ by
      rw [C.mem_range_facetPolyLM_iff_ridge_cofactor hC_fin hC_pure hdim_1 hC_hered r j]
      intro σ σ' hridge ℓ hℓne hℓ0
      have hne_σσ' : σ ≠ σ' := fun heq ↦ by
        subst heq; exact absurd hridge (by rw [hself_ncard]; omega)
      have he0_mem : e0 ∈ (σ.1 : Set E₁) ∩ (σ'.1 : Set E₁) := by
        rcases hfacets_cases σ with rfl | rfl <;> rcases hfacets_cases σ' with rfl | rfl
        · exact absurd rfl hne_σσ'
        · exact hinter_eq ▸ rfl
        · rw [Set.inter_comm]; exact hinter_eq ▸ rfl
        · exact absurd rfl hne_σσ'
      have hℓ_e0 : ℓ e0 = 0 := hℓ0 e0 he0_mem
      have ha_ne : ℓ.linear ePos ≠ 0 := hℓ_nonzero ℓ hℓne
      have hℓ_fac : ∀ y : E₁, ℓ y = ℓ.linear ePos * y 0 :=
        affineMap_factor_e1 ℓ (by simpa [e0] using hℓ_e0)
      rcases hfacets_cases σ with rfl | rfl <;> rcases hfacets_cases σ' with rfl | rfl
      · exact absurd rfl hne_σσ'
      · refine ⟨fun y ↦ ((ℓ.linear ePos) ^ (r + 1))⁻¹ * c.1 y,
          Submodule.smul_mem _ _ c.2, fun hle ↦ absurd hle hjr, fun x ↦ ?_⟩
        simp only [pairToSpline, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hωP_ne_ωN.symm,
          hℓ_fac x, mul_pow]
        field_simp [pow_ne_zero (r + 1) ha_ne]; ring
      · refine ⟨fun y ↦ -(((ℓ.linear ePos) ^ (r + 1))⁻¹ * c.1 y),
          Submodule.neg_mem _ (Submodule.smul_mem _ _ c.2), fun hle ↦ absurd hle hjr, fun x ↦ ?_⟩
        simp only [pairToSpline, LinearMap.coe_mk, AddHom.coe_mk, hωP_ne_ωN.symm, ↓reduceIte,
          hℓ_fac x, mul_pow]
        field_simp [pow_ne_zero (r + 1) ha_ne]; ring
      · exact absurd rfl hne_σσ'
    let toSpline : Module.polyFunSubmodule E₁ j × Module.polyFunSubmodule E₁ (j - (r + 1)) →ₗ[ℝ]
        C.splineSpace r j :=
      { toFun := fun pc ↦ (hrange_pair pc).choose
        map_add' := fun pc₁ pc₂ ↦ C.facetPolyLM_injective hC_pure hdim_1 r j <|
          ((hrange_pair (pc₁ + pc₂)).choose_spec).trans
            ((pairToSpline.map_add pc₁ pc₂).trans
              ((congrArg₂ (· + ·) (hrange_pair pc₁).choose_spec.symm
                (hrange_pair pc₂).choose_spec.symm).trans
                (map_add (C.facetPolyLM hC_pure hdim_1 r j) _ _).symm))
        map_smul' := fun a pc ↦ C.facetPolyLM_injective hC_pure hdim_1 r j <|
          ((hrange_pair (a • pc)).choose_spec).trans
            ((pairToSpline.map_smul a pc).trans
              ((congrArg (a • ·) (hrange_pair pc).choose_spec.symm).trans
                (map_smul (C.facetPolyLM hC_pure hdim_1 r j) a _).symm)) }
    have htoSpline_bij : Function.Bijective toSpline := by
      refine ⟨fun pc₁ pc₂ h12 ↦ hinj_pair ?_, fun f ↦ ?_⟩
      · have hfc := congrArg (C.facetPolyLM hC_pure hdim_1 r j) h12
        simpa [toSpline, (hrange_pair pc₁).choose_spec, (hrange_pair pc₂).choose_spec] using hfc
      · obtain ⟨c, ⟨hc_mem, _, hc_eq⟩, _⟩ := C.exists_ridge_cofactor_of_mem_splineSpace
          hC_pure hdim_1 le_rfl f ωP.2 ωN.2 hridge_PN hℓ₀_ne hℓ₀_0
        refine ⟨(C.facetPoly hC_pure hdim_1 f ωP, ⟨c, hc_mem⟩),
          C.facetPolyLM_injective hC_pure hdim_1 r j ?_⟩
        rw [show C.facetPolyLM hC_pure hdim_1 r j (toSpline _) = pairToSpline _ from
          (hrange_pair _).choose_spec]
        ext σ : 1
        rcases hfacets_cases σ with rfl | rfl
        · simp [pairToSpline, C.facetPolyLM_apply]
        · apply Subtype.ext; funext y
          have hℓy : ℓ₀ y = y 0 := rfl
          have hy := hc_eq y
          rw [Subtype.coe_eta, Subtype.coe_eta, hℓy] at hy
          simp only [pairToSpline, LinearMap.coe_mk, AddHom.coe_mk, hωP_ne_ωN.symm, ↓reduceIte,
            C.facetPolyLM_apply]
          linarith
    have heq := (LinearEquiv.ofBijective toSpline htoSpline_bij).finrank_eq
    rw [← heq, Module.finrank_prod, Module.finrank_polyFunSubmodule,
      Module.finrank_polyFunSubmodule, hdim_1, Nat.add_comm 1 j, Nat.add_comm 1 (j - (r + 1)),
      Nat.choose_succ_self_right, Nat.choose_succ_self_right]
    omega

/-- Exact dimension formula for the projected univariate two-interval `(1, 1)`-orange
`C = [-1, 0] ∪ [0, 1]` of `twoTriangleOrange` across all smoothness orders `r` and degrees `j`. -/
theorem finrank_projected_twoTriangleOrange_splineSpace (r j : ℕ) :
    Module.finrank ℝ (isMedialAligned_twoTriangleOrange.projectedOrange.splineSpace r j) =
      if j ≤ r then j + 1 else 2 * j + 1 - r :=
  twoTriangleOrange_projected_finrank_aux r j

/-- Exact spline dimension formula on Figure 2's `(2, 1)`-orange `twoTriangleOrange`. -/
theorem finrank_twoTriangleOrange_splineSpace (r d : ℕ) :
    Module.finrank ℝ (twoTriangleOrange.splineSpace r d) =
      ∑ j ∈ Finset.range (d + 1), (if j ≤ r then j + 1 else 2 * j + 1 - r) := by
  rw [isMedialAligned_twoTriangleOrange.finrank_splineSpace_eq_sum_choose (by omega) r d]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [finrank_projected_twoTriangleOrange_splineSpace]

/-- **Figure 2 (`\label{twotriangles}`, `oranges.tex:732-733`)**: degree-`3` spline dimension on
`twoTriangleOrange`: `dim S^r_3(O') = ∑_{j=0}^3 dim S^r_j(C)`. -/
theorem twoTriangleOrange_finrank_three (r : ℕ) :
    Module.finrank ℝ (twoTriangleOrange.splineSpace r 3) =
      ∑ j ∈ Finset.range 4,
        Module.finrank ℝ (isMedialAligned_twoTriangleOrange.projectedOrange.splineSpace r j) := by
  rw [isMedialAligned_twoTriangleOrange.finrank_splineSpace_eq_sum_choose (by omega) r 3]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hbin : (3 + 2 - 1 - j - 1).choose (2 - 1 - 1) = 1 := by simp
  rw [hbin, one_mul]

/-- On Figure 2's `twoTriangleOrange`, `dim S^0_3(O) = 16` (`1 + 3 + 5 + 7`). -/
theorem twoTriangleOrange_finrank_zero_three :
    Module.finrank ℝ (twoTriangleOrange.splineSpace 0 3) = 16 := by
  rw [finrank_twoTriangleOrange_splineSpace]; decide

/-- On Figure 2's `twoTriangleOrange`, `dim S^1_3(O) = 13` (`1 + 2 + 4 + 6`, Fig. 2 `S_3^1`). -/
theorem twoTriangleOrange_finrank_one_three :
    Module.finrank ℝ (twoTriangleOrange.splineSpace 1 3) = 13 := by
  rw [finrank_twoTriangleOrange_splineSpace]; decide

private lemma embedProj_e12 (c : ℝ) :
    embedProj (by decide : 1 ≤ 2) (WithLp.toLp 2 ![c]) = WithLp.toLp 2 ![c, 0] := by
  rw [embedProj_apply, orangeSplitEquiv_symm_def]; ext j; fin_cases j <;> simp

/-- Figure 2's `twoTriangleOrange` equals its own standard lifted orange `O' = C * τ`. -/
theorem twoTriangleOrange_liftedOrange_eq :
    isMedialAligned_twoTriangleOrange.liftedOrange zero_mem_medialSimplex_twoTriangleOrange =
      twoTriangleOrange := by
  classical
  have hc0 : embedProj isOrange_twoTriangleOrange.le (0 : E₁) = 0 := map_zero _
  have hc1 := embedProj_e12 1
  have hcm1 := embedProj_e12 (-1)
  have hz2 : WithLp.toLp 2 ![(0 : ℝ), 0] = 0 := PiLp.ext fun j ↦ by fin_cases j <;> simp
  have hfacets :
      (isMedialAligned_twoTriangleOrange.liftedOrange
        zero_mem_medialSimplex_twoTriangleOrange).facets = twoTriangleOrange.facets := by
    ext σ
    rw [isMedialAligned_twoTriangleOrange.mem_liftedOrange_facets_iff
      zero_mem_medialSimplex_twoTriangleOrange,
      facets_projectedOrange_twoTriangleOrange, facets_twoTriangleOrange,
      medialSimplex_twoTriangleOrange]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ω, rfl | rfl, rfl⟩
      · left; ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.image_insert, Finset.image_singleton, hc0, hc1, hz2]; tauto
      · right; ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.image_insert, Finset.image_singleton, hc0, hcm1, hz2]; tauto
    · rintro (rfl | rfl)
      · refine ⟨{0, WithLp.toLp 2 ![1]}, Or.inl rfl, ?_⟩
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.image_insert, Finset.image_singleton, hc0, hc1, hz2]; tauto
      · refine ⟨{0, WithLp.toLp 2 ![-1]}, Or.inr rfl, ?_⟩
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.image_insert, Finset.image_singleton, hc0, hcm1, hz2]; tauto
  exact eq_of_facets_eq_of_isPure
    (isMedialAligned_twoTriangleOrange.isPure_liftedOrange zero_mem_medialSimplex_twoTriangleOrange)
    isOrange_twoTriangleOrange.isPure hfacets

/-- Figure 2 has exactly `16` degree-`3` domain points across the four layers `j = 0, 1, 2, 3`. -/
theorem twoTriangleOrange_card_domainPoints_three :
    (twoTriangleOrange.domainPoints isOrange_twoTriangleOrange.faces_finite 3).card = 16 := by
  rw [← twoTriangleOrange.finrank_splineSpace_zero_eq_card_domainPoints
    isOrange_twoTriangleOrange.faces_finite isOrange_twoTriangleOrange.isPure
    finrank_euclideanSpace_fin (by decide : 0 < 3),
    twoTriangleOrange_finrank_zero_three]

/-- **Theorem 5.2 literal-text counterexample** (`arXiv:2307.09627v1`, `oranges.tex:745`):
for `twoTriangleOrange` (`k = 2, i = 1`) at smoothness `r = 0` and degree `d = 1`, Theorem 5.2
provides layer minimal determining sets `M j` for `S^0_j(C_j)` (`0 ≤ j ≤ 1`) whose weighted
sum in Eq. `\label{card}` equals `dim S^0_1(O') = 4`, whereas the literally printed left-hand side
`dim S^0_j(C_j)` equals `1` (`j = 0`) or `3` (`j = 1`) and never equals `4`. -/
theorem twoTriangleOrange_thm52_literal_text_counterexample :
    ∃ (Sτ : Affine.Simplex ℝ E₁ 1) (M : ℕ → Finset E₁),
      (∀ j ≤ 1, (isMedialAligned_twoTriangleOrange.scaledProjectedOrange
          (by decide : 0 < 1) j).IsMinimalDeterminingSet
        (isMedialAligned_twoTriangleOrange.faces_finite_scaledProjectedOrange
          (by decide : 0 < 1) j) 0 j (M j)) ∧
      Module.finrank ℝ ((isMedialAligned_twoTriangleOrange.liftedOrange
        zero_mem_medialSimplex_twoTriangleOrange).splineSpace 0 1) =
          ∑ j ∈ Finset.range 2, (1 + 2 - j - 1 - 1).choose (2 - 1 - 1) * (M j).card ∧
      ∀ j ≤ 1, Module.finrank ℝ ((isMedialAligned_twoTriangleOrange.scaledProjectedOrange
          (by decide : 0 < 1) j).splineSpace 0 j) ≠
        ∑ m ∈ Finset.range 2, (1 + 2 - m - 1 - 1).choose (2 - 1 - 1) * (M m).card := by
  have hd : (0 : ℕ) < 1 := by decide
  obtain ⟨Sτ, M, hM, -⟩ := isMedialAligned_twoTriangleOrange.exists_lifted_isMinimalDeterminingSet
    zero_mem_medialSimplex_twoTriangleOrange 0 hd
  have hsum4 : ∑ m ∈ Finset.range 2, (1 + 2 - m - 1 - 1).choose (2 - 1 - 1) * (M m).card = 4 := by
    have h0 : (M 0).card = 1 := by
      rw [(hM 0 (by omega)).card_eq_finrank,
        isMedialAligned_twoTriangleOrange.finrank_splineSpace_scaledProjectedOrange hd 0 0,
        finrank_projected_twoTriangleOrange_splineSpace]
      decide
    have h1 : (M 1).card = 3 := by
      rw [(hM 1 (by omega)).card_eq_finrank,
        isMedialAligned_twoTriangleOrange.finrank_splineSpace_scaledProjectedOrange hd 0 1,
        finrank_projected_twoTriangleOrange_splineSpace]
      decide
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, h1]
  refine ⟨Sτ, M, hM, ?_, fun j hj ↦ ?_⟩
  · have hSτ0 := (isMedialAligned_twoTriangleOrange.exists_medialSimplex_simplex
      zero_mem_medialSimplex_twoTriangleOrange).choose_spec
    obtain ⟨h1, _⟩ := isMedialAligned_twoTriangleOrange.finrank_splineSpace_eq_card_liftedMDS_choose
      (by omega : 1 < 2) zero_mem_medialSimplex_twoTriangleOrange
      (isMedialAligned_twoTriangleOrange.exists_medialSimplex_simplex
        zero_mem_medialSimplex_twoTriangleOrange).choose hSτ0.1 hSτ0.2 hd hM
    rw [hsum4] at h1 ⊢
    have hlhs : Module.finrank ℝ ((isMedialAligned_twoTriangleOrange.liftedOrange
        zero_mem_medialSimplex_twoTriangleOrange).splineSpace 0 1) = 4 := by
      rw [twoTriangleOrange_liftedOrange_eq, finrank_twoTriangleOrange_splineSpace]; decide
    exact hlhs
  · rw [hsum4, isMedialAligned_twoTriangleOrange.finrank_splineSpace_scaledProjectedOrange hd 0 j,
      finrank_projected_twoTriangleOrange_splineSpace]
    interval_cases j <;> decide

end Figure2Examples

end Papers.arxiv_2307_09627
