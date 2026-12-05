module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangliang Kong, "Locally Repairable
   Convertible Codes With Optimal Access Costs", arXiv:2308.06802,
   https://arxiv.org/abs/2308.06802, DOI: https://doi.org/10.1109/tit.2024.3435346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06802.LRCConversionMatrix

/-!
# Existence of LRC Conversion Matrices and Concrete `ZMod 19` Instantiation

This module proves the algebraic existence criterion and multi-block family corollary for locally
repairable convertible code (LRCC) conversion matrices over arbitrary fields, together with the
concrete `4 × 4` conversion matrix over `ZMod 19` for `g(X) = X ^ 3`, under standard Lean axioms:

* Explicit bivariate evaluation conversion matrix `lrcConversionMatrixOfEval` built as
  `A_eval * diag(θ) * B_eval⁻¹` on punctured `(r + 1)`-blocks.
* Sufficient Vandermonde alignment criterion `isLRCConversionMatrix_lrcConversionMatrixOfEval` and
  `exists_lrcConversionMatrix` across all `l ≤ k`, using blockwise Lagrange interpolation for the
  `(r + 1)`-st block coordinates and bivariate annihilator duality together with block
  Vandermonde–Euler–Jacobi vanishing for the `l * r` parity coordinates.
* Multi-block conversion-matrix family corollary `exists_lrcConversionMatrix_family` across `ζ`
  information block families and `l ≤ k` parity blocks.
* Concrete `ZMod 19` instantiation (`k = 2`, `r = 2`, `l = 1`, `g(X) = X ^ 3`): evaluation tuples
  `lrcExampleA`, `lrcExampleB`, `lrcExampleC`, basis index equivalence `lrcExampleIndexEquiv`,
  explicit matrix `lrcExampleMatrix4` / `lrcExampleMatrix`, nodal ratio `[5, 15]`, parity
  evaluation identities, and polynomial transformation formulas.

## Main declarations

* `Papers.arxiv_2308_06802.lrcConversionMatrixOfEval`,
  `Papers.arxiv_2308_06802.isLRCConversionMatrix_lrcConversionMatrixOfEval`,
  `Papers.arxiv_2308_06802.exists_lrcConversionMatrix`,
  `Papers.arxiv_2308_06802.exists_lrcConversionMatrix_family`: explicit LRC conversion matrix,
  Vandermonde existence theorem, and multi-block family corollary.
* `Papers.arxiv_2308_06802.lrcExampleA`, `Papers.arxiv_2308_06802.lrcExampleB`,
  `Papers.arxiv_2308_06802.lrcExampleC`, `Papers.arxiv_2308_06802.lrcExampleIndexEquiv`,
  `Papers.arxiv_2308_06802.lrcExampleMatrix4`, `Papers.arxiv_2308_06802.lrcExampleMatrix`:
  concrete `ZMod 19` evaluation blocks and `4 × 4` conversion matrix.
* `Papers.arxiv_2308_06802.lrcNodalRatio_lrcExample`,
  `Papers.arxiv_2308_06802.lrcExampleMatrix_eq_lrcConversionMatrixOfEval`,
  `Papers.arxiv_2308_06802.lrcExampleMatrix_mulVec_parity`,
  `Papers.arxiv_2308_06802.isLRCConversionMatrix_lrcExample`,
  `Papers.arxiv_2308_06802.eval_lrcPolyTransform_lrcExample`: nodal ratios, matrix factorization,
  explicit parity combinations, and polynomial evaluation identities over `ZMod 19`.

## Source correspondence

* Xiangliang Kong, *Locally repairable convertible codes with optimal access costs*,
  `arXiv:2308.06802` (`main.tex`):
  `\label{ex2}`, `\label{coro3-1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06802

open Polynomial TauCeti InformationTheory
open scoped Matrix

/-! ### Explicit LRC conversion matrix and Vandermonde existence criterion -/

section LRCConversionMatrixExistence

variable {F : Type*} [Field F] [DecidableEq F]

/-- Explicit `(Fin r × Fin k) × (Fin r × Fin k)` conversion matrix
`A_eval * Matrix.diagonal (fun q ↦ lrcNodalRatio g a b c q.2) * B_eval⁻¹` constructed from the
first `r` evaluation points of each `(r + 1)`-block in `a` and `b` and the block nodal ratios
relative to `c`. -/
noncomputable def lrcConversionMatrixOfEval {k l r : ℕ} (g : F[X])
    (a b : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) :
    Matrix (Fin r × Fin k) (Fin r × Fin k) F :=
  goodPolyEvalMatrix g k r (fun i j ↦ a i j.castSucc) *
    Matrix.diagonal (fun q : Fin r × Fin k ↦ lrcNodalRatio g a b c q.2) *
    (goodPolyEvalMatrix g k r (fun i j ↦ b i j.castSucc))⁻¹

/-- Explicit matrix product formula for `lrcConversionMatrixOfEval`. -/
theorem lrcConversionMatrixOfEval_def {k l r : ℕ} (g : F[X])
    (a b : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) :
    lrcConversionMatrixOfEval g a b c =
      goodPolyEvalMatrix g k r (fun i j ↦ a i j.castSucc) *
        Matrix.diagonal (fun q : Fin r × Fin k ↦ lrcNodalRatio g a b c q.2) *
        (goodPolyEvalMatrix g k r (fun i j ↦ b i j.castSucc))⁻¹ := (rfl)

private noncomputable def lagrangeWeightVec {r : ℕ} (v : Fin r → F) (x : F) : Fin r → F :=
  fun j ↦ (annihilatorPoly ((Finset.univ.image v).erase (v j))).eval x /
    (annihilatorPoly ((Finset.univ.image v).erase (v j))).eval (v j)

private lemma mdsVandermondeGen_mulVec_lagrangeWeightVec {r : ℕ} {v : Fin r → F}
    (hv : Function.Injective v) (x : F) :
    mdsVandermondeGen v r *ᵥ lagrangeWeightVec v x = mdsPowerVec r x := by
  ext s
  simp only [Matrix.mulVec, dotProduct, mdsVandermondeGen_apply, mdsPowerVec_apply,
    lagrangeWeightVec]
  have hdeg : (Polynomial.X ^ (s : ℕ) : F[X]).degree < ↑(Finset.univ : Finset (Fin r)).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]; exact Nat.cast_lt.mpr s.isLt
  have hinterp := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hv.injOn hdeg)
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hinterp
  rw [hinterp]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [eval_lagrangeBasis_eq_div_eval_annihilatorPoly hv.injOn hj x]

omit [DecidableEq F] in
private lemma goodPolyEvalMatrix_mulVec_single (g : F[X]) (k r : ℕ) (a : Fin k → Fin r → F)
    (i : Fin k) (j : Fin r) :
    goodPolyEvalMatrix g k r a *ᵥ Pi.single (j, i) 1 = goodPolyEvalVec g k r (a i j) := by
  ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma lrcConversionMatrixOfEval_mulVec_castSucc {k l r : ℕ} {g : F[X]}
    {a b : Fin k → Fin (r + 1) → F} (c : Fin l → Fin (r + 1) → F)
    (hbT : ∀ i, Function.Injective (fun j : Fin r ↦ b i j.castSucc))
    (hg₂ : Function.Injective (lrcBlockVal g b))
    (hgbT : ∀ (i : Fin k) (j : Fin r), g.eval (b i j.castSucc) = lrcBlockVal g b i)
    (i : Fin k) (j : Fin r) :
    lrcConversionMatrixOfEval g a b c *ᵥ goodPolyEvalVec g k r (b i j.castSucc) =
      lrcNodalRatio g a b c i • goodPolyEvalVec g k r (a i j.castSucc) := by
  let aT : Fin k → Fin r → F := fun i' j' ↦ a i' j'.castSucc
  let bT : Fin k → Fin r → F := fun i' j' ↦ b i' j'.castSucc
  have hdetB := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_goodPolyEvalMatrix hbT hg₂ hgbT)
  change (goodPolyEvalMatrix g k r aT *
      Matrix.diagonal (fun q : Fin r × Fin k ↦ lrcNodalRatio g a b c q.2) *
      (goodPolyEvalMatrix g k r bT)⁻¹) *ᵥ goodPolyEvalVec g k r (bT i j) =
    lrcNodalRatio g a b c i • goodPolyEvalVec g k r (aT i j)
  rw [← goodPolyEvalMatrix_mulVec_single g k r bT i j,
    ← goodPolyEvalMatrix_mulVec_single g k r aT i j, Matrix.mulVec_mulVec,
    Matrix.mul_assoc _ _ (goodPolyEvalMatrix g k r bT), Matrix.nonsing_inv_mul _ hdetB,
    Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hdiag :
      Matrix.diagonal (fun q : Fin r × Fin k ↦ lrcNodalRatio g a b c q.2) *ᵥ
        Pi.single (j, i) (1 : F) = lrcNodalRatio g a b c i • Pi.single (j, i) 1 := by
    ext q; by_cases hq : q = (j, i)
    · subst hq; simp
    · simp [Pi.single_eq_of_ne hq]
  rw [hdiag, Matrix.mulVec_smul]

private def lrcCombinedBlocks {k l r : ℕ}
    (a b : Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) :
    (Fin k ⊕ Fin k) ⊕ Fin l → Fin (r + 1) → F
  | Sum.inl (Sum.inl i) => a i
  | Sum.inl (Sum.inr i) => b i
  | Sum.inr s => c s

private lemma injective_and_disjoint_lrcBlockVal {k l r : ℕ} {g : F[X]} (hg : g.natDegree = r + 1)
    {a b : Fin k → Fin (r + 1) → F} {c : Fin l → Fin (r + 1) → F}
    (ha : ∀ i, Function.Injective (a i)) (hb : ∀ i, Function.Injective (b i))
    (hc : ∀ s, Function.Injective (c s))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hB : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hC : Pairwise fun s₁ s₂ ↦ Disjoint (Finset.univ.image (c s₁)) (Finset.univ.image (c s₂)))
    (hAB : ∀ i₁ i₂, Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ i s, Disjoint (Finset.univ.image (a i)) (Finset.univ.image (c s)))
    (hBC : ∀ i s, Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c s)))
    (hga : ∀ i j, g.eval (a i j) = g.eval (a i 0))
    (hgb : ∀ i j, g.eval (b i j) = g.eval (b i 0))
    (hgc : ∀ s j, g.eval (c s j) = g.eval (c s 0)) :
    Function.Injective (lrcBlockVal g a) ∧
      Function.Injective (lrcBlockVal g b) ∧
      Function.Injective (lrcBlockVal g c) ∧
      Disjoint (Finset.univ.image (lrcBlockVal g a)) (Finset.univ.image (lrcBlockVal g c)) ∧
      Disjoint (Finset.univ.image (lrcBlockVal g b)) (Finset.univ.image (lrcBlockVal g c)) := by
  have habc_inj : ∀ u, Function.Injective (lrcCombinedBlocks a b c u) := by
    rintro ((i | i) | s)
    · exact ha i
    · exact hb i
    · exact hc s
  have habc_disj : Pairwise fun u₁ u₂ ↦
      Disjoint (Finset.univ.image (lrcCombinedBlocks a b c u₁))
        (Finset.univ.image (lrcCombinedBlocks a b c u₂)) := by
    rintro ((i₁ | i₁) | s₁) ((i₂ | i₂) | s₂) hne
    · exact hA fun h ↦ hne (by subst h; rfl)
    · exact hAB i₁ i₂
    · exact hAC i₁ s₂
    · exact (hAB i₂ i₁).symm
    · exact hB fun h ↦ hne (by subst h; rfl)
    · exact hBC i₁ s₂
    · exact (hAC i₂ s₁).symm
    · exact (hBC i₂ s₁).symm
    · exact hC fun h ↦ hne (by subst h; rfl)
  have habc_const : ∀ u j,
      g.eval (lrcCombinedBlocks a b c u j) = g.eval (lrcCombinedBlocks a b c u 0) := by
    rintro ((i | i) | s) j
    · exact hga i j
    · exact hgb i j
    · exact hgc s j
  have hall := injective_lrcBlockVal hg habc_inj habc_disj habc_const
  refine ⟨fun i₁ i₂ h ↦ ?_, fun i₁ i₂ h ↦ ?_, fun s₁ s₂ h ↦ ?_,
    Finset.disjoint_left.mpr fun _ hx₁ hx₀ ↦ ?_, Finset.disjoint_left.mpr fun _ hx₂ hx₀ ↦ ?_⟩
  · exact Sum.inl.inj (Sum.inl.inj (@hall (Sum.inl (Sum.inl i₁)) (Sum.inl (Sum.inl i₂))
      (by simpa only [lrcBlockVal_apply, lrcCombinedBlocks] using h)))
  · exact Sum.inr.inj (Sum.inl.inj (@hall (Sum.inl (Sum.inr i₁)) (Sum.inl (Sum.inr i₂))
      (by simpa only [lrcBlockVal_apply, lrcCombinedBlocks] using h)))
  · exact Sum.inr.inj (@hall (Sum.inr s₁) (Sum.inr s₂)
      (by simpa only [lrcBlockVal_apply, lrcCombinedBlocks] using h))
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hx₀
    nomatch @hall (Sum.inl (Sum.inl i)) (Sum.inr s)
      (by simpa only [lrcBlockVal_apply, lrcCombinedBlocks] using hs.symm)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx₂
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hx₀
    nomatch @hall (Sum.inl (Sum.inr i)) (Sum.inr s)
      (by simpa only [lrcBlockVal_apply, lrcCombinedBlocks] using hs.symm)

omit [DecidableEq F] in
private lemma linearIndependent_goodPolyEvalVec_of_le {k l r : ℕ} (hl : l ≤ k) {g : F[X]}
    {cT : Fin l → Fin r → F} (hcT : ∀ s, Function.Injective (cT s))
    {g₀ : Fin l → F} (hg₀ : Function.Injective g₀)
    (hgcT : ∀ s t, g.eval (cT s t) = g₀ s) :
    LinearIndependent F (fun st : Fin l × Fin r ↦ goodPolyEvalVec g k r (cT st.1 st.2)) := by
  have hli := linearIndependent_goodPolyEvalVec hcT hg₀ hgcT
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro w hw
  refine hli w (funext fun p ↦ ?_)
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, goodPolyEvalVec_apply] using
    congrFun hw (p.1, ⟨p.2.1, Nat.lt_of_lt_of_le p.2.isLt hl⟩)

omit [DecidableEq F] in
private lemma comp_annihilatorPoly_ne_zero {r : ℕ} {g : F[X]} (hg : g.natDegree = r + 1)
    (S : Finset F) : (annihilatorPoly S).comp g ≠ 0 := by
  rw [annihilatorPoly_def, Polynomial.prod_comp]
  refine Finset.prod_ne_zero_iff.mpr fun γ _ h0 ↦ ?_
  rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, sub_eq_zero] at h0
  have hdeg := congrArg Polynomial.natDegree h0
  rw [hg, Polynomial.natDegree_C] at hdeg
  omega

private lemma comp_annihilatorPoly_mul_mem_goodPolySubmodule {k l r : ℕ} (hl : l ≤ k) {g : F[X]}
    {g₀ : Fin l → F} (hg₀ : Function.Injective g₀) (f : goodPolySubmodule g (k - l) r) :
    (annihilatorPoly (Finset.univ.image g₀)).comp g * f.1 ∈ goodPolySubmodule g k r := by
  have hdeg : (annihilatorPoly (Finset.univ.image g₀)).natDegree ≤ l := by
    rw [natDegree_annihilatorPoly, Finset.card_image_of_injective _ hg₀, Finset.card_univ,
      Fintype.card_fin]
  have hmem := comp_mul_mem_goodPolySubmodule hdeg f.2
  rwa [Nat.add_sub_of_le hl] at hmem

private lemma mem_span_goodPolyEvalVec_of_ortho {k l r : ℕ} (hl : l ≤ k) {g : F[X]}
    (hg : g.natDegree = r + 1) {cT : Fin l → Fin r → F}
    (hcT : ∀ s, Function.Injective (cT s)) {g₀ : Fin l → F} (hg₀ : Function.Injective g₀)
    (hgcT : ∀ s t, g.eval (cT s t) = g₀ s) {v : Fin r × Fin k → F}
    (hortho : ∀ f : goodPolySubmodule g (k - l) r,
      ⇑((goodPolyBasis hg k).repr
        ⟨(annihilatorPoly (Finset.univ.image g₀)).comp g * f.1,
          comp_annihilatorPoly_mul_mem_goodPolySubmodule hl hg₀ f⟩) ⬝ᵥ v = 0) :
    v ∈ Submodule.span F (Set.range fun st : Fin l × Fin r ↦
      goodPolyEvalVec g k r (cT st.1 st.2)) := by
  let G₀ := Finset.univ.image g₀
  let coeffEquiv (m : ℕ) : goodPolySubmodule g m r ≃ₗ[F] (Fin r × Fin m → F) :=
    (goodPolyBasis hg m).repr.trans (Finsupp.linearEquivFunOnFinite F F (Fin r × Fin m))
  let mulHC : goodPolySubmodule g (k - l) r →ₗ[F] goodPolySubmodule g k r :=
    { toFun := fun f ↦
        ⟨(annihilatorPoly G₀).comp g * f.1,
          comp_annihilatorPoly_mul_mem_goodPolySubmodule hl hg₀ f⟩
      map_add' := fun _ _ ↦ by ext1; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext1; simp }
  have hmul_inj : Function.Injective mulHC := by
    rw [injective_iff_map_eq_zero]; intro f hf0; ext1
    have h0 : (annihilatorPoly G₀).comp g * f.1 = 0 := congrArg Subtype.val hf0
    exact (mul_eq_zero.mp h0).resolve_left (comp_annihilatorPoly_ne_zero hg G₀)
  let L : (Fin r × Fin (k - l) → F) →ₗ[F] (Fin r × Fin k → F) :=
    (coeffEquiv k).toLinearMap ∘ₗ mulHC ∘ₗ (coeffEquiv (k - l)).symm.toLinearMap
  have hL_inj : Function.Injective L :=
    (coeffEquiv k).injective.comp (hmul_inj.comp (coeffEquiv (k - l)).symm.injective)
  let P : Matrix (Fin r × Fin (k - l)) (Fin r × Fin k) F :=
    Matrix.of fun q p ↦ L (Pi.single q 1) p
  have hrow_eq : P.row = fun q ↦ L (Pi.single q 1) := by ext q p; rfl
  have hP_li : LinearIndependent F P.row := by
    rw [hrow_eq]
    simpa [Function.comp_def, Pi.basisFun_apply] using
      (Pi.basisFun F (Fin r × Fin (k - l))).linearIndependent.map' L
        (LinearMap.ker_eq_bot.mpr hL_inj)
  have hker_dim : Module.finrank F (LinearMap.ker (Matrix.mulVecLin P)) = l * r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin P)
    rw [← Matrix.rank, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hP_li,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrn
    have hmul : r * (k - l) + l * r = r * k := by
      calc r * (k - l) + l * r = r * ((k - l) + l) := by ring
        _ = r * k := by rw [Nat.sub_add_cancel hl]
    omega
  let SC := Submodule.span F
    (Set.range fun st : Fin l × Fin r ↦ goodPolyEvalVec g k r (cT st.1 st.2))
  have hSC_le : SC ≤ LinearMap.ker (Matrix.mulVecLin P) := by
    rw [Submodule.span_le]; rintro _ ⟨⟨s, t⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext q; change P.row q ⬝ᵥ goodPolyEvalVec g k r (cT s t) = 0; rw [hrow_eq]
    let fq := (coeffEquiv (k - l)).symm (Pi.single q 1)
    change ⇑((goodPolyBasis hg k).repr (mulHC fq)) ⬝ᵥ goodPolyEvalVec g k r (cT s t) = 0
    rw [goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg k (mulHC fq).2]
    change ((annihilatorPoly G₀).comp g * fq.1).eval (cT s t) = 0
    rw [Polynomial.eval_mul, Polynomial.eval_comp, hgcT s t,
      eval_annihilatorPoly_eq_zero_iff.mpr (Finset.mem_image_of_mem g₀ (Finset.mem_univ s)),
      zero_mul]
  have hSC_eq : SC = LinearMap.ker (Matrix.mulVecLin P) := by
    refine Submodule.eq_of_le_of_finrank_eq hSC_le ?_
    rw [finrank_span_eq_card (linearIndependent_goodPolyEvalVec_of_le hl hcT hg₀ hgcT),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hker_dim]
  change v ∈ SC
  rw [hSC_eq, LinearMap.mem_ker]; ext q; change P.row q ⬝ᵥ v = 0; rw [hrow_eq]
  exact hortho ((coeffEquiv (k - l)).symm (Pi.single q 1))

omit [Field F] in
private lemma erase_union_eq_of_disjoint {A C : Finset F} (hAC : Disjoint A C) {x : F}
    (hx : x ∈ A) : (A ∪ C).erase x = A.erase x ∪ C := by
  have hxC : x ∉ C := Finset.disjoint_left.mp hAC hx
  ext y; simp only [Finset.mem_erase, Finset.mem_union]
  exact ⟨fun ⟨hne, hy⟩ ↦ hy.elim (fun hA ↦ Or.inl ⟨hne, hA⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨hne, hA⟩ ↦ ⟨hne, Or.inl hA⟩)
      (fun hC ↦ ⟨fun hyx ↦ hxC (hyx ▸ hC), Or.inr hC⟩)⟩

private lemma ortho_lrcConversionMatrixOfEval_mulVec_parity {k l r : ℕ}
    (hl_pos : 1 ≤ l) (hl_lt : l < k) {g : F[X]} (hg : g.natDegree = r + 1)
    {a b : Fin k → Fin (r + 1) → F} {c : Fin l → Fin (r + 1) → F}
    (haT : ∀ i, Function.Injective (fun j : Fin r ↦ a i j.castSucc))
    (hbT : ∀ i, Function.Injective (fun j : Fin r ↦ b i j.castSucc))
    (hg₁ : Function.Injective (lrcBlockVal g a))
    (hg₂ : Function.Injective (lrcBlockVal g b))
    (hg₀ : Function.Injective (lrcBlockVal g c))
    (hG₁G₀ : Disjoint (Finset.univ.image (lrcBlockVal g a)) (Finset.univ.image (lrcBlockVal g c)))
    (hG₂G₀ : Disjoint (Finset.univ.image (lrcBlockVal g b)) (Finset.univ.image (lrcBlockVal g c)))
    (hgaT : ∀ (i : Fin k) (j : Fin r), g.eval (a i j.castSucc) = lrcBlockVal g a i)
    (hgbT : ∀ (i : Fin k) (j : Fin r), g.eval (b i j.castSucc) = lrcBlockVal g b i)
    (hgcT : ∀ (s : Fin l) (t : Fin r), g.eval (c s t.castSucc) = lrcBlockVal g c s)
    (T : Matrix (Fin r) (Fin r) F) (hT_unit : IsUnit T)
    (hT_eq : ∀ i : Fin k, mdsVandermondeGen (fun j : Fin r ↦ b i j.castSucc) r =
      T * mdsVandermondeGen (fun j : Fin r ↦ a i j.castSucc) r)
    (T' : Matrix (Fin l) (Fin l) F)
    (hT'_eq : mdsVandermondeGen (lrcBlockVal g b) l = T' * mdsVandermondeGen (lrcBlockVal g a) l)
    (s : Fin l) (t : Fin r) (f : goodPolySubmodule g (k - l) r) :
    ⇑((goodPolyBasis hg k).repr
      ⟨(annihilatorPoly (Finset.univ.image (lrcBlockVal g c))).comp g * f.1,
        comp_annihilatorPoly_mul_mem_goodPolySubmodule hl_lt.le hg₀ f⟩) ⬝ᵥ
      (lrcConversionMatrixOfEval g a b c *ᵥ goodPolyEvalVec g k r (c s t.castSucc)) = 0 := by
  let aT : Fin k → Fin r → F := fun i j ↦ a i j.castSucc
  let bT : Fin k → Fin r → F := fun i j ↦ b i j.castSucc
  set g₁ := lrcBlockVal g a; set g₂ := lrcBlockVal g b; set g₀ := lrcBlockVal g c
  set G₁ := Finset.univ.image g₁; set G₂ := Finset.univ.image g₂; set G₀ := Finset.univ.image g₀
  let x : F := c s t.castSucc
  have hcardG₀ : G₀.card = l := by
    rw [Finset.card_image_of_injective _ hg₀, Finset.card_univ, Fintype.card_fin]
  have hg₀s_mem : g₀ s ∈ G₀ := Finset.mem_image_of_mem g₀ (Finset.mem_univ s)
  have hG₀er_mem : annihilatorPoly (G₀.erase (g₀ s)) ∈ Polynomial.degreeLT F l := by
    rw [Polynomial.mem_degreeLT, degree_annihilatorPoly, Finset.card_erase_of_mem hg₀s_mem,
      hcardG₀]
    exact Nat.cast_lt.mpr (by omega)
  let hvec : Fin l → F :=
    Polynomial.degreeLTEquiv F l ⟨annihilatorPoly (G₀.erase (g₀ s)), hG₀er_mem⟩
  let Hs : Polynomial.degreeLT F l := (Polynomial.degreeLTEquiv F l).symm (T'ᵀ *ᵥ hvec)
  have hHs_eval :
      ∀ i : Fin k, (annihilatorPoly (G₀.erase (g₀ s))).eval (g₂ i) = Hs.1.eval (g₁ i) :=
    fun i ↦ by
      have hbi : (annihilatorPoly (G₀.erase (g₀ s))).eval (g₂ i) =
          (hvec ᵥ* mdsVandermondeGen g₂ l) i := by
        rw [← degreeLTEquiv_dotProduct_mdsPowerVec ⟨annihilatorPoly (G₀.erase (g₀ s)), hG₀er_mem⟩]
        simp [hvec, Matrix.vecMul, dotProduct]
      have hai : Hs.1.eval (g₁ i) = ((T'ᵀ *ᵥ hvec) ᵥ* mdsVandermondeGen g₁ l) i := by
        rw [← degreeLTEquiv_dotProduct_mdsPowerVec Hs, LinearEquiv.apply_symm_apply]
        simp [Matrix.vecMul, dotProduct]
      rw [hbi, hai, hT'_eq, ← Matrix.vecMul_vecMul]; congr 2; ext s'
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have hHs_nd : Hs.1.natDegree ≤ l - 1 := by
    by_cases hHs0 : Hs.1 = 0
    · simp [hHs0]
    · have hlt :=
        (Polynomial.natDegree_lt_iff_degree_lt hHs0).mpr (Polynomial.mem_degreeLT.mp Hs.2)
      omega
  have hHf_mem : Hs.1.comp g * f.1 ∈ goodPolySubmodule g (k - 1) r := by
    have hmem := comp_mul_mem_goodPolySubmodule hHs_nd f.2
    rwa [show (l - 1) + (k - l) = k - 1 by omega] at hmem
  let u : Fin r → F := T⁻¹ *ᵥ mdsPowerVec r x
  have hdetT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT_unit
  have hwB_eq : ∀ i : Fin k,
      lagrangeWeightVec (bT i) x = (mdsVandermondeGen (aT i) r)⁻¹ *ᵥ u := fun i ↦ by
    have hdetAi := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mdsVandermondeGen (haT i))
    have hdetBi := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mdsVandermondeGen (hbT i))
    have hmul : mdsVandermondeGen (bT i) r *ᵥ ((mdsVandermondeGen (aT i) r)⁻¹ *ᵥ u) =
        mdsVandermondeGen (bT i) r *ᵥ lagrangeWeightVec (bT i) x := by
      calc mdsVandermondeGen (bT i) r *ᵥ ((mdsVandermondeGen (aT i) r)⁻¹ *ᵥ u)
          = T *ᵥ (mdsVandermondeGen (aT i) r *ᵥ ((mdsVandermondeGen (aT i) r)⁻¹ *ᵥ u)) := by
              rw [hT_eq i, ← Matrix.mulVec_mulVec]
        _ = T *ᵥ u := by
              congr 1
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetAi, Matrix.one_mulVec]
        _ = mdsPowerVec r x := by
              dsimp only [u]
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
        _ = mdsVandermondeGen (bT i) r *ᵥ lagrangeWeightVec (bT i) x :=
              (mdsVandermondeGen_mulVec_lagrangeWeightVec (hbT i) x).symm
    calc lagrangeWeightVec (bT i) x
        = (mdsVandermondeGen (bT i) r)⁻¹ *ᵥ
            (mdsVandermondeGen (bT i) r *ᵥ lagrangeWeightVec (bT i) x) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetBi, Matrix.one_mulVec]
      _ = (mdsVandermondeGen (bT i) r)⁻¹ *ᵥ
            (mdsVandermondeGen (bT i) r *ᵥ ((mdsVandermondeGen (aT i) r)⁻¹ *ᵥ u)) := by
            rw [hmul]
      _ = (mdsVandermondeGen (aT i) r)⁻¹ *ᵥ u := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetBi, Matrix.one_mulVec]
  have hInvCol : ∀ ij : Fin k × Fin r,
      ((annihilatorPoly (G₁.erase (g₁ ij.1))).eval (g₁ ij.1))⁻¹ *
        lagrangeWeightVec (bT ij.1) x ij.2 =
      (blockVandermondeInvCol aT g₁ *ᵥ u) ij := fun ⟨i, j⟩ ↦ by
    rw [congrFun (hwB_eq i) j, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by
      rw [blockVandermondeInvCol_apply, mdsVandermondeGen_def]
      ring
  have hMc : lrcConversionMatrixOfEval g a b c *ᵥ goodPolyEvalVec g k r x =
      ∑ ij : Fin k × Fin r,
        (((annihilatorPoly (G₂.erase (g₂ ij.1))).eval (g₀ s) /
            (annihilatorPoly (G₂.erase (g₂ ij.1))).eval (g₂ ij.1)) *
          lagrangeWeightVec (bT ij.1) x ij.2 * lrcNodalRatio g a b c ij.1) •
          goodPolyEvalVec g k r (aT ij.1 ij.2) := by
    conv_lhs => rw [goodPolyEvalVec_eq_sum_bivariate_lagrange hbT hg₂ hgbT x]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    rw [Matrix.mulVec_smul, lrcConversionMatrixOfEval_mulVec_castSucc c hbT hg₂ hgbT i j,
      smul_smul, show g.eval x = g₀ s from hgcT s t]
    rfl
  rw [hMc, dotProduct_sum]
  have hterm : ∀ ij : Fin k × Fin r,
      ⇑((goodPolyBasis hg k).repr
          ⟨(annihilatorPoly G₀).comp g * f.1,
            comp_annihilatorPoly_mul_mem_goodPolySubmodule hl_lt.le hg₀ f⟩) ⬝ᵥ
        ((((annihilatorPoly (G₂.erase (g₂ ij.1))).eval (g₀ s) /
            (annihilatorPoly (G₂.erase (g₂ ij.1))).eval (g₂ ij.1)) *
          lagrangeWeightVec (bT ij.1) x ij.2 * lrcNodalRatio g a b c ij.1) •
          goodPolyEvalVec g k r (aT ij.1 ij.2)) =
      -(annihilatorPoly G₂).eval (g₀ s) *
        ((Hs.1.comp g * f.1).eval (aT ij.1 ij.2) *
          (blockVandermondeInvCol aT g₁ *ᵥ u) ij) := fun ⟨i, j⟩ ↦ by
    rw [dotProduct_smul, smul_eq_mul, goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg k,
      Polynomial.eval_mul, Polynomial.eval_comp, hgaT i j, lrcNodalRatio_def]
    have hg₁_mem : g₁ i ∈ G₁ := Finset.mem_image_of_mem g₁ (Finset.mem_univ i)
    have hg₂_mem : g₂ i ∈ G₂ := Finset.mem_image_of_mem g₂ (Finset.mem_univ i)
    have hG₂_ne := eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_erase (g₂ i) G₂)
    have hG₁_ne := eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_erase (g₁ i) G₁)
    have hG₀g₁_ne :=
      eval_annihilatorPoly_ne_zero_of_notMem (Finset.disjoint_left.mp hG₁G₀ hg₁_mem)
    change ((annihilatorPoly (G₂.erase (g₂ i))).eval (g₀ s) /
        (annihilatorPoly (G₂.erase (g₂ i))).eval (g₂ i) *
        lagrangeWeightVec (bT i) x j *
        ((annihilatorPoly ((G₂ ∪ G₀).erase (g₂ i))).eval (g₂ i) /
          (annihilatorPoly ((G₁ ∪ G₀).erase (g₁ i))).eval (g₁ i))) *
      ((annihilatorPoly G₀).eval (g₁ i) * f.1.eval (aT i j)) = _
    rw [erase_union_eq_of_disjoint hG₂G₀ hg₂_mem, erase_union_eq_of_disjoint hG₁G₀ hg₁_mem,
      annihilatorPoly_union (hG₂G₀.mono_left (Finset.erase_subset _ _)),
      annihilatorPoly_union (hG₁G₀.mono_left (Finset.erase_subset _ _)),
      Polynomial.eval_mul, Polynomial.eval_mul]
    have hcancel :
        ((annihilatorPoly (G₂.erase (g₂ i))).eval (g₀ s) /
            (annihilatorPoly (G₂.erase (g₂ i))).eval (g₂ i) *
            lagrangeWeightVec (bT i) x j *
            (((annihilatorPoly (G₂.erase (g₂ i))).eval (g₂ i) *
                (annihilatorPoly G₀).eval (g₂ i)) /
              ((annihilatorPoly (G₁.erase (g₁ i))).eval (g₁ i) *
                (annihilatorPoly G₀).eval (g₁ i)))) *
          ((annihilatorPoly G₀).eval (g₁ i) * f.1.eval (aT i j)) =
        ((annihilatorPoly G₀).eval (g₂ i) * (annihilatorPoly (G₂.erase (g₂ i))).eval (g₀ s)) *
          f.1.eval (aT i j) *
          (((annihilatorPoly (G₁.erase (g₁ i))).eval (g₁ i))⁻¹ *
            lagrangeWeightVec (bT i) x j) := by
      field_simp [hG₂_ne, hG₁_ne, hG₀g₁_ne]
    rw [hcancel, eval_annihilatorPoly_mul_eval_erase_eq_neg hg₂_mem hg₀s_mem, hHs_eval i,
      hInvCol (i, j), Polynomial.eval_mul, Polynomial.eval_comp, hgaT i j]
    ring
  rw [Finset.sum_congr rfl fun ij _ ↦ hterm ij, ← Finset.mul_sum]
  let vT : Fin r × Fin (k - 1) → F :=
    ⇑((goodPolyBasis hg (k - 1)).repr ⟨Hs.1.comp g * f.1, hHf_mem⟩)
  let vSwap : Fin (k - 1) × Fin r → F := fun ts ↦ vT ts.swap
  have hvSwap_vecMul : vSwap ᵥ* blockVandermondeMatrix aT g₁ =
      fun ij : Fin k × Fin r ↦ (Hs.1.comp g * f.1).eval (aT ij.1 ij.2) := by
    ext ⟨i, j⟩
    rw [← goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg (k - 1) hHf_mem (aT i j),
      Matrix.vecMul, dotProduct, dotProduct]
    refine (Finset.sum_congr rfl fun ⟨t₀, s₀⟩ _ ↦ ?_).trans
      (Equiv.sum_comp (Equiv.prodComm (Fin (k - 1)) (Fin r))
        (fun p : Fin r × Fin (k - 1) ↦ vT p * goodPolyEvalVec g (k - 1) r (aT i j) p))
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, vSwap, vT, aT,
      blockVandermondeMatrix_apply, goodPolyEvalVec_apply, hgaT i j]
    ring
  have hsum_zero : ∑ ij : Fin k × Fin r,
      (Hs.1.comp g * f.1).eval (aT ij.1 ij.2) * (blockVandermondeInvCol aT g₁ *ᵥ u) ij = 0 := by
    change (fun ij : Fin k × Fin r ↦ (Hs.1.comp g * f.1).eval (aT ij.1 ij.2)) ⬝ᵥ
      (blockVandermondeInvCol aT g₁ *ᵥ u) = 0
    rw [← hvSwap_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      blockVandermondeMatrix_mul_blockVandermondeInvCol haT hg₁, Matrix.vecMul_zero,
      zero_dotProduct]
  rw [hsum_zero, mul_zero]

/-- **Explicit LRC conversion matrix theorem**: for `l ≤ k`, pairwise disjoint `(r + 1)`-blocks
`a b : Fin k → Fin (r + 1) → F` and `c : Fin l → Fin (r + 1) → F`, and `g : F[X]` of degree
`r + 1` constant on every block, if the `r × (r + 1)` block Vandermonde matrices satisfy
`B_i^{(r)} = T * A_i^{(r)}` (`1 ≤ i ≤ k`) for an invertible `r × r` matrix `T` and the `l × k`
block-value Vandermonde matrices satisfy `G_2^{(l)} = T' * G_1^{(l)}` for an invertible `l × l`
matrix `T'`, then `lrcConversionMatrixOfEval g a b c` satisfies `IsLRCConversionMatrix g a b c`. -/
theorem isLRCConversionMatrix_lrcConversionMatrixOfEval {k l r : ℕ} (hl : l ≤ k) {g : F[X]}
    (hg : g.natDegree = r + 1)
    {a b : Fin k → Fin (r + 1) → F} {c : Fin l → Fin (r + 1) → F}
    (ha : ∀ i, Function.Injective (a i)) (hb : ∀ i, Function.Injective (b i))
    (hc : ∀ s, Function.Injective (c s))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hB : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hC : Pairwise fun s₁ s₂ ↦ Disjoint (Finset.univ.image (c s₁)) (Finset.univ.image (c s₂)))
    (hAB : ∀ i₁ i₂, Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ i s, Disjoint (Finset.univ.image (a i)) (Finset.univ.image (c s)))
    (hBC : ∀ i s, Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c s)))
    (hga : ∀ i j, g.eval (a i j) = g.eval (a i 0))
    (hgb : ∀ i j, g.eval (b i j) = g.eval (b i 0))
    (hgc : ∀ s j, g.eval (c s j) = g.eval (c s 0))
    (hT : ∃ T : Matrix (Fin r) (Fin r) F,
      IsUnit T ∧ ∀ i : Fin k, mdsVandermondeGen (b i) r = T * mdsVandermondeGen (a i) r)
    (hT' : ∃ T' : Matrix (Fin l) (Fin l) F,
      IsUnit T' ∧
        mdsVandermondeGen (lrcBlockVal g b) l = T' * mdsVandermondeGen (lrcBlockVal g a) l) :
    IsLRCConversionMatrix g a b c (lrcConversionMatrixOfEval g a b c) := by
  obtain ⟨hg₁, hg₂, hg₀, hG₁G₀, hG₂G₀⟩ :=
    injective_and_disjoint_lrcBlockVal hg ha hb hc hA hB hC hAB hAC hBC hga hgb hgc
  obtain ⟨T, hT_unit, hT_eq⟩ := hT
  obtain ⟨T', -, hT'_eq⟩ := hT'
  let aT : Fin k → Fin r → F := fun i j ↦ a i j.castSucc
  let bT : Fin k → Fin r → F := fun i j ↦ b i j.castSucc
  let cT : Fin l → Fin r → F := fun s t ↦ c s t.castSucc
  have haT : ∀ i, Function.Injective (aT i) := fun i _ _ h ↦ Fin.castSucc_inj.mp (ha i h)
  have hbT : ∀ i, Function.Injective (bT i) := fun i _ _ h ↦ Fin.castSucc_inj.mp (hb i h)
  have hcT : ∀ s, Function.Injective (cT s) := fun s _ _ h ↦ Fin.castSucc_inj.mp (hc s h)
  have hgaT : ∀ i j, g.eval (aT i j) = lrcBlockVal g a i :=
    fun i j ↦ (hga i j.castSucc).trans (lrcBlockVal_apply g a i).symm
  have hgbT : ∀ i j, g.eval (bT i j) = lrcBlockVal g b i :=
    fun i j ↦ (hgb i j.castSucc).trans (lrcBlockVal_apply g b i).symm
  have hgcT : ∀ s t, g.eval (cT s t) = lrcBlockVal g c s :=
    fun s t ↦ (hgc s t.castSucc).trans (lrcBlockVal_apply g c s).symm
  have hT_tilde : ∀ i : Fin k, mdsVandermondeGen (bT i) r = T * mdsVandermondeGen (aT i) r :=
    fun i ↦ by
      ext s₀ j₀
      simpa only [mdsVandermondeGen_apply, Matrix.mul_apply, aT, bT] using
        congrFun (congrFun (hT_eq i) s₀) j₀.castSucc
  rw [isLRCConversionMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun s t ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · ext p; exact Fin.elim0 p.1
    · refine Fin.lastCases ?_
        (fun j₀ ↦ lrcConversionMatrixOfEval_mulVec_castSucc c hbT hg₂ hgbT i j₀) j
      have hlast : mdsPowerVec r (b i (Fin.last r)) = T *ᵥ mdsPowerVec r (a i (Fin.last r)) := by
        ext s₀
        simpa only [mdsPowerVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          mdsVandermondeGen_apply] using congrFun (congrFun (hT_eq i) s₀) (Fin.last r)
      have hw_eq : lagrangeWeightVec (bT i) (b i (Fin.last r)) =
          lagrangeWeightVec (aT i) (a i (Fin.last r)) := by
        have hdetBi := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mdsVandermondeGen (hbT i))
        have hmul : mdsVandermondeGen (bT i) r *ᵥ lagrangeWeightVec (bT i) (b i (Fin.last r)) =
            mdsVandermondeGen (bT i) r *ᵥ lagrangeWeightVec (aT i) (a i (Fin.last r)) := by
          rw [mdsVandermondeGen_mulVec_lagrangeWeightVec (hbT i), hlast, hT_tilde i,
            ← Matrix.mulVec_mulVec, mdsVandermondeGen_mulVec_lagrangeWeightVec (haT i)]
        calc lagrangeWeightVec (bT i) (b i (Fin.last r))
            = (mdsVandermondeGen (bT i) r)⁻¹ *ᵥ
                (mdsVandermondeGen (bT i) r *ᵥ lagrangeWeightVec (bT i) (b i (Fin.last r))) := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetBi, Matrix.one_mulVec]
          _ = (mdsVandermondeGen (bT i) r)⁻¹ *ᵥ
                (mdsVandermondeGen (bT i) r *ᵥ lagrangeWeightVec (aT i) (a i (Fin.last r))) := by
                rw [hmul]
          _ = lagrangeWeightVec (aT i) (a i (Fin.last r)) := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetBi, Matrix.one_mulVec]
      rw [goodPolyEvalVec_eq_sum_block_lagrange hbT hgbT
          ((hgb i (Fin.last r)).trans (lrcBlockVal_apply g b i).symm),
        goodPolyEvalVec_eq_sum_block_lagrange haT hgaT
          ((hga i (Fin.last r)).trans (lrcBlockVal_apply g a i).symm),
        Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      rw [Matrix.mulVec_smul, lrcConversionMatrixOfEval_mulVec_castSucc c hbT hg₂ hgbT i j₀,
        smul_smul, mul_comm, ← smul_smul]
      exact congrArg (fun w ↦ lrcNodalRatio g a b c i • (w • goodPolyEvalVec g k r (aT i j₀)))
        (congrFun hw_eq j₀)
  · rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · exact Fin.elim0 s
    · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · exact Fin.elim0 t
      · rcases Nat.lt_or_eq_of_le hl with hl_lt | rfl
        · exact mem_span_goodPolyEvalVec_of_ortho hl hg hcT hg₀ hgcT fun f ↦
            ortho_lrcConversionMatrixOfEval_mulVec_parity hl_pos hl_lt hg haT hbT hg₁ hg₂ hg₀
              hG₁G₀ hG₂G₀ hgaT hgbT hgcT T hT_unit hT_tilde T' hT'_eq s t f
        · have hdetC := (Matrix.isUnit_iff_isUnit_det _).mp
            (isUnit_goodPolyEvalMatrix hcT hg₀ hgcT)
          set w := lrcConversionMatrixOfEval g a b c *ᵥ goodPolyEvalVec g l r (cT s t)
          let η : Fin r × Fin l → F := (goodPolyEvalMatrix g l r cT)⁻¹ *ᵥ w
          have hw : ∑ q : Fin r × Fin l, η q • goodPolyEvalVec g l r (cT q.2 q.1) = w := by
            have hmul : goodPolyEvalMatrix g l r cT *ᵥ η = w := by
              simp only [η, Matrix.mulVec_mulVec]
              rw [Matrix.mul_nonsing_inv _ hdetC, Matrix.one_mulVec]
            rw [← hmul]; ext p; simp [Matrix.mulVec, dotProduct, mul_comm]
          rw [← hw]
          exact Submodule.sum_mem _ fun q _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q.2, q.1), rfl⟩)

/-- **Existence of LRC conversion matrices**: under pairwise disjoint `(r + 1)`-blocks `a`, `b`,
`c`, constant `g` of degree `r + 1` on each block, `B_i^{(r)} = T * A_i^{(r)}` (`IsUnit T`), and
`G_2^{(l)} = T' * G_1^{(l)}` (`IsUnit T'`) with `l ≤ k`, there exists a matrix
`M : Matrix (Fin r × Fin k) (Fin r × Fin k) F` satisfying `IsLRCConversionMatrix g a b c M`. -/
theorem exists_lrcConversionMatrix {k l r : ℕ} (hl : l ≤ k) {g : F[X]}
    (hg : g.natDegree = r + 1)
    {a b : Fin k → Fin (r + 1) → F} {c : Fin l → Fin (r + 1) → F}
    (ha : ∀ i, Function.Injective (a i)) (hb : ∀ i, Function.Injective (b i))
    (hc : ∀ s, Function.Injective (c s))
    (hA : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (a i₂)))
    (hB : Pairwise fun i₁ i₂ ↦ Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hC : Pairwise fun s₁ s₂ ↦ Disjoint (Finset.univ.image (c s₁)) (Finset.univ.image (c s₂)))
    (hAB : ∀ i₁ i₂, Disjoint (Finset.univ.image (a i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ i s, Disjoint (Finset.univ.image (a i)) (Finset.univ.image (c s)))
    (hBC : ∀ i s, Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c s)))
    (hga : ∀ i j, g.eval (a i j) = g.eval (a i 0))
    (hgb : ∀ i j, g.eval (b i j) = g.eval (b i 0))
    (hgc : ∀ s j, g.eval (c s j) = g.eval (c s 0))
    (hT : ∃ T : Matrix (Fin r) (Fin r) F,
      IsUnit T ∧ ∀ i : Fin k, mdsVandermondeGen (b i) r = T * mdsVandermondeGen (a i) r)
    (hT' : ∃ T' : Matrix (Fin l) (Fin l) F,
      IsUnit T' ∧
        mdsVandermondeGen (lrcBlockVal g b) l = T' * mdsVandermondeGen (lrcBlockVal g a) l) :
    ∃ M : Matrix (Fin r × Fin k) (Fin r × Fin k) F, IsLRCConversionMatrix g a b c M :=
  ⟨lrcConversionMatrixOfEval g a b c,
    isLRCConversionMatrix_lrcConversionMatrixOfEval hl hg ha hb hc hA hB hC hAB hAC hBC
      hga hgb hgc hT hT'⟩

/-- **Multi-block LRC conversion-matrix family corollary**: given `l ≤ k`, pairwise disjoint
`(r + 1)`-blocks `a : Fin ζ → Fin k → Fin (r + 1) → F` and `c : Fin l → Fin (r + 1) → F`, and `g`
of degree `r + 1` constant on every block, if for every `s ≠ 0` there exist invertible matrices
`T_s` (order `r`) and `T'_s` (order `l`) aligning `(a s i)^{(r)}` with `(a 0 i)^{(r)}` and
`G_s^{(l)}` with `G_0^{(l)}`, then there exists
`M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F` such that
`IsLRCConversionMatrix g (a 0) (a s) c (M s)` holds for every `s ≠ 0`. -/
theorem exists_lrcConversionMatrix_family {ζ k l r : ℕ} [NeZero ζ] (hl : l ≤ k) {g : F[X]}
    (hg : g.natDegree = r + 1)
    {a : Fin ζ → Fin k → Fin (r + 1) → F} {c : Fin l → Fin (r + 1) → F}
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ t, Function.Injective (c t))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun t₁ t₂ : Fin l ↦
      Disjoint (Finset.univ.image (c t₁)) (Finset.univ.image (c t₂)))
    (hAC : ∀ (s : Fin ζ) (i : Fin k) (t : Fin l),
      Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c t)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ t j, g.eval (c t j) = g.eval (c t 0))
    (hT : ∀ s : Fin ζ, s ≠ 0 → ∃ T : Matrix (Fin r) (Fin r) F,
      IsUnit T ∧ ∀ i : Fin k, mdsVandermondeGen (a s i) r = T * mdsVandermondeGen (a 0 i) r)
    (hT' : ∀ s : Fin ζ, s ≠ 0 → ∃ T' : Matrix (Fin l) (Fin l) F,
      IsUnit T' ∧ mdsVandermondeGen (lrcBlockVal g (a s)) l =
        T' * mdsVandermondeGen (lrcBlockVal g (a 0)) l) :
    ∃ M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F,
      ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s) :=
  ⟨fun s ↦ lrcConversionMatrixOfEval g (a 0) (a s) c, fun s hs ↦
    isLRCConversionMatrix_lrcConversionMatrixOfEval hl hg (ha 0) (ha s) hc
      (fun i₁ i₂ hne ↦ @hA (0, i₁) (0, i₂) (fun h ↦ hne (Prod.mk.inj h).2))
      (fun i₁ i₂ hne ↦ @hA (s, i₁) (s, i₂) (fun h ↦ hne (Prod.mk.inj h).2))
      hC
      (fun i₁ i₂ ↦ @hA (0, i₁) (s, i₂) (fun h ↦ hs (Prod.mk.inj h).1.symm))
      (hAC 0) (hAC s) (hga 0) (hga s) hgc (hT s hs) (hT' s hs)⟩

end LRCConversionMatrixExistence

/-! ### Concrete `4 × 4` LRC conversion matrix over `ZMod 19` -/

section Example3_1

local instance instFactPrimeNineteenLRC : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- First pair of `3`-element information blocks `A_1 = [1, 7, 11]`, `A_2 = [8, 18, 12]` over
`ZMod 19` for `g(X) = X ^ 3`. -/
def lrcExampleA : Fin 2 → Fin 3 → ZMod 19 := ![![1, 7, 11], ![8, 18, 12]]

/-- Explicit tuple definition of `lrcExampleA`. -/
theorem lrcExampleA_def : lrcExampleA = ![![1, 7, 11], ![8, 18, 12]] := (rfl)

/-- Second pair of `3`-element information blocks `B_1 = [2, 14, 3]`, `B_2 = [16, 17, 5]` over
`ZMod 19` for `g(X) = X ^ 3`. -/
def lrcExampleB : Fin 2 → Fin 3 → ZMod 19 := ![![2, 14, 3], ![16, 17, 5]]

/-- Explicit tuple definition of `lrcExampleB`. -/
theorem lrcExampleB_def : lrcExampleB = ![![2, 14, 3], ![16, 17, 5]] := (rfl)

/-- Parity `3`-element block `C_1 = [4, 9, 6]` over `ZMod 19` for `g(X) = X ^ 3`. -/
def lrcExampleC : Fin 1 → Fin 3 → ZMod 19 := ![![4, 9, 6]]

/-- Explicit tuple definition of `lrcExampleC`. -/
theorem lrcExampleC_def : lrcExampleC = ![![4, 9, 6]] := (rfl)

/-- Basis index equivalence `Fin 2 × Fin 2 ≃ Fin 4` mapping `(0, 0), (1, 0), (0, 1), (1, 1)` to
`0, 1, 2, 3` (matching the monomial order `(1, x, x ^ 3, x ^ 4)`). -/
def lrcExampleIndexEquiv : Fin 2 × Fin 2 ≃ Fin 4 :=
  (Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv

/-- Explicit composition formula for `lrcExampleIndexEquiv`. -/
theorem lrcExampleIndexEquiv_def :
    lrcExampleIndexEquiv = (Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv := (rfl)

/-- Explicit `4 × 4` conversion matrix over `ZMod 19` in the ordered basis `(1, x, x ^ 3, x ^ 4)`.
-/
def lrcExampleMatrix4 : Matrix (Fin 4) (Fin 4) (ZMod 19) :=
  ![![10, 0, 16, 0], ![0, 5, 0, 8], ![14, 0, 6, 0], ![0, 7, 0, 3]]

/-- Explicit entry table for `lrcExampleMatrix4`. -/
theorem lrcExampleMatrix4_def :
    lrcExampleMatrix4 =
      ![![10, 0, 16, 0], ![0, 5, 0, 8], ![14, 0, 6, 0], ![0, 7, 0, 3]] := (rfl)

/-- Explicit `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)` conversion matrix over `ZMod 19` reindexed along
`lrcExampleIndexEquiv`. -/
def lrcExampleMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 19) :=
  Matrix.reindex lrcExampleIndexEquiv.symm lrcExampleIndexEquiv.symm lrcExampleMatrix4

/-- Explicit reindexing definition of `lrcExampleMatrix`. -/
theorem lrcExampleMatrix_def :
    lrcExampleMatrix =
      Matrix.reindex lrcExampleIndexEquiv.symm lrcExampleIndexEquiv.symm
        lrcExampleMatrix4 := (rfl)

private lemma lrcBlockVal_lrcExampleA :
    lrcBlockVal (X ^ 3 : (ZMod 19)[X]) lrcExampleA = ![1, 18] := by
  ext i; simp only [lrcBlockVal_apply, Polynomial.eval_pow, Polynomial.eval_X, lrcExampleA]
  revert i; decide

private lemma lrcBlockVal_lrcExampleB :
    lrcBlockVal (X ^ 3 : (ZMod 19)[X]) lrcExampleB = ![8, 11] := by
  ext i; simp only [lrcBlockVal_apply, Polynomial.eval_pow, Polynomial.eval_X, lrcExampleB]
  revert i; decide

private lemma lrcBlockVal_lrcExampleC :
    lrcBlockVal (X ^ 3 : (ZMod 19)[X]) lrcExampleC = ![7] := by
  ext i; simp only [lrcBlockVal_apply, Polynomial.eval_pow, Polynomial.eval_X, lrcExampleC]
  revert i; decide

/-- The block-value nodal ratio `lrcNodalRatio (X ^ 3) lrcExampleA lrcExampleB lrcExampleC` over
`ZMod 19` equals `![5, 15]`. -/
theorem lrcNodalRatio_lrcExample :
    lrcNodalRatio (X ^ 3 : (ZMod 19)[X]) lrcExampleA lrcExampleB lrcExampleC = ![5, 15] := by
  rw [lrcNodalRatio_eq_mdsNodalRatio, lrcBlockVal_lrcExampleA, lrcBlockVal_lrcExampleB,
    lrcBlockVal_lrcExampleC]
  ext i; rw [mdsNodalRatio_eq_prod_div_prod]
  fin_cases i <;> rw [div_eq_iff (by decide)] <;> decide

/-- `lrcExampleMatrix` coincides with `lrcConversionMatrixOfEval (X ^ 3) lrcExampleA lrcExampleB
lrcExampleC` over `ZMod 19`. -/
theorem lrcExampleMatrix_eq_lrcConversionMatrixOfEval :
    lrcExampleMatrix =
      lrcConversionMatrixOfEval (X ^ 3 : (ZMod 19)[X]) lrcExampleA lrcExampleB lrcExampleC := by
  let g : (ZMod 19)[X] := X ^ 3
  let aT : Fin 2 → Fin 2 → ZMod 19 := fun i j ↦ lrcExampleA i j.castSucc
  let bT : Fin 2 → Fin 2 → ZMod 19 := fun i j ↦ lrcExampleB i j.castSucc
  have hbT : ∀ i : Fin 2, Function.Injective (bT i) := by
    intro i; fin_cases i <;> decide
  have hg₂ : Function.Injective (lrcBlockVal g lrcExampleB) := by
    rw [lrcBlockVal_lrcExampleB]; decide
  have hgbT : ∀ (i : Fin 2) (j : Fin 2), g.eval (bT i j) = lrcBlockVal g lrcExampleB i := by
    intro i j
    simp only [g, bT, lrcBlockVal_apply, Polynomial.eval_pow, Polynomial.eval_X, lrcExampleB]
    revert i j; decide
  have hdetB := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_goodPolyEvalMatrix hbT hg₂ hgbT)
  have hmul : lrcExampleMatrix * goodPolyEvalMatrix g 2 2 bT =
      goodPolyEvalMatrix g 2 2 aT *
        Matrix.diagonal (fun q : Fin 2 × Fin 2 ↦ (![5, 15] : Fin 2 → ZMod 19) q.2) := by
    ext ⟨s₁, t₁⟩ ⟨j, i⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, lrcExampleMatrix, lrcExampleIndexEquiv,
      lrcExampleMatrix4, goodPolyEvalMatrix_apply, goodPolyEvalVec_apply, Matrix.diagonal_apply,
      g, aT, bT, Polynomial.eval_pow, Polynomial.eval_X, lrcExampleA, lrcExampleB]
    revert s₁ t₁ j i; decide
  rw [lrcConversionMatrixOfEval_def, lrcNodalRatio_lrcExample]
  calc lrcExampleMatrix
      = lrcExampleMatrix * (goodPolyEvalMatrix g 2 2 bT * (goodPolyEvalMatrix g 2 2 bT)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdetB, Matrix.mul_one]
    _ = lrcExampleMatrix * goodPolyEvalMatrix g 2 2 bT * (goodPolyEvalMatrix g 2 2 bT)⁻¹ :=
          (Matrix.mul_assoc _ _ _).symm
    _ = goodPolyEvalMatrix g 2 2 aT *
          Matrix.diagonal (fun q : Fin 2 × Fin 2 ↦ (![5, 15] : Fin 2 → ZMod 19) q.2) *
          (goodPolyEvalMatrix g 2 2 bT)⁻¹ := by rw [hmul]

/-- Explicit linear combinations for `lrcExampleMatrix` acting on the punctured parity evaluation
vectors at `c_{1,1} = 4` and `c_{1,2} = 9` over `ZMod 19`. -/
theorem lrcExampleMatrix_mulVec_parity :
    lrcExampleMatrix *ᵥ goodPolyEvalVec (X ^ 3 : (ZMod 19)[X]) 2 2 4 =
      (15 : ZMod 19) • goodPolyEvalVec (X ^ 3 : (ZMod 19)[X]) 2 2 4 -
        (7 : ZMod 19) • goodPolyEvalVec (X ^ 3 : (ZMod 19)[X]) 2 2 9 ∧
    lrcExampleMatrix *ᵥ goodPolyEvalVec (X ^ 3 : (ZMod 19)[X]) 2 2 9 =
      (11 : ZMod 19) • goodPolyEvalVec (X ^ 3 : (ZMod 19)[X]) 2 2 4 -
        (3 : ZMod 19) • goodPolyEvalVec (X ^ 3 : (ZMod 19)[X]) 2 2 9 := by
  constructor <;>
    (ext ⟨s, t⟩
     simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.sub_apply, Pi.smul_apply,
       smul_eq_mul, lrcExampleMatrix, lrcExampleIndexEquiv, lrcExampleMatrix4,
       goodPolyEvalVec_apply, Polynomial.eval_pow, Polynomial.eval_X]
     revert s t; decide)

/-- `lrcExampleMatrix` satisfies `IsLRCConversionMatrix (X ^ 3)` on `lrcExampleA`, `lrcExampleB`,
and `lrcExampleC` over `ZMod 19`. -/
theorem isLRCConversionMatrix_lrcExample :
    IsLRCConversionMatrix (X ^ 3 : (ZMod 19)[X]) lrcExampleA lrcExampleB lrcExampleC
      lrcExampleMatrix := by
  rw [lrcExampleMatrix_eq_lrcConversionMatrixOfEval]
  refine isLRCConversionMatrix_lrcConversionMatrixOfEval (by omega) (Polynomial.natDegree_X_pow 3)
    (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> decide)
    (by intro s; fin_cases s; decide)
    (by intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | decide)
    (by intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | decide)
    (by intro s₁ s₂ hne; fin_cases s₁; fin_cases s₂; exact absurd rfl hne)
    (by intro i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> decide)
    (by intro i s; fin_cases i <;> fin_cases s <;> decide)
    (by intro i s; fin_cases i <;> fin_cases s <;> decide)
    (by intro i j; simp only [Polynomial.eval_pow, Polynomial.eval_X, lrcExampleA]
        revert i j; decide)
    (by intro i j; simp only [Polynomial.eval_pow, Polynomial.eval_X, lrcExampleB]
        revert i j; decide)
    (by intro s j; simp only [Polynomial.eval_pow, Polynomial.eval_X, lrcExampleC]
        revert s j; decide)
    ⟨Matrix.diagonal ![1, 2],
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_diagonal]; decide),
      fun i ↦ by
        ext s j
        simp only [mdsVandermondeGen_apply, Matrix.diagonal_mul, lrcExampleA, lrcExampleB]
        revert i s j; decide⟩
    ⟨1, isUnit_one, by
      rw [Matrix.one_mul, lrcBlockVal_lrcExampleA, lrcBlockVal_lrcExampleB]
      ext s i; simp only [mdsVandermondeGen_apply]; revert s i; decide⟩

/-- Pointwise evaluation identities for `lrcPolyTransform` with `lrcExampleMatrix` on
`goodPolySubmodule (X ^ 3) 2 2` over `ZMod 19` across all information and punctured parity points.
-/
theorem eval_lrcPolyTransform_lrcExample
    (f : goodPolySubmodule (X ^ 3 : (ZMod 19)[X]) 2 2) :
    let hg : (X ^ 3 : (ZMod 19)[X]).natDegree = 2 + 1 := Polynomial.natDegree_X_pow 3
    (∀ (i : Fin 2) (j : Fin 3),
      (lrcPolyTransform hg lrcExampleMatrix f).1.eval (lrcExampleB i j) =
        (![5, 15] : Fin 2 → ZMod 19) i * f.1.eval (lrcExampleA i j)) ∧
    (lrcPolyTransform hg lrcExampleMatrix f).1.eval 4 = 15 * f.1.eval 4 - 7 * f.1.eval 9 ∧
    (lrcPolyTransform hg lrcExampleMatrix f).1.eval 9 = 11 * f.1.eval 4 - 3 * f.1.eval 9 := by
  intro hg
  obtain ⟨hinfo, -⟩ := isLRCConversionMatrix_iff.mp isLRCConversionMatrix_lrcExample
  obtain ⟨hc₄, hc₉⟩ := lrcExampleMatrix_mulVec_parity
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rw [eval_lrcPolyTransform, hinfo i j, lrcNodalRatio_lrcExample, dotProduct_smul, smul_eq_mul,
      goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg 2 f.2]
  · rw [eval_lrcPolyTransform, hc₄, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg 2 f.2,
      goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg 2 f.2]
  · rw [eval_lrcPolyTransform, hc₉, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg 2 f.2,
      goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg 2 f.2]

end Example3_1

end Papers.arxiv_2308_06802
