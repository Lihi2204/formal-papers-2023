module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Miller S. T. da Silva, "On the
   Extremality of the Tensor Product of Quantum Channels", arXiv:2305.05795 (v1),
   https://arxiv.org/abs/2305.05795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05795.QubitExtremeUnitary

/-!
# Extremality of Tensor Products of CPT, UCP, and UCPT Maps

Main theorems of Section 3 of `arXiv:2305.05795v1`:

1. **Extremality is preserved for CPT maps (Theorem 3.1)**: if $\varepsilon \in CPT(X, Y)$ and
   $\varepsilon' \in CPT(X', Y')$ are extreme, then $\varepsilon \otimes \varepsilon'$ is an
   extreme point of $CPT(X \otimes X', Y \otimes Y')$ (`kronecker_mem_extremePoints_cptSet`).
2. **Extremality is preserved for UCP maps (Theorem 3.2)**: if $\varepsilon \in UCP(X, Y)$ and
   $\varepsilon' \in UCP(X', Y')$ are extreme, then $\varepsilon \otimes \varepsilon'$ is an
   extreme point of $UCP(X \otimes X', Y \otimes Y')$ (`kronecker_mem_extremePoints_ucpSet`).
3. **Tensoring with a unitary channel preserves UCPT extremality (Proposition 3.3)**: for
   $\varepsilon \in UCPT(X)$ and a unitary channel $\mathcal{U} \in UCPT(Y)$ with $\dim Y > 0$,
   $\varepsilon$ is extreme in $UCPT(X)$ if and only if $\varepsilon \otimes \mathcal{U}$ is
   extreme in $UCPT(X \otimes Y)$ (`kronecker_unitary_mem_extremePoints_ucptEndSet_iff`).
4. **Qubit UCPT tensor extremality (Theorem 3.4)**: if $\dim X = 2$ or $\dim Y = 2$, the tensor
   product of extreme points of $UCPT(X)$ and $UCPT(Y)$ is an extreme point of
   $UCPT(X \otimes Y)$ (`kronecker_mem_extremePoints_ucptEndSet_of_card_eq_two`).
5. **Choi rank bound and failure of UCPT tensor extremality (Theorem 3.5)**: every extreme
   $\varepsilon \in UCPT(X)$ satisfies $CR(\varepsilon) \le \sqrt{2} \dim X$
   (`choiRank_le_sqrt_two_mul_card_of_mem_extremePoints_ucptEndSet`), and if two extreme UCPT
   maps satisfy $\sqrt[4]{2} \dim X < CR(\varepsilon)$ and $\sqrt[4]{2} \dim Y < CR(\varepsilon')$,
   then $\sqrt{2} \dim(X \otimes Y) < CR(\varepsilon \otimes \varepsilon')$ and
   $\varepsilon \otimes \varepsilon'$ is not an extreme point of $UCPT(X \otimes Y)$
   (`not_kronecker_mem_extremePoints_ucptEndSet_of_rpow_lt_choiRank`).

## Main declarations

- `kroneckerCLM`.
- `kronecker_mem_extremePoints_cptSet`.
- `kronecker_mem_extremePoints_ucpSet`.
- `kronecker_unitary_mem_extremePoints_ucptEndSet_iff`.
- `kronecker_mem_extremePoints_ucptEndSet_of_card_eq_two`.
- `choiRank_le_sqrt_two_mul_card_of_mem_extremePoints_ucptEndSet`.
- `not_kronecker_mem_extremePoints_ucptEndSet_of_rpow_lt_choiRank`.

## Source correspondence

Corresponds to
`on_the_extremality_of_the_tensor_product_of_quantum_channels.tex`
(`arXiv:2305.05795v1`), Section 3:
- `\label{theorem: extremality is preserved for cpt}`: `kronecker_mem_extremePoints_cptSet`.
- Theorem 3.2 (UCP extremality preservation): `kronecker_mem_extremePoints_ucpSet`.
- `\label{prop: tensor with unitary}`: `kronecker_unitary_mem_extremePoints_ucptEndSet_iff`.
- Theorem 3.4 (dimension 2 UCPT tensor extremality):
  `kronecker_mem_extremePoints_ucptEndSet_of_card_eq_two`.
- `\label{theorem: tensor product of ucpt need not be extreme}`:
  `choiRank_le_sqrt_two_mul_card_of_mem_extremePoints_ucptEndSet` and
  `not_kronecker_mem_extremePoints_ucptEndSet_of_rpow_lt_choiRank`.
-/

namespace Papers.arxiv_2305_05795

open scoped CStarAlgebra Matrix ComplexOrder Kronecker

/-! ### Kronecker tensor product of continuous linear maps on matrix algebras -/

section KroneckerCLM

/-- Kronecker tensor product $\Phi \otimes \Psi$ of continuous `ℂ`-linear maps on matrix
C⋆-algebras, characterized on matrix units by
$(\Phi \otimes \Psi)(E_{i_1, j_1} \otimes E_{i_2, j_2}) =
\Phi(E_{i_1, j_1}) \otimes \Psi(E_{i_2, j_2})$. -/
public noncomputable def kroneckerCLM {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype n₂]
    (Φ : CStarMatrix n₁ n₁ ℂ →L[ℂ] CStarMatrix k₁ k₁ ℂ)
    (Ψ : CStarMatrix n₂ n₂ ℂ →L[ℂ] CStarMatrix k₂ k₂ ℂ) :
    CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ →L[ℂ] CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ CStarMatrix.ofMatrix (Matrix.of fun a b ↦
        ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, X (i₁, i₂) (j₁, j₂) *
          Φ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
          Ψ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2)
      map_add' := fun X Y ↦ by
        ext a b
        simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        ext a b
        simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply,
          smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }

private theorem kroneckerCLM_eq_toContinuousLinearMap_kronecker {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    {Φ : CStarMatrix n₁ n₁ ℂ →L[ℂ] CStarMatrix k₁ k₁ ℂ}
    {Ψ : CStarMatrix n₂ n₂ ℂ →L[ℂ] CStarMatrix k₂ k₂ ℂ}
    {φ : CStarMatrix n₁ n₁ ℂ →CP CStarMatrix k₁ k₁ ℂ}
    {ψ : CStarMatrix n₂ n₂ ℂ →CP CStarMatrix k₂ k₂ ℂ}
    (hφ : φ.toLinearMap = Φ.toLinearMap) (hψ : ψ.toLinearMap = Ψ.toLinearMap) :
    kroneckerCLM Φ Ψ = LinearMap.toContinuousLinearMap (φ.kronecker ψ).toLinearMap := by
  ext X a b
  have h1 (Y : CStarMatrix n₁ n₁ ℂ) : Φ Y = φ Y :=
    (congrFun (congrArg DFunLike.coe hφ) Y).symm
  have h2 (Z : CStarMatrix n₂ n₂ ℂ) : Ψ Z = ψ Z :=
    (congrFun (congrArg DFunLike.coe hψ) Z).symm
  change (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, X (i₁, i₂) (j₁, j₂) *
      Φ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
      Ψ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2) =
    ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, X (i₁, i₂) (j₁, j₂) *
      φ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
      ψ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2
  simp only [h1, h2]

private theorem kroneckerCLM_stdBasis {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (Φ : CStarMatrix n₁ n₁ ℂ →L[ℂ] CStarMatrix k₁ k₁ ℂ)
    (Ψ : CStarMatrix n₂ n₂ ℂ →L[ℂ] CStarMatrix k₂ k₂ ℂ)
    (i : n₁ × n₂) (j : n₁ × n₂) :
    kroneckerCLM Φ Ψ (CStarMatrix.stdBasis i j) =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.stdBasis i.1 j.1)) ⊗ₖ
          CStarMatrix.ofMatrix.symm (Ψ (CStarMatrix.stdBasis i.2 j.2))) := by
  classical
  ext a b
  change (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, (CStarMatrix.stdBasis i j) (i₁, i₂) (j₁, j₂) *
      Φ (@CStarMatrix.stdBasis _ (Classical.decEq n₁) i₁ j₁) a.1 b.1 *
      Ψ (@CStarMatrix.stdBasis _ (Classical.decEq n₂) i₂ j₂) a.2 b.2) =
    (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.stdBasis i.1 j.1)) ⊗ₖ
      CStarMatrix.ofMatrix.symm (Ψ (CStarMatrix.stdBasis i.2 j.2))) a b
  rw [Finset.sum_eq_single i.1, Finset.sum_eq_single j.1, Finset.sum_eq_single i.2,
    Finset.sum_eq_single j.2]
  · simp only [CStarMatrix.stdBasis_apply, and_self, ↓reduceIte, one_mul,
      Matrix.kroneckerMap_apply, CStarMatrix.ofMatrix_symm_apply]
    congr 1
    · exact congrArg (fun d ↦ Φ (@CStarMatrix.stdBasis _ d i.1 j.1) a.1 b.1) (Subsingleton.elim _ _)
    · exact congrArg (fun d ↦ Ψ (@CStarMatrix.stdBasis _ d i.2 j.2) a.2 b.2) (Subsingleton.elim _ _)
  · intro j₂ _ hj₂
    simp only [CStarMatrix.stdBasis_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro h
    exact absurd (congrArg Prod.snd h.2) hj₂.symm
  · intro h; exact absurd (Finset.mem_univ j.2) h
  · intro i₂ _ hi₂
    refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
    simp only [CStarMatrix.stdBasis_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro h
    exact absurd (congrArg Prod.snd h.1) hi₂.symm
  · intro h; exact absurd (Finset.mem_univ i.2) h
  · intro j₁ _ hj₁
    refine Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
    simp only [CStarMatrix.stdBasis_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro h
    exact absurd (congrArg Prod.fst h.2) hj₁.symm
  · intro h; exact absurd (Finset.mem_univ j.1) h
  · intro i₁ _ hi₁
    refine Finset.sum_eq_zero fun j₁ _ ↦
      Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
    simp only [CStarMatrix.stdBasis_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro h
    exact absurd (congrArg Prod.fst h.1) hi₁.symm
  · intro h; exact absurd (Finset.mem_univ i.1) h

end KroneckerCLM

/-! ### Extremality is preserved for CPT maps (Theorem 3.1) -/

section MainTheorems

/-- Theorem 3.1 (`\label{theorem: extremality is preserved for cpt}`): if $\varepsilon$ is an
extreme point of $CPT(X, Y)$ and $\varepsilon'$ is an extreme point of $CPT(X', Y')$, then
$\varepsilon \otimes \varepsilon'$ is an extreme point of $CPT(X \otimes X', Y \otimes Y')$. -/
public theorem kronecker_mem_extremePoints_cptSet {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    {Φ : CStarMatrix n₁ n₁ ℂ →L[ℂ] CStarMatrix k₁ k₁ ℂ}
    {Ψ : CStarMatrix n₂ n₂ ℂ →L[ℂ] CStarMatrix k₂ k₂ ℂ}
    (hΦ : Φ ∈ (cptSet n₁ k₁).extremePoints ℝ)
    (hΨ : Ψ ∈ (cptSet n₂ k₂).extremePoints ℝ) :
    kroneckerCLM Φ Ψ ∈ (cptSet (n₁ × n₂) (k₁ × k₂)).extremePoints ℝ := by
  classical
  obtain ⟨φ, hφ_eq⟩ := hΦ.1
  obtain ⟨ψ, hψ_eq⟩ := hΨ.1
  obtain ⟨E, hE_li, hφ_kraus⟩ := exists_linearIndependent_schrodingerKraus φ.toCP
  obtain ⟨F, hF_li, hψ_kraus⟩ := exists_linearIndependent_schrodingerKraus ψ.toCP
  have hE_eq : Φ.toLinearMap = (CStarMatrix.schrodingerKrausMap E).toLinearMap :=
    hφ_eq.symm.trans (congrArg CompletelyPositiveMap.toLinearMap hφ_kraus)
  have hF_eq : Ψ.toLinearMap = (CStarMatrix.schrodingerKrausMap F).toLinearMap :=
    hψ_eq.symm.trans (congrArg CompletelyPositiveMap.toLinearMap hψ_kraus)
  let EF : Fin (choiRank φ.toCP) × Fin (choiRank ψ.toCP) →
      CStarMatrix (k₁ × k₂) (n₁ × n₂) ℂ :=
    fun p ↦ CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (E p.1) ⊗ₖ CStarMatrix.ofMatrix.symm (F p.2))
  have hEF_li : LinearIndependent ℂ EF := linearIndependent_kronecker hE_li hF_li
  have hkron_mem : kroneckerCLM Φ Ψ ∈ cptSet (n₁ × n₂) (k₁ × k₂) := by
    rw [kroneckerCLM_eq_toContinuousLinearMap_kronecker hφ_eq hψ_eq]
    exact kronecker_mem_cptSet
  have hEF_eq :
      (kroneckerCLM Φ Ψ).toLinearMap = (CStarMatrix.schrodingerKrausMap EF).toLinearMap := by
    rw [kroneckerCLM_eq_toContinuousLinearMap_kronecker hφ_eq hψ_eq]
    have hk1 : φ.toCP.kronecker ψ.toCP =
        (CStarMatrix.schrodingerKrausMap E).kronecker (CStarMatrix.schrodingerKrausMap F) :=
      congrArg₂ CompletelyPositiveMap.kronecker hφ_kraus hψ_kraus
    exact (congrArg CompletelyPositiveMap.toLinearMap hk1).trans
      (congrArg CompletelyPositiveMap.toLinearMap (kronecker_schrodingerKrausMap E F))
  rw [mem_extremePoints_cptSet_iff hΦ.1 hE_li hE_eq] at hΦ
  rw [mem_extremePoints_cptSet_iff hΨ.1 hF_li hF_eq] at hΨ
  rw [mem_extremePoints_cptSet_iff hkron_mem hEF_li hEF_eq]
  let vE : Fin (choiRank φ.toCP) × Fin (choiRank φ.toCP) → EuclideanSpace ℂ (n₁ × n₁) :=
    hsToEuclidean n₁ n₁ ∘ fun p ↦ (E p.1).conjTranspose * E p.2
  let vF : Fin (choiRank ψ.toCP) × Fin (choiRank ψ.toCP) → EuclideanSpace ℂ (n₂ × n₂) :=
    hsToEuclidean n₂ n₂ ∘ fun p ↦ (F p.1).conjTranspose * F p.2
  rw [← (hsToEuclidean n₁ n₁).toLinearMap.linearIndependent_iff
      (hsToEuclidean n₁ n₁).ker] at hΦ
  rw [← (hsToEuclidean n₂ n₂).toLinearMap.linearIndependent_iff
      (hsToEuclidean n₂ n₂).ker] at hΨ
  change LinearIndependent ℂ vE at hΦ
  change LinearIndependent ℂ vF at hΨ
  have hG_unit : IsUnit (Matrix.gram ℂ vE) :=
    (linearIndependent_iff_isUnit_gram vE).mp hΦ
  have hG'_unit : IsUnit (Matrix.gram ℂ vF) :=
    (linearIndependent_iff_isUnit_gram vF).mp hΨ
  let vEF : (Fin (choiRank φ.toCP) × Fin (choiRank ψ.toCP)) ×
      (Fin (choiRank φ.toCP) × Fin (choiRank ψ.toCP)) →
      EuclideanSpace ℂ ((n₁ × n₂) × (n₁ × n₂)) :=
    hsToEuclidean (n₁ × n₂) (n₁ × n₂) ∘ fun p ↦ (EF p.1).conjTranspose * EF p.2
  rw [← (hsToEuclidean (n₁ × n₂) (n₁ × n₂)).toLinearMap.linearIndependent_iff
      (hsToEuclidean (n₁ × n₂) (n₁ × n₂)).ker]
  change LinearIndependent ℂ vEF
  rw [linearIndependent_iff_isUnit_gram]
  let eIdx : (Fin (choiRank φ.toCP) × Fin (choiRank φ.toCP)) ×
      (Fin (choiRank ψ.toCP) × Fin (choiRank ψ.toCP)) ≃
      (Fin (choiRank φ.toCP) × Fin (choiRank ψ.toCP)) ×
      (Fin (choiRank φ.toCP) × Fin (choiRank ψ.toCP)) :=
    Equiv.prodProdProdComm _ _ _ _
  have hG''_eq : (Matrix.gram ℂ vEF).submatrix eIdx eIdx =
      Matrix.gram ℂ vE ⊗ₖ Matrix.gram ℂ vF := by
    have hgram := gram_hsToEuclidean_kronecker
      (fun p : Fin (choiRank φ.toCP) × Fin (choiRank φ.toCP) ↦ (E p.1).conjTranspose * E p.2)
      (fun q : Fin (choiRank ψ.toCP) × Fin (choiRank ψ.toCP) ↦ (F q.1).conjTranspose * F q.2)
    rw [← hgram]
    ext ⟨⟨s, s'⟩, ⟨t, t'⟩⟩ ⟨⟨s'', s'''⟩, ⟨t'', t'''⟩⟩
    simp only [Matrix.submatrix_apply, Matrix.gram_apply, vEF, Function.comp_apply,
      inner_hsToEuclidean, eIdx, Equiv.prodProdProdComm_apply]
    congr 1
    · apply CStarMatrix.ofMatrix.symm.injective
      change (CStarMatrix.ofMatrix.symm (E s) ⊗ₖ CStarMatrix.ofMatrix.symm (F t))ᴴ *
          (CStarMatrix.ofMatrix.symm (E s') ⊗ₖ CStarMatrix.ofMatrix.symm (F t')) =
        ((CStarMatrix.ofMatrix.symm (E s))ᴴ * CStarMatrix.ofMatrix.symm (E s')) ⊗ₖ
          ((CStarMatrix.ofMatrix.symm (F t))ᴴ * CStarMatrix.ofMatrix.symm (F t'))
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    · apply CStarMatrix.ofMatrix.symm.injective
      change (CStarMatrix.ofMatrix.symm (E s'') ⊗ₖ CStarMatrix.ofMatrix.symm (F t''))ᴴ *
          (CStarMatrix.ofMatrix.symm (E s''') ⊗ₖ CStarMatrix.ofMatrix.symm (F t''')) =
        ((CStarMatrix.ofMatrix.symm (E s''))ᴴ * CStarMatrix.ofMatrix.symm (E s''')) ⊗ₖ
          ((CStarMatrix.ofMatrix.symm (F t''))ᴴ * CStarMatrix.ofMatrix.symm (F t'''))
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [Matrix.isUnit_iff_isUnit_det] at hG_unit hG'_unit ⊢
  have hdet_sub : ((Matrix.gram ℂ vEF).submatrix eIdx eIdx).det = (Matrix.gram ℂ vEF).det :=
    Matrix.det_submatrix_equiv_self eIdx _
  rw [← hdet_sub, hG''_eq, Matrix.det_kronecker]
  exact IsUnit.mul (hG_unit.pow _) (hG'_unit.pow _)

/-! ### Extremality is preserved for UCP maps (Theorem 3.2) -/

private theorem linearDual_real_comb {a b : Type*} [Fintype a]
    (t₁ t₂ : ℝ)
    (f₁ f₂ : (CStarMatrix b b ℂ) →ₗ[ℂ] (CStarMatrix a a ℂ)) :
    linearDual (t₁ • f₁ + t₂ • f₂) = t₁ • linearDual f₁ + t₂ • linearDual f₂ := by
  classical
  ext X i j
  change (linearDual (t₁ • f₁ + t₂ • f₂) X) i j =
    (t₁ • linearDual f₁ X + t₂ • linearDual f₂ X) i j
  simp only [linearDual_apply, LinearMap.add_apply, LinearMap.smul_apply, CStarMatrix.add_mul,
    CStarMatrix.smul_mul, CStarMatrix.trace_add, CStarMatrix.trace_smul,
    CStarMatrix.add_apply, CStarMatrix.smul_apply, Complex.real_smul]

private theorem toDual_extreme_of_mem_extremePoints_ucpSet {a b : Type*}
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {Θ : CStarMatrix a a ℂ →L[ℂ] CStarMatrix b b ℂ}
    (hΘ : Θ ∈ (ucpSet a b).extremePoints ℝ) :
    LinearMap.toContinuousLinearMap (linearDual Θ.toLinearMap) ∈
      (cptSet b a).extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨(mem_ucpSet_iff_linearDual_mem_cptSet Θ).mp hΘ.1, ?_⟩
  rintro Ψ₁ hΨ₁ Ψ₂ hΨ₂ ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
  let Θ₁ := LinearMap.toContinuousLinearMap (linearDual Ψ₁.toLinearMap)
  let Θ₂ := LinearMap.toContinuousLinearMap (linearDual Ψ₂.toLinearMap)
  have hΘ₁ : Θ₁ ∈ ucpSet a b := by
    rw [mem_ucpSet_iff_linearDual_mem_cptSet]
    have hdd : LinearMap.toContinuousLinearMap (linearDual Θ₁.toLinearMap) = Ψ₁ := by
      ext X i j
      change linearDual (linearDual Ψ₁.toLinearMap) X i j = Ψ₁ X i j
      rw [linearDual_linearDual]
      rfl
    rwa [hdd]
  have hΘ₂ : Θ₂ ∈ ucpSet a b := by
    rw [mem_ucpSet_iff_linearDual_mem_cptSet]
    have hdd : LinearMap.toContinuousLinearMap (linearDual Θ₂.toLinearMap) = Ψ₂ := by
      ext X i j
      change linearDual (linearDual Ψ₂.toLinearMap) X i j = Ψ₂ X i j
      rw [linearDual_linearDual]
      rfl
    rwa [hdd]
  have hcomb_lin : t₁ • Ψ₁.toLinearMap + t₂ • Ψ₂.toLinearMap = linearDual Θ.toLinearMap := by
    ext Y p q
    exact congrArg (fun M : CStarMatrix a a ℂ ↦ M p q)
      (congrFun (congrArg DFunLike.coe hcomb) Y)
  have hcomb' : t₁ • Θ₁ + t₂ • Θ₂ = Θ := by
    ext X i j
    change (t₁ • linearDual Ψ₁.toLinearMap + t₂ • linearDual Ψ₂.toLinearMap) X i j = Θ X i j
    rw [← linearDual_real_comb, hcomb_lin, linearDual_linearDual]
    rfl
  have hseg := (mem_extremePoints.mp hΘ).2 Θ₁ hΘ₁ Θ₂ hΘ₂ ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb'⟩
  have hseg1_lin : linearDual Ψ₁.toLinearMap = Θ.toLinearMap := by
    ext Y p q
    exact congrArg (fun M : CStarMatrix b b ℂ ↦ M p q)
      (congrFun (congrArg DFunLike.coe hseg.1) Y)
  have hseg2_lin : linearDual Ψ₂.toLinearMap = Θ.toLinearMap := by
    ext Y p q
    exact congrArg (fun M : CStarMatrix b b ℂ ↦ M p q)
      (congrFun (congrArg DFunLike.coe hseg.2) Y)
  refine ⟨?_, ?_⟩
  · ext X i j
    have h2 := congrArg (fun f ↦ linearDual f X i j) hseg1_lin
    rw [linearDual_linearDual] at h2
    exact h2
  · ext X i j
    have h2 := congrArg (fun f ↦ linearDual f X i j) hseg2_lin
    rw [linearDual_linearDual] at h2
    exact h2

/-- Theorem 3.2 (Section 3.2 of `arXiv:2305.05795v1`): if $\varepsilon$ is an extreme point of
$UCP(X, Y)$ and $\varepsilon'$ is an extreme point of $UCP(X', Y')$, then
$\varepsilon \otimes \varepsilon'$ is an extreme point of $UCP(X \otimes X', Y \otimes Y')$. -/
public theorem kronecker_mem_extremePoints_ucpSet {n₁ k₁ n₂ k₂ : Type*}
    [Fintype n₁] [Fintype k₁] [Fintype n₂] [Fintype k₂]
    [DecidableEq n₁] [DecidableEq k₁] [DecidableEq n₂] [DecidableEq k₂]
    {Φ : CStarMatrix n₁ n₁ ℂ →L[ℂ] CStarMatrix k₁ k₁ ℂ}
    {Ψ : CStarMatrix n₂ n₂ ℂ →L[ℂ] CStarMatrix k₂ k₂ ℂ}
    (hΦ : Φ ∈ (ucpSet n₁ k₁).extremePoints ℝ)
    (hΨ : Ψ ∈ (ucpSet n₂ k₂).extremePoints ℝ) :
    kroneckerCLM Φ Ψ ∈ (ucpSet (n₁ × n₂) (k₁ × k₂)).extremePoints ℝ := by
  obtain ⟨φ, hφ_eq, hφ_one⟩ := hΦ.1
  obtain ⟨ψ, hψ_eq, hψ_one⟩ := hΨ.1
  have hdual_kron_ext :=
    kronecker_mem_extremePoints_cptSet
      (toDual_extreme_of_mem_extremePoints_ucpSet hΦ)
      (toDual_extreme_of_mem_extremePoints_ucpSet hΨ)
  have hdual_eq :
      kroneckerCLM
          (LinearMap.toContinuousLinearMap (linearDual Φ.toLinearMap))
          (LinearMap.toContinuousLinearMap (linearDual Ψ.toLinearMap)) =
        LinearMap.toContinuousLinearMap (linearDual (kroneckerCLM Φ Ψ).toLinearMap) := by
    have h3 : φ.dual.toLinearMap =
        (LinearMap.toContinuousLinearMap (linearDual Φ.toLinearMap)).toLinearMap := by
      change φ.dual.toLinearMap = linearDual Φ.toLinearMap
      rw [← hφ_eq, linearDual_toLinearMap]
    have h4 : ψ.dual.toLinearMap =
        (LinearMap.toContinuousLinearMap (linearDual Ψ.toLinearMap)).toLinearMap := by
      change ψ.dual.toLinearMap = linearDual Ψ.toLinearMap
      rw [← hψ_eq, linearDual_toLinearMap]
    rw [kroneckerCLM_eq_toContinuousLinearMap_kronecker h3 h4,
      kroneckerCLM_eq_toContinuousLinearMap_kronecker hφ_eq hψ_eq]
    ext X i j
    change (φ.dual.kronecker ψ.dual) X i j =
      linearDual (φ.kronecker ψ).toLinearMap X i j
    rw [linearDual_toLinearMap, dual_kronecker]
    rfl
  rw [hdual_eq] at hdual_kron_ext
  refine mem_extremePoints.mpr ⟨?_, ?_⟩
  · rw [kroneckerCLM_eq_toContinuousLinearMap_kronecker hφ_eq hψ_eq]
    exact kronecker_mem_ucpSet hφ_one hψ_one
  · rintro Θ₁ hΘ₁ Θ₂ hΘ₂ ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
    have hcomb_lin :
        t₁ • Θ₁.toLinearMap + t₂ • Θ₂.toLinearMap = (kroneckerCLM Φ Ψ).toLinearMap := by
      ext Y p q
      exact congrArg (fun M : CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ ↦ M p q)
        (congrFun (congrArg DFunLike.coe hcomb) Y)
    have hseg := (mem_extremePoints.mp hdual_kron_ext).2
      (LinearMap.toContinuousLinearMap (linearDual Θ₁.toLinearMap))
      ((mem_ucpSet_iff_linearDual_mem_cptSet Θ₁).mp hΘ₁)
      (LinearMap.toContinuousLinearMap (linearDual Θ₂.toLinearMap))
      ((mem_ucpSet_iff_linearDual_mem_cptSet Θ₂).mp hΘ₂)
      ⟨t₁, t₂, ht₁, ht₂, hsum, by
        ext X i j
        change (t₁ • linearDual Θ₁.toLinearMap + t₂ • linearDual Θ₂.toLinearMap) X i j =
          linearDual (kroneckerCLM Φ Ψ).toLinearMap X i j
        rw [← linearDual_real_comb, hcomb_lin]⟩
    have hseg1_lin : linearDual Θ₁.toLinearMap = linearDual (kroneckerCLM Φ Ψ).toLinearMap := by
      ext Y p q
      exact congrArg (fun M : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ ↦ M p q)
        (congrFun (congrArg DFunLike.coe hseg.1) Y)
    have hseg2_lin : linearDual Θ₂.toLinearMap = linearDual (kroneckerCLM Φ Ψ).toLinearMap := by
      ext Y p q
      exact congrArg (fun M : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ ↦ M p q)
        (congrFun (congrArg DFunLike.coe hseg.2) Y)
    refine ⟨?_, ?_⟩
    · ext X i j
      have h2 := congrArg (fun f ↦ linearDual f X i j) hseg1_lin
      rw [linearDual_linearDual, linearDual_linearDual] at h2
      exact h2
    · ext X i j
      have h2 := congrArg (fun f ↦ linearDual f X i j) hseg2_lin
      rw [linearDual_linearDual, linearDual_linearDual] at h2
      exact h2

/-! ### Tensoring with a unitary channel (Proposition 3.3 and Theorem 3.4) -/

private noncomputable def prodHsToEuclidean (k : Type*) :
    (CStarMatrix k k ℂ × CStarMatrix k k ℂ) ≃ₗ[ℂ]
      EuclideanSpace ℂ ((k × k) ⊕ (k × k)) where
  toFun P := WithLp.toLp 2 (Sum.elim (fun p ↦ P.1 p.1 p.2) (fun q ↦ P.2 q.1 q.2))
  invFun v :=
    (CStarMatrix.ofMatrix (Matrix.of fun i j ↦ v (Sum.inl (i, j))),
     CStarMatrix.ofMatrix (Matrix.of fun i j ↦ v (Sum.inr (i, j))))
  left_inv P := by ext i j <;> rfl
  right_inv v := by
    ext x
    rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
  map_add' P Q := by
    ext x
    rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
  map_smul' c P := by
    ext x
    rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

private theorem inner_prodHsToEuclidean {k : Type*} [Fintype k]
    (P Q : CStarMatrix k k ℂ × CStarMatrix k k ℂ) :
    inner ℂ (prodHsToEuclidean k P) (prodHsToEuclidean k Q) =
      hsInner P.1 Q.1 + hsInner P.2 Q.2 := by
  simp only [prodHsToEuclidean, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.inner_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    hsInner_eq_sum, Fintype.sum_prod_type, RCLike.inner_apply, starRingEnd_apply, mul_comm]

/-- Proposition 3.3 (`\label{prop: tensor with unitary}`): let $\varepsilon \in UCPT(X)$ and let
$\mathcal{U}(A) = U A U^\dagger$ be a unitary channel on $Y$ with $\dim Y > 0$. Then
$\varepsilon$ is an extreme point of $UCPT(X)$ if and only if $\varepsilon \otimes \mathcal{U}$
is an extreme point of $UCPT(X \otimes Y)$. -/
public theorem kronecker_unitary_mem_extremePoints_ucptEndSet_iff {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Nonempty m]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ}
    (hΦ : Φ ∈ ucptEndSet n)
    {U : CStarMatrix m m ℂ}
    (hU : CStarMatrix.ofMatrix.symm U ∈ Matrix.unitaryGroup m ℂ)
    {𝒰 : CStarMatrix m m ℂ →L[ℂ] CStarMatrix m m ℂ}
    (h𝒰 : ∀ Y : CStarMatrix m m ℂ, 𝒰 Y = U * Y * U.conjTranspose) :
    Φ ∈ (ucptEndSet n).extremePoints ℝ ↔
      kroneckerCLM Φ 𝒰 ∈ (ucptEndSet (n × m)).extremePoints ℝ := by
  classical
  have hUU : U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 := by
    have h1' : (CStarMatrix.ofMatrix.symm U)ᴴ * CStarMatrix.ofMatrix.symm U = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hU
    have h2' : CStarMatrix.ofMatrix.symm U * (CStarMatrix.ofMatrix.symm U)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hU
    refine ⟨?_, ?_⟩
    · ext i j; exact congrFun (congrFun h1' i) j
    · ext i j; exact congrFun (congrFun h2' i) j
  let krausU : Unit → CStarMatrix m m ℂ := fun _ ↦ U
  have h𝒰_eq : 𝒰.toLinearMap = (CStarMatrix.schrodingerKrausMap krausU).toLinearMap := by
    ext Y i j
    have h1 : (CStarMatrix.schrodingerKrausMap krausU) Y = U * Y * U.conjTranspose := by
      change ∑ u : Unit, krausU u * Y * (krausU u).conjTranspose = _
      simp [krausU]
    change 𝒰 Y i j = ((CStarMatrix.schrodingerKrausMap krausU) Y) i j
    rw [h𝒰 Y, h1]
  have h𝒰_mem : 𝒰 ∈ ucptEndSet m := by
    refine ⟨⟨CStarMatrix.schrodingerKrausMap krausU, h𝒰_eq.symm, ?_⟩, ?_⟩
    · simp [CStarMatrix.schrodingerKrausMap_apply, krausU, hUU.2]
    · rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving]
      refine ⟨⟨CStarMatrix.schrodingerKrausMap krausU, h𝒰_eq.symm⟩, ?_⟩
      rw [h𝒰_eq, QuantumInformation.isTracePreserving_schrodingerKrausMap_iff]
      simp [krausU, hUU.1]
  have hU_li : LinearIndependent ℂ krausU := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    rcases u with ⟨⟩
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, krausU] at hc
    have hU_ne : U ≠ 0 := by
      intro h0
      have h1 := hUU.1
      rw [h0] at h1
      simp only [CStarMatrix.conjTranspose_zero, zero_mul] at h1
      obtain ⟨m₀⟩ := ‹Nonempty m›
      have h00 := congrArg (fun M : CStarMatrix m m ℂ ↦ M m₀ m₀) h1
      simp at h00
    exact (smul_eq_zero.mp hc).resolve_right hU_ne
  obtain ⟨φ, hφ_eq, hφ_one⟩ := hΦ.1
  obtain ⟨E, hE_li, hφ_kraus⟩ := exists_linearIndependent_schrodingerKraus φ
  have hE_eq : Φ.toLinearMap = (CStarMatrix.schrodingerKrausMap E).toLinearMap :=
    hφ_eq.symm.trans (congrArg CompletelyPositiveMap.toLinearMap hφ_kraus)
  let EU : Fin (choiRank φ) × Unit → CStarMatrix (n × m) (n × m) ℂ :=
    fun p ↦ CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (E p.1) ⊗ₖ CStarMatrix.ofMatrix.symm (krausU p.2))
  have hEU_li : LinearIndependent ℂ EU := linearIndependent_kronecker hE_li hU_li
  have hΦ𝒰_mem : kroneckerCLM Φ 𝒰 ∈ ucptEndSet (n × m) := by
    obtain ⟨φc, hφc⟩ := hΦ.2
    obtain ⟨ψc, hψc⟩ := h𝒰_mem.2
    rw [kroneckerCLM_eq_toContinuousLinearMap_kronecker hφc hψc]
    exact kronecker_mem_ucptSet
      (by
        have h := congrFun (congrArg DFunLike.coe hφc) (1 : CStarMatrix n n ℂ)
        change φc 1 = Φ 1 at h
        rw [h]
        have h' := congrFun (congrArg DFunLike.coe hφ_eq) (1 : CStarMatrix n n ℂ)
        change φ 1 = Φ 1 at h'
        rw [← h', hφ_one])
      (by
        have h := congrFun (congrArg DFunLike.coe hψc) (1 : CStarMatrix m m ℂ)
        change ψc 1 = 𝒰 1 at h
        rw [h, h𝒰 1, mul_one, hUU.2])
  have hΦ𝒰_eq :
      (kroneckerCLM Φ 𝒰).toLinearMap = (CStarMatrix.schrodingerKrausMap EU).toLinearMap := by
    rw [kroneckerCLM_eq_toContinuousLinearMap_kronecker hφ_eq h𝒰_eq.symm]
    have hk1 : φ.kronecker (CStarMatrix.schrodingerKrausMap krausU) =
        (CStarMatrix.schrodingerKrausMap E).kronecker (CStarMatrix.schrodingerKrausMap krausU) :=
      congrArg (fun g : CStarMatrix n n ℂ →CP CStarMatrix n n ℂ ↦
        g.kronecker (CStarMatrix.schrodingerKrausMap krausU)) hφ_kraus
    exact (congrArg CompletelyPositiveMap.toLinearMap hk1).trans
      (congrArg CompletelyPositiveMap.toLinearMap (kronecker_schrodingerKrausMap E krausU))
  rw [mem_extremePoints_ucptEndSet_iff hΦ hE_li hE_eq,
    mem_extremePoints_ucptEndSet_iff hΦ𝒰_mem hEU_li hΦ𝒰_eq]
  let vE : Fin (choiRank φ) × Fin (choiRank φ) →
      EuclideanSpace ℂ ((n × n) ⊕ (n × n)) :=
    prodHsToEuclidean n ∘ fun p ↦ ((E p.1).conjTranspose * E p.2, E p.2 * (E p.1).conjTranspose)
  let vEU : (Fin (choiRank φ) × Unit) × (Fin (choiRank φ) × Unit) →
      EuclideanSpace ℂ (((n × m) × (n × m)) ⊕ ((n × m) × (n × m))) :=
    prodHsToEuclidean (n × m) ∘
      fun p ↦ ((EU p.1).conjTranspose * EU p.2, EU p.2 * (EU p.1).conjTranspose)
  rw [← (prodHsToEuclidean n).toLinearMap.linearIndependent_iff (prodHsToEuclidean n).ker,
    ← (prodHsToEuclidean (n × m)).toLinearMap.linearIndependent_iff
      (prodHsToEuclidean (n × m)).ker]
  change LinearIndependent ℂ vE ↔ LinearIndependent ℂ vEU
  rw [linearIndependent_iff_isUnit_gram vE, linearIndependent_iff_isUnit_gram vEU]
  let eIdx : Fin (choiRank φ) × Fin (choiRank φ) ≃
      (Fin (choiRank φ) × Unit) × (Fin (choiRank φ) × Unit) :=
    (Equiv.prodUnique (Fin (choiRank φ)) Unit).symm.prodCongr
      (Equiv.prodUnique (Fin (choiRank φ)) Unit).symm
  have hG_scale : (Matrix.gram ℂ vEU).submatrix eIdx eIdx =
      (Fintype.card m : ℂ) • Matrix.gram ℂ vE := by
    ext ⟨s, t⟩ ⟨s', t'⟩
    have hEU_left (a b : Fin (choiRank φ)) :
        (EU (a, ())).conjTranspose * EU (b, ()) =
          CStarMatrix.ofMatrix
            ((CStarMatrix.ofMatrix.symm ((E a).conjTranspose * E b)) ⊗ₖ
              (1 : Matrix m m ℂ)) := by
      apply CStarMatrix.ofMatrix.symm.injective
      change (CStarMatrix.ofMatrix.symm (E a) ⊗ₖ CStarMatrix.ofMatrix.symm U)ᴴ *
          (CStarMatrix.ofMatrix.symm (E b) ⊗ₖ CStarMatrix.ofMatrix.symm U) =
        ((CStarMatrix.ofMatrix.symm (E a))ᴴ * CStarMatrix.ofMatrix.symm (E b)) ⊗ₖ 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      have hU1 : (CStarMatrix.ofMatrix.symm U)ᴴ * CStarMatrix.ofMatrix.symm U = 1 :=
        congrArg CStarMatrix.ofMatrix.symm hUU.1
      rw [hU1]
    have hEU_right (a b : Fin (choiRank φ)) :
        EU (b, ()) * (EU (a, ())).conjTranspose =
          CStarMatrix.ofMatrix
            ((CStarMatrix.ofMatrix.symm (E b * (E a).conjTranspose)) ⊗ₖ
              (1 : Matrix m m ℂ)) := by
      apply CStarMatrix.ofMatrix.symm.injective
      change (CStarMatrix.ofMatrix.symm (E b) ⊗ₖ CStarMatrix.ofMatrix.symm U) *
          (CStarMatrix.ofMatrix.symm (E a) ⊗ₖ CStarMatrix.ofMatrix.symm U)ᴴ =
        (CStarMatrix.ofMatrix.symm (E b) * (CStarMatrix.ofMatrix.symm (E a))ᴴ) ⊗ₖ 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      have hU2 : CStarMatrix.ofMatrix.symm U * (CStarMatrix.ofMatrix.symm U)ᴴ = 1 :=
        congrArg CStarMatrix.ofMatrix.symm hUU.2
      rw [hU2]
    have h1_inner : hsInner (CStarMatrix.ofMatrix (1 : Matrix m m ℂ))
        (CStarMatrix.ofMatrix (1 : Matrix m m ℂ)) = (Fintype.card m : ℂ) := by
      change hsInner (1 : CStarMatrix m m ℂ) (1 : CStarMatrix m m ℂ) = (Fintype.card m : ℂ)
      simp [hsInner_def, CStarMatrix.trace_one]
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.gram_apply,
      vEU, vE, Function.comp_apply, inner_prodHsToEuclidean,
      eIdx, Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodUnique_symm_apply]
    rw [hEU_left s t, hEU_left s' t', hEU_right s t, hEU_right s' t',
      hsInner_kronecker, hsInner_kronecker, h1_inner]
    simp only [Equiv.apply_symm_apply]
    ring
  have hcard_ne : (Fintype.card m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have hdet_sub : ((Matrix.gram ℂ vEU).submatrix eIdx eIdx).det = (Matrix.gram ℂ vEU).det :=
    Matrix.det_submatrix_equiv_self eIdx _
  rw [← hdet_sub, hG_scale, Matrix.det_smul, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  exact ⟨fun h ↦ mul_ne_zero (pow_ne_zero _ hcard_ne) h, fun h ↦ (mul_ne_zero_iff.mp h).2⟩

/-- Star-algebra isomorphism swapping tensor factors on `CStarMatrix (n × m) (n × m) ℂ`. -/
private def swapCStarMatrix (n m : Type*) [Fintype n] [Fintype m] :
    CStarMatrix (n × m) (n × m) ℂ ≃⋆ₐ[ℂ] CStarMatrix (m × n) (m × n) ℂ where
  toFun X := CStarMatrix.ofMatrix (Matrix.of fun p q ↦ X (p.2, p.1) (q.2, q.1))
  invFun Y := CStarMatrix.ofMatrix (Matrix.of fun p q ↦ Y (p.2, p.1) (q.2, q.1))
  left_inv X := by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rfl
  right_inv Y := by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rfl
  map_mul' X Y := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  map_add' X Y := by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rfl
  map_smul' c X := by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rfl
  map_star' X := by ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rfl

/-- Block-level star-algebra isomorphism swapping the inner `(n × m)` tensor factors inside
`CStarMatrix (r × (n × m)) (r × (n × m)) ℂ`. -/
private def blockSwapCStarMatrix (r n m : Type*)
    [Fintype r] [Fintype n] [Fintype m] :
    CStarMatrix (r × (n × m)) (r × (n × m)) ℂ ≃⋆ₐ[ℂ]
      CStarMatrix (r × (m × n)) (r × (m × n)) ℂ where
  toFun X := CStarMatrix.ofMatrix (Matrix.of fun p q ↦ X (p.1, p.2.2, p.2.1) (q.1, q.2.2, q.2.1))
  invFun Y := CStarMatrix.ofMatrix (Matrix.of fun p q ↦ Y (p.1, p.2.2, p.2.1) (q.1, q.2.2, q.2.1))
  left_inv X := by ext ⟨k, i₁, i₂⟩ ⟨l, j₁, j₂⟩; rfl
  right_inv Y := by ext ⟨k, i₁, i₂⟩ ⟨l, j₁, j₂⟩; rfl
  map_mul' X Y := by
    ext ⟨k, i₁, i₂⟩ ⟨l, j₁, j₂⟩
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
  map_add' X Y := by ext ⟨k, i₁, i₂⟩ ⟨l, j₁, j₂⟩; rfl
  map_smul' c X := by ext ⟨k, i₁, i₂⟩ ⟨l, j₁, j₂⟩; rfl
  map_star' X := by ext ⟨k, i₁, i₂⟩ ⟨l, j₁, j₂⟩; rfl

private theorem starAlgEquiv_nonneg_iff {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (x : A) :
    0 ≤ e x ↔ 0 ≤ x := by
  have h := NonUnitalStarAlgHom.map_le_map_iff e e.injective (x := 0) (y := x)
  simpa using h

/-- Helper equivalence conjugating channels on `CStarMatrix (m × n)` by the tensor-factor swap
to channels on `CStarMatrix (n × m)`. -/
private noncomputable def swapChannelEquiv (n m : Type*)
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] :
    (CStarMatrix (m × n) (m × n) ℂ →L[ℂ] CStarMatrix (m × n) (m × n) ℂ) ≃ₗ[ℝ]
      (CStarMatrix (n × m) (n × m) ℂ →L[ℂ] CStarMatrix (n × m) (n × m) ℂ) :=
  let swapMat := swapCStarMatrix n m
  { toFun := fun Θ ↦
      LinearMap.toContinuousLinearMap
        ((AlgEquiv.toLinearMap swapMat.symm.toAlgEquiv).comp
          (Θ.toLinearMap.comp (AlgEquiv.toLinearMap swapMat.toAlgEquiv)))
    invFun := fun Θ ↦
      LinearMap.toContinuousLinearMap
        ((AlgEquiv.toLinearMap swapMat.toAlgEquiv).comp
          (Θ.toLinearMap.comp (AlgEquiv.toLinearMap swapMat.symm.toAlgEquiv)))
    map_add' := fun Θ₁ Θ₂ ↦ by ext X p q; rfl
    map_smul' := fun r Θ ↦ by ext X p q; rfl
    left_inv := fun Θ ↦ by ext X p q; rfl
    right_inv := fun Θ ↦ by ext X p q; rfl }

private theorem swapChannelEquiv_mem_ucptEndSet {a b : Type*}
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {Ξ : CStarMatrix (b × a) (b × a) ℂ →L[ℂ] CStarMatrix (b × a) (b × a) ℂ}
    (hΞ : Ξ ∈ ucptEndSet (b × a)) :
    swapChannelEquiv a b Ξ ∈ ucptEndSet (a × b) := by
  let swapMat := swapCStarMatrix a b
  obtain ⟨⟨φ, hφ_eq, hφ_one⟩, ⟨φc, hφc_eq⟩⟩ := hΞ
  let φ' : CStarMatrix (a × b) (a × b) ℂ →CP CStarMatrix (a × b) (a × b) ℂ :=
    { toLinearMap := (swapChannelEquiv a b Ξ).toLinearMap
      map_cstarMatrix_nonneg' := fun r M hM ↦ by
        have hM1 : 0 ≤ M.map (AlgEquiv.toLinearMap swapMat.toAlgEquiv) := by
          rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
          have heq :
              CStarMatrix.blockNonUnitalStarAlgEquiv
                (M.map (AlgEquiv.toLinearMap swapMat.toAlgEquiv)) =
              blockSwapCStarMatrix (Fin r) a b (CStarMatrix.blockNonUnitalStarAlgEquiv M) := by
            ext ⟨k₁, i₁, j₁⟩ ⟨k₂, i₂, j₂⟩; rfl
          rw [heq, starAlgEquiv_nonneg_iff, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
          exact hM
        have hM2 := φ.map_cstarMatrix_nonneg' r _ hM1
        have hM3 : 0 ≤ (M.map (AlgEquiv.toLinearMap swapMat.toAlgEquiv) |>.map φ.toLinearMap).map
            (AlgEquiv.toLinearMap swapMat.symm.toAlgEquiv) := by
          rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
          have heq :
              CStarMatrix.blockNonUnitalStarAlgEquiv
                ((M.map (AlgEquiv.toLinearMap swapMat.toAlgEquiv) |>.map φ.toLinearMap).map
                  (AlgEquiv.toLinearMap swapMat.symm.toAlgEquiv)) =
              blockSwapCStarMatrix (Fin r) b a
                (CStarMatrix.blockNonUnitalStarAlgEquiv
                  (M.map (AlgEquiv.toLinearMap swapMat.toAlgEquiv) |>.map φ.toLinearMap)) := by
            ext ⟨k₁, i₁, j₁⟩ ⟨k₂, i₂, j₂⟩; rfl
          rw [heq, starAlgEquiv_nonneg_iff, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
          exact hM2
        convert hM3 using 1
        ext u v i j
        exact congrArg (fun Y : CStarMatrix (b × a) (b × a) ℂ ↦ Y (i.2, i.1) (j.2, j.1))
          (congrFun (congrArg DFunLike.coe hφ_eq.symm) (swapMat (M u v))) }
  refine ⟨⟨φ', rfl, ?_⟩, ?_⟩
  · change swapChannelEquiv a b Ξ 1 = 1
    have h1 : swapMat (1 : CStarMatrix (a × b) (a × b) ℂ) = 1 := map_one swapMat
    have hΞ1 : Ξ 1 = 1 := by
      have h := congrFun (congrArg DFunLike.coe hφ_eq) (1 : CStarMatrix (b × a) (b × a) ℂ)
      change φ 1 = Ξ 1 at h
      rw [← h, hφ_one]
    change swapMat.symm (Ξ (swapMat 1)) = 1
    rw [h1, hΞ1, map_one]
  · rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving]
    refine ⟨⟨φ', rfl⟩, ?_⟩
    intro X
    change CStarMatrix.trace (swapMat.symm (Ξ (swapMat X))) = CStarMatrix.trace X
    have htr_symm (Y : CStarMatrix (b × a) (b × a) ℂ) :
        CStarMatrix.trace (swapMat.symm Y) = CStarMatrix.trace Y := by
      simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply]
      exact Fintype.sum_equiv (Equiv.prodComm a b) _ _ fun _ ↦ rfl
    have htr_map (Y : CStarMatrix (a × b) (a × b) ℂ) :
        CStarMatrix.trace (swapMat Y) = CStarMatrix.trace Y := by
      simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply]
      exact Fintype.sum_equiv (Equiv.prodComm b a) _ _ fun _ ↦ rfl
    have hΞ_tp : CStarMatrix.trace (Ξ (swapMat X)) = CStarMatrix.trace (swapMat X) := by
      have h := φc.isTracePreserving (swapMat X)
      change CStarMatrix.trace (φc.toCP.toLinearMap (swapMat X)) = _ at h
      rw [hφc_eq] at h
      exact h
    rw [htr_symm, hΞ_tp, htr_map]

/-- Theorem 3.4 (Section 3.3 of `arXiv:2305.05795v1`): if $\dim X = 2$ or $\dim Y = 2$,
then the tensor product of an extreme point of $UCPT(X)$ and an extreme point of $UCPT(Y)$
is an extreme point of $UCPT(X \otimes Y)$. -/
public theorem kronecker_mem_extremePoints_ucptEndSet_of_card_eq_two {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (hcard : Fintype.card n = 2 ∨ Fintype.card m = 2)
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ}
    {Ψ : CStarMatrix m m ℂ →L[ℂ] CStarMatrix m m ℂ}
    (hΦ : Φ ∈ (ucptEndSet n).extremePoints ℝ)
    (hΨ : Ψ ∈ (ucptEndSet m).extremePoints ℝ) :
    kroneckerCLM Φ Ψ ∈ (ucptEndSet (n × m)).extremePoints ℝ := by
  rcases hcard with hn | hm
  · have hn_ne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    by_cases hm_ne : Nonempty m
    · obtain ⟨U, hU, hΦ_act⟩ := exists_unitary_of_mem_extremePoints_ucptEndSet_card_two hn hΦ
      have hΨΦ := (kronecker_unitary_mem_extremePoints_ucptEndSet_iff hΨ.1 hU hΦ_act).mp hΨ
      let eSwap := swapChannelEquiv n m
      have hswap_mem_iff (Θ : CStarMatrix (m × n) (m × n) ℂ →L[ℂ] CStarMatrix (m × n) (m × n) ℂ) :
          eSwap Θ ∈ ucptEndSet (n × m) ↔ Θ ∈ ucptEndSet (m × n) := by
        refine ⟨fun he ↦ ?_, swapChannelEquiv_mem_ucptEndSet⟩
        have hback' : swapChannelEquiv m n (eSwap Θ) = Θ := by
          ext X p q
          rfl
        rw [← hback']
        exact swapChannelEquiv_mem_ucptEndSet he
      have hswap_apply : eSwap (kroneckerCLM Ψ Φ) = kroneckerCLM Φ Ψ := by
        ext X ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        rw [CStarMatrix.matrix_eq_sum_stdBasis X, map_sum, map_sum]
        simp only [CStarMatrix.sum_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, map_sum]
        simp only [CStarMatrix.sum_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_smul, map_smul]
        simp only [CStarMatrix.smul_apply, smul_eq_mul]
        congr 1
        have hswap_basis : swapCStarMatrix n m (CStarMatrix.stdBasis a b) =
            CStarMatrix.stdBasis (a.2, a.1) (b.2, b.1) := by
          ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
          change (CStarMatrix.stdBasis a b) (p₂, p₁) (q₂, q₁) =
            (CStarMatrix.stdBasis (a.2, a.1) (b.2, b.1)) (p₁, p₂) (q₁, q₂)
          simp only [CStarMatrix.stdBasis_apply, Prod.ext_iff]
          by_cases h1 : a.1 = p₂ <;> by_cases h2 : a.2 = p₁ <;>
            by_cases h3 : b.1 = q₂ <;> by_cases h4 : b.2 = q₁ <;>
            simp [h1, h2, h3, h4]
        change ((swapCStarMatrix n m).symm
          (kroneckerCLM Ψ Φ (swapCStarMatrix n m (CStarMatrix.stdBasis a b)))) (i₁, i₂) (j₁, j₂) =
          kroneckerCLM Φ Ψ (CStarMatrix.stdBasis a b) (i₁, i₂) (j₁, j₂)
        rw [hswap_basis, kroneckerCLM_stdBasis, kroneckerCLM_stdBasis]
        change (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (Ψ (CStarMatrix.stdBasis a.2 b.2)) ⊗ₖ
              CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.stdBasis a.1 b.1))))
            (i₂, i₁) (j₂, j₁) =
          (CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.stdBasis a.1 b.1)) ⊗ₖ
              CStarMatrix.ofMatrix.symm (Ψ (CStarMatrix.stdBasis a.2 b.2))))
            (i₁, i₂) (j₁, j₂)
        simp only [CStarMatrix.ofMatrix_apply, Matrix.kronecker_apply,
          CStarMatrix.ofMatrix_symm_apply]
        ring
      rw [← hswap_apply]
      refine mem_extremePoints.mpr ⟨(hswap_mem_iff _).mpr hΨΦ.1, ?_⟩
      rintro Θ₁ hΘ₁ Θ₂ hΘ₂ ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
      have hΘ₁' : swapChannelEquiv m n Θ₁ ∈ ucptEndSet (m × n) := by
        have h1 : eSwap (swapChannelEquiv m n Θ₁) = Θ₁ := by ext X p q; rfl
        exact (hswap_mem_iff _).mp (h1.symm ▸ hΘ₁)
      have hΘ₂' : swapChannelEquiv m n Θ₂ ∈ ucptEndSet (m × n) := by
        have h2 : eSwap (swapChannelEquiv m n Θ₂) = Θ₂ := by ext X p q; rfl
        exact (hswap_mem_iff _).mp (h2.symm ▸ hΘ₂)
      have hcomb' : t₁ • swapChannelEquiv m n Θ₁ + t₂ • swapChannelEquiv m n Θ₂ =
          kroneckerCLM Ψ Φ := by
        ext X p q
        exact congrArg (fun M : CStarMatrix (n × m) (n × m) ℂ ↦ M (p.2, p.1) (q.2, q.1))
          (congrFun (congrArg DFunLike.coe hcomb) (swapCStarMatrix m n X))
      have hseg := (mem_extremePoints.mp hΨΦ).2 _ hΘ₁' _ hΘ₂' ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb'⟩
      refine ⟨?_, ?_⟩
      · ext X p q
        exact congrArg (fun M : CStarMatrix (m × n) (m × n) ℂ ↦ M (p.2, p.1) (q.2, q.1))
          (congrFun (congrArg DFunLike.coe hseg.1) (swapCStarMatrix n m X))
      · ext X p q
        exact congrArg (fun M : CStarMatrix (m × n) (m × n) ℂ ↦ M (p.2, p.1) (q.2, q.1))
          (congrFun (congrArg DFunLike.coe hseg.2) (swapCStarMatrix n m X))
    · rw [not_nonempty_iff] at hm_ne
      refine mem_extremePoints.mpr ⟨?_, ?_⟩
      · obtain ⟨φu, hφu_eq, hφu_one⟩ := hΦ.1.1
        obtain ⟨φc, hφc⟩ := hΦ.1.2
        obtain ⟨ψc, hψc⟩ := hΨ.1.2
        rw [kroneckerCLM_eq_toContinuousLinearMap_kronecker hφc hψc]
        exact kronecker_mem_ucptSet
          (by
            have h := congrFun (congrArg DFunLike.coe hφc) (1 : CStarMatrix n n ℂ)
            change φc 1 = Φ 1 at h
            rw [h]
            have h' := congrFun (congrArg DFunLike.coe hφu_eq) (1 : CStarMatrix n n ℂ)
            change φu 1 = Φ 1 at h'
            rw [← h', hφu_one])
          (by ext i j; exact IsEmpty.elim' hm_ne i)
      · rintro Θ₁ _ Θ₂ _ _
        refine ⟨?_, ?_⟩ <;> { ext X p q; exact IsEmpty.elim' hm_ne p.2 }
  · have hm_ne : Nonempty m := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨U, hU, hΨ_act⟩ := exists_unitary_of_mem_extremePoints_ucptEndSet_card_two hm hΨ
    exact (kronecker_unitary_mem_extremePoints_ucptEndSet_iff hΦ.1 hU hΨ_act).mp hΦ

/-! ### Choi rank upper bound and counterexample criterion (Theorem 3.5) -/

/-- Section 3.3 (Choi rank bound for extreme UCPT maps): every extreme point $\varepsilon$ of
$UCPT(X)$ satisfies $CR(\varepsilon) \le \sqrt{2} \dim X$. -/
public theorem choiRank_le_sqrt_two_mul_card_of_mem_extremePoints_ucptEndSet {n : Type*}
    [Fintype n] [DecidableEq n]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ}
    (hΦ : Φ ∈ (ucptEndSet n).extremePoints ℝ)
    {φ : CStarMatrix n n ℂ →CP CStarMatrix n n ℂ}
    (hφ : φ.toLinearMap = Φ.toLinearMap) :
    (choiRank φ : ℝ) ≤ Real.sqrt 2 * Fintype.card n := by
  obtain ⟨E, hE_li, hφ_kraus⟩ := exists_linearIndependent_schrodingerKraus φ
  have hE_eq : Φ.toLinearMap = (CStarMatrix.schrodingerKrausMap E).toLinearMap :=
    hφ.symm.trans (congrArg CompletelyPositiveMap.toLinearMap hφ_kraus)
  have hli_pairs := (mem_extremePoints_ucptEndSet_iff hΦ.1 hE_li hE_eq).mp hΦ
  have hcard_le := hli_pairs.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Module.finrank_prod,
    LinearEquiv.finrank_eq (hsToEuclidean n n), finrank_euclideanSpace, Fintype.card_prod]
    at hcard_le
  have hsq : ((choiRank φ : ℝ)) ^ 2 ≤ (Real.sqrt 2 * Fintype.card n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hnat : ((choiRank φ * choiRank φ : ℕ) : ℝ) ≤
        ((Fintype.card n * Fintype.card n + Fintype.card n * Fintype.card n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard_le
    push_cast at hnat
    linarith
  have hnonneg : 0 ≤ Real.sqrt 2 * Fintype.card n := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) (choiRank φ)]

/-- Theorem 3.5 (`\label{theorem: tensor product of ucpt need not be extreme}`): if
$\varepsilon \in UCPT(X)$ and $\varepsilon' \in UCPT(Y)$ are extreme points with
$\sqrt[4]{2} \dim X < CR(\varepsilon)$ and $\sqrt[4]{2} \dim Y < CR(\varepsilon')$, then
$\sqrt{2} \dim(X \otimes Y) < CR(\varepsilon \otimes \varepsilon')$ and
$\varepsilon \otimes \varepsilon'$ is not an extreme point of $UCPT(X \otimes Y)$. -/
public theorem not_kronecker_mem_extremePoints_ucptEndSet_of_rpow_lt_choiRank {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ}
    {Ψ : CStarMatrix m m ℂ →L[ℂ] CStarMatrix m m ℂ}
    {φ : CStarMatrix n n ℂ →CP CStarMatrix n n ℂ}
    {ψ : CStarMatrix m m ℂ →CP CStarMatrix m m ℂ}
    (hφ : φ.toLinearMap = Φ.toLinearMap)
    (hψ : ψ.toLinearMap = Ψ.toLinearMap)
    (hCR_n : (2 : ℝ) ^ ((1 : ℝ) / 4) * Fintype.card n < choiRank φ)
    (hCR_m : (2 : ℝ) ^ ((1 : ℝ) / 4) * Fintype.card m < choiRank ψ) :
    Real.sqrt 2 * Fintype.card (n × m) < choiRank (φ.kronecker ψ) ∧
      kroneckerCLM Φ Ψ ∉ (ucptEndSet (n × m)).extremePoints ℝ := by
  have hsqrt_eq : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]
    norm_num
  have hlt : Real.sqrt 2 * Fintype.card (n × m) < choiRank (φ.kronecker ψ) := by
    rw [choiRank_kronecker, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, hsqrt_eq]
    have hpos1 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Fintype.card n := by positivity
    have hpos2 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Fintype.card m := by positivity
    have hmul := mul_lt_mul'' hCR_n hCR_m hpos1 hpos2
    linarith [show ((2 : ℝ) ^ ((1 : ℝ) / 4) * Fintype.card n) *
        ((2 : ℝ) ^ ((1 : ℝ) / 4) * Fintype.card m) =
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4) *
        ((Fintype.card n : ℝ) * Fintype.card m) by ring]
  refine ⟨hlt, fun hext ↦ ?_⟩
  have hkron_eq : (φ.kronecker ψ).toLinearMap = (kroneckerCLM Φ Ψ).toLinearMap := by
    rw [kroneckerCLM_eq_toContinuousLinearMap_kronecker hφ hψ]
    rfl
  have hle := choiRank_le_sqrt_two_mul_card_of_mem_extremePoints_ucptEndSet hext hkron_eq
  linarith

end MainTheorems

end Papers.arxiv_2305_05795
