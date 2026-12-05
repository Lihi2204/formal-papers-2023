module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymur Bavula, "The minimal primes of
   localizations of rings", arXiv:2312.17299 (arXiv:2312.17299v1),
   https://arxiv.org/abs/2312.17299v1, DOI: https://doi.org/10.1016/j.jpaa.2024.107776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Maps
public import Papers.arxiv_2312_17299.CenterLocalization

/-!
# Monoid-Algebra Model and Prime Quotients of $A_n$ and $A_\infty$ (`arXiv:2312.17299v1`)

Construction of Bavula's algebras $A_{m, n} = F_m \otimes_K P_n / (x_i z_i \mid i \in [n])$ from
Section 5 (, `main.tex:2784-2808`) of V. V. Bavula, *The minimal primes of
localizations of rings* (`arXiv:2312.17299v1`), their monoid-algebra quotient presentation
`bavulaGenAlgEquivMonoidAlgebraQuot`, injectivity of the polynomial inclusion
(`bavulaGenIncludeRightHom_injective`, `bavulaIncludeRightHom_injective`), and the completely prime
quotient isomorphisms $A / \mathfrak{p}_I \simeq F_{I^c} \otimes_K P_I$ ((2)).

## Main declarations

`bavulaRelIdeal`, `BavulaGenAlg`, `bavulaCenterCounterexampleAlg`, `bavulaExtraVarAlg`,
`bavulaGenIncludeLeftHom`, `bavulaGenIncludeRightHom`, `bavulaIncludeLeftHom`,
`bavulaIncludeRightHom`, `bavulaGenX`, `bavulaGenX_def`, `bavulaGenZ`, `bavulaGenZ_def`,
`bavulaGenX_mul_bavulaGenZ`, `bavulaGenIncludeRightHom_comm`, `bavulaGenIncludeRightHom_mem_center`,
`bavulaGenZ_mem_center`, `tensorFreeMvEquivMonoidAlgebra`, `instFiniteTypeBavulaGenAlg`,
`instIsDomainTensorFreeMv`, `wordRelIdeal`, `mem_wordRelIdeal_iff`,
`bavulaGenAlgEquivMonoidAlgebraQuot`, `bavulaGenIncludeRightHom_injective`,
`bavulaIncludeRightHom_injective`, `bavulaGenMinimalPrime`, `bavulaGenMinimalPrime_def`,
`bavulaMinimalPrime`, `bavulaGenQuotientMinimalPrimeEquiv`, `bavulaQuotientMinimalPrimeEquiv`,
`bavulaGenMinimalPrime_isCompletelyPrime`, `bavulaGenMinimalPrime_isPrime`,
`bavulaMinimalPrime_isCompletelyPrime`, `bavulaMinimalPrime_isPrime`.
-/

public noncomputable section
namespace Papers.arxiv_2312_17299
open scoped TensorProduct MonoidAlgebra

private lemma isDomain_of_ringEquiv {A B : Type*} [Ring A] [Ring B] [IsDomain B] (e : A ≃+* B) :
    IsDomain A :=
  @NoZeroDivisors.to_isDomain A _
    ⟨⟨e.symm 0, e.symm 1, fun h ↦ zero_ne_one (e.symm.injective h)⟩⟩ e.toMulEquiv.noZeroDivisors

section DefinitionsAndMonoidModel
/-- Defining two-sided relation ideal $(x_{\mathrm{emb}(i)} z_i \mid i \in \iota)$ in
$F_\alpha \otimes_K P_\iota$. -/
def bavulaRelIdeal (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) :
    TwoSidedIdeal (TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K)) :=
  TwoSidedIdeal.span {Algebra.TensorProduct.includeLeft (S := K) (FreeAlgebra.ι K (emb i)) *
    Algebra.TensorProduct.includeRight (MvPolynomial.X i) | i : ι}

/-- Generalized Bavula algebra $F_\alpha \otimes_K P_\iota / (x_{\mathrm{emb}(i)} z_i)$. -/
abbrev BavulaGenAlg (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) : Type _ :=
  (TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K)) ⧸ bavulaRelIdeal K α ι emb
/-- Bavula's algebra $A_\iota = F_\iota \otimes_K P_\iota / (x_i z_i)$. -/
abbrev bavulaCenterCounterexampleAlg (K : Type*) [Field K] (ι : Type*) : Type _ :=
  BavulaGenAlg K ι ι id
/-- Extra-variable variant $F_{\mathrm{Fin}\,2 \oplus \iota} \otimes_K P_\iota / (x_i z_i)$. -/
abbrev bavulaExtraVarAlg (K : Type*) [Field K] (ι : Type*) : Type _ :=
  BavulaGenAlg K (Fin 2 ⊕ ι) ι Sum.inr

/-- Left inclusion $F_\alpha \to A$ into `BavulaGenAlg K α ι emb`. -/
def bavulaGenIncludeLeftHom (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) :
    FreeAlgebra K α →+* BavulaGenAlg K α ι emb :=
  (TwoSidedIdeal.Quotient.mkRingHom (bavulaRelIdeal K α ι emb)).comp
    Algebra.TensorProduct.includeLeftRingHom
/-- Right inclusion $P_\iota \to A$ into `BavulaGenAlg K α ι emb`. -/
def bavulaGenIncludeRightHom (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) :
    MvPolynomial ι K →+* BavulaGenAlg K α ι emb :=
  (TwoSidedIdeal.Quotient.mkRingHom (bavulaRelIdeal K α ι emb)).comp
    (Algebra.TensorProduct.includeRight (R := K) (A := FreeAlgebra K α)
      (B := MvPolynomial ι K)).toRingHom
/-- Left inclusion $F_\iota \to A_\iota$. -/
abbrev bavulaIncludeLeftHom (K : Type*) [Field K] (ι : Type*) :
    FreeAlgebra K ι →+* bavulaCenterCounterexampleAlg K ι := bavulaGenIncludeLeftHom K ι ι id
/-- Right inclusion $P_\iota \to A_\iota$. -/
abbrev bavulaIncludeRightHom (K : Type*) [Field K] (ι : Type*) :
    MvPolynomial ι K →+* bavulaCenterCounterexampleAlg K ι := bavulaGenIncludeRightHom K ι ι id
/-- Generator $x_a \in A$ corresponding to $a \in \alpha$. -/
def bavulaGenX (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) (a : α) :
    BavulaGenAlg K α ι emb := bavulaGenIncludeLeftHom K α ι emb (FreeAlgebra.ι K a)
theorem bavulaGenX_def (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) (a : α) :
    bavulaGenX K α ι emb a = bavulaGenIncludeLeftHom K α ι emb (FreeAlgebra.ι K a) := by
  unfold bavulaGenX; rfl
/-- Central generator $z_i \in A$ corresponding to $i \in \iota$. -/
def bavulaGenZ (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) (i : ι) :
    BavulaGenAlg K α ι emb := bavulaGenIncludeRightHom K α ι emb (MvPolynomial.X i)
theorem bavulaGenZ_def (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) (i : ι) :
    bavulaGenZ K α ι emb i = bavulaGenIncludeRightHom K α ι emb (MvPolynomial.X i) := by
  unfold bavulaGenZ; rfl

/-- Canonical `K`-algebra structure on `BavulaGenAlg K α ι emb`. -/
scoped instance instAlgebraBavulaGenAlg (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) :
    Algebra K (BavulaGenAlg K α ι emb) :=
  ((TwoSidedIdeal.Quotient.mkRingHom (bavulaRelIdeal K α ι emb)).comp
    (algebraMap K (TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K)))).toAlgebra' fun c x ↦ by
    obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (bavulaRelIdeal K α ι emb) x
    simp only [RingHom.comp_apply]
    rw [← TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, ← map_mul, Algebra.commutes]

section BasicRelations
variable {K : Type*} [Field K] {α ι : Type*} {emb : ι → α}
theorem bavulaGenX_mul_bavulaGenZ (i : ι) :
    bavulaGenX K α ι emb (emb i) * bavulaGenZ K α ι emb i = 0 := by
  unfold bavulaGenX bavulaGenZ bavulaGenIncludeLeftHom bavulaGenIncludeRightHom
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem, bavulaRelIdeal]
  exact TwoSidedIdeal.subset_span ⟨i, rfl⟩
theorem bavulaGenIncludeRightHom_comm (p : MvPolynomial ι K) (x : BavulaGenAlg K α ι emb) :
    bavulaGenIncludeRightHom K α ι emb p * x = x * bavulaGenIncludeRightHom K α ι emb p := by
  obtain ⟨t, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (bavulaRelIdeal K α ι emb) x
  unfold bavulaGenIncludeRightHom
  rw [RingHom.comp_apply, ← TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, ← map_mul]; congr 1
  refine TensorProduct.inductionOn t (fun u q ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, h₁, h₂])
  change ((1 : FreeAlgebra K α) ⊗ₜ[K] p) * (u ⊗ₜ[K] q) = (u ⊗ₜ[K] q) * (1 ⊗ₜ[K] p)
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, mul_comm p q]
theorem bavulaGenIncludeRightHom_mem_center (p : MvPolynomial ι K) :
    bavulaGenIncludeRightHom K α ι emb p ∈ Subring.center (BavulaGenAlg K α ι emb) :=
  Subring.mem_center_iff.mpr fun x ↦ (bavulaGenIncludeRightHom_comm p x).symm
theorem bavulaGenZ_mem_center (i : ι) :
    bavulaGenZ K α ι emb i ∈ Subring.center (BavulaGenAlg K α ι emb) :=
  bavulaGenIncludeRightHom_mem_center (MvPolynomial.X i)
end BasicRelations

/-- Canonical `K`-algebra equivalence
$(F_\alpha \otimes_K P_\iota) \simeq_K P_\iota[\mathrm{FreeMonoid}\,\alpha]$. -/
def tensorFreeMvEquivMonoidAlgebra (K : Type*) [Field K] (α ι : Type*) :
    TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K) ≃ₐ[K]
      (MvPolynomial ι K)[FreeMonoid α] :=
  let φ : TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K) →ₐ[K]
      (MvPolynomial ι K)[FreeMonoid α] :=
    Algebra.TensorProduct.lift
      (FreeAlgebra.lift K fun a ↦ MonoidAlgebra.of (MvPolynomial ι K) (FreeMonoid α) (.of a))
      ((MonoidAlgebra.singleOneAlgHom :
        MvPolynomial ι K →ₐ[MvPolynomial ι K] (MvPolynomial ι K)[FreeMonoid α]).restrictScalars K)
      (fun _ p ↦ (Algebra.commutes p _).symm)
  let ψ : (MvPolynomial ι K)[FreeMonoid α] →ₐ[K]
      TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K) :=
    MonoidAlgebra.liftNCAlgHom Algebra.TensorProduct.includeRight
      (FreeMonoid.lift fun a ↦ Algebra.TensorProduct.includeLeft (S := K) (FreeAlgebra.ι K a))
      (fun p w ↦ by
        have hw : ∀ l : List α, Commute ((1 : FreeAlgebra K α) ⊗ₜ[K] p)
            ((FreeMonoid.lift fun a ↦ Algebra.TensorProduct.includeLeft (R := K) (S := K)
              (A := FreeAlgebra K α) (B := MvPolynomial ι K) (FreeAlgebra.ι K a))
              (FreeMonoid.ofList l)) := fun l ↦ by
          induction l with
          | nil => change Commute _ ((FreeMonoid.lift _) 1); rw [map_one]; exact Commute.one_right _
          | cons a l ih =>
            change Commute _ ((FreeMonoid.lift _) (FreeMonoid.of a * FreeMonoid.ofList l))
            rw [map_mul, FreeMonoid.lift_eval_of]; refine Commute.mul_right ?_ ih
            rw [Commute, SemiconjBy, Algebra.TensorProduct.includeLeft_apply,
              Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              one_mul, mul_one, mul_one, one_mul]
        simpa [FreeMonoid.ofList_toList] using hw w.toList)
  AlgEquiv.ofAlgHom φ ψ
    (MonoidAlgebra.algHom_ext
      (fun w ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        have hw : ∀ l : List α, φ (ψ (MonoidAlgebra.single (FreeMonoid.ofList l) 1)) =
            MonoidAlgebra.single (FreeMonoid.ofList l) 1 := fun l ↦ by
          induction l with
          | nil => change φ (ψ 1) = 1; rw [map_one, map_one]
          | cons a l ih =>
            have hmul : MonoidAlgebra.single (FreeMonoid.ofList (a :: l)) (1 : MvPolynomial ι K) =
                MonoidAlgebra.single (FreeMonoid.of a) 1 *
                  MonoidAlgebra.single (FreeMonoid.ofList l) 1 := by
              change MonoidAlgebra.single (FreeMonoid.of a * FreeMonoid.ofList l) 1 = _
              rw [MonoidAlgebra.single_mul_single, mul_one]
            rw [hmul, map_mul, map_mul, ih]; congr 1
            have hψ : ψ (MonoidAlgebra.single (FreeMonoid.of a) 1) =
                Algebra.TensorProduct.includeLeft (S := K) (FreeAlgebra.ι K a) := by
              change MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single (FreeMonoid.of a) 1) = _
              rw [MonoidAlgebra.liftNC_single, FreeMonoid.lift_eval_of]
              change Algebra.TensorProduct.includeRight 1 * _ = _
              rw [map_one, one_mul]
            rw [hψ]; simp [φ, MonoidAlgebra.of_apply]
        simpa [FreeMonoid.ofList_toList] using hw w.toList)
      (MvPolynomial.algHom_ext fun i ↦ by
        change φ (ψ (MonoidAlgebra.single 1 (MvPolynomial.X i))) =
          MonoidAlgebra.single 1 (MvPolynomial.X i)
        have hψ : ψ (MonoidAlgebra.single 1 (MvPolynomial.X i)) =
            Algebra.TensorProduct.includeRight (MvPolynomial.X i) := by
          change MonoidAlgebra.liftNC _ _ (MonoidAlgebra.single 1 (MvPolynomial.X i)) = _
          rw [MonoidAlgebra.liftNC_single, map_one, mul_one]; rfl
        rw [hψ]; simp [φ]))
    (Algebra.TensorProduct.ext
      (FreeAlgebra.hom_ext <| funext fun a ↦ by
        change ψ (φ (FreeAlgebra.ι K a ⊗ₜ[K] 1)) = FreeAlgebra.ι K a ⊗ₜ[K] 1
        have hφ : φ (FreeAlgebra.ι K a ⊗ₜ[K] 1) = MonoidAlgebra.single (FreeMonoid.of a) 1 := by
          simp [φ, MonoidAlgebra.of_apply]
        rw [hφ]; change MonoidAlgebra.liftNC _ _ _ = _
        rw [MonoidAlgebra.liftNC_single, FreeMonoid.lift_eval_of]
        change Algebra.TensorProduct.includeRight 1 * _ = _; rw [map_one, one_mul]; rfl)
      (MvPolynomial.algHom_ext fun i ↦ by
        change ψ (φ (1 ⊗ₜ[K] MvPolynomial.X i)) = 1 ⊗ₜ[K] MvPolynomial.X i
        have hφ : φ (1 ⊗ₜ[K] MvPolynomial.X i) = MonoidAlgebra.single 1 (MvPolynomial.X i) := by
          simp [φ]
        rw [hφ]; change MonoidAlgebra.liftNC _ _ _ = _
        rw [MonoidAlgebra.liftNC_single, map_one, mul_one]; rfl))

private lemma tensorFreeMvEquiv_includeLeft_ι {K : Type*} [Field K] {α ι : Type*} (a : α) :
    tensorFreeMvEquivMonoidAlgebra K α ι
      (Algebra.TensorProduct.includeLeft (S := K) (FreeAlgebra.ι K a)) =
      MonoidAlgebra.single (FreeMonoid.of a) 1 := by
  simp [tensorFreeMvEquivMonoidAlgebra, MonoidAlgebra.of_apply]

private lemma tensorFreeMvEquiv_includeRight {K : Type*} [Field K] {α ι : Type*}
    (p : MvPolynomial ι K) :
    tensorFreeMvEquivMonoidAlgebra K α ι (Algebra.TensorProduct.includeRight p) =
      MonoidAlgebra.single 1 p := by
  simp [tensorFreeMvEquivMonoidAlgebra]

/-- `BavulaGenAlg K α ι emb` is finitely generated over `K` whenever `α` and `ι` are finite. -/
scoped instance instFiniteTypeBavulaGenAlg (K : Type*) [Field K] (α ι : Type*) (emb : ι → α)
    [Finite α] [Finite ι] : Algebra.FiniteType K (BavulaGenAlg K α ι emb) := by
  let πAlg : TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K) →ₐ[K] BavulaGenAlg K α ι emb :=
    { TwoSidedIdeal.Quotient.mkRingHom (bavulaRelIdeal K α ι emb) with commutes' := fun _ ↦ rfl }
  let fFree : FreeAlgebra (MvPolynomial ι K) α →ₐ[K]
      TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K) :=
    (tensorFreeMvEquivMonoidAlgebra K α ι).symm.toAlgHom.comp
      ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := MvPolynomial ι K)
        (X := α)).toAlgHom.restrictScalars K)
  refine Algebra.FiniteType.of_surjective (πAlg.comp fFree) ?_
  have hπ : Function.Surjective πAlg := fun x ↦ by
    obtain ⟨t, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ x
    exact ⟨t, congr_fun (TwoSidedIdeal.Quotient.coe_mkRingHom _) t⟩
  exact hπ.comp ((tensorFreeMvEquivMonoidAlgebra K α ι).symm.surjective.comp
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := MvPolynomial ι K) (X := α)).surjective)

/-- Every tensor product $F_\alpha \otimes_K P_\iota$ over a field $K$ is a domain. -/
scoped instance instIsDomainTensorFreeMv (K : Type*) [Field K] (α ι : Type*) :
    IsDomain (TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K)) :=
  isDomain_of_ringEquiv <| (tensorFreeMvEquivMonoidAlgebra K α ι).toRingEquiv.trans
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := MvPolynomial ι K) (X := α)).symm.toRingEquiv

/-- Explicit coefficient-level relation ideal in $P_\iota[\mathrm{FreeMonoid}\,\alpha]$. -/
def wordRelIdeal (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) :
    TwoSidedIdeal ((MvPolynomial ι K)[FreeMonoid α]) :=
  TwoSidedIdeal.mk'
    {b | ∀ w : FreeMonoid α, b.coeff w ∈ Ideal.span (MvPolynomial.X '' {i : ι | emb i ∈ w.toList})}
    (fun _ ↦ by simp) (fun hx hy w ↦ Submodule.add_mem _ (hx w) (hy w))
    (fun hx w ↦ Submodule.neg_mem _ (hx w))
    (fun a {x} hx w ↦ by
      classical
      rw [MonoidAlgebra.coeff_mul]
      refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦ ?_
      dsimp only; split_ifs with huv
      · refine Ideal.mul_mem_left _ _ (Ideal.span_mono (fun _ hp ↦ ?_) (hx v))
        rcases hp with ⟨i, hi, rfl⟩
        exact ⟨i, by rw [← huv, FreeMonoid.toList_mul]; exact List.mem_append_right _ hi, rfl⟩
      · exact Submodule.zero_mem _)
    (fun {x} a hx w ↦ by
      classical
      rw [MonoidAlgebra.coeff_mul]
      refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦ ?_
      dsimp only; split_ifs with huv
      · refine Ideal.mul_mem_right _ _ (Ideal.span_mono (fun _ hp ↦ ?_) (hx u))
        rcases hp with ⟨i, hi, rfl⟩
        exact ⟨i, by rw [← huv, FreeMonoid.toList_mul]; exact List.mem_append_left _ hi, rfl⟩
      · exact Submodule.zero_mem _)

@[simp] theorem mem_wordRelIdeal_iff {K : Type*} [Field K] {α ι : Type*} {emb : ι → α}
    {b : (MvPolynomial ι K)[FreeMonoid α]} :
    b ∈ wordRelIdeal K α ι emb ↔ ∀ w : FreeMonoid α,
      b.coeff w ∈ Ideal.span (MvPolynomial.X '' {i : ι | emb i ∈ w.toList}) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ b

private lemma map_bavulaRelIdeal_eq_wordRelIdeal {K : Type*} [Field K] {α ι : Type*}
    {emb : ι → α} :
    (bavulaRelIdeal K α ι emb).map (tensorFreeMvEquivMonoidAlgebra K α ι) =
      wordRelIdeal K α ι emb := by
  let e := tensorFreeMvEquivMonoidAlgebra K α ι
  have hgen : ∀ i : ι, e (Algebra.TensorProduct.includeLeft (S := K) (FreeAlgebra.ι K (emb i)) *
      Algebra.TensorProduct.includeRight (MvPolynomial.X i)) =
      MonoidAlgebra.single (FreeMonoid.of (emb i)) (MvPolynomial.X i) := fun i ↦ by
    rw [map_mul, tensorFreeMvEquiv_includeLeft_ι, tensorFreeMvEquiv_includeRight]; simp
  have hsub : bavulaRelIdeal K α ι emb ≤ (wordRelIdeal K α ι emb).comap e := by
    unfold bavulaRelIdeal; rw [TwoSidedIdeal.span_le]
    rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]
    change e _ ∈ wordRelIdeal K α ι emb; rw [hgen i, mem_wordRelIdeal_iff]; intro w
    classical
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hw
    · subst hw; exact Ideal.subset_span ⟨i, by simp, rfl⟩
    · exact Submodule.zero_mem _
  refine le_antisymm (by
    rw [TwoSidedIdeal.map, TwoSidedIdeal.span_le]; rintro _ ⟨t, ht, rfl⟩
    have hmem := hsub ht; rwa [SetLike.mem_coe, ← TwoSidedIdeal.mem_comap]) fun b hb ↦ ?_
  have hsingle : ∀ (w : FreeMonoid α) (p : MvPolynomial ι K),
      p ∈ Ideal.span (MvPolynomial.X '' {i : ι | emb i ∈ w.toList}) →
      MonoidAlgebra.single w p ∈ (bavulaRelIdeal K α ι emb).map e := fun w p hp ↦ by
    refine Submodule.span_induction (hx := hp) (fun _ hx ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [MonoidAlgebra.single_add]; exact add_mem h₁ h₂)
      (fun q p' _ h₁ ↦ by
        rw [smul_eq_mul, show MonoidAlgebra.single w (q * p') =
          MonoidAlgebra.single 1 q * MonoidAlgebra.single w p' by simp]
        exact TwoSidedIdeal.mul_mem_left _ _ _ h₁)
    rcases hx with ⟨i, hi, rfl⟩
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hi
    have hw : w = FreeMonoid.ofList l₁ * FreeMonoid.of (emb i) * FreeMonoid.ofList l₂ := by
      have hEq : w.toList =
          (FreeMonoid.ofList l₁ * FreeMonoid.of (emb i) * FreeMonoid.ofList l₂).toList := by
        simp [hl, FreeMonoid.toList_mul, List.append_assoc]
      have h := congr_arg FreeMonoid.ofList hEq
      rwa [FreeMonoid.ofList_toList, FreeMonoid.ofList_toList] at h
    rw [hw, show MonoidAlgebra.single
      (FreeMonoid.ofList l₁ * FreeMonoid.of (emb i) * FreeMonoid.ofList l₂)
      (MvPolynomial.X i : MvPolynomial ι K) = MonoidAlgebra.single (FreeMonoid.ofList l₁) 1 *
        MonoidAlgebra.single (FreeMonoid.of (emb i)) (MvPolynomial.X i) *
        MonoidAlgebra.single (FreeMonoid.ofList l₂) 1 by simp [mul_assoc], ← hgen i]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
      (TwoSidedIdeal.subset_span ⟨_, TwoSidedIdeal.subset_span ⟨i, rfl⟩, rfl⟩))
  rw [← MonoidAlgebra.sum_coeff_single b, Finsupp.sum]
  exact sum_mem fun w _ ↦ hsingle w (b.coeff w) (mem_wordRelIdeal_iff.mp hb w)

/-- Canonical ring isomorphism `BavulaGenAlg K α ι emb ≃+* P_ι[FreeMonoid α] ⧸ wordRelIdeal`. -/
def bavulaGenAlgEquivMonoidAlgebraQuot (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) :
    BavulaGenAlg K α ι emb ≃+* ((MvPolynomial ι K)[FreeMonoid α] ⧸ wordRelIdeal K α ι emb) :=
  let e := (tensorFreeMvEquivMonoidAlgebra K α ι).toRingEquiv
  let π₂ := TwoSidedIdeal.Quotient.mkRingHom (wordRelIdeal K α ι emb)
  let π₁ := TwoSidedIdeal.Quotient.mkRingHom (bavulaRelIdeal K α ι emb)
  { quotientLiftRingHom (bavulaRelIdeal K α ι emb) (π₂.comp e.toRingHom) (fun t ht ↦ by
      rw [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← map_bavulaRelIdeal_eq_wordRelIdeal]
      exact TwoSidedIdeal.subset_span ⟨t, ht, rfl⟩) with
    invFun := quotientLiftRingHom (wordRelIdeal K α ι emb) (π₁.comp e.symm.toRingHom) (fun b hb ↦ by
      rw [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      rw [← map_bavulaRelIdeal_eq_wordRelIdeal] at hb
      have hle : (bavulaRelIdeal K α ι emb).map e ≤ (bavulaRelIdeal K α ι emb).comap e.symm := by
        rw [TwoSidedIdeal.map, TwoSidedIdeal.span_le]
        rintro _ ⟨t, ht, rfl⟩; rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap]; simpa [e] using ht
      have hmem := hle hb; rwa [TwoSidedIdeal.mem_comap] at hmem)
    left_inv := fun x ↦ by
      obtain ⟨t, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ x
      simp [π₁, π₂, TwoSidedIdeal.Quotient.coe_mkRingHom]
    right_inv := fun y ↦ by
      obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ y
      simp [π₁, π₂, TwoSidedIdeal.Quotient.coe_mkRingHom] }

@[simp] theorem bavulaGenAlgEquivMonoidAlgebraQuot_X {K : Type*} [Field K] {α ι : Type*}
    {emb : ι → α} (a : α) :
    bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb (bavulaGenX K α ι emb a) =
      TwoSidedIdeal.Quotient.mk (wordRelIdeal K α ι emb)
        (MonoidAlgebra.single (FreeMonoid.of a) 1) := by
  unfold bavulaGenAlgEquivMonoidAlgebraQuot bavulaGenX bavulaGenIncludeLeftHom
  rw [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
  change quotientLiftRingHom _ _ _ _ = _
  rw [quotientLiftRingHom_mk, RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
  congr 1; exact tensorFreeMvEquiv_includeLeft_ι a

@[simp] theorem bavulaGenAlgEquivMonoidAlgebraQuot_includeRight {K : Type*} [Field K] {α ι : Type*}
    {emb : ι → α} (p : MvPolynomial ι K) :
    bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb (bavulaGenIncludeRightHom K α ι emb p) =
      TwoSidedIdeal.Quotient.mk (wordRelIdeal K α ι emb) (MonoidAlgebra.single 1 p) := by
  unfold bavulaGenAlgEquivMonoidAlgebraQuot bavulaGenIncludeRightHom
  rw [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
  change quotientLiftRingHom _ _ _ _ = _
  rw [quotientLiftRingHom_mk, RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
  congr 1; exact tensorFreeMvEquiv_includeRight p

/-- The polynomial inclusion $P_\iota \to A$ is always injective. -/
theorem bavulaGenIncludeRightHom_injective (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) :
    Function.Injective (bavulaGenIncludeRightHom K α ι emb) := by
  rw [injective_iff_map_eq_zero]; intro p hp
  have h0 := congr_arg (bavulaGenAlgEquivMonoidAlgebraQuot K α ι emb) hp
  rw [map_zero, bavulaGenAlgEquivMonoidAlgebraQuot_includeRight,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_wordRelIdeal_iff] at h0
  have h1 := h0 1
  rw [show ({i : ι | emb i ∈ (1 : FreeMonoid α).toList} : Set ι) = ∅ by ext; simp,
    Set.image_empty, Ideal.span_empty, Ideal.mem_bot, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h1
  exact h1

theorem bavulaIncludeRightHom_injective (K : Type*) [Field K] (ι : Type*) :
    Function.Injective (bavulaIncludeRightHom K ι) := bavulaGenIncludeRightHom_injective K ι ι id
end DefinitionsAndMonoidModel

section PrimeQuotients
/-- Prime ideal $\mathfrak{p}_I = (x_{\mathrm{emb}(i)}, z_j)_{i \in I,\, j \in I^c}$ of
`BavulaGenAlg K α ι emb`. -/
def bavulaGenMinimalPrime (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) (I : Set ι) :
    TwoSidedIdeal (BavulaGenAlg K α ι emb) :=
  TwoSidedIdeal.span ((fun i ↦ bavulaGenX K α ι emb (emb i)) '' I ∪ bavulaGenZ K α ι emb '' Iᶜ)
theorem bavulaGenMinimalPrime_def (K : Type*) [Field K] (α ι : Type*) (emb : ι → α) (I : Set ι) :
    bavulaGenMinimalPrime K α ι emb I = TwoSidedIdeal.span
      ((fun i ↦ bavulaGenX K α ι emb (emb i)) '' I ∪ bavulaGenZ K α ι emb '' Iᶜ) := by
  unfold bavulaGenMinimalPrime; rfl
/-- Prime ideal $\mathfrak{p}_I = (x_i, z_j)_{i \in I,\, j \in I^c}$ of $A_\iota$. -/
abbrev bavulaMinimalPrime (K : Type*) [Field K] {ι : Type*} (I : Set ι) :
    TwoSidedIdeal (bavulaCenterCounterexampleAlg K ι) := bavulaGenMinimalPrime K ι ι id I

private def quotMinPrimeToTensorAux (K : Type*) [Field K] (α ι : Type*) (emb : ι → α)
    (I : Set ι) : TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K) →ₐ[K]
      TensorProduct K (FreeAlgebra K ↥(emb '' I)ᶜ) (MvPolynomial ↥I K) := by
  classical
  exact Algebra.TensorProduct.map
    (FreeAlgebra.lift K fun a ↦ if ha : a ∈ (emb '' I)ᶜ then FreeAlgebra.ι K ⟨a, ha⟩ else 0)
    (MvPolynomial.aeval fun j ↦ if hj : j ∈ I then MvPolynomial.X ⟨j, hj⟩ else 0)

private def tensorToQuotMinPrimeAux (K : Type*) [Field K] (α ι : Type*) (emb : ι → α)
    (I : Set ι) : TensorProduct K (FreeAlgebra K ↥(emb '' I)ᶜ) (MvPolynomial ↥I K) →ₐ[K]
      TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K) :=
  Algebra.TensorProduct.map
    (FreeAlgebra.lift K fun b ↦ FreeAlgebra.ι K b.1) (MvPolynomial.rename Subtype.val)

/-- Induced $K$-algebra structure on the quotient $A / \mathfrak{p}_I$. -/
local instance instAlgebraBavulaGenQuot (K : Type*) [Field K] (α ι : Type*) (emb : ι → α)
    (I : Set ι) : Algebra K (BavulaGenAlg K α ι emb ⧸ bavulaGenMinimalPrime K α ι emb I) :=
  ((TwoSidedIdeal.Quotient.mkRingHom (bavulaGenMinimalPrime K α ι emb I)).comp
    (algebraMap K (BavulaGenAlg K α ι emb))).toAlgebra' fun c y ↦ by
    obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ y
    simp only [RingHom.comp_apply]
    rw [← TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, ← map_mul, Algebra.commutes]

/-- Canonical ring isomorphism $A / \mathfrak{p}_I \simeq F_{(\mathrm{emb}(I))^c} \otimes_K P_I$
((2)). -/
def bavulaGenQuotientMinimalPrimeEquiv (K : Type*) [Field K] (α ι : Type*) (emb : ι → α)
    (I : Set ι) :
    (BavulaGenAlg K α ι emb ⧸ bavulaGenMinimalPrime K α ι emb I) ≃+*
      TensorProduct K (FreeAlgebra K ↥(emb '' I)ᶜ) (MvPolynomial ↥I K) := by
  classical
  let Q := TensorProduct K (FreeAlgebra K ↥(emb '' I)ᶜ) (MvPolynomial ↥I K)
  let πAlg : TensorProduct K (FreeAlgebra K α) (MvPolynomial ι K) →ₐ[K]
      (BavulaGenAlg K α ι emb ⧸ bavulaGenMinimalPrime K α ι emb I) :=
    { (TwoSidedIdeal.Quotient.mkRingHom (bavulaGenMinimalPrime K α ι emb I)).comp
        (TwoSidedIdeal.Quotient.mkRingHom (bavulaRelIdeal K α ι emb)) with
      commutes' := fun _ ↦ rfl }
  have hrel : ∀ t ∈ bavulaRelIdeal K α ι emb, quotMinPrimeToTensorAux K α ι emb I t = 0 := by
    intro t ht
    have hle : bavulaRelIdeal K α ι emb ≤
        TwoSidedIdeal.ker (quotMinPrimeToTensorAux K α ι emb I).toRingHom := by
      unfold bavulaRelIdeal; rw [TwoSidedIdeal.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_mul, quotMinPrimeToTensorAux]
      simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.map_tmul, FreeAlgebra.lift_ι_apply, MvPolynomial.aeval_X, map_one]
      split_ifs with h₁ h₂
      · exact absurd ⟨i, h₂, rfl⟩ h₁
      · simp
      · simp
      · simp
    exact (TwoSidedIdeal.mem_ker _).mp (hle ht)
  let φA : BavulaGenAlg K α ι emb →+* Q := quotientLiftRingHom (bavulaRelIdeal K α ι emb)
    (quotMinPrimeToTensorAux K α ι emb I).toRingHom hrel
  have hpI : ∀ x ∈ bavulaGenMinimalPrime K α ι emb I, φA x = 0 := by
    intro x hx
    have hle : bavulaGenMinimalPrime K α ι emb I ≤ TwoSidedIdeal.ker φA := by
      unfold bavulaGenMinimalPrime; rw [TwoSidedIdeal.span_le]
      rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      · simp only [φA, bavulaGenX, bavulaGenIncludeLeftHom, RingHom.comp_apply,
          TwoSidedIdeal.Quotient.coe_mkRingHom, quotientLiftRingHom_mk, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, quotMinPrimeToTensorAux, Algebra.TensorProduct.includeLeftRingHom_apply,
          Algebra.TensorProduct.map_tmul, FreeAlgebra.lift_ι_apply, map_one]
        split_ifs with h
        · exact absurd ⟨i, hi, rfl⟩ h
        · simp
      · simp only [φA, bavulaGenZ, bavulaGenIncludeRightHom, RingHom.comp_apply,
          TwoSidedIdeal.Quotient.coe_mkRingHom, quotientLiftRingHom_mk, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, quotMinPrimeToTensorAux,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
          MvPolynomial.aeval_X, map_one]
        split_ifs with h
        · exact absurd h hj
        · simp
    exact (TwoSidedIdeal.mem_ker φA).mp (hle hx)
  let φ : (BavulaGenAlg K α ι emb ⧸ bavulaGenMinimalPrime K α ι emb I) →+* Q :=
    quotientLiftRingHom (bavulaGenMinimalPrime K α ι emb I) φA hpI
  let ψAlg : Q →ₐ[K] (BavulaGenAlg K α ι emb ⧸ bavulaGenMinimalPrime K α ι emb I) :=
    πAlg.comp (tensorToQuotMinPrimeAux K α ι emb I)
  refine { φ with
    invFun := ψAlg.toRingHom
    left_inv := fun y ↦ by
      obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ y
      obtain ⟨t, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ x
      have hcomp : ψAlg.comp (quotMinPrimeToTensorAux K α ι emb I) = πAlg :=
        Algebra.TensorProduct.ext
          (FreeAlgebra.hom_ext <| funext fun a ↦ by
            change ψAlg (quotMinPrimeToTensorAux K α ι emb I (FreeAlgebra.ι K a ⊗ₜ[K] 1)) =
              πAlg (FreeAlgebra.ι K a ⊗ₜ[K] 1)
            rw [quotMinPrimeToTensorAux]
            simp only [Algebra.TensorProduct.map_tmul, FreeAlgebra.lift_ι_apply, map_one]
            split_ifs with ha
            · simp only [ψAlg, AlgHom.comp_apply, tensorToQuotMinPrimeAux]
              congr 1; rw [Algebra.TensorProduct.map_tmul, FreeAlgebra.lift_ι_apply, map_one]
            · rw [TensorProduct.zero_tmul, map_zero]
              rcases Set.notMem_compl_iff.mp ha with ⟨i, hi, rfl⟩
              have h0 : TwoSidedIdeal.Quotient.mk (bavulaGenMinimalPrime K α ι emb I)
                  (bavulaGenX K α ι emb (emb i)) = 0 :=
                TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
                  (TwoSidedIdeal.subset_span (Or.inl ⟨i, hi, rfl⟩))
              simpa [πAlg, bavulaGenX, bavulaGenIncludeLeftHom,
                TwoSidedIdeal.Quotient.coe_mkRingHom] using h0.symm)
          (MvPolynomial.algHom_ext fun j ↦ by
            change ψAlg (quotMinPrimeToTensorAux K α ι emb I (1 ⊗ₜ[K] MvPolynomial.X j)) =
              πAlg (1 ⊗ₜ[K] MvPolynomial.X j)
            rw [quotMinPrimeToTensorAux]
            simp only [Algebra.TensorProduct.map_tmul, map_one, MvPolynomial.aeval_X]
            split_ifs with hj
            · simp only [ψAlg, AlgHom.comp_apply, tensorToQuotMinPrimeAux]
              congr 1; rw [Algebra.TensorProduct.map_tmul, map_one, MvPolynomial.rename_X]
            · rw [TensorProduct.tmul_zero, map_zero]
              have h0 : TwoSidedIdeal.Quotient.mk (bavulaGenMinimalPrime K α ι emb I)
                  (bavulaGenZ K α ι emb j) = 0 :=
                TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
                  (TwoSidedIdeal.subset_span (Or.inr ⟨j, hj, rfl⟩))
              simpa [πAlg, bavulaGenZ, bavulaGenIncludeRightHom,
                TwoSidedIdeal.Quotient.coe_mkRingHom] using h0.symm)
      simpa [φ, φA, πAlg, ψAlg, TwoSidedIdeal.Quotient.coe_mkRingHom] using
        AlgHom.congr_fun hcomp t
    right_inv := fun q ↦ by
      have hcomp : (quotMinPrimeToTensorAux K α ι emb I).comp
          (tensorToQuotMinPrimeAux K α ι emb I) = AlgHom.id K Q :=
        Algebra.TensorProduct.ext
          (FreeAlgebra.hom_ext <| funext fun b ↦ by
            change quotMinPrimeToTensorAux K α ι emb I
              (tensorToQuotMinPrimeAux K α ι emb I (FreeAlgebra.ι K b ⊗ₜ[K] 1)) =
              FreeAlgebra.ι K b ⊗ₜ[K] 1
            rw [tensorToQuotMinPrimeAux, quotMinPrimeToTensorAux]
            simp only [Algebra.TensorProduct.map_tmul, FreeAlgebra.lift_ι_apply, map_one]
            split_ifs with hb
            · rfl
            · exact absurd b.2 hb)
          (MvPolynomial.algHom_ext fun j ↦ by
            change quotMinPrimeToTensorAux K α ι emb I
              (tensorToQuotMinPrimeAux K α ι emb I (1 ⊗ₜ[K] MvPolynomial.X j)) =
              1 ⊗ₜ[K] MvPolynomial.X j
            rw [tensorToQuotMinPrimeAux, quotMinPrimeToTensorAux]
            simp only [Algebra.TensorProduct.map_tmul, map_one, MvPolynomial.rename_X,
              MvPolynomial.aeval_X]
            split_ifs with hj
            · rfl
            · exact absurd j.2 hj)
      have hq : quotMinPrimeToTensorAux K α ι emb I (tensorToQuotMinPrimeAux K α ι emb I q) = q :=
        AlgHom.congr_fun hcomp q
      simpa [φ, φA, ψAlg, πAlg, TwoSidedIdeal.Quotient.coe_mkRingHom] using hq }

/-- Canonical ring isomorphism $A_\iota / \mathfrak{p}_I \simeq F_{I^c} \otimes_K P_I$
((2)). -/
def bavulaQuotientMinimalPrimeEquiv (K : Type*) [Field K] {ι : Type*} (I : Set ι) :
    (bavulaCenterCounterexampleAlg K ι ⧸ bavulaMinimalPrime K I) ≃+*
      TensorProduct K (FreeAlgebra K ↥Iᶜ) (MvPolynomial ↥I K) :=
  let f₁ : FreeAlgebra K ↥(id '' I)ᶜ →ₐ[K] FreeAlgebra K ↥Iᶜ :=
    FreeAlgebra.lift K fun b ↦ FreeAlgebra.ι K ⟨b.1, fun hi ↦ b.2 (Set.mem_image_of_mem id hi)⟩
  let f₂ : FreeAlgebra K ↥Iᶜ →ₐ[K] FreeAlgebra K ↥(id '' I)ᶜ :=
    FreeAlgebra.lift K fun c ↦ FreeAlgebra.ι K ⟨c.1, by rintro ⟨_, hi, rfl⟩; exact c.2 hi⟩
  (bavulaGenQuotientMinimalPrimeEquiv K ι ι id I).trans
    (Algebra.TensorProduct.congr
      (AlgEquiv.ofAlgHom f₁ f₂
        (FreeAlgebra.hom_ext <| funext fun c ↦ by
          change f₁ (f₂ (FreeAlgebra.ι K c)) = FreeAlgebra.ι K c
          rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply])
        (FreeAlgebra.hom_ext <| funext fun b ↦ by
          change f₂ (f₁ (FreeAlgebra.ι K b)) = FreeAlgebra.ι K b
          rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]))
      AlgEquiv.refl).toRingEquiv

/-- Every $\mathfrak{p}_I$ is completely prime ((2)). -/
theorem bavulaGenMinimalPrime_isCompletelyPrime (K : Type*) [Field K] (α ι : Type*) (emb : ι → α)
    (I : Set ι) : (bavulaGenMinimalPrime K α ι emb I).IsCompletelyPrime :=
  TwoSidedIdeal.isCompletelyPrime_iff_isDomain_quotient.mpr <|
    isDomain_of_ringEquiv (bavulaGenQuotientMinimalPrimeEquiv K α ι emb I)
/-- Every $\mathfrak{p}_I$ is a prime two-sided ideal ((2)). -/
theorem bavulaGenMinimalPrime_isPrime (K : Type*) [Field K] (α ι : Type*) (emb : ι → α)
    (I : Set ι) : (bavulaGenMinimalPrime K α ι emb I).IsPrime :=
  (bavulaGenMinimalPrime_isCompletelyPrime K α ι emb I).isPrime
theorem bavulaMinimalPrime_isCompletelyPrime (K : Type*) [Field K] {ι : Type*} (I : Set ι) :
    (bavulaMinimalPrime K I).IsCompletelyPrime := bavulaGenMinimalPrime_isCompletelyPrime K ι ι id I
theorem bavulaMinimalPrime_isPrime (K : Type*) [Field K] {ι : Type*} (I : Set ι) :
    (bavulaMinimalPrime K I).IsPrime := bavulaGenMinimalPrime_isPrime K ι ι id I
end PrimeQuotients

end Papers.arxiv_2312_17299
