module

public import Papers.arxiv_2307_00961.Cohomology
public import Papers.arxiv_2307_00961.Witnesses

/-!
# Linear Deformations of Embedding Tensors on 3-Hom-Lie Algebras

Formalization of Section 4 of *Embedding tensors on 3-Hom-Lie algebras* (`arXiv:2307.00961v1`):
linear deformations `T_t = T + t • I` of an embedding tensor `T`, their characterization via
Eqs. (4.1)–(4.4) over fields of characteristic `0`, the fact that the infinitesimal `I` is an
embedding tensor and a `1`-cocycle in `Z¹_T(V, L)` (Proposition 4.2), equivalence of linear
deformations (Definition 4.3), and the main theorem that equivalent linear deformations have
infinitesimals defining the same cohomology class in `H¹_T(V, L)` (Theorem 4.4), together with a
concrete non-degenerate intended-domain witness on the 4-dimensional regular 3-Hom-Lie algebra
`detThreeHomLie ℚ 1 2 3`.

## Main declarations

- `EmbeddingTensor.IsLinearDeformation`: Definition 4.1 asserting that `T + t • I` is
  an embedding tensor for every scalar `t : K`.
- `Papers.arxiv_2307_00961.EmbeddingTensor.isLinearDeformation_iff`: equivalence between
  `IsLinearDeformation T I` and Eqs. (4.1)–(4.4) over a field `K` of characteristic `0`.
- `EmbeddingTensor.IsLinearDeformation.toEmbeddingTensor`: every generator `I` of a
  linear deformation of `T` is itself an embedding tensor.
- `Papers.arxiv_2307_00961.EmbeddingTensor.IsLinearDeformation.infinitesimal_mem_cocycles1`,
  `EmbeddingTensor.IsLinearDeformation.infinitesimalCocycle`: Proposition 4.2 showing
  that `I ∈ Z¹_T(V, L)`.
- `EmbeddingTensor.deformationHomL`, `EmbeddingTensor.deformationHomV`,
  `EmbeddingTensor.AreEquivalentDeformations`: Definition 4.3 of equivalent linear
  deformations via `(Id_L + t • α⁻¹ ∘ ad(a, b), Id_V + t • β⁻¹ ∘ ρ(a, b))` for `α`-fixed
  `a, b ∈ L`.
- `EmbeddingTensor.cohomologyClass1_eq_of_equivalent`: Theorem 4.4 proving that
  equivalent linear deformations `T + t • I₁` and `T + t • I₂` of an embedding tensor `T` on a
  regular 3-Hom-Lie algebra with respect to a regular representation define the same cohomology
  class in `H¹_T(V, L)`.
- `Papers.arxiv_2307_00961.EmbeddingTensor.detThreeHomLie_equivalent_deformations_witness`,
  `Papers.arxiv_2307_00961.EmbeddingTensor.detThreeHomLie_distinct_deformations_witness`: concrete
  intended-domain non-vacuity witnesses instantiating Theorem 4.4 on non-abelian 4-dimensional
  regular 3-Hom-Lie algebras (including distinct nonzero deformations `I₁ ≠ I₂` with nonzero
  coboundary difference `℘(e₀, e₁) ≠ 0`).

## Source correspondence

- `main.tex` (Section 4):
  - Definition 4.1 (lines 552–559): `EmbeddingTensor.IsLinearDeformation`.
  - Eqs. (4.1)–(4.4) characterization & `I` is an embedding tensor (lines 562–578):
    `EmbeddingTensor.isLinearDeformation_iff`,
    `EmbeddingTensor.IsLinearDeformation.toEmbeddingTensor`.
  - Proposition 4.2 (lines 580–587):
    `EmbeddingTensor.IsLinearDeformation.infinitesimal_mem_cocycles1`,
    `EmbeddingTensor.IsLinearDeformation.infinitesimalCocycle`.
  - Definition 4.3 & conditions (1)–(3) (lines 590–606):
    `EmbeddingTensor.deformationHomL`, `EmbeddingTensor.deformationHomV`,
    `EmbeddingTensor.AreEquivalentDeformations`,
    `EmbeddingTensor.areEquivalentDeformations_iff_conditions`.
  - Theorem 4.4 (lines 609–620): `EmbeddingTensor.cohomologyClass1_eq_of_equivalent`.
-/

public section

namespace Papers.arxiv_2307_00961

namespace EmbeddingTensor

universe u v w

/-! ### Polynomial coefficient extraction over fields of characteristic 0 -/

section PolyExtract

variable {K : Type u} {M : Type v} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- If a cubic polynomial `t • c₁ + t² • c₂ + t³ • c₃` in `M` vanishes for all `t : K` over a
field of characteristic `0`, then all three coefficients `c₁, c₂, c₃` vanish. -/
private lemma eq_zero_of_cubic_eq_zero {c₁ c₂ c₃ : M}
    (h : ∀ t : K, t • c₁ + (t * t) • c₂ + (t * t * t) • c₃ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have h1 : c₁ + c₂ + c₃ = 0 := by simpa using h 1
  have hm1 : -c₁ + c₂ - c₃ = 0 := by
    have := h (-1)
    simpa [sub_eq_add_neg, add_assoc] using this
  have h2 : (2 : K) • c₁ + (4 : K) • c₂ + (8 : K) • c₃ = 0 := by
    have := h 2
    norm_num at this
    exact this
  have hc2_two : (2 : K) • c₂ = 0 := by
    have hsum : (c₁ + c₂ + c₃) + (-c₁ + c₂ - c₃) = 0 := by rw [h1, hm1, add_zero]
    have hsimp : (c₁ + c₂ + c₃) + (-c₁ + c₂ - c₃) = (2 : K) • c₂ := by
      rw [two_smul]; abel
    rw [← hsimp, hsum]
  have hc2 : c₂ = 0 := by
    have := congrArg ((2 : K)⁻¹ • ·) hc2_two
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul, smul_zero] at this
    exact this
  have h1' : c₁ + c₃ = 0 := by simpa [hc2] using h1
  have h2' : (2 : K) • c₁ + (8 : K) • c₃ = 0 := by simpa [hc2] using h2
  have hc3_six : (6 : K) • c₃ = 0 := by
    have hsub : ((2 : K) • c₁ + (8 : K) • c₃) - (2 : K) • (c₁ + c₃) = 0 := by
      rw [h2', h1', smul_zero, sub_zero]
    have hsimp : ((2 : K) • c₁ + (8 : K) • c₃) - (2 : K) • (c₁ + c₃) = (6 : K) • c₃ := by
      rw [smul_add]
      have h82 : (8 : K) • c₃ - (2 : K) • c₃ = (6 : K) • c₃ := by
        rw [← sub_smul]; norm_num
      rw [← h82]; abel
    rw [← hsimp, hsub]
  have hc3 : c₃ = 0 := by
    have := congrArg ((6 : K)⁻¹ • ·) hc3_six
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (6 : K) ≠ 0), one_smul, smul_zero] at this
    exact this
  have hc1 : c₁ = 0 := by simpa [hc3] using h1'
  exact ⟨hc1, hc2, hc3⟩

/-- If a quadratic polynomial `t • c₁ + t² • c₂` in `M` vanishes for all `t : K` over a field of
characteristic `0`, then both `c₁` and `c₂` vanish. -/
private lemma eq_zero_of_quadratic_eq_zero {c₁ c₂ : M}
    (h : ∀ t : K, t • c₁ + (t * t) • c₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hcubic : ∀ t : K, t • c₁ + (t * t) • c₂ + (t * t * t) • (0 : M) = 0 := by
    intro t; simp [h t]
  have ⟨hc1, hc2, _⟩ := eq_zero_of_cubic_eq_zero hcubic
  exact ⟨hc1, hc2⟩

end PolyExtract

/-! ### Linear deformations and infinitesimals -/

section LinearDeformationBasic

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}

/-- A linear map `I : V →ₗ[K] L` generates a linear deformation of an embedding tensor `T` if
`T_t = T + t • I` is an embedding tensor for all `t : K`. -/
def IsLinearDeformation (T : EmbeddingTensor A R) (I : V →ₗ[K] L) : Prop :=
  ∀ t : K, IsEmbeddingTensor R (T.toLinearMap + t • I)

/-- The deformed embedding tensor `T_t = T + t • I` at parameter `t : K`. -/
def IsLinearDeformation.deformAt {T : EmbeddingTensor A R} {I : V →ₗ[K] L}
    (hI : IsLinearDeformation T I) (t : K) :
    EmbeddingTensor A R where
  toLinearMap := T.toLinearMap + t • I
  map_twist := ((isEmbeddingTensor_iff R _).mp (hI t)).1
  bracket_map := ((isEmbeddingTensor_iff R _).mp (hI t)).2

@[simp]
lemma IsLinearDeformation.deformAt_apply {T : EmbeddingTensor A R} {I : V →ₗ[K] L}
    (hI : IsLinearDeformation T I) (t : K) (u : V) :
    hI.deformAt t u = T u + t • I u := by rfl

/-- The linear endomorphism `Id_L + t • α⁻¹ ∘ ad(a, b) : L →ₗ[K] L` associated to a pair `(a, b)`
and parameter `t : K` on a regular 3-Hom-Lie algebra. -/
noncomputable def deformationHomL (A : ThreeHomLieAlgebra K L) (hA : A.IsRegular)
    (a b : L) (t : K) : L →ₗ[K] L :=
  LinearMap.id + t • ((A.twistEquiv hA).symm.toLinearMap.comp (alt2 A.adMap a b))

@[simp]
lemma deformationHomL_apply (A : ThreeHomLieAlgebra K L) (hA : A.IsRegular)
    (a b : L) (t : K) (x : L) :
    deformationHomL A hA a b t x = x + t • (A.twistEquiv hA).symm (A.br a b x) := by rfl

/-- The linear endomorphism `Id_V + t • β⁻¹ ∘ ρ(a, b) : V →ₗ[K] V` associated to a pair `(a, b)`
and parameter `t : K` on a regular representation. -/
noncomputable def deformationHomV (R : ThreeHomLieRep A V) (hR : R.IsRegular)
    (a b : L) (t : K) : V →ₗ[K] V :=
  LinearMap.id + t • ((R.twistEquiv hR).symm.toLinearMap.comp (R.act a b))

@[simp]
lemma deformationHomV_apply (R : ThreeHomLieRep A V) (hR : R.IsRegular)
    (a b : L) (t : K) (u : V) :
    deformationHomV R hR a b t u = u + t • (R.twistEquiv hR).symm (R.act a b u) := by rfl

lemma deformationHomL_comm_twist (A : ThreeHomLieAlgebra K L) (hA : A.IsRegular)
    {a b : L} (ha : A.twist a = a) (hb : A.twist b = b) (t : K) (x : L) :
    deformationHomL A hA a b t (A.twist x) = A.twist (deformationHomL A hA a b t x) := by
  simp only [deformationHomL_apply, map_add, map_smul, ThreeHomLieAlgebra.twist_twistEquiv_symm]
  congr 2
  apply (A.twistEquiv hA).injective
  simp only [ThreeHomLieAlgebra.twistEquiv_apply, ThreeHomLieAlgebra.twist_twistEquiv_symm,
    ThreeHomLieAlgebra.twist_br, ha, hb]

lemma deformationHomV_comm_twist (R : ThreeHomLieRep A V) (hR : R.IsRegular)
    {a b : L} (ha : A.twist a = a) (hb : A.twist b = b) (t : K) (u : V) :
    R.twist (deformationHomV R hR a b t u) = deformationHomV R hR a b t (R.twist u) := by
  simp only [deformationHomV_apply, map_add, map_smul, ThreeHomLieRep.twist_twistEquiv_symm]
  congr 2
  apply (R.twistEquiv hR).injective
  simp only [ThreeHomLieRep.twistEquiv_apply, ThreeHomLieRep.twist_twistEquiv_symm]
  have h := R.act_twist_apply a b u
  rw [ha, hb] at h
  exact h.symm

/-- Two linear deformations `T¹_t = T + t • I₁` and `T²_t = T + t • I₂` of `T` on a regular
3-Hom-Lie algebra with respect to a regular representation are equivalent if there exist `α`-fixed
elements `a, b ∈ L` such that for every `t : K`,
`(Id_L + t • α⁻¹ ∘ ad(a, b), Id_V + t • β⁻¹ ∘ ρ(a, b))` is a homomorphism of embedding tensors
from `T²_t` to `T¹_t`. -/
def AreEquivalentDeformations {T : EmbeddingTensor A R} (hA : A.IsRegular) (hR : R.IsRegular)
    {I₁ I₂ : V →ₗ[K] L} (h₁ : IsLinearDeformation T I₁) (h₂ : IsLinearDeformation T I₂) : Prop :=
  ∃ a b : L, A.twist a = a ∧ A.twist b = b ∧
    ∀ t : K, ∃ φ : EmbeddingTensorHom (h₂.deformAt t) (h₁.deformAt t),
      φ.psiL.toLinearMap = deformationHomL A hA a b t ∧
      φ.psiV = deformationHomV R hR a b t

/-- Explicit characterization of equivalence of linear deformations in terms of preservation of
the ternary bracket on `L`, intertwining of `T²_t` and `T¹_t`, and equivariance of the
representation action `ρ`. -/
theorem areEquivalentDeformations_iff_conditions {T : EmbeddingTensor A R}
    (hA : A.IsRegular) (hR : R.IsRegular) {I₁ I₂ : V →ₗ[K] L}
    (h₁ : IsLinearDeformation T I₁) (h₂ : IsLinearDeformation T I₂) :
    AreEquivalentDeformations hA hR h₁ h₂ ↔
      ∃ a b : L, A.twist a = a ∧ A.twist b = b ∧
        ∀ t : K,
          (∀ x y z : L,
            deformationHomL A hA a b t (A.br x y z) =
              A.br (deformationHomL A hA a b t x) (deformationHomL A hA a b t y)
                (deformationHomL A hA a b t z)) ∧
          (∀ u : V,
            (T.toLinearMap + t • I₁) (deformationHomV R hR a b t u) =
              deformationHomL A hA a b t ((T.toLinearMap + t • I₂) u)) ∧
          (∀ x y : L, ∀ u : V,
            deformationHomV R hR a b t (R.act x y u) =
              R.act (deformationHomL A hA a b t x) (deformationHomL A hA a b t y)
                (deformationHomV R hR a b t u)) := by
  constructor
  · rintro ⟨a, b, ha, hb, hφ⟩
    refine ⟨a, b, ha, hb, fun t ↦ ?_⟩
    obtain ⟨φ, hL, hV⟩ := hφ t
    refine ⟨?_, ?_, ?_⟩
    · intro x y z
      have h := φ.psiL.map_bracket x y z
      simp only [hL] at h
      exact h
    · intro u
      have h := φ.comm_tensor u
      simp only [hL, hV] at h
      exact h
    · intro x y u
      have h := φ.comm_rho x y u
      simp only [hL, hV] at h
      exact h
  · rintro ⟨a, b, ha, hb, hcond⟩
    refine ⟨a, b, ha, hb, fun t ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hcond t
    let psiL : ThreeHomLieHom A A :=
      { toLinearMap := deformationHomL A hA a b t
        map_twist := deformationHomL_comm_twist A hA ha hb t
        map_bracket := h1 }
    let φ : EmbeddingTensorHom (h₂.deformAt t) (h₁.deformAt t) :=
      { psiL := psiL
        psiV := deformationHomV R hR a b t
        comm_twist := deformationHomV_comm_twist R hR ha hb t
        comm_tensor := h2
        comm_rho := h3 }
    exact ⟨φ, rfl, rfl⟩

private lemma bracket_deform_expand (T : EmbeddingTensor A R) (I : V →ₗ[K] L)
    (t : K) (u v w : V) :
    A.br (T u + t • I u) (T v + t • I v) (T w + t • I w) =
      A.br (T u) (T v) (T w) +
      t • (A.br (T u) (T v) (I w) + A.br (T u) (I v) (T w) + A.br (I u) (T v) (T w)) +
      (t * t) • (A.br (T u) (I v) (I w) + A.br (I u) (T v) (I w) + A.br (I u) (I v) (T w)) +
      (t * t * t) • A.br (I u) (I v) (I w) := by
  simp only [ThreeHomLieAlgebra.br_add_left, ThreeHomLieAlgebra.br_add_mid,
    ThreeHomLieAlgebra.br_add_right, ThreeHomLieAlgebra.br_smul_left,
    ThreeHomLieAlgebra.br_smul_mid, ThreeHomLieAlgebra.br_smul_right, smul_add, smul_smul,
    ← mul_assoc]
  abel

private lemma act_deform_expand (T : EmbeddingTensor A R) (I : V →ₗ[K] L)
    (t : K) (u v w : V) :
    T (R.act (T u + t • I u) (T v + t • I v) w) +
      t • I (R.act (T u + t • I u) (T v + t • I v) w) =
      T (R.act (T u) (T v) w) +
      t • (I (R.act (T u) (T v) w) + T (R.act (T u) (I v) w) + T (R.act (I u) (T v) w)) +
      (t * t) • (I (R.act (T u) (I v) w) + I (R.act (I u) (T v) w) + T (R.act (I u) (I v) w)) +
      (t * t * t) • I (R.act (I u) (I v) w) := by
  simp only [ThreeHomLieRep.act_add_left, ThreeHomLieRep.act_add_right,
    ThreeHomLieRep.act_smul_left, ThreeHomLieRep.act_smul_right, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, smul_add, smul_smul, ← mul_assoc]
  abel

end LinearDeformationBasic

section LinearDeformations

variable {K : Type u} {L : Type v} {V : Type w} [Field K] [CharZero K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}

/-- Over a field `K` of characteristic `0`, `I` generates a linear deformation of `T` if and only
if `I` commutes with the twists and satisfies the linear, quadratic, and cubic deformation
identities. -/
theorem isLinearDeformation_iff (T : EmbeddingTensor A R) (I : V →ₗ[K] L) :
    IsLinearDeformation T I ↔
      (∀ u : V, I (R.twist u) = A.twist (I u)) ∧
      (∀ u v w : V,
        A.br (T u) (T v) (I w) + A.br (T u) (I v) (T w) + A.br (I u) (T v) (T w) =
          I (R.act (T u) (T v) w) + T (R.act (T u) (I v) w) + T (R.act (I u) (T v) w)) ∧
      (∀ u v w : V,
        A.br (T u) (I v) (I w) + A.br (I u) (T v) (I w) + A.br (I u) (I v) (T w) =
          I (R.act (T u) (I v) w) + I (R.act (I u) (T v) w) + T (R.act (I u) (I v) w)) ∧
      (∀ u v w : V, A.br (I u) (I v) (I w) = I (R.act (I u) (I v) w)) := by
  constructor
  · intro hI
    have h41 : ∀ u : V, I (R.twist u) = A.twist (I u) := by
      intro u
      have h1 := ((isEmbeddingTensor_iff R _).mp (hI 1)).1 u
      simp only [LinearMap.add_apply, one_smul, map_add, T.map_twist] at h1
      exact add_left_cancel h1
    have hcoeff : ∀ u v w : V,
        (A.br (T u) (T v) (I w) + A.br (T u) (I v) (T w) + A.br (I u) (T v) (T w) -
          (I (R.act (T u) (T v) w) + T (R.act (T u) (I v) w) + T (R.act (I u) (T v) w)) = 0) ∧
        (A.br (T u) (I v) (I w) + A.br (I u) (T v) (I w) + A.br (I u) (I v) (T w) -
          (I (R.act (T u) (I v) w) + I (R.act (I u) (T v) w) + T (R.act (I u) (I v) w)) = 0) ∧
        (A.br (I u) (I v) (I w) - I (R.act (I u) (I v) w) = 0) := by
      intro u v w
      apply eq_zero_of_cubic_eq_zero (K := K)
      intro t
      have ht := ((isEmbeddingTensor_iff R _).mp (hI t)).2 u v w
      simp only [LinearMap.add_apply, LinearMap.smul_apply] at ht
      change A.br (T u + t • I u) (T v + t • I v) (T w + t • I w) =
        T (R.act (T u + t • I u) (T v + t • I v) w) +
          t • I (R.act (T u + t • I u) (T v + t • I v) w) at ht
      rw [bracket_deform_expand T I t u v w, act_deform_expand T I t u v w,
        T.bracket_map u v w] at ht
      have hdiff := sub_eq_zero.mpr ht
      calc
        t • (A.br (T u) (T v) (I w) + A.br (T u) (I v) (T w) + A.br (I u) (T v) (T w) -
              (I (R.act (T u) (T v) w) + T (R.act (T u) (I v) w) + T (R.act (I u) (T v) w))) +
          (t * t) • (A.br (T u) (I v) (I w) + A.br (I u) (T v) (I w) + A.br (I u) (I v) (T w) -
              (I (R.act (T u) (I v) w) + I (R.act (I u) (T v) w) + T (R.act (I u) (I v) w))) +
          (t * t * t) • (A.br (I u) (I v) (I w) - I (R.act (I u) (I v) w))
            = (T (R.act (T u) (T v) w) +
                t • (A.br (T u) (T v) (I w) + A.br (T u) (I v) (T w) + A.br (I u) (T v) (T w)) +
                (t * t) • (A.br (T u) (I v) (I w) + A.br (I u) (T v) (I w) +
                  A.br (I u) (I v) (T w)) +
                (t * t * t) • A.br (I u) (I v) (I w)) -
              (T (R.act (T u) (T v) w) +
                t • (I (R.act (T u) (T v) w) + T (R.act (T u) (I v) w) + T (R.act (I u) (T v) w)) +
                (t * t) • (I (R.act (T u) (I v) w) + I (R.act (I u) (T v) w) +
                  T (R.act (I u) (I v) w)) +
                (t * t * t) • I (R.act (I u) (I v) w)) := by
          simp only [smul_sub]; abel
        _ = 0 := hdiff
    refine ⟨h41, fun u v w ↦ sub_eq_zero.mp (hcoeff u v w).1,
      fun u v w ↦ sub_eq_zero.mp (hcoeff u v w).2.1,
      fun u v w ↦ sub_eq_zero.mp (hcoeff u v w).2.2⟩
  · rintro ⟨h41, h42, h43, h44⟩ t
    rw [isEmbeddingTensor_iff]
    refine ⟨?_, ?_⟩
    · intro u
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, T.map_twist, h41]
    · intro u v w
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      change A.br (T u + t • I u) (T v + t • I v) (T w + t • I w) =
        T (R.act (T u + t • I u) (T v + t • I v) w) +
          t • I (R.act (T u + t • I u) (T v + t • I v) w)
      rw [bracket_deform_expand T I t u v w, act_deform_expand T I t u v w,
        T.bracket_map u v w, h42 u v w, h43 u v w, h44 u v w]

/-- Over a field `K` of characteristic `0`, the generator `I` of a linear deformation of `T` is
itself an embedding tensor on `A` with respect to `R`. -/
def IsLinearDeformation.toEmbeddingTensor {T : EmbeddingTensor A R} {I : V →ₗ[K] L}
    (hI : IsLinearDeformation T I) : EmbeddingTensor A R where
  toLinearMap := I
  map_twist := ((isLinearDeformation_iff T I).mp hI).1
  bracket_map := ((isLinearDeformation_iff T I).mp hI).2.2.2

/-- The generator `I` of a linear deformation of `T` as a `1`-cochain in `C¹_T(V, L)`. -/
def IsLinearDeformation.infinitesimalCochain {T : EmbeddingTensor A R} {I : V →ₗ[K] L}
    (hI : IsLinearDeformation T I) : T.Cochain1 :=
  ⟨I, (T.inducedRep.mem_cochain1_iff I).mpr fun u ↦ by
    simp only [EmbeddingTensor.inducedRep_twist, EmbeddingTensor.inducedThreeHomLeibniz_twist]
    exact (((isLinearDeformation_iff T I).mp hI).1 u).symm⟩

/-- If `T_t = T + t • I` is a linear deformation of an embedding tensor `T` over a field of
characteristic `0`, then `I ∈ C¹_T(V, L)` is a `1`-cocycle of `T` (i.e. `δ_T I = 0`). -/
theorem IsLinearDeformation.infinitesimal_mem_cocycles1 {T : EmbeddingTensor A R} {I : V →ₗ[K] L}
    (hI : IsLinearDeformation T I) :
    hI.infinitesimalCochain ∈ T.Cocycles1 := by
  rw [mem_cocycles1_iff]
  ext u v w
  have h42 := ((isLinearDeformation_iff T I).mp hI).2.1 u v w
  simp only [coboundary1_apply, infinitesimalCochain, ZeroMemClass.coe_zero, LinearMap.zero_apply]
  calc
    -I (R.act (T u) (T v) w) + A.br (T u) (T v) (I w) +
        (A.br (T u) (I v) (T w) - T (R.act (T u) (I v) w)) +
        (A.br (I u) (T v) (T w) - T (R.act (I u) (T v) w))
        = (A.br (T u) (T v) (I w) + A.br (T u) (I v) (T w) + A.br (I u) (T v) (T w)) -
          (I (R.act (T u) (T v) w) + T (R.act (T u) (I v) w) + T (R.act (I u) (T v) w)) := by abel
    _ = 0 := sub_eq_zero.mpr h42

/-- The infinitesimal `1`-cocycle `I ∈ Z¹_T(V, L)` of a linear deformation `T_t = T + t • I`. -/
def IsLinearDeformation.infinitesimalCocycle {T : EmbeddingTensor A R} {I : V →ₗ[K] L}
    (hI : IsLinearDeformation T I) : T.Cocycles1 :=
  ⟨hI.infinitesimalCochain, hI.infinitesimal_mem_cocycles1⟩

/-- If two linear deformations `T¹_t = T + t • I₁` and `T²_t = T + t • I₂` of an embedding tensor
`T` on a regular 3-Hom-Lie algebra with respect to a regular representation are equivalent over a
field of characteristic `0`, then their infinitesimals `I₁` and `I₂` define the same cohomology
class in `H¹_T(V, L)`. -/
theorem cohomologyClass1_eq_of_equivalent {T : EmbeddingTensor A R}
    (hA : A.IsRegular) (hR : R.IsRegular) {I₁ I₂ : V →ₗ[K] L}
    (h₁ : IsLinearDeformation T I₁) (h₂ : IsLinearDeformation T I₂)
    (heq : AreEquivalentDeformations hA hR h₁ h₂) :
    T.cohomologyClass1 hR h₁.infinitesimalCocycle =
      T.cohomologyClass1 hR h₂.infinitesimalCocycle := by
  obtain ⟨a, b, ha, hb, hcond⟩ := (areEquivalentDeformations_iff_conditions hA hR h₁ h₂).mp heq
  rw [cohomologyClass1_eq_iff]
  have hdiff : ∀ u : V, I₂ u - I₁ u = T.wp hR a b u := by
    intro u
    have hquad : ∀ t : K,
        t • (I₂ u - I₁ u - (T ((R.twistEquiv hR).symm (R.act a b u)) -
          (A.twistEquiv hA).symm (A.br a b (T u)))) +
        (t * t) • ((A.twistEquiv hA).symm (A.br a b (I₂ u)) -
          I₁ ((R.twistEquiv hR).symm (R.act a b u))) = 0 := by
      intro t
      have h2 := (hcond t).2.1 u
      simp only [LinearMap.add_apply, LinearMap.smul_apply, deformationHomL_apply,
        deformationHomV_apply, map_add, map_smul, smul_add, smul_smul] at h2
      have hsub := sub_eq_zero.mpr h2.symm
      calc
        t • (I₂ u - I₁ u - (T ((R.twistEquiv hR).symm (R.act a b u)) -
            (A.twistEquiv hA).symm (A.br a b (T u)))) +
          (t * t) • ((A.twistEquiv hA).symm (A.br a b (I₂ u)) -
            I₁ ((R.twistEquiv hR).symm (R.act a b u)))
            = (T u + t • (A.twistEquiv hA).symm (A.br a b (T u)) +
                (t • I₂ u + (t * t) • (A.twistEquiv hA).symm (A.br a b (I₂ u)))) -
              (T u + t • I₁ u +
                (t • T ((R.twistEquiv hR).symm (R.act a b u)) +
                  (t * t) • I₁ ((R.twistEquiv hR).symm (R.act a b u)))) := by
          simp only [smul_sub]; abel
        _ = 0 := hsub
    have hlin := (eq_zero_of_quadratic_eq_zero hquad).1
    have hlin' : I₂ u - I₁ u =
        T ((R.twistEquiv hR).symm (R.act a b u)) - (A.twistEquiv hA).symm (A.br a b (T u)) :=
      sub_eq_zero.mp hlin
    have hterm1 : (R.twistEquiv hR).symm (R.act a b u) =
        R.act a b ((R.twistEquiv hR).symm u) := by
      rw [R.twistEquiv_symm_act hA hR a b u]
      have ha' : (A.twistEquiv hA).symm a = a := by
        apply (A.twistEquiv hA).injective
        simp [ha]
      have hb' : (A.twistEquiv hA).symm b = b := by
        apply (A.twistEquiv hA).injective
        simp [hb]
      rw [ha', hb']
    have hterm2 : (A.twistEquiv hA).symm (A.br a b (T u)) =
        A.br a b (T ((R.twistEquiv hR).symm u)) := by
      rw [A.twistEquiv_symm_br hA a b (T u), T.twistEquiv_symm_map hA hR u]
      have ha' : (A.twistEquiv hA).symm a = a := by
        apply (A.twistEquiv hA).injective
        simp [ha]
      have hb' : (A.twistEquiv hA).symm b = b := by
        apply (A.twistEquiv hA).injective
        simp [hb]
      rw [ha', hb']
    rw [hlin', hterm1, hterm2, wp_apply]
  have hmem : (⟨T.wp hR a b, T.wp_mem_cochain1 hR ha hb⟩ : T.Cochain1) ∈ T.Coboundaries1 hR :=
    T.wp_mem_coboundaries1 hR ha hb
  have hneg : -(⟨T.wp hR a b, T.wp_mem_cochain1 hR ha hb⟩ : T.Cochain1) ∈ T.Coboundaries1 hR :=
    Submodule.neg_mem _ hmem
  have heq_cochain : h₁.infinitesimalCocycle.1 - h₂.infinitesimalCocycle.1 =
      -(⟨T.wp hR a b, T.wp_mem_cochain1 hR ha hb⟩ : T.Cochain1) := by
    ext u
    change I₁ u - I₂ u = -T.wp hR a b u
    rw [← hdiff u, neg_sub]
  rw [heq_cochain]
  exact hneg

end LinearDeformations

/-! ### Concrete intended-domain non-vacuity witnesses -/

section NonVacuityWitness

/-- Concrete non-degenerate intended-domain witness on the non-abelian 4-dimensional regular
3-Hom-Lie algebra `detThreeHomLie ℚ 1 2 3` (with non-identity twist `α = diag(1, 2, 3, 6)`), its
regular adjoint representation, the identity embedding tensor `T = Id`, and two equivalent
nontrivial linear deformations `T_t = Id + t • Id` (via `a = b = e₀`, a nonzero `α`-fixed
vector). -/
theorem detThreeHomLie_equivalent_deformations_witness :
    let A := detThreeHomLie ℚ 1 2 3
    ∃ (hA : A.IsRegular) (hR : A.adjointRep.IsRegular)
      (T : EmbeddingTensor A A.adjointRep) (I₁ I₂ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ))
      (h₁ : IsLinearDeformation T I₁) (h₂ : IsLinearDeformation T I₂),
      A.br (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) ≠ 0 ∧
      A.twist ≠ LinearMap.id ∧
      I₁ ≠ 0 ∧
      AreEquivalentDeformations hA hR h₁ h₂ ∧
      T.cohomologyClass1 hR h₁.infinitesimalCocycle =
        T.cohomologyClass1 hR h₂.infinitesimalCocycle := by
  let A := detThreeHomLie ℚ 1 2 3
  have hA : A.IsRegular := detThreeHomLie_isRegular ℚ (by norm_num) (by norm_num) (by norm_num)
  have hR : A.adjointRep.IsRegular := (ThreeHomLieAlgebra.adjointRep_isRegular_iff A).mpr hA
  let T : EmbeddingTensor A A.adjointRep := EmbeddingTensor.idAdjoint A
  let I : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) := LinearMap.id
  have hdef : IsLinearDeformation T I := by
    intro t
    rw [isEmbeddingTensor_iff]
    refine ⟨fun u ↦ by simp [T, I], fun u v w ↦ ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, T, I, EmbeddingTensor.idAdjoint_apply,
      LinearMap.id_coe, id_eq]
    change A.br (u + t • u) (v + t • v) (w + t • w) =
      A.br (u + t • u) (v + t • v) w + t • A.br (u + t • u) (v + t • v) w
    simp only [ThreeHomLieAlgebra.br_add_right, ThreeHomLieAlgebra.br_smul_right]
  have hequiv : AreEquivalentDeformations hA hR hdef hdef := by
    rw [areEquivalentDeformations_iff_conditions]
    refine ⟨Pi.single 0 1, Pi.single 0 1, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [A, detThreeHomLie_twist]
    · ext i; fin_cases i <;> simp [A, detThreeHomLie_twist]
    · intro t
      have hhomL : ∀ x, deformationHomL A hA (Pi.single 0 1) (Pi.single 0 1) t x = x := by
        intro x; simp [deformationHomL_apply]
      have hhomV : ∀ u, deformationHomV A.adjointRep hR (Pi.single 0 1) (Pi.single 0 1) t u = u :=
        by intro u; simp [deformationHomV_apply]
      refine ⟨fun x y z ↦ by simp [hhomL], fun u ↦ by simp [hhomL, hhomV],
        fun x y u ↦ by simp [hhomL, hhomV]⟩
  refine ⟨hA, hR, T, I, I, hdef, hdef, detThreeHomLie_nontrivial_bracket ℚ 1 2 3, ?_, ?_,
    hequiv, cohomologyClass1_eq_of_equivalent hA hR hdef hdef hequiv⟩
  · intro h
    have h1 := congrFun (LinearMap.congr_fun h (Pi.single 1 1)) 1
    simp [detThreeHomLie_twist] at h1
  · intro h
    have h0 := congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 0
    simp [I] at h0

/-- Strengthened non-degenerate intended-domain witness on the non-abelian 4-dimensional regular
3-Hom-Lie algebra `detThreeHomLie ℚ 1 1 2` (with non-identity twist `α = diag(1, 1, 2, 2)`),
exhibiting a nonzero embedding tensor `T` and two **distinct** nonzero linear deformations
`I₁ ≠ I₂` whose equivalence is mediated by a nonzero coboundary `I₂ - I₁ = ℘(e₀, e₁) ≠ 0`,
confirming that `[I₁] = [I₂]` in `H¹_T(V, L)` holds non-trivially. -/
theorem detThreeHomLie_distinct_deformations_witness :
    let A := detThreeHomLie ℚ 1 1 2
    ∃ (hA : A.IsRegular) (R : ThreeHomLieRep A (Fin 4 → ℚ)) (hR : R.IsRegular)
      (T : EmbeddingTensor A R) (I₁ I₂ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ))
      (h₁ : IsLinearDeformation T I₁) (h₂ : IsLinearDeformation T I₂),
      A.br (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) ≠ 0 ∧
      A.twist ≠ LinearMap.id ∧
      (T : (Fin 4 → ℚ) → (Fin 4 → ℚ)) ≠ 0 ∧
      I₁ ≠ 0 ∧
      I₂ ≠ 0 ∧
      I₁ ≠ I₂ ∧
      AreEquivalentDeformations hA hR h₁ h₂ ∧
      T.cohomologyClass1 hR h₁.infinitesimalCocycle =
        T.cohomologyClass1 hR h₂.infinitesimalCocycle := by
  let A := detThreeHomLie ℚ 1 1 2
  have hA : A.IsRegular := detThreeHomLie_isRegular ℚ (by norm_num) (by norm_num) (by norm_num)
  let R : ThreeHomLieRep A (Fin 4 → ℚ) :=
    { rho := 0
      twist := A.twist
      rho_twist := fun _ _ ↦ by apply LinearMap.ext; intro _; simp
      rho_comm := fun _ _ _ _ ↦ by apply LinearMap.ext; intro _; simp
      rho_jacobi := fun _ _ _ _ ↦ by apply LinearMap.ext; intro _; simp }
  have hR : R.IsRegular :=
    (ThreeHomLieRep.isRegular_iff R).mpr ((ThreeHomLieAlgebra.isRegular_iff A).mp hA)
  have hR_act : ∀ x y u, R.act x y u = 0 := fun _ _ _ ↦ rfl
  let q₂ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
    (LinearMap.single ℚ (fun _ : Fin 4 ↦ ℚ) (2 : Fin 4)).comp
      (LinearMap.proj (2 : Fin 4))
  have hq₂_apply : ∀ v : Fin 4 → ℚ, q₂ v = Pi.single 2 (v 2) := fun _ ↦ rfl
  have hq₂_twist : ∀ u, q₂ (R.twist u) = A.twist (q₂ u) := by
    intro u; ext k; fin_cases k <;> simp [hq₂_apply, R, A, detThreeHomLie_twist]
  have hbr_q₂_self : ∀ p q r, A.br (q₂ p) (q₂ q) r = 0 := by
    intro p q r; ext k
    simp [hq₂_apply, A, detThreeHomLie_br_apply, det3Coord_def]
  have hbr_q₂_13 : ∀ p q r, A.br (q₂ p) q (q₂ r) = 0 := by
    intro p q r; ext k
    simp [hq₂_apply, A, detThreeHomLie_br_apply, det3Coord_def]
  have hbr_q₂_23 : ∀ p q r, A.br p (q₂ q) (q₂ r) = 0 := by
    intro p q r; ext k
    simp [hq₂_apply, A, detThreeHomLie_br_apply, det3Coord_def]
  let T : EmbeddingTensor A R :=
    { toLinearMap := q₂
      map_twist := hq₂_twist
      bracket_map := fun u v w ↦ by
        simp only [hR_act, map_zero, hbr_q₂_self] }
  let a : Fin 4 → ℚ := Pi.single 0 1
  let b : Fin 4 → ℚ := Pi.single 1 1
  have ha : A.twist a = a := by ext i; fin_cases i <;> simp [A, a, detThreeHomLie_twist]
  have hb : A.twist b = b := by ext i; fin_cases i <;> simp [A, b, detThreeHomLie_twist]
  let D : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
    (A.twistEquiv hA).symm.toLinearMap.comp (alt2 A.adMap a b)
  have hD_apply : ∀ x : Fin 4 → ℚ, D x = (A.twistEquiv hA).symm (A.br a b x) := fun _ ↦ rfl
  have hD_coord : ∀ x : Fin 4 → ℚ, D x = Pi.single 3 ((2 : ℚ)⁻¹ * x 2) := by
    intro x
    apply (A.twistEquiv hA).injective
    simp only [hD_apply, ThreeHomLieAlgebra.twistEquiv_apply,
      ThreeHomLieAlgebra.twist_twistEquiv_symm]
    ext k
    fin_cases k
    · simp [A, detThreeHomLie_br_apply, detThreeHomLie_twist]
    · simp [A, detThreeHomLie_br_apply, detThreeHomLie_twist]
    · simp [A, detThreeHomLie_br_apply, detThreeHomLie_twist]
    · simp only [Fin.reduceFinMk, A, a, b, detThreeHomLie_br_apply, ↓reduceIte, det3Coord_def,
        Pi.single_apply, detThreeHomLie_twist, diagTwist4_three]
      norm_num
      ring
  let p₃ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
    (LinearMap.single ℚ (fun _ : Fin 4 ↦ ℚ) (3 : Fin 4)).comp
      (LinearMap.proj (3 : Fin 4))
  have hp₃_apply : ∀ v : Fin 4 → ℚ, p₃ v = Pi.single 3 (v 3) := fun _ ↦ rfl
  have hp₃_twist : ∀ u, p₃ (R.twist u) = A.twist (p₃ u) := by
    intro u; ext k; fin_cases k <;> simp [hp₃_apply, R, A, detThreeHomLie_twist]
  have hD_twist : ∀ u, D (R.twist u) = A.twist (D u) := by
    intro u; ext k; fin_cases k <;> simp [hD_coord, R, A, detThreeHomLie_twist]
  have hD_p₃ : ∀ u, D (p₃ u) = 0 := by intro u; simp [hD_coord, hp₃_apply]
  have hD_q₂ : ∀ u, D (q₂ u) = D u := by intro u; simp [hD_coord, hq₂_apply]
  have hbr_p₃_left : ∀ p q r, A.br (p₃ p) q r = 0 := by
    intro p q r; ext k
    simp [hp₃_apply, A, detThreeHomLie_br_apply, det3Coord_def]
  have hbr_p₃_mid : ∀ p q r, A.br p (p₃ q) r = 0 := by
    intro p q r; ext k
    simp [hp₃_apply, A, detThreeHomLie_br_apply, det3Coord_def]
  have hbr_p₃_right : ∀ p q r, A.br p q (p₃ r) = 0 := by
    intro p q r; ext k
    simp [hp₃_apply, A, detThreeHomLie_br_apply, det3Coord_def]
  have hbr_D_left : ∀ p q r, A.br (D p) q r = 0 := by
    intro p q r; rw [hD_coord]; ext k
    simp [A, detThreeHomLie_br_apply, det3Coord_def]
  have hbr_D_mid : ∀ p q r, A.br p (D q) r = 0 := by
    intro p q r; rw [hD_coord]; ext k
    simp [A, detThreeHomLie_br_apply, det3Coord_def]
  have hbr_D_right : ∀ p q r, A.br p q (D r) = 0 := by
    intro p q r; rw [hD_coord]; ext k
    simp [A, detThreeHomLie_br_apply, det3Coord_def]
  have hDBr : ∀ p q r, D (A.br p q r) = 0 := by
    intro p q r; rw [hD_coord]; ext k
    simp [A, detThreeHomLie_br_apply]
  let I₁ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) := p₃ + D
  let I₂ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) := p₃
  have h₁ : IsLinearDeformation T I₁ := by
    rw [isLinearDeformation_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u; simp only [I₁, LinearMap.add_apply, map_add, hp₃_twist, hD_twist]
    · intro u v w
      change A.br (q₂ u) (q₂ v) (I₁ w) + A.br (q₂ u) (I₁ v) (q₂ w) + A.br (I₁ u) (q₂ v) (q₂ w) = _
      simp only [hR_act, map_zero, add_zero, hbr_q₂_self, hbr_q₂_13, hbr_q₂_23]
    · intro u v w
      change A.br (q₂ u) (I₁ v) (I₁ w) + A.br (I₁ u) (q₂ v) (I₁ w) + A.br (I₁ u) (I₁ v) (q₂ w) = _
      simp only [I₁, LinearMap.add_apply, hR_act, map_zero,
        ThreeHomLieAlgebra.br_add_mid, ThreeHomLieAlgebra.br_add_right,
        hbr_p₃_mid, hbr_p₃_right, hbr_D_mid, hbr_D_right, add_zero]
    · intro u v w
      simp only [I₁, LinearMap.add_apply, hR_act, map_zero,
        ThreeHomLieAlgebra.br_add_left,
        hbr_p₃_left, hbr_D_left, add_zero]
  have h₂ : IsLinearDeformation T I₂ := by
    rw [isLinearDeformation_iff]
    refine ⟨hp₃_twist, ?_, ?_, ?_⟩
    · intro u v w
      change A.br (q₂ u) (q₂ v) (p₃ w) + A.br (q₂ u) (p₃ v) (q₂ w) + A.br (p₃ u) (q₂ v) (q₂ w) = _
      simp only [hR_act, map_zero, add_zero, hbr_q₂_self, hbr_q₂_13, hbr_q₂_23]
    · intro u v w
      change A.br (q₂ u) (p₃ v) (p₃ w) + A.br (p₃ u) (q₂ v) (p₃ w) + A.br (p₃ u) (p₃ v) (q₂ w) = _
      simp only [hR_act, map_zero, add_zero, hbr_p₃_left, hbr_p₃_mid]
    · intro u v w
      simp only [I₂, hR_act, map_zero, hbr_p₃_left]
  have hequiv : AreEquivalentDeformations hA hR h₁ h₂ := by
    rw [areEquivalentDeformations_iff_conditions]
    refine ⟨a, b, ha, hb, fun t ↦ ?_⟩
    have hhomL : ∀ x, deformationHomL A hA a b t x = x + t • D x := fun _ ↦ rfl
    have hhomV : ∀ u, deformationHomV R hR a b t u = u := by
      intro u; simp [deformationHomV_apply, hR_act]
    refine ⟨?_, ?_, ?_⟩
    · intro x y z
      simp only [hhomL, hDBr, smul_zero, add_zero, ThreeHomLieAlgebra.br_add_left,
        ThreeHomLieAlgebra.br_add_mid, ThreeHomLieAlgebra.br_add_right,
        ThreeHomLieAlgebra.br_smul_left, ThreeHomLieAlgebra.br_smul_mid,
        ThreeHomLieAlgebra.br_smul_right, hbr_D_left, hbr_D_mid, hbr_D_right]
    · intro u
      simp only [hhomV, hhomL, LinearMap.add_apply, LinearMap.smul_apply]
      change q₂ u + t • (p₃ u + D u) = (q₂ u + t • p₃ u) + t • D (q₂ u + t • p₃ u)
      rw [map_add, map_smul, hD_q₂, hD_p₃, smul_zero, add_zero, smul_add]
      abel
    · intro x y u
      simp [hR_act, hhomV]
  refine ⟨hA, R, hR, T, I₁, I₂, h₁, h₂, detThreeHomLie_nontrivial_bracket ℚ 1 1 2, ?_, ?_, ?_, ?_,
    ?_, hequiv, cohomologyClass1_eq_of_equivalent hA hR h₁ h₂ hequiv⟩
  · intro h
    have h2 := congrFun (LinearMap.congr_fun h (Pi.single 2 1)) 2
    simp [detThreeHomLie_twist] at h2
  · intro h
    have h2 := congrFun (congrFun h (Pi.single 2 1)) 2
    simp [T, hq₂_apply] at h2
  · intro h
    have h3 := congrFun (LinearMap.congr_fun h (Pi.single 3 1)) 3
    simp [I₁, hp₃_apply, hD_coord] at h3
  · intro h
    have h3 := congrFun (LinearMap.congr_fun h (Pi.single 3 1)) 3
    simp [I₂, hp₃_apply] at h3
  · intro h
    have h3 := congrFun (LinearMap.congr_fun h (Pi.single 2 1)) 3
    simp [I₁, I₂, hp₃_apply, hD_coord] at h3

end NonVacuityWitness

end EmbeddingTensor

end Papers.arxiv_2307_00961
