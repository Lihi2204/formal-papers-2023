module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Doron Gepner,
   "Relationship between two Calabi--Yau orbifolds arising as hyper--surfaces in a quotient of
   the same weighted projective space", arXiv:2306.06667 (v1), https://arxiv.org/abs/2306.06667v1,
   DOI: https://doi.org/10.1016/j.nuclphysb.2023.116313. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.PartialMap
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Papers.arxiv_2306_06667.Defs
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic

/-!
# Weighted Hypersurface Schemes and Calabi--Yau Orbifold Quotients

Scheme-theoretic construction of quasi-homogeneous hypersurfaces $X_W \subseteq \mathbb{P}_K(w)$,
graded polynomial automorphisms inducing scheme isomorphisms over $\mathrm{Spec}(K)$, diagonal
finite-group symmetries $G_0 \le G \le G_{\mathrm{tot}}$, $G$-invariant affine open covers via
power-graded radical `Proj` morphisms, glued orbifold quotients $X_W / G$, and dense torus-chart
birationality for Belavin and Gepner (`arXiv:2306.06667v1`, Sections 1, 3, and 4).

## Main declarations

- `Papers.arxiv_2306_06667.weightedHypersurface`,
  `Papers.arxiv_2306_06667.weightedHypersurfaceι`,
  `Papers.arxiv_2306_06667.weightedHypersurfaceIsoOfGradedAlgEquiv`,
  `Papers.arxiv_2306_06667.weightedHypersurfaceIsoOfResonance`: scheme-theoretic hypersurface
  $X_W = \mathrm{Proj}(K[X]/\langle W \rangle) \hookrightarrow \mathbb{P}_K(w)$ and graded
  isomorphisms induced by invertible resonance transformations (`main.tex:98-111, 410-425`).
- `Papers.arxiv_2306_06667.diagPolyAlgEquiv`,
  `Papers.arxiv_2306_06667.diagDet`,
  `Papers.arxiv_2306_06667.IsSpecialDiagSymmetry`,
  `Papers.arxiv_2306_06667.gorensteinDiagElem`,
  `Papers.arxiv_2306_06667.IsAdmissibleOrbifoldGroup`: diagonal symmetries, $\mathrm{SL}(n, K)$
  determinant condition, and Gorenstein generator $g_0$ (`main.tex:112-139`).
- `Papers.arxiv_2306_06667.diagHypersurfaceAction`,
  `Papers.arxiv_2306_06667.hasInvariantAffineCover_diagHypersurfaceAction`,
  `Papers.arxiv_2306_06667.calabiYauOrbifold`,
  `Papers.arxiv_2306_06667.calabiYauOrbifoldProj`,
  `Papers.arxiv_2306_06667.calabiYauOrbifoldIsoOfEquivariantGradedAlgEquiv`,
  `Papers.arxiv_2306_06667.torusChartOpen`,
  `Papers.arxiv_2306_06667.birational_calabiYauOrbifold_of_dense_torusChart`: glued scheme
  quotient $X_W / G$, equivariant isomorphism descent, and torus-chart birationality.

## Source correspondence

- `main.tex` (`arXiv:2306.06667v1`):
  - Lines 98--145: weighted projective hypersurface $X_W \subseteq \mathbb{P}_{k_1,\dots,k_m}$,
    grading symmetry $g_0$, admissible group $G_0 \subseteq G \subseteq G_{\mathrm{tot}}$, and
    orbifold quotient $X_W / G$.
  - Lines 380--402: birationality of orbifolds via dense torus charts.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_06667

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry MvPolynomial

universe u

section WeightedHypersurface

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Universe-lifting $K$-algebra equivalence $K[X_0, \dots, X_{n-1}] \simeq_K
K[X_{\mathrm{up}(0)}, \dots, X_{\mathrm{up}(n-1)}]$ matching `weightedGradingSubmodule K w`. -/
noncomputable def uliftPolyAlgEquiv (K : Type u) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (ULift.{u} (Fin n)) K :=
  renameEquiv K Equiv.ulift.symm

@[simp, grind =] theorem uliftPolyAlgEquiv_X (K : Type u) [CommSemiring K] {n : ℕ} (i : Fin n) :
    uliftPolyAlgEquiv K n (X i) = X (ULift.up i) := by
  simp [uliftPolyAlgEquiv]

@[simp, grind =] theorem uliftPolyAlgEquiv_symm_X (K : Type u) [CommSemiring K] {n : ℕ}
    (i : ULift.{u} (Fin n)) :
    (uliftPolyAlgEquiv K n).symm (X i) = X i.down := by
  simp [uliftPolyAlgEquiv]

/-- `uliftPolyAlgEquiv` preserves and reflects weighted homogeneity of every degree $d$. -/
theorem isWeightedHomogeneous_uliftPolyAlgEquiv_iff (K : Type u) [CommSemiring K]
    {n d : ℕ} {w : Fin n → ℕ} {P : MvPolynomial (Fin n) K} :
    (uliftPolyAlgEquiv K n P).IsWeightedHomogeneous
        (fun i : ULift.{u} (Fin n) ↦ w i.down) d ↔
      P.IsWeightedHomogeneous w d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := isWeightedHomogeneous_aeval
      (w := fun i : ULift.{u} (Fin n) ↦ w i.down) (w' := w)
      (f := fun i ↦ X i.down) (fun i ↦ isWeightedHomogeneous_X K w i.down) h
    have heq : aeval (fun i : ULift.{u} (Fin n) ↦ (X i.down : MvPolynomial (Fin n) K))
        (uliftPolyAlgEquiv K n P) = P := by
      change (aeval (fun i : ULift.{u} (Fin n) ↦ (X i.down : MvPolynomial (Fin n) K))).comp
        (uliftPolyAlgEquiv K n).toAlgHom P = AlgHom.id K _ P
      congr 1; ext j; simp
    rwa [heq] at h'
  · have h' := isWeightedHomogeneous_aeval
      (w := w) (w' := fun i : ULift.{u} (Fin n) ↦ w i.down)
      (f := fun j : Fin n ↦ (X (ULift.up j) : MvPolynomial (ULift.{u} (Fin n)) K))
      (fun j ↦ isWeightedHomogeneous_X K (fun i : ULift.{u} (Fin n) ↦ w i.down) (ULift.up j)) h
    have heq : aeval (fun j : Fin n ↦ (X (ULift.up j) : MvPolynomial (ULift.{u} (Fin n)) K)) P =
        uliftPolyAlgEquiv K n P := by
      change aeval _ P = (uliftPolyAlgEquiv K n).toAlgHom P
      congr 1; ext j; simp
    rwa [← heq]

/-- Principal weighted homogeneous ideal $\langle W \rangle \subseteq K[X_0, \dots, X_{n-1}]$ for a
$w$-weighted homogeneous polynomial $W$ of degree $d$. -/
noncomputable def weightedHypersurfaceIdeal (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    HomogeneousIdeal (weightedGradingSubmodule K w) where
  toSubmodule := Ideal.span {uliftPolyAlgEquiv K n W}
  is_homogeneous' := Ideal.homogeneous_span _ _ fun y hy ↦ by
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact ⟨d, (mem_weightedHomogeneousSubmodule K _ d _).mpr
      ((isWeightedHomogeneous_uliftPolyAlgEquiv_iff K).mpr hW)⟩

/-- Underlying ideal of `weightedHypersurfaceIdeal`. -/
theorem weightedHypersurfaceIdeal_toIdeal (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    (weightedHypersurfaceIdeal K w W hW).toIdeal = Ideal.span {uliftPolyAlgEquiv K n W} := by rfl

/-- Quasi-homogeneous hypersurface scheme $X_W = \mathrm{Proj}(K[X_0, \dots, X_{n-1}] / \langle W
\rangle) \subseteq \mathbb{P}_K(w)$ (`main.tex:98-111`). -/
@[expose] noncomputable def weightedHypersurface (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) : Scheme.{u} :=
  Proj (weightedHypersurfaceIdeal K w W hW).quotientGrading

/-- Definitional unfolding of `weightedHypersurface`. -/
theorem weightedHypersurface_def (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    weightedHypersurface K w W hW = Proj (weightedHypersurfaceIdeal K w W hW).quotientGrading := by
  rfl

/-- Closed immersion $X_W \hookrightarrow \mathbb{P}_K(w)$. -/
noncomputable def weightedHypersurfaceι (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    weightedHypersurface K w W hW ⟶ weightedProjScheme K w :=
  weightedProjQuotientι K (weightedHypersurfaceIdeal K w W hW)

/-- `weightedHypersurfaceι` is a closed immersion of schemes. -/
instance instIsClosedImmersionWeightedHypersurfaceι (K : Type u) [Field K] {n d : ℕ}
    (w : Fin n → ℕ) (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    IsClosedImmersion (weightedHypersurfaceι K w W hW) :=
  instIsClosedImmersionWeightedProjQuotientι K (weightedHypersurfaceIdeal K w W hW)

/-- Structure morphism $X_W \to \mathrm{Spec}(K)$. -/
noncomputable def weightedHypersurfaceHom (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    weightedHypersurface K w W hW ⟶ Spec (.of K) :=
  Proj.toSpecCoeff (weightedHypersurfaceIdeal K w W hW).quotientGrading

private noncomputable def quotientGradedHomOfAlgEquiv (K : Type u) [Field K] {n d₁ d₂ : ℕ}
    {w₁ w₂ : Fin n → ℕ} {W₁ W₂ : MvPolynomial (Fin n) K}
    (hW₁ : W₁.IsWeightedHomogeneous w₁ d₁) (hW₂ : W₂.IsWeightedHomogeneous w₂ d₂)
    (e : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (he_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
      P.IsWeightedHomogeneous w₁ m → (e P).IsWeightedHomogeneous w₂ m)
    (he_ideal : e W₁ ∈ Ideal.span {W₂}) :
    (weightedHypersurfaceIdeal K w₁ W₁ hW₁).quotientGrading →+*ᵍ
      (weightedHypersurfaceIdeal K w₂ W₂ hW₂).quotientGrading where
  toRingHom := Ideal.quotientMap (weightedHypersurfaceIdeal K w₂ W₂ hW₂).toIdeal
    ((uliftPolyAlgEquiv K n).toAlgHom.comp
      (e.toAlgHom.comp (uliftPolyAlgEquiv K n).symm.toAlgHom)).toRingHom
    (by
      rw [weightedHypersurfaceIdeal_toIdeal, weightedHypersurfaceIdeal_toIdeal,
        Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      change uliftPolyAlgEquiv K n (e ((uliftPolyAlgEquiv K n).symm (uliftPolyAlgEquiv K n W₁))) ∈
        Ideal.span {uliftPolyAlgEquiv K n W₂}
      rw [AlgEquiv.symm_apply_apply]
      obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.mp he_ideal
      exact Ideal.mem_span_singleton'.mpr ⟨uliftPolyAlgEquiv K n Q, by rw [← map_mul, hQ]⟩)
  map_mem {m x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    change Ideal.Quotient.mk _ (uliftPolyAlgEquiv K n (e ((uliftPolyAlgEquiv K n).symm p))) ∈ _
    refine TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ?_
    rw [mem_weightedHomogeneousSubmodule, isWeightedHomogeneous_uliftPolyAlgEquiv_iff]
    refine he_grad m _ ?_
    have hp' : (uliftPolyAlgEquiv K n ((uliftPolyAlgEquiv K n).symm p)).IsWeightedHomogeneous
        (fun i : ULift.{u} (Fin n) ↦ w₁ i.down) m := by
      simpa [AlgEquiv.apply_symm_apply] using (mem_weightedHomogeneousSubmodule K _ m p).mp hp
    exact (isWeightedHomogeneous_uliftPolyAlgEquiv_iff K).mp hp'

/-- Any graded $K$-algebra equivalence $e : K[X] \simeq_K K[Y]$ preserving weighted degrees and
identifying $\langle W_1 \rangle$ with $\langle W_2 \rangle$ induces a scheme isomorphism
$X_{W_2} \cong X_{W_1}$ (`Proj.mapIso`). -/
noncomputable def weightedHypersurfaceIsoOfGradedAlgEquiv (K : Type u) [Field K] {n d₁ d₂ : ℕ}
    {w₁ w₂ : Fin n → ℕ} {W₁ W₂ : MvPolynomial (Fin n) K}
    (hW₁ : W₁.IsWeightedHomogeneous w₁ d₁) (hW₂ : W₂.IsWeightedHomogeneous w₂ d₂)
    (e : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (he_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
      P.IsWeightedHomogeneous w₁ m → (e P).IsWeightedHomogeneous w₂ m)
    (hesymm_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
      P.IsWeightedHomogeneous w₂ m → (e.symm P).IsWeightedHomogeneous w₁ m)
    (he_W₁ : e W₁ ∈ Ideal.span {W₂}) (he_W₂ : e.symm W₂ ∈ Ideal.span {W₁}) :
    weightedHypersurface K w₂ W₂ hW₂ ≅ weightedHypersurface K w₁ W₁ hW₁ :=
  Proj.mapIso
    (quotientGradedHomOfAlgEquiv K hW₁ hW₂ e he_grad he_W₁)
    (quotientGradedHomOfAlgEquiv K hW₂ hW₁ e.symm hesymm_grad he_W₂)
    (fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ p
      simp)
    (fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ p
      simp)

/-- When the positive weights $w_j \ge 1$ are pairwise distinct and all diagonal resonance
coefficients $a_{i, \delta_i} \neq 0$ are nonzero in $K$, the polynomial identity
$W_1(f_a(y)) = W_2(y)$ induces a scheme isomorphism $X_{W_2} \cong X_{W_1}$ (`main.tex:410-425`). -/
noncomputable def weightedHypersurfaceIsoOfResonance (K : Type u) [Field K] {n d : ℕ}
    {w : Fin n → ℕ} (hw : ∀ j : Fin n, 1 ≤ w j) (hinj : Function.Injective w)
    (a : Fin n → (Fin n → ℕ) → K) (hu : ∀ i : Fin n, a i (diagExponent i) ≠ 0)
    {W₁ W₂ : MvPolynomial (Fin n) K} (hW₁ : W₁.IsWeightedHomogeneous w d)
    (hW₂ : W₂.IsWeightedHomogeneous w d) (hkey : resonanceAlgHom w a W₁ = W₂) :
    weightedHypersurface K w W₂ hW₂ ≅ weightedHypersurface K w W₁ hW₁ :=
  let hu' : ∀ i : Fin n, IsUnit (a i (diagExponent i)) := fun i ↦ (hu i).isUnit
  weightedHypersurfaceIsoOfGradedAlgEquiv K hW₁ hW₂
    (resonanceAlgEquivOfDistinctWeights hw hinj a hu')
    (fun _ _ hP ↦ by
      rw [resonanceAlgEquivOfDistinctWeights_apply]
      exact isWeightedHomogeneous_resonanceAlgHom hw a hP)
    (fun _ _ hP ↦ isWeightedHomogeneous_resonanceAlgEquivOfDistinctWeights_symm hw hinj a hu' hP)
    (by rw [resonanceAlgEquivOfDistinctWeights_apply, hkey]; exact Ideal.mem_span_singleton_self _)
    (by
      have hsymm : (resonanceAlgEquivOfDistinctWeights hw hinj a hu').symm W₂ = W₁ :=
        (AlgEquiv.symm_apply_eq _).mpr (by rw [resonanceAlgEquivOfDistinctWeights_apply, hkey])
      rw [hsymm]; exact Ideal.mem_span_singleton_self _)

end WeightedHypersurface

section DiagonalOrbifold

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Diagonal $K$-algebra automorphism of $K[X_0, \dots, X_{n-1}]$ sending $X_i \mapsto \gamma_i X_i$
for $\gamma \in (K^\times)^n$ (`main.tex:120-128`). -/
noncomputable def diagPolyAlgEquiv {K : Type*} [CommSemiring K] {n : ℕ} (γ : Fin n → Kˣ) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ C (γ i : K) * X i) (aeval fun i ↦ C (↑(γ i)⁻¹ : K) * X i)
    (algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, aeval_C, algebraMap_eq, aeval_X]
      rw [← mul_assoc, ← map_mul]
      simp)
    (algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, aeval_C, algebraMap_eq, aeval_X]
      rw [← mul_assoc, ← map_mul]
      simp)

@[simp, grind =] theorem diagPolyAlgEquiv_X {K : Type*} [CommSemiring K] {n : ℕ}
    (γ : Fin n → Kˣ) (i : Fin n) :
    diagPolyAlgEquiv γ (X i) = C (γ i : K) * X i :=
  aeval_X _ i

@[simp, grind =] theorem diagPolyAlgEquiv_one {K : Type*} [CommSemiring K] {n : ℕ} :
    diagPolyAlgEquiv (1 : Fin n → Kˣ) = AlgEquiv.refl := by
  apply AlgEquiv.ext; intro P
  change (diagPolyAlgEquiv (1 : Fin n → Kˣ)).toAlgHom P = AlgHom.id K _ P
  congr 1; apply algHom_ext; intro i
  change diagPolyAlgEquiv (1 : Fin n → Kˣ) (X i) = X i
  simp

@[simp, grind =] theorem diagPolyAlgEquiv_mul {K : Type*} [CommSemiring K] {n : ℕ}
    (γ₁ γ₂ : Fin n → Kˣ) (P : MvPolynomial (Fin n) K) :
    diagPolyAlgEquiv (γ₁ * γ₂) P = diagPolyAlgEquiv γ₁ (diagPolyAlgEquiv γ₂ P) := by
  change (diagPolyAlgEquiv (γ₁ * γ₂)).toAlgHom P =
    ((diagPolyAlgEquiv γ₁).toAlgHom.comp (diagPolyAlgEquiv γ₂).toAlgHom) P
  congr 1; apply algHom_ext; intro i
  change diagPolyAlgEquiv (γ₁ * γ₂) (X i) = diagPolyAlgEquiv γ₁ (diagPolyAlgEquiv γ₂ (X i))
  simp only [diagPolyAlgEquiv_X, Pi.mul_apply, Units.val_mul, map_mul, ← algebraMap_eq,
    AlgEquiv.commutes]
  rw [← mul_assoc, mul_comm (algebraMap K _ ↑(γ₁ i))]

@[simp, grind =] theorem diagPolyAlgEquiv_symm {K : Type*} [CommSemiring K] {n : ℕ}
    (γ : Fin n → Kˣ) :
    (diagPolyAlgEquiv γ).symm = diagPolyAlgEquiv γ⁻¹ := by
  ext1; rfl

@[simp, grind =] theorem diagPolyAlgEquiv_monomialOfTuple {K : Type*} [CommSemiring K] {n : ℕ}
    (γ : Fin n → Kˣ) (e : Fin n → ℕ) :
    diagPolyAlgEquiv γ (monomialOfTuple K e) =
      C (∏ j : Fin n, (γ j : K) ^ e j) * monomialOfTuple K e := by
  rw [monomialOfTuple_eq_prod, map_prod]
  have hprod : (∏ j : Fin n, diagPolyAlgEquiv γ (X j ^ e j)) =
      ∏ j : Fin n, C ((γ j : K) ^ e j) * X j ^ e j :=
    Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, diagPolyAlgEquiv_X, mul_pow, map_pow]
  rw [hprod, Finset.prod_mul_distrib, ← map_prod, ← monomialOfTuple_eq_prod]

/-- Every diagonal rescaling preserves $w$-weighted homogeneity of every degree $m$. -/
theorem isWeightedHomogeneous_diagPolyAlgEquiv {K : Type*} [CommSemiring K] {n m : ℕ}
    (w : Fin n → ℕ) (γ : Fin n → Kˣ) {P : MvPolynomial (Fin n) K}
    (hP : P.IsWeightedHomogeneous w m) :
    (diagPolyAlgEquiv γ P).IsWeightedHomogeneous w m :=
  isWeightedHomogeneous_aeval (fun i ↦ by
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem (weightedHomogeneousSubmodule K w (w i)) (γ i : K)
      (isWeightedHomogeneous_X K w i)) hP

/-- Determinant $\det(\mathrm{diag}(\gamma)) = \prod_{i=0}^{n-1} \gamma_i \in K^\times$ of a
diagonal coordinate symmetry (`main.tex:129-135`). -/
def diagDet {K : Type*} [CommMonoid K] {n : ℕ} : (Fin n → Kˣ) →* Kˣ where
  toFun γ := ∏ i : Fin n, γ i
  map_one' := by simp
  map_mul' γ₁ γ₂ := by simp [Finset.prod_mul_distrib]

@[simp, grind =] theorem diagDet_apply {K : Type*} [CommMonoid K] {n : ℕ} (γ : Fin n → Kˣ) :
    diagDet γ = ∏ i : Fin n, γ i := by rfl

/-- Special diagonal symmetry of $W$: preserves $W$ and has determinant $1$ (`main.tex:120-135`). -/
def IsSpecialDiagSymmetry {K : Type*} [CommSemiring K] {n : ℕ} (W : MvPolynomial (Fin n) K)
    (γ : Fin n → Kˣ) : Prop :=
  diagPolyAlgEquiv γ W = W ∧ diagDet γ = 1

@[simp, grind =] theorem isSpecialDiagSymmetry_iff {K : Type*} [CommSemiring K] {n : ℕ}
    (W : MvPolynomial (Fin n) K) (γ : Fin n → Kˣ) :
    IsSpecialDiagSymmetry W γ ↔ diagPolyAlgEquiv γ W = W ∧ diagDet γ = 1 := Iff.rfl

/-- Canonical grading generator $g_0 = (\zeta^{w_0}, \dots, \zeta^{w_{n-1}}) \in (K^\times)^n$
attached to a $d$-th root of unity $\zeta \in K^\times$ (`main.tex:113-116, 134-137`). -/
def gorensteinDiagElem {K : Type*} [CommMonoid K] {n : ℕ} (ζ : Kˣ) (w : Fin n → ℕ) :
    Fin n → Kˣ :=
  fun i ↦ ζ ^ w i

@[simp, grind =] theorem gorensteinDiagElem_apply {K : Type*} [CommMonoid K] {n : ℕ}
    (ζ : Kˣ) (w : Fin n → ℕ) (i : Fin n) :
    gorensteinDiagElem ζ w i = ζ ^ w i := by rfl

/-- Under $\zeta^d = 1$ and the Calabi--Yau weight condition $\sum_i w_i = d$, the grading symmetry
$g_0 = (\zeta^{w_0}, \dots, \zeta^{w_{n-1}})$ preserves every degree-$d$ $w$-weighted homogeneous
polynomial $W$ and satisfies $\det(g_0) = 1$ (`main.tex:113-116, 134-137`). -/
theorem isSpecialDiagSymmetry_gorensteinDiagElem {K : Type*} [CommSemiring K] {n d : ℕ}
    {w : Fin n → ℕ} (hw : IsCalabiYauWeights w d) {ζ : Kˣ} (hζ : ζ ^ d = 1)
    {W : MvPolynomial (Fin n) K} (hW : W.IsWeightedHomogeneous w d) :
    IsSpecialDiagSymmetry W (gorensteinDiagElem ζ w) := by
  classical
  obtain ⟨_, hsum⟩ := (isCalabiYauWeights_iff w d).mp hw
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [W.as_sum]
    conv_rhs => rw [W.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hc : W.coeff s ≠ 0 := mem_support_iff.mp hs
    have hwt : ∑ i ∈ s.support, s i * w i = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hW hc
    change aeval (fun i ↦ C ((ζ ^ w i : Kˣ) : K) * X i) (monomial s (W.coeff s)) =
      monomial s (W.coeff s)
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, Units.val_pow_eq_pow_val, ← pow_mul, ← map_pow,
      ← map_prod, mul_comm (w _) (s _)]
    rw [Finset.prod_pow_eq_pow_sum, hwt, ← Units.val_pow_eq_pow_val, hζ, Units.val_one, map_one,
      one_mul]
    exact (monomial_eq (s := s) (a := W.coeff s)).symm.trans rfl
  · rw [diagDet_apply]
    simp only [gorensteinDiagElem_apply]
    rw [Finset.prod_pow_eq_pow_sum, hsum, hζ]

/-- Admissibility condition $G_0 \le \chi(G) \le G_{\mathrm{tot}}$ for an orbifold symmetry group
(`main.tex:120-139, 345-355`). -/
def IsAdmissibleOrbifoldGroup {K G : Type*} [CommSemiring K] [Group G] {n : ℕ}
    (W : MvPolynomial (Fin n) K) (ζ : Kˣ) (w : Fin n → ℕ) (χ : G →* (Fin n → Kˣ)) : Prop :=
  (∀ g : G, IsSpecialDiagSymmetry W (χ g)) ∧ gorensteinDiagElem ζ w ∈ χ.range

@[simp, grind =] theorem isAdmissibleOrbifoldGroup_iff {K G : Type*} [CommSemiring K] [Group G]
    {n : ℕ} (W : MvPolynomial (Fin n) K) (ζ : Kˣ) (w : Fin n → ℕ) (χ : G →* (Fin n → Kˣ)) :
    IsAdmissibleOrbifoldGroup W ζ w χ ↔
      (∀ g : G, IsSpecialDiagSymmetry W (χ g)) ∧ gorensteinDiagElem ζ w ∈ χ.range := Iff.rfl

/-- Diagonal symmetry $K$-algebra graded ring endomorphism of the quotient coordinate ring of
$X_W$. -/
noncomputable def diagQuotientGradedHom (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) (γ : Fin n → Kˣ)
    (hγ : diagPolyAlgEquiv γ W = W) :
    (weightedHypersurfaceIdeal K w W hW).quotientGrading →+*ᵍ
      (weightedHypersurfaceIdeal K w W hW).quotientGrading :=
  quotientGradedHomOfAlgEquiv K hW hW (diagPolyAlgEquiv γ)
    (fun _ _ hP ↦ isWeightedHomogeneous_diagPolyAlgEquiv w γ hP)
    (by rw [hγ]; exact Ideal.mem_span_singleton_self _)

/-- Action of `diagQuotientGradedHom` on quotient classes. -/
theorem diagQuotientGradedHom_mk (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) (γ : Fin n → Kˣ)
    (hγ : diagPolyAlgEquiv γ W = W) (p : MvPolynomial (ULift.{u} (Fin n)) K) :
    diagQuotientGradedHom K w W hW γ hγ (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (uliftPolyAlgEquiv K n
        (diagPolyAlgEquiv γ ((uliftPolyAlgEquiv K n).symm p))) := by rfl

/-- Surjectivity of `diagQuotientGradedHom` when the inverse diagonal symmetry also preserves $W$.
-/
theorem diagQuotientGradedHom_surjective (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) (γ : Fin n → Kˣ)
    (hγ : diagPolyAlgEquiv γ W = W) (hγ_inv : diagPolyAlgEquiv γ⁻¹ W = W) :
    Function.Surjective (diagQuotientGradedHom K w W hW γ hγ) := fun x ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨diagQuotientGradedHom K w W hW γ⁻¹ hγ_inv (Ideal.Quotient.mk _ p), ?_⟩
  rw [diagQuotientGradedHom_mk, diagQuotientGradedHom_mk, AlgEquiv.symm_apply_apply,
    ← diagPolyAlgEquiv_mul, mul_inv_cancel, diagPolyAlgEquiv_one, AlgEquiv.coe_refl, id_eq,
    AlgEquiv.apply_symm_apply]

/-- Irrelevant ideal mapping condition for `diagQuotientGradedHom`. -/
theorem irrelevant_le_map_diagQuotientGradedHom (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) (γ : Fin n → Kˣ)
    (hγ : diagPolyAlgEquiv γ W = W) (hγ_inv : diagPolyAlgEquiv γ⁻¹ W = W) :
    HomogeneousIdeal.irrelevant (weightedHypersurfaceIdeal K w W hW).quotientGrading ≤
      (HomogeneousIdeal.irrelevant (weightedHypersurfaceIdeal K w W hW).quotientGrading).map
        (diagQuotientGradedHom K w W hW γ hγ) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (diagQuotientGradedHom_surjective K w W hW γ hγ hγ_inv)

/-- Left action $G \to* \mathrm{Aut}(X_W)$ of a group of diagonal symmetries of $W$ on the weighted
hypersurface scheme $X_W \subseteq \mathbb{P}_K(w)$ (`main.tex:138-145`). -/
noncomputable def diagHypersurfaceAction (K : Type u) [Field K] {G : Type*} [Group G] {n d : ℕ}
    (w : Fin n → ℕ) (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d)
    (χ : G →* (Fin n → Kˣ)) (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) W = W) :
    G →* Aut (weightedHypersurface K w W hW) where
  toFun g := .of (Proj.mapIso
    (diagQuotientGradedHom K w W hW (χ g⁻¹) (hχ g⁻¹))
    (diagQuotientGradedHom K w W hW (χ g) (hχ g))
    (fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [diagQuotientGradedHom_mk, diagQuotientGradedHom_mk, AlgEquiv.symm_apply_apply,
        ← diagPolyAlgEquiv_mul, ← map_mul, inv_mul_cancel, map_one, diagPolyAlgEquiv_one,
        AlgEquiv.coe_refl, id_eq, AlgEquiv.apply_symm_apply])
    (fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [diagQuotientGradedHom_mk, diagQuotientGradedHom_mk, AlgEquiv.symm_apply_apply,
        ← diagPolyAlgEquiv_mul, ← map_mul, mul_inv_cancel, map_one, diagPolyAlgEquiv_one,
        AlgEquiv.coe_refl, id_eq, AlgEquiv.apply_symm_apply]))
  map_one' := by
    ext1; ext1
    change (Proj.mapIso _ _ _ _).hom = 𝟙 _
    rw [Proj.mapIso_hom]
    have h1 : diagQuotientGradedHom K w W hW (χ 1⁻¹) (hχ 1⁻¹) = GradedRingHom.id _ := by
      ext x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [diagQuotientGradedHom_mk]
    exact (Proj.map_congr h1 _ (by simp)).trans Proj.map_id
  map_mul' g₁ g₂ := by
    ext1; ext1
    change (Proj.mapIso _ _ _ _).hom = (Proj.mapIso _ _ _ _).hom ≫ (Proj.mapIso _ _ _ _).hom
    rw [Proj.mapIso_hom, Proj.mapIso_hom, Proj.mapIso_hom, ← Proj.map_comp]
    refine Proj.map_congr ?_ _ _
    ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [diagQuotientGradedHom_mk, GradedRingHom.comp_apply, diagQuotientGradedHom_mk,
      diagQuotientGradedHom_mk, AlgEquiv.symm_apply_apply, ← diagPolyAlgEquiv_mul, mul_inv_rev,
      map_mul]

/-- Explicit `Proj.map` identification of `(diagHypersurfaceAction K w W hW χ hχ g).asIso.hom`.
-/
theorem diagHypersurfaceAction_asIso_hom (K : Type u) [Field K] {G : Type*} [Group G] {n d : ℕ}
    (w : Fin n → ℕ) (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d)
    (χ : G →* (Fin n → Kˣ)) (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) W = W) (g : G)
    (hψ : HomogeneousIdeal.irrelevant (weightedHypersurfaceIdeal K w W hW).quotientGrading ≤
      (HomogeneousIdeal.irrelevant (weightedHypersurfaceIdeal K w W hW).quotientGrading).map
        (diagQuotientGradedHom K w W hW (χ g⁻¹) (hχ g⁻¹))) :
    (diagHypersurfaceAction K w W hW χ hχ g).asIso.hom =
      Proj.map (diagQuotientGradedHom K w W hW (χ g⁻¹) (hχ g⁻¹)) hψ := by
  change (Proj.mapIso _ _ _ _).hom = Proj.map _ hψ
  rw [Proj.mapIso_hom]

private lemma isAffineHom_mapOfIrrelevantLERadical {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical) :
    IsAffineHom (Proj.mapOfIrrelevantLERadical f hf) := by
  refine isAffineHom_of_forall_exists_isAffineOpen (Proj.mapOfIrrelevantLERadical f hf) fun x ↦ ?_
  obtain ⟨⟨i, s, hs⟩, y, rfl⟩ := (Proj.affineOpenCover 𝒜).openCover.exists_eq x
  have hx : Proj.awayι 𝒜 s hs i.pos y ∈ Proj.basicOpen 𝒜 s := by
    rw [← Proj.opensRange_awayι 𝒜 s hs i.pos]; exact ⟨y, rfl⟩
  refine ⟨Proj.basicOpen 𝒜 s, hx, Proj.isAffineOpen_basicOpen 𝒜 (f := s) hs i.pos, ?_⟩
  rw [Proj.mapOfIrrelevantLERadical_preimage_basicOpen]
  exact Proj.isAffineOpen_basicOpen ℬ (f := f s) (Graded.map_mem f hs) i.pos

private noncomputable def powerQuotientGradedHom (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) (N : ℕ) :
    weightedGradingSubmodule K (fun i ↦ N * w i) →+*ᵍ
      (weightedHypersurfaceIdeal K w W hW).quotientGrading where
  toRingHom := (Ideal.Quotient.mk (weightedHypersurfaceIdeal K w W hW).toIdeal).comp
    (aeval fun i : ULift.{u} (Fin n) ↦ (X i : MvPolynomial (ULift.{u} (Fin n)) K) ^ N).toRingHom
  map_mem {m p} hp := by
    refine TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_aeval
      (w := fun i : ULift.{u} (Fin n) ↦ N * w i.down)
      (w' := fun i : ULift.{u} (Fin n) ↦ w i.down)
      (f := fun i ↦ (X i : MvPolynomial (ULift.{u} (Fin n)) K) ^ N)
      (fun i ↦ by simpa [smul_eq_mul] using
        (isWeightedHomogeneous_X K (fun j : ULift.{u} (Fin n) ↦ w j.down) i).pow N)
      ((mem_weightedHomogeneousSubmodule K _ m p).mp hp)

private lemma irrelevant_le_radical_powerQuotientGradedHom (K : Type u) [Field K] {n d : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) (W : MvPolynomial (Fin n) K)
    (hW : W.IsWeightedHomogeneous w d) {N : ℕ} (hN : 0 < N) :
    HomogeneousIdeal.irrelevant (weightedHypersurfaceIdeal K w W hW).quotientGrading ≤
      ((HomogeneousIdeal.irrelevant (weightedGradingSubmodule K (fun i ↦ N * w i))).map
        (powerQuotientGradedHom K w W hW N)).radical := by
  classical
  let R := ((HomogeneousIdeal.irrelevant (weightedGradingSubmodule K (fun i ↦ N * w i))).map
    (powerQuotientGradedHom K w W hW N)).radical
  have hX_mem : ∀ i : ULift.{u} (Fin n),
      Ideal.Quotient.mk (weightedHypersurfaceIdeal K w W hW).toIdeal (X i) ∈ R.toIdeal := by
    intro i
    refine ⟨N, ?_⟩
    have hφX : powerQuotientGradedHom K w W hW N (X i) =
        Ideal.Quotient.mk (weightedHypersurfaceIdeal K w W hW).toIdeal (X i) ^ N := by
      rw [← map_pow]
      change Ideal.Quotient.mk _ (aeval _ (X i)) = _
      simp
    rw [← hφX]
    refine Ideal.mem_map_of_mem _ ?_
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ (Nat.mul_pos hN (hw i.down))
      ((mem_weightedHomogeneousSubmodule K _ (N * w i.down) (X i)).mpr
        (isWeightedHomogeneous_X K (fun j : ULift.{u} (Fin n) ↦ N * w j.down) i))
  refine (HomogeneousIdeal.irrelevant_le _).mpr fun m hm x hx ↦ ?_
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  have hp_hom : p.IsWeightedHomogeneous (fun i : ULift.{u} (Fin n) ↦ w i.down) m :=
    (mem_weightedHomogeneousSubmodule K _ m p).mp hp
  rw [p.as_sum, map_sum]
  refine R.toIdeal.sum_mem fun s hs ↦ ?_
  have hc : p.coeff s ≠ 0 := mem_support_iff.mp hs
  have hwt : ∑ i ∈ s.support, s i * w i.down = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hp_hom hc
  obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ : ∃ i₀ ∈ s.support, 0 < s i₀ := by
    by_contra! hall
    have h0 : ∑ i ∈ s.support, s i * w i.down = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [Nat.le_zero.mp (hall i hi)]
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi₀_pos.ne'
  rw [monomial_eq, map_mul, Finsupp.prod, ← Finset.mul_prod_erase _ _ hi₀_mem, hk, pow_succ,
    map_mul, map_mul]
  exact R.toIdeal.mul_mem_left _
    (R.toIdeal.mul_mem_right _ (R.toIdeal.mul_mem_left _ (hX_mem i₀)))

/-- Every finite group $G$ acting diagonally on $X_W \subseteq \mathbb{P}_K(w)$ ($w_i \ge 1$)
admits a $G$-invariant affine open cover (`HasInvariantAffineCover`). -/
theorem hasInvariantAffineCover_diagHypersurfaceAction (K : Type u) [Field K] {G : Type*}
    [Group G] [Finite G] {n d : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) (χ : G →* (Fin n → Kˣ))
    (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) W = W) :
    TauCeti.InvariantQuotient.HasInvariantAffineCover (diagHypersurfaceAction K w W hW χ hχ) := by
  let N := Nat.card G
  have hN : 0 < N := Nat.card_pos
  let φ := powerQuotientGradedHom K w W hW N
  have hrad := irrelevant_le_radical_powerQuotientGradedHom K hw W hW hN
  let π := Proj.mapOfIrrelevantLERadical φ hrad
  have haff : IsAffineHom π := isAffineHom_mapOfIrrelevantLERadical φ hrad
  refine @TauCeti.InvariantQuotient.hasInvariantAffineCover_of_isAffineHom
    (weightedHypersurface K w W hW) G _ (diagHypersurfaceAction K w W hW χ hχ)
    (Proj (weightedGradingSubmodule K (fun i ↦ N * w i))) π haff fun g ↦ ?_
  let ψ := diagQuotientGradedHom K w W hW (χ g⁻¹) (hχ g⁻¹)
  have hψ_surj : Function.Surjective ψ := fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨diagQuotientGradedHom K w W hW (χ g) (hχ g) (Ideal.Quotient.mk _ p), ?_⟩
    rw [diagQuotientGradedHom_mk, diagQuotientGradedHom_mk, AlgEquiv.symm_apply_apply,
      ← diagPolyAlgEquiv_mul, ← map_mul, inv_mul_cancel, map_one, diagPolyAlgEquiv_one,
      AlgEquiv.coe_refl, id_eq, AlgEquiv.apply_symm_apply]
  have hψ := HomogeneousIdeal.irrelevant_le_map_of_surjective ψ hψ_surj
  change (Proj.mapIso ψ _ _ _).hom ≫ Proj.mapOfIrrelevantLERadical φ hrad =
    Proj.mapOfIrrelevantLERadical φ hrad
  rw [Proj.mapIso_hom, ← Proj.mapOfIrrelevantLERadical_eq_map ψ hψ,
    ← Proj.mapOfIrrelevantLERadical_comp]
  refine Proj.mapOfIrrelevantLERadical_congr ?_ _ _
  ext p
  change (ψ.toRingHom.comp φ.toRingHom) p = φ.toRingHom p
  congr 1
  apply ringHom_ext
  · intro c
    change ψ (φ (C c)) = φ (C c)
    have hφC : φ (C c) = Ideal.Quotient.mk _ (C c) := by
      change Ideal.Quotient.mk _ (aeval _ (C c)) = _
      rw [aeval_C, algebraMap_eq]
    rw [hφC, diagQuotientGradedHom_mk, ← algebraMap_eq (R := K), AlgEquiv.commutes,
      AlgEquiv.commutes, AlgEquiv.commutes, algebraMap_eq]
  · intro i
    rw [RingHom.comp_apply]
    change ψ (φ (X i)) = φ (X i)
    have hφX : φ (X i) = Ideal.Quotient.mk _ (X i ^ N) := by
      change Ideal.Quotient.mk _ (aeval _ (X i)) = _
      simp
    rw [hφX, diagQuotientGradedHom_mk]
    congr 1
    rw [map_pow, uliftPolyAlgEquiv_symm_X, map_pow, diagPolyAlgEquiv_X, mul_pow, ← map_pow,
      map_mul, map_pow, map_pow]
    have hpow : (χ g⁻¹ i.down) ^ N = 1 := by
      rw [← Pi.pow_apply, ← map_pow, pow_card_eq_one', map_one, Pi.one_apply]
    have hpowK : ((χ g⁻¹ i.down : Kˣ) : K) ^ N = 1 := by
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
    rw [← algebraMap_eq (R := K), AlgEquiv.commutes, algebraMap_eq, ← map_pow, hpowK, map_one,
      one_mul, map_pow, uliftPolyAlgEquiv_X]

/-- Calabi--Yau orbifold scheme $X_W / G$, constructed as the glued quotient of the weighted
hypersurface $X_W \subseteq \mathbb{P}_K(w)$ by a finite group $G$ of diagonal symmetries
(`main.tex:98-145`). -/
@[expose] noncomputable def calabiYauOrbifold (K : Type u) [Field K] {G : Type*} [Group G]
    [Finite G] {n d : ℕ} (w : Fin n → ℕ) (W : MvPolynomial (Fin n) K)
    (hW : W.IsWeightedHomogeneous w d) (χ : G →* (Fin n → Kˣ))
    (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) W = W) : Scheme.{u} :=
  TauCeti.InvariantQuotient.quotient (diagHypersurfaceAction K w W hW χ hχ)

/-- Definitional unfolding of `calabiYauOrbifold`. -/
theorem calabiYauOrbifold_def (K : Type u) [Field K] {G : Type*} [Group G] [Finite G]
    {n d : ℕ} (w : Fin n → ℕ) (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d)
    (χ : G →* (Fin n → Kˣ)) (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) W = W) :
    calabiYauOrbifold K w W hW χ hχ =
      TauCeti.InvariantQuotient.quotient (diagHypersurfaceAction K w W hW χ hχ) := by rfl

/-- Canonical surjective integral quotient morphism $\pi : X_W \to X_W / G$. -/
noncomputable def calabiYauOrbifoldProj (K : Type u) [Field K] {G : Type*} [Group G] [Finite G]
    {n d : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) (W : MvPolynomial (Fin n) K)
    (hW : W.IsWeightedHomogeneous w d) (χ : G →* (Fin n → Kˣ))
    (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) W = W) :
    weightedHypersurface K w W hW ⟶ calabiYauOrbifold K w W hW χ hχ :=
  TauCeti.InvariantQuotient.projection (diagHypersurfaceAction K w W hW χ hχ)
    (hasInvariantAffineCover_diagHypersurfaceAction K hw W hW χ hχ)

private lemma quotientGradedHomOfAlgEquiv_mk (K : Type u) [Field K] {n d₁ d₂ : ℕ}
    {w₁ w₂ : Fin n → ℕ} {W₁ W₂ : MvPolynomial (Fin n) K}
    (hW₁ : W₁.IsWeightedHomogeneous w₁ d₁) (hW₂ : W₂.IsWeightedHomogeneous w₂ d₂)
    (e : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (he_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
      P.IsWeightedHomogeneous w₁ m → (e P).IsWeightedHomogeneous w₂ m)
    (he_ideal : e W₁ ∈ Ideal.span {W₂}) (p : MvPolynomial (ULift.{u} (Fin n)) K) :
    quotientGradedHomOfAlgEquiv K hW₁ hW₂ e he_grad he_ideal (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (uliftPolyAlgEquiv K n (e ((uliftPolyAlgEquiv K n).symm p))) := by rfl

/-- Any $G$-equivariant graded $K$-algebra equivalence $e : K[X] \simeq_K K[Y]$ identifying
$\langle W_1 \rangle$ with $\langle W_2 \rangle$ descends to an isomorphism of Calabi--Yau
orbifolds $X_{W_2} / G \cong X_{W_1} / G$ (`main.tex:140-145, 410-425`). -/
noncomputable def calabiYauOrbifoldIsoOfEquivariantGradedAlgEquiv (K : Type u) [Field K]
    {G : Type*} [Group G] [Finite G] {n d₁ d₂ : ℕ} {w₁ w₂ : Fin n → ℕ}
    (hw₁ : ∀ i : Fin n, 1 ≤ w₁ i) (hw₂ : ∀ i : Fin n, 1 ≤ w₂ i)
    {W₁ W₂ : MvPolynomial (Fin n) K} (hW₁ : W₁.IsWeightedHomogeneous w₁ d₁)
    (hW₂ : W₂.IsWeightedHomogeneous w₂ d₂)
    (χ₁ χ₂ : G →* (Fin n → Kˣ))
    (hχ₁ : ∀ g : G, diagPolyAlgEquiv (χ₁ g) W₁ = W₁)
    (hχ₂ : ∀ g : G, diagPolyAlgEquiv (χ₂ g) W₂ = W₂)
    (e : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (he_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
      P.IsWeightedHomogeneous w₁ m → (e P).IsWeightedHomogeneous w₂ m)
    (hesymm_grad : ∀ m : ℕ, ∀ P : MvPolynomial (Fin n) K,
      P.IsWeightedHomogeneous w₂ m → (e.symm P).IsWeightedHomogeneous w₁ m)
    (he_W₁ : e W₁ ∈ Ideal.span {W₂}) (he_W₂ : e.symm W₂ ∈ Ideal.span {W₁})
    (he_equiv : ∀ g : G, ∀ P : MvPolynomial (Fin n) K,
      e (diagPolyAlgEquiv (χ₁ g) P) = diagPolyAlgEquiv (χ₂ g) (e P)) :
    calabiYauOrbifold K w₂ W₂ hW₂ χ₂ hχ₂ ≅ calabiYauOrbifold K w₁ W₁ hW₁ χ₁ hχ₁ := by
  let σ₁ := diagHypersurfaceAction K w₁ W₁ hW₁ χ₁ hχ₁
  let σ₂ := diagHypersurfaceAction K w₂ W₂ hW₂ χ₂ hχ₂
  let hcov₁ := hasInvariantAffineCover_diagHypersurfaceAction K hw₁ W₁ hW₁ χ₁ hχ₁
  let hcov₂ := hasInvariantAffineCover_diagHypersurfaceAction K hw₂ W₂ hW₂ χ₂ hχ₂
  let isoX := weightedHypersurfaceIsoOfGradedAlgEquiv K hW₁ hW₂ e he_grad hesymm_grad he_W₁ he_W₂
  have hinter : ∀ g : G,
      (σ₂ g).asIso.hom ≫ isoX.hom = isoX.hom ≫ (σ₁ g).asIso.hom := by
    intro g
    let ψ₂ := diagQuotientGradedHom K w₂ W₂ hW₂ (χ₂ g⁻¹) (hχ₂ g⁻¹)
    let ψ₁ := diagQuotientGradedHom K w₁ W₁ hW₁ (χ₁ g⁻¹) (hχ₁ g⁻¹)
    let φ₁₂ := quotientGradedHomOfAlgEquiv K hW₁ hW₂ e he_grad he_W₁
    have hψ₂_surj : Function.Surjective ψ₂ := fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨diagQuotientGradedHom K w₂ W₂ hW₂ (χ₂ g) (hχ₂ g) (Ideal.Quotient.mk _ p), ?_⟩
      rw [diagQuotientGradedHom_mk, diagQuotientGradedHom_mk, AlgEquiv.symm_apply_apply,
        ← diagPolyAlgEquiv_mul, ← map_mul, inv_mul_cancel, map_one, diagPolyAlgEquiv_one,
        AlgEquiv.coe_refl, id_eq, AlgEquiv.apply_symm_apply]
    have hψ₁_surj : Function.Surjective ψ₁ := fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨diagQuotientGradedHom K w₁ W₁ hW₁ (χ₁ g) (hχ₁ g) (Ideal.Quotient.mk _ p), ?_⟩
      rw [diagQuotientGradedHom_mk, diagQuotientGradedHom_mk, AlgEquiv.symm_apply_apply,
        ← diagPolyAlgEquiv_mul, ← map_mul, inv_mul_cancel, map_one, diagPolyAlgEquiv_one,
        AlgEquiv.coe_refl, id_eq, AlgEquiv.apply_symm_apply]
    have hφ₁₂_surj : Function.Surjective φ₁₂ := fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨quotientGradedHomOfAlgEquiv K hW₂ hW₁ e.symm hesymm_grad he_W₂
        (Ideal.Quotient.mk _ p), ?_⟩
      rw [quotientGradedHomOfAlgEquiv_mk, quotientGradedHomOfAlgEquiv_mk,
        AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    have hψ₂_irr := HomogeneousIdeal.irrelevant_le_map_of_surjective ψ₂ hψ₂_surj
    have hψ₁_irr := HomogeneousIdeal.irrelevant_le_map_of_surjective ψ₁ hψ₁_surj
    have hφ₁₂_irr := HomogeneousIdeal.irrelevant_le_map_of_surjective φ₁₂ hφ₁₂_surj
    have hσ₂ : (σ₂ g).asIso.hom = Proj.map ψ₂ hψ₂_irr := by
      dsimp [σ₂, diagHypersurfaceAction, ψ₂]
      exact Proj.mapIso_hom _ _ _ _
    have hσ₁ : (σ₁ g).asIso.hom = Proj.map ψ₁ hψ₁_irr := by
      dsimp [σ₁, diagHypersurfaceAction, ψ₁]
      exact Proj.mapIso_hom _ _ _ _
    have hisoX : isoX.hom = Proj.map φ₁₂ hφ₁₂_irr := by
      dsimp [isoX, weightedHypersurfaceIsoOfGradedAlgEquiv, φ₁₂]
      exact Proj.mapIso_hom _ _ _ _
    have heq_hom : φ₁₂.comp ψ₁ = ψ₂.comp φ₁₂ := by
      ext x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply, diagQuotientGradedHom_mk,
        quotientGradedHomOfAlgEquiv_mk, quotientGradedHomOfAlgEquiv_mk, diagQuotientGradedHom_mk,
        AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, he_equiv g⁻¹]
    rw [hσ₂, hσ₁, hisoX]
    exact (Proj.map_comp φ₁₂ ψ₂ hφ₁₂_irr hψ₂_irr).symm.trans
      ((Proj.map_congr heq_hom.symm _ _).trans (Proj.map_comp ψ₁ φ₁₂ hψ₁_irr hφ₁₂_irr))
  have hinter_inv : ∀ g : G,
      (σ₁ g).asIso.hom ≫ isoX.inv = isoX.inv ≫ (σ₂ g).asIso.hom :=
    fun g ↦ by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hinter g]
  have hp₁ : ∀ g : G,
      (σ₂ g).asIso.hom ≫ (isoX.hom ≫ TauCeti.InvariantQuotient.projection σ₁ hcov₁) =
        isoX.hom ≫ TauCeti.InvariantQuotient.projection σ₁ hcov₁ := by
    intro g
    rw [← Category.assoc, hinter g, Category.assoc, TauCeti.InvariantQuotient.asIso_hom_projection]
  have hp₂ : ∀ g : G,
      (σ₁ g).asIso.hom ≫ (isoX.inv ≫ TauCeti.InvariantQuotient.projection σ₂ hcov₂) =
        isoX.inv ≫ TauCeti.InvariantQuotient.projection σ₂ hcov₂ := by
    intro g
    rw [← Category.assoc, hinter_inv g, Category.assoc,
      TauCeti.InvariantQuotient.asIso_hom_projection]
  refine
    { hom := TauCeti.InvariantQuotient.desc σ₂
        (isoX.hom ≫ TauCeti.InvariantQuotient.projection σ₁ hcov₁) hp₁
      inv := TauCeti.InvariantQuotient.desc σ₁
        (isoX.inv ≫ TauCeti.InvariantQuotient.projection σ₂ hcov₂) hp₂
      hom_inv_id := TauCeti.InvariantQuotient.hom_ext hcov₂ <| by
        change TauCeti.InvariantQuotient.projection σ₂ hcov₂ ≫
            TauCeti.InvariantQuotient.desc σ₂ _ hp₁ ≫
              TauCeti.InvariantQuotient.desc σ₁ _ hp₂ =
          TauCeti.InvariantQuotient.projection σ₂ hcov₂ ≫ 𝟙 _
        rw [← Category.assoc, TauCeti.InvariantQuotient.projection_desc, Category.assoc,
          TauCeti.InvariantQuotient.projection_desc, ← Category.assoc, isoX.hom_inv_id,
          Category.id_comp, Category.comp_id]
      inv_hom_id := TauCeti.InvariantQuotient.hom_ext hcov₁ <| by
        change TauCeti.InvariantQuotient.projection σ₁ hcov₁ ≫
            TauCeti.InvariantQuotient.desc σ₁ _ hp₂ ≫
              TauCeti.InvariantQuotient.desc σ₂ _ hp₁ =
          TauCeti.InvariantQuotient.projection σ₁ hcov₁ ≫ 𝟙 _
        rw [← Category.assoc, TauCeti.InvariantQuotient.projection_desc, Category.assoc,
          TauCeti.InvariantQuotient.projection_desc, ← Category.assoc, isoX.inv_hom_id,
          Category.id_comp, Category.comp_id] }

/-- Coordinate product element $\overline{\prod_{i=0}^{n-1} X_i}$ in the graded coordinate ring of
$X_W$. -/
noncomputable def coordProdQuotient (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    MvPolynomial (ULift.{u} (Fin n)) K ⧸ (weightedHypersurfaceIdeal K w W hW).toIdeal :=
  Ideal.Quotient.mk _ (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1))

/-- Definitional unfolding of `coordProdQuotient`. -/
theorem coordProdQuotient_def (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    coordProdQuotient K w W hW =
      Ideal.Quotient.mk _ (uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)) := by
  rfl

/-- Homogeneous degree membership of `coordProdQuotient` in degree $\sum_i w_i$. -/
theorem coordProdQuotient_mem_piece (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    coordProdQuotient K w W hW ∈
      (weightedHypersurfaceIdeal K w W hW).quotientGrading (∑ i : Fin n, w i) := by
  refine TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ?_
  rw [mem_weightedHomogeneousSubmodule, isWeightedHomogeneous_uliftPolyAlgEquiv_iff]
  have hd : weightedDegree w (fun _ : Fin n ↦ 1) = ∑ i : Fin n, w i := by simp
  rw [← hd]
  exact isWeightedHomogeneous_monomialOfTuple K w (fun _ : Fin n ↦ 1)

/-- Principal torus chart $D_+(\overline{\prod_i X_i}) \subseteq X_W$ as a $G$-invariant affine
open of `weightedHypersurface K w W hW` (`main.tex:380-402`). -/
noncomputable def torusChartOpen (K : Type u) [Field K] {G : Type*} [Group G] {n d : ℕ}
    [NeZero n] {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) (W : MvPolynomial (Fin n) K)
    (hW : W.IsWeightedHomogeneous w d) (χ : G →* (Fin n → Kˣ))
    (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) W = W) :
    TauCeti.InvariantQuotient.InvariantAffineOpens (diagHypersurfaceAction K w W hW χ hχ) := by
  have hsum_pos : 0 < ∑ i : Fin n, w i :=
    Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  refine ⟨Proj.basicOpen (weightedHypersurfaceIdeal K w W hW).quotientGrading
    (coordProdQuotient K w W hW),
    Proj.isAffineOpen_basicOpen (weightedHypersurfaceIdeal K w W hW).quotientGrading
      (f := coordProdQuotient K w W hW) (coordProdQuotient_mem_piece K w W hW) hsum_pos,
    (Scheme.Opens.isInvariant_iff).mpr fun g ↦ ?_⟩
  change (Proj.mapIso _ _ _ _).hom ⁻¹ᵁ Proj.basicOpen _ _ = Proj.basicOpen _ _
  rw [Proj.mapIso_hom, Proj.map_preimage_basicOpen]
  have hunit : ∃ u : (MvPolynomial (ULift.{u} (Fin n)) K ⧸
      (weightedHypersurfaceIdeal K w W hW).toIdeal)ˣ,
      diagQuotientGradedHom K w W hW (χ g⁻¹) (hχ g⁻¹) (coordProdQuotient K w W hW) =
        (u : _) * coordProdQuotient K w W hW := by
    let c : Kˣ := ∏ j : Fin n, χ g⁻¹ j
    refine ⟨Units.map ((Ideal.Quotient.mk _).comp (C : K →+* _)).toMonoidHom c, ?_⟩
    rw [coordProdQuotient, diagQuotientGradedHom_mk, AlgEquiv.symm_apply_apply,
      diagPolyAlgEquiv_monomialOfTuple]
    have hprod1 : (∏ j : Fin n, ((χ g⁻¹ j : Kˣ) : K) ^ 1) = (c : K) := by
      simp [c]
    rw [hprod1, ← algebraMap_eq (R := K), map_mul, AlgEquiv.commutes, algebraMap_eq]
    rfl
  obtain ⟨u, hu⟩ := hunit
  rw [hu]
  ext p
  change (u : _) * coordProdQuotient K w W hW ∉ p.asHomogeneousIdeal.toIdeal ↔
    coordProdQuotient K w W hW ∉ p.asHomogeneousIdeal.toIdeal
  rw [Ideal.unit_mul_mem_iff_mem _ u.isUnit]

/-- Underlying open subset of `torusChartOpen`. -/
theorem torusChartOpen_fst (K : Type u) [Field K] {G : Type*} [Group G] {n d : ℕ}
    [NeZero n] {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) (W : MvPolynomial (Fin n) K)
    (hW : W.IsWeightedHomogeneous w d) (χ : G →* (Fin n → Kˣ))
    (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) W = W) :
    (torusChartOpen K hw W hW χ hχ).1 =
      Proj.basicOpen (weightedHypersurfaceIdeal K w W hW).quotientGrading
        (coordProdQuotient K w W hW) := by
  rfl

/-- If the torus chart $D_+(\overline{\prod_i X_i})$ is dense in $X_W$, then the induced open
chart $\mathrm{Spec}\,\Gamma(X_W, D_+(\overline{\prod_i X_i}))^G \hookrightarrow X_W / G$ is
birational (`Scheme.Hom.birational`). -/
theorem birational_torusChart_calabiYauOrbifold (K : Type u) [Field K] {G : Type*} [Group G]
    [Finite G] {n d : ℕ} [NeZero n] {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) (χ : G →* (Fin n → Kˣ))
    (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) W = W)
    (hdense : Dense ((torusChartOpen K hw W hW χ hχ).1 : Set (weightedHypersurface K w W hW))) :
    Scheme.Birational
      ((TauCeti.InvariantQuotient.chartDiagram (diagHypersurfaceAction K w W hW χ hχ)).obj
        (torusChartOpen K hw W hW χ hχ))
      (calabiYauOrbifold K w W hW χ hχ) := by
  let σ := diagHypersurfaceAction K w W hW χ hχ
  let U := torusChartOpen K hw W hW χ hχ
  let ι := TauCeti.InvariantQuotient.chartι σ U
  have hopen : IsOpenImmersion ι := TauCeti.InvariantQuotient.instIsOpenImmersionChartι U
  have hdom : IsDominant ι := by
    rw [isDominant_iff]
    intro z
    let hcov := hasInvariantAffineCover_diagHypersurfaceAction K hw W hW χ hχ
    have hsurj := (TauCeti.InvariantQuotient.projection σ hcov).surjective
    have hcont := (TauCeti.InvariantQuotient.projection σ hcov).continuous
    let img : Set (calabiYauOrbifold K w W hW χ hχ) :=
      closure ((TauCeti.InvariantQuotient.projection σ hcov) '' (U.1 : Set _))
    have hcl : (U.1 : Set _) ⊆ (TauCeti.InvariantQuotient.projection σ hcov) ⁻¹' img :=
      Set.subset_preimage_image (TauCeti.InvariantQuotient.projection σ hcov) (U.1 : Set _) |>.trans
        (Set.preimage_mono subset_closure)
    have hpre : IsClosed ((TauCeti.InvariantQuotient.projection σ hcov) ⁻¹' img) :=
      isClosed_closure.preimage hcont
    have hmem_im : ∀ x : weightedHypersurface K w W hW,
        TauCeti.InvariantQuotient.projection σ hcov x ∈ img := fun x ↦
      hpre.closure_subset_iff.mpr hcl (hdense x)
    have hz_cl : z ∈ img := by
      obtain ⟨x, rfl⟩ := hsurj z
      exact hmem_im x
    refine closure_mono ?_ hz_cl
    rintro _ ⟨x, hxU, rfl⟩
    obtain ⟨p, rfl⟩ := U.2.1.range_fromSpec.ge hxU
    let _ := Scheme.sectionsMulSemiringAction σ U.2.2
    refine ⟨TauCeti.AffineInvariantQuotient.projection Γ(_, U.1) G p, ?_⟩
    exact congr($(TauCeti.InvariantQuotient.fromSpec_projection hcov U) p).symm
  exact @Scheme.Hom.birational _ _ ι hopen hdom

/-- Two Calabi--Yau orbifolds $X_{W_1}/G_1$ and $X_{W_2}/G_2$ with dense principal torus charts and
isomorphic invariant torus-chart coordinate rings are birational (`main.tex:380-402`). -/
theorem birational_calabiYauOrbifold_of_dense_torusChart (K : Type u) [Field K]
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    {n d₁ d₂ : ℕ} [NeZero n] {w₁ w₂ : Fin n → ℕ}
    (hw₁ : ∀ i : Fin n, 1 ≤ w₁ i) (hw₂ : ∀ i : Fin n, 1 ≤ w₂ i)
    {W₁ W₂ : MvPolynomial (Fin n) K}
    (hW₁ : W₁.IsWeightedHomogeneous w₁ d₁) (hW₂ : W₂.IsWeightedHomogeneous w₂ d₂)
    (χ₁ : G₁ →* (Fin n → Kˣ)) (χ₂ : G₂ →* (Fin n → Kˣ))
    (hχ₁ : ∀ g : G₁, diagPolyAlgEquiv (χ₁ g) W₁ = W₁)
    (hχ₂ : ∀ g : G₂, diagPolyAlgEquiv (χ₂ g) W₂ = W₂)
    (hdense₁ : Dense ((torusChartOpen K hw₁ W₁ hW₁ χ₁ hχ₁).1 :
      Set (weightedHypersurface K w₁ W₁ hW₁)))
    (hdense₂ : Dense ((torusChartOpen K hw₂ W₂ hW₂ χ₂ hχ₂).1 :
      Set (weightedHypersurface K w₂ W₂ hW₂)))
    (hiso :
      let U₁ := torusChartOpen K hw₁ W₁ hW₁ χ₁ hχ₁
      let U₂ := torusChartOpen K hw₂ W₂ hW₂ χ₂ hχ₂
      let := Scheme.sectionsMulSemiringAction (diagHypersurfaceAction K w₁ W₁ hW₁ χ₁ hχ₁) U₁.2.2
      let := Scheme.sectionsMulSemiringAction (diagHypersurfaceAction K w₂ W₂ hW₂ χ₂ hχ₂) U₂.2.2
      Nonempty (FixedPoints.subring Γ(_, U₁.1) G₁ ≃+* FixedPoints.subring Γ(_, U₂.1) G₂)) :
    Scheme.Birational
      (calabiYauOrbifold K w₁ W₁ hW₁ χ₁ hχ₁)
      (calabiYauOrbifold K w₂ W₂ hW₂ χ₂ hχ₂) := by
  obtain ⟨e⟩ := hiso
  have hb₁ := birational_torusChart_calabiYauOrbifold K hw₁ W₁ hW₁ χ₁ hχ₁ hdense₁
  have hb₂ := birational_torusChart_calabiYauOrbifold K hw₂ W₂ hW₂ χ₂ hχ₂ hdense₂
  let specIso :
      (TauCeti.InvariantQuotient.chartDiagram (diagHypersurfaceAction K w₁ W₁ hW₁ χ₁ hχ₁)).obj
        (torusChartOpen K hw₁ W₁ hW₁ χ₁ hχ₁) ≅
      (TauCeti.InvariantQuotient.chartDiagram (diagHypersurfaceAction K w₂ W₂ hW₂ χ₂ hχ₂)).obj
        (torusChartOpen K hw₂ W₂ hW₂ χ₂ hχ₂) :=
    { hom := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom e.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        refine (congrArg Spec.map ?_).trans (Spec.map_id _)
        ext : 1; simp
      inv_hom_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        refine (congrArg Spec.map ?_).trans (Spec.map_id _)
        ext : 1; simp }
  have hmid : Scheme.Birational
      ((TauCeti.InvariantQuotient.chartDiagram (diagHypersurfaceAction K w₁ W₁ hW₁ χ₁ hχ₁)).obj
        (torusChartOpen K hw₁ W₁ hW₁ χ₁ hχ₁))
      ((TauCeti.InvariantQuotient.chartDiagram (diagHypersurfaceAction K w₂ W₂ hW₂ χ₂ hχ₂)).obj
        (torusChartOpen K hw₂ W₂ hW₂ χ₂ hχ₂)) :=
    ⟨Scheme.PartialIso.ofIso specIso⟩
  exact hb₁.symm.trans (hmid.trans hb₂)

end DiagonalOrbifold

end Papers.arxiv_2306_06667
