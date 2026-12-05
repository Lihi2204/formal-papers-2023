module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2301_13203.MetricAlgebra
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Metric Orbits, Unitary Subgroup, and Varying Brackets versus Varying Metrics

Formalization of the $\mathrm{GL}(n)$ action on $\mathfrak{M}_n$, scaling transformations
`scaleGL`, the unitary subgroup $\mathrm{U}(n)$, and Lemma 3.3 of Zhiqi Chen,
Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v1`), proved in Lean with standard axioms.

## Main declarations

- `instSMulGLHermitianInnerProduct`, `exists_gl_smul_hermitianInnerProduct`:
  transitive $\mathrm{GL}(n, \mathbb{C})$ action on $\mathfrak{M}_n$.
- `scaleGL`, `UnitarySubgroup`: scalar-scaled linear group action and the unitary subgroup
  $\mathrm{U}(n) \le \mathrm{GL}(n, \mathbb{C})$.
- `areIsometricUpToScaling_iff`, `areIsometricUpToScaling_inv_smul`,
  `exists_gl_areIsometric_stdHermitianInner_iff`, `areIsometric_stdHermitianInner_iff`:
  Lemma 3.3 and the varying-brackets versus varying-metrics correspondence.

## Source correspondence

- `main.tex` (`\label{section3}`, lines 263--285):
  - Transitive $\mathrm{GL}(n)$ action on $\mathfrak{M}_n$:
    `exists_gl_smul_hermitianInnerProduct`, `instIsPretransitiveGLHermitianInnerProduct`.
  - `\label{iso}` (Lemma 3.3): `areIsometricUpToScaling_iff`, `areIsometricUpToScaling_inv_smul`.
  - Varying brackets vs metrics: `areIsometric_smul_left_iff`,
    `exists_gl_areIsometric_stdHermitianInner_iff`, `areIsometric_stdHermitianInner_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2301_13203

noncomputable section

section MetricOrbits

variable {n : ℕ}

/-- Natural action $(g \cdot h)(x, y) = h(g^{-1}x, g^{-1}y)$ of $\mathrm{GL}(n, \mathbb{C})$ on
$\mathfrak{M}_n$. -/
instance instSMulGLHermitianInnerProduct :
    SMul (LinearMap.GeneralLinearGroup ℂ (Cn n)) (HermitianInnerProduct n) where
  smul g h :=
    { form :=
        { toFun := fun x ↦
            (h.form (g.toLinearEquiv.symm x)).comp g.toLinearEquiv.symm.toLinearMap
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
          map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by simp }
      conj_symm := fun x y ↦ h.conj_symm (g.toLinearEquiv.symm x) (g.toLinearEquiv.symm y)
      pos_def := fun x hx ↦ h.pos_def (g.toLinearEquiv.symm x)
        (fun h0 ↦ hx (g.toLinearEquiv.symm.injective (by simpa using h0))) }

@[simp, grind =]
theorem gl_smul_hermitianInnerProduct_form_apply (g : LinearMap.GeneralLinearGroup ℂ (Cn n))
    (h : HermitianInnerProduct n) (x y : Cn n) :
    (g • h).form x y = h.form (g.toLinearEquiv.symm x) (g.toLinearEquiv.symm y) :=
  rfl

/-- Multiplication action of $\mathrm{GL}(n, \mathbb{C})$ on $\mathfrak{M}_n$. -/
instance instMulActionGLHermitianInnerProduct :
    MulAction (LinearMap.GeneralLinearGroup ℂ (Cn n)) (HermitianInnerProduct n) where
  one_smul h := HermitianInnerProduct.ext fun x y ↦ by
    change h.form ((1 : LinearMap.GeneralLinearGroup ℂ (Cn n)).toLinearEquiv.symm x)
        ((1 : LinearMap.GeneralLinearGroup ℂ (Cn n)).toLinearEquiv.symm y) = h.form x y
    rfl
  mul_smul g₁ g₂ h := HermitianInnerProduct.ext fun x y ↦ by
    change h.form ((g₁ * g₂).toLinearEquiv.symm x) ((g₁ * g₂).toLinearEquiv.symm y) =
      h.form (g₂.toLinearEquiv.symm (g₁.toLinearEquiv.symm x))
        (g₂.toLinearEquiv.symm (g₁.toLinearEquiv.symm y))
    rfl

/-- Every Hermitian inner product $h \in \mathfrak{M}_n$ lies in the $\mathrm{GL}(n, \mathbb{C})$
orbit of the standard Hermitian inner product. -/
private theorem exists_gl_smul_stdHermitianInner (h : HermitianInnerProduct n) :
    ∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n), g • stdHermitianInner n = h := by
  let b := stdBasis n
  let T : Module.End ℂ (Cn n) := ∑ i : Fin n, (h.form (b i)).smulRight (b i)
  have hT_inner (x y : Cn n) : ⟪x, T y⟫_ℂ = h.form x y := by
    have hx : x = ∑ i : Fin n, ⟪b i, x⟫_ℂ • b i := (b.sum_repr' x).symm
    conv_rhs => rw [hx]
    simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply, inner_sum, inner_smul_right,
      map_sum, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, inner_conj_symm]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hTsym : T.IsSymmetric := fun x y ↦ by
    calc
      ⟪T x, y⟫_ℂ = starRingEnd ℂ ⟪y, T x⟫_ℂ := (inner_conj_symm (T x) y).symm
      _ = star (h.form y x) := by rw [hT_inner]; rfl
      _ = h.form x y := h.conj_symm y x
      _ = ⟪x, T y⟫_ℂ := (hT_inner x y).symm
  have hn : Module.finrank ℂ (Cn n) = n := finrank_euclideanSpace_fin
  let eb := hTsym.eigenvectorBasis hn
  let ev := hTsym.eigenvalues hn
  have hev_pos (k : Fin n) : 0 < ev k := by
    have hpos := h.pos_def (eb k) (eb.toBasis.ne_zero k)
    rw [← hT_inner, hTsym.apply_eigenvectorBasis hn k, inner_smul_right] at hpos
    have horth : ⟪eb k, eb k⟫_ℂ = 1 := eb.inner_eq_one k
    change 0 < ((ev k : ℂ) * ⟪eb k, eb k⟫_ℂ).re at hpos
    rwa [horth, mul_one, Complex.ofReal_re] at hpos
  let c : Fin n → ℂ := fun k ↦ (Real.sqrt (ev k) : ℂ)
  let cinv : Fin n → ℂ := fun k ↦ ((Real.sqrt (ev k))⁻¹ : ℂ)
  have hc_mul (k : Fin n) : c k * cinv k = 1 := by
    have hne : (Real.sqrt (ev k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hev_pos k)).ne'
    simpa [c, cinv] using mul_inv_cancel₀ hne
  let S_lin : Cn n →ₗ[ℂ] Cn n :=
    ∑ k : Fin n, (c k • eb.toBasis.coord k).smulRight (b k)
  let S_inv : Cn n →ₗ[ℂ] Cn n :=
    ∑ k : Fin n, (cinv k • b.toBasis.coord k).smulRight (eb k)
  have hS_eb (k : Fin n) : S_lin (eb k) = c k • b k := by
    simp [S_lin, Module.Basis.coord_apply]
  have hSinv_b (k : Fin n) : S_inv (b k) = cinv k • eb k := by
    simp [S_inv, Module.Basis.coord_apply]
  let S : Cn n ≃ₗ[ℂ] Cn n :=
    LinearEquiv.ofLinearMap S_lin S_inv
      (b.toBasis.ext fun k ↦ by
        rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, b.coe_toBasis,
          hSinv_b, map_smul, hS_eb, smul_smul, mul_comm (cinv k) (c k), hc_mul, one_smul])
      (eb.toBasis.ext fun k ↦ by
        rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, eb.coe_toBasis,
          hS_eb, map_smul, hSinv_b, smul_smul, hc_mul, one_smul])
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv S.symm, ?_⟩
  ext x y
  rw [gl_smul_hermitianInnerProduct_form_apply, stdHermitianInner_form_apply, ← hT_inner]
  change ⟪S x, S y⟫_ℂ = ⟪x, T y⟫_ℂ
  have hx : x = ∑ i : Fin n, ⟪eb i, x⟫_ℂ • eb i := (eb.sum_repr' x).symm
  have hy : y = ∑ j : Fin n, ⟪eb j, y⟫_ℂ • eb j := (eb.sum_repr' y).symm
  rw [hx, hy]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hSi : S (eb i) = c i • b i := hS_eb i
  have hSj : S (eb j) = c j • b j := hS_eb j
  have hTj : T (eb j) = (ev j : ℂ) • eb j := hTsym.apply_eigenvectorBasis hn j
  rw [hSi, hSj, hTj, inner_smul_left, inner_smul_right, inner_smul_right]
  by_cases hij : i = j
  · subst hij
    have hsq : starRingEnd ℂ (c i) * c i = (ev i : ℂ) := by
      simp [c, ← Complex.ofReal_mul, Real.mul_self_sqrt (hev_pos i).le]
    rw [b.inner_eq_one i, eb.inner_eq_one i, mul_one, mul_one]
    linear_combination (starRingEnd ℂ ⟪eb i, x⟫_ℂ) * hsq
  · rw [b.orthonormal.2 hij, eb.orthonormal.2 hij]
    simp

/-- The action of $\mathrm{GL}(n, \mathbb{C})$ on the space $\mathfrak{M}_n$ of Hermitian inner
products is transitive. -/
theorem exists_gl_smul_hermitianInnerProduct (h₁ h₂ : HermitianInnerProduct n) :
    ∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n), g • h₁ = h₂ := by
  obtain ⟨g₁, rfl⟩ := exists_gl_smul_stdHermitianInner h₁
  obtain ⟨g₂, rfl⟩ := exists_gl_smul_stdHermitianInner h₂
  exact ⟨g₂ * g₁⁻¹, by simp [mul_smul]⟩

/-- `MulAction.IsPretransitive` instance for $\mathrm{GL}(n, \mathbb{C})$ acting on
$\mathfrak{M}_n$. -/
instance instIsPretransitiveGLHermitianInnerProduct :
    MulAction.IsPretransitive (LinearMap.GeneralLinearGroup ℂ (Cn n))
      (HermitianInnerProduct n) where
  exists_smul_eq := exists_gl_smul_hermitianInnerProduct

/-- Scalar-scaled general linear transformation $c g \in \mathrm{GL}(n, \mathbb{C})$ for
$c \in \mathbb{C}^\times$ and $g \in \mathrm{GL}(n, \mathbb{C})$. -/
def scaleGL (c : ℂˣ) (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    LinearMap.GeneralLinearGroup ℂ (Cn n) :=
  Units.map (algebraMap ℂ (Module.End ℂ (Cn n))).toMonoidHom c * g

@[simp, grind =]
theorem scaleGL_coe (c : ℂˣ) (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    ((scaleGL c g : LinearMap.GeneralLinearGroup ℂ (Cn n)) : Module.End ℂ (Cn n)) =
      (c : ℂ) • (g : Module.End ℂ (Cn n)) := by
  simp [scaleGL, Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem scaleGL_apply (c : ℂˣ) (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (x : Cn n) :
    (scaleGL c g).toLinearEquiv x = (c : ℂ) • g.toLinearEquiv x := by
  change ((scaleGL c g : LinearMap.GeneralLinearGroup ℂ (Cn n)) : Module.End ℂ (Cn n)) x = _
  rw [scaleGL_coe, LinearMap.smul_apply]
  rfl

@[simp, grind =]
theorem scaleGL_symm_apply (c : ℂˣ) (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (x : Cn n) :
    (scaleGL c g).toLinearEquiv.symm x = ((c⁻¹ : ℂˣ) : ℂ) • g.toLinearEquiv.symm x := by
  apply (scaleGL c g).toLinearEquiv.injective
  rw [gl_apply_inv_apply, scaleGL_apply, map_smul, gl_apply_inv_apply, smul_smul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

@[simp, grind =]
theorem scaleGL_one (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) : scaleGL 1 g = g := by
  simp [scaleGL]

@[simp, grind =]
theorem scaleGL_scaleGL (c₁ c₂ : ℂˣ) (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    scaleGL c₁ (scaleGL c₂ g) = scaleGL (c₁ * c₂) g := by
  simp [scaleGL, map_mul, mul_assoc]

@[simp, grind =]
theorem scaleGL_inv (c : ℂˣ) (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    (scaleGL c g)⁻¹ = scaleGL c⁻¹ g⁻¹ := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  have hcomm :
      g⁻¹ * Units.map (algebraMap ℂ (Module.End ℂ (Cn n))).toMonoidHom c⁻¹ =
        Units.map (algebraMap ℂ (Module.End ℂ (Cn n))).toMonoidHom c⁻¹ * g⁻¹ := by
    apply Units.ext
    simp [Algebra.algebraMap_eq_smul_one]
  simp [scaleGL, mul_inv_rev]

/-- The unitary subgroup $\mathrm{U}(n) = \{ g \in \mathrm{GL}(n, \mathbb{C}) \mid g^* g = I \}$ of
$\mathrm{GL}(n, \mathbb{C})$ relative to the standard Hermitian inner product on $\mathbb{C}^n$. -/
def UnitarySubgroup (n : ℕ) : Subgroup (LinearMap.GeneralLinearGroup ℂ (Cn n)) where
  carrier := { g | LinearMap.adjoint g.1 * g.1 = 1 }
  one_mem' := by simp
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    rw [Set.mem_ofPred_eq] at hg₁ hg₂ ⊢
    change LinearMap.adjoint (g₁.1 ∘ₗ g₂.1) * (g₁.1 * g₂.1) = 1
    rw [LinearMap.adjoint_comp, ← Module.End.mul_eq_comp]
    calc
      (LinearMap.adjoint g₂.1 * LinearMap.adjoint g₁.1) * (g₁.1 * g₂.1)
          = LinearMap.adjoint g₂.1 * (LinearMap.adjoint g₁.1 * g₁.1) * g₂.1 := by noncomm_ring
      _ = 1 := by rw [hg₁, mul_one, hg₂]
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq] at hg ⊢
    have hadj : LinearMap.adjoint g.1 = g.inv := by
      calc
        LinearMap.adjoint g.1 = LinearMap.adjoint g.1 * (g.1 * g.inv) := by rw [g.val_inv, mul_one]
        _ = (LinearMap.adjoint g.1 * g.1) * g.inv := by noncomm_ring
        _ = g.inv := by rw [hg, one_mul]
    have h_inv_adj : LinearMap.adjoint g.inv * LinearMap.adjoint g.1 = 1 := by
      calc
        LinearMap.adjoint g.inv * LinearMap.adjoint g.1
            = LinearMap.adjoint (g.1 ∘ₗ g.inv) := by
              rw [LinearMap.adjoint_comp, Module.End.mul_eq_comp]
        _ = LinearMap.adjoint (1 : Module.End ℂ (Cn n)) := by
              rw [← Module.End.mul_eq_comp, g.val_inv]
        _ = 1 := LinearMap.adjoint_one
    have hadj2 : LinearMap.adjoint g.inv = g.1 := by
      calc
        LinearMap.adjoint g.inv = LinearMap.adjoint (LinearMap.adjoint g.1) := by rw [hadj]
        _ = g.1 := LinearMap.adjoint_adjoint g.1
    change LinearMap.adjoint g.inv * g.inv = 1
    rw [hadj2, ← hadj]
    calc
      g.1 * LinearMap.adjoint g.1 = LinearMap.adjoint g.inv * LinearMap.adjoint g.1 := by
        rw [hadj2]
      _ = 1 := h_inv_adj

@[simp, grind =]
theorem mem_unitarySubgroup_iff (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    g ∈ UnitarySubgroup n ↔ LinearMap.adjoint g.1 * g.1 = 1 :=
  Iff.rfl

theorem adjoint_eq_inv_of_mem_unitarySubgroup {k : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hk : k ∈ UnitarySubgroup n) :
    LinearMap.adjoint k.1 = (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by
  have hk' : LinearMap.adjoint k.1 * k.1 = 1 := (mem_unitarySubgroup_iff k).mp hk
  calc
    LinearMap.adjoint k.1 = LinearMap.adjoint k.1 * (k.1 * k.inv) := by
      rw [k.val_inv, mul_one]
    _ = (LinearMap.adjoint k.1 * k.1) * k.inv := by noncomm_ring
    _ = (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by rw [hk', one_mul]; rfl

theorem mul_adjoint_of_mem_unitarySubgroup {k : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hk : k ∈ UnitarySubgroup n) :
    k.1 * LinearMap.adjoint k.1 = 1 := by
  rw [adjoint_eq_inv_of_mem_unitarySubgroup hk]
  exact k.val_inv

theorem inner_apply_of_mem_unitarySubgroup {k : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hk : k ∈ UnitarySubgroup n) (x y : Cn n) :
    ⟪k.toLinearEquiv x, k.toLinearEquiv y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hk' : LinearMap.adjoint k.1 * k.1 = 1 := (mem_unitarySubgroup_iff k).mp hk
  calc
    ⟪k.toLinearEquiv x, k.toLinearEquiv y⟫_ℂ
        = ⟪x, (LinearMap.adjoint k.1 * k.1) y⟫_ℂ := by
          rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
          rfl
    _ = ⟪x, y⟫_ℂ := by rw [hk']; rfl

theorem mem_unitarySubgroup_iff_forall_inner (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
    g ∈ UnitarySubgroup n ↔
      ∀ x y : Cn n, ⟪g.toLinearEquiv x, g.toLinearEquiv y⟫_ℂ = ⟪x, y⟫_ℂ := by
  constructor
  · exact inner_apply_of_mem_unitarySubgroup
  · intro h
    rw [mem_unitarySubgroup_iff]
    refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact h x y

/-- Two metric algebras $(\mu, h_1)$ and $(\nu, h_2)$ are isometric up to scaling if and only if
there exist $g \in \mathrm{GL}(n, \mathbb{C})$ and $c \in \mathbb{C}^\times$ such that
$\nu = g \cdot \mu$ and $h_2 = (cg) \cdot h_1$. -/
theorem areIsometricUpToScaling_iff {μ ν : AlgSpace n} {h₁ h₂ : HermitianInnerProduct n} :
    AreIsometricUpToScaling μ h₁ ν h₂ ↔
      ∃ (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (c : ℂˣ),
        ν = g • μ ∧ h₂ = scaleGL c g • h₁ := by
  constructor
  · rintro ⟨φ, r, hr, hφ_alg, hφ_form⟩
    have hrsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    let c : ℂˣ := Units.mk0 (Real.sqrt r : ℂ) (Complex.ofReal_ne_zero.mpr hrsq_pos.ne')
    let g : LinearMap.GeneralLinearGroup ℂ (Cn n) :=
      LinearMap.GeneralLinearGroup.ofLinearEquiv φ
    refine ⟨g, c, AlgSpace.ext fun x y ↦ ?_, HermitianInnerProduct.ext fun x y ↦ ?_⟩
    · have h := (hφ_alg (φ.symm x) (φ.symm y)).symm
      rwa [LinearEquiv.apply_symm_apply φ x, LinearEquiv.apply_symm_apply φ y] at h
    · rw [gl_smul_hermitianInnerProduct_form_apply, scaleGL_symm_apply, scaleGL_symm_apply]
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hcinv : starRingEnd ℂ ((c⁻¹ : ℂˣ) : ℂ) * ((c⁻¹ : ℂˣ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) := by
        have hval : ((c⁻¹ : ℂˣ) : ℂ) = ((Real.sqrt r)⁻¹ : ℝ) := by simp [c]
        rw [hval, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hr.le]
      have hg_symm (z : Cn n) : g.toLinearEquiv.symm z = φ.symm z := rfl
      rw [hg_symm x, hg_symm y]
      calc
        h₂.form x y
            = ((r⁻¹ : ℝ) : ℂ) * ((r : ℂ) * h₂.form (φ (φ.symm x)) (φ (φ.symm y))) := by
              rw [φ.apply_symm_apply, φ.apply_symm_apply, ← mul_assoc, ← Complex.ofReal_mul,
                inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
        _ = (starRingEnd ℂ) ((c⁻¹ : ℂˣ) : ℂ) *
              (((c⁻¹ : ℂˣ) : ℂ) * h₁.form (φ.symm x) (φ.symm y)) := by
              rw [← hφ_form (φ.symm x) (φ.symm y), ← mul_assoc, hcinv]
        _ = ((c⁻¹ : ℂˣ) : ℂ) *
              ((starRingEnd ℂ) ((c⁻¹ : ℂˣ) : ℂ) * h₁.form (φ.symm x) (φ.symm y)) := by
              ring
  · rintro ⟨g, c, rfl, rfl⟩
    have hc_pos : 0 < ‖(c : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr c.ne_zero)
    refine ⟨g.toLinearEquiv, ‖(c : ℂ)‖ ^ 2, hc_pos, ?_, ?_⟩
    · intro x y
      rw [gl_smul_algSpace_apply, gl_inv_apply_apply, gl_inv_apply_apply]
    · intro x y
      rw [gl_smul_hermitianInnerProduct_form_apply, scaleGL_symm_apply, scaleGL_symm_apply,
        gl_inv_apply_apply, gl_inv_apply_apply]
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hnorm : ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          (((c⁻¹ : ℂˣ) : ℂ) * starRingEnd ℂ ((c⁻¹ : ℂˣ) : ℂ)) = 1 := by
        have hcc : starRingEnd ℂ (c : ℂ) * (c : ℂ) = ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hcinv : starRingEnd ℂ ((c⁻¹ : ℂˣ) : ℂ) = (starRingEnd ℂ (c : ℂ))⁻¹ := by
          simp [Units.val_inv_eq_inv_val]
        rw [← hcc, hcinv, Units.val_inv_eq_inv_val]
        have hne1 : (c : ℂ) ≠ 0 := c.ne_zero
        have hne2 : starRingEnd ℂ (c : ℂ) ≠ 0 := by simp [hne1]
        field_simp
      calc
        h₁.form x y = 1 * h₁.form x y := (one_mul _).symm
        _ = ((‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) *
              (((c⁻¹ : ℂˣ) : ℂ) * ((starRingEnd ℂ) ((c⁻¹ : ℂˣ) : ℂ) * h₁.form x y)) := by
              linear_combination -(h₁.form x y) * hnorm

/-- For any $\mu \in V_n$, $h \in \mathfrak{M}_n$, $g \in \mathrm{GL}(n, \mathbb{C})$, and
$c \in \mathbb{C}^\times$, the metric algebras $((cg)^{-1} \cdot \mu, h)$ and $(\mu, g \cdot h)$
are isometric up to scaling. -/
theorem areIsometricUpToScaling_inv_smul (c : ℂˣ) (g : LinearMap.GeneralLinearGroup ℂ (Cn n))
    (μ : AlgSpace n) (h : HermitianInnerProduct n) :
    AreIsometricUpToScaling ((scaleGL c g)⁻¹ • μ) h μ (g • h) := by
  rw [areIsometricUpToScaling_iff]
  refine ⟨scaleGL c g, c⁻¹, ?_, by simp [scaleGL_scaleGL]⟩
  rw [← mul_smul, mul_inv_cancel, one_smul]

/-- Moving $g \in \mathrm{GL}(n, \mathbb{C})$ from the algebra structure to the metric preserves
isometry classes: $(g \cdot \mu, h)$ is isometric to $(\nu, h')$ if and only if
$(\mu, g^{-1} \cdot h)$ is isometric to $(\nu, h')$. -/
theorem areIsometric_smul_left_iff (g : LinearMap.GeneralLinearGroup ℂ (Cn n))
    (μ ν : AlgSpace n) (h h' : HermitianInnerProduct n) :
    AreIsometric (g • μ) h ν h' ↔ AreIsometric μ (g⁻¹ • h) ν h' := by
  constructor
  · rintro ⟨φ, hφ_alg, hφ_form⟩
    refine ⟨g.toLinearEquiv.trans φ, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := hφ_alg (g.toLinearEquiv x) (g.toLinearEquiv y)
      rw [gl_smul_algSpace_apply, gl_inv_apply_apply, gl_inv_apply_apply] at h1
      exact h1
    · change h.form (g.toLinearEquiv x) (g.toLinearEquiv y) =
          h'.form (φ (g.toLinearEquiv x)) (φ (g.toLinearEquiv y))
      exact hφ_form (g.toLinearEquiv x) (g.toLinearEquiv y)
  · rintro ⟨ψ, hψ_alg, hψ_form⟩
    refine ⟨g.toLinearEquiv.symm.trans ψ, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · change ψ (g.toLinearEquiv.symm ((g • μ) x y)) =
        ν (ψ (g.toLinearEquiv.symm x)) (ψ (g.toLinearEquiv.symm y))
      rw [gl_smul_algSpace_apply, gl_inv_apply_apply]
      exact hψ_alg (g.toLinearEquiv.symm x) (g.toLinearEquiv.symm y)
    · have h1 := hψ_form (g.toLinearEquiv.symm x) (g.toLinearEquiv.symm y)
      rw [gl_smul_hermitianInnerProduct_form_apply, LinearMap.GeneralLinearGroup.toLinearEquiv_inv]
        at h1
      change h.form (g.toLinearEquiv (g.toLinearEquiv.symm x))
          (g.toLinearEquiv (g.toLinearEquiv.symm y)) =
        h'.form (ψ (g.toLinearEquiv.symm x)) (ψ (g.toLinearEquiv.symm y)) at h1
      rwa [gl_apply_inv_apply, gl_apply_inv_apply] at h1

/-- Varying brackets versus varying metrics: $(\nu, h')$ is isometric to $(g \cdot \mu, h_0)$ for
some $g \in \mathrm{GL}(n, \mathbb{C})$ if and only if $(\nu, h')$ is isometric to
$(\mu, g^{-1} \cdot h_0)$ for some $g \in \mathrm{GL}(n, \mathbb{C})$. -/
theorem exists_gl_areIsometric_stdHermitianInner_iff (μ ν : AlgSpace n)
    (h' : HermitianInnerProduct n) :
    (∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n),
        AreIsometric (g • μ) (stdHermitianInner n) ν h') ↔
      ∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n),
        AreIsometric μ (g⁻¹ • stdHermitianInner n) ν h' :=
  exists_congr fun g ↦ areIsometric_smul_left_iff g μ ν (stdHermitianInner n) h'

/-- Relative to the fixed standard Hermitian inner product on $\mathbb{C}^n$, two algebras
$\mu, \nu \in V_n$ are isometric if and only if $\nu$ lies in the $\mathrm{U}(n)$-orbit of $\mu$. -/
theorem areIsometric_stdHermitianInner_iff {μ ν : AlgSpace n} :
    AreIsometric μ (stdHermitianInner n) ν (stdHermitianInner n) ↔
      ∃ k ∈ UnitarySubgroup n, ν = k • μ := by
  constructor
  · rintro ⟨φ, hφ_alg, hφ_form⟩
    let k : LinearMap.GeneralLinearGroup ℂ (Cn n) :=
      LinearMap.GeneralLinearGroup.ofLinearEquiv φ
    refine ⟨k, (mem_unitarySubgroup_iff_forall_inner k).mpr fun x y ↦ (hφ_form x y).symm,
      AlgSpace.ext fun x y ↦ ?_⟩
    have h := (hφ_alg (φ.symm x) (φ.symm y)).symm
    rwa [LinearEquiv.apply_symm_apply φ x, LinearEquiv.apply_symm_apply φ y] at h
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k.toLinearEquiv, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [gl_smul_algSpace_apply, gl_inv_apply_apply, gl_inv_apply_apply]
    · exact (inner_apply_of_mem_unitarySubgroup hk x y).symm

end MetricOrbits

end

end Papers.arxiv_2301_13203
