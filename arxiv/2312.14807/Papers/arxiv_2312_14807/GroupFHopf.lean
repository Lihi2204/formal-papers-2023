module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Papers.arxiv_2312_14807.HopfAndFrobenius

/-!
# Group Hopf Algebras and Finite-Group $F$-Hopf Algebras (`arXiv:2312.14807v1`)

This module formalizes the group-algebra examples of Appendix A (`QU-comp.tex`, ll. 1587–1874)
of *The Geometry of Quantum Computing*:

1. **Group Hopf algebras (`groupHopfAlgebra`)**: explicit group-basis formulas for
   $k[G] = \mathrm{MonoidAlgebra}\,k\,G$ as a normalized `UnnormalizedHopfAlgebra`.
2. **Finite-group $F$-Hopf algebras (`groupRedData`, `groupGreenData`,
   `groupRedGreen_isFHopfAlgebra`)**: red (convolution multiplication, division comultiplication)
   and green (pointwise multiplication, diagonal comultiplication) $F$-algebra structures forming
   a normalized $F$-Hopf algebra on $k[G]$ for every finite group $G$, instantiated on
   $\mathrm{Multiplicative}\,(\mathrm{ZMod}\,2)$ and the non-abelian group $S_3$.

## Main declarations

* `Papers.«arxiv-2312.14807».groupHopfAlgebra`, `groupRedData`, `groupGreenData`, `groupAntipode`
* `Papers.«arxiv-2312.14807».groupRedData_isFAlgebra`, `groupGreenData_isFAlgebra`
* `Papers.«arxiv-2312.14807».groupRedGreen_isFHopfAlgebra`
* `Papers.«arxiv-2312.14807».zmod2_isFHopfAlgebra`, `permFin3_isFHopfAlgebra`

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), Appendix A.1
  (`\label{ExKG}`, ll. 1782–1784) and Appendix A.2 (Example A.4, ll. 1842–1872).
-/

public section

namespace Papers.arxiv_2312_14807

open scoped TensorProduct BigOperators

/-! ### Appendix A.1 Example: Group Algebra $k[G]$ as a Normalized Hopf Algebra -/

section GroupHopfAlgebra

/-- Normalized `UnnormalizedHopfAlgebra` structure on `MonoidAlgebra k G` induced by Mathlib's
`MonoidAlgebra.instHopfAlgebra`. -/
noncomputable def groupHopfAlgebra (k G : Type*) [CommSemiring k] [Nontrivial k] [Group G] :
    UnnormalizedHopfAlgebra k (MonoidAlgebra k G) :=
  unnormalizedHopfAlgebraOfMathlib k (MonoidAlgebra k G)

/-- Basis formula $m(g \otimes h) = gh$ in $k[G]$. -/
@[simp]
theorem groupHopfAlgebra_mul_single (k : Type*) [CommSemiring k] [Nontrivial k] {G : Type*}
    [Group G] (g h : G) :
    (groupHopfAlgebra k G).mul (MonoidAlgebra.single g 1 ⊗ₜ[k] MonoidAlgebra.single h 1) =
      MonoidAlgebra.single (g * h) 1 := by simp [groupHopfAlgebra]

/-- Unit formula $\eta(1_k) = e_G$ in $k[G]$. -/
@[simp]
theorem groupHopfAlgebra_unit_one (k G : Type*) [CommSemiring k] [Nontrivial k] [Group G] :
    (groupHopfAlgebra k G).unit 1 = MonoidAlgebra.single 1 1 := by simp [groupHopfAlgebra]

/-- Comultiplication formula $\Delta(g) = g \otimes g$ in $k[G]$. -/
@[simp]
theorem groupHopfAlgebra_comul_single (k : Type*) [CommSemiring k] [Nontrivial k] {G : Type*}
    [Group G] (g : G) :
    (groupHopfAlgebra k G).comul (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 ⊗ₜ[k] MonoidAlgebra.single g 1 := by simp [groupHopfAlgebra]

/-- Counit formula $\varepsilon(g) = 1_k$ in $k[G]$. -/
@[simp]
theorem groupHopfAlgebra_counit_single (k : Type*) [CommSemiring k] [Nontrivial k] {G : Type*}
    [Group G] (g : G) :
    (groupHopfAlgebra k G).counit (MonoidAlgebra.single g 1) = 1 := by simp [groupHopfAlgebra]

/-- Antipode formula $S(g) = g^{-1}$ in $k[G]$. -/
@[simp]
theorem groupHopfAlgebra_antipode_single (k : Type*) [CommSemiring k] [Nontrivial k] {G : Type*}
    [Group G] (g : G) :
    (groupHopfAlgebra k G).antipode (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g⁻¹ 1 := by simp [groupHopfAlgebra]

end GroupHopfAlgebra

/-! ### Appendix A.2 Example: Finite-Group $F$-Hopf Algebra $k[G]$ -/

section FiniteGroupFHopfAlgebra

private noncomputable def liftGroupBasis {k G M : Type*} [CommSemiring k] [AddCommMonoid M]
    [Module k M] (f : G → M) : MonoidAlgebra k G →ₗ[k] M :=
  Finsupp.lsum k (fun g ↦ LinearMap.toSpanSingleton k M (f g)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp]
private lemma liftGroupBasis_single {k G M : Type*} [CommSemiring k] [AddCommMonoid M]
    [Module k M] (f : G → M) (g : G) (r : k) :
    liftGroupBasis f (MonoidAlgebra.single g r) = r • f g := by simp [liftGroupBasis]

/-- Red `AlgCoalgData` on the finite group algebra $k[G]$: convolution multiplication
$g \otimes h \mapsto gh$, unit $1 \mapsto e$, division comultiplication
$g \mapsto \sum_{h \in G} h \otimes h^{-1} g$, and Kronecker counit $g \mapsto \delta_{e, g}$. -/
noncomputable def groupRedData (k G : Type*) [CommSemiring k] [Group G] [Fintype G] :
    AlgCoalgData k (MonoidAlgebra k G) where
  mul := LinearMap.mul' k (MonoidAlgebra k G)
  unit := Algebra.linearMap k (MonoidAlgebra k G)
  comul := liftGroupBasis fun g ↦
    ∑ h : G, MonoidAlgebra.single h (1 : k) ⊗ₜ[k] MonoidAlgebra.single (h⁻¹ * g) (1 : k)
  counit := liftGroupBasis fun g ↦ by classical exact if g = 1 then 1 else 0

/-- Green `AlgCoalgData` on the finite group algebra $k[G]$: pointwise multiplication
$g \otimes h \mapsto \delta_{g, h} g$, uniform unit $1 \mapsto \sum_{g \in G} g$, diagonal
comultiplication $g \mapsto g \otimes g$, and constant counit $g \mapsto 1$. -/
noncomputable def groupGreenData (k G : Type*) [CommSemiring k] [Group G] [Fintype G] :
    AlgCoalgData k (MonoidAlgebra k G) where
  mul := TensorProduct.lift <| liftGroupBasis fun g ↦ liftGroupBasis fun h ↦ by
    classical exact if g = h then MonoidAlgebra.single g 1 else 0
  unit := LinearMap.toSpanSingleton k (MonoidAlgebra k G) (∑ g : G, MonoidAlgebra.single g 1)
  comul := Coalgebra.comul
  counit := Coalgebra.counit

/-- Group-inversion antipode $S(g) = g^{-1}$ on $k[G]$. -/
noncomputable def groupAntipode (k G : Type*) [CommSemiring k] [Group G] :
    MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
  HopfAlgebra.antipode k

@[simp]
lemma groupRedData_mul_single (k : Type*) [CommSemiring k] {G : Type*} [Group G] [Fintype G]
    (g h : G) :
    (groupRedData k G).mul (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single h 1) =
      MonoidAlgebra.single (g * h) 1 := by simp [groupRedData]

@[simp]
lemma groupRedData_unit_one (k G : Type*) [CommSemiring k] [Group G] [Fintype G] :
    (groupRedData k G).unit 1 = MonoidAlgebra.single 1 1 := by simp [groupRedData]

@[simp]
lemma groupRedData_comul_single (k : Type*) [CommSemiring k] {G : Type*} [Group G] [Fintype G]
    (g : G) :
    (groupRedData k G).comul (MonoidAlgebra.single g (1 : k)) =
      ∑ h : G, MonoidAlgebra.single h (1 : k) ⊗ₜ[k] MonoidAlgebra.single (h⁻¹ * g) (1 : k) := by
  simp [groupRedData]

@[simp]
lemma groupRedData_counit_single_one (k G : Type*) [CommSemiring k] [Group G] [Fintype G] :
    (groupRedData k G).counit (MonoidAlgebra.single 1 1) = 1 := by simp [groupRedData]

lemma groupRedData_counit_single_of_ne_one (k : Type*) [CommSemiring k] {G : Type*} [Group G]
    [Fintype G] {g : G} (hg : g ≠ 1) :
    (groupRedData k G).counit (MonoidAlgebra.single g 1) = 0 := by simp [groupRedData, hg]

lemma groupGreenData_mul_single (k : Type*) [CommSemiring k] {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (g h : G) :
    (groupGreenData k G).mul (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single h 1) =
      if g = h then MonoidAlgebra.single g 1 else 0 := by
  simp only [groupGreenData, TensorProduct.lift.tmul, liftGroupBasis_single, one_smul]
  congr

@[simp]
lemma groupGreenData_mul_single_self (k : Type*) [CommSemiring k] {G : Type*} [Group G] [Fintype G]
    (g : G) :
    (groupGreenData k G).mul (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 := by simp [groupGreenData]

lemma groupGreenData_mul_single_of_ne (k : Type*) [CommSemiring k] {G : Type*} [Group G] [Fintype G]
    {g h : G} (hgh : g ≠ h) :
    (groupGreenData k G).mul (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single h 1) =
      0 := by
  classical
  rw [groupGreenData_mul_single k g h, ite_eq_right_iff.mpr fun hEq ↦ False.elim (hgh hEq)]

@[simp]
lemma groupGreenData_unit_one (k G : Type*) [CommSemiring k] [Group G] [Fintype G] :
    (groupGreenData k G).unit 1 = ∑ g : G, MonoidAlgebra.single g (1 : k) := by
  simp [groupGreenData]

@[simp]
lemma groupGreenData_comul_single (k : Type*) [CommSemiring k] {G : Type*} [Group G] [Fintype G]
    (g : G) :
    (groupGreenData k G).comul (MonoidAlgebra.single g (1 : k)) =
      MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single g (1 : k) := by
  simp [groupGreenData]

@[simp]
lemma groupGreenData_counit_single (k : Type*) [CommSemiring k] {G : Type*} [Group G] [Fintype G]
    (g : G) :
    (groupGreenData k G).counit (MonoidAlgebra.single g (1 : k)) = 1 := by simp [groupGreenData]

@[simp]
lemma groupAntipode_single (k : Type*) [CommSemiring k] {G : Type*} [Group G] (g : G) :
    groupAntipode k G (MonoidAlgebra.single g (1 : k)) = MonoidAlgebra.single g⁻¹ (1 : k) := by
  simp [groupAntipode]

private lemma monoidAlgebra_hom_ext_one {k G M : Type*} [CommSemiring k] [AddCommMonoid M]
    [Module k M] {f₁ f₂ : MonoidAlgebra k G →ₗ[k] M}
    (h : ∀ g : G, f₁ (MonoidAlgebra.single g 1) = f₂ (MonoidAlgebra.single g 1)) : f₁ = f₂ := by
  refine MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext fun r ↦ ?_
  have hr : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : k) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change f₁ (MonoidAlgebra.single g r) = f₂ (MonoidAlgebra.single g r)
  rw [hr, map_smul, map_smul, h g]

private lemma monoidAlgebra_tensor_hom_ext_one {k G M : Type*} [CommSemiring k] [AddCommMonoid M]
    [Module k M] {f₁ f₂ : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] M}
    (h : ∀ g₁ g₂ : G,
      f₁ (MonoidAlgebra.single g₁ 1 ⊗ₜ[k] MonoidAlgebra.single g₂ 1) =
        f₂ (MonoidAlgebra.single g₁ 1 ⊗ₜ[k] MonoidAlgebra.single g₂ 1)) : f₁ = f₂ :=
  TensorProduct.ext <| monoidAlgebra_hom_ext_one fun g₁ ↦ monoidAlgebra_hom_ext_one fun g₂ ↦ h g₁ g₂

/-- The red structure `groupRedData k G` on $k[G]$ is an $F$-algebra for any finite group $G$. -/
theorem groupRedData_isFAlgebra (k G : Type*) [CommSemiring k] [Group G] [Fintype G] :
    IsFAlgebra (groupRedData k G) := by
  classical
  refine
    { isAlg := isAssocUnitalAlg_of_algebra k (MonoidAlgebra k G)
      isCoalg :=
        { coassoc := monoidAlgebra_hom_ext_one fun g ↦ ?_
          counit_left := monoidAlgebra_hom_ext_one fun g ↦ ?_
          counit_right := monoidAlgebra_hom_ext_one fun g ↦ ?_ }
      frobenius_left := monoidAlgebra_tensor_hom_ext_one fun g l ↦ ?_
      frobenius_right := monoidAlgebra_tensor_hom_ext_one fun g l ↦ ?_ }
  · simp only [LinearMap.coe_comp, Function.comp_apply, groupRedData_comul_single, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine (Equiv.sum_comp (Equiv.mulLeft x)
      (fun h ↦ MonoidAlgebra.single x (1 : k) ⊗ₜ[k]
        (MonoidAlgebra.single (x⁻¹ * h) (1 : k) ⊗ₜ[k]
          MonoidAlgebra.single (h⁻¹ * g) (1 : k)))).symm.trans ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [mul_inv_rev, _root_.mul_assoc]
  · simp only [LinearMap.coe_comp, Function.comp_apply, groupRedData_comul_single, map_sum,
      LinearMap.rTensor_tmul, TensorProduct.mk_apply]
    have hc : ∀ h : G,
        (groupRedData k G).counit (MonoidAlgebra.single h (1 : k)) ⊗ₜ[k]
          MonoidAlgebra.single (h⁻¹ * g) (1 : k) =
        if h = 1 then (1 : k) ⊗ₜ[k] MonoidAlgebra.single g (1 : k) else 0 := by
      intro h
      by_cases hh : h = 1
      · subst hh; simp
      · simp [groupRedData_counit_single_of_ne_one k hh, hh]
    simp [hc]
  · simp only [LinearMap.coe_comp, Function.comp_apply, groupRedData_comul_single, map_sum,
      LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
    have hc : ∀ h : G,
        MonoidAlgebra.single h (1 : k) ⊗ₜ[k]
          (groupRedData k G).counit (MonoidAlgebra.single (h⁻¹ * g) (1 : k)) =
        if h = g then MonoidAlgebra.single g (1 : k) ⊗ₜ[k] (1 : k) else 0 := by
      intro h
      by_cases hh : h = g
      · subst hh; simp
      · have hne : h⁻¹ * g ≠ 1 := fun heq ↦ hh (inv_mul_eq_one.mp heq)
        simp [groupRedData_counit_single_of_ne_one k hne, hh]
    simp [hc]
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
      groupRedData_comul_single, groupRedData_mul_single, TensorProduct.sum_tmul, map_sum,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, _root_.mul_assoc]
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
      groupRedData_comul_single, groupRedData_mul_single, TensorProduct.tmul_sum, map_sum,
      LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
    refine (Equiv.sum_comp (Equiv.mulLeft g⁻¹)
      (fun m ↦ MonoidAlgebra.single (g * m) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single (m⁻¹ * l) (1 : k))).symm.trans ?_
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp [mul_inv_rev, _root_.mul_assoc]

/-- The green structure `groupGreenData k G` on $k[G]$ is an $F$-algebra for any finite group
$G$. -/
theorem groupGreenData_isFAlgebra (k G : Type*) [CommSemiring k] [Group G] [Fintype G] :
    IsFAlgebra (groupGreenData k G) := by
  classical
  let mulL (a : MonoidAlgebra k G) : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
    (groupGreenData k G).mul ∘ₗ TensorProduct.mk k _ _ a
  let mulR (b : MonoidAlgebra k G) : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
    (groupGreenData k G).mul ∘ₗ (TensorProduct.mk k _ _).flip b
  have hmul_assoc : ∀ x y z : MonoidAlgebra k G,
      (groupGreenData k G).mul ((groupGreenData k G).mul (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
        (groupGreenData k G).mul (x ⊗ₜ[k] (groupGreenData k G).mul (y ⊗ₜ[k] z)) := by
    intro x y z
    change (mulR z ∘ₗ mulR y) x = (mulR (mulL y z)) x
    refine congr($(monoidAlgebra_hom_ext_one fun g₁ ↦ ?_) x)
    change (mulR z ∘ₗ mulL (MonoidAlgebra.single g₁ 1)) y =
      (mulL (MonoidAlgebra.single g₁ 1) ∘ₗ mulR z) y
    refine congr($(monoidAlgebra_hom_ext_one fun g₂ ↦ ?_) y)
    change mulL ((groupGreenData k G).mul
        (MonoidAlgebra.single g₁ 1 ⊗ₜ[k] MonoidAlgebra.single g₂ 1)) z =
      (mulL (MonoidAlgebra.single g₁ 1) ∘ₗ mulL (MonoidAlgebra.single g₂ 1)) z
    refine congr($(monoidAlgebra_hom_ext_one fun g₃ ↦ ?_) z)
    change (groupGreenData k G).mul
        ((groupGreenData k G).mul
            (MonoidAlgebra.single g₁ 1 ⊗ₜ[k] MonoidAlgebra.single g₂ 1) ⊗ₜ[k]
          MonoidAlgebra.single g₃ 1) =
      (groupGreenData k G).mul
        (MonoidAlgebra.single g₁ 1 ⊗ₜ[k]
          (groupGreenData k G).mul (MonoidAlgebra.single g₂ 1 ⊗ₜ[k] MonoidAlgebra.single g₃ 1))
    by_cases h12 : g₁ = g₂
    · subst h12
      by_cases h23 : g₁ = g₃
      · subst h23; simp
      · simp [groupGreenData_mul_single_of_ne k h23]
    · by_cases h23 : g₂ = g₃
      · subst h23; simp [groupGreenData_mul_single_of_ne k h12]
      · simp [groupGreenData_mul_single_of_ne k h12, groupGreenData_mul_single_of_ne k h23]
  have hone_mul : ∀ x : MonoidAlgebra k G,
      (groupGreenData k G).mul ((groupGreenData k G).unit 1 ⊗ₜ[k] x) = x := by
    intro x
    change mulL ((groupGreenData k G).unit 1) x = LinearMap.id (R := k) x
    refine congr($(monoidAlgebra_hom_ext_one fun g ↦ ?_) x)
    change (groupGreenData k G).mul
        ((groupGreenData k G).unit 1 ⊗ₜ[k] MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1
    simp [TensorProduct.sum_tmul, groupGreenData_mul_single k]
  have hmul_one : ∀ x : MonoidAlgebra k G,
      (groupGreenData k G).mul (x ⊗ₜ[k] (groupGreenData k G).unit 1) = x := by
    intro x
    change mulR ((groupGreenData k G).unit 1) x = LinearMap.id (R := k) x
    refine congr($(monoidAlgebra_hom_ext_one fun g ↦ ?_) x)
    change (groupGreenData k G).mul
        (MonoidAlgebra.single g 1 ⊗ₜ[k] (groupGreenData k G).unit 1) =
      MonoidAlgebra.single g 1
    simp [TensorProduct.tmul_sum, groupGreenData_mul_single k]
  refine
    { isAlg := { mul_assoc := hmul_assoc, one_mul := hone_mul, mul_one := hmul_one }
      isCoalg := isCoassocCounitalCoalg_of_coalgebra k (MonoidAlgebra k G)
      frobenius_left := monoidAlgebra_tensor_hom_ext_one fun g h ↦ ?_
      frobenius_right := monoidAlgebra_tensor_hom_ext_one fun g h ↦ ?_ }
  · by_cases hgh : g = h
    · subst hgh; simp [LinearEquiv.coe_coe]
    · simp [LinearEquiv.coe_coe, groupGreenData_mul_single_of_ne k hgh]
  · by_cases hgh : g = h
    · subst hgh; simp [LinearEquiv.coe_coe]
    · simp [LinearEquiv.coe_coe, groupGreenData_mul_single_of_ne k hgh]

/-- For every finite group $G$ and nontrivial commutative semiring $k$, the group algebra $k[G]$
equipped with `(groupRedData k G, groupGreenData k G)` and group-inversion antipodes forms a
normalized $F$-Hopf algebra. -/
theorem groupRedGreen_isFHopfAlgebra (k G : Type*) [CommSemiring k] [Nontrivial k] [Group G]
    [Fintype G] :
    IsFHopfAlgebra (groupRedData k G) (groupGreenData k G) (groupAntipode k G)
      (groupAntipode k G) := by
  classical
  have hRedGreenEq :
      mixAlgCoalg (groupRedData k G) (groupGreenData k G) =
        algCoalgDataOfMathlib k (MonoidAlgebra k G) :=
    algCoalgData_ext (by simp [groupRedData]) (by simp [groupRedData])
      (by simp [groupGreenData]) (by simp [groupGreenData])
  have hGreenRedBialg :
      IsUnnormalizedBialgebra (mixAlgCoalg (groupGreenData k G) (groupRedData k G)) 1 := by
    refine
      { diamond_ne_zero := one_ne_zero
        isAlg := by simpa using (groupGreenData_isFAlgebra k G).isAlg
        isCoalg := by simpa using (groupRedData_isFAlgebra k G).isCoalg
        comul_unit := ?_
        comul_mul := fun x y ↦ ?_
        counit_unit := ?_
        counit_mul := fun x y ↦ ?_ }
    · simp only [mixAlgCoalg_comul, mixAlgCoalg_unit, one_smul, groupGreenData_unit_one, map_sum,
        groupRedData_comul_single]
      rw [Finset.sum_comm]
      calc
        (∑ h : G, ∑ g : G, MonoidAlgebra.single h (1 : k) ⊗ₜ[k]
            MonoidAlgebra.single (h⁻¹ * g) (1 : k)) =
            ∑ h : G, ∑ l : G, MonoidAlgebra.single h (1 : k) ⊗ₜ[k]
              MonoidAlgebra.single l (1 : k) := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          refine (Equiv.sum_comp (Equiv.mulLeft h)
            (fun g ↦ MonoidAlgebra.single h (1 : k) ⊗ₜ[k]
              MonoidAlgebra.single (h⁻¹ * g) (1 : k))).symm.trans ?_
          simp
        _ = (∑ h : G, MonoidAlgebra.single h (1 : k)) ⊗ₜ[k]
            (∑ l : G, MonoidAlgebra.single l (1 : k)) := by
          simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
          exact Finset.sum_comm
    · let L : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k]
          MonoidAlgebra k G ⊗[k] MonoidAlgebra k G :=
        (groupRedData k G).comul ∘ₗ (groupGreenData k G).mul
      let R : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k]
          MonoidAlgebra k G ⊗[k] MonoidAlgebra k G :=
        TensorProduct.map (groupGreenData k G).mul (groupGreenData k G).mul ∘ₗ
          (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap ∘ₗ
          TensorProduct.map (groupRedData k G).comul (groupRedData k G).comul
      suffices hLR : L = R by simpa [L, R] using congr($hLR (x ⊗ₜ[k] y))
      refine monoidAlgebra_tensor_hom_ext_one fun g h ↦ ?_
      simp only [L, R, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
        groupRedData_comul_single, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
        LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
        groupGreenData_mul_single k]
      by_cases hgh : g = h
      · subst hgh
        simp only [↓reduceIte, groupRedData_comul_single]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hinner : ∀ x : G,
            (if x = m then MonoidAlgebra.single x (1 : k) else 0) ⊗ₜ[k]
              (if x⁻¹ * g = m⁻¹ * g then MonoidAlgebra.single (x⁻¹ * g) (1 : k) else 0) =
            if x = m then MonoidAlgebra.single m (1 : k) ⊗ₜ[k] MonoidAlgebra.single (m⁻¹ * g) 1
            else 0 := by
          intro x
          by_cases hxm : x = m
          · subst hxm; simp
          · simp [hxm]
        symm
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [hgh, ↓reduceIte, map_zero]
        symm
        refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxm : x = m
        · subst hxm
          have hne : x⁻¹ * g ≠ x⁻¹ * h := fun heq ↦ hgh (mul_left_cancel heq)
          simp [hne]
        · simp [hxm]
    · simp only [mixAlgCoalg_counit, mixAlgCoalg_unit, groupGreenData_unit_one, map_sum]
      have hc : ∀ g : G,
          (groupRedData k G).counit (MonoidAlgebra.single g (1 : k)) =
            if g = 1 then 1 else 0 := by
        intro g
        by_cases hg : g = 1
        · subst hg; simp
        · simp [groupRedData_counit_single_of_ne_one k hg, hg]
      simp [hc]
    · let L : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k :=
        (groupRedData k G).counit ∘ₗ (groupGreenData k G).mul
      let R : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] k :=
        LinearMap.mul' k k ∘ₗ TensorProduct.map (groupRedData k G).counit (groupRedData k G).counit
      suffices hLR : L = R by simpa [L, R] using congr($hLR (x ⊗ₜ[k] y))
      refine monoidAlgebra_tensor_hom_ext_one fun g h ↦ ?_
      simp only [L, R, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
        LinearMap.mul'_apply, groupGreenData_mul_single k]
      by_cases hgh : g = h
      · subst hgh
        by_cases hg1 : g = 1
        · subst hg1; simp
        · simp [groupRedData_counit_single_of_ne_one k hg1]
      · simp only [hgh, ↓reduceIte, map_zero]
        by_cases hg1 : g = 1
        · subst hg1
          have hh1 : h ≠ 1 := Ne.symm hgh
          simp [groupRedData_counit_single_of_ne_one k hh1]
        · simp [groupRedData_counit_single_of_ne_one k hg1]
  refine
    { red_isFAlg := groupRedData_isFAlgebra k G
      green_isFAlg := groupGreenData_isFAlgebra k G
      redGreen_isBialg := hRedGreenEq ▸ isUnnormalizedBialgebra_of_bialgebra k (MonoidAlgebra k G)
      greenRed_isBialg := hGreenRedBialg
      redGreen_antipode_left := fun x ↦ by simp [groupRedData, groupGreenData, groupAntipode]
      redGreen_antipode_right := fun x ↦ by simp [groupRedData, groupGreenData, groupAntipode]
      greenRed_antipode_left := fun x ↦ ?_
      greenRed_antipode_right := fun x ↦ ?_ }
  · let L : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
      (groupGreenData k G).mul ∘ₗ (groupAntipode k G).rTensor _ ∘ₗ (groupRedData k G).comul
    let R : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
      (groupGreenData k G).unit ∘ₗ (groupRedData k G).counit
    exact congr($(monoidAlgebra_hom_ext_one (f₁ := L) (f₂ := R) fun g ↦ by
      simp only [L, R, LinearMap.coe_comp, Function.comp_apply, groupRedData_comul_single, map_sum,
        LinearMap.rTensor_tmul, groupAntipode_single, groupGreenData_mul_single k]
      have hsum :
          (∑ h : G, if h⁻¹ = h⁻¹ * g then MonoidAlgebra.single h⁻¹ (1 : k) else 0) =
            if g = 1 then ∑ m : G, MonoidAlgebra.single m (1 : k) else 0 := by
        by_cases hg : g = 1
        · subst hg
          simp only [mul_one, ↓reduceIte]
          exact Equiv.sum_comp (Equiv.inv G) (fun m ↦ MonoidAlgebra.single m (1 : k))
        · simp [hg]
      rw [hsum]
      by_cases hg : g = 1
      · subst hg; simp
      · simp [hg, groupRedData_counit_single_of_ne_one k hg]) x)
  · let L : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
      (groupGreenData k G).mul ∘ₗ (groupAntipode k G).lTensor _ ∘ₗ (groupRedData k G).comul
    let R : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
      (groupGreenData k G).unit ∘ₗ (groupRedData k G).counit
    exact congr($(monoidAlgebra_hom_ext_one (f₁ := L) (f₂ := R) fun g ↦ by
      simp only [L, R, LinearMap.coe_comp, Function.comp_apply, groupRedData_comul_single, map_sum,
        LinearMap.lTensor_tmul, groupAntipode_single, mul_inv_rev, inv_inv,
        groupGreenData_mul_single k]
      have hcond : ∀ h : G, (h = g⁻¹ * h) ↔ g = 1 := fun h ↦
        ⟨fun heq ↦ inv_eq_one.mp (mul_right_cancel (heq.symm.trans (one_mul h).symm)),
         fun hg ↦ by simp [hg]⟩
      simp only [hcond]
      by_cases hg : g = 1
      · subst hg; simp
      · simp [hg, groupRedData_counit_single_of_ne_one k hg]) x)

/-- Concrete instantiation of the finite-group $F$-Hopf algebra on $\mathbb{C}[\mathbb{Z}_2]$. -/
theorem zmod2_isFHopfAlgebra :
    IsFHopfAlgebra (groupRedData ℂ (Multiplicative (ZMod 2)))
      (groupGreenData ℂ (Multiplicative (ZMod 2)))
      (groupAntipode ℂ (Multiplicative (ZMod 2)))
      (groupAntipode ℂ (Multiplicative (ZMod 2))) :=
  groupRedGreen_isFHopfAlgebra ℂ (Multiplicative (ZMod 2))

/-- Concrete non-abelian instantiation of the finite-group $F$-Hopf algebra on $\mathbb{C}[S_3]$,
together with witness non-commutativity of $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$. -/
theorem permFin3_isFHopfAlgebra :
    IsFHopfAlgebra (groupRedData ℂ (Equiv.Perm (Fin 3)))
      (groupGreenData ℂ (Equiv.Perm (Fin 3)))
      (groupAntipode ℂ (Equiv.Perm (Fin 3)))
      (groupAntipode ℂ (Equiv.Perm (Fin 3))) ∧
      ¬ ∀ σ τ : Equiv.Perm (Fin 3), σ * τ = τ * σ := by
  refine ⟨groupRedGreen_isFHopfAlgebra ℂ (Equiv.Perm (Fin 3)), ?_⟩
  intro hcomm
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h := hcomm σ τ
  have h0 : (σ * τ) 0 = (τ * σ) 0 := congr($h 0)
  exact absurd h0 (by decide)

end FiniteGroupFHopfAlgebra

end Papers.arxiv_2312_14807

end
