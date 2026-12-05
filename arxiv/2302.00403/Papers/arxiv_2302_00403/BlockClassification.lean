module

public import Papers.arxiv_2302_00403.BlockNonzeroG
public import Papers.arxiv_2302_00403.BlockZeroG

/-!
# Classification of Transposed Poisson Structures on Block Lie Algebras

This module unites Section 3 (`Theorem B` and the Abstract claims) of Kaygorodov and Khrypchenko,
*Transposed Poisson structures on generalized Witt algebras and Block Lie algebras*
(`arXiv:2302.00403`), combining the $g = 0$ and $g \neq 0$ regimes for Block Lie algebras
$L(A, g, f)$ with non-degenerate $f$ over a field $F$ of characteristic zero under standard Lean
axioms:

1. Every transposed Poisson multiplication on a non-degenerate Block Lie algebra $L(A, g, f)$
   (with $A$ nontrivial and $\mathrm{char}(F) = 0$) is simultaneously a usual Poisson
   multiplication (`Papers.arxiv_2302_00403.BlockAlg.isPoissonMul_of_isTransposedPoissonMul`).
2. Abstract one-to-one correspondence between transposed Poisson multiplications (respectively,
   nontrivial transposed Poisson algebra structures) on $L(A, g, f)$ and commutative associative
   (respectively, nonzero commutative associative) multiplications on an arbitrary complement $V$
   of $[L, L]$ with values in $Z(L)$ (`main.tex:152--153`):
   `Papers.arxiv_2302_00403.BlockAlg.isTransposedPoissonMul_iff_existsUnique_extensionByZero`
   and
   `Papers.arxiv_2302_00403.BlockAlg.isTransposedPoissonAlgebra_iff_existsUnique_extensionByZero`.
3. Unified three-regime classification
   (`Papers.arxiv_2302_00403.BlockAlg.theoremB_classification`) and exact existence criterion
   for nontrivial transposed Poisson algebra structures when $g \neq 0$
   (`Papers.arxiv_2302_00403.BlockAlg.exists_isTransposedPoissonAlgebra_iff_of_g_ne_zero`).
4. Analysis of the literal phrasing $\exists a \in A,\ (g(a), h(a)) \neq (0, -1)$ in Theorem B(iii)
   (`Papers.arxiv_2302_00403.BlockAlg.theoremB_literal_item_iii`): when $g \neq 0$, such an
   element $a$ always exists (take $g(a) \neq 0$), and every multiplication `mul` satisfies
   `LieAlgebra.IsTransposedPoissonMul mul ↔ ∃ star, ...` even when $A_{(0, -1)} = \emptyset$,
   where `center = ⊥` forces `star = 0` and `mul = 0`.
5. Concrete Block algebra witnesses on $\mathcal{B}(0)$ over $\mathbb{C}$ (`main.tex:772--774`;
   `Papers.arxiv_2302_00403.BlockAlg.isTransposedPoissonAlgebra_BAlg_complex_zero_iff`,
   `Papers.arxiv_2302_00403.BlockAlg.bAlg_complex_zero_witness`) and on $\mathcal{B}(0)$,
   $\mathcal{B}(1)$, and $\mathcal{B}(1/2)$ over $\mathbb{Q}$
   (`Papers.arxiv_2302_00403.BlockAlg.bAlg_zero_witness`,
   `Papers.arxiv_2302_00403.BlockAlg.bAlg_one_witness`,
   `Papers.arxiv_2302_00403.BlockAlg.bAlg_inv_two_witness`,
   `Papers.arxiv_2302_00403.BlockAlg.theoremB_bAlg_rat_witnesses`).

## Main declarations

All declarations live in `Papers.arxiv_2302_00403.BlockAlg`:

* `isPoissonMul_of_isTransposedPoissonMul`
* `exists_isTransposedPoissonAlgebra_iff_of_g_ne_zero`
* `isTransposedPoissonMul_iff_existsUnique_extensionByZero`
* `isTransposedPoissonAlgebra_iff_existsUnique_extensionByZero`
* `theoremB_classification`
* `theoremB_literal_item_iii`
* `isTransposedPoissonAlgebra_BAlg_complex_zero_iff`
* `bAlg_complex_zero_witness`
* `bAlg_zero_witness`
* `bAlg_one_witness`
* `bAlg_inv_two_witness`
* `theoremB_bAlg_rat_witnesses`

## Source correspondence

From `main.tex`:
* Abstract (1-to-1 correspondence with commutative associative products $V \times V \to Z(L)$ and
  usual Poisson property for all $L(A, g, f)$):
  `Papers.arxiv_2302_00403.BlockAlg.isPoissonMul_of_isTransposedPoissonMul`,
  `Papers.arxiv_2302_00403.BlockAlg.isTransposedPoissonMul_iff_existsUnique_extensionByZero`,
  `Papers.arxiv_2302_00403.BlockAlg.isTransposedPoissonAlgebra_iff_existsUnique_extensionByZero`.
* Introduction, Theorem B(i)--(iii) uniting  and
  :
  `Papers.arxiv_2302_00403.BlockAlg.theoremB_classification`,
  `Papers.arxiv_2302_00403.BlockAlg.exists_isTransposedPoissonAlgebra_iff_of_g_ne_zero`,
  `Papers.arxiv_2302_00403.BlockAlg.theoremB_literal_item_iii` (addressing the Theorem B(iii)
  print typo $(g(a), h(a)) \neq (0, -1)$ for the intended $(g(a), h(a)) = (0, -1)$).
* Concrete $\mathcal{B}(0)$ complex remark (`main.tex:772--774`) and rational specializations
  ($q = 0, 1, 1/2$):
  `Papers.arxiv_2302_00403.BlockAlg.isTransposedPoissonAlgebra_BAlg_complex_zero_iff`,
  `Papers.arxiv_2302_00403.BlockAlg.bAlg_complex_zero_witness`,
  `Papers.arxiv_2302_00403.BlockAlg.bAlg_zero_witness`,
  `Papers.arxiv_2302_00403.BlockAlg.bAlg_one_witness`,
  `Papers.arxiv_2302_00403.BlockAlg.bAlg_inv_two_witness`,
  `Papers.arxiv_2302_00403.BlockAlg.theoremB_bAlg_rat_witnesses`.

## Source notes

* Theorem B(i) (and ) states uniqueness of the nonzero transposed Poisson
  multiplication $u_0 \cdot u_0 = u_0$ without explicitly saying "up to isomorphism" (witnessed in
  `BlockZeroG.lean` by `Papers.arxiv_2302_00403.BlockAlg.stdZeroMul_ne_two_smul_BAlg_zero`).
* Theorem B(iii) prints $(g(a), h(a)) \neq (0, -1)$ where  intends
  $(g(a), h(a)) = (0, -1)$ (`Papers.arxiv_2302_00403.BlockAlg.theoremB_literal_item_iii`).
-/

public section

namespace Papers.arxiv_2302_00403

namespace BlockAlg

open LieAlgebra LieAlgebra.BlockLie Prelim

/-! ### 1. Automatic Poisson Property, Abstract Correspondence, and Unified Classification -/

section UnifiedClassification

/-- Over a characteristic-zero field `F`, when `A` is nontrivial and `f` is non-degenerate, every
transposed Poisson multiplication `mul` on `BlockLie g f hf hgf` is also a usual Poisson
multiplication. -/
theorem isPoissonMul_of_isTransposedPoissonMul
    {F A : Type*} [Field F] [CharZero F] [AddCommGroup A] [Nontrivial A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
    (hfnd : IsNondegenerate f)
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    {mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) :
    LieAlgebra.IsPoissonMul mul := by
  by_cases hg : g = 0
  · obtain ⟨l, rfl⟩ :=
      (isTransposedPoissonMul_iff_exists_smul_stdZeroMul_of_g_eq_zero hg hfnd).mp hmul
    exact (isPoissonMul_stdZeroMul hg hfnd).smul l
  · obtain ⟨h, hh⟩ := hgf.resolve_left hg
    exact isPoissonMul_of_isTransposedPoissonMul_of_g_ne_zero hg hfnd hh hmul

/-- When `g ≠ 0`, `f` is non-degenerate, and `f a b = g a * h b - g b * h a` over a
characteristic-zero field `F`, `BlockLie g f hf hgf` admits a nontrivial transposed Poisson
algebra structure if and only if `∃ a : A, g a = 0 ∧ h a + 1 = 0`. -/
theorem exists_isTransposedPoissonAlgebra_iff_of_g_ne_zero
    {F A : Type*} [Field F] [CharZero F] [AddCommGroup A]
    {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    (hfnd : IsNondegenerate f) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a} :
    (∃ mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf,
      LieAlgebra.IsTransposedPoissonAlgebra mul) ↔
      ∃ a : A, g a = 0 ∧ h a + 1 = 0 := by
  classical
  constructor
  · rintro ⟨mul, hmul⟩
    by_contra! hdisj
    exact hmul.mul_ne_zero
      (eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint hg hfnd hh
        (fun a ha ↦ hdisj a ha.1 ha.2) hmul.isTransposedPoissonMul)
  · rintro ⟨b₀, hgb0, hhb0⟩
    let a₂ : A := (2 : ℤ) • b₀
    have ha₂ : g a₂ = 0 ∧ h a₂ + 2 = 0 := by
      have hhb : h b₀ = -1 := eq_neg_of_add_eq_zero_left hhb0
      refine ⟨?_, ?_⟩
      · simp [a₂, map_zsmul, hgb0]
      · simp only [a₂, map_zsmul, zsmul_eq_mul, Int.cast_ofNat, hhb]
        ring
    have hub : (u b₀ : BlockLie g f hf hgf) ∈ LieAlgebra.center F (BlockLie g f hf hgf) := by
      rw [← LieSubmodule.mem_toSubmodule, center_toSubmodule_eq_of_g_ne_zero hg hh]
      exact Submodule.subset_span ⟨b₀, ⟨hgb0, hhb0⟩, rfl⟩
    let star :
        (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
        (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
        LieAlgebra.center F (BlockLie g f hf hgf) :=
      LinearMap.mk₂ F
        (fun x y ↦
          ⟨(toFinsuppEquiv x.1 a₂ * toFinsuppEquiv y.1 a₂) • (u b₀ : BlockLie g f hf hgf),
            (LieAlgebra.center F (BlockLie g f hf hgf)).smul_mem _ hub⟩)
        (fun _ _ _ ↦ Subtype.ext (by simp [add_mul, add_smul]))
        (fun _ _ _ ↦ Subtype.ext (by simp [mul_assoc, smul_smul]))
        (fun _ _ _ ↦ Subtype.ext (by simp [mul_add, add_smul]))
        (fun _ _ _ ↦ Subtype.ext (by simp [mul_left_comm, smul_smul]))
    let hcompl := isCompl_complementSubmodule_derivedSeries_one
      (hf := hf) (hgf := hgf) hg hh
    let mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf :=
      LieAlgebra.extensionByZero hcompl star
    have hmul : LieAlgebra.IsTransposedPoissonMul mul :=
      (isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero hg hfnd hh
        ⟨b₀, hgb0, hhb0⟩ mul).mpr ⟨star, fun x y ↦ Subtype.ext (by simp [star, mul_comm]), rfl⟩
    have hua₂ : (u a₂ : BlockLie g f hf hgf) ∈
        (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) := by
      rw [u_mem_complementSubmodule_iff]
      exact ha₂
    have hne : mul ≠ 0 := by
      intro h0
      have hval := DFunLike.congr_fun (DFunLike.congr_fun h0 (u a₂)) (u a₂)
      have hmul_u : mul (u a₂) (u a₂) = u b₀ := by
        have h := LieAlgebra.extensionByZero_apply hcompl star ⟨_, hua₂⟩ ⟨_, hua₂⟩
        simpa [mul, star] using h
      rw [hmul_u, LinearMap.zero_apply, LinearMap.zero_apply] at hval
      exact u_ne_zero b₀ hval
    have hnt : Nontrivial A := by
      obtain ⟨z, hgz⟩ : ∃ z : A, g z ≠ 0 := by
        by_contra! hzero
        exact hg (DFunLike.ext _ _ hzero)
      exact ⟨⟨z, 0, fun hz0 ↦ hgz (by rw [hz0, map_zero])⟩⟩
    exact ⟨mul, Prelim.isTransposedPoissonAlgebra_iff_not_isLieAbelian.mpr
      ⟨hne, not_isLieAbelian hfnd, hmul⟩⟩

private lemma mem_center_and_derived_zero_of_isTransposedPoissonMul
    {F A : Type*} [Field F] [CharZero F] [AddCommGroup A] [Nontrivial A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
    (hfnd : IsNondegenerate f)
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    {mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) :
    (∀ x y : BlockLie g f hf hgf, mul x y ∈ LieAlgebra.center F (BlockLie g f hf hgf)) ∧
    (∀ x d : BlockLie g f hf hgf,
      d ∈ LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1 →
      mul x d = 0 ∧ mul d x = 0) := by
  by_cases hg : g = 0
  · obtain ⟨l, rfl⟩ :=
      (isTransposedPoissonMul_iff_exists_smul_stdZeroMul_of_g_eq_zero hg hfnd).mp hmul
    refine ⟨fun x y ↦ ?_, fun x d hd ↦ ?_⟩
    · have hu0 : (u (0 : A) : BlockLie g f hf hgf) ∈ LieAlgebra.center F (BlockLie g f hf hgf) := by
        rw [← LieSubmodule.mem_toSubmodule, center_toSubmodule_eq_of_g_eq_zero hg hfnd]
        exact Submodule.subset_span rfl
      rw [LinearMap.smul_apply, LinearMap.smul_apply, stdZeroMul_apply]
      exact (LieAlgebra.center F (BlockLie g f hf hgf)).smul_mem _
        ((LieAlgebra.center F (BlockLie g f hf hgf)).smul_mem _ hu0)
    · rw [← LieSubmodule.mem_toSubmodule,
        derivedSeries_one_toSubmodule_eq_of_g_eq_zero hg hfnd, mem_span_u_iff] at hd
      have hd0 : toFinsuppEquiv d 0 = 0 := by
        by_contra hnz
        exact hd 0 hnz rfl
      simp [stdZeroMul_apply, hd0]
  · obtain ⟨h, hh⟩ := hgf.resolve_left hg
    by_cases hex : ∃ a : A, g a = 0 ∧ h a + 1 = 0
    · obtain ⟨star₀, _, rfl⟩ :=
        (isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero
          hg hfnd hh hex mul).mp hmul
      let hcompl := isCompl_complementSubmodule_derivedSeries_one
        (hf := hf) (hgf := hgf) hg hh
      refine ⟨fun x y ↦ LieAlgebra.extensionByZero_mem_center hcompl star₀ x y,
        fun x d hd ↦ ?_⟩
      have hx : x ∈ (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) ⊔
          (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule := by
        rw [hcompl.sup_eq_top]
        trivial
      obtain ⟨v, hv, d', hd', rfl⟩ := Submodule.mem_sup.mp hx
      rw [LieSubmodule.mem_toSubmodule] at hd'
      let v' : (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) := ⟨v, hv⟩
      have h1 := LieAlgebra.extensionByZero_add_apply hcompl star₀ v' 0 hd' hd
      have h2 := LieAlgebra.extensionByZero_add_apply hcompl star₀ 0 v' hd hd'
      simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, zero_add] at h1 h2
      exact ⟨h1, h2⟩
    · push Not at hex
      have hmul0 : mul = 0 :=
        eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint hg hfnd hh
          (fun a ha ↦ hex a ha.1 ha.2) hmul
      subst hmul0
      exact ⟨fun _ _ ↦ (LieAlgebra.center F (BlockLie g f hf hgf)).zero_mem,
        fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Abstract 1-to-1 correspondence (`main.tex:152--153`): over a characteristic-zero field `F`,
when `A` is nontrivial and `f` is non-degenerate, for any complement `V` of `[L, L]` in
`BlockLie g f hf hgf`, transposed Poisson multiplications on `BlockLie g f hf hgf` are in unique
correspondence with symmetric, associative `F`-bilinear multiplications `star : V →ₗ[F] V →ₗ[F]
LieAlgebra.center F (BlockLie g f hf hgf)` via `LieAlgebra.extensionByZero hV`. -/
theorem isTransposedPoissonMul_iff_existsUnique_extensionByZero
    {F A : Type*} [Field F] [CharZero F] [AddCommGroup A] [Nontrivial A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
    (hfnd : IsNondegenerate f)
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    {V : Submodule F (BlockLie g f hf hgf)}
    (hV : IsCompl V (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule)
    (mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) :
    LieAlgebra.IsTransposedPoissonMul mul ↔
      ∃! star : V →ₗ[F] V →ₗ[F] LieAlgebra.center F (BlockLie g f hf hgf),
        (∀ x y : V, star x y = star y x) ∧
        (∀ u v w : V,
          LieAlgebra.extensionByZero hV star
              ((star u v : LieAlgebra.center F (BlockLie g f hf hgf)) :
                BlockLie g f hf hgf)
              (w : BlockLie g f hf hgf) =
            LieAlgebra.extensionByZero hV star
              (u : BlockLie g f hf hgf)
              ((star v w : LieAlgebra.center F (BlockLie g f hf hgf)) :
                BlockLie g f hf hgf)) ∧
        mul = LieAlgebra.extensionByZero hV star := by
  constructor
  · intro hmul
    obtain ⟨hcenter, hderived⟩ :=
      mem_center_and_derived_zero_of_isTransposedPoissonMul hfnd hmul
    let star : V →ₗ[F] V →ₗ[F] LieAlgebra.center F (BlockLie g f hf hgf) :=
      LieAlgebra.restrictToCenter V mul hcenter
    have heq : mul = LieAlgebra.extensionByZero hV star :=
      Prelim.eq_extensionByZero_of_mem_center_of_derived_zero hV mul hcenter hderived
    have hcomm : ∀ x y : V, star x y = star y x := fun x y ↦
      Subtype.ext (hmul.mul_comm (x : BlockLie g f hf hgf) (y : BlockLie g f hf hgf))
    have hassoc : ∀ u v w : V,
        LieAlgebra.extensionByZero hV star
            ((star u v : LieAlgebra.center F (BlockLie g f hf hgf)) :
              BlockLie g f hf hgf)
            (w : BlockLie g f hf hgf) =
          LieAlgebra.extensionByZero hV star
            (u : BlockLie g f hf hgf)
            ((star v w : LieAlgebra.center F (BlockLie g f hf hgf)) :
              BlockLie g f hf hgf) := by
      intro u v w
      have hu := LieAlgebra.extensionByZero_apply hV star u v
      have hv := LieAlgebra.extensionByZero_apply hV star v w
      rw [← hu, ← hv, ← heq]
      exact hmul.mul_assoc (u : BlockLie g f hf hgf) (v : BlockLie g f hf hgf)
        (w : BlockLie g f hf hgf)
    refine ⟨star, ⟨hcomm, hassoc, heq⟩, ?_⟩
    rintro star' ⟨_, _, heq'⟩
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ Subtype.ext ?_
    calc ((star' u v : LieAlgebra.center F (BlockLie g f hf hgf)) : BlockLie g f hf hgf)
        = LieAlgebra.extensionByZero hV star'
            (u : BlockLie g f hf hgf) (v : BlockLie g f hf hgf) :=
          (LieAlgebra.extensionByZero_apply hV star' u v).symm
      _ = mul (u : BlockLie g f hf hgf) (v : BlockLie g f hf hgf) := by rw [← heq']
      _ = LieAlgebra.extensionByZero hV star
            (u : BlockLie g f hf hgf) (v : BlockLie g f hf hgf) := by rw [heq]
      _ = ((star u v : LieAlgebra.center F (BlockLie g f hf hgf)) : BlockLie g f hf hgf) :=
          LieAlgebra.extensionByZero_apply hV star u v
  · rintro ⟨star, ⟨hcomm, hassoc, rfl⟩, _⟩
    exact Prelim.isTransposedPoissonMul_extensionByZero hV star hcomm hassoc

/-- Abstract 1-to-1 correspondence for nontrivial transposed Poisson algebra structures
(`main.tex:152--153`): over a characteristic-zero field `F`, when `A` is nontrivial and `f` is
non-degenerate, for any complement `V` of `[L, L]` in `BlockLie g f hf hgf`, nontrivial transposed
Poisson algebra structures on `BlockLie g f hf hgf` correspond uniquely to nonzero symmetric,
associative `F`-bilinear multiplications `star : V →ₗ[F] V →ₗ[F] LieAlgebra.center F _`. -/
theorem isTransposedPoissonAlgebra_iff_existsUnique_extensionByZero
    {F A : Type*} [Field F] [CharZero F] [AddCommGroup A] [Nontrivial A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
    (hfnd : IsNondegenerate f)
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    {V : Submodule F (BlockLie g f hf hgf)}
    (hV : IsCompl V (LieAlgebra.derivedSeries F (BlockLie g f hf hgf) 1).toSubmodule)
    (mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) :
    LieAlgebra.IsTransposedPoissonAlgebra mul ↔
      ∃! star : V →ₗ[F] V →ₗ[F] LieAlgebra.center F (BlockLie g f hf hgf),
        star ≠ 0 ∧
        (∀ x y : V, star x y = star y x) ∧
        (∀ u v w : V,
          LieAlgebra.extensionByZero hV star
              ((star u v : LieAlgebra.center F (BlockLie g f hf hgf)) :
                BlockLie g f hf hgf)
              (w : BlockLie g f hf hgf) =
            LieAlgebra.extensionByZero hV star
              (u : BlockLie g f hf hgf)
              ((star v w : LieAlgebra.center F (BlockLie g f hf hgf)) :
                BlockLie g f hf hgf)) ∧
        mul = LieAlgebra.extensionByZero hV star := by
  rw [Prelim.isTransposedPoissonAlgebra_iff_not_isLieAbelian,
    isTransposedPoissonMul_iff_existsUnique_extensionByZero hfnd hV mul]
  constructor
  · rintro ⟨hmul0, _, star, ⟨hcomm, hassoc, heq⟩, huniq⟩
    refine ⟨star, ⟨fun h0 ↦ hmul0 ?_, hcomm, hassoc, heq⟩, fun star' ⟨_, h'⟩ ↦ huniq star' h'⟩
    rw [heq, (LieAlgebra.extensionByZero_eq_zero_iff hV star).mpr h0]
  · rintro ⟨star, ⟨hstar0, hcomm, hassoc, heq⟩, huniq⟩
    have hmul0 : mul ≠ 0 := by
      intro h0
      apply hstar0
      rwa [← LieAlgebra.extensionByZero_eq_zero_iff hV, ← heq]
    refine ⟨hmul0, not_isLieAbelian hfnd, star, ⟨hcomm, hassoc, heq⟩, fun star' h' ↦ ?_⟩
    refine huniq star' ⟨fun h0' ↦ hmul0 ?_, h'⟩
    rw [h'.2.2, (LieAlgebra.extensionByZero_eq_zero_iff hV star').mpr h0']

/-- Unified classification of transposed Poisson structures on `BlockLie g f hf hgf` over a
characteristic-zero field `F` with nontrivial `A` and non-degenerate `f`, covering `g = 0`,
`g ≠ 0` with empty `(0, -1)` level set, and `g ≠ 0` with nonempty `(0, -1)` level set. -/
theorem theoremB_classification
    {F A : Type*} [Field F] [CharZero F] [AddCommGroup A] [Nontrivial A]
    {g : A →+ F} {f : A →+ A →+ F} {hf : ∀ a : A, f a a = 0}
    (hfnd : IsNondegenerate f)
    {hgf : g = 0 ∨ ∃ h : A →+ F, ∀ a b : A, f a b = g a * h b - g b * h a}
    (mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) :
    (g = 0 →
      (LieAlgebra.IsTransposedPoissonMul mul ↔ ∃ l : F, mul = l • stdZeroMul) ∧
      (LieAlgebra.IsTransposedPoissonAlgebra mul ↔
        ∃ l : F, l ≠ 0 ∧ mul = l • stdZeroMul) ∧
      (LieAlgebra.IsTransposedPoissonAlgebra mul →
        (∃ e : BlockLie g f hf hgf ≃ₗ⁅F⁆ BlockLie g f hf hgf,
          LieAlgebra.conjMul e stdZeroMul = mul) ∧
        Nonempty (LieAlgebra.TransposedPoissonEquiv
          (stdZeroMul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F]
            BlockLie g f hf hgf)
          mul)) ∧
      (LieAlgebra.IsTransposedPoissonMul mul → LieAlgebra.IsPoissonMul mul)) ∧
    (∀ hg : g ≠ 0, ∀ {h : A →+ F} (hh : ∀ a b : A, f a b = g a * h b - g b * h a),
      ((∀ a : A, ¬(g a = 0 ∧ h a + 1 = 0)) →
        (LieAlgebra.IsTransposedPoissonMul mul → mul = 0) ∧
        ¬LieAlgebra.IsTransposedPoissonAlgebra mul) ∧
      ((∃ a : A, g a = 0 ∧ h a + 1 = 0) →
        (LieAlgebra.IsTransposedPoissonMul mul ↔
          ∃ star :
              (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
              (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
              LieAlgebra.center F (BlockLie g f hf hgf),
            (∀ x y, star x y = star y x) ∧
              mul = LieAlgebra.extensionByZero
                (isCompl_complementSubmodule_derivedSeries_one hg hh) star) ∧
        (LieAlgebra.IsTransposedPoissonAlgebra mul ↔
          ∃ star :
              (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
              (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
              LieAlgebra.center F (BlockLie g f hf hgf),
            star ≠ 0 ∧
              (∀ x y, star x y = star y x) ∧
              mul = LieAlgebra.extensionByZero
                (isCompl_complementSubmodule_derivedSeries_one hg hh) star) ∧
        (LieAlgebra.IsTransposedPoissonMul mul → LieAlgebra.IsPoissonMul mul))) := by
  refine ⟨fun hg ↦ ⟨?_, ?_, ?_, ?_⟩, fun hg h hh ↦ ⟨?_, fun hex ↦ ⟨?_, ?_, ?_⟩⟩⟩
  · exact isTransposedPoissonMul_iff_exists_smul_stdZeroMul_of_g_eq_zero hg hfnd
  · exact isTransposedPoissonAlgebra_iff_exists_smul_stdZeroMul_of_g_eq_zero hg hfnd
  · intro hmul
    exact ⟨exists_lieEquiv_conjMul_stdZeroMul_of_g_eq_zero hg hfnd
        hmul.isTransposedPoissonMul hmul.mul_ne_zero,
      nonempty_transposedPoissonEquiv_stdZeroMul_of_g_eq_zero hg hfnd
        hmul.isTransposedPoissonMul hmul.mul_ne_zero⟩
  · exact fun hmul ↦ isPoissonMul_of_isTransposedPoissonMul hfnd hmul
  · intro hdisj
    refine ⟨fun hmul ↦ eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint
        hg hfnd hh hdisj hmul,
      fun htp ↦ htp.mul_ne_zero
        (eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint
          hg hfnd hh hdisj htp.isTransposedPoissonMul)⟩
  · exact isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero hg hfnd hh hex mul
  · rw [Prelim.isTransposedPoissonAlgebra_iff_not_isLieAbelian,
      isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero hg hfnd hh hex mul]
    let hcompl := isCompl_complementSubmodule_derivedSeries_one
      (hf := hf) (hgf := hgf) hg hh
    constructor
    · rintro ⟨hmul0, _, star, hsymm, heq⟩
      refine ⟨star, fun h0 ↦ hmul0 ?_, hsymm, heq⟩
      rw [heq, (LieAlgebra.extensionByZero_eq_zero_iff hcompl star).mpr h0]
    · rintro ⟨star, hstar0, hsymm, heq⟩
      refine ⟨fun h0 ↦ hstar0 ?_, not_isLieAbelian hfnd, star, hsymm, heq⟩
      rwa [← LieAlgebra.extensionByZero_eq_zero_iff hcompl, ← heq]
  · exact fun hmul ↦ isPoissonMul_of_isTransposedPoissonMul hfnd hmul

end UnifiedClassification

/-! ### 2. Analysis of the Literal Third-Case Condition -/

section LiteralItemThree

/-- Analysis of the literal condition `∃ a : A, ¬(g a = 0 ∧ h a + 1 = 0)` when `g ≠ 0` and
`f a b = g a * h b - g b * h a` with `f` non-degenerate over a characteristic-zero field `F`:
1. `∃ a : A, ¬(g a = 0 ∧ h a + 1 = 0)` holds automatically from `g ≠ 0`.
2. Unconditionally, every `mul` satisfies `IsTransposedPoissonMul mul ↔ ∃ star, ...` (and
   `IsPoissonMul mul`), even when `A_{(0, -1)} = ∅`.
3. When `∀ a : A, ¬(g a = 0 ∧ h a + 1 = 0)`, `LieAlgebra.center F _ = ⊥`, forcing `star = 0`,
   `mul = 0`, and `¬IsTransposedPoissonAlgebra mul`. -/
theorem theoremB_literal_item_iii
    {F A : Type*} [Field F] [CharZero F] [AddCommGroup A]
    {g : A →+ F} (hg : g ≠ 0) {f : A →+ A →+ F} {hf : ∀ c : A, f c c = 0}
    (hfnd : IsNondegenerate f) {h : A →+ F}
    (hh : ∀ a b : A, f a b = g a * h b - g b * h a)
    {hgf : g = 0 ∨ ∃ h' : A →+ F, ∀ a b : A, f a b = g a * h' b - g b * h' a}
    (mul : BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf →ₗ[F] BlockLie g f hf hgf) :
    (∃ a : A, ¬(g a = 0 ∧ h a + 1 = 0)) ∧
    ((LieAlgebra.IsTransposedPoissonMul mul ↔
        ∃ star :
            (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
            (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
            LieAlgebra.center F (BlockLie g f hf hgf),
          (∀ x y, star x y = star y x) ∧
            mul = LieAlgebra.extensionByZero
              (isCompl_complementSubmodule_derivedSeries_one hg hh) star) ∧
      (LieAlgebra.IsTransposedPoissonMul mul → LieAlgebra.IsPoissonMul mul)) ∧
    ((∀ a : A, ¬(g a = 0 ∧ h a + 1 = 0)) →
      LieAlgebra.center F (BlockLie g f hf hgf) = ⊥ ∧
      (∀ star :
          (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
          (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
          LieAlgebra.center F (BlockLie g f hf hgf),
        star = 0) ∧
      (LieAlgebra.IsTransposedPoissonMul mul → mul = 0) ∧
      ¬LieAlgebra.IsTransposedPoissonAlgebra mul) := by
  have hex_not : ∃ a : A, ¬(g a = 0 ∧ h a + 1 = 0) := by
    obtain ⟨a, ha⟩ : ∃ a : A, g a ≠ 0 := by
      by_contra! hzero
      exact hg (DFunLike.ext _ _ hzero)
    exact ⟨a, fun hga ↦ ha hga.1⟩
  have hiff :
      LieAlgebra.IsTransposedPoissonMul mul ↔
        ∃ star :
            (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
            (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
            LieAlgebra.center F (BlockLie g f hf hgf),
          (∀ x y, star x y = star y x) ∧
            mul = LieAlgebra.extensionByZero
              (isCompl_complementSubmodule_derivedSeries_one hg hh) star := by
    constructor
    · intro hmul
      by_cases hex : ∃ a : A, g a = 0 ∧ h a + 1 = 0
      · exact (isTransposedPoissonMul_iff_exists_extensionByZero_of_g_ne_zero
          hg hfnd hh hex mul).mp hmul
      · push Not at hex
        have hmul0 : mul = 0 :=
          eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint hg hfnd hh
            (fun a ha ↦ hex a ha.1 ha.2) hmul
        exact ⟨0, fun _ _ ↦ rfl,
          hmul0.trans ((LieAlgebra.extensionByZero_eq_zero_iff _ _).mpr rfl).symm⟩
    · rintro ⟨star, hsymm, rfl⟩
      have hcompl := isCompl_complementSubmodule_derivedSeries_one
        (hf := hf) (hgf := hgf) hg hh
      have hassoc := (Prelim.isAssociative_extensionByZero_iff hcompl star).mp
        (Prelim.isAssociative_extensionByZero_of_center_le_derived hcompl star
          (center_le_derivedSeries_one_of_g_ne_zero hg hh))
      exact Prelim.isTransposedPoissonMul_extensionByZero hcompl star hsymm hassoc
  have hpoisson : LieAlgebra.IsTransposedPoissonMul mul → LieAlgebra.IsPoissonMul mul :=
    fun hmul ↦ isPoissonMul_of_isTransposedPoissonMul_of_g_ne_zero hg hfnd hh hmul
  have hcollapse : (∀ a : A, ¬(g a = 0 ∧ h a + 1 = 0)) →
      LieAlgebra.center F (BlockLie g f hf hgf) = ⊥ ∧
      (∀ star :
          (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
          (complementSubmodule g h : Submodule F (BlockLie g f hf hgf)) →ₗ[F]
          LieAlgebra.center F (BlockLie g f hf hgf),
        star = 0) ∧
      (LieAlgebra.IsTransposedPoissonMul mul → mul = 0) ∧
      ¬LieAlgebra.IsTransposedPoissonAlgebra mul := by
    intro hdisj
    have hcenter : LieAlgebra.center F (BlockLie g f hf hgf) = ⊥ := by
      rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule,
        center_toSubmodule_eq_of_g_ne_zero hg hh]
      have hemp : {a : A | g a = 0 ∧ h a + 1 = 0} = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact hdisj a
      rw [hemp, Set.image_empty, Submodule.span_empty]
    refine ⟨hcenter, fun star ↦ ?_,
      fun hmul ↦ eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint
        hg hfnd hh hdisj hmul,
      fun htp ↦ htp.mul_ne_zero
        (eq_zero_of_isTransposedPoissonMul_of_g_ne_zero_of_disjoint
          hg hfnd hh hdisj htp.isTransposedPoissonMul)⟩
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ Subtype.ext ?_
    have hmem : ((star u v : LieAlgebra.center F (BlockLie g f hf hgf)) : BlockLie g f hf hgf) ∈
        (⊥ : LieSubmodule F (BlockLie g f hf hgf) (BlockLie g f hf hgf)) :=
      hcenter ▸ (star u v).2
    simpa using (LieSubmodule.mem_bot _).mp hmem
  exact ⟨hex_not, ⟨hiff, hpoisson⟩, hcollapse⟩

end LiteralItemThree

/-! ### 3. Concrete `BAlg` Witnesses Over `ℂ` (`q = 0`) and `ℚ` (`q = 0, 1, 2⁻¹`) -/

section ConcreteSummaryWitnesses

/-- Classification of transposed Poisson algebra structures on the complex Block Lie algebra
`BAlg ℂ 0` (`main.tex:772--774`). -/
theorem isTransposedPoissonAlgebra_BAlg_complex_zero_iff
    {mul : BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0} :
    LieAlgebra.IsTransposedPoissonAlgebra mul ↔
      ∃ l : ℂ, l ≠ 0 ∧ mul = l • (stdZeroMul : BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0) :=
  isTransposedPoissonAlgebra_iff_exists_smul_stdZeroMul_of_g_eq_zero
    blockG_complex_zero isNondegenerate_blockF_complex

/-- Concrete `g = 0` summary witness on `BAlg ℂ 0` (`main.tex:772--774`): scalar-multiple
classification of transposed Poisson structures, Lie-automorphism conjugacy and transposed Poisson
equivalence to `stdZeroMul`, automatic Poisson property, and nontrivial witness `stdZeroMul`. -/
theorem bAlg_complex_zero_witness :
    (∀ mul : BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0,
      (LieAlgebra.IsTransposedPoissonMul mul ↔ ∃ l : ℂ, mul = l • stdZeroMul) ∧
      (LieAlgebra.IsTransposedPoissonAlgebra mul ↔ ∃ l : ℂ, l ≠ 0 ∧ mul = l • stdZeroMul) ∧
      (LieAlgebra.IsTransposedPoissonAlgebra mul →
        (∃ e : BAlg ℂ 0 ≃ₗ⁅ℂ⁆ BAlg ℂ 0, LieAlgebra.conjMul e stdZeroMul = mul) ∧
        Nonempty (LieAlgebra.TransposedPoissonEquiv
          (stdZeroMul : BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0) mul)) ∧
      (LieAlgebra.IsTransposedPoissonMul mul → LieAlgebra.IsPoissonMul mul)) ∧
    LieAlgebra.IsTransposedPoissonAlgebra
      (stdZeroMul : BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0) ∧
    LieAlgebra.IsPoissonMul
      (stdZeroMul : BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0 →ₗ[ℂ] BAlg ℂ 0) := by
  refine ⟨fun mul ↦ ?_, ?_, ?_⟩
  · exact (theoremB_classification isNondegenerate_blockF_complex mul).1 blockG_complex_zero
  · exact isTransposedPoissonAlgebra_BAlg_complex_zero_iff.mpr
      ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩
  · exact isPoissonMul_stdZeroMul blockG_complex_zero isNondegenerate_blockF_complex

/-- Concrete `g = 0` summary witness on `BAlg ℚ 0`: scalar-multiple classification of transposed
Poisson structures, Lie-automorphism conjugacy and transposed Poisson equivalence to `stdZeroMul`,
automatic Poisson property, and nontrivial witness `stdZeroMul`. -/
theorem bAlg_zero_witness :
    (∀ mul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0,
      (LieAlgebra.IsTransposedPoissonMul mul ↔ ∃ l : ℚ, mul = l • stdZeroMul) ∧
      (LieAlgebra.IsTransposedPoissonAlgebra mul ↔ ∃ l : ℚ, l ≠ 0 ∧ mul = l • stdZeroMul) ∧
      (LieAlgebra.IsTransposedPoissonAlgebra mul →
        (∃ e : BAlg ℚ 0 ≃ₗ⁅ℚ⁆ BAlg ℚ 0, LieAlgebra.conjMul e stdZeroMul = mul) ∧
        Nonempty (LieAlgebra.TransposedPoissonEquiv
          (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) mul)) ∧
      (LieAlgebra.IsTransposedPoissonMul mul → LieAlgebra.IsPoissonMul mul)) ∧
    LieAlgebra.IsTransposedPoissonAlgebra
      (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) ∧
    LieAlgebra.IsPoissonMul
      (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) := by
  refine ⟨fun mul ↦ ?_, ?_, ?_⟩
  · exact (theoremB_classification (isNondegenerate_blockF ℚ) mul).1 blockG_rat_zero
  · exact isTransposedPoissonAlgebra_BAlg_zero_iff.mpr ⟨1, one_ne_zero, (one_smul ℚ _).symm⟩
  · exact isPoissonMul_stdZeroMul blockG_rat_zero (isNondegenerate_blockF ℚ)

/-- Concrete `g ≠ 0` summary witness with nonempty `(0, -1)` level set on `BAlg ℚ 1`:
extension-by-zero classification, automatic Poisson property, and nontrivial witness
`bAlgOneMul`. -/
theorem bAlg_one_witness :
    (∀ mul : BAlg ℚ 1 →ₗ[ℚ] BAlg ℚ 1 →ₗ[ℚ] BAlg ℚ 1,
      (LieAlgebra.IsTransposedPoissonMul mul ↔
        ∃ star :
            (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) :
              Submodule ℚ (BAlg ℚ 1)) →ₗ[ℚ]
            (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) :
              Submodule ℚ (BAlg ℚ 1)) →ₗ[ℚ]
            LieAlgebra.center ℚ (BAlg ℚ 1),
          (∀ x y, star x y = star y x) ∧
            mul = LieAlgebra.extensionByZero
              (isCompl_complementSubmodule_derivedSeries_one blockG_rat_one_ne_zero
                (blockF_eq_of_ne_zero one_ne_zero))
              star) ∧
      (LieAlgebra.IsTransposedPoissonAlgebra mul ↔
        ∃ star :
            (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) :
              Submodule ℚ (BAlg ℚ 1)) →ₗ[ℚ]
            (complementSubmodule (blockG (1 : ℚ)) (blockH (1 : ℚ)) :
              Submodule ℚ (BAlg ℚ 1)) →ₗ[ℚ]
            LieAlgebra.center ℚ (BAlg ℚ 1),
          star ≠ 0 ∧
            (∀ x y, star x y = star y x) ∧
            mul = LieAlgebra.extensionByZero
              (isCompl_complementSubmodule_derivedSeries_one blockG_rat_one_ne_zero
                (blockF_eq_of_ne_zero one_ne_zero))
              star) ∧
      (LieAlgebra.IsTransposedPoissonMul mul → LieAlgebra.IsPoissonMul mul)) ∧
    LieAlgebra.IsTransposedPoissonAlgebra bAlgOneMul ∧
    LieAlgebra.IsPoissonMul bAlgOneMul := by
  have hex : ∃ a : ℤ × ℤ, blockG (1 : ℚ) a = 0 ∧ blockH (1 : ℚ) a + 1 = 0 :=
    ⟨((0 : ℤ), (-1 : ℤ)), by simp [blockG_apply, blockH_apply]⟩
  refine ⟨fun mul ↦ ?_, isTransposedPoissonAlgebra_bAlgOneMul.1,
    isTransposedPoissonAlgebra_bAlgOneMul.2⟩
  exact ((theoremB_classification (isNondegenerate_blockF ℚ) mul).2
    blockG_rat_one_ne_zero (blockF_eq_of_ne_zero one_ne_zero)).2 hex

/-- Concrete `g ≠ 0` summary witness with empty `(0, -1)` level set on `BAlg ℚ (2⁻¹)`:
`(1, 0)` satisfies `¬(g a = 0 ∧ h a + 1 = 0)`, yet `∀ a, ¬(g a = 0 ∧ h a + 1 = 0)`,
`LieAlgebra.center ℚ (BAlg ℚ (2⁻¹)) = ⊥`, every transposed Poisson multiplication vanishes (and
is Poisson), and no nontrivial transposed Poisson algebra structure exists. -/
theorem bAlg_inv_two_witness :
    (∃ a : ℤ × ℤ, ¬(blockG ((2 : ℚ)⁻¹) a = 0 ∧ blockH ((2 : ℚ)⁻¹) a + 1 = 0)) ∧
    (∀ a : ℤ × ℤ, ¬(blockG ((2 : ℚ)⁻¹) a = 0 ∧ blockH ((2 : ℚ)⁻¹) a + 1 = 0)) ∧
    LieAlgebra.center ℚ (BAlg ℚ ((2 : ℚ)⁻¹)) = ⊥ ∧
    (∀ mul : BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹),
      LieAlgebra.IsTransposedPoissonMul mul → mul = 0 ∧ LieAlgebra.IsPoissonMul mul) ∧
    ¬∃ mul : BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹),
      LieAlgebra.IsTransposedPoissonAlgebra mul := by
  have h10 : ∃ a : ℤ × ℤ, ¬(blockG ((2 : ℚ)⁻¹) a = 0 ∧ blockH ((2 : ℚ)⁻¹) a + 1 = 0) :=
    ⟨((1 : ℤ), (0 : ℤ)), by simp [blockG_apply]⟩
  refine ⟨h10, forall_not_levelSet_BAlg_inv_two, center_BAlg_inv_two, fun mul hmul ↦ ?_, ?_⟩
  · have h0 : mul = 0 := ((theoremB_classification (isNondegenerate_blockF ℚ) mul).2
      blockG_rat_inv_two_ne_zero (blockF_eq_of_ne_zero (by norm_num))).1
      forall_not_levelSet_BAlg_inv_two |>.1 hmul
    exact ⟨h0, isPoissonMul_of_isTransposedPoissonMul (isNondegenerate_blockF ℚ) hmul⟩
  · rw [exists_isTransposedPoissonAlgebra_iff_of_g_ne_zero blockG_rat_inv_two_ne_zero
      (isNondegenerate_blockF ℚ) (blockF_eq_of_ne_zero (by norm_num))]
    exact not_exists.mpr forall_not_levelSet_BAlg_inv_two

/-- Combined concrete witness across all three regimes on `BAlg ℚ q` (`q = 0`, `q = 1`, `q = 2⁻¹`):
`BAlg ℚ 0` and `BAlg ℚ 1` admit nontrivial transposed Poisson algebra structures (which are also
usual Poisson multiplications), whereas on `BAlg ℚ (2⁻¹)` every transposed Poisson multiplication
vanishes despite `(1, 0)` satisfying `¬(blockG (2⁻¹) a = 0 ∧ blockH (2⁻¹) a + 1 = 0)`. -/
theorem theoremB_bAlg_rat_witnesses :
    (LieAlgebra.IsTransposedPoissonAlgebra
        (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0) ∧
      LieAlgebra.IsPoissonMul
        (stdZeroMul : BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0 →ₗ[ℚ] BAlg ℚ 0)) ∧
    (LieAlgebra.IsTransposedPoissonAlgebra bAlgOneMul ∧
      LieAlgebra.IsPoissonMul bAlgOneMul) ∧
    ((∃ a : ℤ × ℤ, ¬(blockG ((2 : ℚ)⁻¹) a = 0 ∧ blockH ((2 : ℚ)⁻¹) a + 1 = 0)) ∧
      LieAlgebra.center ℚ (BAlg ℚ ((2 : ℚ)⁻¹)) = ⊥ ∧
      (∀ mul : BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹),
        LieAlgebra.IsTransposedPoissonMul mul → mul = 0 ∧ LieAlgebra.IsPoissonMul mul) ∧
      ¬∃ mul : BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹) →ₗ[ℚ] BAlg ℚ ((2 : ℚ)⁻¹),
        LieAlgebra.IsTransposedPoissonAlgebra mul) :=
  ⟨⟨bAlg_zero_witness.2.1, bAlg_zero_witness.2.2⟩,
    ⟨bAlg_one_witness.2.1, bAlg_one_witness.2.2⟩,
    ⟨bAlg_inv_two_witness.1, bAlg_inv_two_witness.2.2.1, bAlg_inv_two_witness.2.2.2.1,
      bAlg_inv_two_witness.2.2.2.2⟩⟩

end ConcreteSummaryWitnesses

end BlockAlg

end Papers.arxiv_2302_00403
