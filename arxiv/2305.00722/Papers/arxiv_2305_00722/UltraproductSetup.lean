module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.IsAlgClosed.Ultraproduct.Basic
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2305_00722.FansAndTori

import Mathlib.Tactic.Linarith

/-!
# Ultraproduct and Hyperreal Setup for Jordan's Theorem (`arXiv:2305.00722`, Section 6)

Foundational ultraproduct, pseudofinite size, limited/unlimited hyperreal, and nonstandard-fan
machinery for Section 6 of Emmanuel Breuillard, *"An exposition of Jordan's original proof of his
theorem on finite subgroups of $\mathrm{GL}_n(\mathbb{C})$"*, `arXiv:2305.00722`
(`main.tex`, lines 567–588):

1. **Field ultraproduct and algebraic closure transfer (`line 577`)**:
   Along `NonstandardFilter := (Filter.hyperfilter ℕ : Filter ℕ)`, `UltraproductField K` is
   algebraically closed whenever each factor `K m` is algebraically closed
   (`isAlgClosed_ultraproductField`).
2. **Internal matrix ultraproducts, pseudofinite sizes, and limited hyperreals (`lines 572, 577`)**:
   Canonical isomorphisms `matrixUltraproductEquiv` and `glUltraproductEquiv`, internal subgroups
   `InternalSubgroup G`, internal normality transfer (`internalSubgroup_normal_of_eventually`,
   `internalSubgroup_eventually_normal_of_normal`), pseudofinite cardinalities `pseudoCard` and
   proportions `pseudoProp` (with finite-group index identities `inv_index_eq_pseudoProp`,
   `inv_scalarSubgroup_index_eq_pseudoProp`, `inv_relIndex_eq_pseudoCard_div`), and limited vs.
   unlimited hyperreals (`IsLimitedHyperreal`, `IsUnlimitedHyperreal`).
3. **Nonstandard fans and standard-part cancellation (`lines 577–588`)**:
   Definition and properties of nonstandard fans (`IsNonstandardFan`,
   `isNonstandardFan_scalarSubgroup`, `isNonstandardFan_of_eventually_isMFan`), standard-part
   subsum cancellation (`stdPart_eq_zero_of_inv_eq_add_sum_inv`, `stdPart_subsum_cancellation`),
   divisibility cancellation (`unlimited_divisor_eq_of_inv_eq_sum_inv`), and normalizer saturation
   (`eventually_normal_and_bounded_index_of_nonstandard_class_eq`).

## Main declarations

- `Papers.arxiv_2305_00722.NonstandardFilter`,
  `Papers.arxiv_2305_00722.UltraproductField`,
  `Papers.arxiv_2305_00722.isAlgClosed_ultraproductField`
- `Papers.arxiv_2305_00722.matrixUltraproductEquiv`,
  `Papers.arxiv_2305_00722.glUltraproductEquiv`,
  `Papers.arxiv_2305_00722.InternalSubgroup`,
  `Papers.arxiv_2305_00722.internalSubgroup_eventually_normal_of_normal`
- `Papers.arxiv_2305_00722.pseudoCard`,
  `Papers.arxiv_2305_00722.pseudoProp`,
  `Papers.arxiv_2305_00722.inv_scalarSubgroup_index_eq_pseudoProp`,
  `Papers.arxiv_2305_00722.IsLimitedHyperreal`,
  `Papers.arxiv_2305_00722.IsUnlimitedHyperreal`
- `Papers.arxiv_2305_00722.IsNonstandardFan`,
  `Papers.arxiv_2305_00722.isNonstandardFan_scalarSubgroup`,
  `Papers.arxiv_2305_00722.isNonstandardFan_of_eventually_isMFan`
- `Papers.arxiv_2305_00722.stdPart_eq_zero_of_inv_eq_add_sum_inv`,
  `Papers.arxiv_2305_00722.stdPart_subsum_cancellation`,
  `Papers.arxiv_2305_00722.unlimited_divisor_eq_of_inv_eq_sum_inv`,
  `Papers.arxiv_2305_00722.eventually_normal_and_bounded_index_of_nonstandard_class_eq`

## Formalization Notes

None.
-/

public section

open Filter Matrix

namespace Papers.arxiv_2305_00722

/-! ### 1. Field Ultraproduct and Algebraic Closure Transfer -/

/-- The nonprincipal ultrafilter on `ℕ` extending the cofinite filter (`Filter.hyperfilter ℕ`). -/
noncomputable abbrev NonstandardFilter : Filter ℕ :=
  (Filter.hyperfilter ℕ : Filter ℕ)

/-- The ultraproduct field `K̂ = ∏_{m → 𝒰} K m` of a sequence of fields `K : ℕ → Type*` along
`NonstandardFilter` (`arXiv:2305.00722`, Section 6, line 577). -/
abbrev UltraproductField (K : ℕ → Type*) : Type _ :=
  NonstandardFilter.Product K

/-- Any ultraproduct `UltraproductField K` of algebraically closed fields `K m` is algebraically
closed (`arXiv:2305.00722`, Section 6, line 577). -/
theorem isAlgClosed_ultraproductField (K : ℕ → Type*) [∀ m, Field (K m)]
    [∀ m, IsAlgClosed (K m)] :
    IsAlgClosed (UltraproductField K) :=
  Filter.Product.instIsAlgClosed

/-! ### 2. Internal Matrix Ultraproducts, Pseudofinite Sizes, and Limited Hyperreals -/

section MatrixUltraproduct

/-- Pointwise ring structure on a filter product of (possibly non-commutative) rings. -/
scoped instance instProductRing {α : Type*} {l : Filter α} {R : α → Type*}
    [∀ i, Ring (R i)] : Ring (l.Product R) :=
  Function.Surjective.ring (Filter.Product.ofPi (l := l) (R := R))
    Quot.mk_surjective rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Pointwise group structure on a filter product of groups. -/
scoped instance instProductGroup {α : Type*} {l : Filter α} {G : α → Type*}
    [∀ i, Group (G i)] : Group (l.Product G) :=
  Function.Surjective.group (Filter.Product.ofPi (l := l) (R := G))
    Quot.mk_surjective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Canonical ring isomorphism identifying the ultraproduct of `Matrix (Fin n) (Fin n) (K m)` with
`Matrix (Fin n) (Fin n) (UltraproductField K)`. -/
noncomputable def matrixUltraproductSymm (n : ℕ) (K : ℕ → Type*) [∀ m, Field (K m)] :
    NonstandardFilter.Product (fun m ↦ Matrix (Fin n) (Fin n) (K m)) ≃+*
      Matrix (Fin n) (Fin n) (UltraproductField K) where
  toFun M := Quotient.liftOn' M
    (fun M_seq i j ↦ Filter.Product.ofPi (l := NonstandardFilter) (fun m ↦ M_seq m i j))
    fun _ _ hM ↦ by
      ext i j
      exact Filter.Product.coe_eq.mpr (hM.mono fun _ hm ↦ congrFun (congrFun hm i) j)
  invFun A := Filter.Product.ofPi (l := NonstandardFilter) (fun m i j ↦ Quotient.out (A i j) m)
  left_inv M := Filter.Product.inductionOn M fun M_seq ↦ by
    apply Filter.Product.coe_eq.mpr
    have hall : ∀ p : Fin n × Fin n, ∀ᶠ m in NonstandardFilter,
        Quotient.out (Filter.Product.ofPi (l := NonstandardFilter)
          (fun k ↦ M_seq k p.1 p.2)) m = M_seq m p.1 p.2 := fun p ↦
      Filter.Product.coe_eq.mp (Quotient.out_eq'
        (Filter.Product.ofPi (l := NonstandardFilter) (fun k ↦ M_seq k p.1 p.2)))
    filter_upwards [Filter.eventually_all.mpr hall] with m hm
    ext i j
    exact hm (i, j)
  right_inv A := by ext i j; exact Quotient.out_eq' (A i j)
  map_mul' M₁ M₂ := Filter.Product.inductionOn₂ M₁ M₂ fun A B ↦ by
    ext i j
    change Filter.Product.ofPi (l := NonstandardFilter) (fun m ↦ (A m * B m) i j) =
      ∑ k, Filter.Product.ofPi (l := NonstandardFilter) (fun m ↦ A m i k) *
        Filter.Product.ofPi (l := NonstandardFilter) (fun m ↦ B m k j)
    simp only [Matrix.mul_apply, ← Filter.Product.coe_mul, ← Filter.Product.coe_sum]
    congr 1; ext m; simp [Finset.sum_apply]
  map_add' M₁ M₂ := Filter.Product.inductionOn₂ M₁ M₂ fun _ _ ↦ by ext i j; rfl

/-- Canonical ring isomorphism identifying `Matrix (Fin n) (Fin n) (UltraproductField K)` with the
ultraproduct of the matrix rings `Matrix (Fin n) (Fin n) (K m)` (`arXiv:2305.00722`, Section 6,
line 577). -/
noncomputable def matrixUltraproductEquiv (n : ℕ) (K : ℕ → Type*) [∀ m, Field (K m)] :
    Matrix (Fin n) (Fin n) (UltraproductField K) ≃+*
      NonstandardFilter.Product (fun m ↦ Matrix (Fin n) (Fin n) (K m)) :=
  (matrixUltraproductSymm n K).symm

/-- Definitional equation for `matrixUltraproductEquiv`. -/
theorem matrixUltraproductEquiv_def (n : ℕ) (K : ℕ → Type*) [∀ m, Field (K m)] :
    matrixUltraproductEquiv n K = (matrixUltraproductSymm n K).symm := by
  rfl

/-- Evaluation of `(matrixUltraproductEquiv n K).symm` on a sequence of matrices. -/
@[simp]
theorem matrixUltraproductEquiv_symm_coe {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    (M : ∀ m, Matrix (Fin n) (Fin n) (K m)) (i j : Fin n) :
    (matrixUltraproductEquiv n K).symm
      (M : NonstandardFilter.Product (fun m ↦ Matrix (Fin n) (Fin n) (K m))) i j =
      ((fun m ↦ M m i j : ∀ m, K m) : UltraproductField K) := by
  rfl

/-- Canonical group isomorphism identifying the ultraproduct of unit groups `(R m)ˣ` with the unit
group `(NonstandardFilter.Product R)ˣ`. -/
noncomputable def unitsUltraproductSymm {R : ℕ → Type*} [∀ m, Ring (R m)] :
    NonstandardFilter.Product (fun m ↦ (R m)ˣ) ≃* (NonstandardFilter.Product R)ˣ where
  toFun g := Quotient.liftOn' g
    (fun g_seq ↦
      ⟨Filter.Product.ofPi (l := NonstandardFilter) (fun m ↦ (g_seq m : R m)),
       Filter.Product.ofPi (l := NonstandardFilter) (fun m ↦ (↑(g_seq m)⁻¹ : R m)),
       Filter.Product.coe_eq.mpr (Eventually.of_forall fun m ↦ Units.mul_inv (g_seq m)),
       Filter.Product.coe_eq.mpr (Eventually.of_forall fun m ↦ Units.inv_mul (g_seq m))⟩)
    fun _ _ hg ↦ by
      ext; exact Filter.Product.coe_eq.mpr (hg.mono fun _ hm ↦ congrArg Units.val hm)
  invFun u := by
    classical
    let A : ∀ m, R m :=
      @Quotient.out _ (NonstandardFilter.productSetoid R) (u : NonstandardFilter.Product R)
    exact Filter.Product.ofPi (l := NonstandardFilter)
      (fun m ↦ if hm : IsUnit (A m) then hm.unit else 1)
  left_inv g := Filter.Product.inductionOn g fun g_seq ↦ by
    classical
    apply Filter.Product.coe_eq.mpr
    let x : NonstandardFilter.Product R :=
      Filter.Product.ofPi (l := NonstandardFilter) (fun k ↦ (g_seq k : R k))
    have hout : ∀ᶠ m in NonstandardFilter,
        @Quotient.out _ (NonstandardFilter.productSetoid R) x m = (g_seq m : R m) :=
      Filter.Product.coe_eq.mp (@Quotient.out_eq' _ (NonstandardFilter.productSetoid R) x)
    filter_upwards [hout] with m hm
    ext
    change (if hm : IsUnit (@Quotient.out _ (NonstandardFilter.productSetoid R) x m) then
      hm.unit else 1 : (R m)ˣ).val = (g_seq m : R m)
    simp only [hm, Units.isUnit, dite_eq_left, IsUnit.unit_spec]
  right_inv u := by
    classical
    ext
    let u0 : NonstandardFilter.Product R := (u : NonstandardFilter.Product R)
    let u1 : NonstandardFilter.Product R := ((↑u⁻¹ : NonstandardFilter.Product R))
    let A : ∀ m, R m := @Quotient.out _ (NonstandardFilter.productSetoid R) u0
    let B : ∀ m, R m := @Quotient.out _ (NonstandardFilter.productSetoid R) u1
    have hout0 : Filter.Product.ofPi (l := NonstandardFilter) A = u0 :=
      @Quotient.out_eq' _ (NonstandardFilter.productSetoid R) u0
    have hout1 : Filter.Product.ofPi (l := NonstandardFilter) B = u1 :=
      @Quotient.out_eq' _ (NonstandardFilter.productSetoid R) u1
    have hAB : ∀ᶠ m in NonstandardFilter, A m * B m = 1 :=
      Filter.Product.coe_eq.mp (by
        change Filter.Product.ofPi (l := NonstandardFilter) A *
          Filter.Product.ofPi (l := NonstandardFilter) B = 1
        rw [hout0, hout1]; exact Units.mul_inv u)
    have hBA : ∀ᶠ m in NonstandardFilter, B m * A m = 1 :=
      Filter.Product.coe_eq.mp (by
        change Filter.Product.ofPi (l := NonstandardFilter) B *
          Filter.Product.ofPi (l := NonstandardFilter) A = 1
        rw [hout1, hout0]; exact Units.inv_mul u)
    have hunit : ∀ᶠ m in NonstandardFilter, IsUnit (A m) := by
      filter_upwards [hAB, hBA] with m hab hba
      exact ⟨⟨A m, B m, hab, hba⟩, rfl⟩
    have heq : Filter.Product.ofPi (l := NonstandardFilter)
        (fun m ↦ (if hm : IsUnit (A m) then hm.unit else 1 : (R m)ˣ).val) =
        Filter.Product.ofPi (l := NonstandardFilter) A := by
      apply Filter.Product.coe_eq.mpr
      filter_upwards [hunit] with m hm
      simp only [hm, dite_eq_left, IsUnit.unit_spec]
    change Filter.Product.ofPi (l := NonstandardFilter)
      (fun m ↦ (if hm : IsUnit (A m) then hm.unit else 1 : (R m)ˣ).val) = u0
    rw [heq, hout0]
  map_mul' g₁ g₂ := Filter.Product.inductionOn₂ g₁ g₂ fun _ _ ↦ by ext; rfl

/-- Canonical group isomorphism identifying `GL (Fin n) (UltraproductField K)` with the
ultraproduct of the general linear groups `GL (Fin n) (K m)` (`arXiv:2305.00722`, Section 6,
line 577). -/
noncomputable def glUltraproductEquiv (n : ℕ) (K : ℕ → Type*) [∀ m, Field (K m)] :
    GL (Fin n) (UltraproductField K) ≃*
      NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)) :=
  (unitsUltraproductSymm.trans (Units.mapEquiv (matrixUltraproductSymm n K).toMulEquiv)).symm

/-- Entrywise evaluation of `(glUltraproductEquiv n K).symm` on a sequence of invertible matrices.
-/
@[simp]
theorem glUltraproductEquiv_symm_coe_apply {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    (g : ∀ m, GL (Fin n) (K m)) (i j : Fin n) :
    ((↑((glUltraproductEquiv n K).symm
      (g : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))) :
        Matrix (Fin n) (Fin n) (UltraproductField K)) i j) =
      ((fun m ↦ (g m : Matrix (Fin n) (Fin n) (K m)) i j : ∀ m, K m) : UltraproductField K) := by
  rfl

/-- Every element of `GL (Fin n) (UltraproductField K)` is represented via
`(glUltraproductEquiv n K).symm` by a sequence `g_seq : ∀ m, GL (Fin n) (K m)`. -/
theorem exists_seq_eq_glUltraproductEquiv_symm {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    (g : GL (Fin n) (UltraproductField K)) :
    ∃ g_seq : ∀ m, GL (Fin n) (K m),
      (glUltraproductEquiv n K).symm
        (g_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) = g := by
  obtain ⟨g_seq, hg_seq⟩ := Quotient.exists_rep ((glUltraproductEquiv n K) g)
  exact ⟨g_seq, by
    change (glUltraproductEquiv n K).symm (Quotient.mk _ g_seq) = g
    rw [hg_seq, MulEquiv.symm_apply_apply]⟩

/-- The internal ultraproduct subgroup `Ĝ ≤ GL (Fin n) (UltraproductField K)` of a sequence of
subgroups `G m ≤ GL (Fin n) (K m)`, consisting of elements represented `NonstandardFilter`-almost
everywhere by elements `g m ∈ G m` (`arXiv:2305.00722`, Section 6, line 577). -/
noncomputable def InternalSubgroup {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    (G : ∀ m, Subgroup (GL (Fin n) (K m))) :
    Subgroup (GL (Fin n) (UltraproductField K)) :=
  Subgroup.map (glUltraproductEquiv n K).symm.toMonoidHom
    { carrier := {x | ∃ g : ∀ m, GL (Fin n) (K m),
        (∀ᶠ m in NonstandardFilter, g m ∈ G m) ∧
          (g : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) = x}
      one_mem' := ⟨fun _ ↦ 1, Eventually.of_forall fun m ↦ (G m).one_mem, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
        exact ⟨fun m ↦ g₁ m * g₂ m,
          hg₂.mp (hg₁.mono fun m h₁ h₂ ↦ (G m).mul_mem h₁ h₂), rfl⟩
      inv_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨fun m ↦ (g m)⁻¹, hg.mono fun m h ↦ (G m).inv_mem h, rfl⟩ }

/-- Membership characterization for `InternalSubgroup G`. -/
theorem mem_internalSubgroup_iff {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    {G : ∀ m, Subgroup (GL (Fin n) (K m))} {x : GL (Fin n) (UltraproductField K)} :
    x ∈ InternalSubgroup G ↔
      ∃ g : ∀ m, GL (Fin n) (K m),
        (∀ᶠ m in NonstandardFilter, g m ∈ G m) ∧
          (glUltraproductEquiv n K).symm
            (g : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) = x := by
  simp only [InternalSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_mk]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hx⟩
    exact ⟨g, hg, hx⟩
  · rintro ⟨g, hg, hx⟩
    exact ⟨_, ⟨g, hg, rfl⟩, hx⟩

/-- Monotonicity of `InternalSubgroup` under `NonstandardFilter`-eventual subgroup inclusion. -/
theorem internalSubgroup_mono_of_eventually {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    {H G : ∀ m, Subgroup (GL (Fin n) (K m))} (hHG : ∀ᶠ m in NonstandardFilter, H m ≤ G m) :
    InternalSubgroup H ≤ InternalSubgroup G := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := mem_internalSubgroup_iff.mp hx
  exact mem_internalSubgroup_iff.mpr ⟨g, hHG.mp (hg.mono fun _ hgm hle ↦ hle hgm), rfl⟩

/-- Normality of `InternalSubgroup H` in `InternalSubgroup G` when `H m ≤ G m` and `H m` is normal
in `G m` `NonstandardFilter`-eventually (`arXiv:2305.00722`, Section 6, line 581). -/
theorem internalSubgroup_normal_of_eventually {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    {H G : ∀ m, Subgroup (GL (Fin n) (K m))}
    (hHG : ∀ᶠ m in NonstandardFilter, H m ≤ G m)
    (hnorm : ∀ᶠ m in NonstandardFilter, ∀ g ∈ G m, ∀ h ∈ H m, g * h * g⁻¹ ∈ H m) :
    ∀ g ∈ InternalSubgroup G, ∀ h ∈ InternalSubgroup H, g * h * g⁻¹ ∈ InternalSubgroup H := by
  intro x hx y hy
  obtain ⟨g, hg, rfl⟩ := mem_internalSubgroup_iff.mp hx
  obtain ⟨h, hh, rfl⟩ := mem_internalSubgroup_iff.mp hy
  refine mem_internalSubgroup_iff.mpr ⟨fun m ↦ g m * h m * (g m)⁻¹, ?_, by
    rw [← map_inv, ← map_mul, ← map_mul]; rfl⟩
  filter_upwards [hg, hh, hHG, hnorm] with m hgm hhm _ hn
  exact hn (g m) hgm (h m) hhm

/-- Converse normality transfer for internal subgroups: if `H m ≤ G m` `NonstandardFilter`-
eventually and `InternalSubgroup H` is invariant under conjugation by `InternalSubgroup G`, then
`(H m).subgroupOf (G m)` is normal in `G m` `NonstandardFilter`-eventually
(`arXiv:2305.00722`, Section 6, line 581). -/
theorem internalSubgroup_eventually_normal_of_normal {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    {H G : ∀ m, Subgroup (GL (Fin n) (K m))}
    (hHG : ∀ᶠ m in NonstandardFilter, H m ≤ G m)
    (hnorm : ∀ g ∈ InternalSubgroup G, ∀ f ∈ InternalSubgroup H,
      g * f * g⁻¹ ∈ InternalSubgroup H) :
    ∀ᶠ m in NonstandardFilter, ((H m).subgroupOf (G m)).Normal := by
  classical
  by_contra hnot
  rw [← Ultrafilter.eventually_not] at hnot
  have hbad : ∀ᶠ m in NonstandardFilter,
      ∃ g ∈ G m, ∃ f ∈ H m, g * f * g⁻¹ ∉ H m := by
    filter_upwards [hnot, hHG] with m hnm hle
    by_contra hok
    push Not at hok
    exact hnm ⟨fun ⟨f, _⟩ hf ⟨g, hg⟩ ↦ hok g hg f hf⟩
  let P : ℕ → Prop := fun m ↦ ∃ g ∈ G m, ∃ f ∈ H m, g * f * g⁻¹ ∉ H m
  let g_seq : ∀ m, GL (Fin n) (K m) := fun m ↦
    if hm : P m then hm.choose else 1
  let f_seq : ∀ m, GL (Fin n) (K m) := fun m ↦
    if hm : P m then hm.choose_spec.2.choose else 1
  have hg_ev : ∀ᶠ m in NonstandardFilter, g_seq m ∈ G m := by
    filter_upwards [hbad] with m hm
    change (if h : P m then h.choose else 1) ∈ G m
    split_ifs with h
    · exact h.choose_spec.1
    · exact absurd hm h
  have hf_ev : ∀ᶠ m in NonstandardFilter, f_seq m ∈ H m := by
    filter_upwards [hbad] with m hm
    change (if h : P m then h.choose_spec.2.choose else 1) ∈ H m
    split_ifs with h
    · exact h.choose_spec.2.choose_spec.1
    · exact absurd hm h
  have hnotin_ev : ∀ᶠ m in NonstandardFilter, g_seq m * f_seq m * (g_seq m)⁻¹ ∉ H m := by
    filter_upwards [hbad] with m hm
    change (if h : P m then h.choose else 1) * (if h : P m then h.choose_spec.2.choose else 1) *
      (if h : P m then h.choose else 1)⁻¹ ∉ H m
    split_ifs with h
    · exact h.choose_spec.2.choose_spec.2
    · exact absurd hm h
  let g_hat : GL (Fin n) (UltraproductField K) :=
    (glUltraproductEquiv n K).symm (g_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))
  let f_hat : GL (Fin n) (UltraproductField K) :=
    (glUltraproductEquiv n K).symm (f_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))
  have hg_hat : g_hat ∈ InternalSubgroup G := mem_internalSubgroup_iff.mpr ⟨g_seq, hg_ev, rfl⟩
  have hf_hat : f_hat ∈ InternalSubgroup H := mem_internalSubgroup_iff.mpr ⟨f_seq, hf_ev, rfl⟩
  obtain ⟨h_seq, hh_ev, hh_eq⟩ := mem_internalSubgroup_iff.mp (hnorm g_hat hg_hat f_hat hf_hat)
  have hprod_eq : (h_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) =
      ((fun m ↦ g_seq m * f_seq m * (g_seq m)⁻¹ : ∀ m, GL (Fin n) (K m)) :
        NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) := by
    apply (glUltraproductEquiv n K).symm.injective
    refine hh_eq.trans ?_
    dsimp only [g_hat, f_hat]
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  have heq_ev : ∀ᶠ m in NonstandardFilter, h_seq m = g_seq m * f_seq m * (g_seq m)⁻¹ :=
    Filter.Product.coe_eq.mp hprod_eq
  obtain ⟨m, hhm, heqm, hnotin⟩ := (hh_ev.and (heq_ev.and hnotin_ev)).exists
  exact hnotin (heqm ▸ hhm)

end MatrixUltraproduct

section PseudofiniteAndLimited

/-- The pseudofinite cardinality `|Ĥ| ∈ ℝ*` of a sequence of subgroups `H m ≤ G m`
(`arXiv:2305.00722`, Section 6, line 577). -/
noncomputable def pseudoCard {G : ℕ → Type*} [∀ m, Group (G m)]
    (H : ∀ m, Subgroup (G m)) : Hyperreal :=
  Hyperreal.ofSeq fun m ↦ (Nat.card (H m) : ℝ)

/-- Definitional unfolding of `pseudoCard`. -/
theorem pseudoCard_def {G : ℕ → Type*} [∀ m, Group (G m)] (H : ∀ m, Subgroup (G m)) :
    pseudoCard H = Hyperreal.ofSeq (fun m ↦ (Nat.card (H m) : ℝ)) := by
  rfl

/-- The pseudofinite proportion `|Ĥ| / |Ĝ| ∈ ℝ*` of a sequence of subgroups `H m ≤ G m` inside
finite groups `G m` (`arXiv:2305.00722`, Section 6, line 577). -/
noncomputable def pseudoProp (G : ℕ → Type*) [∀ m, Group (G m)] [∀ m, Finite (G m)]
    (H : ∀ m, Subgroup (G m)) : Hyperreal :=
  let _ : ∀ m, Fintype (G m) := fun m ↦ Fintype.ofFinite (G m)
  let _ : ∀ m, Fintype (H m) := fun m ↦ Fintype.ofFinite (H m)
  Hyperreal.ofSeq (fun m ↦ (Fintype.card (H m) : ℝ)) /
    Hyperreal.ofSeq (fun m ↦ (Fintype.card (G m) : ℝ))

/-- Definitional unfolding of `pseudoProp`. -/
theorem pseudoProp_def (G : ℕ → Type*) [∀ m, Group (G m)] [∀ m, Finite (G m)]
    (H : ∀ m, Subgroup (G m)) :
    pseudoProp G H = pseudoCard H / pseudoCard (fun m ↦ (⊤ : Subgroup (G m))) := by
  let _ : ∀ m, Fintype (G m) := fun m ↦ Fintype.ofFinite (G m)
  let _ : ∀ m, Fintype (H m) := fun m ↦ Fintype.ofFinite (H m)
  have h1 : (fun m ↦ (Fintype.card (H m) : ℝ)) = fun m ↦ (Nat.card (H m) : ℝ) := by
    ext m; rw [Nat.card_eq_fintype_card]
  have h2 : (fun m ↦ (Fintype.card (G m) : ℝ)) =
      fun m ↦ (Nat.card (⊤ : Subgroup (G m)) : ℝ) := by
    ext m
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup (G m)) ≃* G m).toEquiv.symm]
  simp only [pseudoProp, pseudoCard_def, h1, h2]

/-- For finite groups `G m` and subgroups `H m ≤ G m`, the inverse hyperreal index
`(1 : ℝ*) / ([G m : H m])^*` equals `pseudoProp G H` (`arXiv:2305.00722`, Section 6,
line 577). -/
theorem inv_index_eq_pseudoProp (G : ℕ → Type*) [∀ m, Group (G m)] [∀ m, Finite (G m)]
    (H : ∀ m, Subgroup (G m)) :
    (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ ((H m).index : ℝ)) = pseudoProp G H := by
  rw [pseudoProp_def, pseudoCard_def, pseudoCard_def]
  change Hyperreal.ofSeq (fun m ↦ (1 : ℝ) / ((H m).index : ℝ)) =
    Hyperreal.ofSeq (fun m ↦ (Nat.card (H m) : ℝ) / (Nat.card (⊤ : Subgroup (G m)) : ℝ))
  refine Filter.Germ.coe_eq.mpr (Eventually.of_forall fun m ↦ ?_)
  dsimp only
  have hmul : (H m).index * Nat.card (H m) = Nat.card (G m) := Subgroup.index_mul_card (H m)
  have htop : Nat.card (⊤ : Subgroup (G m)) = Nat.card (G m) :=
    Nat.card_congr (Equiv.Set.univ (G m))
  have hG_pos : 0 < Nat.card (G m) := Nat.card_pos
  have hidx_pos : 0 < (H m).index := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hmul; omega
  rw [htop, div_eq_div_iff (Nat.cast_pos.mpr hidx_pos).ne' (Nat.cast_pos.mpr hG_pos).ne',
    one_mul, mul_comm]
  exact_mod_cast hmul.symm

/-- For finite subgroups `G m ≤ GL (Fin n) (K m)`, the inverse hyperreal scalar index
`(1 : ℝ*) / ([G m : Φ m])^*` equals the pseudofinite proportion of `scalarSubgroup (G m)` inside
`G m` (`arXiv:2305.00722`, Section 6, line 577). -/
theorem inv_scalarSubgroup_index_eq_pseudoProp {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    (G : ∀ m, Subgroup (GL (Fin n) (K m))) [∀ m, Finite (G m)] :
    (1 : Hyperreal) /
        Hyperreal.ofSeq (fun m ↦ (((scalarSubgroup (G m)).subgroupOf (G m)).index : ℝ)) =
      pseudoProp (fun m ↦ G m) (fun m ↦ (scalarSubgroup (G m)).subgroupOf (G m)) :=
  inv_index_eq_pseudoProp (fun m ↦ G m) (fun m ↦ (scalarSubgroup (G m)).subgroupOf (G m))

/-- For finite groups `G m` and subgroups `H m ≤ L m` (`NonstandardFilter`-eventually), the inverse
hyperreal relative index `(1 : ℝ*) / ([L m : H m])^*` equals `pseudoCard H / pseudoCard L`
(`arXiv:2305.00722`, Section 6, line 577). -/
theorem inv_relIndex_eq_pseudoCard_div {G : ℕ → Type*} [∀ m, Group (G m)] [∀ m, Finite (G m)]
    (H L : ∀ m, Subgroup (G m)) (hHL : ∀ᶠ m in NonstandardFilter, H m ≤ L m) :
    (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ ((H m).relIndex (L m) : ℝ)) =
      pseudoCard H / pseudoCard L := by
  rw [pseudoCard_def, pseudoCard_def]
  change Hyperreal.ofSeq (fun m ↦ (1 : ℝ) / ((H m).relIndex (L m) : ℝ)) =
    Hyperreal.ofSeq (fun m ↦ (Nat.card (H m) : ℝ) / (Nat.card (L m) : ℝ))
  refine Filter.Germ.coe_eq.mpr (hHL.mono fun m hm ↦ ?_)
  dsimp only
  have hmul : (H m).relIndex (L m) * Nat.card (H m) = Nat.card (L m) := by
    simpa [inf_of_le_left hm] using Subgroup.relIndex_mul_card (H m) (L m)
  have hL_pos : 0 < Nat.card (L m) := Nat.card_pos
  have hidx_pos : 0 < (H m).relIndex (L m) := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hmul; omega
  rw [div_eq_div_iff (Nat.cast_pos.mpr hidx_pos).ne' (Nat.cast_pos.mpr hL_pos).ne',
    one_mul, mul_comm]
  exact_mod_cast hmul.symm

/-- A hyperreal `x : ℝ*` is *limited* (in Jordan's terminology, `arXiv:2305.00722`, Section 6,
line 572) if `|x|` is bounded above by some standard natural number `B : ℕ`. -/
def IsLimitedHyperreal (x : Hyperreal) : Prop :=
  ∃ B : ℕ, |x| ≤ (B : Hyperreal)

/-- Definitional unfolding of `IsLimitedHyperreal`. -/
theorem isLimitedHyperreal_def (x : Hyperreal) :
    IsLimitedHyperreal x = ∃ B : ℕ, |x| ≤ (B : Hyperreal) := by
  rfl

/-- A hyperreal `x : ℝ*` is *unlimited* (in Jordan's terminology, `arXiv:2305.00722`, Section 6,
line 572) if it is not limited. -/
def IsUnlimitedHyperreal (x : Hyperreal) : Prop :=
  ¬ IsLimitedHyperreal x

/-- Definitional unfolding of `IsUnlimitedHyperreal`. -/
theorem isUnlimitedHyperreal_def (x : Hyperreal) :
    IsUnlimitedHyperreal x = ¬ IsLimitedHyperreal x := by
  rfl

/-- `IsLimitedHyperreal x` holds if and only if `0 ≤ ArchimedeanClass.mk x`. -/
theorem isLimitedHyperreal_iff_zero_le_mk {x : Hyperreal} :
    IsLimitedHyperreal x ↔ 0 ≤ ArchimedeanClass.mk x := by
  change (∃ B : ℕ, |x| ≤ (B : Hyperreal)) ↔ ArchimedeanClass.mk (1 : Hyperreal) ≤
    ArchimedeanClass.mk x
  rw [ArchimedeanClass.mk_le_mk]
  simp [nsmul_eq_mul]

/-- `IsUnlimitedHyperreal x` holds if and only if `ArchimedeanClass.mk x < 0`. -/
theorem isUnlimitedHyperreal_iff_mk_lt_zero {x : Hyperreal} :
    IsUnlimitedHyperreal x ↔ ArchimedeanClass.mk x < 0 := by
  rw [isUnlimitedHyperreal_def, isLimitedHyperreal_iff_zero_le_mk, not_le]

/-- A positive hyperreal sequence of natural numbers tending to `∞` along `NonstandardFilter`
defines a positive unlimited hyperreal. -/
theorem pos_and_unlimited_of_tendsto_nat {g_seq : ℕ → ℕ}
    (hg_inf : ∀ B : ℕ, ∀ᶠ m in NonstandardFilter, B < g_seq m) :
    0 < Hyperreal.ofSeq (fun m ↦ (g_seq m : ℝ)) ∧
      IsUnlimitedHyperreal (Hyperreal.ofSeq (fun m ↦ (g_seq m : ℝ))) := by
  have hpos : 0 < Hyperreal.ofSeq (fun m ↦ (g_seq m : ℝ)) := by
    change Hyperreal.ofSeq (fun _ ↦ (0 : ℝ)) < Hyperreal.ofSeq (fun m ↦ (g_seq m : ℝ))
    exact Hyperreal.ofSeq_lt_ofSeq.mpr ((hg_inf 0).mono fun _ hm ↦ Nat.cast_pos.mpr hm)
  refine ⟨hpos, fun ⟨B, hB⟩ ↦ ?_⟩
  rw [abs_of_pos hpos] at hB
  change Hyperreal.ofSeq (fun m ↦ (g_seq m : ℝ)) ≤ Hyperreal.ofSeq (fun _ ↦ (B : ℝ)) at hB
  obtain ⟨m, hmle, hmlt⟩ := ((Hyperreal.ofSeq_le_ofSeq.mp hB).and (hg_inf B)).exists
  exact (Nat.cast_lt.mpr hmlt).not_ge hmle

/-- Any sequence of natural numbers `NonstandardFilter`-eventually bounded by `B : ℕ` is
`NonstandardFilter`-eventually constant. -/
theorem eventually_eq_const_of_eventually_le_nat {q_seq : ℕ → ℕ} :
    ∀ B : ℕ, (∀ᶠ m in NonstandardFilter, q_seq m ≤ B) →
      ∃ b : ℕ, ∀ᶠ m in NonstandardFilter, q_seq m = b
  | 0, h0 => ⟨0, h0.mono fun _ hm ↦ Nat.eq_zero_of_le_zero hm⟩
  | B + 1, hB => by
    have hor : ∀ᶠ m in NonstandardFilter, q_seq m ≤ B ∨ q_seq m = B + 1 :=
      hB.mono fun _ hm ↦ Nat.le_succ_iff.mp hm
    rcases (Filter.hyperfilter ℕ).eventually_or.mp hor with hle | heq
    · exact eventually_eq_const_of_eventually_le_nat B hle
    · exact ⟨B + 1, heq⟩

/-- Any limited hyperreal sequence of natural numbers is `NonstandardFilter`-eventually equal to a
standard natural number `b : ℕ`. -/
theorem exists_nat_eq_of_isLimitedHyperreal_nat {q_seq : ℕ → ℕ}
    (hlim : IsLimitedHyperreal (Hyperreal.ofSeq (fun m ↦ (q_seq m : ℝ)))) :
    ∃ b : ℕ, ∀ᶠ m in NonstandardFilter, q_seq m = b := by
  obtain ⟨B, hB⟩ := hlim
  have hnonneg :
      Hyperreal.ofSeq (fun _ ↦ (0 : ℝ)) ≤ Hyperreal.ofSeq (fun m ↦ (q_seq m : ℝ)) :=
    Hyperreal.ofSeq_le_ofSeq.mpr (Eventually.of_forall fun m ↦ Nat.cast_nonneg (q_seq m))
  rw [abs_of_nonneg hnonneg] at hB
  change Hyperreal.ofSeq (fun m ↦ (q_seq m : ℝ)) ≤ Hyperreal.ofSeq (fun _ ↦ (B : ℝ)) at hB
  exact eventually_eq_const_of_eventually_le_nat B
    ((Hyperreal.ofSeq_le_ofSeq.mp hB).mono fun _ hm ↦ Nat.cast_le.mp hm)

/-- Any unlimited hyperreal sequence of natural numbers tends to `∞` along `NonstandardFilter`. -/
theorem tendsto_nat_of_isUnlimitedHyperreal {q_seq : ℕ → ℕ}
    (hunlim : IsUnlimitedHyperreal (Hyperreal.ofSeq (fun m ↦ (q_seq m : ℝ)))) :
    ∀ B : ℕ, ∀ᶠ m in NonstandardFilter, B < q_seq m := by
  intro B
  by_contra hnot
  rw [← Ultrafilter.eventually_not] at hnot
  apply hunlim
  refine ⟨B, ?_⟩
  have hnonneg :
      Hyperreal.ofSeq (fun _ ↦ (0 : ℝ)) ≤ Hyperreal.ofSeq (fun m ↦ (q_seq m : ℝ)) :=
    Hyperreal.ofSeq_le_ofSeq.mpr (Eventually.of_forall fun m ↦ Nat.cast_nonneg (q_seq m))
  rw [abs_of_nonneg hnonneg]
  change Hyperreal.ofSeq (fun m ↦ (q_seq m : ℝ)) ≤ Hyperreal.ofSeq (fun _ ↦ (B : ℝ))
  exact Hyperreal.ofSeq_le_ofSeq.mpr (hnot.mono fun _ hm ↦ Nat.cast_le.mpr (not_lt.mp hm))

end PseudofiniteAndLimited

/-! ### 3. Nonstandard Fans and Standard-Part Cancellation (`lines 577–588`) -/

section NonstandardFans

/-- The scalar subgroup `scalarSubgroup G` is contained in `G`. -/
theorem scalarSubgroup_le_self {n : ℕ} {K : Type*} [Field K] (G : Subgroup (GL (Fin n) K)) :
    scalarSubgroup G ≤ G :=
  inf_le_right

/-- Elements of `scalarSubgroup G` commute with every element of `GL (Fin n) K`. -/
theorem scalarSubgroup_commute_gl {n : ℕ} {K : Type*} [Field K]
    {G : Subgroup (GL (Fin n) K)} {z : GL (Fin n) K} (hz : z ∈ scalarSubgroup G)
    (g : GL (Fin n) K) :
    z * g = g * z :=
  (Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hz) g).symm

/-- The normalizer of `F ∩ G` inside `G` for subgroups `G, F ≤ GL (Fin n) K`. -/
abbrev relativeNormalizer {n : ℕ} {K : Type*} [Field K]
    (G F : Subgroup (GL (Fin n) K)) : Subgroup G :=
  Subgroup.normalizer (((F.subgroupOf G : Subgroup G) : Set G))

/-- When `F ≤ G`, `relativeNormalizer G F` identifies with `(G ⊓ N(F)).subgroupOf G`. -/
theorem relativeNormalizer_eq_subgroupOf {n : ℕ} {K : Type*} [Field K]
    {G F : Subgroup (GL (Fin n) K)} (hFG : F ≤ G) :
    relativeNormalizer G F =
      (G ⊓ Subgroup.normalizer (F : Set (GL (Fin n) K))).subgroupOf G := by
  ext ⟨g, hg⟩
  simp only [relativeNormalizer, Subgroup.mem_normalizer_iff, Subgroup.mem_subgroupOf,
    Subgroup.mem_inf, hg, true_and]
  refine ⟨fun h x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, fun h ⟨x, hxG⟩ ↦ ?_⟩
  · have hxG : x ∈ G := hFG hx
    exact (h ⟨x, hxG⟩).mp hx
  · have hgxG : g * x * g⁻¹ ∈ G := hFG hx
    have hxG : x ∈ G := by
      have h1 := G.mul_mem (G.mul_mem (G.inv_mem hg) hgxG) hg
      simpa [mul_assoc] using h1
    exact (h ⟨x, hxG⟩).mpr hx
  · exact h x

/-- A subgroup `F ≤ GL (Fin n) (UltraproductField K)` is a *nonstandard fan* relative to `G`
(`arXiv:2305.00722`, Section 6, line 577) if:
1. `F` is an internal subgroup contained in `InternalSubgroup G`;
2. `F` is simultaneously diagonalizable in `GL (Fin n) (UltraproductField K)` via some conjugating
   matrix `P` and eigenvalue assignment `d`;
3. for every pair `(i, j) : Fin n × Fin n`, the set of eigenvalue ratios
   `{d f i / d f j | f ∈ F}` is either a subsingleton or infinite. -/
def IsNonstandardFan {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    (G : ∀ m, Subgroup (GL (Fin n) (K m)))
    (F : Subgroup (GL (Fin n) (UltraproductField K))) : Prop :=
  (∃ H : ∀ m, Subgroup (GL (Fin n) (K m)),
    F = InternalSubgroup H ∧ ∀ᶠ m in NonstandardFilter, H m ≤ G m) ∧
  ∃ (P : GL (Fin n) (UltraproductField K))
    (d : GL (Fin n) (UltraproductField K) → Fin n → UltraproductField K),
    (∀ f ∈ F, ((↑(P⁻¹ * f * P) : Matrix (Fin n) (Fin n) (UltraproductField K)) =
      Matrix.diagonal (d f))) ∧
    ∀ p : Fin n × Fin n,
      ({x : UltraproductField K | ∃ f ∈ F, d f p.1 / d f p.2 = x}).Subsingleton ∨
      ({x : UltraproductField K | ∃ f ∈ F, d f p.1 / d f p.2 = x}).Infinite

/-- Definitional unfolding of `IsNonstandardFan`. -/
theorem isNonstandardFan_def {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    (G : ∀ m, Subgroup (GL (Fin n) (K m)))
    (F : Subgroup (GL (Fin n) (UltraproductField K))) :
    IsNonstandardFan G F =
      ((∃ H : ∀ m, Subgroup (GL (Fin n) (K m)),
        F = InternalSubgroup H ∧ ∀ᶠ m in NonstandardFilter, H m ≤ G m) ∧
      ∃ (P : GL (Fin n) (UltraproductField K))
        (d : GL (Fin n) (UltraproductField K) → Fin n → UltraproductField K),
        (∀ f ∈ F, ((↑(P⁻¹ * f * P) : Matrix (Fin n) (Fin n) (UltraproductField K)) =
          Matrix.diagonal (d f))) ∧
        ∀ p : Fin n × Fin n,
          ({x : UltraproductField K | ∃ f ∈ F, d f p.1 / d f p.2 = x}).Subsingleton ∨
          ({x : UltraproductField K | ∃ f ∈ F, d f p.1 / d f p.2 = x}).Infinite) := by
  rfl

/-- Every element of a nonstandard fan is diagonalizable in `Matrix (Fin n) (Fin n)
(UltraproductField K)`. -/
theorem IsNonstandardFan.isDiagonalizable {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    {G : ∀ m, Subgroup (GL (Fin n) (K m))}
    {F : Subgroup (GL (Fin n) (UltraproductField K))}
    (hF : IsNonstandardFan G F) {f : GL (Fin n) (UltraproductField K)} (hf : f ∈ F) :
    (f : Matrix (Fin n) (Fin n) (UltraproductField K)).IsDiagonalizable := by
  rw [isNonstandardFan_def] at hF
  obtain ⟨_, P, d, hdiag, _⟩ := hF
  rw [Matrix.isDiagonalizable_iff]
  exact ⟨P, d f, hdiag f hf⟩

/-- Every nonstandard fan is commutative. -/
theorem IsNonstandardFan.mul_comm {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    {G : ∀ m, Subgroup (GL (Fin n) (K m))}
    {F : Subgroup (GL (Fin n) (UltraproductField K))}
    (hF : IsNonstandardFan G F) {f₁ f₂ : GL (Fin n) (UltraproductField K)}
    (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F) :
    f₁ * f₂ = f₂ * f₁ := by
  rw [isNonstandardFan_def] at hF
  obtain ⟨_, P, d, hdiag, _⟩ := hF
  have h12 : P⁻¹ * (f₁ * f₂) * P = P⁻¹ * (f₂ * f₁) * P := by
    ext : 1
    have hmul : ∀ a b : GL (Fin n) (UltraproductField K),
        (↑(P⁻¹ * (a * b) * P) : Matrix (Fin n) (Fin n) (UltraproductField K)) =
          (↑(P⁻¹ * a * P) : Matrix (Fin n) (Fin n) (UltraproductField K)) *
            (↑(P⁻¹ * b * P) : Matrix (Fin n) (Fin n) (UltraproductField K)) := by
      intro a b; simp [Matrix.mul_assoc]
    rw [hmul, hmul, hdiag f₁ hf₁, hdiag f₂ hf₂, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact _root_.mul_comm (d f₁ i) (d f₂ i)
  exact mul_left_cancel (a := P⁻¹) (mul_right_cancel (b := P) h12)

/-- The internal subgroup of scalar matrices `Φ̂` is a nonstandard fan in `InternalSubgroup G`. -/
theorem isNonstandardFan_scalarSubgroup {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    (G : ∀ m, Subgroup (GL (Fin n) (K m))) :
    IsNonstandardFan G (InternalSubgroup fun m ↦ scalarSubgroup (G m)) := by
  rw [isNonstandardFan_def]
  refine ⟨⟨fun m ↦ scalarSubgroup (G m), rfl,
    Eventually.of_forall fun m ↦ scalarSubgroup_le_self (G m)⟩,
    1, fun f i ↦ (f : Matrix (Fin n) (Fin n) (UltraproductField K)) i i, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_internalSubgroup_iff.mp hf
    classical
    let c_seq : ∀ m, K m := fun m ↦
      if hm : ∃ c : (K m)ˣ, Matrix.GeneralLinearGroup.scalar (Fin n) c = g m then
        (hm.choose : K m)
      else 0
    have hc_eq : ∀ᶠ m in NonstandardFilter,
        (g m : Matrix (Fin n) (Fin n) (K m)) = Matrix.scalar (Fin n) (c_seq m) := by
      filter_upwards [hg] with m hm
      have hm1 : ∃ c : (K m)ˣ, Matrix.GeneralLinearGroup.scalar (Fin n) c = g m := hm.1
      simp only [c_seq, dite_eq_left hm1]
      exact (congrArg Units.val hm1.choose_spec).symm
    ext i j
    simp only [inv_one, one_mul, mul_one, glUltraproductEquiv_symm_coe_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ← Filter.Product.coe_zero, Filter.Product.coe_eq]
      filter_upwards [hc_eq] with m hm
      simp [hm, Matrix.scalar_apply, hij]
  · intro p
    left
    have h1 : ∀ f ∈ InternalSubgroup (fun m ↦ scalarSubgroup (G m)),
        (f : Matrix (Fin n) (Fin n) (UltraproductField K)) p.1 p.1 /
          (f : Matrix (Fin n) (Fin n) (UltraproductField K)) p.2 p.2 = 1 := by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := mem_internalSubgroup_iff.mp hf
      rw [glUltraproductEquiv_symm_coe_apply, glUltraproductEquiv_symm_coe_apply,
        ← Filter.Product.coe_div, ← Filter.Product.coe_one, Filter.Product.coe_eq]
      filter_upwards [hg] with m ⟨⟨c, hc⟩, _⟩
      have hc' : (g m : Matrix (Fin n) (Fin n) (K m)) = Matrix.scalar (Fin n) (c : K m) := by
        rw [← hc]; rfl
      simp [hc', Matrix.scalar_apply]
    rintro _ ⟨fx, hfx, rfl⟩ _ ⟨fy, hfy, rfl⟩
    rw [h1 fx hfx, h1 fy hfy]

private lemma inv_unlimited_mk_pos {x : Hyperreal} (hx0 : 0 < x) (hx : IsUnlimitedHyperreal x) :
    0 < ArchimedeanClass.mk ((1 : Hyperreal) / x) := by
  have hmk : ArchimedeanClass.mk x < 0 := isUnlimitedHyperreal_iff_mk_lt_zero.mp hx
  have hadd : ArchimedeanClass.mk x + ArchimedeanClass.mk x⁻¹ = 0 := by
    rw [← ArchimedeanClass.mk_mul, mul_inv_cancel₀ hx0.ne', ArchimedeanClass.mk_one]
  rw [one_div]
  by_contra hle
  rw [not_lt] at hle
  have h0 := add_le_add_left hle (ArchimedeanClass.mk x)
  rw [add_comm, hadd, zero_add] at h0
  exact hmk.not_ge h0

private lemma inv_limited_mk_nonneg {x : Hyperreal} (hx1 : 1 ≤ x) (hx : IsLimitedHyperreal x) :
    0 ≤ ArchimedeanClass.mk ((1 : Hyperreal) / x) := by
  have hmk_nonneg : 0 ≤ ArchimedeanClass.mk x := isLimitedHyperreal_iff_zero_le_mk.mp hx
  have hmk_le : ArchimedeanClass.mk x ≤ 0 := by
    rw [← ArchimedeanClass.mk_one, ArchimedeanClass.mk_le_mk]
    refine ⟨1, ?_⟩
    rw [one_nsmul, abs_one, abs_of_pos (zero_lt_one.trans_le hx1)]
    exact hx1
  rw [one_div, ArchimedeanClass.mk_inv, le_antisymm hmk_le hmk_nonneg, neg_zero]

private lemma stdPart_sum_of_mk_nonneg {ι : Type*} (s : Finset ι) (f : ι → Hyperreal)
    (hf : ∀ i ∈ s, 0 ≤ ArchimedeanClass.mk (f i)) :
    0 ≤ ArchimedeanClass.mk (∑ i ∈ s, f i) ∧
      ArchimedeanClass.stdPart (∑ i ∈ s, f i) = ∑ i ∈ s, ArchimedeanClass.stdPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_mk : 0 ≤ ArchimedeanClass.mk (f a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_mk, hs_std⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨(le_min ha_mk hs_mk).trans (ArchimedeanClass.min_le_mk_add (f a) (∑ i ∈ s, f i)),
      by rw [ArchimedeanClass.stdPart_add ha_mk hs_mk, hs_std]⟩

/-- Taking standard parts of `1 / g = r'' + ∑ i, 1 / q_i` when `g` is positive unlimited and
`1 ≤ q_i` kills `r'' + ∑_{q_i limited} 1 / stdPart(q_i) = 0` (`arXiv:2305.00722`, Section 6,
lines 578–580). -/
theorem stdPart_eq_zero_of_inv_eq_add_sum_inv {k : ℕ} {g : Hyperreal} (hg0 : 0 < g)
    (hginf : IsUnlimitedHyperreal g) {q : Fin k → Hyperreal} (hq1 : ∀ i, 1 ≤ q i) {r'' : ℝ}
    (heq : (1 : Hyperreal) / g = (r'' : Hyperreal) + ∑ i : Fin k, (1 : Hyperreal) / q i) :
    ∃ sLim : Finset (Fin k),
      (∀ i, i ∈ sLim ↔ IsLimitedHyperreal (q i)) ∧
      r'' + ∑ i ∈ sLim, (1 : ℝ) / ArchimedeanClass.stdPart (q i) = 0 := by
  classical
  let sLim : Finset (Fin k) := Finset.univ.filter (fun i ↦ IsLimitedHyperreal (q i))
  let sUnlim : Finset (Fin k) := Finset.univ.filter (fun i ↦ ¬ IsLimitedHyperreal (q i))
  refine ⟨sLim, fun i ↦ by simp [sLim], ?_⟩
  have hsplit : ∑ i : Fin k, (1 : Hyperreal) / q i =
      (∑ i ∈ sLim, (1 : Hyperreal) / q i) + (∑ i ∈ sUnlim, (1 : Hyperreal) / q i) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ IsLimitedHyperreal (q i)) (fun i ↦ (1 : Hyperreal) / q i)).symm
  have hunlim_mk : ∀ i ∈ sUnlim, 0 < ArchimedeanClass.mk ((1 : Hyperreal) / q i) := fun i hi ↦
    inv_unlimited_mk_pos (zero_lt_one.trans_le (hq1 i)) (Finset.mem_filter.mp hi).2
  obtain ⟨hsumLim_mk, hsumLim_std⟩ := stdPart_sum_of_mk_nonneg sLim (fun i ↦ (1 : Hyperreal) / q i)
    fun i hi ↦ inv_limited_mk_nonneg (hq1 i) (Finset.mem_filter.mp hi).2
  obtain ⟨hsumUnlim_mk, hsumUnlim_std⟩ := stdPart_sum_of_mk_nonneg sUnlim
    (fun i ↦ (1 : Hyperreal) / q i) fun i hi ↦ (hunlim_mk i hi).le
  have hsumUnlim_std0 : ArchimedeanClass.stdPart (∑ i ∈ sUnlim, (1 : Hyperreal) / q i) = 0 := by
    rw [hsumUnlim_std]
    exact Finset.sum_eq_zero fun i hi ↦ ArchimedeanClass.stdPart_eq_zero.mpr (hunlim_mk i hi).ne'
  have hr_mk : 0 ≤ ArchimedeanClass.mk (r'' : Hyperreal) :=
    Hyperreal.archimedeanClassMk_coe_nonneg r''
  have hfin_mk : 0 ≤ ArchimedeanClass.mk ((r'' : Hyperreal) + ∑ i ∈ sLim, (1 : Hyperreal) / q i) :=
    (le_min hr_mk hsumLim_mk).trans (ArchimedeanClass.min_le_mk_add _ _)
  have hstd_eq := congrArg ArchimedeanClass.stdPart heq
  rw [ArchimedeanClass.stdPart_eq_zero.mpr (inv_unlimited_mk_pos hg0 hginf).ne',
    hsplit, ← add_assoc, ArchimedeanClass.stdPart_add hfin_mk hsumUnlim_mk,
    ArchimedeanClass.stdPart_add hr_mk hsumLim_mk, Hyperreal.stdPart_coe,
    hsumLim_std, hsumUnlim_std0, add_zero] at hstd_eq
  refine Eq.trans ?_ hstd_eq.symm
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_div (q i), ArchimedeanClass.stdPart_inv]
  exact one_div _

/-- **Standard-part subsum cancellation (`arXiv:2305.00722`, Section 6, lines 578–580)**:
when `g` is positive unlimited and each `q_i = Hyperreal.ofSeq (m ↦ (q_seq i m : ℝ))` is a
nonstandard positive integer satisfying `1 / g = r'' + ∑ i, 1 / q_i`, subtracting standard parts
eliminates `r''` and every limited `q_i`, leaving `1 / g = ∑ i ∈ sUnlim, 1 / q_i`. -/
theorem stdPart_subsum_cancellation {k : ℕ} {g : Hyperreal} (hg0 : 0 < g)
    (hginf : IsUnlimitedHyperreal g) {q_seq : Fin k → ℕ → ℕ}
    (hq_pos : ∀ i, ∀ᶠ m in NonstandardFilter, 0 < q_seq i m) {r'' : ℝ}
    (heq : (1 : Hyperreal) / g =
      (r'' : Hyperreal) +
        ∑ i : Fin k, (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (q_seq i m : ℝ))) :
    ∃ sUnlim : Finset (Fin k),
      (∀ i, i ∈ sUnlim ↔
        IsUnlimitedHyperreal (Hyperreal.ofSeq (fun m ↦ (q_seq i m : ℝ)))) ∧
      (1 : Hyperreal) / g =
        ∑ i ∈ sUnlim, (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (q_seq i m : ℝ)) := by
  classical
  let q : Fin k → Hyperreal := fun i ↦ Hyperreal.ofSeq (fun m ↦ (q_seq i m : ℝ))
  have hq1 : ∀ i, 1 ≤ q i := by
    intro i
    change Hyperreal.ofSeq (fun _ ↦ (1 : ℝ)) ≤ Hyperreal.ofSeq (fun m ↦ (q_seq i m : ℝ))
    exact Hyperreal.ofSeq_le_ofSeq.mpr ((hq_pos i).mono fun _ hm ↦ Nat.one_le_cast.mpr hm)
  obtain ⟨sLim, hsLim, hstd0⟩ := stdPart_eq_zero_of_inv_eq_add_sum_inv hg0 hginf hq1 heq
  let sUnlim : Finset (Fin k) := Finset.univ.filter (fun i ↦ ¬ IsLimitedHyperreal (q i))
  refine ⟨sUnlim, fun i ↦ by simp [sUnlim, isUnlimitedHyperreal_def, q], ?_⟩
  have hlim_eq_std : ∀ i ∈ sLim, q i = (ArchimedeanClass.stdPart (q i) : Hyperreal) := by
    intro i hi
    obtain ⟨b, hb⟩ := exists_nat_eq_of_isLimitedHyperreal_nat ((hsLim i).mp hi)
    have hqi : q i = (b : Hyperreal) :=
      Filter.Germ.coe_eq.mpr (hb.mono fun m hm ↦ by simp [hm])
    rw [hqi, ArchimedeanClass.stdPart_natCast]; rfl
  have hlim_sum_zero : (r'' : Hyperreal) + ∑ i ∈ sLim, (1 : Hyperreal) / q i = 0 := by
    have hcoe :
        Hyperreal.coeRingHom (r'' + ∑ i ∈ sLim, (1 : ℝ) / ArchimedeanClass.stdPart (q i)) = 0 := by
      rw [hstd0, map_zero]
    rw [map_add, map_sum] at hcoe
    refine Eq.trans ?_ hcoe
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    conv_lhs => rw [hlim_eq_std i hi]
    rw [map_div₀, map_one]; rfl
  have hsLim_eq : sLim = Finset.univ.filter (fun i ↦ IsLimitedHyperreal (q i)) := by
    ext i; simp [hsLim i]
  have hsplit : ∑ i : Fin k, (1 : Hyperreal) / q i =
      (∑ i ∈ sLim, (1 : Hyperreal) / q i) + (∑ i ∈ sUnlim, (1 : Hyperreal) / q i) := by
    rw [hsLim_eq]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ IsLimitedHyperreal (q i)) (fun i ↦ (1 : Hyperreal) / q i)).symm
  rw [heq, hsplit, ← add_assoc, hlim_sum_zero, zero_add]

/-- **Divisibility cancellation (`arXiv:2305.00722`, Section 6, line 581)**:
if `g_seq : ℕ → ℕ` tends to `∞` along `NonstandardFilter` and `q_seq : Fin k → ℕ → ℕ` satisfies
`0 < q_seq i m ∧ q_seq i m ∣ g_seq m` `NonstandardFilter`-eventually for each `i`, and
`1 / g = ∑ i, 1 / q_i` in `ℝ*`, then `q_seq i m = g_seq m` `NonstandardFilter`-eventually for
some `i : Fin k`. -/
theorem unlimited_divisor_eq_of_inv_eq_sum_inv {k : ℕ} {g_seq : ℕ → ℕ}
    (hg_inf : ∀ B : ℕ, ∀ᶠ m in NonstandardFilter, B < g_seq m)
    {q_seq : Fin k → ℕ → ℕ}
    (hq_dvd : ∀ i, ∀ᶠ m in NonstandardFilter, 0 < q_seq i m ∧ q_seq i m ∣ g_seq m)
    (heq : (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (g_seq m : ℝ)) =
      ∑ i : Fin k, (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (q_seq i m : ℝ))) :
    ∃ i : Fin k, ∀ᶠ m in NonstandardFilter, q_seq i m = g_seq m := by
  by_contra hno
  push Not at hno
  have heq_ev : ∀ᶠ m in NonstandardFilter,
      (1 : ℝ) / (g_seq m : ℝ) = ∑ i : Fin k, (1 : ℝ) / (q_seq i m : ℝ) := by
    have hsum :
        Hyperreal.ofSeq (fun m ↦ ∑ i : Fin k, (1 : ℝ) / (q_seq i m : ℝ)) =
          ∑ i : Fin k, (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (q_seq i m : ℝ)) := by
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ← ih]
        change Hyperreal.ofSeq (fun m ↦ ∑ i ∈ insert a s, (1 : ℝ) / (q_seq i m : ℝ)) =
          Hyperreal.ofSeq (fun m ↦
            (1 : ℝ) / (q_seq a m : ℝ) + ∑ i ∈ s, (1 : ℝ) / (q_seq i m : ℝ))
        congr 1; ext m; exact Finset.sum_insert ha
    have hlhs :
        Hyperreal.ofSeq (fun m ↦ (1 : ℝ) / (g_seq m : ℝ)) =
          (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (g_seq m : ℝ)) := rfl
    exact Filter.Germ.coe_eq.mp (hlhs.trans (heq.trans hsum.symm))
  have hall : ∀ᶠ m in NonstandardFilter,
      0 < g_seq m ∧
      ((1 : ℝ) / (g_seq m : ℝ) = ∑ i : Fin k, (1 : ℝ) / (q_seq i m : ℝ)) ∧
      ∀ i : Fin k, 0 < q_seq i m ∧ q_seq i m ∣ g_seq m ∧ q_seq i m ≠ g_seq m := by
    filter_upwards [hg_inf 0, heq_ev, Filter.eventually_all.mpr hq_dvd,
      Filter.eventually_all.mpr hno] with m hg0 hsum hdvd hneq
    exact ⟨hg0, hsum, fun i ↦ ⟨(hdvd i).1, (hdvd i).2, hneq i⟩⟩
  obtain ⟨m, hg0, hsum, hi⟩ := hall.exists
  have hg_real : (0 : ℝ) < (g_seq m : ℝ) := Nat.cast_pos.mpr hg0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact (one_div_pos.mpr hg_real).ne' hsum
  · let i₀ : Fin k := ⟨0, hk⟩
    have hlt_i₀ : q_seq i₀ m < g_seq m :=
      lt_of_le_of_ne (Nat.le_of_dvd hg0 (hi i₀).2.1) (hi i₀).2.2
    obtain ⟨d, hd⟩ := (hi i₀).2.1
    have hd2 : 2 ≤ d := by
      rcases d with _ | _ | d
      · simp [hd] at hg0
      · simp [hd] at hlt_i₀
      · omega
    have h2q_le : 2 * (q_seq i₀ m : ℝ) ≤ (g_seq m : ℝ) := by
      have hnat : 2 * q_seq i₀ m ≤ g_seq m := by
        rw [hd, _root_.mul_comm]; exact Nat.mul_le_mul_left (q_seq i₀ m) hd2
      exact_mod_cast hnat
    have hterm_i₀ : (2 : ℝ) / (g_seq m : ℝ) ≤ (1 : ℝ) / (q_seq i₀ m : ℝ) := by
      rw [div_le_div_iff₀ hg_real (Nat.cast_pos.mpr (hi i₀).1)]; linarith
    have hsum_ge : (2 : ℝ) / (g_seq m : ℝ) ≤ ∑ i : Fin k, (1 : ℝ) / (q_seq i m : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hnonneg_rest :
          0 ≤ ∑ i ∈ Finset.univ.erase i₀, (1 : ℝ) / (q_seq i m : ℝ) :=
        Finset.sum_nonneg fun i _ ↦
          one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (q_seq i m))
      linarith
    rw [← hsum, div_le_div_iff_of_pos_right hg_real] at hsum_ge
    linarith

/-- **Normality and limited index of a maximal nonstandard fan (`arXiv:2305.00722`, Section 6,
lines 577–588)**:
Given a sequence of finite subgroups `G m ≤ GL (Fin n) (K m)` whose scalar subgroup `Φ_m` has
unbounded index `g_m = [G_m : Φ_m] → ∞`, together with the nonstandard class-equation data
`1 / g = r'' + ∑_{i < k} 1 / q_i` where `q_{i,m} = [N_{G_m}(F_{i,m}) : Φ_m]` divides `g_m` and
`[N_{G_m}(F_{i,m}) : F_{i,m}] ≤ B₀`, there exists `i₀ : Fin k` such that `NonstandardFilter`-a.e.
`[G m : F_{i₀,m}] ≤ B₀`, and its internal ultraproduct `F̂_{i₀}` is normal in
`Ĝ = InternalSubgroup G`. -/
theorem eventually_normal_and_bounded_index_of_nonstandard_class_eq {n : ℕ} {K : ℕ → Type*}
    [∀ m, Field (K m)] (G : ∀ m, Subgroup (GL (Fin n) (K m))) [∀ m, Finite (G m)]
    (hg_inf : ∀ B : ℕ, ∀ᶠ m in NonstandardFilter,
      B < ((scalarSubgroup (G m)).subgroupOf (G m)).index)
    {k B₀ : ℕ} (F_seq : Fin k → ∀ m, Subgroup (GL (Fin n) (K m)))
    (hF_le : ∀ i m, F_seq i m ≤ G m)
    (hF_bound : ∀ i, ∀ᶠ m in NonstandardFilter,
      ((F_seq i m).subgroupOf (G m)).relIndex (relativeNormalizer (G m) (F_seq i m)) ≤ B₀)
    (hF_dvd : ∀ i, ∀ᶠ m in NonstandardFilter,
      0 < ((scalarSubgroup (G m)).subgroupOf (G m)).relIndex
        (relativeNormalizer (G m) (F_seq i m)) ∧
      ((scalarSubgroup (G m)).subgroupOf (G m)).relIndex
        (relativeNormalizer (G m) (F_seq i m)) ∣
          ((scalarSubgroup (G m)).subgroupOf (G m)).index)
    {r'' : ℝ}
    (hclass :
      (1 : Hyperreal) /
        Hyperreal.ofSeq (fun m ↦ (((scalarSubgroup (G m)).subgroupOf (G m)).index : ℝ)) =
      (r'' : Hyperreal) +
        ∑ i : Fin k, (1 : Hyperreal) /
          Hyperreal.ofSeq (fun m ↦
            (((scalarSubgroup (G m)).subgroupOf (G m)).relIndex
              (relativeNormalizer (G m) (F_seq i m)) : ℝ))) :
    ∃ i₀ : Fin k,
      (∀ᶠ m in NonstandardFilter, ((F_seq i₀ m).subgroupOf (G m)).index ≤ B₀) ∧
      (∀ g ∈ InternalSubgroup G, ∀ f ∈ InternalSubgroup (F_seq i₀),
        g * f * g⁻¹ ∈ InternalSubgroup (F_seq i₀)) := by
  classical
  let g_seq : ℕ → ℕ := fun m ↦ ((scalarSubgroup (G m)).subgroupOf (G m)).index
  let q_seq : Fin k → ℕ → ℕ := fun i m ↦
    ((scalarSubgroup (G m)).subgroupOf (G m)).relIndex (relativeNormalizer (G m) (F_seq i m))
  obtain ⟨hg0, hginf⟩ := pos_and_unlimited_of_tendsto_nat hg_inf
  obtain ⟨sUnlim, _, hsubsum⟩ :=
    stdPart_subsum_cancellation hg0 hginf (fun i ↦ (hF_dvd i).mono fun _ h ↦ h.1) hclass
  let e : Fin sUnlim.card ≃ sUnlim := (Fintype.equivFinOfCardEq (Fintype.card_coe sUnlim)).symm
  have hsubsum' :
      (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (g_seq m : ℝ)) =
        ∑ j : Fin sUnlim.card,
          (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (q_seq (e j).1 m : ℝ)) := by
    rw [hsubsum, ← Finset.sum_coe_sort sUnlim
      (fun i ↦ (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (q_seq i m : ℝ)))]
    exact (Equiv.sum_comp e
      (fun i : sUnlim ↦ (1 : Hyperreal) / Hyperreal.ofSeq (fun m ↦ (q_seq i.1 m : ℝ)))).symm
  obtain ⟨j₀, hj₀⟩ := unlimited_divisor_eq_of_inv_eq_sum_inv hg_inf
    (fun j ↦ hF_dvd (e j).1) hsubsum'
  let i₀ : Fin k := (e j₀).1
  have hnorm_ev : ∀ᶠ m in NonstandardFilter,
      ((F_seq i₀ m).subgroupOf (G m)).Normal ∧
      ((F_seq i₀ m).subgroupOf (G m)).index ≤ B₀ := by
    filter_upwards [hj₀, hF_bound i₀] with m hq_eq hbd
    let Φ' : Subgroup (G m) := (scalarSubgroup (G m)).subgroupOf (G m)
    let F' : Subgroup (G m) := (F_seq i₀ m).subgroupOf (G m)
    let N' : Subgroup (G m) := relativeNormalizer (G m) (F_seq i₀ m)
    have hΦ_le_N : Φ' ≤ N' := by
      rintro ⟨z, hzG⟩ hzΦ
      have hzΦ' : z ∈ scalarSubgroup (G m) := hzΦ
      rw [Subgroup.mem_normalizer_iff]
      intro ⟨f, hfG⟩
      change f ∈ F_seq i₀ m ↔ z * f * z⁻¹ ∈ F_seq i₀ m
      rw [scalarSubgroup_commute_gl hzΦ' f, mul_assoc, mul_inv_cancel, mul_one]
    have hrel_mul := Subgroup.relIndex_mul_index hΦ_le_N
    have hq_eq' : Φ'.relIndex N' = Φ'.index := hq_eq
    rw [hq_eq'] at hrel_mul
    have hN_idx : N'.index = 1 :=
      Nat.eq_of_mul_eq_mul_left (@Subgroup.index_pos _ _ Φ' _) (hrel_mul.trans (mul_one _).symm)
    have hF_idx : F'.index ≤ B₀ := by
      have hmul := Subgroup.relIndex_mul_index (Subgroup.le_normalizer : F' ≤ N')
      change F'.relIndex N' * N'.index = F'.index at hmul
      rw [← hmul, hN_idx, mul_one]
      exact hbd
    exact ⟨Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hN_idx), hF_idx⟩
  refine ⟨i₀, hnorm_ev.mono fun _ h ↦ h.2, ?_⟩
  refine internalSubgroup_normal_of_eventually (Eventually.of_forall fun m ↦ hF_le i₀ m) ?_
  filter_upwards [hnorm_ev] with m ⟨hnorm_m, _⟩ g hg f hf
  exact hnorm_m.conj_mem ⟨f, hF_le i₀ m hf⟩ hf ⟨g, hg⟩

/-- Any `NonstandardFilter`-eventual sequence of `M_seq m`-fans `F_seq m ≤ G m` with `M_seq m → ∞`
yields a nonstandard fan `InternalSubgroup F_seq` in `GL (Fin n) (UltraproductField K)`
(`arXiv:2305.00722`, Section 6, line 577). -/
theorem isNonstandardFan_of_eventually_isMFan {n : ℕ} {K : ℕ → Type*} [∀ m, Field (K m)]
    (G : ∀ m, Subgroup (GL (Fin n) (K m)))
    {M_seq : ℕ → ℕ} (hM_inf : ∀ B : ℕ, ∀ᶠ m in NonstandardFilter, B < M_seq m)
    (F_seq : ∀ m, Subgroup (GL (Fin n) (K m)))
    (hF : ∀ᶠ m in NonstandardFilter, F_seq m ≤ G m ∧ IsMFan (M_seq m) (F_seq m)) :
    IsNonstandardFan G (InternalSubgroup F_seq) := by
  classical
  rw [isNonstandardFan_def]
  have hP_ex : ∀ m, ∃ g : GL (Fin n) (K m),
      IsMFan (M_seq m) (F_seq m) →
        (∀ f ∈ conjSubgroup g (F_seq m), ∃ a : Fin n → (K m)ˣ, f = glDiagonal a) ∧
        ∀ i j : Fin n, ratioSet (conjSubgroup g (F_seq m)) i j = {1} ∨
          M_seq m ≤ (ratioSet (conjSubgroup g (F_seq m)) i j).ncard := fun m ↦ by
    by_cases hm : IsMFan (M_seq m) (F_seq m)
    · rw [isMFan_def] at hm
      obtain ⟨_, g, hg⟩ := hm
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨1, fun h ↦ absurd h hm⟩
  choose g_seq hg_seq using hP_ex
  let g_hat : GL (Fin n) (UltraproductField K) :=
    (glUltraproductEquiv n K).symm (g_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))
  let P : GL (Fin n) (UltraproductField K) := g_hat⁻¹
  let d : GL (Fin n) (UltraproductField K) → Fin n → UltraproductField K := fun f i ↦
    ((↑(P⁻¹ * f * P) : Matrix (Fin n) (Fin n) (UltraproductField K)) i i)
  refine ⟨⟨F_seq, rfl, hF.mono fun _ h ↦ h.1⟩, P, d, ?_, ?_⟩
  · intro f hf
    obtain ⟨f_seq, hf_ev, rfl⟩ := mem_internalSubgroup_iff.mp hf
    have hdiag_ev : ∀ᶠ m in NonstandardFilter,
        ∃ a : Fin n → (K m)ˣ, g_seq m * f_seq m * (g_seq m)⁻¹ = glDiagonal a := by
      filter_upwards [hF, hf_ev] with m ⟨_, hMF⟩ hfm
      have hc : g_seq m * f_seq m * (g_seq m)⁻¹ ∈ conjSubgroup (g_seq m) (F_seq m) := by
        rw [mem_conjSubgroup_iff]; simp [mul_assoc, hfm]
      exact (hg_seq m hMF).1 _ hc
    have hmat_eq : (P⁻¹ * (glUltraproductEquiv n K).symm
        (f_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) * P) =
        (glUltraproductEquiv n K).symm
          ((fun m ↦ g_seq m * f_seq m * (g_seq m)⁻¹ : ∀ m, GL (Fin n) (K m)) :
            NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) := by
      dsimp only [P, g_hat]
      rw [inv_inv, ← map_inv, ← map_mul, ← map_mul]
      rfl
    ext i j
    by_cases hij : i = j
    · subst hij; simp [d]
    · rw [Matrix.diagonal_apply_ne _ hij, hmat_eq, glUltraproductEquiv_symm_coe_apply,
        ← Filter.Product.coe_zero, Filter.Product.coe_eq]
      filter_upwards [hdiag_ev] with m ⟨a, ha⟩
      simp [ha, coe_glDiagonal, Matrix.diagonal_apply_ne _ hij]
  · intro p
    have h_or_ev : ∀ᶠ m in NonstandardFilter,
        ratioSet (conjSubgroup (g_seq m) (F_seq m)) p.1 p.2 = {1} ∨
        M_seq m ≤ (ratioSet (conjSubgroup (g_seq m) (F_seq m)) p.1 p.2).ncard := by
      filter_upwards [hF] with m ⟨_, hMF⟩
      exact (hg_seq m hMF).2 p.1 p.2
    rcases (Filter.hyperfilter ℕ).eventually_or.mp h_or_ev with hsing | hlarge
    · left
      have hratio1 : ∀ f ∈ InternalSubgroup F_seq, d f p.1 / d f p.2 = 1 := by
        intro f hf
        obtain ⟨f_seq, hf_ev, rfl⟩ := mem_internalSubgroup_iff.mp hf
        have hmat_eq : (P⁻¹ * (glUltraproductEquiv n K).symm
            (f_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) * P) =
            (glUltraproductEquiv n K).symm
              ((fun m ↦ g_seq m * f_seq m * (g_seq m)⁻¹ : ∀ m, GL (Fin n) (K m)) :
                NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) := by
          dsimp only [P, g_hat]
          rw [inv_inv, ← map_inv, ← map_mul, ← map_mul]
          rfl
        have hdiag_ev : ∀ᶠ m in NonstandardFilter,
            ∃ a : Fin n → (K m)ˣ, g_seq m * f_seq m * (g_seq m)⁻¹ = glDiagonal a ∧
              a p.1 = a p.2 := by
          filter_upwards [hF, hf_ev, hsing] with m ⟨_, hMF⟩ hfm hs1
          have hc : g_seq m * f_seq m * (g_seq m)⁻¹ ∈ conjSubgroup (g_seq m) (F_seq m) := by
            rw [mem_conjSubgroup_iff]; simp [mul_assoc, hfm]
          obtain ⟨a, ha⟩ := (hg_seq m hMF).1 _ hc
          have hmem : a p.1 / a p.2 ∈ ratioSet (conjSubgroup (g_seq m) (F_seq m)) p.1 p.2 :=
            ⟨a, ha ▸ hc, rfl⟩
          rw [hs1, Set.mem_singleton_iff, div_eq_one] at hmem
          exact ⟨a, ha, hmem⟩
        have hd_eq : d ((glUltraproductEquiv n K).symm
            (f_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))) p.1 =
            d ((glUltraproductEquiv n K).symm
              (f_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))) p.2 := by
          simp only [d, hmat_eq, glUltraproductEquiv_symm_coe_apply]
          rw [Filter.Product.coe_eq]
          filter_upwards [hdiag_ev] with m ⟨a, ha, hp12⟩
          simp [ha, coe_glDiagonal, hp12]
        have hd_ne : d ((glUltraproductEquiv n K).symm
            (f_seq : NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))) p.2 ≠ 0 := by
          simp only [d, hmat_eq, glUltraproductEquiv_symm_coe_apply]
          intro h0
          rw [← Filter.Product.coe_zero, Filter.Product.coe_eq] at h0
          obtain ⟨m, ⟨a, ha, _⟩, hm0⟩ := (hdiag_ev.and h0).exists
          simp [ha, coe_glDiagonal] at hm0
        rw [hd_eq, div_self hd_ne]
      rintro _ ⟨fx, hfx, rfl⟩ _ ⟨fy, hfy, rfl⟩
      rw [hratio1 fx hfx, hratio1 fy hfy]
    · right
      intro hfin
      let S : Set (UltraproductField K) :=
        {x : UltraproductField K | ∃ f ∈ InternalSubgroup F_seq, d f p.1 / d f p.2 = x}
      change S.Finite at hfin
      let N : ℕ := S.ncard + 1
      have hN_pos : 0 < N := Nat.succ_pos S.ncard
      have hN_ev : ∀ᶠ m in NonstandardFilter,
          N ≤ (ratioSet (conjSubgroup (g_seq m) (F_seq m)) p.1 p.2).ncard ∧
          IsMFan (M_seq m) (F_seq m) := by
        filter_upwards [hM_inf N, hlarge, hF] with m hM hm_nc ⟨_, hMF⟩
        exact ⟨hM.le.trans hm_nc, hMF⟩
      have hpick : ∀ m, ∃ f_t : Fin N → GL (Fin n) (K m),
          (N ≤ (ratioSet (conjSubgroup (g_seq m) (F_seq m)) p.1 p.2).ncard ∧
            IsMFan (M_seq m) (F_seq m)) →
          ∃ a_t : Fin N → Fin n → (K m)ˣ,
            (∀ t, f_t t ∈ F_seq m ∧ g_seq m * f_t t * (g_seq m)⁻¹ = glDiagonal (a_t t)) ∧
            Function.Injective (fun t ↦ (a_t t p.1 : K m) / (a_t t p.2 : K m)) := by
        intro m
        by_cases hm : N ≤ (ratioSet (conjSubgroup (g_seq m) (F_seq m)) p.1 p.2).ncard ∧
            IsMFan (M_seq m) (F_seq m)
        · let R := ratioSet (conjSubgroup (g_seq m) (F_seq m)) p.1 p.2
          have hR_pos : 0 < R.ncard := lt_of_lt_of_le hN_pos hm.1
          have hR_fin : R.Finite := Set.finite_of_ncard_pos hR_pos
          let _ : Fintype R := hR_fin.fintype
          have hcardR : N ≤ Fintype.card R := by
            rw [← hR_fin.card_toFinset, ← Set.ncard_coe_finset hR_fin.toFinset,
              Set.Finite.coe_toFinset]
            exact hm.1
          let φ : Fin N ↪ R :=
            (Fin.castLEEmb hcardR).trans (Fintype.equivFin R).symm.toEmbedding
          have hmem_t : ∀ t : Fin N, ∃ a : Fin n → (K m)ˣ,
              glDiagonal a ∈ conjSubgroup (g_seq m) (F_seq m) ∧ a p.1 / a p.2 = (φ t).1 :=
            fun t ↦ by simpa [eq_comm] using mem_ratioSet_iff.mp (φ t).2
          choose a_t ha_mem ha_eq using hmem_t
          refine ⟨fun t ↦ (g_seq m)⁻¹ * glDiagonal (a_t t) * g_seq m, fun _ ↦ ⟨a_t, ?_, ?_⟩⟩
          · intro t
            have htF : (g_seq m)⁻¹ * glDiagonal (a_t t) * g_seq m ∈ F_seq m := by
              rw [← mem_conjSubgroup_iff]; exact ha_mem t
            refine ⟨htF, ?_⟩
            group
          · intro t₁ t₂ heq
            have h12 : a_t t₁ p.1 / a_t t₁ p.2 = a_t t₂ p.1 / a_t t₂ p.2 :=
              Units.ext (by simpa [Units.val_div_eq_div_val] using heq)
            exact φ.injective (Subtype.ext ((ha_eq t₁).symm.trans (h12.trans (ha_eq t₂))))
        · exact ⟨fun _ ↦ 1, fun h ↦ absurd h hm⟩
      choose f_t hf_t using hpick
      let f_hat : Fin N → GL (Fin n) (UltraproductField K) := fun t ↦
        (glUltraproductEquiv n K).symm
          ((fun m ↦ f_t m t : ∀ m, GL (Fin n) (K m)) :
            NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m)))
      have hf_hat_mem : ∀ t : Fin N, f_hat t ∈ InternalSubgroup F_seq := fun t ↦
        mem_internalSubgroup_iff.mpr ⟨fun m ↦ f_t m t, by
          filter_upwards [hN_ev] with m hm
          obtain ⟨_, hft, _⟩ := hf_t m hm
          exact (hft t).1, rfl⟩
      let r_hat : Fin N → UltraproductField K := fun t ↦ d (f_hat t) p.1 / d (f_hat t) p.2
      have hr_maps : Set.MapsTo r_hat ↑(Finset.univ : Finset (Fin N)) ↑hfin.toFinset := by
        intro t _
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact ⟨f_hat t, hf_hat_mem t, rfl⟩
      let a_seq : ∀ m, Fin N → Fin n → (K m)ˣ := fun m ↦
        if hm : N ≤ (ratioSet (conjSubgroup (g_seq m) (F_seq m)) p.1 p.2).ncard ∧
            IsMFan (M_seq m) (F_seq m) then
          (hf_t m hm).choose
        else 1
      have hr_coe : ∀ t : Fin N, r_hat t =
          ((fun m ↦ (a_seq m t p.1 : K m) / (a_seq m t p.2 : K m) : ∀ m, K m) :
            UltraproductField K) := by
        intro t
        have hd_eq : ∀ i, d (f_hat t) i =
            ((fun m ↦ (a_seq m t i : K m) : ∀ m, K m) : UltraproductField K) := by
          intro i
          have hmat_eq : P⁻¹ * f_hat t * P = (glUltraproductEquiv n K).symm
              ((fun m ↦ g_seq m * f_t m t * (g_seq m)⁻¹ : ∀ m, GL (Fin n) (K m)) :
                NonstandardFilter.Product (fun m ↦ GL (Fin n) (K m))) := by
            dsimp only [P, g_hat, f_hat]
            rw [inv_inv, ← map_inv, ← map_mul, ← map_mul]
            rfl
          simp only [d, hmat_eq, glUltraproductEquiv_symm_coe_apply]
          rw [Filter.Product.coe_eq]
          filter_upwards [hN_ev] with m hm
          have ha_t := ((hf_t m hm).choose_spec.1 t).2
          have ha_eq : a_seq m = (hf_t m hm).choose := by simp [a_seq, hm]
          simp [ha_eq, ha_t, coe_glDiagonal]
        change d (f_hat t) p.1 / d (f_hat t) p.2 = _
        rw [hd_eq p.1, hd_eq p.2, ← Filter.Product.coe_div]
        rfl
      have hr_inj : Set.InjOn r_hat ↑(Finset.univ : Finset (Fin N)) := by
        intro t₁ _ t₂ _ heq
        have hev : ∀ᶠ m in NonstandardFilter,
            (a_seq m t₁ p.1 : K m) / (a_seq m t₁ p.2 : K m) =
              (a_seq m t₂ p.1 : K m) / (a_seq m t₂ p.2 : K m) :=
          Filter.Product.coe_eq.mp (by rw [← hr_coe t₁, ← hr_coe t₂, heq])
        obtain ⟨m, hm_eq, hm⟩ := (hev.and hN_ev).exists
        have ha_eq : a_seq m = (hf_t m hm).choose := by simp [a_seq, hm]
        rw [ha_eq] at hm_eq
        exact (hf_t m hm).choose_spec.2 hm_eq
      have hcard : N ≤ S.ncard := by
        calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
          _ ≤ hfin.toFinset.card := Finset.card_le_card_of_injOn r_hat hr_maps hr_inj
          _ = (↑hfin.toFinset : Set (UltraproductField K)).ncard :=
              (Set.ncard_coe_finset hfin.toFinset).symm
          _ = S.ncard := by rw [Set.Finite.coe_toFinset]
      omega

end NonstandardFans

end Papers.arxiv_2305_00722
