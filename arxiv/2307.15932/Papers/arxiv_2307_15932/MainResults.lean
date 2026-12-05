module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev,
   "Solution to the Uniformly Fully Inert Subgroups Problem for Abelian Groups",
   arXiv:2307.15932, https://arxiv.org/abs/2307.15932v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov and Peter V. Danchev,
"Solution to the Uniformly Fully Inert Subgroups Problem for Abelian Groups",
arXiv:2307.15932 (arXiv:2307.15932v1), https://arxiv.org/abs/2307.15932v1,
https://doi.org/10.48550/arXiv.2307.15932. Original paper copyright (c) 2023 Andrey R. Chekhlov
and Peter V. Danchev, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See Papers/arxiv_2307_15932/README.md.
-/

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2307_15932.Preliminaries

import PaperLib.GroupTheory.Subgroup.InertSharpness
import PaperLib.LinearAlgebra.End.ProductAutSum

/-!
# Section 2: Solution to the Uniformly Fully Inert Subgroups Problem for Abelian Groups

This module formalizes Section 2 (*The Solution*) of Andrey R. Chekhlov and Peter V. Danchev,
*Solution to the Uniformly Fully Inert Subgroups Problem for Abelian Groups* (`arXiv:2307.15932v1`),
inside `namespace Papers.arxiv_2307_15932`, settling the conjecture of
Dardano–Dikranjan–Rinauro (`[DDR, Conjecture 5.2]`) and Dardano–Dikranjan–Salce
(`[DDS, Conjecture 1.6]`) in the affirmative for arbitrary additive abelian groups:

1. **Characteristic subgroups of direct squares** (`characteristic_prod_self_isFullyInvariant`,
   corresponding to `\label{1}`): every characteristic subgroup of `G × G` is fully invariant,
   proved by decomposing every endomorphism of `G × G` as a sum of three automorphisms via
   `AddMonoid.End.exists_addAut_add_addAut_add_addAut_prod`.
2. **Direct squares belong to $\mathcal{U}$** (`inClassU_prod_self`, corresponding to
   `\label{square}`): every group of the form `G × G` lies in `InClassU`.
3. **Descent from `A × A` to `A`** (`inClassU_of_inClassU_prod_self`, corresponding to
   `\label{2}`, together with Fact 1 `isUniformlyFullyInert_prod_self`, Fact 2
   `commensurable_of_commensurable_prod_self`, and the product characterizations
   `isFullyInvariant_prod_eq_inl_comap`, `isFullyInvariant_prod_self_iff`): if `A × A ∈ 𝒰`,
   then `A ∈ 𝒰`.
4. **Main Theorem** (`inClassU` and
   `exists_isFullyInvariant_commensurable_of_isUniformlyFullyInert`, corresponding to
   `\label{fine}`): the class $\mathcal{U}$ coincides with the class of all abelian groups; every
   uniformly fully inert subgroup `H` of an abelian group `G` is commensurable with some fully
   invariant subgroup of `G`.
5. **Remark (second direct proof)** (`exists_isFullyInvariant_commensurable_direct`): the paper's
   alternative proof bypassing `inClassU_prod_self`.
6. **Non-degenerate intended-domain witness** (`mixedInertWitness` in `ℤ × (ℕ →₀ ZMod 2)`): an
   infinite, infinite-index, non-characteristic, non-fully-invariant subgroup of an infinite
   non-finitely-generated mixed abelian group that satisfies `IsUniformlyFullyInert` (with bound
   `4`) and therefore admits a commensurable fully invariant subgroup by the Main Theorem.

## Main declarations

- `Papers.arxiv_2307_15932.characteristic_prod_self_isFullyInvariant`: every characteristic
  subgroup of `G × G` is fully invariant.
- `Papers.arxiv_2307_15932.inClassU_prod_self`: every direct square `G × G` belongs to `InClassU`.
- `Papers.arxiv_2307_15932.isUniformlyFullyInert_prod_self`: if `H` is uniformly fully inert in
  `G`, then `H.prod H` is uniformly fully inert in `G × G` (Fact 1).
- `Papers.arxiv_2307_15932.commensurable_of_commensurable_prod_self`: commensurability of
  `A.prod A` and `B.prod B` in `G × G` implies commensurability of `A` and `B` in `G` (Fact 2).
- `Papers.arxiv_2307_15932.isFullyInvariant_prod_eq_inl_comap`,
  `Papers.arxiv_2307_15932.isFullyInvariant_prod_self_iff`: structure of fully invariant
  subgroups of `G × G`.
- `Papers.arxiv_2307_15932.inClassU_of_inClassU_prod_self`: if `A × A` belongs to `InClassU`,
  then `A` belongs to `InClassU`.
- `Papers.arxiv_2307_15932.inClassU`: every additive abelian group belongs to `InClassU`.
- `Papers.arxiv_2307_15932.exists_isFullyInvariant_commensurable_of_isUniformlyFullyInert`: every
  uniformly fully inert subgroup of an abelian group is commensurable with some fully invariant
  subgroup.
- `Papers.arxiv_2307_15932.exists_isFullyInvariant_commensurable_direct`: direct proof from the
  closing Remark.
- `Papers.arxiv_2307_15932.mixedInertWitness`,
  `Papers.arxiv_2307_15932.mixedInertWitness_def`,
  `Papers.arxiv_2307_15932.isUniformlyFullyInert_mixedInertWitness`,
  `Papers.arxiv_2307_15932.not_characteristic_mixedInertWitness`,
  `Papers.arxiv_2307_15932.mixedInertWitness_nonvacuity`: intended-domain non-vacuity witness on
  `ℤ × (ℕ →₀ ZMod 2)`.

## Source correspondence

- `main.tex` (`arXiv:2307.15932v1`, Section 2):
  - Lemma `\label{1}` (lines 233–237): `characteristic_prod_self_isFullyInvariant`.
  - Proposition `\label{square}` (lines 245–249): `inClassU_prod_self`.
  - Fact 1 (line 260): `isUniformlyFullyInert_prod_self`.
  - Fact 2 (line 264): `commensurable_of_commensurable_prod_self`.
  - Proposition `\label{2}` (lines 253–269): `inClassU_of_inClassU_prod_self`.
  - Main Theorem `\label{fine}` (lines 277–281): `inClassU`,
    `exists_isFullyInvariant_commensurable_of_isUniformlyFullyInert`.
  - Closing Remark (lines 287–292): `exists_isFullyInvariant_commensurable_direct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_15932

section SquareLemmaAndProp

/-- For any additive abelian group `G`, every characteristic subgroup of the direct square `G × G`
is fully invariant in `G × G`. -/
theorem characteristic_prod_self_isFullyInvariant {G : Type*} [AddCommGroup G]
    (H : AddSubgroup (G × G)) [H.Characteristic] :
    H.IsFullyInvariant := by
  refine AddSubgroup.isFullyInvariant_iff_le_comap.mpr fun φ x hx ↦ ?_
  obtain ⟨α₁, α₂, α₃, hφ⟩ := AddMonoid.End.exists_addAut_add_addAut_add_addAut_prod φ
  have h₁ : α₁ x ∈ H := AddSubgroup.characteristic_iff_le_comap.mp inferInstance α₁ hx
  have h₂ : α₂ x ∈ H := AddSubgroup.characteristic_iff_le_comap.mp inferInstance α₂ hx
  have h₃ : α₃ x ∈ H := AddSubgroup.characteristic_iff_le_comap.mp inferInstance α₃ hx
  change φ x ∈ H
  rw [hφ]
  exact add_mem (add_mem h₁ h₂) h₃

/-- Every direct square `G × G` of an additive abelian group `G` belongs to the class
$\mathcal{U}$. -/
theorem inClassU_prod_self (G : Type*) [AddCommGroup G] :
    InClassU (G × G) := by
  rw [inClassU_iff]
  intro C hC
  have hC_uci : C.IsUniformlyCharacteristicallyInert :=
    hC.isUniformlyCharacteristicallyInert
  obtain ⟨H, hH_char, hCH⟩ := hC_uci.exists_characteristic_commensurable
  have hH_fi : H.IsFullyInvariant :=
    @characteristic_prod_self_isFullyInvariant G _ H hH_char
  exact ⟨H, hH_fi, hCH⟩

end SquareLemmaAndProp

section DescentAndMainTheorem

private lemma isFiniteRelIndex_sup_and_relIndex_le {G : Type*} [AddCommGroup G]
    {H A B : AddSubgroup G} (hA : H.IsFiniteRelIndex A) (hB : H.IsFiniteRelIndex B) :
    H.IsFiniteRelIndex (A ⊔ B) ∧ H.relIndex (A ⊔ B) ≤ H.relIndex A * H.relIndex B := by
  let QA := ↥(A ⊔ H) ⧸ H.addSubgroupOf (A ⊔ H)
  let QB := ↥(B ⊔ H) ⧸ H.addSubgroupOf (B ⊔ H)
  let QAB := ↥((A ⊔ B) ⊔ H) ⧸ H.addSubgroupOf ((A ⊔ B) ⊔ H)
  have hAle : A ⊔ H ≤ (A ⊔ B) ⊔ H := sup_le_sup_right le_sup_left H
  have hBle : B ⊔ H ≤ (A ⊔ B) ⊔ H := sup_le_sup_right le_sup_right H
  let combine : ↥(A ⊔ H) → ↥(B ⊔ H) → QAB := fun x y ↦
    QuotientAddGroup.mk ⟨x.1 + y.1, add_mem (hAle x.2) (hBle y.2)⟩
  have hcompat : ∀ x₁ : ↥(A ⊔ H), ∀ y₁ : ↥(B ⊔ H), ∀ x₂ : ↥(A ⊔ H), ∀ y₂ : ↥(B ⊔ H),
      (QuotientAddGroup.leftRel (H.addSubgroupOf (A ⊔ H))) x₁ x₂ →
      (QuotientAddGroup.leftRel (H.addSubgroupOf (B ⊔ H))) y₁ y₂ →
      combine x₁ y₁ = combine x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ hx hy
    rw [QuotientAddGroup.leftRel_apply] at hx hy
    apply QuotientAddGroup.eq.mpr
    have hxH : -x₁.1 + x₂.1 ∈ H := hx
    have hyH : -y₁.1 + y₂.1 ∈ H := hy
    change -(x₁.1 + y₁.1) + (x₂.1 + y₂.1) ∈ H
    have hrew : -(x₁.1 + y₁.1) + (x₂.1 + y₂.1) = (-x₁.1 + x₂.1) + (-y₁.1 + y₂.1) := by abel
    rw [hrew]
    exact add_mem hxH hyH
  let toQuot : QA × QB → QAB := fun p ↦ Quotient.liftOn₂ p.1 p.2 combine hcompat
  have hsurj : Function.Surjective toQuot := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H z =>
      obtain ⟨ab, hab, h, hh, hz_eq⟩ := AddSubgroup.mem_sup.mp z.2
      obtain ⟨a, ha, b, hb, hab_eq⟩ := AddSubgroup.mem_sup.mp hab
      let x : ↥(A ⊔ H) := ⟨a, AddSubgroup.mem_sup_left ha⟩
      let y : ↥(B ⊔ H) := ⟨b + h, add_mem (AddSubgroup.mem_sup_left hb)
        (AddSubgroup.mem_sup_right hh)⟩
      refine ⟨(QuotientAddGroup.mk x, QuotientAddGroup.mk y), ?_⟩
      change combine x y = QuotientAddGroup.mk z
      refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
      change a + (b + h) = z.1
      rw [← add_assoc, hab_eq, hz_eq]
  have hFinA : Finite QA := (AddSubgroup.finite_sup_quotient_iff_isFiniteRelIndex A H).mpr hA
  have hFinB : Finite QB := (AddSubgroup.finite_sup_quotient_iff_isFiniteRelIndex B H).mpr hB
  have hFinAB : Finite QAB := Finite.of_surjective toQuot hsurj
  have hRelFin : H.IsFiniteRelIndex (A ⊔ B) :=
    (AddSubgroup.finite_sup_quotient_iff_isFiniteRelIndex (A ⊔ B) H).mp hFinAB
  have hcardLe : Nat.card QAB ≤ Nat.card (QA × QB) :=
    Nat.card_le_card_of_surjective toQuot hsurj
  rw [Nat.card_prod, AddSubgroup.natCard_sup_quotient_eq_relIndex A H,
    AddSubgroup.natCard_sup_quotient_eq_relIndex B H,
    AddSubgroup.natCard_sup_quotient_eq_relIndex (A ⊔ B) H] at hcardLe
  exact ⟨hRelFin, hcardLe⟩

/-- If `H` is a uniformly fully inert subgroup of an additive abelian group `G`, then `H × H` is
uniformly fully inert in `G × G`. -/
theorem isUniformlyFullyInert_prod_self {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (hH : H.IsUniformlyFullyInert) :
    (H.prod H).IsUniformlyFullyInert := by
  obtain ⟨m, hm_pos, hm⟩ := (AddSubgroup.isUniformlyFullyInert_def H).mp hH
  refine (AddSubgroup.isUniformlyFullyInert_def (H.prod H)).mpr
    ⟨m ^ 4, pow_pos hm_pos 4, fun φ ↦ ?_⟩
  let e := AddMonoid.End.prodRingEquivMatrixFinTwo G
  let M : Matrix (Fin 2) (Fin 2) (AddMonoid.End G) := e φ
  let H00 : AddSubgroup G := H.map (M 0 0)
  let H01 : AddSubgroup G := H.map (M 0 1)
  let H10 : AddSubgroup G := H.map (M 1 0)
  let H11 : AddSubgroup G := H.map (M 1 1)
  let K : AddSubgroup (G × G) := (H00 ⊔ H01).prod (H10 ⊔ H11)
  have hMapLe : (H.prod H).map φ ≤ K := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    have hxy' : x ∈ H ∧ y ∈ H := hxy
    have hφeq : φ (x, y) = e.symm M (x, y) := congrArg (fun f : AddMonoid.End (G × G) ↦ f (x, y))
      (e.symm_apply_apply φ).symm
    rw [hφeq, AddMonoid.End.prodRingEquivMatrixFinTwo_symm_apply]
    refine ⟨add_mem (AddSubgroup.mem_sup_left ⟨x, hxy'.1, rfl⟩)
      (AddSubgroup.mem_sup_right ⟨y, hxy'.2, rfl⟩),
      add_mem (AddSubgroup.mem_sup_left ⟨x, hxy'.1, rfl⟩)
        (AddSubgroup.mem_sup_right ⟨y, hxy'.2, rfl⟩)⟩
  obtain ⟨h00Fin, h00Le⟩ := hm (M 0 0)
  obtain ⟨h01Fin, h01Le⟩ := hm (M 0 1)
  obtain ⟨h10Fin, h10Le⟩ := hm (M 1 0)
  obtain ⟨h11Fin, h11Le⟩ := hm (M 1 1)
  obtain ⟨hTopFin, hTopLe⟩ := isFiniteRelIndex_sup_and_relIndex_le h00Fin h01Fin
  obtain ⟨hBotFin, hBotLe⟩ := isFiniteRelIndex_sup_and_relIndex_le h10Fin h11Fin
  obtain ⟨hProdFin, hProdLe⟩ := AddSubgroup.relIndex_prod_le H (H00 ⊔ H01) H (H10 ⊔ H11)
  have hKFin : (H.prod H).IsFiniteRelIndex K := hProdFin hTopFin hBotFin
  have hKLe : (H.prod H).relIndex K ≤ m ^ 4 := by
    calc
      (H.prod H).relIndex K ≤ H.relIndex (H00 ⊔ H01) * H.relIndex (H10 ⊔ H11) := hProdLe
      _ ≤ (H.relIndex H00 * H.relIndex H01) * (H.relIndex H10 * H.relIndex H11) :=
        Nat.mul_le_mul hTopLe hBotLe
      _ ≤ (m * m) * (m * m) :=
        Nat.mul_le_mul (Nat.mul_le_mul h00Le h01Le) (Nat.mul_le_mul h10Le h11Le)
      _ = m ^ 4 := by ring
  exact ⟨AddSubgroup.isFiniteRelIndex_of_le_right (H.prod H) hMapLe,
    (AddSubgroup.relIndex_le_of_le_right hMapLe hKFin.relIndex_ne_zero).trans hKLe⟩

/-- If `A` and `B` are additive subgroups of an abelian group `G` such that `A × A` is
commensurable with `B × B` in `G × G`, then `A` is commensurable with `B` in `G`. -/
theorem commensurable_of_commensurable_prod_self {G : Type*} [AddCommGroup G]
    {A B : AddSubgroup G} (h : (A.prod A).Commensurable (B.prod B)) :
    A.Commensurable B :=
  (AddSubgroup.commensurable_prod_iff.mp h).1

/-- Every fully invariant subgroup `W` of a direct square `G × G` splits as `F × F`, where
`F = W.comap (AddMonoidHom.inl G G)` is fully invariant in `G`. -/
theorem isFullyInvariant_prod_eq_inl_comap {G : Type*} [AddCommGroup G]
    {W : AddSubgroup (G × G)} (hW : W.IsFullyInvariant) :
    (W.comap (AddMonoidHom.inl G G)).IsFullyInvariant ∧
      W = (W.comap (AddMonoidHom.inl G G)).prod (W.comap (AddMonoidHom.inl G G)) := by
  let F : AddSubgroup G := W.comap (AddMonoidHom.inl G G)
  have hF_fi : F.IsFullyInvariant := by
    refine AddSubgroup.isFullyInvariant_iff_le_comap.mpr fun φ x hx ↦ ?_
    let ψ : (G × G) →+ (G × G) := (AddMonoidHom.inl G G).comp (φ.comp (AddMonoidHom.fst G G))
    have hmem : (x, (0 : G)) ∈ W := hx
    exact hW.apply_mem ψ hmem
  have hW_eq : W = F.prod F := by
    ext ⟨x, y⟩
    rw [AddSubgroup.mem_prod]
    constructor
    · intro hxy
      let π₁ : (G × G) →+ (G × G) := (AddMonoidHom.inl G G).comp (AddMonoidHom.fst G G)
      let π₂ : (G × G) →+ (G × G) := (AddMonoidHom.inl G G).comp (AddMonoidHom.snd G G)
      exact ⟨hW.apply_mem π₁ hxy, hW.apply_mem π₂ hxy⟩
    · rintro ⟨hx, hy⟩
      have hxW : (x, (0 : G)) ∈ W := hx
      have hyW : (y, (0 : G)) ∈ W := hy
      let swap : (G × G) →+ (G × G) :=
        (AddMonoidHom.inr G G).comp (AddMonoidHom.fst G G) +
          (AddMonoidHom.inl G G).comp (AddMonoidHom.snd G G)
      have hswap : swap (y, (0 : G)) = ((0 : G), y) := by ext <;> simp [swap]
      have hyW' : ((0 : G), y) ∈ W := hswap ▸ hW.apply_mem swap hyW
      have hsum : (x, (0 : G)) + ((0 : G), y) ∈ W := add_mem hxW hyW'
      simpa using hsum
  exact ⟨hF_fi, hW_eq⟩

/-- A product subgroup `V × V` of `G × G` is fully invariant in `G × G` if and only if `V` is
fully invariant in `G`. -/
theorem isFullyInvariant_prod_self_iff {G : Type*} [AddCommGroup G] {V : AddSubgroup G} :
    (V.prod V).IsFullyInvariant ↔ V.IsFullyInvariant := by
  constructor
  · intro hVV
    have h := (isFullyInvariant_prod_eq_inl_comap hVV).1
    have hcomap : (V.prod V).comap (AddMonoidHom.inl G G) = V := by
      ext x
      simp [AddSubgroup.mem_prod]
    rwa [hcomap] at h
  · intro hV
    refine AddSubgroup.isFullyInvariant_iff_le_comap.mpr fun φ ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
    let f₀₀ : G →+ G := (AddMonoidHom.fst G G).comp (φ.comp (AddMonoidHom.inl G G))
    let f₀₁ : G →+ G := (AddMonoidHom.fst G G).comp (φ.comp (AddMonoidHom.inr G G))
    let f₁₀ : G →+ G := (AddMonoidHom.snd G G).comp (φ.comp (AddMonoidHom.inl G G))
    let f₁₁ : G →+ G := (AddMonoidHom.snd G G).comp (φ.comp (AddMonoidHom.inr G G))
    have hxy_decomp : (x, y) = (x, 0) + (0, y) := by ext <;> simp
    have hφxy : φ (x, y) = (f₀₀ x + f₀₁ y, f₁₀ x + f₁₁ y) := by
      calc
        φ (x, y) = φ ((x, 0) + (0, y)) := congrArg φ hxy_decomp
        _ = φ (x, 0) + φ (0, y) := map_add φ (x, 0) (0, y)
        _ = (f₀₀ x + f₀₁ y, f₁₀ x + f₁₁ y) := by ext <;> rfl
    change φ (x, y) ∈ V.prod V
    rw [hφxy, AddSubgroup.mem_prod]
    exact ⟨add_mem (hV.apply_mem f₀₀ hx) (hV.apply_mem f₀₁ hy),
      add_mem (hV.apply_mem f₁₀ hx) (hV.apply_mem f₁₁ hy)⟩

/-- If `A` is an additive abelian group whose direct square `A × A` belongs to the class
$\mathcal{U}$, then `A` itself belongs to $\mathcal{U}$. -/
theorem inClassU_of_inClassU_prod_self {A : Type*} [AddCommGroup A]
    (hAA : InClassU (A × A)) :
    InClassU A := by
  rw [inClassU_iff] at hAA ⊢
  intro U hU
  have hUU : (U.prod U).IsUniformlyFullyInert := isUniformlyFullyInert_prod_self hU
  obtain ⟨W, hW_fi, hUW⟩ := hAA (U.prod U) hUU
  obtain ⟨hV_fi, hW_eq⟩ := isFullyInvariant_prod_eq_inl_comap hW_fi
  rw [hW_eq] at hUW
  exact ⟨W.comap (AddMonoidHom.inl A A), hV_fi, commensurable_of_commensurable_prod_self hUW⟩

/-- **Main Theorem (class form)**: the class $\mathcal{U}$ coincides with the class of all additive
abelian groups; every additive abelian group `G` satisfies `InClassU G`. -/
theorem inClassU (G : Type*) [AddCommGroup G] :
    InClassU G :=
  inClassU_of_inClassU_prod_self (inClassU_prod_self G)

/-- **Main Theorem (subgroup form)**: every uniformly fully inert subgroup `H` of an additive
abelian group `G` is commensurable with some fully invariant subgroup `F` of `G`. -/
theorem exists_isFullyInvariant_commensurable_of_isUniformlyFullyInert
    {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (hH : H.IsUniformlyFullyInert) :
    ∃ F : AddSubgroup G, F.IsFullyInvariant ∧ H.Commensurable F :=
  (inClassU_iff G).mp (inClassU G) H hH

/-- **Alternative direct proof**: every uniformly fully inert subgroup `H` of an additive abelian
group `G` is commensurable with a fully invariant subgroup `F` of `G`, proved directly by passing
from `H × H` to a commensurable characteristic subgroup `C` of `G × G`, writing `C = F × F` with
`F = C.comap (AddMonoidHom.inl G G)`, and descending commensurability along the direct square. -/
theorem exists_isFullyInvariant_commensurable_direct
    {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (hH : H.IsUniformlyFullyInert) :
    ∃ F : AddSubgroup G, F.IsFullyInvariant ∧ H.Commensurable F := by
  have hHH : (H.prod H).IsUniformlyFullyInert := isUniformlyFullyInert_prod_self hH
  obtain ⟨C, hC_char, hHC⟩ :=
    hHH.isUniformlyCharacteristicallyInert.exists_characteristic_commensurable
  have hC_fi : C.IsFullyInvariant :=
    @characteristic_prod_self_isFullyInvariant G _ C hC_char
  obtain ⟨hF_fi, hC_eq⟩ := isFullyInvariant_prod_eq_inl_comap hC_fi
  rw [hC_eq] at hHC
  exact ⟨C.comap (AddMonoidHom.inl G G), hF_fi, commensurable_of_commensurable_prod_self hHC⟩

end DescentAndMainTheorem

section MixedWitness

/-- Concrete infinite mixed subgroup `ℤ × ⟨e₀⟩` inside the non-finitely-generated mixed abelian
group `ℤ × (ℕ →₀ ZMod 2)`. -/
noncomputable def mixedInertWitness : AddSubgroup (ℤ × (ℕ →₀ ZMod 2)) :=
  (⊤ : AddSubgroup ℤ).prod (AddSubgroup.zmultiples (Finsupp.single 0 (1 : ZMod 2)))

/-- Definitional specification of `Papers.arxiv_2307_15932.mixedInertWitness`. -/
theorem mixedInertWitness_def :
    mixedInertWitness =
      (⊤ : AddSubgroup ℤ).prod (AddSubgroup.zmultiples (Finsupp.single 0 (1 : ZMod 2))) := by
  rfl

private lemma two_nsmul_finsupp_zmod_two (v : ℕ →₀ ZMod 2) :
    (2 : ℕ) • v = 0 := by
  ext i
  simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply]
  have hz : ∀ x : ZMod 2, (2 : ℕ) • x = 0 := by decide
  exact hz (v i)

private lemma relIndex_zmultiples_two_top_le :
    (AddSubgroup.zmultiples (2 : ℤ)).IsFiniteRelIndex (⊤ : AddSubgroup ℤ) ∧
      (AddSubgroup.zmultiples (2 : ℤ)).relIndex (⊤ : AddSubgroup ℤ) ≤ 2 := by
  let Z2 : AddSubgroup ℤ := AddSubgroup.zmultiples (2 : ℤ)
  let f : Fin 2 → ℤ ⧸ Z2 := fun i ↦ QuotientAddGroup.mk (i.1 : ℤ)
  have hsurj : Function.Surjective f := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H k =>
      rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
      · refine ⟨0, QuotientAddGroup.eq.mpr ?_⟩
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k / 2, ?_⟩
        simp only [Fin.val_zero, CharP.cast_eq_zero, neg_zero, zero_add, zsmul_eq_mul, Int.cast_id]
        omega
      · refine ⟨1, QuotientAddGroup.eq.mpr ?_⟩
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k / 2, ?_⟩
        simp only [Fin.val_one, Nat.cast_one, zsmul_eq_mul, Int.cast_id]
        omega
  have hFinQ : Finite (ℤ ⧸ Z2) := Finite.of_surjective f hsurj
  have hCardLe : Nat.card (ℤ ⧸ Z2) ≤ 2 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective f hsurj
  have hFinIdx : Z2.FiniteIndex := AddSubgroup.finiteIndex_iff_finite_quotient.mpr hFinQ
  have hRelFin : Z2.IsFiniteRelIndex (⊤ : AddSubgroup ℤ) :=
    AddSubgroup.isFiniteRelIndex_top_iff.mpr hFinIdx
  refine ⟨hRelFin, ?_⟩
  rw [AddSubgroup.relIndex_top_right, AddSubgroup.index_eq_card]
  exact hCardLe

private lemma relIndex_bot_zmultiples_e0_le :
    (⊥ : AddSubgroup (ℕ →₀ ZMod 2)).IsFiniteRelIndex
        (AddSubgroup.zmultiples (Finsupp.single 0 (1 : ZMod 2))) ∧
      (⊥ : AddSubgroup (ℕ →₀ ZMod 2)).relIndex
        (AddSubgroup.zmultiples (Finsupp.single 0 (1 : ZMod 2))) ≤ 2 := by
  let e₀ : ℕ →₀ ZMod 2 := Finsupp.single 0 (1 : ZMod 2)
  let E : AddSubgroup (ℕ →₀ ZMod 2) := AddSubgroup.zmultiples e₀
  let g : Fin 2 → E := fun i ↦ ⟨(i.1 : ℕ) • e₀, ⟨(i.1 : ℤ), by simp⟩⟩
  have h2z : (2 : ℤ) • e₀ = 0 := by
    change ((2 : ℕ) : ℤ) • e₀ = 0
    rw [natCast_zsmul]
    exact two_nsmul_finsupp_zmod_two e₀
  have hsurj : Function.Surjective g := by
    rintro ⟨w, hw⟩
    have hw' : w ∈ AddSubgroup.zmultiples e₀ := hw
    rw [AddSubgroup.mem_zmultiples_iff] at hw'
    rcases hw' with ⟨k, rfl⟩
    rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
    · refine ⟨0, Subtype.ext ?_⟩
      have hk : k = (k / 2) * 2 := by omega
      change (0 : ℕ) • e₀ = k • e₀
      rw [zero_nsmul, hk, mul_zsmul, h2z, zsmul_zero]
    · refine ⟨1, Subtype.ext ?_⟩
      have hk : k = (k / 2) * 2 + 1 := by omega
      change (1 : ℕ) • e₀ = k • e₀
      rw [one_nsmul, hk, add_zsmul, mul_zsmul, h2z, zsmul_zero, zero_add, one_zsmul]
  have hFinE : Finite E := Finite.of_surjective g hsurj
  have hCardLe : Nat.card E ≤ 2 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective g hsurj
  have hCardPos : 0 < Nat.card E := @Nat.card_pos E ⟨0⟩ hFinE
  refine ⟨AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr ?_, ?_⟩
  · rw [AddSubgroup.relIndex_bot_left]
    exact hCardPos.ne'
  · rw [AddSubgroup.relIndex_bot_left]
    exact hCardLe

/-- `mixedInertWitness` (`ℤ × ⟨e₀⟩`) is uniformly fully inert (with bound `4`) in the infinite
mixed abelian group `ℤ × (ℕ →₀ ZMod 2)`. -/
theorem isUniformlyFullyInert_mixedInertWitness :
    mixedInertWitness.IsUniformlyFullyInert := by
  refine (AddSubgroup.isUniformlyFullyInert_def mixedInertWitness).mpr ⟨4, by omega, fun φ ↦ ?_⟩
  let core : AddSubgroup (ℤ × (ℕ →₀ ZMod 2)) :=
    (AddSubgroup.zmultiples (2 : ℤ)).prod ⊥
  obtain ⟨hZ2Fin, hZ2Le⟩ := relIndex_zmultiples_two_top_le
  obtain ⟨hEFin, hELe⟩ := relIndex_bot_zmultiples_e0_le
  obtain ⟨hProdFin, hProdLe⟩ :=
    AddSubgroup.relIndex_prod_le (AddSubgroup.zmultiples (2 : ℤ)) (⊤ : AddSubgroup ℤ)
      (⊥ : AddSubgroup (ℕ →₀ ZMod 2))
      (AddSubgroup.zmultiples (Finsupp.single 0 (1 : ZMod 2)))
  have hCoreFin : core.IsFiniteRelIndex mixedInertWitness := by
    rw [mixedInertWitness_def]
    exact hProdFin hZ2Fin hEFin
  have hCoreLe : core.relIndex mixedInertWitness ≤ 4 := by
    rw [mixedInertWitness_def]
    exact hProdLe.trans (Nat.mul_le_mul hZ2Le hELe)
  have hCoreSub : core ≤ mixedInertWitness.comap φ := by
    rintro ⟨x, y⟩ hxy
    rw [AddSubgroup.mem_prod] at hxy
    rcases hxy with ⟨hx, hy⟩
    rw [AddSubgroup.mem_bot] at hy
    subst hy
    rw [AddSubgroup.mem_zmultiples_iff] at hx
    rcases hx with ⟨k, rfl⟩
    have hsplit : (k • (2 : ℤ), (0 : ℕ →₀ ZMod 2)) =
        k • ((2 : ℕ) • ((1 : ℤ), (0 : ℕ →₀ ZMod 2))) := by
      ext
      · simp [mul_comm]
      · simp
    change φ (k • (2 : ℤ), 0) ∈ mixedInertWitness
    rw [hsplit, map_zsmul, map_nsmul]
    have htwo : (2 : ℕ) • φ (1, 0) = ((2 : ℕ) • (φ (1, 0)).1, 0) :=
      Prod.ext rfl (two_nsmul_finsupp_zmod_two (φ (1, 0)).2)
    rw [htwo, mixedInertWitness_def]
    refine zsmul_mem ?_ k
    exact ⟨trivial, zero_mem _⟩
  have hComapFin : (mixedInertWitness.comap φ).IsFiniteRelIndex mixedInertWitness :=
    AddSubgroup.isFiniteRelIndex_of_le_left mixedInertWitness hCoreSub
  have hComapLe : (mixedInertWitness.comap φ).relIndex mixedInertWitness ≤ 4 :=
    (AddSubgroup.relIndex_le_of_le_left hCoreSub hCoreFin.relIndex_ne_zero).trans hCoreLe
  have hRel : (mixedInertWitness.comap φ).relIndex mixedInertWitness =
      mixedInertWitness.relIndex (mixedInertWitness.map φ) :=
    mixedInertWitness.relIndex_comap φ mixedInertWitness
  exact ⟨AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr (hRel ▸ hComapFin.relIndex_ne_zero),
    hRel ▸ hComapLe⟩

/-- `mixedInertWitness` is neither characteristic nor fully invariant in `ℤ × (ℕ →₀ ZMod 2)`. -/
theorem not_characteristic_mixedInertWitness :
    ¬ mixedInertWitness.Characteristic := by
  intro hChar
  let domSwap : (ℕ →₀ ZMod 2) ≃+ (ℕ →₀ ZMod 2) := Finsupp.domCongr (Equiv.swap (0 : ℕ) 1)
  let swapAut : (ℤ × (ℕ →₀ ZMod 2)) ≃+ (ℤ × (ℕ →₀ ZMod 2)) :=
    { toFun := fun p ↦ (p.1, domSwap p.2)
      invFun := fun p ↦ (p.1, domSwap.symm p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      map_add' := fun p q ↦ Prod.ext rfl (map_add domSwap p.2 q.2) }
  let e₀ : ℕ →₀ ZMod 2 := Finsupp.single 0 (1 : ZMod 2)
  have hmem : ((0 : ℤ), e₀) ∈ mixedInertWitness := by
    rw [mixedInertWitness_def]
    exact ⟨trivial, AddSubgroup.mem_zmultiples e₀⟩
  have himg : swapAut (0, e₀) ∈ mixedInertWitness :=
    AddSubgroup.characteristic_iff_le_comap.mp hChar swapAut hmem
  rw [mixedInertWitness_def, AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff] at himg
  rcases himg.2 with ⟨k, hk⟩
  have heval := congrArg (fun f : ℕ →₀ ZMod 2 ↦ f 1) hk
  change (k • e₀) 1 = (domSwap e₀) 1 at heval
  simp [domSwap, e₀, Finsupp.domCongr_apply] at heval

/-- **Intended-domain non-vacuity check**: in the infinite non-finitely-generated mixed abelian
group `ℤ × (ℕ →₀ ZMod 2)`, `mixedInertWitness` is infinite, of infinite index, not characteristic,
not fully invariant, and uniformly fully inert, and admits a commensurable fully invariant subgroup
by the Main Theorem. -/
theorem mixedInertWitness_nonvacuity :
    Infinite mixedInertWitness ∧
      ¬ mixedInertWitness.FiniteIndex ∧
      ¬ mixedInertWitness.Characteristic ∧
      ¬ mixedInertWitness.IsFullyInvariant ∧
      mixedInertWitness.IsUniformlyFullyInert ∧
      ∃ F : AddSubgroup (ℤ × (ℕ →₀ ZMod 2)),
        F.IsFullyInvariant ∧ mixedInertWitness.Commensurable F := by
  have hInfCarrier : Infinite mixedInertWitness := by
    let emb : ℕ → mixedInertWitness := fun n ↦
      ⟨((n : ℤ), 0), by rw [mixedInertWitness_def]; exact ⟨trivial, zero_mem _⟩⟩
    refine Infinite.of_injective emb fun a b hab ↦ ?_
    have hval := congrArg (fun x : mixedInertWitness ↦ x.1.1) hab
    exact Int.ofNat.inj hval
  have hNotFinIdx : ¬ mixedInertWitness.FiniteIndex := by
    rw [AddSubgroup.finiteIndex_iff_finite_quotient]
    intro hFin
    let seq : ℕ → (ℤ × (ℕ →₀ ZMod 2)) ⧸ mixedInertWitness :=
      fun n ↦ QuotientAddGroup.mk (0, Finsupp.single (n + 1) (1 : ZMod 2))
    have hinj : Function.Injective seq := by
      intro a b hab
      by_contra hne
      have hmem : -((0 : ℤ), Finsupp.single (a + 1) (1 : ZMod 2)) +
          (0, Finsupp.single (b + 1) (1 : ZMod 2)) ∈ mixedInertWitness :=
        QuotientAddGroup.eq.mp hab
      rw [mixedInertWitness_def, AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff] at hmem
      rcases hmem.2 with ⟨k, hk⟩
      have heval := congrArg (fun f : ℕ →₀ ZMod 2 ↦ f (a + 1)) hk
      have hne_ab : a + 1 ≠ b + 1 := by omega
      simp [Finsupp.single_eq_of_ne hne_ab] at heval
    exact (not_finite_iff_infinite.mpr (Infinite.of_injective seq hinj)) hFin
  have hNotChar : ¬ mixedInertWitness.Characteristic := not_characteristic_mixedInertWitness
  have hNotFI : ¬ mixedInertWitness.IsFullyInvariant := fun hFI ↦ hNotChar hFI.characteristic
  have hUFI : mixedInertWitness.IsUniformlyFullyInert := isUniformlyFullyInert_mixedInertWitness
  exact ⟨hInfCarrier, hNotFinIdx, hNotChar, hNotFI, hUFI,
    exists_isFullyInvariant_commensurable_of_isUniformlyFullyInert hUFI⟩

end MixedWitness

end Papers.arxiv_2307_15932
