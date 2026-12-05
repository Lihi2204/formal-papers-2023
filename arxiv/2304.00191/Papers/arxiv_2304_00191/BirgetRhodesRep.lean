module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Partial groupoid representations and a relation with the Birget-Rhodes
   expansion", arXiv:2304.00191, https://arxiv.org/abs/2304.00191. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00191.PartialRep
public import PaperLib.CategoryTheory.Groupoid.BirgetRhodes
public import PaperLib.CategoryTheory.Groupoid.GroupoidAlgebra

/-!
# Canonical Partial Representation into the Birget–Rhodes Groupoid Algebra

This module formalizes Lemma 3.1 of `arXiv:2304.00191` (`main.tex:274-301`), defining the map
`birgetRhodesRep 𝒢 K : G → GroupoidAlgebra K (birgetRhodes 𝒢)` given by
`λ(g) = ∑_{d(g), g⁻¹ ∈ A ⊆ Y_g} (A, g)` and proving that `λ` is a partial groupoid
representation of `𝒢`.

## Main declarations

* `Papers.arxiv_2304_00191.birgetRhodes_isIdentity_basis_idempotent`: basis elements indexed by
  partial identities `(A, e)` of `𝒢^{BR}` are idempotent in `K𝒢^{BR}`.
* `Papers.arxiv_2304_00191.birgetRhodesRep`: the canonical map
  `λ : G → GroupoidAlgebra K (birgetRhodes 𝒢)`.
* `Papers.arxiv_2304_00191.birgetRhodesRep_mul_of_comp`: product expansion
  `λ(g) λ(h) = ∑_{d(h), h⁻¹, (gh)⁻¹ ∈ B ⊆ Y_h} (B, gh)` for `(g, h) ∈ 𝒢₂`.
* `Papers.arxiv_2304_00191.isPartialRep_birgetRhodesRep`: proof that `λ` is a partial groupoid
  representation (Lemma 3.1).

## Source correspondence

* Idempotent basis elements in `K𝒢^{BR}` (`main.tex:274`):
  `birgetRhodes_isIdentity_basis_idempotent`.
* Canonical map `λ : G → K𝒢^{BR}` (`main.tex:276`):
  `birgetRhodesRep`, `birgetRhodesRep_eq_sum_powerset`.
* Lemma 3.1 (`main.tex:278-301`):
  `birgetRhodesRep_mul_of_comp`, `birgetRhodesRep_mul_of_not_comp`,
  `isPartialRep_birgetRhodesRep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_00191

open CategoryTheory PartialGroupoid

universe u v

section CanonicalPartialRep

variable {G : Type u} (𝒢 : PartialGroupoid G) [Fintype G]
variable (K : Type v) [CommSemiring K]

/-- Every partial identity `x = (A, e)` of `𝒢^{BR}` yields an idempotent basis element `[x]` in
`GroupoidAlgebra K (birgetRhodes 𝒢)` (`arXiv:2304.00191`, `main.tex:274`). -/
lemma birgetRhodes_isIdentity_basis_idempotent {x : BirgetRhodesElem 𝒢}
    (hx : (birgetRhodes 𝒢).IsIdentity x) :
    IsIdempotentElem (GroupoidAlgebra.of (birgetRhodes 𝒢) K x) :=
  GroupoidAlgebra.of_isIdentity_mul_self hx

/-- The canonical map `λ : G → GroupoidAlgebra K (birgetRhodes 𝒢)` defined by
`λ(g) = ∑_{d(g), g⁻¹ ∈ A ⊆ Y_g} (A, g)` (`arXiv:2304.00191`, `main.tex:276`). -/
noncomputable def birgetRhodesRep (g : G) :
    GroupoidAlgebra K (birgetRhodes 𝒢) := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : BirgetRhodesElem 𝒢 ↦ x.mor = g),
    GroupoidAlgebra.of (birgetRhodes 𝒢) K x

lemma birgetRhodesRep_def (g : G) :
    birgetRhodesRep 𝒢 K g =
      by
        classical
        exact ∑ x ∈ Finset.univ.filter (fun x : BirgetRhodesElem 𝒢 ↦ x.mor = g),
          GroupoidAlgebra.of (birgetRhodes 𝒢) K x := by
  rw [birgetRhodesRep]

lemma birgetRhodesRep_eq_sum_powerset (g : G) :
    birgetRhodesRep 𝒢 K g =
      by
        classical
        exact ∑ A ∈ (domFiber 𝒢 g).powerset.filter (fun A ↦ 𝒢.dom g ∈ A ∧ 𝒢.inv g ∈ A),
          if hA : A ⊆ domFiber 𝒢 g ∧ 𝒢.dom g ∈ A ∧ 𝒢.inv g ∈ A then
            GroupoidAlgebra.of (birgetRhodes 𝒢) K ⟨A, g, hA.1, hA.2.1, hA.2.2⟩
          else 0 := by
  classical
  rw [birgetRhodesRep]
  refine Finset.sum_bij
    (fun x _ ↦ x.subset)
    (fun x hx ↦ by
      have hxg : x.mor = g := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hxg ▸ x.subset_domFiber, hxg ▸ x.dom_mem, hxg ▸ x.inv_mem⟩)
    (fun x₁ hx₁ x₂ hx₂ hsub ↦ by
      have hg₁ : x₁.mor = g := (Finset.mem_filter.mp hx₁).2
      have hg₂ : x₂.mor = g := (Finset.mem_filter.mp hx₂).2
      exact BirgetRhodesElem.ext hsub (hg₁.trans hg₂.symm))
    (fun A hA ↦ by
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      refine ⟨⟨A, g, hA.1, hA.2.1, hA.2.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    (fun x hx ↦ by
      have hxg : x.mor = g := (Finset.mem_filter.mp hx).2
      have hcond : x.subset ⊆ domFiber 𝒢 g ∧ 𝒢.dom g ∈ x.subset ∧ 𝒢.inv g ∈ x.subset :=
        ⟨hxg ▸ x.subset_domFiber, hxg ▸ x.dom_mem, hxg ▸ x.inv_mem⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      congr 1
      exact BirgetRhodesElem.ext rfl hxg)

variable {𝒢}

private lemma mul_mor_eq {g h : G} (y : BirgetRhodesElem 𝒢) (hy : y.mor = h) (hgh : 𝒢.Comp g h) :
    𝒢.mul g y.mor (hy.symm ▸ hgh) = 𝒢.mul g h hgh := by
  rcases y with ⟨A, m, hA, hd, hi⟩
  dsimp at hy
  subst hy
  rfl

/-- Replacing the morphism component of `(B, h) : BirgetRhodesElem 𝒢` by `k` whenever
`𝒢.dom k = 𝒢.dom h` and `𝒢.inv k ∈ B`. -/
@[expose] noncomputable def replaceMor {k : G} (y : BirgetRhodesElem 𝒢)
    (hdom : 𝒢.dom k = 𝒢.dom y.mor) (hinv : 𝒢.inv k ∈ y.subset) :
    BirgetRhodesElem 𝒢 where
  subset := y.subset
  mor := k
  subset_domFiber := by
    intro a ha
    rw [mem_domFiber_iff, hdom]
    exact (mem_domFiber_iff 𝒢).mp (y.subset_domFiber ha)
  dom_mem := by
    rw [hdom]
    exact y.dom_mem
  inv_mem := hinv

@[simp]
lemma replaceMor_subset {k : G} (y : BirgetRhodesElem 𝒢)
    (hdom : 𝒢.dom k = 𝒢.dom y.mor) (hinv : 𝒢.inv k ∈ y.subset) :
    (replaceMor y hdom hinv).subset = y.subset := rfl

@[simp]
lemma replaceMor_mor {k : G} (y : BirgetRhodesElem 𝒢)
    (hdom : 𝒢.dom k = 𝒢.dom y.mor) (hinv : 𝒢.inv k ∈ y.subset) :
    (replaceMor y hdom hinv).mor = k := rfl

private lemma inv_mul_mem_iff_inv_mem_leftMulSet {g h : G} (hgh : 𝒢.Comp g h)
    {B : Finset G} (hB : B ⊆ domFiber 𝒢 h) :
    𝒢.inv (𝒢.mul g h hgh) ∈ B ↔ 𝒢.inv g ∈ leftMulSet 𝒢 h B := by
  have hcomp_hg : 𝒢.Comp (𝒢.inv h) (𝒢.inv g) := 𝒢.comp_inv_iff.mpr hgh
  have hinv_eq : 𝒢.inv (𝒢.mul g h hgh) = 𝒢.mul (𝒢.inv h) (𝒢.inv g) hcomp_hg := 𝒢.inv_mul hgh
  constructor
  · intro hinv
    have hcomp_h : 𝒢.Comp h (𝒢.inv (𝒢.mul g h hgh)) :=
      𝒢.comp_iff_dom_eq_ran.mpr ((mem_domFiber_iff 𝒢).mp (hB hinv)).symm
    refine (mem_leftMulSet_iff_comp 𝒢).mpr ⟨𝒢.inv (𝒢.mul g h hgh), hinv, hcomp_h, ?_⟩
    apply Option.some.inj
    have hb : (𝒢.mul? (𝒢.inv h) (𝒢.inv g)).bind (𝒢.mul? h ·) =
        some (𝒢.mul h (𝒢.inv (𝒢.mul g h hgh)) hcomp_h) := by
      rw [𝒢.mul?_eq_some hcomp_hg, Option.bind_some, ← hinv_eq, 𝒢.mul?_eq_some hcomp_h]
    have hran_invg : 𝒢.ran (𝒢.inv g) = 𝒢.ran h := by
      rw [𝒢.ran_inv, 𝒢.comp_iff_dom_eq_ran.mp hgh]
    rw [← hb, 𝒢.mul?_assoc h (𝒢.inv h) (𝒢.inv g), 𝒢.mul?_self_inv h, Option.bind_some,
      ← hran_invg, 𝒢.mul?_ran]
  · intro hmem
    obtain ⟨b, hbB, hhb, hmul_b⟩ := (mem_leftMulSet_iff_comp 𝒢).mp hmem
    have hleft := 𝒢.mul?_inv_mul_left hhb
    rw [hmul_b, 𝒢.mul?_eq_some hcomp_hg, ← hinv_eq] at hleft
    exact (Option.some.inj hleft) ▸ hbB

/-- Left translation `(B, h) ↦ (h B, g)` on `BirgetRhodesElem 𝒢` when `𝒢.Comp g h` and
`𝒢.inv (𝒢.mul g h hgh) ∈ B`. -/
private noncomputable def leftTranslateElem {g : G} (y : BirgetRhodesElem 𝒢)
    (hgh : 𝒢.Comp g y.mor) (hinv : 𝒢.inv (𝒢.mul g y.mor hgh) ∈ y.subset) :
    BirgetRhodesElem 𝒢 where
  subset := leftMulSet 𝒢 y.mor y.subset
  mor := g
  subset_domFiber := by
    intro a ha
    rw [mem_domFiber_iff, 𝒢.comp_iff_dom_eq_ran.mp hgh]
    exact (mem_ranFiber_iff 𝒢).mp (leftMulSet_subset_ranFiber 𝒢 y.mor y.subset ha)
  dom_mem := by
    rw [𝒢.comp_iff_dom_eq_ran.mp hgh]
    exact ran_mem_leftMulSet_of_inv_mem 𝒢 y.inv_mem
  inv_mem :=
    (inv_mul_mem_iff_inv_mem_leftMulSet hgh y.subset_domFiber).mp hinv

@[simp]
private lemma leftTranslateElem_subset {g : G} (y : BirgetRhodesElem 𝒢)
    (hgh : 𝒢.Comp g y.mor) (hinv : 𝒢.inv (𝒢.mul g y.mor hgh) ∈ y.subset) :
    (leftTranslateElem y hgh hinv).subset = leftMulSet 𝒢 y.mor y.subset := rfl

@[simp]
private lemma leftTranslateElem_mor {g : G} (y : BirgetRhodesElem 𝒢)
    (hgh : 𝒢.Comp g y.mor) (hinv : 𝒢.inv (𝒢.mul g y.mor hgh) ∈ y.subset) :
    (leftTranslateElem y hgh hinv).mor = g := rfl

/-- When `(g, h)` is not composable in `𝒢`, `λ(g) λ(h) = 0`. -/
lemma birgetRhodesRep_mul_of_not_comp {g h : G} (hgh : ¬ 𝒢.Comp g h) :
    birgetRhodesRep 𝒢 K g * birgetRhodesRep 𝒢 K h = 0 := by
  classical
  rw [birgetRhodesRep, birgetRhodesRep, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro y hy
  have hxg : x.mor = g := (Finset.mem_filter.mp hx).2
  have hyh : y.mor = h := (Finset.mem_filter.mp hy).2
  apply GroupoidAlgebra.of_mul_of_not_comp
  intro hc
  exact hgh (hxg ▸ hyh ▸ (birgetRhodes_comp_iff.mp hc).1)

/-- Product formula for `λ(g) λ(h)` when `hgh : 𝒢.Comp g h` (`arXiv:2304.00191`, `main.tex:283`):
`λ(g) λ(h) = ∑_{d(h), h⁻¹, (gh)⁻¹ ∈ B ⊆ Y_h} (B, gh)`. -/
lemma birgetRhodesRep_mul_of_comp {g h : G} (hgh : 𝒢.Comp g h) :
    birgetRhodesRep 𝒢 K g * birgetRhodesRep 𝒢 K h =
      by
        classical
        exact ∑ y ∈ Finset.univ.filter (fun y : BirgetRhodesElem 𝒢 ↦ y.mor = h),
          if hy : y.mor = h ∧ 𝒢.inv (𝒢.mul g h hgh) ∈ y.subset then
            GroupoidAlgebra.of (birgetRhodes 𝒢) K
              (replaceMor (k := 𝒢.mul g h hgh) y
                (by rw [hy.1, 𝒢.dom_mul hgh]) hy.2)
          else 0 := by
  classical
  rw [birgetRhodesRep, birgetRhodesRep, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyh : y.mor = h := (Finset.mem_filter.mp hy).2
  have hgy : 𝒢.Comp g y.mor := hyh.symm ▸ hgh
  by_cases hinv : 𝒢.inv (𝒢.mul g h hgh) ∈ y.subset
  · have hy_cond : y.mor = h ∧ 𝒢.inv (𝒢.mul g h hgh) ∈ y.subset := ⟨hyh, hinv⟩
    rw [dite_eq_left_of_eq_true (eq_true hy_cond)]
    have hinv_y : 𝒢.inv (𝒢.mul g y.mor hgy) ∈ y.subset :=
      (mul_mor_eq y hyh hgh).symm ▸ hinv
    let x₀ := leftTranslateElem y hgy hinv_y
    rw [Finset.sum_eq_single x₀]
    · have hcomp_x₀y : (birgetRhodes 𝒢).Comp x₀ y :=
        birgetRhodes_comp_iff.mpr ⟨hgy, rfl⟩
      rw [GroupoidAlgebra.of_mul_of_comp hcomp_x₀y, birgetRhodes_mul]
      congr 1
      ext1
      · rfl
      · simp only [BirgetRhodesElem.mulElem, replaceMor_mor]
        exact mul_mor_eq y hyh hgh
    · intro x hx hne
      have hxg : x.mor = g := (Finset.mem_filter.mp hx).2
      apply GroupoidAlgebra.of_mul_of_not_comp
      intro hc
      apply hne
      exact BirgetRhodesElem.ext (birgetRhodes_comp_iff.mp hc).2 hxg
    · intro hnotMem
      exact False.elim (hnotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  · have hy_not : ¬ (y.mor = h ∧ 𝒢.inv (𝒢.mul g h hgh) ∈ y.subset) := fun h' ↦ hinv h'.2
    rw [dite_eq_right_of_eq_false (eq_false hy_not)]
    apply Finset.sum_eq_zero
    intro x hx
    have hxg : x.mor = g := (Finset.mem_filter.mp hx).2
    apply GroupoidAlgebra.of_mul_of_not_comp
    intro hc
    have hsub : x.subset = leftMulSet 𝒢 y.mor y.subset := (birgetRhodes_comp_iff.mp hc).2
    have hxinv : 𝒢.inv g ∈ leftMulSet 𝒢 y.mor y.subset := hsub ▸ (hxg ▸ x.inv_mem)
    have hinv_y := (inv_mul_mem_iff_inv_mem_leftMulSet hgy y.subset_domFiber).mpr hxinv
    exact hinv ((mul_mor_eq y hyh hgh) ▸ hinv_y)

private lemma birgetRhodesRep_mul_comp_inv {g h : G} (hgh : 𝒢.Comp g h) :
    birgetRhodesRep 𝒢 K g * birgetRhodesRep 𝒢 K h * birgetRhodesRep 𝒢 K (𝒢.inv h) =
      birgetRhodesRep 𝒢 K (𝒢.mul g h hgh) * birgetRhodesRep 𝒢 K (𝒢.inv h) := by
  classical
  have hgh_inv : 𝒢.Comp (𝒢.mul g h hgh) (𝒢.inv h) :=
    𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_mul hgh, 𝒢.ran_inv])
  have hmul_cancel : 𝒢.mul (𝒢.mul g h hgh) (𝒢.inv h) hgh_inv = g :=
    Option.some.inj ((𝒢.mul?_eq_some hgh_inv).symm.trans (𝒢.mul?_mul_inv_right hgh))
  rw [birgetRhodesRep_mul_of_comp K hgh, birgetRhodesRep_mul_of_comp K hgh_inv,
    birgetRhodesRep, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzm : z.mor = 𝒢.inv h := (Finset.mem_filter.mp hz).2
  have hcomp_z : 𝒢.Comp (𝒢.mul g h hgh) z.mor := hzm.symm ▸ hgh_inv
  have hmul_z : 𝒢.mul (𝒢.mul g h hgh) z.mor hcomp_z = g :=
    (mul_mor_eq z hzm hgh_inv).trans hmul_cancel
  by_cases hinv_z : 𝒢.inv (𝒢.mul (𝒢.mul g h hgh) (𝒢.inv h) hgh_inv) ∈ z.subset
  · have hz_cond : z.mor = 𝒢.inv h ∧
        𝒢.inv (𝒢.mul (𝒢.mul g h hgh) (𝒢.inv h) hgh_inv) ∈ z.subset := ⟨hzm, hinv_z⟩
    rw [dite_eq_left_of_eq_true (eq_true hz_cond)]
    have hcomp_hz : 𝒢.Comp h z.mor :=
      𝒢.comp_iff_dom_eq_ran.mpr (by rw [hzm, 𝒢.ran_inv])
    have hmul_hz : 𝒢.mul h z.mor hcomp_hz = 𝒢.ran h := by
      have h1 : 𝒢.Comp h (𝒢.inv h) := 𝒢.comp_self_inv h
      exact (mul_mor_eq z hzm h1).trans (𝒢.mul_self_inv h)
    have hinv_hz : 𝒢.inv (𝒢.mul h z.mor hcomp_hz) ∈ z.subset := by
      rw [hmul_hz, 𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_ran h), ← 𝒢.dom_inv]
      exact hzm ▸ z.dom_mem
    let y₀ := leftTranslateElem (g := h) z hcomp_hz hinv_hz
    have hy₀_mor : y₀.mor = h := rfl
    have hy₀_inv_mul : 𝒢.inv (𝒢.mul g h hgh) ∈ y₀.subset := by
      have hinv_g : 𝒢.inv g ∈ z.subset := hmul_cancel ▸ hinv_z
      have hcomp_hg : 𝒢.Comp (𝒢.inv h) (𝒢.inv g) := 𝒢.comp_inv_iff.mpr hgh
      dsimp [y₀]
      rw [hzm]
      exact (mem_leftMulSet_iff_comp 𝒢).mpr
        ⟨𝒢.inv g, hinv_g, hcomp_hg, (𝒢.inv_mul hgh).symm⟩
    have hy₀_cond : y₀.mor = h ∧ 𝒢.inv (𝒢.mul g h hgh) ∈ y₀.subset :=
      ⟨hy₀_mor, hy₀_inv_mul⟩
    rw [Finset.sum_eq_single y₀]
    · rw [dite_eq_left_of_eq_true (eq_true hy₀_cond)]
      have hcomp_wy₀z : (birgetRhodes 𝒢).Comp
          (replaceMor (k := 𝒢.mul g h hgh) y₀
            (by rw [hy₀_cond.1, 𝒢.dom_mul hgh]) hy₀_cond.2)
          z :=
        birgetRhodes_comp_iff.mpr ⟨hcomp_z, rfl⟩
      rw [GroupoidAlgebra.of_mul_of_comp hcomp_wy₀z, birgetRhodes_mul]
      congr 1
      ext1
      · rfl
      · simp only [BirgetRhodesElem.mulElem, replaceMor_mor]
        exact mul_mor_eq z hzm hgh_inv
    · intro y hy hne
      have hym : y.mor = h := (Finset.mem_filter.mp hy).2
      by_cases hyc : y.mor = h ∧ 𝒢.inv (𝒢.mul g h hgh) ∈ y.subset
      · rw [dite_eq_left_of_eq_true (eq_true hyc)]
        apply GroupoidAlgebra.of_mul_of_not_comp
        intro hc
        apply hne
        exact BirgetRhodesElem.ext (birgetRhodes_comp_iff.mp hc).2 (hym.trans hy₀_mor.symm)
      · rw [dite_eq_right_of_eq_false (eq_false hyc), zero_mul]
    · intro hnotMem
      exact False.elim (hnotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀_mor⟩))
  · have hz_not : ¬ (z.mor = 𝒢.inv h ∧
        𝒢.inv (𝒢.mul (𝒢.mul g h hgh) (𝒢.inv h) hgh_inv) ∈ z.subset) := fun h' ↦ hinv_z h'.2
    rw [dite_eq_right_of_eq_false (eq_false hz_not)]
    apply Finset.sum_eq_zero
    intro y hy
    by_cases hyc : y.mor = h ∧ 𝒢.inv (𝒢.mul g h hgh) ∈ y.subset
    · rw [dite_eq_left_of_eq_true (eq_true hyc)]
      apply GroupoidAlgebra.of_mul_of_not_comp
      intro hc
      have hsub : y.subset = leftMulSet 𝒢 z.mor z.subset := (birgetRhodes_comp_iff.mp hc).2
      have hmem : 𝒢.inv (𝒢.mul g h hgh) ∈ leftMulSet 𝒢 (𝒢.inv h) z.subset :=
        hzm ▸ (hsub ▸ hyc.2)
      obtain ⟨b, hb, hhb, hmul_b⟩ := (mem_leftMulSet_iff_comp 𝒢).mp hmem
      have hcomp_hg : 𝒢.Comp (𝒢.inv h) (𝒢.inv g) := 𝒢.comp_inv_iff.mpr hgh
      have hleft := 𝒢.mul?_inv_mul_left hhb
      rw [hmul_b, 𝒢.inv_mul hgh] at hleft
      have hbg : b = 𝒢.inv g := Option.some.inj (hleft.symm.trans (𝒢.mul?_inv_mul_left hcomp_hg))
      exact hinv_z (hmul_cancel.symm ▸ (hbg ▸ hb))
    · rw [dite_eq_right_of_eq_false (eq_false hyc), zero_mul]

private lemma birgetRhodesRep_inv_mul_comp {g h : G} (hgh : 𝒢.Comp g h) :
    birgetRhodesRep 𝒢 K (𝒢.inv g) * birgetRhodesRep 𝒢 K g * birgetRhodesRep 𝒢 K h =
      birgetRhodesRep 𝒢 K (𝒢.inv g) * birgetRhodesRep 𝒢 K (𝒢.mul g h hgh) := by
  classical
  have hinv_gh : 𝒢.Comp (𝒢.inv g) (𝒢.mul g h hgh) :=
    𝒢.comp_iff_dom_eq_ran.mpr (by rw [𝒢.dom_inv, 𝒢.ran_mul hgh])
  have hmul_cancel : 𝒢.mul (𝒢.inv g) (𝒢.mul g h hgh) hinv_gh = h :=
    Option.some.inj ((𝒢.mul?_eq_some hinv_gh).symm.trans (𝒢.mul?_inv_mul_left hgh))
  have hlhs :
      birgetRhodesRep 𝒢 K (𝒢.inv g) * birgetRhodesRep 𝒢 K g * birgetRhodesRep 𝒢 K h =
        ∑ y ∈ Finset.univ.filter (fun y : BirgetRhodesElem 𝒢 ↦
            y.mor = h ∧ 𝒢.inv (𝒢.mul g h hgh) ∈ y.subset),
          GroupoidAlgebra.of (birgetRhodes 𝒢) K y := by
    rw [birgetRhodesRep_mul_of_comp K (𝒢.comp_inv_self g), birgetRhodesRep,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep :
        ∑ y ∈ Finset.univ.filter (fun y : BirgetRhodesElem 𝒢 ↦ y.mor = h),
          ∑ x ∈ Finset.univ.filter (fun x : BirgetRhodesElem 𝒢 ↦ x.mor = g),
            (if hx : x.mor = g ∧ 𝒢.inv (𝒢.mul (𝒢.inv g) g (𝒢.comp_inv_self g)) ∈ x.subset then
              GroupoidAlgebra.of (birgetRhodes 𝒢) K
                (replaceMor (k := 𝒢.mul (𝒢.inv g) g (𝒢.comp_inv_self g)) x
                  (by rw [hx.1, 𝒢.dom_mul (𝒢.comp_inv_self g)]) hx.2)
            else 0) * GroupoidAlgebra.of (birgetRhodes 𝒢) K y =
        ∑ y ∈ Finset.univ.filter (fun y : BirgetRhodesElem 𝒢 ↦ y.mor = h),
          if 𝒢.inv (𝒢.mul g h hgh) ∈ y.subset then
            GroupoidAlgebra.of (birgetRhodes 𝒢) K y
          else 0 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hym : y.mor = h := (Finset.mem_filter.mp hy).2
      have hgy : 𝒢.Comp g y.mor := hym.symm ▸ hgh
      by_cases hyinv : 𝒢.inv (𝒢.mul g h hgh) ∈ y.subset
      · simp only [hyinv, ↓reduceIte]
        have hyinv' : 𝒢.inv (𝒢.mul g y.mor hgy) ∈ y.subset :=
          (mul_mor_eq y hym hgh).symm ▸ hyinv
        let x₀ := leftTranslateElem y hgy hyinv'
        have hx₀_dom_inv : 𝒢.inv (𝒢.mul (𝒢.inv g) g (𝒢.comp_inv_self g)) ∈ x₀.subset := by
          rw [𝒢.mul_inv_self g, 𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_dom g)]
          exact x₀.dom_mem
        have hx₀_cond : x₀.mor = g ∧
            𝒢.inv (𝒢.mul (𝒢.inv g) g (𝒢.comp_inv_self g)) ∈ x₀.subset :=
          ⟨rfl, hx₀_dom_inv⟩
        rw [Finset.sum_eq_single x₀]
        · rw [dite_eq_left_of_eq_true (eq_true hx₀_cond)]
          have hcomp_wx₀y : (birgetRhodes 𝒢).Comp
              (replaceMor (k := 𝒢.mul (𝒢.inv g) g (𝒢.comp_inv_self g)) x₀
                (by rw [hx₀_cond.1, 𝒢.dom_mul (𝒢.comp_inv_self g)]) hx₀_cond.2)
              y := by
            refine birgetRhodes_comp_iff.mpr ⟨?_, rfl⟩
            rw [replaceMor_mor, 𝒢.mul_inv_self g, 𝒢.comp_iff_dom_eq_ran, 𝒢.dom_dom,
              hym, 𝒢.comp_iff_dom_eq_ran.mp hgh]
          rw [GroupoidAlgebra.of_mul_of_comp hcomp_wx₀y, birgetRhodes_mul]
          congr 1
          ext1
          · rfl
          · simp only [BirgetRhodesElem.mulElem, replaceMor_mor, 𝒢.mul_inv_self]
            exact 𝒢.mul_left_of_isIdentity (𝒢.isIdentity_dom g) _
        · intro x hx hne
          have hxm : x.mor = g := (Finset.mem_filter.mp hx).2
          by_cases hxc : x.mor = g ∧ 𝒢.inv (𝒢.mul (𝒢.inv g) g (𝒢.comp_inv_self g)) ∈ x.subset
          · rw [dite_eq_left_of_eq_true (eq_true hxc)]
            apply GroupoidAlgebra.of_mul_of_not_comp
            intro hc
            apply hne
            exact BirgetRhodesElem.ext (birgetRhodes_comp_iff.mp hc).2 hxm
          · rw [dite_eq_right_of_eq_false (eq_false hxc), zero_mul]
        · intro hnotMem
          exact False.elim (hnotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
      · simp only [hyinv, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro x hx
        have hxm : x.mor = g := (Finset.mem_filter.mp hx).2
        by_cases hxc : x.mor = g ∧ 𝒢.inv (𝒢.mul (𝒢.inv g) g (𝒢.comp_inv_self g)) ∈ x.subset
        · rw [dite_eq_left_of_eq_true (eq_true hxc)]
          apply GroupoidAlgebra.of_mul_of_not_comp
          intro hc
          have hsub : x.subset = leftMulSet 𝒢 y.mor y.subset := (birgetRhodes_comp_iff.mp hc).2
          have hxinv : 𝒢.inv g ∈ leftMulSet 𝒢 y.mor y.subset := hsub ▸ (hxm ▸ x.inv_mem)
          have hinv_y := (inv_mul_mem_iff_inv_mem_leftMulSet hgy y.subset_domFiber).mpr hxinv
          exact hyinv ((mul_mor_eq y hym hgh) ▸ hinv_y)
        · rw [dite_eq_right_of_eq_false (eq_false hxc), zero_mul]
    rw [hstep, ← Finset.sum_filter, Finset.filter_filter]
  have hrhs :
      birgetRhodesRep 𝒢 K (𝒢.inv g) * birgetRhodesRep 𝒢 K (𝒢.mul g h hgh) =
        ∑ w ∈ Finset.univ.filter (fun w : BirgetRhodesElem 𝒢 ↦
            w.mor = 𝒢.mul g h hgh ∧ 𝒢.inv h ∈ w.subset),
          if hw : w.mor = 𝒢.mul g h hgh ∧ 𝒢.inv h ∈ w.subset then
            GroupoidAlgebra.of (birgetRhodes 𝒢) K
              (replaceMor (k := h) w
                (by rw [hw.1, 𝒢.dom_mul hgh]) hw.2)
          else 0 := by
    rw [birgetRhodesRep_mul_of_comp K hinv_gh]
    have hfilt : Finset.univ.filter (fun w : BirgetRhodesElem 𝒢 ↦
        w.mor = 𝒢.mul g h hgh ∧ 𝒢.inv h ∈ w.subset) =
        (Finset.univ.filter (fun w : BirgetRhodesElem 𝒢 ↦ w.mor = 𝒢.mul g h hgh)).filter
          (fun w : BirgetRhodesElem 𝒢 ↦ 𝒢.inv h ∈ w.subset) := by
      ext w
      simp
    conv_rhs => rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwm : w.mor = 𝒢.mul g h hgh := (Finset.mem_filter.mp hw).2
    by_cases hwinv : 𝒢.inv h ∈ w.subset
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hwm, hmul_cancel.symm ▸ hwinv⟩)]
      simp only [hwm, hwinv, and_self, ↓reduceIte]
      congr 1
      exact BirgetRhodesElem.ext rfl hmul_cancel
    · rw [dite_eq_right_of_eq_false (eq_false fun h' ↦ hwinv (hmul_cancel ▸ h'.2))]
      simp [hwinv]
  rw [hlhs, hrhs]
  refine Finset.sum_bij
    (fun y hy ↦
      replaceMor (k := 𝒢.mul g h hgh) y
        (by rw [(Finset.mem_filter.mp hy).2.1, 𝒢.dom_mul hgh])
        (Finset.mem_filter.mp hy).2.2)
    (fun y hy ↦ by
      obtain ⟨_, hym, hyinv⟩ := Finset.mem_filter.mp hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, rfl, ?_⟩
      dsimp [replaceMor]
      exact hym ▸ y.inv_mem)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ by
      obtain ⟨_, hym₁, _⟩ := Finset.mem_filter.mp hy₁
      obtain ⟨_, hym₂, _⟩ := Finset.mem_filter.mp hy₂
      exact BirgetRhodesElem.ext (BirgetRhodesElem.ext_iff.mp heq).1 (hym₁.trans hym₂.symm))
    (fun w hw ↦ by
      obtain ⟨_, hwm, hwinv⟩ := Finset.mem_filter.mp hw
      let y := replaceMor (k := h) w (by rw [hwm, 𝒢.dom_mul hgh]) hwinv
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, ?_⟩
      · dsimp [y, replaceMor]
        exact hwm ▸ w.inv_mem
      · ext1
        · rfl
        · dsimp [y, replaceMor]
          exact hwm.symm)
    (fun y hy ↦ by
      obtain ⟨_, hym, hyinv⟩ := Finset.mem_filter.mp hy
      have hw_cond :
          (replaceMor (k := 𝒢.mul g h hgh) y (by rw [hym, 𝒢.dom_mul hgh]) hyinv).mor =
            𝒢.mul g h hgh ∧
          𝒢.inv h ∈
            (replaceMor (k := 𝒢.mul g h hgh) y (by rw [hym, 𝒢.dom_mul hgh]) hyinv).subset :=
        ⟨rfl, hym ▸ y.inv_mem⟩
      rw [dite_eq_left_of_eq_true (eq_true hw_cond)]
      congr 1
      ext1
      · rfl
      · dsimp [replaceMor]
        exact hym)

private lemma birgetRhodesRep_mul_inv_mul (g : G) :
    birgetRhodesRep 𝒢 K g * birgetRhodesRep 𝒢 K (𝒢.inv g) * birgetRhodesRep 𝒢 K g =
      birgetRhodesRep 𝒢 K g := by
  classical
  rw [birgetRhodesRep_mul_of_comp K (𝒢.comp_self_inv g), birgetRhodesRep,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxm : x.mor = g := (Finset.mem_filter.mp hx).2
  let z₀ := BirgetRhodesElem.invElem x
  have hz₀_mor : z₀.mor = 𝒢.inv g := by
    dsimp [z₀]
    rw [hxm]
  have hz₀_ran : 𝒢.inv (𝒢.mul g (𝒢.inv g) (𝒢.comp_self_inv g)) ∈ z₀.subset := by
    rw [𝒢.mul_self_inv g, 𝒢.inv_eq_of_isIdentity (𝒢.isIdentity_ran g), ← 𝒢.dom_inv]
    exact hz₀_mor ▸ z₀.dom_mem
  have hz₀_cond : z₀.mor = 𝒢.inv g ∧
      𝒢.inv (𝒢.mul g (𝒢.inv g) (𝒢.comp_self_inv g)) ∈ z₀.subset :=
    ⟨hz₀_mor, hz₀_ran⟩
  rw [Finset.sum_eq_single z₀]
  · rw [dite_eq_left_of_eq_true (eq_true hz₀_cond)]
    have hcomp_wz₀x : (birgetRhodes 𝒢).Comp
        (replaceMor (k := 𝒢.mul g (𝒢.inv g) (𝒢.comp_self_inv g)) z₀
          (by rw [hz₀_cond.1, 𝒢.dom_mul (𝒢.comp_self_inv g)]) hz₀_cond.2)
        x := by
      refine birgetRhodes_comp_iff.mpr ⟨?_, rfl⟩
      rw [replaceMor_mor, 𝒢.mul_self_inv g, 𝒢.comp_iff_dom_eq_ran, 𝒢.dom_ran, hxm]
    rw [GroupoidAlgebra.of_mul_of_comp hcomp_wz₀x, birgetRhodes_mul]
    congr 1
    ext1
    · rfl
    · simp only [BirgetRhodesElem.mulElem, replaceMor_mor, 𝒢.mul_self_inv]
      exact 𝒢.mul_left_of_isIdentity (𝒢.isIdentity_ran g) _
  · intro z hz hne
    have hzm : z.mor = 𝒢.inv g := (Finset.mem_filter.mp hz).2
    by_cases hzc : z.mor = 𝒢.inv g ∧
        𝒢.inv (𝒢.mul g (𝒢.inv g) (𝒢.comp_self_inv g)) ∈ z.subset
    · rw [dite_eq_left_of_eq_true (eq_true hzc)]
      apply GroupoidAlgebra.of_mul_of_not_comp
      intro hc
      apply hne
      exact BirgetRhodesElem.ext (birgetRhodes_comp_iff.mp hc).2 (hzm.trans hz₀_mor.symm)
    · rw [dite_eq_right_of_eq_false (eq_false hzc), zero_mul]
  · intro hnotMem
    exact False.elim (hnotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀_mor⟩))

private lemma birgetRhodesRep_sum_identities [Fintype 𝒢.identities]
    [Fintype (birgetRhodes 𝒢).identities] :
    ∑ e : 𝒢.identities, birgetRhodesRep 𝒢 K e.1 = 1 := by
  classical
  rw [GroupoidAlgebra.one_def]
  simp only [birgetRhodesRep]
  rw [← Finset.sum_biUnion]
  · symm
    refine Finset.sum_bij (fun z _ ↦ z.1)
      (fun z _ ↦ by
        rw [Finset.mem_biUnion]
        refine ⟨⟨z.1.mor, birgetRhodes_isIdentity_iff.mp z.2⟩, Finset.mem_univ _, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun z₁ _ z₂ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        obtain ⟨e, _, hxe⟩ := Finset.mem_biUnion.mp hx
        have hxm : x.mor = e.1 := (Finset.mem_filter.mp hxe).2
        exact ⟨⟨x, birgetRhodes_isIdentity_iff.mpr (hxm.symm ▸ e.2)⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · intro e₁ _ e₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne (Subtype.ext ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))

private lemma birgetRhodesRep_mul_of_isIdentity_ne {e f : G}
    (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f) (hne : e ≠ f) :
    birgetRhodesRep 𝒢 K e * birgetRhodesRep 𝒢 K f = 0 := by
  classical
  rw [birgetRhodesRep, birgetRhodesRep, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro y hy
  have hxe : x.mor = e := (Finset.mem_filter.mp hx).2
  have hyf : y.mor = f := (Finset.mem_filter.mp hy).2
  have hx_id : (birgetRhodes 𝒢).IsIdentity x := birgetRhodes_isIdentity_iff.mpr (hxe ▸ he)
  have hy_id : (birgetRhodes 𝒢).IsIdentity y := birgetRhodes_isIdentity_iff.mpr (hyf ▸ hf)
  have hxy : x ≠ y := fun h ↦ hne (hxe.symm.trans ((congrArg BirgetRhodesElem.mor h).trans hyf))
  exact GroupoidAlgebra.of_isIdentity_mul_of_ne hx_id hy_id hxy

end CanonicalPartialRep

section MainLemma

variable {G : Type u} (𝒢 : PartialGroupoid G) [Fintype G] [Fintype 𝒢.identities]
  [Fintype (birgetRhodes 𝒢).identities]
variable (K : Type v) [CommRing K]

/-- The canonical map `λ : G → K𝒢^{BR}` given by `λ(g) = ∑_{d(g), g⁻¹ ∈ A ⊆ Y_g} (A, g)` is a
partial groupoid representation of `𝒢`. -/
theorem isPartialRep_birgetRhodesRep :
    IsPartialRep 𝒢 (birgetRhodesRep 𝒢 K) where
  mul_comp_inv _ _ hgh := birgetRhodesRep_mul_comp_inv K hgh
  inv_mul_comp _ _ hgh := birgetRhodesRep_inv_mul_comp K hgh
  mul_inv_mul g := birgetRhodesRep_mul_inv_mul K g
  sum_identities :=
    ((@birgetRhodesRep_sum_identities G 𝒢 _ K _ _ _).trans
      (GroupoidAlgebra.one_def (R := K))).trans
      (GroupoidAlgebra.one_def (R := K)).symm
  mul_of_isIdentity_ne _ _ he hf hne := birgetRhodesRep_mul_of_isIdentity_ne K he hf hne

end MainLemma

end Papers.arxiv_2304_00191
