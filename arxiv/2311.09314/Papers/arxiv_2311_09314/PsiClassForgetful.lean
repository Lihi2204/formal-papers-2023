module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.PsiClassPullbacks

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Forgetful Color Pullbacks, Projection Formula, and Strictly Nested Intersections

Formalizes the forgetful Chow-ring pullback `forgetColorPull`, the projection formula and inductive
degree reduction (`eq:induction`), Proposition 6.5 (`prop:strict`), and Remark 6.6 of Section 6.2
of Clader, Damiolini, Eur, Huang, and Li, *Multimatroids and Rational Curves with Cyclic Action*
(`arXiv:2311.09314`, compiled source `CDEHLV2.tex`).

## Main declarations

- `subColor`, `subColored`, `mem_subColored_iff`, `forgetColor`, `restrictColored`,
  `mem_restrictColored_iff`, `isColored_map_subtype_sub`, `hfibSub`, `hfibForget`,
  `extendWeight_sum_fiber`.
- `forgetColorPull`, `forgetColorPull_rayClass`, `forgetColorPull_hClass`,
  `card_forgetColor_succ`, `coloredDeg_hClass_singleton_mul_forgetColorPull`,
  `prod_hClass_finset_mem_piece`, `prod_hClass_fin_mem_piece`,
  `coloredDeg_prod_hClass_eq_induction` (`eq:induction`).
- `coloredDeg_prod_hClass_of_strictMono`, `coloredDeg_maxChain_hClass`
  (`prop:strict`, Remark 6.6).

## Formalization Notes

See `ColoredFan.lean` and `ColoredChow.lean` for the standing Section 2 assumption
`∀ i, 2 ≤ (fiber π i).card`.
-/

public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan

section ForgetColorInduction

variable {E ι : Type}

private lemma dite_of_pos {P : Prop} [Decidable P] {α : Type*} (f : P → α) (b : α) (h : P) :
    (if h' : P then f h' else b) = f h := by split_ifs; rfl

private lemma mul_prod_eq_of_mul_eq {α R : Type*} [CommRing R] (c : R) (f g : α → R)
    (h : ∀ a, c * f a = c * g a) (s : Finset α) :
    c * ∏ a ∈ s, f a = c * ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← mul_assoc, h a,
      mul_assoc, mul_left_comm, ih, ← mul_left_comm, ← mul_assoc]

/-- Restriction of `π : E → ι` to colors satisfying a predicate `p : ι → Prop`. -/
abbrev subColor (π : E → ι) (p : ι → Prop) : {e : E // p (π e)} → {i : ι // p i} :=
  fun e ↦ ⟨π e.1, e.2⟩

/-- Restrict a `π`-colored subset to `{e : E // p (π e)}`. -/
def subColored [Fintype E] [DecidableEq E] (π : E → ι) (p : ι → Prop) [DecidablePred p]
    (S : ColoredFinset π) : ColoredFinset (subColor π p) :=
  ⟨Finset.univ.filter fun e : {e : E // p (π e)} ↦ e.1 ∈ S.1, fun _ hx _ hy hxy ↦
    Subtype.ext (S.isColored (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (congrArg Subtype.val hxy))⟩

@[simp] theorem mem_subColored_iff [Fintype E] [DecidableEq E] (π : E → ι) (p : ι → Prop)
    [DecidablePred p] (S : ColoredFinset π) (e : {e : E // p (π e)}) :
    e ∈ (subColored π p S).1 ↔ e.1 ∈ S.1 := by
  change e ∈ Finset.univ.filter (fun x : {e : E // p (π e)} ↦ x.1 ∈ S.1) ↔ _; simp

/-- Color projection obtained by forgetting color `k : ι`. -/
abbrev forgetColor (π : E → ι) (k : ι) : {e : E // π e ≠ k} → {i : ι // i ≠ k} :=
  fun e ↦ ⟨π e.1, e.2⟩

/-- Restrict a `π`-colored subset to `{e : E // π e ≠ k}`. -/
def restrictColored [Fintype E] [DecidableEq E] [DecidableEq ι] (π : E → ι) (k : ι)
    (S : ColoredFinset π) : ColoredFinset (forgetColor π k) :=
  ⟨Finset.univ.filter fun e : {e : E // π e ≠ k} ↦ e.1 ∈ S.1, fun _ hx _ hy hxy ↦
    Subtype.ext (S.isColored (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (congrArg Subtype.val hxy))⟩

@[simp] theorem mem_restrictColored_iff [Fintype E] [DecidableEq E] [DecidableEq ι] (π : E → ι)
    (k : ι) (S : ColoredFinset π) (e : {e : E // π e ≠ k}) :
    e ∈ (restrictColored π k S).1 ↔ e.1 ∈ S.1 := by
  change e ∈ Finset.univ.filter (fun x : {e : E // π e ≠ k} ↦ x.1 ∈ S.1) ↔ _; simp

/-- Lifting a colored subset of `{e : E // p (π e)}` to `E` preserves coloredness. -/
theorem isColored_map_subtype_sub {π : E → ι} {p : ι → Prop}
    (S' : ColoredFinset (fun e : {e : E // p (π e)} ↦ (⟨π e.1, e.2⟩ : {i : ι // p i}))) :
    IsColored π (S'.1.map (.subtype _)) := fun _ hx _ hy hπ ↦ by
  obtain ⟨_, hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨_, hy', rfl⟩ := Finset.mem_map.mp hy
  exact congrArg Subtype.val (S'.isColored hx' hy' (Subtype.ext hπ))

/-- Every fiber of `subColor π p` has cardinality at least `2` when `π` does. -/
theorem hfibSub [Fintype E] [DecidableEq ι] (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (p : ι → Prop) [DecidablePred p] :
    ∀ i : {i : ι // p i}, 2 ≤ (fiber (subColor π p) i).card := fun i ↦ by
  rw [Finset.card_nbij Subtype.val
    (fun _ he ↦ by
      rw [Finset.mem_coe, mem_fiber (π := subColor π p)] at he
      rw [Finset.mem_coe, mem_fiber (π := π)]
      exact congrArg Subtype.val he)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ by
      rw [Finset.mem_coe, mem_fiber (π := π)] at he
      exact ⟨⟨e, he ▸ i.2⟩,
        by rw [Finset.mem_coe, mem_fiber (π := subColor π p)]; exact Subtype.ext he, rfl⟩]
  exact hfib i.1

/-- Every fiber of `forgetColor π k` has cardinality at least `2`. -/
theorem hfibForget [Fintype E] [DecidableEq ι] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (k : ι) : ∀ i : {i : ι // i ≠ k}, 2 ≤ (fiber (forgetColor π k) i).card :=
  hfibSub π hfib (· ≠ k)

/-- Zero-extension of a zero-sum fiber weight from `subColor π p` to `π`. -/
theorem extendWeight_sum_fiber [Fintype E] [DecidableEq ι] (π : E → ι) (p : ι → Prop)
    [DecidablePred p] (w' : {e : E // p (π e)} → ℝ)
    (hw' : ∀ i : {i : ι // p i}, ∑ e ∈ fiber (subColor π p) i, w' e = 0) :
    ∀ i : ι, ∑ e ∈ fiber π i, (if h : p (π e) then w' ⟨e, h⟩ else 0) = 0 := fun i ↦ by
  by_cases hi : p i
  · rw [← hw' ⟨i, hi⟩]
    refine (Finset.sum_nbij Subtype.val
      (fun _ he ↦ by
        rw [mem_fiber (π := subColor π p)] at he
        rw [mem_fiber (π := π)]
        exact congrArg Subtype.val he)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ by
        rw [Finset.mem_coe, mem_fiber (π := π)] at he
        exact ⟨⟨e, he.symm ▸ hi⟩,
          Finset.mem_coe.mpr (mem_fiber (π := subColor π p) |>.mpr (Subtype.ext he)), rfl⟩)
      fun e _ ↦ by simp [e.2]).symm
  · exact Finset.sum_eq_zero fun e he ↦ by simp [(mem_fiber.mp he).symm ▸ hi]

private def liftForgetColored {π : E → ι} {k : ι}
    (R' : NonemptyColored (forgetColor π k)) : NonemptyColored π :=
  ⟨⟨R'.1.1.map (.subtype _), isColored_map_subtype_sub (p := (· ≠ k)) R'.1⟩, R'.2.map⟩

private lemma liftForgetColored_inj {π : E → ι}
    {k : ι} : Function.Injective (liftForgetColored (π := π) (k := k)) := fun _ _ hEq ↦
  Subtype.ext (ColoredFinset.ext (Finset.map_injective (.subtype _)
    (congrArg (fun R : NonemptyColored π ↦ R.1.1) hEq)))

private lemma mem_liftForgetColored_ne {π : E → ι}
    {k : ι} {R' : NonemptyColored (forgetColor π k)} {e : E}
    (he : e ∈ (liftForgetColored R').1.1) : π e ≠ k := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he; exact x.2

private lemma set_ssubset_coe_image_to_finset [DecidableEq ι] (π : E → ι)
    {A B : Finset E} (h : π '' (A : Set E) ⊂ π '' (B : Set E)) : A.image π ⊂ B.image π :=
  Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.coe_subset.mp (by rw [Finset.coe_image, Finset.coe_image]; exact h.le),
      fun hEq ↦ h.ne (by rw [← Finset.coe_image, ← Finset.coe_image, hEq])⟩

variable [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

private noncomputable abbrev FFan (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (k : ι) :=
  coloredFan (forgetColor π k) (hfibForget π hfib k)

/-- Forgetful Chow-ring pullback `φ^* : A^*(Σ^{π'}) →ₐ[ℝ] A^*(Σ^π)` forgetting color `k`. -/
noncomputable def forgetColorPull (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (k : ι) :
    (coloredFan (forgetColor π k) (hfibForget π hfib k)).ChowRing →ₐ[ℝ]
      (coloredFan π hfib).ChowRing :=
  (coloredFan (forgetColor π k) (hfibForget π hfib k)).liftChowHom
    (fun R' ↦ ∑ R : NonemptyColored π with
        R.1.1.filter (fun e ↦ π e ≠ k) = R'.1.1.map (.subtype _),
      (coloredFan π hfib).rayClass R)
    (fun τ' hτ' ↦ by
      rw [mem_coloredFan_cones_iff, isColoredChain_iff] at hτ'; push Not at hτ'
      obtain ⟨R₁', hR₁', R₂', hR₂', h12, h21⟩ := hτ'
      refine prod_eq_zero_of_pair hR₁' hR₂' (fun h ↦ h12 (h ▸ le_rfl)) ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun R₁ hR₁ ↦ Finset.sum_eq_zero fun R₂ hR₂ ↦ ?_
      have h1' := (Finset.mem_filter.mp hR₁).2
      have h2' := (Finset.mem_filter.mp hR₂).2
      exact rayClass_mul_eq_zero_of_incomp π hfib fun hcomp ↦ hcomp.elim
        (fun h ↦ h12 <| Finset.map_subset_map.mp (h1' ▸ h2' ▸ Finset.filter_subset_filter _ h))
        (fun h ↦ h21 <| Finset.map_subset_map.mp (h2' ▸ h1' ▸ Finset.filter_subset_filter _ h)))
    (fun f' hf' ↦ by
      obtain ⟨w', hw', hf'_eq⟩ := (mem_coloredFan_linForms_iff _ _ f').mp hf'
      let w : E → ℝ := fun e ↦ if h : π e ≠ k then w' ⟨e, h⟩ else 0
      let g : NonemptyColored π → Finset {e : E // π e ≠ k} :=
        fun R ↦ Finset.univ.filter fun e : {e : E // π e ≠ k} ↦ e.1 ∈ R.1.1
      have hterm : ∀ (R' : NonemptyColored (forgetColor π k)) (R : NonemptyColored π),
          g R = R'.1.1 → f' R' = ∑ e ∈ R.1.1, w e := fun R' R hR ↦ by
        rw [hf'_eq R']; symm
        rw [← Finset.sum_filter_add_sum_filter_not R.1.1 (fun e ↦ π e ≠ k),
          Finset.sum_eq_zero (s := R.1.1.filter fun e ↦ ¬ (π e ≠ k)) fun e he ↦
            dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp he).2,
          add_zero, (filter_eq_map_subtype_iff (fun e ↦ π e ≠ k) R.1.1 R'.1.1).mpr hR,
          Finset.sum_map]
        exact Finset.sum_congr rfl fun e' _ ↦
          dite_of_pos (fun h : π e'.1 ≠ k ↦ w' ⟨e'.1, h⟩) 0 e'.2
      simp_rw [filter_eq_map_subtype_iff, Finset.smul_sum]
      have hrep : (∑ R' : NonemptyColored (forgetColor π k),
            ∑ R : NonemptyColored π with g R = R'.1.1, f' R' • (coloredFan π hfib).rayClass R) =
          ∑ R' : NonemptyColored (forgetColor π k) with (fun T ↦ T.Nonempty) R'.1.1,
            ∑ R : NonemptyColored π with g R = R'.1.1,
              (∑ e ∈ R.1.1, w e) • (coloredFan π hfib).rayClass R :=
        Finset.sum_congr (by ext R'; simp [R'.2]) fun R' _ ↦
          Finset.sum_congr rfl fun R hR ↦ by rw [hterm R' R (Finset.mem_filter.mp hR).2]
      rw [hrep, sum_fiber_preimage (fun R' : NonemptyColored (forgetColor π k) ↦ R'.1.1)
        (fun _ _ h ↦ Subtype.ext (ColoredFinset.ext h)) Finset.Nonempty g
        (fun R hR ↦ ⟨⟨subColored π (· ≠ k) R.1, hR⟩, rfl⟩),
        show (∑ R : NonemptyColored π with (g R).Nonempty,
            (∑ e ∈ R.1.1, w e) • (coloredFan π hfib).rayClass R) =
          ∑ R : NonemptyColored π, (∑ e ∈ R.1.1, w e) • (coloredFan π hfib).rayClass R from by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun R _ hnot ↦ ?_
        have hne : ¬ (g R).Nonempty :=
          fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [Finset.sum_eq_zero fun e he ↦ dite_eq_right_iff.mpr fun h ↦
          absurd ⟨⟨e, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩ hne, zero_smul]]
      exact (coloredFan π hfib).sum_smul_rayClass_eq_zero
        ((mem_coloredFan_linForms_iff π hfib _).mpr
          ⟨w, extendWeight_sum_fiber π (· ≠ k) w' hw', fun _ ↦ rfl⟩))

@[simp] theorem forgetColorPull_rayClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (k : ι) (R' : NonemptyColored (forgetColor π k)) :
    forgetColorPull π hfib k ((coloredFan (forgetColor π k) (hfibForget π hfib k)).rayClass R') =
      ∑ R : NonemptyColored π with R.1.1.filter (fun e ↦ π e ≠ k) = R'.1.1.map (.subtype _),
        (coloredFan π hfib).rayClass R :=
  (coloredFan (forgetColor π k) (hfibForget π hfib k)).liftChowHom_rayClass _ _ _ R'

/-- Pullback of `h_{S'}` under `forgetColorPull`: `φ^*(h_{S'}) = h_{S'}` (`S'` viewed in `E`). -/
theorem forgetColorPull_hClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (k : ι) (S' : ColoredFinset (forgetColor π k)) :
    forgetColorPull π hfib k (hClass (forgetColor π k) (hfibForget π hfib k) S') =
      hClass π hfib ⟨S'.1.map (.subtype _), isColored_map_subtype_sub (p := (· ≠ k)) S'⟩ := by
  rw [hClass_eq_sum, map_sum, hClass_eq_sum]
  simp_rw [forgetColorPull_rayClass, filter_eq_map_subtype_iff]
  rw [sum_fiber_preimage (fun R' : NonemptyColored (forgetColor π k) ↦ R'.1.1)
    (fun _ _ h ↦ Subtype.ext (ColoredFinset.ext h)) (fun T ↦ (T ∩ S'.1).Nonempty) _
    (fun R hR ↦ ⟨⟨subColored π (· ≠ k) R.1, hR.mono Finset.inter_subset_left⟩, rfl⟩)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp
    (Finset.mem_inter.mp hx).1).2, Finset.mem_map.mpr ⟨x, (Finset.mem_inter.mp hx).2, rfl⟩⟩⟩,
    fun ⟨e, he⟩ ↦ ?_⟩
  obtain ⟨heR, heS⟩ := Finset.mem_inter.mp he; obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp heS
  exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, hxS⟩⟩

private lemma algHom_mem_piece {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (φ : S₁.ChowRing →ₐ[ℝ] S₂.ChowRing) (hray : ∀ v : V₁, φ (S₁.rayClass v) ∈ S₂.piece 1)
    {d : ℕ} {x : S₁.ChowRing} (hx : x ∈ S₁.piece d) : φ x ∈ S₂.piece d := by
  rw [S₁.piece_eq_span_coneMonomial d] at hx
  refine Submodule.span_induction (fun _ ⟨σ, _, hc, hEq⟩ ↦ ?_)
    (by rw [map_zero]; exact (S₂.piece d).zero_mem)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (S₂.piece d).add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact (S₂.piece d).smul_mem c ha) hx
  rw [hEq, ← hc, SimplicialFan.coneMonomial_def, map_prod]
  have hmem : ∀ s : Finset V₁, ∏ v ∈ s, φ (S₁.rayClass v) ∈ S₂.piece s.card := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using (SetLike.GradedOne.one_mem : (1 : S₂.ChowRing) ∈ S₂.piece 0)
    | insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.card_insert_of_notMem hv, add_comm]
      exact SetLike.GradedMul.mul_mem (hray v) ih
  exact hmem σ

private lemma forgetColorPull_mem_piece (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (k : ι) {d : ℕ} {z : (FFan π hfib k).ChowRing} (hz : z ∈ (FFan π hfib k).piece d) :
    forgetColorPull π hfib k z ∈ (coloredFan π hfib).piece d :=
  algHom_mem_piece (forgetColorPull π hfib k) (fun R' ↦ by
    rw [forgetColorPull_rayClass]
    exact Submodule.sum_mem _ fun R _ ↦ (coloredFan π hfib).rayClass_mem_one R) hz

omit [Fintype E] [DecidableEq E] in
/-- Removing one color reduces the cardinality of `ι` by `1`. -/
theorem card_forgetColor_succ (k : ι) :
    1 + Fintype.card {i : ι // i ≠ k} = Fintype.card ι := by
  have h := (Fintype.card_congr (Equiv.sumCompl (fun i : ι ↦ i = k))).symm
  rw [Fintype.card_sum, Fintype.card_subtype_eq] at h; exact h.symm

private lemma hClass_singleton_mul_forgetColorPull_rayClass (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (e₀ : E)
    (R' : NonemptyColored (forgetColor π (π e₀))) :
    hClass π hfib (ColoredFinset.singleton π e₀) *
        forgetColorPull π hfib (π e₀) ((FFan π hfib (π e₀)).rayClass R') =
      hClass π hfib (ColoredFinset.singleton π e₀) *
        (coloredFan π hfib).rayClass (liftForgetColored R') := by
  rw [forgetColorPull_rayClass, Finset.mul_sum]
  refine Finset.sum_eq_single (liftForgetColored R') (fun R hR hne ↦ ?_) (fun hnot ↦ ?_)
  · by_cases hk : ∃ x ∈ R.1.1, π x = π e₀
    · obtain ⟨x, hx, hπ⟩ := hk
      exact hClass_singleton_mul_rayClass_eq_zero π hfib hx hπ
    · push Not at hk
      exact absurd (Subtype.ext (ColoredFinset.ext
        ((Finset.filter_true_of_mem hk) ▸ (Finset.mem_filter.mp hR).2))) hne
  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (liftForgetColored R'),
      Finset.filter_true_of_mem fun _ he ↦ mem_liftForgetColored_ne he⟩) hnot

private lemma coloredDeg_hClass_singleton_mul_forgetColorPull_cone (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (e₀ : E)
    {σ' : Finset (NonemptyColored (forgetColor π (π e₀)))}
    (hσ' : σ' ∈ (FFan π hfib (π e₀)).cones)
    (hcard' : σ'.card = Fintype.card {i : ι // i ≠ π e₀}) :
    coloredDeg π hfib ⟨hClass π hfib (ColoredFinset.singleton π e₀) *
          forgetColorPull π hfib (π e₀) ((FFan π hfib (π e₀)).coneMonomial σ'), by
        have hm := SetLike.GradedMul.mul_mem
          (hClass_mem_piece_one π hfib (ColoredFinset.singleton π e₀))
          (forgetColorPull_mem_piece π hfib (π e₀)
            (hcard' ▸ (FFan π hfib (π e₀)).coneMonomial_mem_piece σ'))
        rwa [card_forgetColor_succ (π e₀)] at hm⟩ = 1 := by
  by_cases hne : σ'.Nonempty
  · have hprod_cone : hClass π hfib (ColoredFinset.singleton π e₀) *
          forgetColorPull π hfib (π e₀) ((FFan π hfib (π e₀)).coneMonomial σ') =
        hClass π hfib (ColoredFinset.singleton π e₀) *
          ∏ R' ∈ σ', (coloredFan π hfib).rayClass (liftForgetColored R') := by
      rw [SimplicialFan.coneMonomial_def, map_prod]
      exact mul_prod_eq_of_mul_eq _ _ _
        (hClass_singleton_mul_forgetColorPull_rayClass π hfib e₀) σ'
    have hch' := (mem_coloredFan_cones_iff (forgetColor π (π e₀)) _).mp hσ'
    obtain ⟨M', hM'σ, hM'max⟩ := hch'.exists_max_of_nonempty hne
    obtain ⟨N', ⟨hN'σ, hN'c⟩, _⟩ := existsUnique_mem_card_of_mem_maxChains
      (mem_maxChains_iff.mpr ⟨hch', hcard'⟩) (hcard' ▸ hne.card_pos) le_rfl
    have hM'c : M'.1.1.card = Fintype.card {i : ι // i ≠ π e₀} :=
      le_antisymm M'.card_le (hN'c ▸ Finset.card_le_card (hM'max N' hN'σ))
    have he₀_not : e₀ ∉ (liftForgetColored M').1.1 := fun hm ↦ mem_liftForgetColored_ne hm rfl
    obtain ⟨U₀, hU0_coe⟩ : ∃ U₀ : NonemptyColored π,
        U₀.1.1 = insert e₀ (liftForgetColored M').1.1 :=
      ⟨⟨⟨insert e₀ (liftForgetColored M').1.1,
        ((liftForgetColored M').1.isColored.insert_iff_of_notMem he₀_not).mpr
          fun _ hx hpx ↦ mem_liftForgetColored_ne hx hpx⟩, Finset.insert_nonempty e₀ _⟩, rfl⟩
    have hU0_card : U₀.1.1.card = Fintype.card ι := by
      rw [hU0_coe, Finset.card_insert_of_notMem he₀_not,
        show (liftForgetColored M').1.1 = M'.1.1.map (.subtype _) from rfl,
        Finset.card_map, hM'c]
      have := card_forgetColor_succ (π e₀); omega
    have hM'eq : hClass π hfib (ColoredFinset.singleton π e₀) *
          (coloredFan π hfib).rayClass (liftForgetColored M') =
        (coloredFan π hfib).rayClass U₀ * (coloredFan π hfib).rayClass (liftForgetColored M') := by
      rw [hClass_singleton_eq_sum, Finset.sum_mul]
      refine Finset.sum_eq_single U₀ (fun U hU hneU ↦ ?_) (fun h ↦ absurd
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU0_coe ▸ Finset.mem_insert_self _ _⟩) h)
      have he₀U : e₀ ∈ U.1.1 := (Finset.mem_filter.mp hU).2
      refine rayClass_mul_eq_zero_of_incomp π hfib fun hcomp ↦ hcomp.elim
        (fun hUM ↦ he₀_not (hUM he₀U))
        (fun hMU ↦ hneU (Subtype.ext <| ColoredFinset.ext <| Finset.eq_of_subset_of_card_le
          (hU0_coe ▸ Finset.insert_subset he₀U hMU) (by rw [hU0_card]; exact U.card_le)).symm)
    have hU0_not : U₀ ∉ σ'.map ⟨liftForgetColored, liftForgetColored_inj⟩ := by
      intro hm; obtain ⟨R', _, hEq⟩ := Finset.mem_map.mp hm
      have hc := congrArg (fun S : NonemptyColored π ↦ S.1.1.card) hEq
      change (R'.1.1.map (.subtype _)).card = U₀.1.1.card at hc
      rw [Finset.card_map, hU0_card] at hc
      have := R'.card_le; have := card_forgetColor_succ (π e₀); omega
    have hchain :
        IsColoredChain π (insert U₀ (σ'.map ⟨liftForgetColored, liftForgetColored_inj⟩)) := by
      intro A hA B hB
      rcases Finset.mem_insert.mp hA with rfl | hA' <;>
        rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Or.inl le_rfl
      · obtain ⟨R', hR', rfl⟩ := Finset.mem_map.mp hB'
        exact Or.inr <| (Finset.map_subset_map.mpr (hM'max R' hR')).trans
          (hU0_coe ▸ Finset.subset_insert _ _)
      · obtain ⟨R', hR', rfl⟩ := Finset.mem_map.mp hA'
        exact Or.inl <| (Finset.map_subset_map.mpr (hM'max R' hR')).trans
          (hU0_coe ▸ Finset.subset_insert _ _)
      · obtain ⟨R₁', hR₁', rfl⟩ := Finset.mem_map.mp hA'
        obtain ⟨R₂', hR₂', rfl⟩ := Finset.mem_map.mp hB'
        exact (hch' R₁' hR₁' R₂' hR₂').imp Finset.map_subset_map.mpr Finset.map_subset_map.mpr
    have hcone_eq : hClass π hfib (ColoredFinset.singleton π e₀) *
          forgetColorPull π hfib (π e₀) ((FFan π hfib (π e₀)).coneMonomial σ') =
        (coloredFan π hfib).coneMonomial
          (insert U₀ (σ'.map ⟨liftForgetColored, liftForgetColored_inj⟩)) := by
      rw [hprod_cone, ← Finset.mul_prod_erase σ'
          (fun R' ↦ (coloredFan π hfib).rayClass (liftForgetColored R')) hM'σ,
        ← mul_assoc, hM'eq, mul_assoc, Finset.mul_prod_erase σ'
          (fun R' ↦ (coloredFan π hfib).rayClass (liftForgetColored R')) hM'σ,
        (coloredFan π hfib).coneMonomial_insert hU0_not,
        (coloredFan π hfib).coneMonomial_def, Finset.prod_map]; rfl
    exact (congrArg (coloredDeg π hfib) (Subtype.ext hcone_eq)).trans
      (coloredDeg_coneMonomial π hfib hchain (by
        rw [Finset.card_insert_of_notMem hU0_not, Finset.card_map, hcard']
        have := card_forgetColor_succ (π e₀); omega))
  · have hσ0 : σ' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne; subst hσ0
    have hcard_eq1 : Fintype.card ι = 1 := by
      rw [Finset.card_empty] at hcard'; have := card_forgetColor_succ (π e₀); omega
    have hSing : hClass π hfib (ColoredFinset.singleton π e₀) =
        (coloredFan π hfib).coneMonomial {NonemptyColored.singleton π e₀} := by
      rw [hClass_singleton_eq_sum, SimplicialFan.coneMonomial_singleton,
        Finset.sum_eq_single (NonemptyColored.singleton π e₀)]
      · intro R hR hneR
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (le_antisymm (hcard_eq1 ▸ R.card_le) R.card_pos)
        have hxe : x = e₀ := (Finset.mem_singleton.mp (hx ▸ (Finset.mem_filter.mp hR).2)).symm
        exact absurd (Subtype.ext (ColoredFinset.ext (hx.trans (congrArg _ hxe)))) hneR
      · intro h; exact absurd (by simp) h
    have hcone_eq : hClass π hfib (ColoredFinset.singleton π e₀) *
          forgetColorPull π hfib (π e₀) ((FFan π hfib (π e₀)).coneMonomial ∅) =
        (coloredFan π hfib).coneMonomial {NonemptyColored.singleton π e₀} := by
      rw [SimplicialFan.coneMonomial_empty, map_one, mul_one, hSing]
    exact (congrArg (coloredDeg π hfib) (Subtype.ext hcone_eq)).trans
      (coloredDeg_coneMonomial π hfib (isColoredChain_singleton π (NonemptyColored.singleton π e₀))
        (by rw [Finset.card_singleton, hcard_eq1]))

/-- Projection formula (`eq:induction`):
`∫_{Σ^π} h_{\{e₀\}} · φ^*(z) = ∫_{Σ^{π'}} z` where `φ` forgets color `π e₀`. -/
theorem coloredDeg_hClass_singleton_mul_forgetColorPull (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (e₀ : E)
    (z : (coloredFan (forgetColor π (π e₀)) (hfibForget π hfib (π e₀))).piece
      (Fintype.card {i : ι // i ≠ π e₀})) :
    coloredDeg π hfib
      ⟨hClass π hfib (ColoredFinset.singleton π e₀) * forgetColorPull π hfib (π e₀) z.1, by
        have hm := SetLike.GradedMul.mul_mem
          (hClass_mem_piece_one π hfib (ColoredFinset.singleton π e₀))
          (forgetColorPull_mem_piece π hfib (π e₀) z.2)
        rwa [card_forgetColor_succ (π e₀)] at hm⟩ =
      coloredDeg (forgetColor π (π e₀)) (hfibForget π hfib (π e₀)) z := by
  let S' := FFan π hfib (π e₀)
  have hdim : 1 + S'.dim = (coloredFan π hfib).dim := by
    rw [coloredFan_dim, coloredFan_dim]; exact card_forgetColor_succ (π e₀)
  let φ : S'.piece S'.dim →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ coloredDeg π hfib
        ⟨hClass π hfib (ColoredFinset.singleton π e₀) * forgetColorPull π hfib (π e₀) w.1, by
          have hm := SetLike.GradedMul.mul_mem
            (hClass_mem_piece_one π hfib (ColoredFinset.singleton π e₀))
            (forgetColorPull_mem_piece π hfib (π e₀) w.2)
          rwa [hdim] at hm⟩
      map_add' := fun u v ↦ (congrArg (coloredDeg π hfib) (Subtype.ext (by
        simp only [Submodule.coe_add, map_add, mul_add]))).trans ((coloredDeg π hfib).map_add _ _)
      map_smul' := fun r u ↦ (congrArg (coloredDeg π hfib) (Subtype.ext (by
        simp only [SetLike.val_smul, map_smul, mul_smul_comm]))).trans
        ((coloredDeg π hfib).map_smul r _) }
  exact LinearMap.congr_fun (S'.balancedDeg_eq_of_coneMonomial (isBalanced_coloredFan _ _) φ
    fun σ' hσ' hcard' ↦
      coloredDeg_hClass_singleton_mul_forgetColorPull_cone π hfib e₀ hσ' hcard') z

private lemma hClass_singleton_mul_hClass_eq (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (e₀ : E) (S : ColoredFinset π) :
    hClass π hfib (ColoredFinset.singleton π e₀) * hClass π hfib S =
      hClass π hfib (ColoredFinset.singleton π e₀) * forgetColorPull π hfib (π e₀)
        (hClass (forgetColor π (π e₀)) (hfibForget π hfib (π e₀))
          (restrictColored π (π e₀) S)) := by
  rw [forgetColorPull_hClass]
  conv_lhs => rhs; rw [hClass_eq_sum]
  conv_rhs => rhs; rw [hClass_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun R : NonemptyColored π ↦ (R.1.1 ∩ S.1).Nonempty)
    (fun R ↦ (R.1.1 ∩ (restrictColored π (π e₀) S).1.map (.subtype _)).Nonempty), mul_add]
  have h0 : hClass π hfib (ColoredFinset.singleton π e₀) *
      ∑ R ∈ (Finset.univ.filter fun R : NonemptyColored π ↦ (R.1.1 ∩ S.1).Nonempty).filter
        (fun R ↦ ¬ (R.1.1 ∩ (restrictColored π (π e₀) S).1.map (.subtype _)).Nonempty),
        (coloredFan π hfib).rayClass R = 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun R hR ↦ ?_
    obtain ⟨hPS, hnotQ⟩ := Finset.mem_filter.mp hR
    obtain ⟨e, he⟩ := (Finset.mem_filter.mp hPS).2; obtain ⟨heR, heS⟩ := Finset.mem_inter.mp he
    refine hClass_singleton_mul_rayClass_eq_zero π hfib heR (by_contra fun hne ↦ hnotQ ⟨e,
      Finset.mem_inter.mpr ⟨heR, Finset.mem_map.mpr
        ⟨⟨e, hne⟩, (mem_restrictColored_iff π (π e₀) S ⟨e, hne⟩).mpr heS, rfl⟩⟩⟩)
  rw [h0, add_zero]; congr 2; ext R
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨e, he⟩; obtain ⟨heR, heS⟩ := Finset.mem_inter.mp he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp heS
  exact ⟨x.1, Finset.mem_inter.mpr ⟨heR, (mem_restrictColored_iff π (π e₀) S x).mp hx⟩⟩

/-- Membership of a `Finset`-indexed product of `hClass` generators in `piece s.card`. -/
theorem prod_hClass_finset_mem_piece (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {α : Type*} (s : Finset α) (S : α → ColoredFinset π) :
    ∏ i ∈ s, hClass π hfib (S i) ∈ (coloredFan π hfib).piece s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (SetLike.GradedOne.one_mem : (1 : (coloredFan π hfib).ChowRing) ∈ _)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm]
    exact SetLike.GradedMul.mul_mem (hClass_mem_piece_one π hfib (S i)) ih

/-- Membership of an `n`-fold product of `h_{S_i}` classes in the top Chow piece `A^n(Σ^π)`. -/
theorem prod_hClass_fin_mem_piece (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {n : ℕ} (hn : Fintype.card ι = n) (S : Fin n → ColoredFinset π) :
    ∏ i : Fin n, hClass π hfib (S i) ∈ (coloredFan π hfib).piece (coloredFan π hfib).dim := by
  simpa [hn, coloredFan_dim] using prod_hClass_finset_mem_piece π hfib Finset.univ S

/-- Inductive degree reduction (`eq:induction`):
`∫_{Σ^π} h_{\{e₀\}} ∏_i h_{S_i} = ∫_{Σ^{π'}} ∏_i h_{S_i \ E_{π(e₀)}}`. -/
theorem coloredDeg_prod_hClass_eq_induction (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {n : ℕ} (hn : Fintype.card ι = n + 1)
    (e₀ : E) (S : Fin n → ColoredFinset π) :
    coloredDeg π hfib
      ⟨hClass π hfib (ColoredFinset.singleton π e₀) * ∏ i : Fin n, hClass π hfib (S i), by
        have hm := SetLike.GradedMul.mul_mem
          (hClass_mem_piece_one π hfib (ColoredFinset.singleton π e₀))
          (prod_hClass_finset_mem_piece π hfib Finset.univ S)
        simpa [Finset.card_univ, Fintype.card_fin, coloredFan_dim, hn, add_comm] using hm⟩ =
      coloredDeg (forgetColor π (π e₀)) (hfibForget π hfib (π e₀))
        ⟨∏ i : Fin n, hClass (forgetColor π (π e₀)) (hfibForget π hfib (π e₀))
            (restrictColored π (π e₀) (S i)),
          prod_hClass_fin_mem_piece (forgetColor π (π e₀)) (hfibForget π hfib (π e₀))
            (by have := card_forgetColor_succ (π e₀); omega)
            (fun i ↦ restrictColored π (π e₀) (S i))⟩ := by
  let P := ∏ i : Fin n, hClass (forgetColor π (π e₀)) (hfibForget π hfib (π e₀))
    (restrictColored π (π e₀) (S i))
  have hc : Fintype.card {i : ι // i ≠ π e₀} = n := by
    have := card_forgetColor_succ (π e₀); omega
  have hPmem : P ∈ (FFan π hfib (π e₀)).piece (Fintype.card {i : ι // i ≠ π e₀}) := by
    simpa [Finset.card_univ, Fintype.card_fin, hc] using
      prod_hClass_finset_mem_piece (forgetColor π (π e₀)) (hfibForget π hfib (π e₀)) Finset.univ
        (fun i ↦ restrictColored π (π e₀) (S i))
  have hmul : hClass π hfib (ColoredFinset.singleton π e₀) * ∏ i : Fin n, hClass π hfib (S i) =
      hClass π hfib (ColoredFinset.singleton π e₀) * forgetColorPull π hfib (π e₀) P := by
    dsimp only [P]; rw [map_prod]
    exact mul_prod_eq_of_mul_eq _ _ _ (fun i ↦ hClass_singleton_mul_hClass_eq π hfib e₀ (S i)) _
  exact (congrArg (coloredDeg π hfib) (Subtype.ext hmul)).trans
    (coloredDeg_hClass_singleton_mul_forgetColorPull π hfib e₀ ⟨P, hPmem⟩)

end ForgetColorInduction

section StrictlyNested

private lemma coloredDeg_prod_hClass_of_strictMono_aux :
    ∀ (n : ℕ) {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
      (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (hn : Fintype.card ι = n)
      (S : Fin n → NonemptyColored π), StrictMono (fun i ↦ π '' ((S i).1.1 : Set E)) →
      coloredDeg π hfib ⟨∏ i : Fin n, hClass π hfib (S i).1,
          prod_hClass_fin_mem_piece π hfib hn (fun i ↦ (S i).1)⟩ = 1 := by
  intro n
  induction n with
  | zero =>
    intro E ι _ _ _ _ π hfib hn S _
    have hcone : (∏ i : Fin 0, hClass π hfib (S i).1) = (coloredFan π hfib).coneMonomial ∅ := by
      simp [SimplicialFan.coneMonomial_empty]
    exact (congrArg (coloredDeg π hfib) (Subtype.ext hcone)).trans
      (coloredDeg_coneMonomial π hfib (isColoredChain_empty π) (by simp [hn]))
  | succ m ih =>
    intro E ι _ _ _ _ π hfib hn S hstrict
    have hss_fin : ∀ {i j : Fin (m + 1)}, i < j →
        (S i).1.1.image π ⊂ (S j).1.1.image π := fun hij ↦
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.coe_subset.mp (by
          rw [Finset.coe_image, Finset.coe_image]; exact (hstrict hij).le),
         fun hEq ↦ (hstrict hij).ne (by
          dsimp only; rw [← Finset.coe_image, ← Finset.coe_image, hEq])⟩
    have hf_strict : StrictMono (fun i ↦ (S i).1.1.card) := fun i j hij ↦ by
      dsimp only
      rw [← Finset.card_image_of_injOn (S i).1.isColored,
        ← Finset.card_image_of_injOn (S j).1.isColored]
      exact Finset.card_lt_card (hss_fin hij)
    have hf_le : ∀ k : ℕ, (hk : k ≤ m) → (S 0).1.1.card + k ≤ (S ⟨k, by omega⟩).1.1.card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ihk =>
        intro hk
        have h1 := hf_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k) :
          (⟨k, by omega⟩ : Fin (m + 1)) < ⟨k + 1, by omega⟩)
        dsimp only at h1; have := ihk (by omega); omega
    have hf0 : (S 0).1.1.card = 1 := by
      have := hf_le m le_rfl
      have := (S ⟨m, by omega⟩).card_le.trans_eq hn
      have := (S 0).card_pos; omega
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hf0
    have he₀_mem : e₀ ∈ (S 0).1.1 := by rw [he₀]; exact Finset.mem_singleton_self e₀
    have hcard' : Fintype.card {i : ι // i ≠ π e₀} = m := by
      have := card_forgetColor_succ (π e₀); omega
    let T : Fin m → NonemptyColored (forgetColor π (π e₀)) := fun j ↦
      ⟨restrictColored π (π e₀) (S j.succ).1, by
        obtain ⟨c, hc2, hc1⟩ := Finset.exists_of_ssubset (hss_fin (Fin.succ_pos j))
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hc2
        exact ⟨⟨x, fun hEq ↦ hc1 (Finset.mem_image.mpr ⟨e₀, he₀_mem, hEq.symm⟩)⟩,
          (mem_restrictColored_iff π (π e₀) (S j.succ).1 _).mpr hxS⟩⟩
    have himg : ∀ j (c : {i : ι // i ≠ π e₀}),
        c ∈ forgetColor π (π e₀) '' ((T j).1.1 : Set _) ↔ c.1 ∈ π '' ((S j.succ).1.1 : Set E) :=
      fun j c ↦ ⟨fun ⟨x, hx, hxc⟩ ↦ ⟨x.1, (mem_restrictColored_iff π (π e₀) _ x).mp hx,
          congrArg Subtype.val hxc⟩, fun ⟨e, heS, hec⟩ ↦ ⟨⟨e, hec ▸ c.2⟩,
          (mem_restrictColored_iff π (π e₀) _ _).mpr heS, Subtype.ext hec⟩⟩
    have hT_strict : StrictMono (fun j ↦ forgetColor π (π e₀) '' ((T j).1.1 : Set _)) := by
      intro j₁ j₂ hij
      have hss := hstrict (Fin.succ_lt_succ_iff.mpr hij)
      rw [Set.ssubset_iff_subset_ne]
      refine ⟨fun c hc ↦ (himg j₂ c).mpr (hss.le ((himg j₁ c).mp hc)), fun hEq ↦ ?_⟩
      obtain ⟨c, hc2, hc1⟩ := Set.exists_of_ssubset hss
      have hck : c ≠ π e₀ := fun h ↦ hc1 <| h ▸ (hstrict (Fin.succ_pos j₁)).le ⟨e₀, he₀_mem, rfl⟩
      have hm := (himg j₂ ⟨c, hck⟩).mpr hc2
      change _ ∈ (fun j ↦ forgetColor π (π e₀) '' ((T j).1.1 : Set _)) j₂ at hm
      rw [← hEq] at hm
      exact hc1 ((himg j₁ ⟨c, hck⟩).mp hm)
    have hprod : ∏ i : Fin (m + 1), hClass π hfib (S i).1 =
        hClass π hfib (ColoredFinset.singleton π e₀) *
          ∏ j : Fin m, hClass π hfib (S j.succ).1 := by
      rw [Fin.prod_univ_succ,
        show (S 0).1 = ColoredFinset.singleton π e₀ from ColoredFinset.ext he₀]
    exact (congrArg (coloredDeg π hfib) (Subtype.ext hprod)).trans <|
      (coloredDeg_prod_hClass_eq_induction π hfib hn e₀ (fun j ↦ (S j.succ).1)).trans
        (ih (forgetColor π (π e₀)) (hfibForget π hfib (π e₀)) hcard' T hT_strict)

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- **Proposition 6.5 (`prop:strict`) & Remark 6.6**: if `S_0, …, S_{n-1}` have strictly
nested color images `π(S_0) ⊂neq ⋯ ⊂neq π(S_{n-1})`, then `∫_{Σ^π} ∏_i h_{S_i} = 1`. -/
theorem coloredDeg_prod_hClass_of_strictMono (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : Fin (Fintype.card ι) → NonemptyColored π)
    (hstrict : StrictMono (fun i ↦ π '' ((S i).1.1 : Set E))) :
    coloredDeg π hfib ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (S i).1,
        prod_hClass_fin_mem_piece π hfib rfl (fun i ↦ (S i).1)⟩ = 1 :=
  coloredDeg_prod_hClass_of_strictMono_aux (Fintype.card ι) π hfib rfl S hstrict

/-- **Proposition 6.5 (`prop:strict`, maximal chain form)**: for any strictly nested chain
`S_0 < S_1 < ⋯ < S_{n-1}` in `R_π^×`, `∫_{Σ^π} ∏_i h_{S_i} = 1`. -/
theorem coloredDeg_maxChain_hClass (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : Fin (Fintype.card ι) → NonemptyColored π) (hstrict : StrictMono S) :
    coloredDeg π hfib ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (S i).1,
        prod_hClass_fin_mem_piece π hfib rfl (fun i ↦ (S i).1)⟩ = 1 := by
  refine coloredDeg_prod_hClass_of_strictMono π hfib S fun i j hij ↦ ?_
  have hlt := hstrict hij
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨Set.image_mono (Finset.coe_subset.mpr hlt.le), fun hEq ↦ ?_⟩
  obtain ⟨e, he2, he1⟩ := Finset.exists_of_ssubset hlt
  obtain ⟨e', he'1, hpe⟩ : ∃ e' ∈ (S i).1.1, π e' = π e := by
    change π e ∈ (fun k ↦ π '' ((S k).1.1 : Set E)) i
    rw [hEq]
    exact ⟨e, he2, rfl⟩
  exact he1 (((S j).1.isColored (hlt.le he'1) he2 hpe) ▸ he'1)

end StrictlyNested

end Papers.arxiv_2311_09314
