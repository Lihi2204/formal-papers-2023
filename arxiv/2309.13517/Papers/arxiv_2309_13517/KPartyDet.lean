module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Lifting
   Theorems Meet Information Complexity: Known and New Lower Bounds of Set-disjointness",
   arXiv:2309.13517, https://arxiv.org/abs/2309.13517. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13517.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic lower bound for multi-party unique-disjointness

This module formalizes Section 3 (`kdeter.tex`) and Theorem 1.1 (`thm: kdisk_dcc`,
`introduction.tex:40-43`) of `arXiv:2309.13517`:

- Combinatorial `k`-rectangles `KRect k I`, their density function `KRect.density`
  (`E^I(R) = log₂ (|R ∩ D₀^I| / (k + 1)^|I|)`), and the coordinate-party projection
  `KRect.project` (`Π_{i,j}(R)`).
- Fact `fact: k_u_m` (`project_disjoint_kYesInstances`): projection preserves disjointness from
  `D_*^I`.
- Lemma `lemma: k_u_p` (`exists_project_card_ge`, `projection_lemma`): if `R ∩ D_i^I = ∅`, then
  some party `j` satisfies `k · |Π_{i,j}(R) ∩ D₀^{I \ {i}}| ≥ |R ∩ D₀^I|`, increasing density by
  at least `1 / k`.
- Theorem `thm: kdisk_dcc` (`large_rect_intersects_yes`): for `k ≥ 2` and `n ≥ 1`, any rectangle
  `R` with `|R ∩ D₀| ≥ 2^(-n/k) · |D₀|` intersects `D_*`, together with the `Ω(n / k)`
  deterministic NIH communication complexity lower bound (`kUDISJ_det_ecomplexity_lower_bound`).
-/

public section

namespace Papers.arxiv_2309_13517

open Finset

/-! ## Combinatorial `k`-rectangles, density, and projection -/

/-- A combinatorial `k`-party rectangle `X₁ × ⋯ × X_k ⊆ ({0, 1}^I)^k`. -/
@[ext] structure KRect (k : ℕ) (I : Type*) [Fintype I] where
  /-- The `j`-th player's subset `X_j ⊆ {0, 1}^I`. -/
  side : Fin k → Finset (I → Bool)

namespace KRect

section Ops

variable {k : ℕ} {I : Type*} [Fintype I]

/-- The finite set of input tuples contained in rectangle `R`. -/
def toFinset (R : KRect k I) : Finset (Fin k → I → Bool) :=
  Fintype.piFinset R.side

/-- Membership characterization for `KRect.toFinset`. -/
theorem mem_toFinset {R : KRect k I} {x : Fin k → I → Bool} :
    x ∈ R.toFinset ↔ ∀ j : Fin k, x j ∈ R.side j :=
  Fintype.mem_piFinset

/-- Density function `E^I(R) = log₂ (|R ∩ D₀^I| / (k + 1)^|I|)` (`kdeter.tex:36-41`). -/
noncomputable def density [DecidableEq I] (R : KRect k I) : ℝ :=
  Real.logb 2 (((R.toFinset ∩ kNoInstances k I).card : ℝ) / ((k + 1 : ℝ) ^ Fintype.card I))

/-- Density of every rectangle is nonpositive because `|R ∩ D₀^I| ≤ |D₀^I| = (k + 1)^|I|`. -/
theorem density_nonpos [DecidableEq I] (R : KRect k I) : R.density ≤ 0 := by
  unfold density
  have hle : (R.toFinset ∩ kNoInstances k I).card ≤ (k + 1) ^ Fintype.card I := by
    rw [← card_kNoInstances k I]
    exact Finset.card_le_card Finset.inter_subset_right
  have hdiv : ((R.toFinset ∩ kNoInstances k I).card : ℝ) / ((k + 1 : ℝ) ^ Fintype.card I) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hle
  exact Real.logb_nonpos (by norm_num) (by positivity) hdiv

/-- Extend a string `x' : {m : I // m ≠ i} → Bool` by setting coordinate `i` to `b`. -/
def extendCoord [DecidableEq I] (i : I) (x' : {m : I // m ≠ i} → Bool) (b : Bool) : I → Bool :=
  fun m ↦ if h : m = i then b else x' ⟨m, h⟩

/-- Restrict a string `x : I → Bool` to `{m : I // m ≠ i}`. -/
def restrictCoord (i : I) (x : I → Bool) : {m : I // m ≠ i} → Bool :=
  fun m ↦ x m.1

omit [Fintype I] in
@[simp] theorem extendCoord_self [DecidableEq I] (i : I) (x' : {m : I // m ≠ i} → Bool)
    (b : Bool) : extendCoord i x' b i = b := by
  simp [extendCoord]

omit [Fintype I] in
@[simp] theorem extendCoord_of_ne [DecidableEq I] (i : I) (x' : {m : I // m ≠ i} → Bool)
    (b : Bool) {m : I} (hm : m ≠ i) : extendCoord i x' b m = x' ⟨m, hm⟩ := by
  simp [extendCoord, hm]

omit [Fintype I] in
@[simp] theorem restrictCoord_extendCoord [DecidableEq I] (i : I) (x' : {m : I // m ≠ i} → Bool)
    (b : Bool) : restrictCoord i (extendCoord i x' b) = x' := by
  funext ⟨m, hm⟩
  simp [restrictCoord, hm]

omit [Fintype I] in
theorem extendCoord_restrictCoord [DecidableEq I] (i : I) (x : I → Bool) :
    extendCoord i (restrictCoord i x) (x i) = x := by
  funext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [restrictCoord, hm]

/-- Projection `Π_{i,j}(R)` of rectangle `R` onto `{m : I // m ≠ i}` with distinguished party `j`
(`kdeter.tex:44-51`). -/
def project [DecidableEq I] (R : KRect k I) (i : I) (j : Fin k) : KRect k {m : I // m ≠ i} where
  side j' :=
    if j' = j then
      Finset.univ.filter fun x' ↦
        extendCoord i x' false ∈ R.side j' ∨ extendCoord i x' true ∈ R.side j'
    else
      Finset.univ.filter fun x' ↦ extendCoord i x' false ∈ R.side j'

/-- Membership in `Π_{i,j}(R)` characterizes each party's projected side. -/
theorem mem_project [DecidableEq I] {R : KRect k I} {i : I} {j : Fin k}
    {x' : Fin k → {m : I // m ≠ i} → Bool} :
    x' ∈ (R.project i j).toFinset ↔
      (extendCoord i (x' j) false ∈ R.side j ∨ extendCoord i (x' j) true ∈ R.side j) ∧
        ∀ j' : Fin k, j' ≠ j → extendCoord i (x' j') false ∈ R.side j' := by
  rw [mem_toFinset]
  constructor
  · intro h
    refine ⟨?_, fun j' hj' ↦ ?_⟩
    · have hj := h j
      simpa [project] using hj
    · have hj := h j'
      simpa [project, hj'] using hj
  · rintro ⟨hj, hne⟩ j'
    by_cases hjj : j' = j
    · subst hjj; simpa [project] using hj
    · simpa [project, hjj] using hne j' hjj

/-! ## Fact `fact: k_u_m` and Lemma `lemma: k_u_p` (`kdeter.tex:55-136`) -/

/-- Fact 3.4 (`fact: k_u_m`, `kdeter.tex:55-61`): if `R ∩ D_*^I = ∅`, then for every `i ∈ I` and
`j ∈ [k]`, `Π_{i,j}(R) ∩ D_*^{I \ {i}} = ∅`. -/
theorem project_disjoint_kYesInstances [DecidableEq I] {R : KRect k I}
    (hR : Disjoint R.toFinset (kYesInstances k I)) (i : I) (j : Fin k) :
    Disjoint (R.project i j).toFinset (kYesInstances k {m : I // m ≠ i}) := by
  rw [Finset.disjoint_left]
  intro x' hxR hxY
  obtain ⟨⟨ℓ, hℓne⟩, hℓ⟩ := mem_kYesInstances.mp hxY
  obtain ⟨hℓall, hℓother⟩ := mem_kYesInstancesAt.mp hℓ
  obtain ⟨hj, hne⟩ := mem_project.mp hxR
  have hb : ∃ b : Bool, extendCoord i (x' j) b ∈ R.side j := by
    rcases hj with h0 | h1
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  obtain ⟨b, hbmem⟩ := hb
  let x : Fin k → I → Bool := fun j' ↦
    if j' = j then extendCoord i (x' j') b else extendCoord i (x' j') false
  have hx_in_R : x ∈ R.toFinset := by
    rw [mem_toFinset]
    intro j'
    by_cases hjj : j' = j
    · subst hjj; simpa [x] using hbmem
    · simpa [x, hjj] using hne j' hjj
  have hx_in_Y : x ∈ kYesInstances k I := by
    rw [mem_kYesInstances]
    refine ⟨ℓ, mem_kYesInstancesAt.mpr ⟨fun j' ↦ ?_, fun m hm ↦ ?_⟩⟩
    · by_cases hjj : j' = j
      · subst hjj; simp [x, hℓne, hℓall j']
      · simp [x, hjj, hℓne, hℓall j']
    · by_cases hmi : m = i
      · subst m
        have hsub : (Finset.univ.filter fun j' : Fin k ↦ x j' i = true) ⊆ {j} := by
          intro j' hj'
          rw [Finset.mem_filter] at hj'
          rw [Finset.mem_singleton]
          by_contra hjj
          simp [x, hjj] at hj'
        rw [coordOnes_eq]
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hfilt : (Finset.univ.filter fun j' : Fin k ↦ x j' m = true) =
            (Finset.univ.filter fun j' : Fin k ↦ x' j' ⟨m, hmi⟩ = true) := by
          ext j'
          by_cases hjj : j' = j <;> simp [x, hjj, hmi]
        have hm' : (⟨m, hmi⟩ : {m : I // m ≠ i}) ≠ ⟨ℓ, hℓne⟩ := fun h ↦
          hm (congrArg Subtype.val h)
        have hle := hℓother ⟨m, hmi⟩ hm'
        rw [coordOnes_eq, hfilt]
        rwa [coordOnes_eq] at hle
  exact Finset.disjoint_left.mp hR hx_in_R hx_in_Y

/-- Extension set `ext(x') = {x ∈ R ∩ D₀^I : x|_{I \ {i}} = x'}` for `x' ∈ D₀^{I \ {i}}`. -/
private def extSet [DecidableEq I] (R : KRect k I) (i : I)
    (x' : Fin k → {m : I // m ≠ i} → Bool) : Finset (Fin k → I → Bool) :=
  (R.toFinset ∩ kNoInstances k I).filter fun x ↦ (fun j ↦ restrictCoord i (x j)) = x'

private theorem extSet_card_le_k [DecidableEq I] {R : KRect k I} {i : I}
    (hR : Disjoint R.toFinset (kYesInstancesAt k i))
    {x' : Fin k → {m : I // m ≠ i} → Bool} (hx' : x' ∈ kNoInstances k {m : I // m ≠ i}) :
    (extSet R i x').card ≤ k := by
  classical
  -- Every element `x ∈ extSet R i x'` is determined by its column `fun j ↦ x j i` of weight `≤ 1`.
  let col : (Fin k → I → Bool) → Option (Fin k) := fun x ↦
    if h : ∃ j : Fin k, x j i = true then some h.choose else none
  have hcol_inj : Set.InjOn col (extSet R i x') := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, extSet, Finset.mem_filter, Finset.mem_inter] at hx₁ hx₂
    have h1 := mem_kNoInstances.mp hx₁.1.2 i
    have h2 := mem_kNoInstances.mp hx₂.1.2 i
    have hcol_eq : ∀ j : Fin k, x₁ j i = x₂ j i := by
      intro j
      by_cases h₁ : ∃ j : Fin k, x₁ j i = true <;>
        by_cases h₂ : ∃ j : Fin k, x₂ j i = true <;>
        simp only [col, h₁, h₂, dite_true, dite_false] at heq
      · have hch : h₁.choose = h₂.choose := Option.some.inj heq
        have huniq (x : Fin k → I → Bool) (h0 : coordOnes x i ≤ 1) (m : Fin k)
            (hm : x m i = true) (j' : Fin k) : x j' i = true ↔ j' = m := by
          refine ⟨fun hj' ↦ ?_, fun hjm ↦ hjm ▸ hm⟩
          have hsub : ({j', m} : Finset (Fin k)) ⊆ Finset.univ.filter fun r ↦ x r i = true := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> simp [hj', hm]
          by_contra hne
          have h2le : 2 ≤ coordOnes x i := by
            rw [coordOnes_eq]
            simpa [Finset.card_pair hne] using Finset.card_le_card hsub
          omega
        have hu1 := huniq x₁ h1 h₁.choose h₁.choose_spec j
        have hu2 := huniq x₂ h2 h₂.choose h₂.choose_spec j
        rw [← hch] at hu2
        cases hx1j : x₁ j i <;> cases hx2j : x₂ j i <;> simp_all
      · nomatch heq
      · nomatch heq
      · push Not at h₁ h₂
        have a1 := h₁ j
        have a2 := h₂ j
        cases hx1j : x₁ j i <;> cases hx2j : x₂ j i <;> simp_all
    funext j m
    by_cases hm : m = i
    · subst hm; exact hcol_eq j
    · have r1 := congrFun (congrFun hx₁.2 j) ⟨m, hm⟩
      have r2 := congrFun (congrFun hx₂.2 j) ⟨m, hm⟩
      simpa [restrictCoord] using r1.trans r2.symm
  -- If `|extSet R i x'| = k + 1`, then `col` hits every `some j`, putting `(x', 1^k)` in `R ∩ D_i`.
  by_contra hgt
  have hge : k + 1 ≤ (extSet R i x').card := by omega
  have himg_card : ((extSet R i x').image col).card = k + 1 := by
    rw [Finset.card_image_of_injOn hcol_inj]
    have hle : ((extSet R i x').image col).card ≤ Fintype.card (Option (Fin k)) :=
      Finset.card_le_univ _
    rw [Finset.card_image_of_injOn hcol_inj, Fintype.card_option, Fintype.card_fin] at hle
    omega
  have himg_univ : (extSet R i x').image col = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_option, Fintype.card_fin] using himg_card)
  let y : Fin k → I → Bool := fun j ↦ extendCoord i (x' j) true
  have hy_in_R : y ∈ R.toFinset := by
    rw [mem_toFinset]
    intro j
    have hmem : some j ∈ (extSet R i x').image col := by rw [himg_univ]; exact Finset.mem_univ _
    obtain ⟨x, hx, hcolx⟩ := Finset.mem_image.mp hmem
    simp only [extSet, Finset.mem_filter, Finset.mem_inter] at hx
    simp only [col] at hcolx
    split_ifs at hcolx with hex
    have hj_eq : hex.choose = j := Option.some.inj hcolx
    have hxji : x j i = true := hj_eq ▸ hex.choose_spec
    have hxj : x j = y j := by
      rw [← extendCoord_restrictCoord i (x j), hxji]
      have hr : restrictCoord i (x j) = x' j := congrFun hx.2 j
      rw [hr]
    rw [← hxj]
    exact (mem_toFinset.mp hx.1.1) j
  have hy_in_Di : y ∈ kYesInstancesAt k i := by
    rw [mem_kYesInstancesAt]
    refine ⟨fun j ↦ by simp [y], fun m hm ↦ ?_⟩
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ y j m = true) =
        (Finset.univ.filter fun j : Fin k ↦ x' j ⟨m, hm⟩ = true) := by
      ext j; simp [y, hm]
    have hle := mem_kNoInstances.mp hx' ⟨m, hm⟩
    rw [coordOnes_eq, hfilt]
    rwa [coordOnes_eq] at hle
  exact Finset.disjoint_left.mp hR hy_in_R hy_in_Di

/-- Counting form of Lemma `lemma: k_u_p` (`kdeter.tex:63-69`): if `k ≥ 1` and `R ∩ D_i^I = ∅`,
then some party `j : Fin k` satisfies `|R ∩ D₀^I| ≤ k · |Π_{i,j}(R) ∩ D₀^{I \ {i}}|`. -/
theorem exists_project_card_ge [DecidableEq I] {R : KRect k I} (hk : 1 ≤ k) {i : I}
    (hR : Disjoint R.toFinset (kYesInstancesAt k i)) :
    ∃ j : Fin k,
      (R.toFinset ∩ kNoInstances k I).card ≤
        k * ((R.project i j).toFinset ∩ kNoInstances k {m : I // m ≠ i}).card := by
  classical
  let proj : (Fin k → I → Bool) → (Fin k → {m : I // m ≠ i} → Bool) :=
    fun x j ↦ restrictCoord i (x j)
  let L : Finset (Fin k → {m : I // m ≠ i} → Bool) :=
    (R.toFinset ∩ kNoInstances k I).image proj
  have hL_sub : L ⊆ kNoInstances k {m : I // m ≠ i} := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    rw [mem_kNoInstances]
    intro ⟨m, hm⟩
    have hle := mem_kNoInstances.mp (Finset.mem_inter.mp hx).2 m
    rw [coordOnes_eq] at hle ⊢
    exact hle
  let A : Finset (Fin k → {m : I // m ≠ i} → Bool) := L.filter fun x' ↦ 2 ≤ (extSet R i x').card
  let B : Finset (Fin k → {m : I // m ≠ i} → Bool) := L.filter fun x' ↦ (extSet R i x').card = 1
  have hL_part : L = A ∪ B := by
    ext x'
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx'
      obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hx'
      have hpos : 1 ≤ (extSet R i x').card := Finset.card_pos.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, hpx⟩⟩
      by_cases h2 : 2 ≤ (extSet R i x').card
      · exact Or.inl ⟨hx', h2⟩
      · exact Or.inr ⟨hx', by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x' hA hB
    have h1 := (Finset.mem_filter.mp hA).2
    have h2 := (Finset.mem_filter.mp hB).2
    omega
  -- Every `x' ∈ A` lies in `Π_{i,j}(R)` for all `j`.
  have hA_in_proj : ∀ j : Fin k, A ⊆ (R.project i j).toFinset := by
    intro j x' hx'
    have h2 : 2 ≤ (extSet R i x').card := (Finset.mem_filter.mp hx').2
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (extSet R i x').card)
    simp only [extSet, Finset.mem_filter, Finset.mem_inter] at hx₁ hx₂
    have hzero : ∀ r : Fin k, extendCoord i (x' r) false ∈ R.side r := by
      intro r
      by_cases h1r : x₁ r i = false
      · have heq : extendCoord i (x' r) false = x₁ r := by
          rw [← h1r, ← congrFun hx₁.2 r, extendCoord_restrictCoord]
        rw [heq]; exact mem_toFinset.mp hx₁.1.1 r
      · have h1t : x₁ r i = true := by cases h : x₁ r i <;> simp_all
        by_cases h2r : x₂ r i = false
        · have heq : extendCoord i (x' r) false = x₂ r := by
            rw [← h2r, ← congrFun hx₂.2 r, extendCoord_restrictCoord]
          rw [heq]; exact mem_toFinset.mp hx₂.1.1 r
        · have h2t : x₂ r i = true := by cases h : x₂ r i <;> simp_all
          -- Both `x₁` and `x₂` have `true` at `(r, i)` and weight `≤ 1`, so they coincide!
          exfalso
          apply hne
          funext s m
          by_cases hm : m = i
          · subst m
            by_cases hsr : s = r
            · subst hsr; exact h1t.trans h2t.symm
            · have hf (x : Fin k → I → Bool) (h0 : coordOnes x i ≤ 1) (ht : x r i = true) :
                  x s i = false := by
                by_contra hst
                have hst' : x s i = true := by cases h : x s i <;> simp_all
                have hsub : ({s, r} : Finset (Fin k)) ⊆
                    Finset.univ.filter fun u ↦ x u i = true := by
                  intro u hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl <;> simp [hst', ht]
                have h2le : 2 ≤ coordOnes x i := by
                  rw [coordOnes_eq]
                  simpa [Finset.card_pair hsr] using Finset.card_le_card hsub
                omega
              exact (hf x₁ (mem_kNoInstances.mp hx₁.1.2 i) h1t).trans
                (hf x₂ (mem_kNoInstances.mp hx₂.1.2 i) h2t).symm
          · have r1 := congrFun (congrFun hx₁.2 s) ⟨m, hm⟩
            have r2 := congrFun (congrFun hx₂.2 s) ⟨m, hm⟩
            simpa [restrictCoord] using r1.trans r2.symm
    rw [mem_project]
    exact ⟨Or.inl (hzero j), fun j' _ ↦ hzero j'⟩
  -- Every `x' ∈ B` lies in `Π_{i,j}(R)` for at least one `j : Fin k`.
  have hB_exists : ∀ x' ∈ B, ∃ j : Fin k, x' ∈ (R.project i j).toFinset := by
    intro x' hx'
    have h1 : (extSet R i x').card = 1 := (Finset.mem_filter.mp hx').2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (extSet R i x').card)
    simp only [extSet, Finset.mem_filter, Finset.mem_inter] at hx
    have h0 := mem_kNoInstances.mp hx.1.2 i
    by_cases hex : ∃ j : Fin k, x j i = true
    · obtain ⟨j, hj⟩ := hex
      refine ⟨j, mem_project.mpr ⟨Or.inr ?_, fun j' hne ↦ ?_⟩⟩
      · have heq : extendCoord i (x' j) true = x j := by
          rw [← hj, ← congrFun hx.2 j, extendCoord_restrictCoord]
        rw [heq]; exact mem_toFinset.mp hx.1.1 j
      · have hf : x j' i = false := by
          by_contra hjt
          have hjt' : x j' i = true := by cases h : x j' i <;> simp_all
          have hsub : ({j', j} : Finset (Fin k)) ⊆ Finset.univ.filter fun u ↦ x u i = true := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> simp [hjt', hj]
          have h2le : 2 ≤ coordOnes x i := by
            rw [coordOnes_eq]
            simpa [Finset.card_pair hne] using Finset.card_le_card hsub
          omega
        have heq : extendCoord i (x' j') false = x j' := by
          rw [← hf, ← congrFun hx.2 j', extendCoord_restrictCoord]
        rw [heq]; exact mem_toFinset.mp hx.1.1 j'
    · push Not at hex
      refine ⟨⟨0, hk⟩, mem_project.mpr ⟨Or.inl ?_, fun j' _ ↦ ?_⟩⟩
      · have hf : x ⟨0, hk⟩ i = false := by
          have := hex ⟨0, hk⟩; cases h : x ⟨0, hk⟩ i <;> simp_all
        have heq : extendCoord i (x' ⟨0, hk⟩) false = x ⟨0, hk⟩ := by
          rw [← hf, ← congrFun hx.2 ⟨0, hk⟩, extendCoord_restrictCoord]
        rw [heq]; exact mem_toFinset.mp hx.1.1 ⟨0, hk⟩
      · have hf : x j' i = false := by
          have := hex j'; cases h : x j' i <;> simp_all
        have heq : extendCoord i (x' j') false = x j' := by
          rw [← hf, ← congrFun hx.2 j', extendCoord_restrictCoord]
        rw [heq]; exact mem_toFinset.mp hx.1.1 j'
  -- Average over `j : Fin k` to pick `j` with `k * |B ∩ Π_{i,j}(R)| ≥ |B|`.
  have hsum_B : B.card ≤ ∑ j : Fin k, (B ∩ (R.project i j).toFinset).card := by
    calc B.card = ∑ x' ∈ B, 1 := by simp
      _ ≤ ∑ x' ∈ B, (Finset.univ.filter fun j : Fin k ↦ x' ∈ (R.project i j).toFinset).card :=
        Finset.sum_le_sum fun x' hx' ↦ by
          obtain ⟨j, hj⟩ := hB_exists x' hx'
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      _ = ∑ x' ∈ B, ∑ j : Fin k, if x' ∈ (R.project i j).toFinset then 1 else 0 := by
        simp_rw [Finset.card_filter]
      _ = ∑ j : Fin k, ∑ x' ∈ B, if x' ∈ (R.project i j).toFinset then 1 else 0 :=
        Finset.sum_comm
      _ = ∑ j : Fin k, (B ∩ (R.project i j).toFinset).card := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun j ↦ (B ∩ (R.project i j).toFinset).card) hne_fin
  have hj_B : B.card ≤ k * (B ∩ (R.project i j).toFinset).card := by
    calc B.card ≤ ∑ j' : Fin k, (B ∩ (R.project i j').toFinset).card := hsum_B
      _ ≤ ∑ _j' : Fin k, (B ∩ (R.project i j).toFinset).card :=
        Finset.sum_le_sum fun j' _ ↦ hj_max j' (Finset.mem_univ j')
      _ = k * (B ∩ (R.project i j).toFinset).card := by simp
  -- Partition `R ∩ D₀^I` by fibers `extSet R i x'` over `x' ∈ L = A ⊔ B`.
  have hfiber : (R.toFinset ∩ kNoInstances k I).card = ∑ x' ∈ L, (extSet R i x').card := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := R.toFinset ∩ kNoInstances k I)
      (t := L) (f := proj) (fun x hx ↦ Finset.mem_image_of_mem proj hx)
    exact hcard
  have hbound : (R.toFinset ∩ kNoInstances k I).card ≤ k * A.card + B.card := by
    rw [hfiber, hL_part, Finset.sum_union hAB_disj]
    have hA_le : ∑ x' ∈ A, (extSet R i x').card ≤ k * A.card := by
      calc ∑ x' ∈ A, (extSet R i x').card
          ≤ ∑ _x' ∈ A, k := Finset.sum_le_sum fun x' hx' ↦
            extSet_card_le_k hR (hL_sub (Finset.mem_filter.mp hx').1)
        _ = k * A.card := by simp [mul_comm]
    have hB_eq : ∑ x' ∈ B, (extSet R i x').card = B.card := by
      calc ∑ x' ∈ B, (extSet R i x').card
          = ∑ _x' ∈ B, 1 := Finset.sum_congr rfl fun x' hx' ↦ (Finset.mem_filter.mp hx').2
        _ = B.card := by simp
    omega
  -- Finally, `A ⊔ (B ∩ Π_{i,j}(R)) ⊆ Π_{i,j}(R) ∩ D₀^{I \ {i}}`.
  have hsub_proj : A ∪ (B ∩ (R.project i j).toFinset) ⊆
      (R.project i j).toFinset ∩ kNoInstances k {m : I // m ≠ i} := by
    intro x' hx'
    rw [Finset.mem_inter]
    rcases Finset.mem_union.mp hx' with hA | hB
    · exact ⟨hA_in_proj j hA, hL_sub (Finset.mem_filter.mp hA).1⟩
    · rw [Finset.mem_inter] at hB
      exact ⟨hB.2, hL_sub (Finset.mem_filter.mp hB.1).1⟩
  have hdisj' : Disjoint A (B ∩ (R.project i j).toFinset) :=
    hAB_disj.mono_right Finset.inter_subset_left
  have hcard_union : A.card + (B ∩ (R.project i j).toFinset).card ≤
      ((R.project i j).toFinset ∩ kNoInstances k {m : I // m ≠ i}).card := by
    rw [← Finset.card_union_of_disjoint hdisj']
    exact Finset.card_le_card hsub_proj
  refine ⟨j, ?_⟩
  have hmul : k * (A.card + (B ∩ (R.project i j).toFinset).card) ≤
      k * ((R.project i j).toFinset ∩ kNoInstances k {m : I // m ≠ i}).card :=
    Nat.mul_le_mul_left k hcard_union
  have hle_B : B.card ≤ k * (B ∩ (R.project i j).toFinset).card := hj_B
  have : k * A.card + B.card ≤ k * (A.card + (B ∩ (R.project i j).toFinset).card) := by
    rw [Nat.mul_add]; omega
  omega

/-- Elementary Bernoulli inequality: `2 ≤ (1 + 1 / k)^k` for `k ≥ 1`, and strictly `2 < (1 + 1/k)^k`
for `k ≥ 2`. -/
private theorem two_le_one_add_inv_pow {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ≤ (1 + (k : ℝ)⁻¹) ^ k := by
  have hpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbern :=
    one_add_mul_le_pow (show (-2 : ℝ) ≤ (k : ℝ)⁻¹ by linarith [inv_nonneg.mpr hpos.le]) k
  rw [mul_inv_cancel₀ hpos.ne'] at hbern
  linarith

private theorem two_lt_one_add_inv_pow {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) < (1 + (k : ℝ)⁻¹) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpos : (0 : ℝ) < (2 + m : ℕ) := by positivity
  have h2 : (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ 2 =
      1 + 2 * ((2 + m : ℕ) : ℝ)⁻¹ + (((2 + m : ℕ) : ℝ)⁻¹) ^ 2 := by ring
  have hsq : 1 + 2 * ((2 + m : ℕ) : ℝ)⁻¹ < (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ 2 := by
    have hsq_pos : 0 < (((2 + m : ℕ) : ℝ)⁻¹) ^ 2 := by positivity
    linarith
  have hrest : 1 + (m : ℝ) * ((2 + m : ℕ) : ℝ)⁻¹ ≤ (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ m :=
    one_add_mul_le_pow (by linarith [inv_nonneg.mpr hpos.le]) m
  have hpow : (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ (2 + m) =
      (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ 2 * (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ m := pow_add _ 2 m
  rw [hpow]
  have h1 : (1 + 2 * ((2 + m : ℕ) : ℝ)⁻¹) * (1 + (m : ℝ) * ((2 + m : ℕ) : ℝ)⁻¹) <
      (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ 2 * (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ m := by
    have ha : 0 < 1 + (m : ℝ) * ((2 + m : ℕ) : ℝ)⁻¹ := by positivity
    calc (1 + 2 * ((2 + m : ℕ) : ℝ)⁻¹) * (1 + (m : ℝ) * ((2 + m : ℕ) : ℝ)⁻¹)
        < (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ 2 * (1 + (m : ℝ) * ((2 + m : ℕ) : ℝ)⁻¹) :=
          mul_lt_mul_of_pos_right hsq ha
      _ ≤ (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ 2 * (1 + ((2 + m : ℕ) : ℝ)⁻¹) ^ m :=
          mul_le_mul_of_nonneg_left hrest (by positivity)
  have h2le : (2 : ℝ) ≤ (1 + 2 * ((2 + m : ℕ) : ℝ)⁻¹) * (1 + (m : ℝ) * ((2 + m : ℕ) : ℝ)⁻¹) := by
    have hsum : (2 + (m : ℝ)) * ((2 + m : ℕ) : ℝ)⁻¹ = 1 := by
      have heq : (2 + (m : ℝ)) = ((2 + m : ℕ) : ℝ) := by push_cast; ring
      rw [heq, mul_inv_cancel₀ hpos.ne']
    have hcross : 0 ≤ 2 * (m : ℝ) * (((2 + m : ℕ) : ℝ)⁻¹) ^ 2 := by positivity
    nlinarith
  linarith

/-- Lemma 3.5 (`lemma: k_u_p`, `kdeter.tex:63-69`, density form): if `k ≥ 1`,
`R ∩ D₀^I` is nonempty, and `R ∩ D_i^I = ∅`, then some `j : Fin k` increases density by at least
`1 / k`: `E^{I \ {i}}(Π_{i,j}(R)) ≥ E^I(R) + 1 / k`. -/
theorem projection_lemma [DecidableEq I] {R : KRect k I} (hk : 1 ≤ k) {i : I}
    (hne : (R.toFinset ∩ kNoInstances k I).Nonempty)
    (hR : Disjoint R.toFinset (kYesInstancesAt k i)) :
    ∃ j : Fin k, R.density + 1 / (k : ℝ) ≤ (R.project i j).density := by
  obtain ⟨j, hj⟩ := exists_project_card_ge hk hR
  refine ⟨j, ?_⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hRpos : (0 : ℝ) < (R.toFinset ∩ kNoInstances k I).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hPpos : (0 : ℝ) < ((R.project i j).toFinset ∩ kNoInstances k {m : I // m ≠ i}).card := by
    have : 0 < k * ((R.project i j).toFinset ∩ kNoInstances k {m : I // m ≠ i}).card :=
      lt_of_lt_of_le (Finset.card_pos.mpr hne) hj
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left this)
  have hcard_sub : Fintype.card I = Fintype.card {m : I // m ≠ i} + 1 := by
    simpa [Fintype.card_subtype_compl] using
      (Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨i⟩))).symm
  have hratio :
      ((R.toFinset ∩ kNoInstances k I).card : ℝ) / ((k + 1 : ℝ) ^ Fintype.card I) *
        (1 + (k : ℝ)⁻¹) ≤
      (((R.project i j).toFinset ∩ kNoInstances k {m : I // m ≠ i}).card : ℝ) /
        ((k + 1 : ℝ) ^ Fintype.card {m : I // m ≠ i}) := by
    rw [hcard_sub, pow_succ]
    have hjr : ((R.toFinset ∩ kNoInstances k I).card : ℝ) ≤
        (k : ℝ) * (((R.project i j).toFinset ∩ kNoInstances k {m : I // m ≠ i}).card : ℝ) := by
      exact_mod_cast hj
    have h1k : 1 + (k : ℝ)⁻¹ = (k + 1 : ℝ) / (k : ℝ) := by field_simp [hkpos.ne']
    rw [h1k]
    have hk1pos : (0 : ℝ) < (k + 1 : ℝ) ^ Fintype.card {m : I // m ≠ i} := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hk1pos]
    have hmul := mul_le_mul_of_nonneg_right hjr
      (by positivity : 0 ≤ (k + 1 : ℝ) * (k + 1 : ℝ) ^ Fintype.card {m : I // m ≠ i})
    linarith
  have hlog_step :
      R.density + Real.logb 2 (1 + (k : ℝ)⁻¹) ≤ (R.project i j).density := by
    unfold density
    rw [← Real.logb_mul (by positivity) (by positivity)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio
  have hlog_ge : 1 / (k : ℝ) ≤ Real.logb 2 (1 + (k : ℝ)⁻¹) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have hbern := two_le_one_add_inv_pow hk
    have hrpow : ((2 : ℝ) ^ (1 / (k : ℝ))) ^ k = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      simp [hkpos.ne']
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hk) (by positivity) (hrpow.symm ▸ hbern)
  linarith

end Ops

/-! ## Theorem `thm: kdisk_dcc` (`introduction.tex:40-43`) -/

/-- Exact combinatorial density bound: any `k`-rectangle disjoint from `D_*^I` contains at most
`k ^ |I|` `no`-instances from `D₀^I`. -/
theorem card_inter_kNoInstances_le_pow {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} (hk : 1 ≤ k)
    (R : KRect k I) (hR : Disjoint R.toFinset (kYesInstances k I)) :
    (R.toFinset ∩ kNoInstances k I).card ≤ k ^ Fintype.card I := by
  classical
  induction hcard : Fintype.card I generalizing I with
  | zero =>
    have hle : (R.toFinset ∩ kNoInstances k I).card ≤ (kNoInstances k I).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [card_kNoInstances, hcard, pow_zero] at hle
    simpa using hle
  | succ m ih =>
    have hpos : 0 < Fintype.card I := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
    have hDi : Disjoint R.toFinset (kYesInstancesAt k i) :=
      hR.mono_right fun x hx ↦ mem_kYesInstances.mpr ⟨i, hx⟩
    obtain ⟨j, hj⟩ := exists_project_card_ge hk hDi
    have hproj_disj := project_disjoint_kYesInstances hR i j
    have hcard' : Fintype.card {x : I // x ≠ i} = m := by
      have h1 : Fintype.card {x : I // x ≠ i} + 1 = Fintype.card I := by
        simpa [Fintype.card_subtype_compl] using
          Nat.sub_add_cancel (show 1 ≤ Fintype.card I by omega)
      omega
    have hih := ih (R.project i j) hproj_disj hcard'
    calc (R.toFinset ∩ kNoInstances k I).card
        ≤ k * ((R.project i j).toFinset ∩ kNoInstances k {x : I // x ≠ i}).card := hj
      _ ≤ k * k ^ m := Nat.mul_le_mul_left k hih
      _ = k ^ (m + 1) := by rw [pow_succ']

end KRect

/-- Theorem 1.1 (`thm: kdisk_dcc`, `introduction.tex:40-43`): for `k ≥ 2` and `n ≥ 1`, any
combinatorial `k`-rectangle `R ⊆ ({0, 1}^n)^k` satisfying `|R ∩ D₀| ≥ 2^(-n/k) · |D₀|` must
intersect `D_*`. -/
theorem large_rect_intersects_yes {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (R : KRect k (Fin n))
    (hsize : (2 : ℝ) ^ (-(n : ℝ) / (k : ℝ)) * ((kNoInstances k (Fin n)).card : ℝ) ≤
      ((R.toFinset ∩ kNoInstances k (Fin n)).card : ℝ)) :
    (R.toFinset ∩ kYesInstances k (Fin n)).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hdisj : Disjoint R.toFinset (kYesInstances k (Fin n)) :=
    Finset.disjoint_iff_inter_eq_empty.mpr hempty
  have hle : ((R.toFinset ∩ kNoInstances k (Fin n)).card : ℝ) ≤ (k : ℝ) ^ n := by
    have h := R.card_inter_kNoInstances_le_pow (by omega) hdisj
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hD0 : ((kNoInstances k (Fin n)).card : ℝ) = ((k + 1 : ℝ) ^ n) := by
    rw [card_kNoInstances, Fintype.card_fin]
    push_cast
    rfl
  rw [hD0] at hsize
  have hchain : (2 : ℝ) ^ (-(n : ℝ) / (k : ℝ)) * ((k + 1 : ℝ) ^ n) ≤ (k : ℝ) ^ n :=
    hsize.trans hle
  -- Rearranging gives `((1 + 1 / k)^k)^n ≤ 2^n`, contradicting `2 < (1 + 1 / k)^k`.
  have hkpos : (0 : ℝ) < k := by positivity
  have hdiv : ((1 + (k : ℝ)⁻¹) ^ n) ≤ (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
    have h1k : (1 + (k : ℝ)⁻¹) ^ n = (k + 1 : ℝ) ^ n / (k : ℝ) ^ n := by
      rw [← div_pow]; congr 1; field_simp [hkpos.ne']
    rw [h1k, div_le_iff₀ (by positivity)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hchain h2pos.le
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
    have hsum0 : (n : ℝ) / (k : ℝ) + -(n : ℝ) / (k : ℝ) = 0 := by ring
    rw [hsum0, Real.rpow_zero, one_mul] at hmul
    linarith
  have hpowk : ((1 + (k : ℝ)⁻¹) ^ k) ^ n ≤ (2 : ℝ) ^ n := by
    have h1 : (((1 + (k : ℝ)⁻¹) ^ n) ^ k) ≤ ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) hdiv k
    rw [← pow_mul, mul_comm n k, pow_mul] at h1
    have h2 : ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ))) ^ k = (2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [div_mul_cancel₀ _ hkpos.ne', Real.rpow_natCast]
    exact h2 ▸ h1
  have hstrict : (2 : ℝ) ^ n < ((1 + (k : ℝ)⁻¹) ^ k) ^ n :=
    pow_lt_pow_left₀ (KRect.two_lt_one_add_inv_pow hk) (by norm_num) (Nat.ne_of_gt hn)
  linarith

/-- Deterministic communication lower bound implied by Theorem 1.1 (`introduction.tex:45-46`):
for `k ≥ 2` and `n ≥ 1`, every deterministic `k`-party NIH protocol solving `k-UDISJ` sends
strictly more than `n / k` bits. -/
theorem kUDISJ_det_depth_gt {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (p : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (hp : p.Solves (kUDISJRel k n) (kUDISJDomain k n)) :
    (n : ℝ) / (k : ℝ) < (p.depth : ℝ) := by
  classical
  -- Each leaf `ℓ` defines a combinatorial `k`-rectangle `rect ℓ`.
  let rect : Fin p.leafCount → KRect k (Fin n) := fun ℓ ↦
    ⟨fun j ↦ Finset.univ.filter fun a ↦ a ∈ p.leafSide ℓ j⟩
  have hrect_mem (ℓ : Fin p.leafCount) (x : Fin k → Fin n → Bool) :
      x ∈ (rect ℓ).toFinset ↔ p.leaf x = ℓ := by
    rw [KRect.mem_toFinset, NIHProtocol.leaf_eq_iff]
    simp [rect]
  -- Every `x ∈ D₀` lies in some leaf rectangle `rect ℓ` that is disjoint from `D_*`.
  have hcover : (kNoInstances k (Fin n)).card ≤
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin p.leafCount ↦ p.leafOutput ℓ = false),
        ((rect ℓ).toFinset ∩ kNoInstances k (Fin n)).card := by
    have hsub : kNoInstances k (Fin n) ⊆
        (Finset.univ.filter (fun ℓ : Fin p.leafCount ↦ p.leafOutput ℓ = false)).biUnion
          fun ℓ ↦ (rect ℓ).toFinset ∩ kNoInstances k (Fin n) := by
      intro x hx
      rw [Finset.mem_biUnion]
      refine ⟨p.leaf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_inter.mpr ⟨(hrect_mem _ x).mpr rfl, hx⟩⟩
      have hsol := NIHProtocol.solves_apply hp (mem_kUDISJDomain_iff.mpr (Or.inl hx))
      rw [kUDISJRel_iff, kUDISJFun_eq_false hk hx, NIHProtocol.run_eq_leafOutput_leaf] at hsol
      exact hsol.symm
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  -- Each false leaf is disjoint from `D_*`, hence contains at most `k^n` `no`-instances.
  have hleaf_le : ∀ ℓ ∈ Finset.univ.filter (fun ℓ : Fin p.leafCount ↦ p.leafOutput ℓ = false),
      ((rect ℓ).toFinset ∩ kNoInstances k (Fin n)).card ≤ k ^ n := by
    intro ℓ hℓ
    have hout : p.leafOutput ℓ = false := (Finset.mem_filter.mp hℓ).2
    have hdisj : Disjoint (rect ℓ).toFinset (kYesInstances k (Fin n)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxY
      have hsol := NIHProtocol.solves_apply hp (mem_kUDISJDomain_iff.mpr (Or.inr hxY))
      rw [kUDISJRel_iff, kUDISJFun_eq_true hxY, NIHProtocol.run_eq_leafOutput_leaf,
        (hrect_mem ℓ x).mp hxR, hout] at hsol
      exact Bool.noConfusion hsol
    simpa [Fintype.card_fin] using (rect ℓ).card_inter_kNoInstances_le_pow (by omega) hdisj
  have htot : (k + 1) ^ n ≤ 2 ^ p.depth * k ^ n := by
    calc (k + 1) ^ n = (kNoInstances k (Fin n)).card := by
          rw [card_kNoInstances, Fintype.card_fin]
      _ ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin p.leafCount ↦ p.leafOutput ℓ = false),
            ((rect ℓ).toFinset ∩ kNoInstances k (Fin n)).card := hcover
      _ ≤ ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin p.leafCount ↦ p.leafOutput ℓ = false),
            k ^ n := Finset.sum_le_sum hleaf_le
      _ ≤ p.leafCount * k ^ n := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin p.leafCount)) _)
      _ ≤ 2 ^ p.depth * k ^ n := Nat.mul_le_mul_right _ p.leafCount_le_two_pow_depth
  have hkpos : (0 : ℝ) < k := by positivity
  have hreal : ((1 + (k : ℝ)⁻¹) ^ n) ≤ (2 : ℝ) ^ p.depth := by
    have h1k : (1 + (k : ℝ)⁻¹) ^ n = (k + 1 : ℝ) ^ n / (k : ℝ) ^ n := by
      rw [← div_pow]; congr 1; field_simp [hkpos.ne']
    rw [h1k, div_le_iff₀ (by positivity)]
    exact_mod_cast htot
  have hpowk : (2 : ℝ) ^ n < ((2 : ℝ) ^ p.depth) ^ k := by
    have h1 : (2 : ℝ) ^ n < ((1 + (k : ℝ)⁻¹) ^ k) ^ n :=
      pow_lt_pow_left₀ (KRect.two_lt_one_add_inv_pow hk) (by norm_num) (Nat.ne_of_gt hn)
    have h2 : ((1 + (k : ℝ)⁻¹) ^ k) ^ n ≤ ((2 : ℝ) ^ p.depth) ^ k := by
      rw [← pow_mul, mul_comm k n, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hreal k
    exact h1.trans_le h2
  have hpow2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (p.depth * k) := by
    simpa [pow_mul] using hpowk
  have hnat : n < p.depth * k := by
    by_contra hle
    have hge : p.depth * k ≤ n := Nat.le_of_not_lt hle
    have : (2 : ℝ) ^ (p.depth * k) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hge
    linarith
  rw [div_lt_iff₀ hkpos]
  exact_mod_cast hnat

/-- Corollary of Theorem 1.1: deterministic NIH communication complexity of `k-UDISJ` is at least
`⌊n / k⌋ + 1` (for `k ≥ 2`, `n ≥ 1`). -/
theorem kUDISJ_det_ecomplexity_lower_bound {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ((n / k + 1 : ℕ) : ℕ∞) ≤
      NIHProtocol.ecomplexity (kUDISJRel k n) (kUDISJDomain k n) := by
  rw [NIHProtocol.le_ecomplexity_iff]
  intro p hp
  have hgt := kUDISJ_det_depth_gt hk hn p hp
  have hkpos : (0 : ℝ) < k := by positivity
  rw [div_lt_iff₀ hkpos] at hgt
  have hnat : n < p.depth * k := by exact_mod_cast hgt
  have hdiv : n / k < p.depth := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  exact_mod_cast hdiv

/-- Non-vacuity witness for Theorem 1.1 on a concrete non-degenerate instance (`k = 2`, `n = 2`):
the full rectangle satisfies the size hypothesis and intersects `D_*`. -/
theorem large_rect_intersects_yes_witness :
    ∃ R : KRect 2 (Fin 2),
      (2 : ℝ) ^ (-(2 : ℝ) / (2 : ℝ)) * ((kNoInstances 2 (Fin 2)).card : ℝ) ≤
        ((R.toFinset ∩ kNoInstances 2 (Fin 2)).card : ℝ) ∧
      (R.toFinset ∩ kYesInstances 2 (Fin 2)).Nonempty := by
  let R : KRect 2 (Fin 2) := ⟨fun _ ↦ Finset.univ⟩
  have htot : R.toFinset = Finset.univ := by
    ext x; simp [R, KRect.mem_toFinset]
  have hsize : (2 : ℝ) ^ (-(2 : ℝ) / (2 : ℝ)) * ((kNoInstances 2 (Fin 2)).card : ℝ) ≤
      ((R.toFinset ∩ kNoInstances 2 (Fin 2)).card : ℝ) := by
    rw [htot, Finset.univ_inter]
    have h2 : (2 : ℝ) ^ (-(2 : ℝ) / (2 : ℝ)) ≤ 1 := by
      have : -(2 : ℝ) / (2 : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
      norm_num
    nlinarith [show (0 : ℝ) ≤ ((kNoInstances 2 (Fin 2)).card : ℝ) by positivity]
  exact ⟨R, hsize, large_rect_intersects_yes (by norm_num) (by norm_num) R hsize⟩

end Papers.arxiv_2309_13517
