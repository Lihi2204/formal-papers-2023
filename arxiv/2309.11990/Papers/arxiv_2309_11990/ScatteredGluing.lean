module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko,
   "On σ-compact Hattori spaces", arXiv:2309.11990 (v1),
   https://arxiv.org/abs/2309.11990v1. Original paper copyright (c) 2023 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Topology.Order.SorgenfreyLine
public import Papers.arxiv_2309_11990.Defs

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Half-Open Interval Gluing and Sorgenfrey Equivalences for Hattori Intervals

This module collects the half-open interval gluing constructions used in the reverse direction of
Proposition 3.2 in Vitalij A. Chatyrko, *On $\sigma$-compact Hattori spaces*
(`arXiv:2309.11990v1`):

1. **Affine rescaling of Sorgenfrey intervals**: `sorgenfreyIcoHomeomorph` rescales
   $[a, b) \subseteq \mathbb{R}_\ell$ onto $[u, v) \subseteq \mathbb{R}_\ell$.
2. **Countable disjoint interval gluing**: `homeomorph_Ico_sorgenfrey_of_disjoint_cover` glues
   Sorgenfrey homeomorphisms on pairwise disjoint half-open subintervals covering $A \cap [a, b)$
   into a homeomorphism $[a, b)_{H(A)} \simeq_t [a, b)_{\mathbb{R}_\ell}$.
3. **Finite interval subtraction and sequential disjointification**: `subtractOneIco` and
   `subtractPrior` convert a countable open cover of $A \cap [u, v)$ by intervals with endpoints
   outside $A$ into a countable pairwise disjoint cover by half-open intervals with endpoints
   outside $A$, yielding `goodIco_of_countable_cover_hereditarilyGood`.

## Main declarations

- `Papers.arxiv_2309_11990.HattoriSpace.mem_hattori_Ico_iff`,
  `Papers.arxiv_2309_11990.HattoriSpace.mem_sorgenfrey_Ico_iff`:
  half-open interval membership criteria in terms of `toReal`.
- `Papers.arxiv_2309_11990.HattoriSpace.GoodIco`: predicate asserting
  $[u, v)_{H(A)} \simeq_t [u, v)_{\mathbb{R}_\ell}$.
- `Papers.arxiv_2309_11990.HattoriSpace.HereditarilyGoodIco`: hereditary `GoodIco` on all
  subintervals $[u, v) \subseteq [p, q)$ with $u, v \notin A$.
- `Papers.arxiv_2309_11990.HattoriSpace.sorgenfreyIcoHomeomorph`: affine homeomorphism between
  half-open intervals in `SorgenfreyLine`.
- `Papers.arxiv_2309_11990.HattoriSpace.continuousAt_of_isOpen_subtype`: continuity at a point of
  an open subset agreeing with a continuous map on that subset.
- `Papers.arxiv_2309_11990.HattoriSpace.homeomorph_Ico_sorgenfrey_of_disjoint_cover`: gluing
  pairwise disjoint good subintervals covering $A \cap [a, b)$.
- `Papers.arxiv_2309_11990.HattoriSpace.goodIco_of_countable_cover_hereditarilyGood`:
  countably many hereditarily good intervals covering $A \cap [u, v)$ yield `GoodIco A u v`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2309.11990v1`).
- Section 3, supporting interval gluing for Proposition 3.2 (`\cite[Theorem 6]{K}` and
  `\cite[Theorem 2.8]{BS}`, lines 290–291).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter Function Set Topology

namespace HattoriSpace

/-- Membership in a half-open interval `Ico (ofReal c) (ofReal d)` in `HattoriSpace A` reduces to
`x.toReal ∈ Ico c d`. -/
lemma mem_hattori_Ico_iff {A : Set ℝ} {x : HattoriSpace A} {c d : ℝ} :
    x ∈ Ico (ofReal (A := A) c) (ofReal d) ↔ x.toReal ∈ Ico c d := by
  simp only [mem_Ico, ← toReal_le_toReal, ← toReal_lt_toReal, toReal_ofReal]

/-- Membership in a half-open interval `Ico (ofReal c) (ofReal d)` in `SorgenfreyLine` reduces to
`y.toReal ∈ Ico c d`. -/
lemma mem_sorgenfrey_Ico_iff {y : TopologicalSpace.SorgenfreyLine} {c d : ℝ} :
    y ∈ Ico (TopologicalSpace.SorgenfreyLine.ofReal c)
      (TopologicalSpace.SorgenfreyLine.ofReal d) ↔ y.toReal ∈ Ico c d := by
  simp only [mem_Ico, ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
    ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
    TopologicalSpace.SorgenfreyLine.toReal_ofReal]

/-- Predicate asserting that the half-open interval `[u, v)` in `HattoriSpace A` is homeomorphic
to the corresponding half-open interval `[u, v)` in `SorgenfreyLine`. -/
def GoodIco (A : Set ℝ) (u v : ℝ) : Prop :=
  Nonempty
    (↥(Ico (ofReal (A := A) u) (ofReal v)) ≃ₜ
      ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
        (TopologicalSpace.SorgenfreyLine.ofReal v)))

/-- Predicate asserting that every subinterval `[u, v) ⊆ [p, q)` with endpoints outside `A`
satisfies `GoodIco A u v`. -/
def HereditarilyGoodIco (A : Set ℝ) (p q : ℝ) : Prop :=
  ∀ u v : ℝ, p ≤ u → v ≤ q → u < v → u ∉ A → v ∉ A → GoodIco A u v

/-- Affine homeomorphism rescaling `[a, b)` onto `[u, v)` in `TopologicalSpace.SorgenfreyLine`. -/
noncomputable def sorgenfreyIcoHomeomorph {a b u v : ℝ} (hab : a < b) (huv : u < v) :
    ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal a)
        (TopologicalSpace.SorgenfreyLine.ofReal b)) ≃ₜ
      ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
        (TopologicalSpace.SorgenfreyLine.ofReal v)) where
  toFun x := ⟨TopologicalSpace.SorgenfreyLine.ofReal
      (u + (v - u) * ((x.1.toReal - a) / (b - a))),
    by
      have hx := x.2
      simp only [mem_sorgenfrey_Ico_iff, TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hx ⊢
      have hba : 0 < b - a := sub_pos.mpr hab
      have hvu : 0 < v - u := sub_pos.mpr huv
      have h0 : 0 ≤ (x.1.toReal - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
      have h1 : (x.1.toReal - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith [hx.2])
      exact ⟨by nlinarith, by nlinarith⟩⟩
  invFun y := ⟨TopologicalSpace.SorgenfreyLine.ofReal
      (a + (b - a) * ((y.1.toReal - u) / (v - u))),
    by
      have hy := y.2
      simp only [mem_sorgenfrey_Ico_iff, TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hy ⊢
      have hba : 0 < b - a := sub_pos.mpr hab
      have hvu : 0 < v - u := sub_pos.mpr huv
      have h0 : 0 ≤ (y.1.toReal - u) / (v - u) := div_nonneg (sub_nonneg.mpr hy.1) hvu.le
      have h1 : (y.1.toReal - u) / (v - u) < 1 := (div_lt_one hvu).mpr (by linarith [hy.2])
      exact ⟨by nlinarith, by nlinarith⟩⟩
  left_inv x := by
    ext
    simp only [TopologicalSpace.SorgenfreyLine.toReal_ofReal]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
    field_simp
    ring
  right_inv y := by
    ext
    simp only [TopologicalSpace.SorgenfreyLine.toReal_ofReal]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
    field_simp
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x ↦ ?_) _
    rw [continuousAt_def]
    intro U hU
    obtain ⟨w, hw, hball⟩ := TopologicalSpace.SorgenfreyLine.mem_nhds_iff_exists_Ico.mp hU
    rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
      TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hw
    have hba : 0 < b - a := sub_pos.mpr hab
    have hvu : 0 < v - u := sub_pos.mpr huv
    let δ : ℝ :=
      (w.toReal - (u + (v - u) * ((x.1.toReal - a) / (b - a)))) * ((b - a) / (v - u))
    have hδ : 0 < δ := mul_pos (sub_pos.mpr hw) (div_pos hba hvu)
    have hnhds : Ico x.1 (x.1 + TopologicalSpace.SorgenfreyLine.ofReal δ) ∈ 𝓝 x.1 := by
      refine (TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).mem_nhds ⟨le_rfl, ?_⟩
      rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_add,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      linarith
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hnhds] with z hz
    apply hball
    dsimp only
    simp only [mem_Ico, ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
      ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
      TopologicalSpace.SorgenfreyLine.toReal_ofReal]
    have hz1 := TopologicalSpace.SorgenfreyLine.toReal_le_toReal.mpr hz.1
    have hz2 := TopologicalSpace.SorgenfreyLine.toReal_lt_toReal.mpr hz.2
    rw [TopologicalSpace.SorgenfreyLine.toReal_add,
      TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hz2
    refine ⟨?_, ?_⟩
    · have : (x.1.toReal - a) / (b - a) ≤ (z.1.toReal - a) / (b - a) :=
        div_le_div_of_nonneg_right (by linarith) hba.le
      nlinarith
    · have h_lt : (z.1.toReal - a) / (b - a) < (x.1.toReal - a) / (b - a) + δ / (b - a) := by
        rw [← add_div]
        exact div_lt_div_of_pos_right (by linarith) hba
      have hmul : (v - u) * (δ / (b - a)) =
          w.toReal - (u + (v - u) * ((x.1.toReal - a) / (b - a))) := by
        dsimp [δ]
        have hba0 : b - a ≠ 0 := hba.ne'
        have hvu0 : v - u ≠ 0 := hvu.ne'
        field_simp
      nlinarith
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun y ↦ ?_) _
    rw [continuousAt_def]
    intro U hU
    obtain ⟨w, hw, hball⟩ := TopologicalSpace.SorgenfreyLine.mem_nhds_iff_exists_Ico.mp hU
    rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
      TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hw
    have hba : 0 < b - a := sub_pos.mpr hab
    have hvu : 0 < v - u := sub_pos.mpr huv
    let δ : ℝ :=
      (w.toReal - (a + (b - a) * ((y.1.toReal - u) / (v - u)))) * ((v - u) / (b - a))
    have hδ : 0 < δ := mul_pos (sub_pos.mpr hw) (div_pos hvu hba)
    have hnhds : Ico y.1 (y.1 + TopologicalSpace.SorgenfreyLine.ofReal δ) ∈ 𝓝 y.1 := by
      refine (TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).mem_nhds ⟨le_rfl, ?_⟩
      rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_add,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      linarith
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hnhds] with z hz
    apply hball
    dsimp only
    simp only [mem_Ico, ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
      ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
      TopologicalSpace.SorgenfreyLine.toReal_ofReal]
    have hz1 := TopologicalSpace.SorgenfreyLine.toReal_le_toReal.mpr hz.1
    have hz2 := TopologicalSpace.SorgenfreyLine.toReal_lt_toReal.mpr hz.2
    rw [TopologicalSpace.SorgenfreyLine.toReal_add,
      TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hz2
    refine ⟨?_, ?_⟩
    · have : (y.1.toReal - u) / (v - u) ≤ (z.1.toReal - u) / (v - u) :=
        div_le_div_of_nonneg_right (by linarith) hvu.le
      nlinarith
    · have h_lt : (z.1.toReal - u) / (v - u) < (y.1.toReal - u) / (v - u) + δ / (v - u) := by
        rw [← add_div]
        exact div_lt_div_of_pos_right (by linarith) hvu
      have hmul : (b - a) * (δ / (v - u)) =
          w.toReal - (a + (b - a) * ((y.1.toReal - u) / (v - u))) := by
        dsimp [δ]
        have hba0 : b - a ≠ 0 := hba.ne'
        have hvu0 : v - u ≠ 0 := hvu.ne'
        field_simp
      nlinarith

/-- If `f` agrees on an open set `V` with a continuous map `g : ↥V → Y`, then `f` is continuous
at every point of `V`. -/
lemma continuousAt_of_isOpen_subtype {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {V : Set X} (hV : IsOpen V) {g : ↥V → Y}
    (hg : Continuous g) (hfg : ∀ z (hz : z ∈ V), f z = g ⟨z, hz⟩) {x : X} (hx : x ∈ V) :
    ContinuousAt f x := by
  rw [continuousAt_def]
  intro U hU
  have hU' : g ⁻¹' U ∈ 𝓝 (⟨x, hx⟩ : ↥V) :=
    hg.continuousAt.preimage_mem_nhds (by
      have heq : f x = g ⟨x, hx⟩ := hfg x hx
      rwa [heq] at hU)
  rw [nhds_subtype_eq_comap] at hU'
  obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU'
  filter_upwards [hW, hV.mem_nhds hx] with z hzW hzV
  change f z ∈ U
  rw [hfg z hzV]
  exact hWU hzW

/-- Glues Sorgenfrey equivalences on pairwise disjoint subintervals `[p i, q i) ⊆ [a, b)`
covering `A ∩ [a, b)` (with endpoints outside `A`) into `GoodIco A a b`. -/
lemma homeomorph_Ico_sorgenfrey_of_disjoint_cover {A : Set ℝ} {a b : ℝ}
    {ι : Type*} {p q : ι → ℝ}
    (hpq_sub : ∀ i, p i < q i ∧ p i ∉ A ∧ q i ∉ A ∧ Ico (p i) (q i) ⊆ Ico a b)
    (hpq_disj : Pairwise (Disjoint on fun i ↦ Ico (p i) (q i)))
    (hA_cov : A ∩ Ico a b ⊆ ⋃ i, Ico (p i) (q i))
    (hhom : ∀ i, GoodIco A (p i) (q i)) :
    GoodIco A a b := by
  classical
  let h : ∀ i, ↥(Ico (ofReal (A := A) (p i)) (ofReal (q i))) ≃ₜ
      ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (p i))
        (TopologicalSpace.SorgenfreyLine.ofReal (q i))) := fun i ↦ (hhom i).some
  have huniq : ∀ {r : ℝ} {i j : ι}, r ∈ Ico (p i) (q i) → r ∈ Ico (p j) (q j) → i = j := by
    intro r i j hi hj
    by_contra hne
    exact Set.disjoint_left.mp (hpq_disj hne) hi hj
  let toFun : ↥(Ico (ofReal (A := A) a) (ofReal b)) →
      ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal a)
        (TopologicalSpace.SorgenfreyLine.ofReal b)) := fun x ↦
    if hex : ∃ i, x.1.toReal ∈ Ico (p i) (q i) then
      let i := hex.choose
      let y := h i ⟨x.1, mem_hattori_Ico_iff.mpr hex.choose_spec⟩
      ⟨y.1, mem_sorgenfrey_Ico_iff.mpr ((hpq_sub i).2.2.2 (mem_sorgenfrey_Ico_iff.mp y.2))⟩
    else
      ⟨TopologicalSpace.SorgenfreyLine.ofReal x.1.toReal,
        mem_sorgenfrey_Ico_iff.mpr (by
          simpa only [TopologicalSpace.SorgenfreyLine.toReal_ofReal] using
            mem_hattori_Ico_iff.mp x.2)⟩
  let invFun : ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal a)
        (TopologicalSpace.SorgenfreyLine.ofReal b)) →
      ↥(Ico (ofReal (A := A) a) (ofReal b)) := fun y ↦
    if hex : ∃ i, y.1.toReal ∈ Ico (p i) (q i) then
      let i := hex.choose
      let x := (h i).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hex.choose_spec⟩
      ⟨x.1, mem_hattori_Ico_iff.mpr ((hpq_sub i).2.2.2 (mem_hattori_Ico_iff.mp x.2))⟩
    else
      ⟨ofReal y.1.toReal,
        mem_hattori_Ico_iff.mpr (by simpa only [toReal_ofReal] using mem_sorgenfrey_Ico_iff.mp y.2)⟩
  have hto_eq : ∀ (x : ↥(Ico (ofReal (A := A) a) (ofReal b))) (i : ι)
      (hx : x.1.toReal ∈ Ico (p i) (q i)),
      (toFun x).1 = (h i ⟨x.1, mem_hattori_Ico_iff.mpr hx⟩).1 := by
    intro x i hx
    have hex : ∃ j, x.1.toReal ∈ Ico (p j) (q j) := ⟨i, hx⟩
    dsimp only [toFun]
    rw [dite_eq_left hex]
    set j := hex.choose
    have hj_spec : x.1.toReal ∈ Ico (p j) (q j) := hex.choose_spec
    have hj_eq : j = i := huniq hj_spec hx
    subst hj_eq
    rfl
  have hinv_eq : ∀ (y : ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal a)
        (TopologicalSpace.SorgenfreyLine.ofReal b))) (i : ι)
      (hy : y.1.toReal ∈ Ico (p i) (q i)),
      (invFun y).1 = ((h i).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hy⟩).1 := by
    intro y i hy
    have hex : ∃ j, y.1.toReal ∈ Ico (p j) (q j) := ⟨i, hy⟩
    dsimp only [invFun]
    rw [dite_eq_left hex]
    set j := hex.choose
    have hj_spec : y.1.toReal ∈ Ico (p j) (q j) := hex.choose_spec
    have hj_eq : j = i := huniq hj_spec hy
    subst hj_eq
    rfl
  have hleft : LeftInverse invFun toFun := by
    intro x
    ext
    by_cases hex : ∃ i, x.1.toReal ∈ Ico (p i) (q i)
    · obtain ⟨i, hx⟩ := hex
      have hy : (toFun x).1.toReal ∈ Ico (p i) (q i) := by
        rw [hto_eq x i hx]
        exact mem_sorgenfrey_Ico_iff.mp (h i ⟨x.1, mem_hattori_Ico_iff.mpr hx⟩).2
      rw [hinv_eq (toFun x) i hy]
      have hsub_eq : (⟨(toFun x).1, mem_sorgenfrey_Ico_iff.mpr hy⟩ :
          ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (p i))
            (TopologicalSpace.SorgenfreyLine.ofReal (q i)))) =
          h i ⟨x.1, mem_hattori_Ico_iff.mpr hx⟩ :=
        Subtype.ext (hto_eq x i hx)
      rw [hsub_eq, (h i).symm_apply_apply]
    · have hto_x : (toFun x).1 = TopologicalSpace.SorgenfreyLine.ofReal x.1.toReal := by
        dsimp only [toFun]; rw [dite_eq_right hex]
      have hex' : ¬ ∃ i, (toFun x).1.toReal ∈ Ico (p i) (q i) := by
        simpa [hto_x] using hex
      dsimp only [invFun]
      rw [dite_eq_right hex']
      simp [hto_x]
  have hright : RightInverse invFun toFun := by
    intro y
    ext
    by_cases hex : ∃ i, y.1.toReal ∈ Ico (p i) (q i)
    · obtain ⟨i, hy⟩ := hex
      have hx : (invFun y).1.toReal ∈ Ico (p i) (q i) := by
        rw [hinv_eq y i hy]
        exact mem_hattori_Ico_iff.mp ((h i).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hy⟩).2
      rw [hto_eq (invFun y) i hx]
      have hsub_eq : (⟨(invFun y).1, mem_hattori_Ico_iff.mpr hx⟩ :
          ↥(Ico (ofReal (A := A) (p i)) (ofReal (q i)))) =
          (h i).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hy⟩ := Subtype.ext (hinv_eq y i hy)
      rw [hsub_eq, (h i).apply_symm_apply]
    · have hinv_y : (invFun y).1 = ofReal y.1.toReal := by
        dsimp only [invFun]; rw [dite_eq_right hex]
      have hex' : ¬ ∃ i, (invFun y).1.toReal ∈ Ico (p i) (q i) := by
        simpa [hinv_y] using hex
      dsimp only [toFun]
      rw [dite_eq_right hex']
      simp [hinv_y]
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hex : ∃ i, x.1.toReal ∈ Ico (p i) (q i)
    · obtain ⟨i, hx⟩ := hex
      let V : Set ↥(Ico (ofReal (A := A) a) (ofReal b)) :=
        Subtype.val ⁻¹' Ico (ofReal (A := A) (p i)) (ofReal (q i))
      have hV_open : IsOpen V :=
        (isOpen_Ico_of_notMem (hpq_sub i).2.1).preimage continuous_subtype_val
      have hxV : x ∈ V := mem_hattori_Ico_iff.mpr hx
      let incl : ↥V → ↥(Ico (ofReal (A := A) (p i)) (ofReal (q i))) := fun z ↦ ⟨z.1.1, z.2⟩
      have hincl : Continuous incl :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      let g : ↥V → ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal a)
          (TopologicalSpace.SorgenfreyLine.ofReal b)) := fun z ↦
        ⟨(h i (incl z)).1,
          mem_sorgenfrey_Ico_iff.mpr ((hpq_sub i).2.2.2
            (mem_sorgenfrey_Ico_iff.mp (h i (incl z)).2))⟩
      have hg_cont : Continuous g :=
        (continuous_subtype_val.comp ((h i).continuous.comp hincl)).subtype_mk _
      exact continuousAt_of_isOpen_subtype hV_open hg_cont
        (fun z hz ↦ Subtype.ext (hto_eq z i (mem_hattori_Ico_iff.mp hz))) hxV
    · have hx_mem : x.1.toReal ∈ Ico a b := mem_hattori_Ico_iff.mp x.2
      have hx_notA : x.1.toReal ∉ A := fun hxA ↦
        hex (mem_iUnion.mp (hA_cov ⟨hxA, hx_mem⟩))
      rw [continuousAt_def]
      intro U hU
      have hto_x : toFun x = ⟨TopologicalSpace.SorgenfreyLine.ofReal x.1.toReal,
          mem_sorgenfrey_Ico_iff.mpr (by
            simpa only [TopologicalSpace.SorgenfreyLine.toReal_ofReal] using hx_mem)⟩ := by
        dsimp only [toFun]; exact dite_eq_right hex
      change U ∈ 𝓝 (toFun x) at hU
      rw [hto_x, nhds_subtype_eq_comap] at hU
      obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU
      obtain ⟨w, hw, hballW⟩ := TopologicalSpace.SorgenfreyLine.mem_nhds_iff_exists_Ico.mp hW
      rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hw
      let ε : ℝ := if hex2 : ∃ i₀, w.toReal ∈ Ico (p i₀) (q i₀) then
        p hex2.choose - x.1.toReal
      else w.toReal - x.1.toReal
      have hε : 0 < ε := by
        dsimp only [ε]
        split_ifs with hex2
        · by_contra hle
          push Not at hle
          exact hex ⟨hex2.choose, by linarith, hw.trans hex2.choose_spec.2⟩
        · exact sub_pos.mpr hw
      have hε_le : x.1.toReal + ε ≤ w.toReal := by
        dsimp only [ε]
        split_ifs with hex2
        · linarith [hex2.choose_spec.1]
        · linarith
      have hV_nhds : Subtype.val ⁻¹' Ico (ofReal (A := A) x.1.toReal)
          (ofReal (x.1.toReal + ε)) ∈ 𝓝 x := by
        rw [nhds_subtype_eq_comap]
        exact Filter.mem_comap.mpr ⟨Ico (ofReal (A := A) x.1.toReal) (ofReal (x.1.toReal + ε)),
          (isOpen_Ico_of_notMem hx_notA).mem_nhds
            (by rw [ofReal_toReal]; exact ⟨le_rfl, ofReal_lt_ofReal.mpr (by linarith)⟩),
          Set.Subset.rfl⟩
      filter_upwards [hV_nhds] with z hz
      have hz_ico : z.1.toReal ∈ Ico x.1.toReal (x.1.toReal + ε) := mem_hattori_Ico_iff.mp hz
      apply hWU
      apply hballW
      rw [mem_Ico, ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
        ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      by_cases hez : ∃ i, z.1.toReal ∈ Ico (p i) (q i)
      · obtain ⟨i, hzi⟩ := hez
        rw [hto_eq z i hzi]
        have hy : (h i ⟨z.1, mem_hattori_Ico_iff.mpr hzi⟩).1.toReal ∈ Ico (p i) (q i) :=
          mem_sorgenfrey_Ico_iff.mp (h i ⟨z.1, mem_hattori_Ico_iff.mpr hzi⟩).2
        have hpi : x.1.toReal ≤ p i := by
          by_contra hlt
          push Not at hlt
          exact hex ⟨i, hlt.le, hz_ico.1.trans_lt hzi.2⟩
        have hqi : q i ≤ x.1.toReal + ε := by
          by_contra hgt
          push Not at hgt
          by_cases hex2 : ∃ i₀, w.toReal ∈ Ico (p i₀) (q i₀)
          · have hε_eq : ε = p hex2.choose - x.1.toReal := by
              dsimp [ε]; exact dite_eq_left hex2
            have hp_in : p hex2.choose ∈ Ico (p i) (q i) :=
              ⟨by linarith [hzi.1, hz_ico.2, hε_eq], by linarith [hgt, hε_eq]⟩
            have hp_self : p hex2.choose ∈ Ico (p hex2.choose) (q hex2.choose) :=
              ⟨le_rfl, (hpq_sub hex2.choose).1⟩
            have hi_eq : hex2.choose = i := huniq hp_self hp_in
            linarith [hzi.1, hz_ico.2, hε_eq, congrArg p hi_eq]
          · have hε_eq : ε = w.toReal - x.1.toReal := by dsimp [ε]; exact dite_eq_right hex2
            exact hex2 ⟨i, by linarith [hzi.1, hz_ico.2, hε_eq], by linarith [hgt, hε_eq]⟩
        exact ⟨hpi.trans hy.1, hy.2.trans_le (hqi.trans hε_le)⟩
      · have hto_z : (toFun z).1 = TopologicalSpace.SorgenfreyLine.ofReal z.1.toReal := by
          dsimp only [toFun]; rw [dite_eq_right hez]
        rw [hto_z, TopologicalSpace.SorgenfreyLine.toReal_ofReal]
        exact ⟨hz_ico.1, hz_ico.2.trans_le hε_le⟩
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hex : ∃ i, y.1.toReal ∈ Ico (p i) (q i)
    · obtain ⟨i, hy⟩ := hex
      let V : Set ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal a)
          (TopologicalSpace.SorgenfreyLine.ofReal b)) :=
        Subtype.val ⁻¹' Ico (TopologicalSpace.SorgenfreyLine.ofReal (p i))
          (TopologicalSpace.SorgenfreyLine.ofReal (q i))
      have hV_open : IsOpen V :=
        (TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).preimage continuous_subtype_val
      have hyV : y ∈ V := mem_sorgenfrey_Ico_iff.mpr hy
      let incl : ↥V → ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (p i))
          (TopologicalSpace.SorgenfreyLine.ofReal (q i))) := fun z ↦ ⟨z.1.1, z.2⟩
      have hincl : Continuous incl :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      let g : ↥V → ↥(Ico (ofReal (A := A) a) (ofReal b)) := fun z ↦
        ⟨((h i).symm (incl z)).1,
          mem_hattori_Ico_iff.mpr ((hpq_sub i).2.2.2
            (mem_hattori_Ico_iff.mp ((h i).symm (incl z)).2))⟩
      have hg_cont : Continuous g :=
        (continuous_subtype_val.comp ((h i).symm.continuous.comp hincl)).subtype_mk _
      exact continuousAt_of_isOpen_subtype hV_open hg_cont
        (fun z hz ↦ Subtype.ext (hinv_eq z i (mem_sorgenfrey_Ico_iff.mp hz))) hyV
    · have hy_mem : y.1.toReal ∈ Ico a b := mem_sorgenfrey_Ico_iff.mp y.2
      have hy_notA : y.1.toReal ∉ A := fun hyA ↦
        hex (mem_iUnion.mp (hA_cov ⟨hyA, hy_mem⟩))
      rw [continuousAt_def]
      intro U hU
      have hinv_y : invFun y = ⟨ofReal y.1.toReal,
          mem_hattori_Ico_iff.mpr (by simpa only [toReal_ofReal] using hy_mem)⟩ := by
        dsimp only [invFun]; exact dite_eq_right hex
      change U ∈ 𝓝 (invFun y) at hU
      rw [hinv_y, nhds_subtype_eq_comap] at hU
      obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU
      obtain ⟨δ₀, hδ₀, hballW⟩ := (hasBasis_nhds_of_notMem hy_notA).mem_iff.mp hW
      let ε : ℝ := if hex2 : ∃ i₀, y.1.toReal + δ₀ ∈ Ico (p i₀) (q i₀) then
        p hex2.choose - y.1.toReal
      else δ₀
      have hε : 0 < ε := by
        dsimp only [ε]
        split_ifs with hex2
        · by_contra hle
          push Not at hle
          exact hex ⟨hex2.choose, by linarith,
            (by linarith : y.1.toReal < y.1.toReal + δ₀).trans hex2.choose_spec.2⟩
        · exact hδ₀
      have hε_le : ε ≤ δ₀ := by
        dsimp only [ε]
        split_ifs with hex2
        · linarith [hex2.choose_spec.1]
        · exact le_rfl
      have hV_nhds : Subtype.val ⁻¹' Ico y.1
          (y.1 + TopologicalSpace.SorgenfreyLine.ofReal ε) ∈ 𝓝 y := by
        rw [nhds_subtype_eq_comap]
        refine Filter.mem_comap.mpr ⟨Ico y.1 (y.1 + TopologicalSpace.SorgenfreyLine.ofReal ε),
          (TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).mem_nhds ⟨le_rfl, ?_⟩,
          Set.Subset.rfl⟩
        rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
          TopologicalSpace.SorgenfreyLine.toReal_add,
          TopologicalSpace.SorgenfreyLine.toReal_ofReal]
        linarith
      filter_upwards [hV_nhds] with z hz
      have hz1 := TopologicalSpace.SorgenfreyLine.toReal_le_toReal.mpr hz.1
      have hz2 := TopologicalSpace.SorgenfreyLine.toReal_lt_toReal.mpr hz.2
      rw [TopologicalSpace.SorgenfreyLine.toReal_add,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hz2
      apply hWU
      apply hballW
      rw [toReal_ofReal]
      by_cases hez : ∃ i, z.1.toReal ∈ Ico (p i) (q i)
      · obtain ⟨i, hzi⟩ := hez
        rw [hinv_eq z i hzi]
        have hx : ((h i).symm ⟨z.1, mem_sorgenfrey_Ico_iff.mpr hzi⟩).1.toReal ∈ Ico (p i) (q i) :=
          mem_hattori_Ico_iff.mp ((h i).symm ⟨z.1, mem_sorgenfrey_Ico_iff.mpr hzi⟩).2
        have hpi : y.1.toReal ≤ p i := by
          by_contra hlt
          push Not at hlt
          exact hex ⟨i, hlt.le, hz1.trans_lt hzi.2⟩
        have hqi : q i ≤ y.1.toReal + ε := by
          by_contra hgt
          push Not at hgt
          by_cases hex2 : ∃ i₀, y.1.toReal + δ₀ ∈ Ico (p i₀) (q i₀)
          · have hε_eq : ε = p hex2.choose - y.1.toReal := by
              dsimp [ε]; exact dite_eq_left hex2
            have hp_in : p hex2.choose ∈ Ico (p i) (q i) :=
              ⟨by linarith [hzi.1, hz2, hε_eq], by linarith [hgt, hε_eq]⟩
            have hp_self : p hex2.choose ∈ Ico (p hex2.choose) (q hex2.choose) :=
              ⟨le_rfl, (hpq_sub hex2.choose).1⟩
            have hi_eq : hex2.choose = i := huniq hp_self hp_in
            linarith [hzi.1, hz2, hε_eq, congrArg p hi_eq]
          · have hε_eq : ε = δ₀ := by dsimp [ε]; exact dite_eq_right hex2
            exact hex2 ⟨i, by linarith [hzi.1, hz2, hε_eq], by linarith [hgt, hε_eq]⟩
        exact mem_hattori_Ico_iff.mpr ⟨hpi.trans hx.1, hx.2.trans_le (by linarith)⟩
      · have hinv_z : (invFun z).1 = ofReal z.1.toReal := by
          dsimp only [invFun]; rw [dite_eq_right hez]
        rw [hinv_z]
        exact ⟨ofReal_le_ofReal.mpr hz1, ofReal_lt_ofReal.mpr (by linarith)⟩
  exact ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }⟩

/-- Subtract one half-open interval `Ico r s` from `Ico a b`, returning up to two pairwise
disjoint half-open intervals whose union is `Ico a b \ Ico r s`. -/
private noncomputable def subtractOneIco (r s : ℝ) (ivl : ℝ × ℝ) : List (ℝ × ℝ) :=
  let a := ivl.1
  let b := ivl.2
  if b ≤ a then []
  else if s ≤ r ∨ s ≤ a ∨ b ≤ r then [(a, b)]
  else if a < r ∧ s < b then [(a, r), (s, b)]
  else if a < r then [(a, r)]
  else if s < b then [(s, b)]
  else []

private lemma subtractOneIco_spec {r s a b : ℝ} (hab : a < b) :
    (∀ pq ∈ subtractOneIco r s (a, b),
      pq.1 < pq.2 ∧ (pq.1 = a ∨ pq.1 = s) ∧ (pq.2 = b ∨ pq.2 = r)) ∧
      (subtractOneIco r s (a, b)).Pairwise
        (fun x y ↦ Disjoint (Ico x.1 x.2) (Ico y.1 y.2)) ∧
      (⋃ pq ∈ subtractOneIco r s (a, b), Ico pq.1 pq.2) = Ico a b \ Ico r s := by
  dsimp only [subtractOneIco]
  have hnot : ¬ b ≤ a := not_le.mpr hab
  rw [ite_eq_right hnot]
  split_ifs with hdisj hboth hleft hright
  · refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · intro pq hpq
      simp only [List.mem_singleton] at hpq
      subst hpq
      exact ⟨hab, Or.inl rfl, Or.inl rfl⟩
    · ext x
      simp only [List.mem_singleton, iUnion_iUnion_eq_left, Set.mem_sdiff, mem_Ico]
      constructor
      · intro hx
        refine ⟨hx, fun hxrs ↦ ?_⟩
        rcases hdisj with h1 | h2 | h3 <;> linarith [hx.1, hx.2, hxrs.1, hxrs.2]
      · rintro ⟨hx, _⟩; exact hx
  · have hrs : r < s := by
      by_contra hle; exact hdisj (Or.inl (not_lt.mp hle))
    refine ⟨?_, ?_, ?_⟩
    · intro pq hpq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with rfl | rfl
      · exact ⟨hboth.1, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨hboth.2, Or.inr rfl, Or.inl rfl⟩
    · refine List.pairwise_pair.mpr ?_
      rw [Set.disjoint_left]
      intro x hx1 hx2
      dsimp only at hx1 hx2
      linarith [hx1.2, hx2.1]
    · ext x
      simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, exists_prop,
        Set.mem_sdiff, mem_Ico]
      constructor
      · rintro ⟨pq, rfl | rfl, hxpq⟩
        · exact ⟨⟨hxpq.1, hxpq.2.trans (hrs.trans hboth.2)⟩, fun ⟨hr, _⟩ ↦ by linarith [hxpq.2]⟩
        · exact ⟨⟨(hboth.1.trans hrs).le.trans hxpq.1, hxpq.2⟩,
            fun ⟨_, hs⟩ ↦ by linarith [hxpq.1]⟩
      · rintro ⟨⟨hax, hxb⟩, hnotrs⟩
        by_cases hxr : x < r
        · exact ⟨(a, r), Or.inl rfl, hax, hxr⟩
        · push Not at hxr
          by_cases hxs : x < s
          · exact absurd ⟨hxr, hxs⟩ hnotrs
          · exact ⟨(s, b), Or.inr rfl, not_lt.mp hxs, hxb⟩
  · have hbs : b ≤ s := by
      by_contra hlt; exact hboth ⟨hleft, not_le.mp hlt⟩
    have hrb : r < b := by
      by_contra hle; exact hdisj (Or.inr (Or.inr (not_lt.mp hle)))
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · intro pq hpq
      simp only [List.mem_singleton] at hpq
      subst hpq
      exact ⟨hleft, Or.inl rfl, Or.inr rfl⟩
    · ext x
      simp only [List.mem_singleton, iUnion_iUnion_eq_left, Set.mem_sdiff, mem_Ico]
      constructor
      · intro hx; exact ⟨⟨hx.1, hx.2.trans hrb⟩, fun ⟨hr, _⟩ ↦ by linarith⟩
      · rintro ⟨⟨hax, hxb⟩, hnotrs⟩
        refine ⟨hax, ?_⟩
        by_contra hrx
        exact hnotrs ⟨not_lt.mp hrx, hxb.trans_le hbs⟩
  · have hra : r ≤ a := by
      by_contra hlt; exact hleft (not_le.mp hlt)
    have has : a < s := by
      by_contra hle; exact hdisj (Or.inr (Or.inl (not_lt.mp hle)))
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · intro pq hpq
      simp only [List.mem_singleton] at hpq
      subst hpq
      exact ⟨hright, Or.inr rfl, Or.inl rfl⟩
    · ext x
      simp only [List.mem_singleton, iUnion_iUnion_eq_left, Set.mem_sdiff, mem_Ico]
      constructor
      · intro hx; exact ⟨⟨has.le.trans hx.1, hx.2⟩, fun ⟨_, hs⟩ ↦ by linarith⟩
      · rintro ⟨⟨hax, hxb⟩, hnotrs⟩
        refine ⟨?_, hxb⟩
        by_contra hxs
        exact hnotrs ⟨hra.trans hax, not_le.mp hxs⟩
  · refine ⟨?_, List.Pairwise.nil, ?_⟩
    · intro pq hpq; simp at hpq
    · have hra : r ≤ a := not_lt.mp hleft
      have hbs : b ≤ s := not_lt.mp hright
      ext x
      simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty, mem_empty_iff_false,
        Set.mem_sdiff, mem_Ico, false_iff]
      rintro ⟨hx, hnot⟩
      exact hnot ⟨hra.trans hx.1, hx.2.trans_le hbs⟩

private lemma pairwise_flatMap_of_forall {α β : Type*} {l : List α} {f : α → List β}
    {R : β → β → Prop}
    (hf : ∀ a ∈ l, (f a).Pairwise R)
    (hl : l.Pairwise (fun a₁ a₂ ↦ ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, R b₁ b₂)) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hl
    refine ⟨hf a (by simp), ih (fun b hb ↦ hf b (by simp [hb])) hl.2, ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rw [List.mem_flatMap] at hb₂
    obtain ⟨a₂, ha₂, hb₂'⟩ := hb₂
    exact hl.1 a₂ ha₂ b₁ hb₁ b₂ hb₂'

/-- Subtract all prior intervals `[p₀ k, q₀ k)` for `k < n` sequentially from `[p₀ n, q₀ n)`. -/
private noncomputable def subtractPrior (p₀ q₀ : ℕ → ℝ) (n : ℕ) : ℕ → List (ℝ × ℝ)
  | 0 => if p₀ n < q₀ n then [(p₀ n, q₀ n)] else []
  | k + 1 => (subtractPrior p₀ q₀ n k).flatMap (subtractOneIco (p₀ k) (q₀ k))

private lemma subtractPrior_spec {A : Set ℝ} {p₀ q₀ : ℕ → ℝ}
    (hpq₀ : ∀ n, p₀ n < q₀ n ∧ p₀ n ∉ A ∧ q₀ n ∉ A) (n k : ℕ) :
    (∀ pq ∈ subtractPrior p₀ q₀ n k,
      pq.1 < pq.2 ∧ pq.1 ∉ A ∧ pq.2 ∉ A ∧ Ico pq.1 pq.2 ⊆ Ico (p₀ n) (q₀ n)) ∧
      (subtractPrior p₀ q₀ n k).Pairwise (fun x y ↦ Disjoint (Ico x.1 x.2) (Ico y.1 y.2)) ∧
      (⋃ pq ∈ subtractPrior p₀ q₀ n k, Ico pq.1 pq.2) =
        Ico (p₀ n) (q₀ n) \ ⋃ j ∈ Finset.range k, Ico (p₀ j) (q₀ j) := by
  induction k with
  | zero =>
    dsimp only [subtractPrior]
    rw [ite_eq_left (hpq₀ n).1]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rintro pq hpq
      simp only [List.mem_singleton] at hpq
      subst hpq
      exact ⟨(hpq₀ n).1, (hpq₀ n).2.1, (hpq₀ n).2.2, Set.Subset.rfl⟩
    · simp
  | succ k ih =>
    obtain ⟨ih_inv, ih_pw, ih_cov⟩ := ih
    dsimp only [subtractPrior]
    have hspec : ∀ pq ∈ subtractPrior p₀ q₀ n k,
        (∀ uv ∈ subtractOneIco (p₀ k) (q₀ k) pq,
          uv.1 < uv.2 ∧ uv.1 ∉ A ∧ uv.2 ∉ A ∧ Ico uv.1 uv.2 ⊆ Ico pq.1 pq.2 ∧
          Ico uv.1 uv.2 ⊆ Ico (p₀ n) (q₀ n)) ∧
        (subtractOneIco (p₀ k) (q₀ k) pq).Pairwise
          (fun x y ↦ Disjoint (Ico x.1 x.2) (Ico y.1 y.2)) ∧
        (⋃ uv ∈ subtractOneIco (p₀ k) (q₀ k) pq, Ico uv.1 uv.2) =
          Ico pq.1 pq.2 \ Ico (p₀ k) (q₀ k) := by
      intro pq hpq
      obtain ⟨hpq_lt, hpq1, hpq2, hpq_sub⟩ := ih_inv pq hpq
      obtain ⟨hs1, hs2, hs3⟩ := subtractOneIco_spec (r := p₀ k) (s := q₀ k) hpq_lt
      refine ⟨fun uv huv ↦ ?_, hs2, hs3⟩
      obtain ⟨huv_lt, h1, h2⟩ := hs1 uv huv
      have huv_sub : Ico uv.1 uv.2 ⊆ Ico pq.1 pq.2 := by
        intro x hx
        have hmem : x ∈ ⋃ uv ∈ subtractOneIco (p₀ k) (q₀ k) pq, Ico uv.1 uv.2 :=
          Set.mem_iUnion₂.mpr ⟨uv, huv, hx⟩
        rw [hs3] at hmem
        exact hmem.1
      refine ⟨huv_lt, ?_, ?_, huv_sub, huv_sub.trans hpq_sub⟩
      · rcases h1 with h1' | h1' <;> rw [h1'] <;> [exact hpq1; exact (hpq₀ k).2.2]
      · rcases h2 with h2' | h2' <;> rw [h2'] <;> [exact hpq2; exact (hpq₀ k).2.1]
    refine ⟨?_, ?_, ?_⟩
    · intro uv huv
      rw [List.mem_flatMap] at huv
      obtain ⟨pq, hpq, huv'⟩ := huv
      have h := (hspec pq hpq).1 uv huv'
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
    · refine pairwise_flatMap_of_forall (fun pq hpq ↦ (hspec pq hpq).2.1) ?_
      have h_sub : ∀ pq ∈ subtractPrior p₀ q₀ n k,
          ∀ uv ∈ subtractOneIco (p₀ k) (q₀ k) pq, Ico uv.1 uv.2 ⊆ Ico pq.1 pq.2 :=
        fun pq hpq uv huv ↦ ((hspec pq hpq).1 uv huv).2.2.2.1
      clear hspec ih_inv ih_cov
      generalize subtractPrior p₀ q₀ n k = L at ih_pw h_sub ⊢
      induction L with
      | nil => simp
      | cons hd tl iht =>
        rw [List.pairwise_cons] at ih_pw ⊢
        refine ⟨fun b hb uv₁ huv₁ uv₂ huv₂ ↦ ?_,
          iht ih_pw.2 (fun pq hpq ↦ h_sub pq (List.mem_cons_of_mem _ hpq))⟩
        exact (ih_pw.1 b hb).mono (h_sub hd (List.mem_cons_self ..) uv₁ huv₁)
          (h_sub b (List.mem_cons_of_mem _ hb) uv₂ huv₂)
    · ext x
      simp only [Set.mem_iUnion, List.mem_flatMap, exists_prop, Set.mem_sdiff, Finset.mem_range]
      constructor
      · rintro ⟨uv, ⟨pq, hpq, huv⟩, hx⟩
        have hmem : x ∈ Ico pq.1 pq.2 \ Ico (p₀ k) (q₀ k) := by
          rw [← (hspec pq hpq).2.2]
          exact Set.mem_iUnion₂.mpr ⟨uv, huv, hx⟩
        have hcov : x ∈ Ico (p₀ n) (q₀ n) \ ⋃ j ∈ Finset.range k, Ico (p₀ j) (q₀ j) := by
          rw [← ih_cov]
          exact Set.mem_iUnion₂.mpr ⟨pq, hpq, hmem.1⟩
        simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, exists_prop] at hcov
        refine ⟨hcov.1, ?_⟩
        rintro ⟨j, hj, hxj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · exact hcov.2 ⟨j, hjk, hxj⟩
        · exact hmem.2 hxj
      · rintro ⟨hxab, hnot⟩
        have hcov : x ∈ Ico (p₀ n) (q₀ n) \ ⋃ j ∈ Finset.range k, Ico (p₀ j) (q₀ j) := by
          simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, exists_prop]
          exact ⟨hxab, fun ⟨j, hj, hxj⟩ ↦ hnot ⟨j, Nat.lt_succ_of_lt hj, hxj⟩⟩
        rw [← ih_cov] at hcov
        simp only [Set.mem_iUnion, exists_prop] at hcov
        obtain ⟨pq, hpq, hxpq⟩ := hcov
        have hmem : x ∈ Ico pq.1 pq.2 \ Ico (p₀ k) (q₀ k) :=
          ⟨hxpq, fun hxk ↦ hnot ⟨k, Nat.lt_succ_self k, hxk⟩⟩
        rw [← (hspec pq hpq).2.2] at hmem
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨uv, huv, hxuv⟩ := hmem
        exact ⟨uv, ⟨pq, hpq, huv⟩, hxuv⟩

private lemma subtractPrior_disjoint_diff {A : Set ℝ} {p₀ q₀ : ℕ → ℝ}
    (hpq₀ : ∀ n, p₀ n < q₀ n ∧ p₀ n ∉ A ∧ q₀ n ∉ A) {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂)
    {pq₁ pq₂ : ℝ × ℝ} (h₁ : pq₁ ∈ subtractPrior p₀ q₀ n₁ n₁)
    (h₂ : pq₂ ∈ subtractPrior p₀ q₀ n₂ n₂) :
    Disjoint (Ico pq₁.1 pq₁.2) (Ico pq₂.1 pq₂.2) := by
  wlog hlt : n₁ < n₂ generalizing n₁ n₂ pq₁ pq₂
  · exact (this (n₁ := n₂) (n₂ := n₁) hne.symm h₂ h₁ ((lt_or_gt_of_ne hne).resolve_left hlt)).symm
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : x ∈ Ico (p₀ n₁) (q₀ n₁) := ((subtractPrior_spec hpq₀ n₁ n₁).1 pq₁ h₁).2.2.2 hx₁
  have hmem₂ : x ∈ ⋃ uv ∈ subtractPrior p₀ q₀ n₂ n₂, Ico uv.1 uv.2 :=
    Set.mem_iUnion₂.mpr ⟨pq₂, h₂, hx₂⟩
  rw [(subtractPrior_spec hpq₀ n₂ n₂).2.2] at hmem₂
  exact hmem₂.2 (Set.mem_iUnion₂.mpr ⟨n₁, Finset.mem_range.mpr hlt, h1⟩)

/-- If `A` is countable and every `y ∈ A ∩ [u, v)` lies in some open interval `(p, q)` with
`p, q ∉ A` and `HereditarilyGoodIco A p q`, then `GoodIco A u v`. -/
lemma goodIco_of_countable_cover_hereditarilyGood {A : Set ℝ} (hA_cnt : A.Countable)
    {u v : ℝ} (huv : u < v) (hu : u ∉ A) (hv : v ∉ A)
    (hcov : ∀ y ∈ A ∩ Ico u v, ∃ p q : ℝ, p < y ∧ y < q ∧ p ∉ A ∧ q ∉ A ∧
      HereditarilyGoodIco A p q) :
    GoodIco A u v := by
  classical
  let S : Set ℝ := A ∩ Ico u v
  rcases S.eq_empty_or_nonempty with hS | hSne
  · refine ⟨(homeomorph_Ico_sorgenfrey_of_disjoint_cover
      (ι := Empty) (p := fun i ↦ i.elim) (q := fun i ↦ i.elim)
      (fun i ↦ i.elim) (fun i ↦ i.elim) ?_ (fun i ↦ i.elim)).some⟩
    intro x hx
    change x ∈ S at hx
    rw [hS] at hx
    exact hx.elim
  · have hS_cnt : S.Countable := hA_cnt.mono Set.inter_subset_left
    obtain ⟨yEnum, hyEnum⟩ := hS_cnt.exists_eq_range hSne
    have hyEnum_mem : ∀ n, yEnum n ∈ S := fun n ↦ by
      have : yEnum n ∈ range yEnum := mem_range_self n
      rwa [← hyEnum] at this
    choose pRaw qRaw hp_lt hq_lt hpA hqA hGoodRaw using
      fun n ↦ hcov (yEnum n) (hyEnum_mem n)
    let p₀ : ℕ → ℝ := fun n ↦ max u (pRaw n)
    let q₀ : ℕ → ℝ := fun n ↦ min v (qRaw n)
    have hpq₀ : ∀ n, p₀ n < q₀ n ∧ p₀ n ∉ A ∧ q₀ n ∉ A := by
      intro n
      have hyn := (hyEnum_mem n).2
      refine ⟨lt_min (max_lt huv ((hp_lt n).trans hyn.2))
          (max_lt (hyn.1.trans_lt (hq_lt n)) ((hp_lt n).trans (hq_lt n))), ?_, ?_⟩
      · rcases le_total u (pRaw n) with hup | hpu
        · simpa [p₀, max_eq_right hup] using hpA n
        · simpa [p₀, max_eq_left hpu] using hu
      · rcases le_total v (qRaw n) with hvq | hqv
        · simpa [q₀, min_eq_left hvq] using hv
        · simpa [q₀, min_eq_right hqv] using hqA n
    let idx := Σ n : ℕ, Fin (subtractPrior p₀ q₀ n n).length
    let p : idx → ℝ := fun i ↦ ((subtractPrior p₀ q₀ i.1 i.1).get i.2).1
    let q : idx → ℝ := fun i ↦ ((subtractPrior p₀ q₀ i.1 i.1).get i.2).2
    have hpq_sub : ∀ i : idx,
        p i < q i ∧ p i ∉ A ∧ q i ∉ A ∧ Ico (p i) (q i) ⊆ Ico u v := by
      intro ⟨n, k⟩
      have hmem : (subtractPrior p₀ q₀ n n).get k ∈ subtractPrior p₀ q₀ n n :=
        List.get_mem _ _
      obtain ⟨hlt, hpA', hqA', hsub⟩ := (subtractPrior_spec hpq₀ n n).1 _ hmem
      have hpq₀_sub : Ico (p₀ n) (q₀ n) ⊆ Ico u v := fun r hr ↦
        ⟨(le_max_left _ _).trans hr.1, hr.2.trans_le (min_le_left _ _)⟩
      exact ⟨hlt, hpA', hqA', hsub.trans hpq₀_sub⟩
    have hpq_disj : Pairwise (Disjoint on fun i : idx ↦ Ico (p i) (q i)) := by
      rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ hne
      by_cases hn : n₁ = n₂
      · subst hn
        have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg (Sigma.mk n₁) h)
        have hpw := (subtractPrior_spec hpq₀ n₁ n₁).2.1
        rw [List.pairwise_iff_get] at hpw
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
        · exact hpw k₁ k₂ hlt
        · exact (hpw k₂ k₁ hgt).symm
      · exact subtractPrior_disjoint_diff hpq₀ hn (List.get_mem _ _) (List.get_mem _ _)
    have hA_cov : A ∩ Ico u v ⊆ ⋃ i : idx, Ico (p i) (q i) := by
      intro y hy
      have hy_range : y ∈ Set.range yEnum := hyEnum ▸ hy
      obtain ⟨m, rfl⟩ := hy_range
      have hym : yEnum m ∈ Ico (p₀ m) (q₀ m) :=
        ⟨max_le hy.2.1 (hp_lt m).le, lt_min hy.2.2 (hq_lt m)⟩
      by_cases hex : ∃ j ∈ Finset.range m, yEnum m ∈ Ico (p₀ j) (q₀ j)
      · let n₀ := Nat.find (p := fun j ↦ yEnum m ∈ Ico (p₀ j) (q₀ j))
          (by obtain ⟨j, _, hj⟩ := hex; exact ⟨j, hj⟩)
        have hn₀_mem : yEnum m ∈ Ico (p₀ n₀) (q₀ n₀) := Nat.find_spec
          (p := fun j ↦ yEnum m ∈ Ico (p₀ j) (q₀ j)) (by obtain ⟨j, _, hj⟩ := hex; exact ⟨j, hj⟩)
        have hn₀_min : ∀ j < n₀, yEnum m ∉ Ico (p₀ j) (q₀ j) := fun j hj ↦
          Nat.find_min (p := fun j ↦ yEnum m ∈ Ico (p₀ j) (q₀ j))
            (by obtain ⟨j', _, hj'⟩ := hex; exact ⟨j', hj'⟩) hj
        have hmem_diff : yEnum m ∈
            Ico (p₀ n₀) (q₀ n₀) \ ⋃ j ∈ Finset.range n₀, Ico (p₀ j) (q₀ j) := by
          refine ⟨hn₀_mem, fun hU ↦ ?_⟩
          simp only [mem_iUnion, Finset.mem_range, exists_prop] at hU
          obtain ⟨j, hj, hxj⟩ := hU
          exact hn₀_min j hj hxj
        rw [← (subtractPrior_spec hpq₀ n₀ n₀).2.2] at hmem_diff
        simp only [mem_iUnion, exists_prop] at hmem_diff
        obtain ⟨pq, hpq, hxpq⟩ := hmem_diff
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hpq
        refine mem_iUnion.mpr ⟨⟨n₀, k⟩, ?_⟩
        rw [show p ⟨n₀, k⟩ = pq.1 from congrArg Prod.fst hk,
          show q ⟨n₀, k⟩ = pq.2 from congrArg Prod.snd hk]
        exact hxpq
      · push Not at hex
        have hmem_diff : yEnum m ∈
            Ico (p₀ m) (q₀ m) \ ⋃ j ∈ Finset.range m, Ico (p₀ j) (q₀ j) := by
          refine ⟨hym, fun hU ↦ ?_⟩
          simp only [mem_iUnion, Finset.mem_range, exists_prop] at hU
          obtain ⟨j, hj, hxj⟩ := hU
          exact hex j (Finset.mem_range.mpr hj) hxj
        rw [← (subtractPrior_spec hpq₀ m m).2.2] at hmem_diff
        simp only [mem_iUnion, exists_prop] at hmem_diff
        obtain ⟨pq, hpq, hxpq⟩ := hmem_diff
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hpq
        refine mem_iUnion.mpr ⟨⟨m, k⟩, ?_⟩
        rw [show p ⟨m, k⟩ = pq.1 from congrArg Prod.fst hk,
          show q ⟨m, k⟩ = pq.2 from congrArg Prod.snd hk]
        exact hxpq
    have hhom : ∀ i : idx, GoodIco A (p i) (q i) := by
      intro ⟨n, k⟩
      have hmem : (subtractPrior p₀ q₀ n n).get k ∈ subtractPrior p₀ q₀ n n :=
        List.get_mem _ _
      obtain ⟨hlt, hpA', hqA', hsub⟩ := (subtractPrior_spec hpq₀ n n).1 _ hmem
      have hle_p : pRaw n ≤ p ⟨n, k⟩ := (le_max_right u (pRaw n)).trans (hsub ⟨le_rfl, hlt⟩).1
      have hle_q : q ⟨n, k⟩ ≤ qRaw n := by
        by_contra hgt
        push Not at hgt
        obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hlt hgt)
        have hr_mem : r ∈ Ico (p ⟨n, k⟩) (q ⟨n, k⟩) :=
          ⟨(le_max_left _ _).trans hr1.le, hr2⟩
        have hr_sub := hsub hr_mem
        have : r < qRaw n := hr_sub.2.trans_le (min_le_right _ _)
        linarith [(le_max_right (p ⟨n, k⟩) (qRaw n)).trans hr1.le]
      exact hGoodRaw n (p ⟨n, k⟩) (q ⟨n, k⟩) hle_p hle_q hlt hpA' hqA'
    exact homeomorph_Ico_sorgenfrey_of_disjoint_cover hpq_sub hpq_disj hA_cov hhom

end HattoriSpace

end Papers.arxiv_2309_11990


