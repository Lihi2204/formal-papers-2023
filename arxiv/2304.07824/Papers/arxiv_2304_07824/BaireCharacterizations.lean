module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Lubica Hola, Dusan Holy,
   "Properties of equi-Baire 1 and equi-Lebesgue families of functions", arXiv:2304.07824,
   https://arxiv.org/abs/2304.07824v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07824.Defs
public import Mathlib.Topology.GDelta.MetrizableSpace

import PaperLib.Topology.Baire.BanachCategory
import PaperLib.Topology.Baire.SigmaDiscreteFamily
import PaperLib.Topology.Baire.SigmaDiscreteMap
import PaperLib.Topology.Compactness.Pseudocompact
import Mathlib.Order.Zorn

/-!
# Characterizations of Baire 1, Equi-Baire 1, and Equi-Lebesgue Families

This module formalizes Sections 2 and 3 of Marek Balcerzak, Ľubica Holá, and Dušan Holý,
*Properties of equi-Baire 1 and equi-Lebesgue families of functions* (`arXiv:2304.07824`,
`main.tex`, L107–250).

## Main declarations

- `Papers.arxiv_2304_07824.isBaireOne_of_hasLebesgueProperty`,
  `Papers.arxiv_2304_07824.hasLebesgueProperty_of_isBaireOne_of_separable`,
  `Papers.arxiv_2304_07824.isBaireOne_iff_hasLebesgueProperty`: Lebesgue's characterization of
  $F_\sigma$-measurable (`Descriptive.IsBaireOne`) maps via countable closed covers.
- `Papers.arxiv_2304_07824.separableSpace_iff_forall_isBaireOne_hasLebesgueProperty`:
  necessity of codomain separability in Lebesgue's characterization.
- `Papers.arxiv_2304_07824.hasLebesgueProperty_of_hasLTZProperty_of_separable`,
  `Papers.arxiv_2304_07824.hasLTZProperty_of_hasLebesgueProperty`: relations between the
  LTZ-property and the Lebesgue property.
- `Papers.arxiv_2304_07824.isBaireOne_of_hasLTZProperty_of_separable`,
  `Papers.arxiv_2304_07824.hasLTZProperty_of_isBaireOne_of_separable`,
  `Papers.arxiv_2304_07824.isBaireOne_iff_hasLTZProperty`: the Fenecios–Cabral characterization
  and its one-sided separability sharpenings.
- `Papers.arxiv_2304_07824.separableSpace_iff_forall_hasLTZProperty_hasLebesgueProperty`:
  necessity of domain separability for the LTZ-to-Lebesgue implication.
- `Papers.arxiv_2304_07824.isBaireOne_of_hasLTZProperty_of_isHereditarilyBaire`,
  `Papers.arxiv_2304_07824.hasLTZProperty_of_isBaireOne_of_isHereditarilyBaire`,
  `Papers.arxiv_2304_07824.isBaireOne_iff_hasLTZProperty_of_isHereditarilyBaire`: both
  directions of the Karlova–Mykhaylyuk theorem on hereditarily Baire domains, proved directly
  under standard Lean axioms.
- `Papers.arxiv_2304_07824.isBaireOne_of_mem_of_isEquiBaireOne_of_separable`,
  `Papers.arxiv_2304_07824.isBaireOne_of_mem_of_isEquiBaireOne_of_isHereditarilyBaire`,
  `Papers.arxiv_2304_07824.isBaireOne_of_mem_of_isEquiLebesgue`,
  `Papers.arxiv_2304_07824.isEquiBaireOne_of_isEquiLebesgue`,
  `Papers.arxiv_2304_07824.isEquiLebesgue_of_isEquiBaireOne_of_separable`,
  `Papers.arxiv_2304_07824.exists_isEquiBaireOne_not_isEquiLebesgue_of_not_separableSpace`:
  equi-Baire 1 vs. equi-Lebesgue characterizations and non-separable separation.

## Source correspondence

- `main.tex` (Sections 2–3, L107–250):
  - `Theorem \ref{HL1}` (`main.tex:130-136`): `isBaireOne_of_hasLebesgueProperty`,
    `hasLebesgueProperty_of_isBaireOne_of_separable`, `isBaireOne_iff_hasLebesgueProperty`.
  - `Proposition \ref{HLo}` (`main.tex:141-145`):
    `separableSpace_iff_forall_isBaireOne_hasLebesgueProperty`.
  - `Theorem \ref{FaC}` (`main.tex:162-168`) and remark (`main.tex:177-181`):
    `isBaireOne_iff_hasLTZProperty`, `isBaireOne_of_hasLTZProperty_of_separable`,
    `hasLTZProperty_of_isBaireOne_of_separable`.
  - `Proposition \ref{Novi}` (`main.tex:172-175`):
    `hasLebesgueProperty_of_hasLTZProperty_of_separable`, `hasLTZProperty_of_hasLebesgueProperty`.
  - `Proposition \ref{Hol11}` (`main.tex:185-189`):
    `separableSpace_iff_forall_hasLTZProperty_hasLebesgueProperty`.
  - `Remark \ref{addi}` (`main.tex:200-203`, Karlova–Mykhaylyuk `[KM, Thm C]`):
    `isBaireOne_of_hasLTZProperty_of_isHereditarilyBaire`,
    `hasLTZProperty_of_isBaireOne_of_isHereditarilyBaire`,
    `isBaireOne_iff_hasLTZProperty_of_isHereditarilyBaire`.
  - `Remark \ref{HLL}` (`main.tex:220-224`):
    `isBaireOne_of_mem_of_isEquiBaireOne_of_separable`,
    `isBaireOne_of_mem_of_isEquiBaireOne_of_isHereditarilyBaire`.
  - `main.tex:234`: `isBaireOne_of_mem_of_isEquiLebesgue`.
  - `Fact \ref{Ali}` (`main.tex:241-245`): `isEquiBaireOne_of_isEquiLebesgue`,
    `isEquiLebesgue_of_isEquiBaireOne_of_separable`.
  - `main.tex:247-249`: `exists_isEquiBaireOne_not_isEquiLebesgue_of_not_separableSpace`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open PaperLib
open scoped ENNReal

namespace Papers.arxiv_2304_07824

section LebesgueAndHL1

/-- Any map into a pseudometric space that satisfies the Lebesgue closed-cover property is
$F_\sigma$-measurable (`Descriptive.IsBaireOne`). -/
theorem isBaireOne_of_hasLebesgueProperty {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : HasLebesgueProperty f) :
    Descriptive.IsBaireOne f := by
  classical
  have hleb := hasLebesgueProperty_iff_forall_dist_le.mp hf
  choose C hCc hcov hdist using fun k : ℕ ↦
    hleb (1 / (2 * ((k : ℝ) + 1))) (by positivity)
  refine Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mpr fun V hVo ↦ ?_
  let F : ℕ → Set X := fun p ↦
    if f '' C (Nat.unpair p).1 (Nat.unpair p).2 ⊆ V then
      C (Nat.unpair p).1 (Nat.unpair p).2
    else ∅
  refine ⟨F, fun p ↦ by dsimp only [F]; split_ifs; exacts [hCc _ _, isClosed_empty], ?_⟩
  ext x
  simp only [mem_preimage, mem_iUnion]
  constructor
  · intro hfx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo (f x) hfx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨i, hxi⟩ := mem_iUnion.mp ((hcov k).ge (mem_univ x))
    have hsub : f '' C k i ⊆ V := by
      rintro _ ⟨y, hy, rfl⟩
      apply hball
      rw [mem_ball]
      have hlt : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by gcongr; linarith
      exact ((hdist k i y hy x hxi).trans_lt hlt).trans hk
    exact ⟨Nat.pair k i, by simp only [F, Nat.unpair_pair, hsub, ↓reduceIte]; exact hxi⟩
  · rintro ⟨p, hxp⟩
    dsimp only [F] at hxp
    split_ifs at hxp with hsub
    · exact hsub (mem_image_of_mem f hxp)
    · exact hxp.elim

/-- When the codomain `Y` is separable, every $F_\sigma$-measurable map `f : X → Y` has the
Lebesgue property. -/
theorem hasLebesgueProperty_of_isBaireOne_of_separable {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [SeparableSpace Y] {f : X → Y} (hf : Descriptive.IsBaireOne f) :
    HasLebesgueProperty f := by
  refine hasLebesgueProperty_iff_forall_dist_le.mpr fun ε hε ↦ ?_
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, eq_univ_of_forall fun x ↦ (hY.false (f x)).elim,
      fun _ _ hx ↦ hx.elim⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
  choose F hFc hFcov using fun n : ℕ ↦
    Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hf (ball (d n) (ε / 2)) isOpen_ball
  refine ⟨fun p ↦ F (Nat.unpair p).1 (Nat.unpair p).2, fun p ↦ hFc _ _,
    eq_univ_of_forall fun x ↦ ?_, fun p x hx y hy ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hd.exists_dist_lt (f x) (half_pos hε)
    obtain ⟨j, hxj⟩ := mem_iUnion.mp ((hFcov n).subset hn)
    exact mem_iUnion.mpr ⟨Nat.pair n j, by simpa [Nat.unpair_pair] using hxj⟩
  · have hmem {z : X} (hz : z ∈ F (Nat.unpair p).1 (Nat.unpair p).2) :
        f z ∈ ball (d (Nat.unpair p).1) (ε / 2) :=
      (hFcov (Nat.unpair p).1).ge (mem_iUnion.mpr ⟨(Nat.unpair p).2, hz⟩)
    linarith [dist_triangle_right (f x) (f y) (d (Nat.unpair p).1),
      mem_ball.mp (hmem hx), mem_ball.mp (hmem hy)]

/-- **Lebesgue's characterization**: for maps into a separable pseudometric space,
`Descriptive.IsBaireOne f` holds if and only if `f` has the Lebesgue property. -/
theorem isBaireOne_iff_hasLebesgueProperty {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] [SeparableSpace Y] {f : X → Y} :
    Descriptive.IsBaireOne f ↔ HasLebesgueProperty f :=
  ⟨hasLebesgueProperty_of_isBaireOne_of_separable, isBaireOne_of_hasLebesgueProperty⟩

end LebesgueAndHL1

section SeparabilityObstructions

/-- Any non-separable pseudometric space contains an uncountable `ε`-discrete subset for some
`ε > 0`. -/
private lemma exists_uncountable_isEpsDiscrete_of_not_separableSpace {Y : Type*}
    [PseudoMetricSpace Y] (hns : ¬ SeparableSpace Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Set Y, ¬ L.Countable ∧ IsEpsDiscrete ε L := by
  by_contra! hall
  have hmax (n : ℕ) : ∃ L : Set Y, L.Countable ∧
      ∀ y : Y, ∃ z ∈ L, dist y z < 1 / ((n : ℝ) + 1) := by
    let S : Set (Set Y) := {A : Set Y | IsEpsDiscrete (1 / ((n : ℝ) + 1)) A}
    obtain ⟨L, hLmem, hLmax⟩ := zorn_subset S fun c hcS hchain ↦ by
      refine ⟨⋃₀ c, isEpsDiscrete_iff.mpr ?_, fun A hA ↦ subset_sUnion_of_mem hA⟩
      intro x hx y hy hne
      obtain ⟨A, hAc, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨B, hBc, hyB⟩ := mem_sUnion.mp hy
      rcases hchain.total hAc hBc with hAB | hBA
      · exact (isEpsDiscrete_iff.mp (hcS hBc)) x (hAB hxA) y hyB hne
      · exact (isEpsDiscrete_iff.mp (hcS hAc)) x hxA y (hBA hyB) hne
    have hLc : L.Countable := by
      by_contra hLunc
      exact hall (1 / ((n : ℝ) + 1)) (by positivity) L hLunc hLmem
    refine ⟨L, hLc, fun y ↦ ?_⟩
    by_contra! hfar
    have hyL : y ∉ L := fun hy ↦ by
      linarith [hfar y hy, dist_self y, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hins : insert y L ∈ S := isEpsDiscrete_iff.mpr fun a ha b hb hab ↦ by
      rcases mem_insert_iff.mp ha with rfl | haL <;>
        rcases mem_insert_iff.mp hb with rfl | hbL
      · exact absurd rfl hab
      · exact hfar b hbL
      · rw [dist_comm]; exact hfar a haL
      · exact (isEpsDiscrete_iff.mp hLmem) a haL b hbL hab
    exact hyL (hLmax hins (subset_insert y L) (mem_insert y L))
  choose L hLc hLdense using hmax
  have hsep : SeparableSpace Y := by
    refine ⟨⟨⋃ n : ℕ, L n, countable_iUnion hLc, Metric.dense_iff.mpr fun y r hr ↦ ?_⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    obtain ⟨z, hzL, hdz⟩ := hLdense n y
    exact ⟨z, by rw [mem_ball, dist_comm]; exact hdz.trans hn, mem_iUnion.mpr ⟨n, hzL⟩⟩
  exact hns hsep

/-- On a non-separable pseudometric space, the identity map fails `HasLebesgueProperty`. -/
private lemma not_hasLebesgueProperty_id_of_not_separableSpace {X : Type*}
    [PseudoMetricSpace X] (hns : ¬ SeparableSpace X) :
    ¬ HasLebesgueProperty (id : X → X) := by
  intro hid
  obtain ⟨ε, hε, L, hLunc, hLdisc⟩ := exists_uncountable_isEpsDiscrete_of_not_separableSpace hns
  obtain ⟨C, -, hcov, hdist⟩ :=
    hasLebesgueProperty_iff_forall_dist_le.mp hid (ε / 4) (by positivity)
  have hsub (n : ℕ) : (L ∩ C n).Subsingleton := fun x hx y hy ↦ by
    by_contra hne
    have hge : ε ≤ dist x y := (isEpsDiscrete_iff.mp hLdisc) x hx.1 y hy.1 hne
    have hle : dist x y ≤ ε / 4 := hdist n x hx.2 y hy.2
    linarith
  have hLeq : L = ⋃ n : ℕ, L ∩ C n := by rw [← inter_iUnion, hcov, inter_univ]
  exact hLunc (hLeq ▸ countable_iUnion fun n ↦ (hsub n).countable)

/-- A metric space `Y` is separable if and only if for every metric space `X` (in the same
universe), every $F_\sigma$-measurable map `f : X → Y` has the Lebesgue property. -/
theorem separableSpace_iff_forall_isBaireOne_hasLebesgueProperty.{u} {Y : Type u}
    [MetricSpace Y] :
    SeparableSpace Y ↔
      ∀ (X : Type u) [MetricSpace X] (f : X → Y),
        Descriptive.IsBaireOne f → HasLebesgueProperty f := by
  refine ⟨fun _ X _ f hf ↦ hasLebesgueProperty_of_isBaireOne_of_separable hf, fun h ↦ ?_⟩
  by_contra hns
  exact not_hasLebesgueProperty_id_of_not_separableSpace hns
    (h Y id continuous_id.isBaireOne)

end SeparabilityObstructions

section LTZAndNoviFaC

private lemma exists_closed_cover_of_pointwise_delta {X Y : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [PseudoMetricSpace Y] {ℱ : Set (X → Y)} {ε : ℝ}
    (hδex : ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
      ∀ f ∈ ℱ, ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) ≤ ε / 3) :
    ∃ C : ℕ → Set X, (∀ i : ℕ, IsClosed (C i)) ∧ (⋃ i : ℕ, C i) = Set.univ ∧
      ∀ i : ℕ, ∀ f ∈ ℱ, ∀ x ∈ C i, ∀ y ∈ C i, dist (f x) (f y) ≤ ε := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, eq_univ_of_forall fun x ↦ hX.elim x,
      fun _ _ _ x hx ↦ hx.elim⟩
  obtain ⟨δ, hδpos, hδ⟩ := hδex
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let E : ℕ → ℕ → Set X := fun k m ↦
    {x : X | 1 / ((m : ℝ) + 1) < δ x ∧ dist x (d k) < 1 / (2 * ((m : ℝ) + 1))}
  refine ⟨fun p ↦ closure (E (Nat.unpair p).1 (Nat.unpair p).2), fun _ ↦ isClosed_closure,
    eq_univ_of_forall fun x ↦ ?_, fun p f hf x hx y hy ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hδpos x)
    obtain ⟨k, hk⟩ := hd.exists_dist_lt x (by positivity : 0 < 1 / (2 * ((m : ℝ) + 1)))
    refine mem_iUnion.mpr ⟨Nat.pair k m, subset_closure ?_⟩
    rw [Nat.unpair_pair]
    exact ⟨hm, hk⟩
  · set k := (Nat.unpair p).1
    set m := (Nat.unpair p).2
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨x', hx'E, hx'd⟩ :=
      Metric.mem_closure_iff.mp hx (min (δ x) (1 / ((m : ℝ) + 1))) (lt_min (hδpos x) hm_pos)
    obtain ⟨y', hy'E, hy'd⟩ :=
      Metric.mem_closure_iff.mp hy (min (δ y) (1 / ((m : ℝ) + 1))) (lt_min (hδpos y) hm_pos)
    have hxx' : dist (f x) (f x') ≤ ε / 3 :=
      hδ f hf x x' (lt_min (hx'd.trans_le (min_le_left _ _))
        ((hx'd.trans_le (min_le_right _ _)).trans hx'E.1))
    have hyy' : dist (f y') (f y) ≤ ε / 3 := by
      rw [dist_comm]
      exact hδ f hf y y' (lt_min (hy'd.trans_le (min_le_left _ _))
        ((hy'd.trans_le (min_le_right _ _)).trans hy'E.1))
    have hx'y'_dist : dist x' y' < 1 / ((m : ℝ) + 1) := by
      have h1 : dist x' (d k) < 1 / (2 * ((m : ℝ) + 1)) := hx'E.2
      have h2 : dist y' (d k) < 1 / (2 * ((m : ℝ) + 1)) := hy'E.2
      have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
        field_simp
        ring
      linarith [dist_triangle_right x' y' (d k)]
    have hx'y' : dist (f x') (f y') ≤ ε / 3 :=
      hδ f hf x' y' (lt_min (hx'y'_dist.trans hx'E.1) (hx'y'_dist.trans hy'E.1))
    linarith [dist_triangle (f x) (f x') (f y), dist_triangle (f x') (f y') (f y)]

private lemma exists_delta_of_closed_cover {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} {ε : ℝ} {C : ℕ → Set X}
    (hCc : ∀ i : ℕ, IsClosed (C i)) (hcov : (⋃ i : ℕ, C i) = Set.univ)
    (hdist : ∀ i : ℕ, ∀ f ∈ ℱ, ∀ x ∈ C i, ∀ y ∈ C i, dist (f x) (f y) ≤ ε) :
    ∃ δ : X → ℝ, (∀ x : X, 0 < δ x) ∧
      ∀ f ∈ ℱ, ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) ≤ ε := by
  classical
  have hex (x : X) : ∃ n : ℕ, x ∈ C n := mem_iUnion.mp (hcov.ge (mem_univ x))
  let idx (x : X) : ℕ := Nat.find (hex x)
  have hopen (x : X) : IsOpen (⋃ j ∈ Finset.range (idx x), C j)ᶜ :=
    (isClosed_biUnion_finset fun j _ ↦ hCc j).isOpen_compl
  have hx_mem (x : X) : x ∈ (⋃ j ∈ Finset.range (idx x), C j)ᶜ := fun hx ↦ by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact Nat.find_min (hex x) (Finset.mem_range.mp hj) hxj
  choose δ hδpos hδsub using fun x : X ↦ Metric.isOpen_iff.mp (hopen x) x (hx_mem x)
  refine ⟨δ, hδpos, fun f hf x y hxy ↦ ?_⟩
  have hxy_lt_x : y ∈ Metric.ball x (δ x) := by
    rw [mem_ball, dist_comm]
    exact hxy.trans_le (min_le_left _ _)
  have hyx_lt_y : x ∈ Metric.ball y (δ y) := by
    rw [mem_ball]
    exact hxy.trans_le (min_le_right _ _)
  have hle1 : idx x ≤ idx y := by
    by_contra! hlt
    exact (hδsub x hxy_lt_x) (mem_iUnion₂.mpr ⟨idx y, Finset.mem_range.mpr hlt,
      Nat.find_spec (hex y)⟩)
  have hle2 : idx y ≤ idx x := by
    by_contra! hlt
    exact (hδsub y hyx_lt_y) (mem_iUnion₂.mpr ⟨idx x, Finset.mem_range.mpr hlt,
      Nat.find_spec (hex x)⟩)
  have heq : idx x = idx y := le_antisymm hle1 hle2
  exact hdist (idx x) f hf x (Nat.find_spec (hex x)) y (heq ▸ Nat.find_spec (hex y))

/-- If a pseudometric domain `X` is separable and `f : X → Y` has the LTZ-property, then `f` has
the Lebesgue property. -/
theorem hasLebesgueProperty_of_hasLTZProperty_of_separable {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : HasLTZProperty f) : HasLebesgueProperty f := by
  refine hasLebesgueProperty_iff_forall_dist_le.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδpos, hδ⟩ := hasLTZProperty_iff.mp hf (ε / 3) (by positivity)
  obtain ⟨C, hCc, hcov, hdist⟩ := exists_closed_cover_of_pointwise_delta
    (ℱ := ({f} : Set (X → Y))) ⟨δ, hδpos, fun g hg x y hxy ↦ (hg ▸ hδ x y hxy).le⟩
  exact ⟨C, hCc, hcov, fun i x hx y hy ↦ hdist i f rfl x hx y hy⟩

/-- Every map `f : X → Y` between pseudometric spaces with the Lebesgue property has the
LTZ-property. -/
theorem hasLTZProperty_of_hasLebesgueProperty {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : HasLebesgueProperty f) : HasLTZProperty f := by
  refine hasLTZProperty_iff.mpr fun ε hε ↦ ?_
  obtain ⟨C, hCc, hcov, hdist⟩ :=
    hasLebesgueProperty_iff_forall_dist_le.mp hf (ε / 2) (half_pos hε)
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_of_closed_cover (ℱ := ({f} : Set (X → Y)))
    hCc hcov fun i g hg x hx y hy ↦ hg ▸ hdist i x hx y hy
  exact ⟨δ, hδpos, fun x y hxy ↦ (hδ f rfl x y hxy).trans_lt (half_lt_self hε)⟩

/-- If a pseudometric domain `X` is separable and `f : X → Y` has the LTZ-property, then `f` is
`Descriptive.IsBaireOne` (without assuming `SeparableSpace Y`). -/
theorem isBaireOne_of_hasLTZProperty_of_separable {X Y : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : HasLTZProperty f) :
    Descriptive.IsBaireOne f :=
  isBaireOne_of_hasLebesgueProperty (hasLebesgueProperty_of_hasLTZProperty_of_separable hf)

/-- If a pseudometric codomain `Y` is separable and `f : X → Y` is `Descriptive.IsBaireOne`, then
`f` has the LTZ-property (without assuming `SeparableSpace X`). -/
theorem hasLTZProperty_of_isBaireOne_of_separable {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [SeparableSpace Y] {f : X → Y} (hf : Descriptive.IsBaireOne f) :
    HasLTZProperty f :=
  hasLTZProperty_of_hasLebesgueProperty (hasLebesgueProperty_of_isBaireOne_of_separable hf)

/-- **Fenecios–Cabral characterization**: between separable metric spaces `X` and `Y`, a map
`f : X → Y` is `Descriptive.IsBaireOne` if and only if it has the LTZ-property. -/
theorem isBaireOne_iff_hasLTZProperty {X Y : Type*} [MetricSpace X] [SeparableSpace X]
    [MetricSpace Y] [SeparableSpace Y] {f : X → Y} :
    Descriptive.IsBaireOne f ↔ HasLTZProperty f :=
  ⟨hasLTZProperty_of_isBaireOne_of_separable, isBaireOne_of_hasLTZProperty_of_separable⟩

/-- A metric space `X` is separable if and only if for every metric space `Y` (in the same
universe), every map `f : X → Y` with the LTZ-property has the Lebesgue property. -/
theorem separableSpace_iff_forall_hasLTZProperty_hasLebesgueProperty.{u} {X : Type u}
    [MetricSpace X] :
    SeparableSpace X ↔
      ∀ (Y : Type u) [MetricSpace Y] (f : X → Y),
        HasLTZProperty f → HasLebesgueProperty f := by
  refine ⟨fun _ Y _ f hf ↦ hasLebesgueProperty_of_hasLTZProperty_of_separable hf, fun h ↦ ?_⟩
  by_contra hns
  have hltz : HasLTZProperty (id : X → X) := hasLTZProperty_iff.mpr fun ε hε ↦
    ⟨fun _ ↦ ε, fun _ ↦ hε, fun x y hxy ↦ by simpa using hxy⟩
  exact not_hasLebesgueProperty_id_of_not_separableSpace hns (h X id hltz)

end LTZAndNoviFaC

section HereditarilyBaireAddi

private structure SetIdx (X : Type*) where
  val : Set X

private lemma exists_isSigmaDiscreteSetFamily_isBoldfaceSigma0_two_ediam_lt_local
    {X Z : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Z] {φ : X → Z} {ε : ℝ} (hε : 0 < ε)
    (hosc : ∀ C : Set X, IsClosed C → C.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ C).Nonempty ∧
        Metric.ediam (φ '' (U ∩ C)) < ENNReal.ofReal ε) :
    ∃ ℰ : Set (Set X),
      IsSigmaDiscreteSetFamily ℰ ∧
      (∀ E ∈ ℰ, Descriptive.IsBoldfaceSigma0 2 E) ∧
      ⋃₀ ℰ = Set.univ ∧
      ∀ E ∈ ℰ, Metric.ediam (φ '' E) < ENNReal.ofReal ε := by
  classical
  obtain ⟨lo, wf⟩ := exists_wellFoundedLT (SetIdx X)
  let step : ∀ i : SetIdx X, (∀ j < i, {U : Set X // IsOpen U}) → {U : Set X // IsOpen U} :=
    fun i rec ↦
      let W : Set X := ⋃ j : {j : SetIdx X // j < i}, (rec j.1 j.2).1
      let hWo : IsOpen W := isOpen_iUnion fun j ↦ (rec j.1 j.2).2
      if hCne : Wᶜ.Nonempty then
        let h := hosc Wᶜ hWo.isClosed_compl hCne; ⟨h.choose, h.choose_spec.1⟩
      else ⟨∅, isOpen_empty⟩
  let U_sub : SetIdx X → {U : Set X // IsOpen U} := wellFounded_lt.fix step
  let U : SetIdx X → Set X := fun i ↦ (U_sub i).1
  have hUo (i : SetIdx X) : IsOpen (U i) := (U_sub i).2
  let Wlt : SetIdx X → Set X := fun i ↦ ⋃ j : {j : SetIdx X // j < i}, U j.1
  let C : SetIdx X → Set X := fun i ↦ (Wlt i)ᶜ
  have hstep_spec (i : SetIdx X) (hCne : (C i).Nonempty) :
      (U i ∩ C i).Nonempty ∧ Metric.ediam (φ '' (U i ∩ C i)) < ENNReal.ofReal ε := by
    have hfix : U_sub i = step i (fun j _ ↦ U_sub j) := wellFounded_lt.fix_eq step i
    dsimp only [U, C, Wlt] at hCne ⊢
    rw [hfix]
    simp only [step, hCne, ↓reduceDIte]
    exact (hosc _ (isOpen_iUnion fun j : {j : SetIdx X // j < i} ↦ (U_sub j.1).2).isClosed_compl
      hCne).choose_spec.2
  have hcov : (⋃ i : SetIdx X, U i) = Set.univ := by
    by_contra hnotcov
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, x₀ ∉ ⋃ i : SetIdx X, U i := by
      by_contra! hall; exact hnotcov (eq_univ_of_forall hall)
    have hCne_all (i : SetIdx X) : (C i).Nonempty := ⟨x₀, fun hxW ↦ hx₀ <|
      let ⟨j, hxj⟩ := mem_iUnion.mp hxW
      mem_iUnion.mpr ⟨j.1, hxj⟩⟩
    choose p hp using fun i : SetIdx X ↦ (hstep_spec i (hCne_all i)).1
    have hinj : Injective (fun s : Set X ↦ p ⟨s⟩) := fun s₁ s₂ heq ↦ by
      dsimp only at heq
      rcases lt_trichotomy (⟨s₁⟩ : SetIdx X) ⟨s₂⟩ with hlt | h_eq | hgt
      · have hp₁ : p ⟨s₁⟩ ∈ Wlt ⟨s₂⟩ := mem_iUnion.mpr ⟨⟨⟨s₁⟩, hlt⟩, (hp ⟨s₁⟩).1⟩
        exact ((hp ⟨s₂⟩).2 (heq ▸ hp₁)).elim
      · exact congrArg SetIdx.val h_eq
      · have hp₂ : p ⟨s₂⟩ ∈ Wlt ⟨s₁⟩ := mem_iUnion.mpr ⟨⟨⟨s₂⟩, hgt⟩, (hp ⟨s₂⟩).1⟩
        exact ((hp ⟨s₁⟩).2 (heq.symm ▸ hp₂)).elim
    exact Function.cantor_injective (fun s : Set X ↦ p ⟨s⟩) hinj
  obtain ⟨E, hE_sub, hE_Fσ, hE_disc, -, hE_cov⟩ :=
    exists_isDiscreteFamily_isBoldfaceSigma0_two_refinement_wellFoundedLT U hUo hcov
  refine ⟨⋃ k : ℕ, Set.range (E k), isSigmaDiscreteSetFamily_iff.mpr
    ⟨fun k ↦ Set.range (E k), rfl, fun k ↦ (hE_disc k).isDiscreteSetFamily_range⟩, ?_, ?_, ?_⟩
  · rintro _ hA; obtain ⟨k, i, rfl⟩ := mem_iUnion.mp hA; exact hE_Fσ k i
  · rw [sUnion_iUnion]; simpa only [sUnion_range] using hE_cov
  · rintro _ hA
    obtain ⟨k, i, rfl⟩ := mem_iUnion.mp hA
    have hsub_UC : E k i ⊆ U i ∩ C i := fun x hx ↦
      ⟨(hE_sub k i hx).1, fun hxW ↦ (hE_sub k i hx).2 <|
        let ⟨j, hxj⟩ := mem_iUnion.mp hxW
        mem_iUnion₂.mpr ⟨j.1, j.2, hxj⟩⟩
    rcases (E k i).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, image_empty, Metric.ediam_empty]; exact ENNReal.ofReal_pos.mpr hε
    · exact (Metric.ediam_mono (image_mono hsub_UC)).trans_lt
        (hstep_spec i ((hne.mono hsub_UC).mono inter_subset_right)).2

private lemma isBaireOne_of_stegall_ediam_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y}
    (hosc : ∀ ε : ℝ, 0 < ε → ∀ C : Set X, IsClosed C → C.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ C).Nonempty ∧
        Metric.ediam (f '' (U ∩ C)) < ENNReal.ofReal ε) :
    Descriptive.IsBaireOne f := by
  choose ℰ hℰ_sd hℰ_Fσ hℰ_cov hℰ_diam using fun r : ℕ ↦
    exists_isSigmaDiscreteSetFamily_isBoldfaceSigma0_two_ediam_lt_local (by positivity)
      (hosc (1 / ((r : ℝ) + 1)) (by positivity))
  let ℬ : Set (Set X) := ⋃ r : ℕ, ℰ r
  have hℬ_sd : IsSigmaDiscreteSetFamily ℬ := .iUnion_nat hℰ_sd
  have hℬ_Fσ : ∀ E ∈ ℬ, Descriptive.IsBoldfaceSigma0 2 E := by
    intro E hE
    obtain ⟨r, hr⟩ := mem_iUnion.mp hE
    exact hℰ_Fσ r E hr
  have hbase : IsFunctionBase ℬ f := by
    refine isFunctionBase_iff_sUnion_subset.mpr fun W hWo ↦
      Subset.antisymm (fun x hxW ↦ ?_) (sUnion_subset fun _ hE ↦ hE.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo (f x) hxW
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ
    obtain ⟨E, hE_mem, hxE⟩ := mem_sUnion.mp (hℰ_cov r ▸ mem_univ x)
    refine mem_sUnion.mpr ⟨E, ⟨mem_iUnion.mpr ⟨r, hE_mem⟩, fun y hyE ↦ ?_⟩, hxE⟩
    have hed : edist (f y) (f x) < ENNReal.ofReal (1 / ((r : ℝ) + 1)) :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hyE) (mem_image_of_mem f hxE)).trans_lt
        (hℰ_diam r E hE_mem)
    rw [edist_dist] at hed
    have hdist : dist (f y) (f x) < 1 / ((r : ℝ) + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
    exact hball (mem_ball.mpr (hdist.trans hr))
  exact isBaireOne_of_isSigmaDiscreteSetFamily_isFunctionBase hℬ_sd hℬ_Fσ hbase

/-- **Karlova–Mykhaylyuk theorem (reverse implication)**: if a pseudometric domain `X` is
hereditarily Baire and `f : X → Y` has the LTZ-property, then `f` is `Descriptive.IsBaireOne`. -/
theorem isBaireOne_of_hasLTZProperty_of_isHereditarilyBaire {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (hX : IsHereditarilyBaire X) {f : X → Y}
    (hf : HasLTZProperty f) : Descriptive.IsBaireOne f := by
  refine isBaireOne_of_stegall_ediam_lt fun ε hε C hCc hCne ↦ ?_
  obtain ⟨δ, hδpos, hδ⟩ := hasLTZProperty_iff.mp hf (ε / 4) (by positivity)
  have : BaireSpace C := (isHereditarilyBaire_iff.mp hX) C hCc
  have : Nonempty C := hCne.to_subtype
  let A : ℕ → Set C := fun n ↦ {x : C | 1 / ((n : ℝ) + 1) < δ x.1}
  have hAcov : (⋃ n : ℕ, closure (A n)) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hδpos x.1)
    exact mem_iUnion.mpr ⟨n, subset_closure hn⟩
  have hex_int : ∃ n : ℕ, (interior (closure (A n))).Nonempty := by
    by_contra! hall
    have hmeagre : IsMeagre (Set.univ : Set C) := by
      rw [← hAcov]
      exact isMeagre_iUnion fun n ↦
        (isClosed_closure.isNowhereDense_iff.mpr (hall n)).isMeagre
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty hmeagre
  obtain ⟨n, x₀, hx₀⟩ := hex_int
  obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := closure (A n)))
  have hx₀W : x₀.1 ∈ W := by rw [← hW_eq] at hx₀; exact hx₀
  let U : Set X := W ∩ ball x₀.1 (1 / (2 * ((n : ℝ) + 1)))
  have hUo : IsOpen U := hWo.inter isOpen_ball
  have hx₀U : x₀.1 ∈ U ∩ C := ⟨⟨hx₀W, mem_ball_self (by positivity)⟩, x₀.2⟩
  refine ⟨U, hUo, ⟨x₀.1, hx₀U⟩, ?_⟩
  have hdiam : Metric.ediam (f '' (U ∩ C)) ≤ ENNReal.ofReal (3 * ε / 4) := by
    refine (ediam_le_ofReal_iff (by positivity)).mpr ?_
    rintro _ ⟨y₁, ⟨hy₁U, hy₁C⟩, rfl⟩ _ ⟨y₂, ⟨hy₂U, hy₂C⟩, rfl⟩
    have hpick (y : X) (hyU : y ∈ U) (hyC : y ∈ C) :
        ∃ z ∈ U ∩ C, 1 / ((n : ℝ) + 1) < δ z ∧
          dist y z < min (δ y) (1 / ((n : ℝ) + 1)) := by
      have hy_cl : (⟨y, hyC⟩ : C) ∈ closure (A n) := by
        refine interior_subset ?_
        rw [← hW_eq]
        exact hyU.1
      let V : Set X := U ∩ ball y (min (δ y) (1 / ((n : ℝ) + 1)))
      have hVo : IsOpen V := hUo.inter isOpen_ball
      have hV_sub : IsOpen (((↑) : C → X) ⁻¹' V) := hVo.preimage continuous_subtype_val
      have hyV : (⟨y, hyC⟩ : C) ∈ ((↑) : C → X) ⁻¹' V :=
        ⟨hyU, mem_ball_self (lt_min (hδpos y) (by positivity))⟩
      obtain ⟨z, hzV, hzAn⟩ := mem_closure_iff.mp hy_cl _ hV_sub hyV
      refine ⟨z.1, ⟨hzV.1, z.2⟩, hzAn, ?_⟩
      simpa [mem_ball, dist_comm] using hzV.2
    obtain ⟨z₁, ⟨hz₁U, -⟩, hz₁δ, hz₁d⟩ := hpick y₁ hy₁U hy₁C
    obtain ⟨z₂, ⟨hz₂U, -⟩, hz₂δ, hz₂d⟩ := hpick y₂ hy₂U hy₂C
    have h1 : dist (f y₁) (f z₁) < ε / 4 :=
      hδ y₁ z₁ (lt_min (hz₁d.trans_le (min_le_left _ _))
        ((hz₁d.trans_le (min_le_right _ _)).trans hz₁δ))
    have h2 : dist (f y₂) (f z₂) < ε / 4 :=
      hδ y₂ z₂ (lt_min (hz₂d.trans_le (min_le_left _ _))
        ((hz₂d.trans_le (min_le_right _ _)).trans hz₂δ))
    have hz₁₂_dist : dist z₁ z₂ < 1 / ((n : ℝ) + 1) := by
      have d1 : dist z₁ x₀.1 < 1 / (2 * ((n : ℝ) + 1)) := mem_ball.mp hz₁U.2
      have d2 : dist z₂ x₀.1 < 1 / (2 * ((n : ℝ) + 1)) := mem_ball.mp hz₂U.2
      have hhalf : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      linarith [dist_triangle_right z₁ z₂ x₀.1]
    have h3 : dist (f z₁) (f z₂) < ε / 4 :=
      hδ z₁ z₂ (lt_min (hz₁₂_dist.trans hz₁δ) (hz₁₂_dist.trans hz₂δ))
    linarith [dist_triangle (f y₁) (f z₁) (f y₂), dist_triangle (f z₁) (f z₂) (f y₂),
      dist_comm (f y₂) (f z₂)]
  exact hdiam.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))

/-- Stegall small-oscillation criterion for `Descriptive.IsBaireOne` maps on hereditarily Baire
pseudometric spaces, proved under standard Lean axioms. -/
private lemma exists_isOpen_ediam_lt_of_isBaireOne_of_isHereditarilyBaire {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (hX : IsHereditarilyBaire X) {f : X → Y}
    (hf : Descriptive.IsBaireOne f) {ε : ℝ} (hε : 0 < ε) {C : Set X} (hCc : IsClosed C)
    (hCne : C.Nonempty) :
    ∃ U : Set X, IsOpen U ∧ (U ∩ C).Nonempty ∧
      Metric.ediam (f '' (U ∩ C)) < ENNReal.ofReal ε := by
  classical
  by_contra! hfail
  have hbig (U : Set X) (hUo : IsOpen U) (hUC : (U ∩ C).Nonempty) :
      ∃ p ∈ U ∩ C, ∃ q ∈ U ∩ C, ε / 2 < dist (f p) (f q) := by
    have hnot : ¬ Metric.ediam (f '' (U ∩ C)) ≤ ENNReal.ofReal (ε / 2) := fun hle ↦ by
      have hlt : Metric.ediam (f '' (U ∩ C)) < ENNReal.ofReal ε :=
        hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
      exact (hfail U hUo hUC).not_gt hlt
    rw [ediam_le_ofReal_iff (half_pos hε).le] at hnot
    push Not at hnot
    obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hdist⟩ := hnot
    exact ⟨p, hp, q, hq, hdist⟩
  let stepD : {A : Set X // A.Countable ∧ A ⊆ C} → {A : Set X // A.Countable ∧ A ⊆ C} :=
    fun ⟨A, hAc, hAC⟩ ↦
      have : Countable A := hAc.to_subtype
      let hpair (d : A) (m : ℕ) :=
        hbig (ball d.1 (1 / ((m : ℝ) + 1))) isOpen_ball
          ⟨d.1, mem_ball_self (by positivity), hAC d.2⟩
      let B : Set X :=
        A ∪ ⋃ (d : A) (m : ℕ), {(hpair d m).choose, (hpair d m).choose_spec.2.choose}
      have hBc : B.Countable := hAc.union
        (countable_iUnion fun _ ↦ countable_iUnion fun _ ↦ (Set.toFinite _).countable)
      have hBC : B ⊆ C := union_subset hAC <| iUnion₂_subset fun d m ↦ by
        rintro x (rfl | rfl)
        exacts [(hpair d m).choose_spec.1.2, (hpair d m).choose_spec.2.choose_spec.1.2]
      ⟨B, hBc, hBC⟩
  let D : ℕ → {A : Set X // A.Countable ∧ A ⊆ C} :=
    Nat.rec ⟨{hCne.some}, countable_singleton _, singleton_subset_iff.mpr hCne.some_mem⟩
      fun _ prev ↦ stepD prev
  let D_union : Set X := ⋃ k : ℕ, (D k).1
  let S : Set X := closure D_union
  have hSc : IsClosed S := isClosed_closure
  have hSC : S ⊆ C := closure_minimal (iUnion_subset fun k ↦ (D k).2.2) hCc
  have hSne : S.Nonempty := ⟨hCne.some, subset_closure (mem_iUnion.mpr ⟨0, rfl⟩)⟩
  have hS_sep : IsSeparable S := (countable_iUnion fun k ↦ (D k).2.1).isSeparable.closure
  have hS_osc (U : Set X) (hUo : IsOpen U) (hUS : (U ∩ S).Nonempty) :
      ∃ p ∈ U ∩ S, ∃ q ∈ U ∩ S, ε / 2 < dist (f p) (f q) := by
    obtain ⟨s, hsU, hsS⟩ := hUS
    obtain ⟨d, hdU, hdDu⟩ := mem_closure_iff.mp hsS U hUo hsU
    obtain ⟨k, hdk⟩ := mem_iUnion.mp hdDu
    obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUo d hdU
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hrpos
    let hpair := hbig (ball d (1 / ((m : ℝ) + 1))) isOpen_ball
      ⟨d, mem_ball_self (by positivity), (D k).2.2 hdk⟩
    let p := hpair.choose
    let q := hpair.choose_spec.2.choose
    refine ⟨p, ⟨hrball ((mem_ball.mp hpair.choose_spec.1.1).trans hm),
        subset_closure (mem_iUnion.mpr ⟨k + 1, Or.inr (mem_iUnion.mpr
          ⟨⟨d, hdk⟩, mem_iUnion.mpr ⟨m, Or.inl rfl⟩⟩)⟩)⟩,
      q, ⟨hrball ((mem_ball.mp hpair.choose_spec.2.choose_spec.1.1).trans hm),
        subset_closure (mem_iUnion.mpr ⟨k + 1, Or.inr (mem_iUnion.mpr
          ⟨⟨d, hdk⟩, mem_iUnion.mpr ⟨m, Or.inr rfl⟩⟩)⟩)⟩,
      hpair.choose_spec.2.choose_spec.2⟩
  obtain ⟨ℬ, hℬ_sd, hℬ_open, hℬ_cov, hℬ_diam⟩ :=
    exists_isSigmaDiscreteSetFamily_isOpen_ediam_lt Y (by positivity : 0 < ε / 4)
  obtain ⟨B₀, hB₀_eq, hB₀_disc⟩ := isSigmaDiscreteSetFamily_iff.mp hℬ_sd
  have hB₀_open (n : ℕ) : ∀ B ∈ B₀ n, IsOpen B := fun B hB ↦
    hℬ_open B (hB₀_eq ▸ mem_iUnion.mpr ⟨n, hB⟩)
  have hB₀_diam (n : ℕ) : ∀ B ∈ B₀ n, Metric.ediam B < ENNReal.ofReal (ε / 4) := fun B hB ↦
    hℬ_diam B (hB₀_eq ▸ mem_iUnion.mpr ⟨n, hB⟩)
  have : BaireSpace S := (isHereditarilyBaire_iff.mp hX) S hSc
  have : Nonempty S := hSne.to_subtype
  let fS : S → Y := S.domRestrict f
  have hfS : Descriptive.IsBaireOne fS := hf.domRestrict S
  have hS_cov_n : (⋃ n : ℕ, fS ⁻¹' (⋃₀ B₀ n)) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨B, hBℬ, hfxB⟩ := mem_sUnion.mp (hℬ_cov ▸ mem_univ (fS x))
    obtain ⟨n, hBn⟩ := mem_iUnion.mp (hB₀_eq ▸ hBℬ)
    exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨B, hBn, hfxB⟩⟩
  have hex_n : ∃ n : ℕ, ¬ IsMeagre (fS ⁻¹' (⋃₀ B₀ n)) := by
    by_contra! hall
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (hS_cov_n ▸ isMeagre_iUnion hall)
  obtain ⟨n, hn_nm⟩ := hex_n
  obtain ⟨K, hKc, hKeq⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp
    (Descriptive.isBaireOne_iff.mp hfS _ (isOpen_sUnion (hB₀_open n)))
  have hex_m : ∃ m : ℕ, ¬ IsMeagre (K m) := by
    by_contra! hall; exact hn_nm (hKeq ▸ isMeagre_iUnion hall)
  obtain ⟨m, hm_nm⟩ := hex_m
  have hm_int : (interior (K m)).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hm_nm ((hKc m).isNowhereDense_iff.mpr hemp).isMeagre
  obtain ⟨z, hz_int⟩ := hm_int
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
  have hball_sub : Metric.closedBall z (r / 2) ⊆ K m := fun w hw ↦
    interior_subset (hrball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (half_lt_self hrpos))))
  let F : Set X := S ∩ Metric.closedBall z.1 (r / 2)
  have hFS : F ⊆ S := inter_subset_left
  have hFc : IsClosed F := hSc.inter isClosed_closedBall
  have hFne : F.Nonempty := ⟨z.1, z.2, mem_closedBall_self (half_pos hrpos).le⟩
  have hF_im_sub : f '' F ⊆ ⋃₀ B₀ n := by
    rintro _ ⟨x, ⟨hxS, hxball⟩, rfl⟩
    have hxKm : (⟨x, hxS⟩ : S) ∈ K m :=
      hball_sub (by simpa only [mem_closedBall, Subtype.dist_eq] using hxball)
    have hxpre : (⟨x, hxS⟩ : S) ∈ fS ⁻¹' (⋃₀ B₀ n) := hKeq ▸ mem_iUnion.mpr ⟨m, hxKm⟩
    exact hxpre
  have hF_sep : IsSeparable F := hS_sep.mono hFS
  have : SeparableSpace F := hF_sep.separableSpace
  have : SecondCountableTopology F := UniformSpace.secondCountable_of_separable F
  have : BaireSpace F := (isHereditarilyBaire_iff.mp hX) F hFc
  have : Nonempty F := hFne.to_subtype
  let fF : F → Y := F.domRestrict f
  have hfF : Descriptive.IsBaireOne fF := hf.domRestrict F
  let ℐ : Set (Set Y) := {B ∈ B₀ n | (F ∩ f ⁻¹' B).Nonempty}
  by_cases hℐ_count : ℐ.Countable
  · have hG₀_open : IsOpen (((↑) : F → X) ⁻¹' ball z.1 (r / 2)) :=
      isOpen_ball.preimage continuous_subtype_val
    have hG₀_ne : (((↑) : F → X) ⁻¹' ball z.1 (r / 2)).Nonempty :=
      ⟨⟨z.1, z.2, mem_closedBall_self (half_pos hrpos).le⟩, mem_ball_self (half_pos hrpos)⟩
    choose L hLc hLeq using fun B : ℐ ↦ Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp
      (Descriptive.isBaireOne_iff.mp hfF B.1 (hB₀_open n B.1 B.2.1))
    have : Countable ℐ := hℐ_count.to_subtype
    have hG₀_cov : (((↑) : F → X) ⁻¹' ball z.1 (r / 2)) ⊆
        ⋃ p : ℐ × ℕ, (L p.1 p.2 ∩ (((↑) : F → X) ⁻¹' ball z.1 (r / 2))) := by
      intro w hw
      obtain ⟨B, hBn, hfwB⟩ := mem_sUnion.mp (hF_im_sub (mem_image_of_mem f w.2))
      obtain ⟨j, hwj⟩ := mem_iUnion.mp ((hLeq ⟨B, hBn, w.1, w.2, hfwB⟩).subset hfwB)
      exact mem_iUnion.mpr ⟨(⟨B, hBn, w.1, w.2, hfwB⟩, j), hwj, hw⟩
    have hex_p : ∃ p : ℐ × ℕ,
        (interior (L p.1 p.2) ∩ (((↑) : F → X) ⁻¹' ball z.1 (r / 2))).Nonempty := by
      by_contra! hall
      have hnd (p : ℐ × ℕ) :
          IsNowhereDense (L p.1 p.2 ∩ (((↑) : F → X) ⁻¹' ball z.1 (r / 2))) := by
        rw [IsNowhereDense, eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨u, hu_int, hu⟩ := mem_closure_iff.mp (interior_subset hw) _ isOpen_interior hw
        have hu_in : u ∈ interior (L p.1 p.2) := interior_maximal
          (interior_subset.trans (closure_minimal inter_subset_left (hLc p.1 p.2)))
          isOpen_interior hu_int
        have hbad : u ∈ interior (L p.1 p.2) ∩ (((↑) : F → X) ⁻¹' ball z.1 (r / 2)) :=
          ⟨hu_in, hu.2⟩
        rw [hall p] at hbad; exact hbad
      exact not_isMeagre_of_isOpen hG₀_open hG₀_ne
        ((isMeagre_iUnion fun p ↦ (hnd p).isMeagre).mono hG₀_cov)
    obtain ⟨⟨B, j⟩, w₀, hw₀_int, hw₀_ball⟩ := hex_p
    obtain ⟨V, hVo, hV_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := L B j))
    let U : Set X := V ∩ ball z.1 (r / 2)
    have hUo : IsOpen U := hVo.inter isOpen_ball
    have hUS_ne : (U ∩ S).Nonempty :=
      ⟨w₀.1, ⟨by rw [← hV_eq] at hw₀_int; exact hw₀_int, hw₀_ball⟩, hFS w₀.2⟩
    have hUS_im : f '' (U ∩ S) ⊆ B.1 := by
      rintro _ ⟨x, ⟨⟨hxV, hxball⟩, hxS⟩, rfl⟩
      have hxF : x ∈ F := ⟨hxS, mem_closedBall.mpr (mem_ball.mp hxball).le⟩
      have hxL : (⟨x, hxF⟩ : F) ∈ L B j := interior_subset (by rw [← hV_eq]; exact hxV)
      exact (hLeq B).symm.subset (mem_iUnion.mpr ⟨j, hxL⟩)
    obtain ⟨p, hp, q, hq, hpq⟩ := hS_osc U hUo hUS_ne
    have hlt : edist (f p) (f q) < ENNReal.ofReal (ε / 4) :=
      (Metric.edist_le_ediam_of_mem (hUS_im (mem_image_of_mem f hp))
        (hUS_im (mem_image_of_mem f hq))).trans_lt (hB₀_diam n B.1 B.2.1)
    rw [edist_dist] at hlt
    linarith [(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt]
  · choose xB hxB using fun B : ℐ ↦ B.2.2
    have hxB_inj : Injective (fun B : ℐ ↦ (⟨xB B, (hxB B).1⟩ : F)) := by
      intro B₁ B₂ heq
      have hval : xB B₁ = xB B₂ := congrArg Subtype.val heq
      by_contra hne
      exact Set.disjoint_left.mp
        ((hB₀_disc n).pairwiseDisjoint B₁.2.1 B₂.2.1 fun h ↦ hne (Subtype.ext h))
        (hxB B₁).2 (hval ▸ (hxB B₂).2)
    let T : Set F := Set.range (fun B : ℐ ↦ (⟨xB B, (hxB B).1⟩ : F))
    have hT_unc : ¬ T.Countable := fun hTc ↦ by
      have : Countable T := hTc.to_subtype
      let e : ℐ → T := fun B ↦ ⟨⟨xB B, (hxB B).1⟩, mem_range_self B⟩
      have he_inj : Injective e := fun _ _ h ↦ hxB_inj (congrArg Subtype.val h)
      have : Countable ℐ := he_inj.countable
      exact hℐ_count (Set.countable_coe_iff.mp inferInstance)
    obtain ⟨ℬF, hℬFc, -, hℬF_basis⟩ := TopologicalSpace.exists_countable_basis F
    let P : Set F := {w ∈ T | ∀ U : Set F, IsOpen U → w ∈ U → ¬ (U ∩ T).Countable}
    have hTP_count : (T \ P).Countable := by
      let 𝒞 : Set (Set F) := {V ∈ ℬF | (V ∩ T).Countable}
      have h𝒞c : 𝒞.Countable := hℬFc.mono (sep_subset _ _)
      have hsub : T \ P ⊆ ⋃ V ∈ 𝒞, (V ∩ T) := by
        rintro w ⟨hwT, hwP⟩
        simp only [P, mem_sep_iff] at hwP
        push Not at hwP
        obtain ⟨U, hUo, hwU, hUTc⟩ := hwP hwT
        obtain ⟨V, hVℬ, hwV, hVU⟩ := hℬF_basis.exists_subset_of_mem_open hwU hUo
        exact mem_iUnion₂.mpr ⟨V, ⟨hVℬ, hUTc.mono (inter_subset_inter_left T hVU)⟩, hwV, hwT⟩
      exact (h𝒞c.biUnion fun _ hV ↦ hV.2).mono hsub
    have hP_unc : ¬ P.Countable := fun hPc ↦ hT_unc ((hPc.union hTP_count).mono fun w hw ↦
      (em (w ∈ P)).elim Or.inl fun h ↦ Or.inr ⟨hw, h⟩)
    have hP_open_unc (U : Set F) (hUo : IsOpen U) (hUP : (U ∩ P).Nonempty) :
        ¬ (U ∩ P).Countable := by
      intro hUPc
      obtain ⟨w, hwU, hwP⟩ := hUP
      exact hwP.2 U hUo hwU ((hUPc.union hTP_count).mono fun y ⟨hyU, hyT⟩ ↦
        (em (y ∈ P)).elim (fun h ↦ Or.inl ⟨hyU, h⟩) fun h ↦ Or.inr ⟨hyT, h⟩)
    let P_X : Set X := ((↑) : F → X) '' P
    let E : Set X := closure P_X
    have hEc : IsClosed E := isClosed_closure
    have hEF : E ⊆ F := closure_minimal (Subtype.coe_image_subset F P) hFc
    have hP_ne : P.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      exact hP_unc (hemp ▸ countable_empty)
    have hE_ne : E.Nonempty := let ⟨w, hwP⟩ := hP_ne; ⟨w.1, subset_closure ⟨w, hwP, rfl⟩⟩
    have hE_sep : IsSeparable E := hF_sep.mono hEF
    have : SeparableSpace E := hE_sep.separableSpace
    have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
    have : BaireSpace E := (isHereditarilyBaire_iff.mp hX) E hEc
    have : Nonempty E := hE_ne.to_subtype
    obtain ⟨ℬE, hℬEc, -, hℬE_basis⟩ := TopologicalSpace.exists_countable_basis E
    let 𝒲 : Set (Set E) := {W ∈ ℬE | W.Nonempty}
    have h𝒲c : 𝒲.Countable := hℬEc.mono (sep_subset _ _)
    have h𝒲ne : 𝒲.Nonempty := by
      obtain ⟨W, hWℬ, hWmem, -⟩ :=
        hℬE_basis.exists_subset_of_mem_open (mem_univ hE_ne.to_subtype.some) isOpen_univ
      exact ⟨W, hWℬ, hE_ne.to_subtype.some, hWmem⟩
    obtain ⟨u, hu_eq⟩ := h𝒲c.exists_eq_range h𝒲ne
    have hW_inf (W : Set E) (hWo : IsOpen W) (hWne : W.Nonempty) :
        ¬ (W ∩ (((↑) : E → X) ⁻¹' P_X)).Countable := fun hcnt ↦ by
      obtain ⟨V, hVo, hV_eq⟩ := isOpen_induced_iff.mp hWo
      obtain ⟨e, heW⟩ := hWne
      obtain ⟨_, hp₀V, w₀, hw₀P, rfl⟩ :=
        mem_closure_iff.mp e.2 V hVo (by rw [← hV_eq] at heW; exact heW)
      have : Countable ↥(W ∩ (((↑) : E → X) ⁻¹' P_X)) := hcnt.to_subtype
      let g : ↥((((↑) : F → X) ⁻¹' V) ∩ P) → ↥(W ∩ (((↑) : E → X) ⁻¹' P_X)) :=
        fun ⟨w, hwV, hwP⟩ ↦
          ⟨⟨w.1, subset_closure ⟨w, hwP, rfl⟩⟩, by rw [← hV_eq]; exact hwV, ⟨w, hwP, rfl⟩⟩
      have hg_inj : Injective g := fun _ _ hab ↦
        Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) hab))
      have : Countable ↥((((↑) : F → X) ⁻¹' V) ∩ P) := hg_inj.countable
      exact hP_open_unc (((↑) : F → X) ⁻¹' V) (hVo.preimage continuous_subtype_val)
        ⟨w₀, hp₀V, hw₀P⟩ (Set.countable_coe_iff.mp this)
    let P_E : Set E := ((↑) : E → X) ⁻¹' P_X
    have hpick_pair (k : ℕ) (used : Finset E) :
        ∃ pq : E × E, pq.1 ∈ u k ∩ P_E ∧ pq.2 ∈ u k ∩ P_E ∧
          pq.1 ∉ used ∧ pq.2 ∉ insert pq.1 used := by
      have hmem : u k ∈ 𝒲 := hu_eq ▸ mem_range_self k
      have hinf := hW_inf (u k) (hℬE_basis.isOpen hmem.1) hmem.2
      have h1 : ((u k ∩ P_E) \ (used : Set E)).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
        exact hinf (used.finite_toSet.countable.mono hemp)
      obtain ⟨p₁, hp₁_in, hp₁_not⟩ := h1
      have h2 : ((u k ∩ P_E) \ ((insert p₁ used : Finset E) : Set E)).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
        exact hinf ((insert p₁ used).finite_toSet.countable.mono hemp)
      obtain ⟨q₁, hq₁_in, hq₁_not⟩ := h2
      exact ⟨(p₁, q₁), hp₁_in, hq₁_in, hp₁_not, hq₁_not⟩
    let stepPair : ∀ k : ℕ, (∀ j < k, E × E) → E × E := fun k rec ↦
      let used : Finset E := (Finset.range k).biUnion fun j ↦
        if hj : j < k then {(rec j hj).1, (rec j hj).2} else ∅
      (hpick_pair k used).choose
    let pq : ℕ → E × E := Nat.strongRec stepPair
    let p : ℕ → E := fun k ↦ (pq k).1
    let q : ℕ → E := fun k ↦ (pq k).2
    have hpq_spec (k : ℕ) :
        p k ∈ u k ∩ P_E ∧ q k ∈ u k ∩ P_E ∧
          p k ∉ ((Finset.range k).biUnion fun j ↦ {p j, q j} : Finset E) ∧
          q k ∉ insert (p k) ((Finset.range k).biUnion fun j ↦ {p j, q j} : Finset E) := by
      have hfix : pq k = stepPair k (fun j _ ↦ pq j) := Nat.strongRec_eq stepPair k
      have heq_used : ((Finset.range k).biUnion fun j ↦
          if hj : j < k then {(pq j).1, (pq j).2} else ∅) =
          (Finset.range k).biUnion fun j ↦ {p j, q j} :=
        Finset.biUnion_congr rfl fun j hj ↦ by simp [p, q, Finset.mem_range.mp hj]
      let used0 : Finset E := (Finset.range k).biUnion fun j ↦
        if hj : j < k then {(pq j).1, (pq j).2} else ∅
      simpa only [p, q, hfix, stepPair, used0, heq_used] using (hpick_pair k used0).choose_spec
    have hpq_disj : Disjoint (Set.range p) (Set.range q) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, heq⟩
      rcases lt_trichotomy a b with hab | rfl | hba
      · have ha : p a ∈ (Finset.range b).biUnion fun j ↦ {p j, q j} :=
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr hab, Finset.mem_insert_self _ _⟩
        exact (hpq_spec b).2.2.2 (heq ▸ Finset.mem_insert_of_mem ha)
      · exact (hpq_spec a).2.2.2 (heq ▸ Finset.mem_insert_self _ _)
      · have hb : q b ∈ (Finset.range a).biUnion fun j ↦ {p j, q j} :=
          Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr hba,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        exact (hpq_spec a).2.2.1 (heq.symm ▸ hb)
    let 𝒢₀ : Set (Set Y) := {B ∈ B₀ n | ∃ k : ℕ, f (p k).1 ∈ B}
    let 𝒢₁ : Set (Set Y) := B₀ n \ 𝒢₀
    let fE : E → Y := E.domRestrict f
    have hfE : Descriptive.IsBaireOne fE := hf.domRestrict E
    let A₀ : Set E := fE ⁻¹' (⋃₀ 𝒢₀)
    let A₁ : Set E := fE ⁻¹' (⋃₀ 𝒢₁)
    have hA₀_dense : Dense A₀ := by
      refine hℬE_basis.dense_iff.mpr fun W hWℬ hwW ↦ ?_
      have hW𝒲 : W ∈ 𝒲 := ⟨hWℬ, hwW⟩
      obtain ⟨k, hk⟩ := mem_range.mp (hu_eq ▸ hW𝒲)
      obtain ⟨B, hBn, hfpB⟩ := mem_sUnion.mp (hF_im_sub (mem_image_of_mem f (hEF (p k).2)))
      exact ⟨p k, hk ▸ (hpq_spec k).1.1, mem_sUnion.mpr ⟨B, ⟨hBn, k, hfpB⟩, hfpB⟩⟩
    have hA₁_dense : Dense A₁ := by
      refine hℬE_basis.dense_iff.mpr fun W hWℬ hwW ↦ ?_
      have hW𝒲 : W ∈ 𝒲 := ⟨hWℬ, hwW⟩
      obtain ⟨k, hk⟩ := mem_range.mp (hu_eq ▸ hW𝒲)
      obtain ⟨B, hBn, hfqB⟩ := mem_sUnion.mp (hF_im_sub (mem_image_of_mem f (hEF (q k).2)))
      have hBnot : B ∉ 𝒢₀ := by
        rintro ⟨-, m, hfpB⟩
        obtain ⟨w₁, hw₁P, hq_eq⟩ := (hpq_spec k).2.1.2
        obtain ⟨w₂, hw₂P, hp_eq⟩ := (hpq_spec m).1.2
        obtain ⟨B₁, rfl⟩ := hw₁P.1
        obtain ⟨B₂, rfl⟩ := hw₂P.1
        dsimp only at hq_eq hp_eq
        have hB_eq {B' : Set Y} (hB' : B' ∈ B₀ n) {y : Y} (hy : y ∈ B) (hy' : y ∈ B') :
            B = B' := by
          by_contra hne
          exact Set.disjoint_left.mp ((hB₀_disc n).pairwiseDisjoint hBn hB' hne) hy hy'
        have hB₁₂ : B₁ = B₂ := Subtype.ext
          ((hB_eq B₁.2.1 (hq_eq ▸ hfqB) (hxB B₁).2).symm.trans
            (hB_eq B₂.2.1 (hp_eq ▸ hfpB) (hxB B₂).2))
        have hpq_val : (p m).1 = (q k).1 := by rw [← hp_eq, ← hq_eq, hB₁₂]
        exact Set.disjoint_left.mp hpq_disj (mem_range_self m)
          ⟨k, Subtype.ext hpq_val.symm⟩
      exact ⟨q k, hk ▸ (hpq_spec k).2.1.1, mem_sUnion.mpr ⟨B, ⟨hBn, hBnot⟩, hfqB⟩⟩
    have hA_disj : Disjoint A₀ A₁ := by
      rw [Set.disjoint_left]
      rintro e ⟨B₀', hB₀'mem, he₀⟩ ⟨B₁', hB₁'mem, he₁⟩
      exact Set.disjoint_left.mp ((hB₀_disc n).pairwiseDisjoint hB₀'mem.1 hB₁'mem.1
        fun h ↦ hB₁'mem.2 (h ▸ hB₀'mem)) he₀ he₁
    have hA_cov : A₀ ∪ A₁ = Set.univ := by
      refine eq_univ_of_forall fun e ↦ ?_
      obtain ⟨B, hBn, hfeB⟩ := mem_sUnion.mp (hF_im_sub (mem_image_of_mem f (hEF e.2)))
      exact if hB𝒢 : B ∈ 𝒢₀ then Or.inl (mem_sUnion.mpr ⟨B, hB𝒢, hfeB⟩)
        else Or.inr (mem_sUnion.mpr ⟨B, ⟨hBn, hB𝒢⟩, hfeB⟩)
    have hA_res {A B : Set E} (hD : Dense A) (hdis : Disjoint A B) (hcov : A ∪ B = Set.univ)
        (hBFσ : Descriptive.IsBoldfaceSigma0 2 B) : A ∈ residual E := by
      have hcomp : A = Bᶜ := Subset.antisymm (fun e heA heB ↦ Set.disjoint_left.mp hdis heA heB)
        fun e hnot ↦ (eq_univ_iff_forall.mp hcov e).elim id (fun h ↦ (hnot h).elim)
      have hGδ : IsGδ A := by
        rwa [hcomp, ← Descriptive.isBoldfacePi0_two_iff_isGδ, Descriptive.isBoldfacePi0_compl_iff]
      obtain ⟨W, hWo, hWeq⟩ := hGδ.eq_iInter_nat
      rw [hWeq] at hD ⊢
      exact countable_iInter_mem.mpr fun j ↦
        residual_of_dense_open (hWo j) (hD.mono (iInter_subset W j))
    have hFσ_of (𝒢 : Set (Set Y)) (h𝒢 : 𝒢 ⊆ B₀ n) :
        Descriptive.IsBoldfaceSigma0 2 (fE ⁻¹' (⋃₀ 𝒢)) :=
      Descriptive.isBaireOne_iff.mp hfE _ (isOpen_sUnion fun B hB ↦ hB₀_open n B (h𝒢 hB))
    have hres₀ := hA_res hA₀_dense hA_disj hA_cov (hFσ_of 𝒢₁ fun _ h ↦ h.1)
    have hres₁ :=
      hA_res hA₁_dense hA_disj.symm (union_comm A₀ A₁ ▸ hA_cov) (hFσ_of 𝒢₀ fun _ h ↦ h.1)
    obtain ⟨e, he₀, he₁⟩ := (dense_of_mem_residual (inter_mem hres₀ hres₁)).nonempty
    exact Set.disjoint_left.mp hA_disj he₀ he₁

/-- **Karlova–Mykhaylyuk theorem (forward implication)**: if a pseudometric domain `X` is
hereditarily Baire and `f : X → Y` is `Descriptive.IsBaireOne`, then `f` has the LTZ-property. -/
theorem hasLTZProperty_of_isBaireOne_of_isHereditarilyBaire {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (hX : IsHereditarilyBaire X) {f : X → Y}
    (hf : Descriptive.IsBaireOne f) : HasLTZProperty f := by
  classical
  refine hasLTZProperty_iff.mpr fun ε hε ↦ ?_
  obtain ⟨ℰ, hℰ_sd, hℰ_Fσ, hℰ_cov, hℰ_diam⟩ :=
    exists_isSigmaDiscreteSetFamily_isBoldfaceSigma0_two_ediam_lt_local
      (by positivity : 0 < ε / 2) fun C hCc hCne ↦
        exists_isOpen_ediam_lt_of_isBaireOne_of_isHereditarilyBaire
          hX hf (by positivity) hCc hCne
  obtain ⟨B, hB_eq, hB_disc⟩ := isSigmaDiscreteSetFamily_iff.mp hℰ_sd
  choose C₀ hC₀_closed hC₀_eq using fun (n : ℕ) (E : B n) ↦
    Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp
      (hℰ_Fσ E.1 (hB_eq ▸ mem_iUnion.mpr ⟨n, E.2⟩))
  let C (p : ℕ) : B (Nat.unpair p).1 → Set X := fun E ↦ C₀ (Nat.unpair p).1 E (Nat.unpair p).2
  have hC_sub (p : ℕ) (E : B (Nat.unpair p).1) : C p E ⊆ E.1 := by
    dsimp only [C]; rw [hC₀_eq (Nat.unpair p).1 E]; exact subset_iUnion _ _
  have hC_disc (p : ℕ) : IsDiscreteFamily (C p) :=
    (isDiscreteSetFamily_iff_isDiscreteFamily_coe.mp (hB_disc _)).mono (hC_sub p)
  let K : ℕ → Set X := fun p ↦ ⋃ E : B (Nat.unpair p).1, C p E
  have hK_closed (p : ℕ) : IsClosed (K p) :=
    (hC_disc p).isClosed_iUnion fun E ↦ hC₀_closed _ E _
  have hK_cov : (⋃ p : ℕ, K p) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨E₀, hE₀ℰ, hxE₀⟩ := mem_sUnion.mp (hℰ_cov ▸ mem_univ x)
    obtain ⟨n, hE₀Bn⟩ := mem_iUnion.mp (hB_eq ▸ hE₀ℰ)
    obtain ⟨k, hxk⟩ := mem_iUnion.mp ((hC₀_eq n ⟨E₀, hE₀Bn⟩).subset hxE₀)
    have hpair := Nat.unpair_pair n k
    refine mem_iUnion.mpr ⟨Nat.pair n k, mem_iUnion.mpr ⟨⟨E₀, by simpa [hpair] using hE₀Bn⟩, ?_⟩⟩
    have htrans : ∀ a b (ha : a = (Nat.unpair (Nat.pair n k)).1)
        (hb : b = (Nat.unpair (Nat.pair n k)).2) (hmem : E₀ ∈ B a),
        x ∈ C₀ a ⟨E₀, hmem⟩ b → x ∈ C (Nat.pair n k) ⟨E₀, ha ▸ hmem⟩ := by
      rintro _ _ rfl rfl _ h; exact h
    exact htrans n k (congrArg Prod.fst hpair).symm (congrArg Prod.snd hpair).symm hE₀Bn hxk
  have hex (x : X) : ∃ p : ℕ, x ∈ K p := mem_iUnion.mp (hK_cov.ge (mem_univ x))
  let idx (x : X) : ℕ := Nat.find (hex x)
  have hexE (x : X) : ∃ E : B (Nat.unpair (idx x)).1, x ∈ C (idx x) E :=
    mem_iUnion.mp (Nat.find_spec (hex x))
  let Ex (x : X) : B (Nat.unpair (idx x)).1 := (hexE x).choose
  choose V hVo hxV hVsub using fun x : X ↦ hC_disc (idx x) x
  let U (x : X) : Set X := V x ∩ (⋃ q ∈ Finset.range (idx x), K q)ᶜ
  have hUo (x : X) : IsOpen (U x) :=
    (hVo x).inter (isClosed_biUnion_finset fun q _ ↦ hK_closed q).isOpen_compl
  have hxU (x : X) : x ∈ U x := ⟨hxV x, fun hx ↦
    let ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    Nat.find_min (hex x) (Finset.mem_range.mp hq) hxq⟩
  choose δ hδpos hδsub using fun x : X ↦ Metric.isOpen_iff.mp (hUo x) x (hxU x)
  refine ⟨δ, hδpos, fun x y hxy ↦ ?_⟩
  have hyUx : y ∈ U x :=
    hδsub x (by rw [mem_ball, dist_comm]; exact hxy.trans_le (min_le_left _ _))
  have hxUy : x ∈ U y := hδsub y (by rw [mem_ball]; exact hxy.trans_le (min_le_right _ _))
  have hle1 : idx x ≤ idx y := by
    by_contra! hlt
    exact hyUx.2 (mem_iUnion₂.mpr ⟨idx y, Finset.mem_range.mpr hlt, Nat.find_spec (hex y)⟩)
  have hle2 : idx y ≤ idx x := by
    by_contra! hlt
    exact hxUy.2 (mem_iUnion₂.mpr ⟨idx x, Finset.mem_range.mpr hlt, Nat.find_spec (hex x)⟩)
  have heq_idx : idx x = idx y := le_antisymm hle1 hle2
  let E_x : B (Nat.unpair (idx x)).1 := Ex x
  let E_y : B (Nat.unpair (idx x)).1 := ⟨(Ex y).1, by rw [heq_idx]; exact (Ex y).2⟩
  have hy_in_Ey : y ∈ C (idx x) E_y := by
    have htrans : ∀ p₁ p₂ (hp : p₁ = p₂) (E : B (Nat.unpair p₂).1),
        y ∈ C p₂ E → y ∈ C p₁ ⟨E.1, hp ▸ E.2⟩ := by
      rintro p₁ _ rfl E h; exact h
    exact htrans (idx x) (idx y) heq_idx (Ex y) (hexE y).choose_spec
  have hE_eq : E_x = E_y := hVsub x ⟨x, hxV x, (hexE x).choose_spec⟩ ⟨y, hyUx.1, hy_in_Ey⟩
  have hxE : x ∈ E_x.1 := hC_sub (idx x) E_x (hexE x).choose_spec
  have hyE : y ∈ E_x.1 := hE_eq ▸ hC_sub (idx x) E_y hy_in_Ey
  have hed : edist (f x) (f y) < ENNReal.ofReal (ε / 2) :=
    (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hxE) (mem_image_of_mem f hyE)).trans_lt
      (hℰ_diam E_x.1 (hB_eq ▸ mem_iUnion.mpr ⟨_, E_x.2⟩))
  rw [edist_dist] at hed
  exact ((ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hed).trans (half_lt_self hε)

/-- **Karlova–Mykhaylyuk theorem**: on a hereditarily Baire metric space `X`, a map `f : X → Y`
into a metric space `Y` is `Descriptive.IsBaireOne` if and only if it has the LTZ-property. -/
theorem isBaireOne_iff_hasLTZProperty_of_isHereditarilyBaire {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (hX : IsHereditarilyBaire X) {f : X → Y} :
    Descriptive.IsBaireOne f ↔ HasLTZProperty f :=
  ⟨hasLTZProperty_of_isBaireOne_of_isHereditarilyBaire hX,
    isBaireOne_of_hasLTZProperty_of_isHereditarilyBaire hX⟩

end HereditarilyBaireAddi

section EquiFamiliesHLLAndAli

/-- When a pseudometric domain `X` is separable, every member of an equi-Baire 1 family
`ℱ : Set (X → Y)` is `Descriptive.IsBaireOne`. -/
theorem isBaireOne_of_mem_of_isEquiBaireOne_of_separable {X Y : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [PseudoMetricSpace Y] {ℱ : Set (X → Y)} {f : X → Y}
    (hℱ : IsEquiBaireOne ℱ) (hf : f ∈ ℱ) : Descriptive.IsBaireOne f :=
  isBaireOne_of_hasLTZProperty_of_separable (hℱ.hasLTZProperty hf)

/-- When a pseudometric domain `X` is hereditarily Baire, every member of an equi-Baire 1 family
`ℱ : Set (X → Y)` is `Descriptive.IsBaireOne`. -/
theorem isBaireOne_of_mem_of_isEquiBaireOne_of_isHereditarilyBaire {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (hX : IsHereditarilyBaire X)
    {ℱ : Set (X → Y)} {f : X → Y} (hℱ : IsEquiBaireOne ℱ) (hf : f ∈ ℱ) :
    Descriptive.IsBaireOne f :=
  isBaireOne_of_hasLTZProperty_of_isHereditarilyBaire hX (hℱ.hasLTZProperty hf)

/-- Every member of an equi-Lebesgue family into a pseudometric space is
`Descriptive.IsBaireOne`. -/
theorem isBaireOne_of_mem_of_isEquiLebesgue {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} {f : X → Y} (hℱ : IsEquiLebesgue ℱ) (hf : f ∈ ℱ) :
    Descriptive.IsBaireOne f :=
  isBaireOne_of_hasLebesgueProperty (hℱ.hasLebesgueProperty hf)

/-- Every equi-Lebesgue family of functions between pseudometric spaces is equi-Baire 1. -/
theorem isEquiBaireOne_of_isEquiLebesgue {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiLebesgue ℱ) : IsEquiBaireOne ℱ := by
  refine isEquiBaireOne_iff.mpr fun ε hε ↦ ?_
  obtain ⟨C, hCc, hcov, hdist⟩ := isEquiLebesgue_iff_forall_dist_le.mp hℱ ε hε
  exact exists_delta_of_closed_cover hCc hcov hdist

/-- When a pseudometric domain `X` is separable, every equi-Baire 1 family of functions is
equi-Lebesgue. -/
theorem isEquiLebesgue_of_isEquiBaireOne_of_separable {X Y : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [PseudoMetricSpace Y] {ℱ : Set (X → Y)} (hℱ : IsEquiBaireOne ℱ) :
    IsEquiLebesgue ℱ :=
  isEquiLebesgue_iff_forall_dist_le.mpr fun _ hε ↦
    exists_closed_cover_of_pointwise_delta (isEquiBaireOne_iff.mp hℱ _ (by positivity))

/-- On any non-separable metric space `X`, the singleton `{id} : Set (X → X)` is equi-Baire 1 yet
fails to be equi-Lebesgue. -/
theorem exists_isEquiBaireOne_not_isEquiLebesgue_of_not_separableSpace {X : Type*} [MetricSpace X]
    (hns : ¬ SeparableSpace X) :
    IsEquiBaireOne ({id} : Set (X → X)) ∧ ¬ IsEquiLebesgue ({id} : Set (X → X)) := by
  refine ⟨isEquiBaireOne_singleton_iff.mpr (hasLTZProperty_iff.mpr fun ε hε ↦
    ⟨fun _ ↦ ε, fun _ ↦ hε, fun x y hxy ↦ by simpa using hxy⟩), fun h ↦ ?_⟩
  exact not_hasLebesgueProperty_id_of_not_separableSpace hns (isEquiLebesgue_singleton_iff.mp h)

end EquiFamiliesHLLAndAli

end Papers.arxiv_2304_07824
