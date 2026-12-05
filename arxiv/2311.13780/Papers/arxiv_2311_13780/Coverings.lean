module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Areshidze, L. -E. Persson, G. Tephnadze,
   "On the divergence of F\'ejer means with respect to Vilenkin systems on the set of measure
   zero", arXiv:2311.13780 (v1), https://arxiv.org/abs/2311.13780. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13780.FourierBridges

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Basic

/-!
# Countable Cylinder Coverings of Null Sets and Block Grouping

This module constructs, for every `Vilenkin.haarMeasure m hm`-null set `E ⊆ Vilenkin.Group m`
(`∀ k, 2 ≤ m k`), a countable sequence of Vilenkin cylinders covering every point of `E` infinitely
often with total Haar measure `< 1`, and groups those cylinders along strictly increasing cutoffs
`(n_j)` into finite-union blocks `A_j` satisfying `μ(A_j) ≤ M_j⁻¹`.

## Main declarations

- `Papers.arxiv_2311_13780.exists_cylinder_cover_of_measure_zero`: existence of a countable
  cylinder covering of any null set `E` with total measure `< 1`.
- `Papers.arxiv_2311_13780.coverRadius`, `Papers.arxiv_2311_13780.coverCenter`,
  `Papers.arxiv_2311_13780.tsum_haarMeasure_coverCylinder_lt_one`,
  `Papers.arxiv_2311_13780.mem_coverCylinder_infinite`: canonical cover sequences and their
  properties.
- `Papers.arxiv_2311_13780.cutoffIdx`, `Papers.arxiv_2311_13780.cutoffIdx_zero`,
  `Papers.arxiv_2311_13780.strictMono_cutoffIdx`,
  `Papers.arxiv_2311_13780.blockSet`, `Papers.arxiv_2311_13780.blockSet_def`,
  `Papers.arxiv_2311_13780.measurableSet_blockSet`,
  `Papers.arxiv_2311_13780.haarMeasure_blockSet_le`,
  `Papers.arxiv_2311_13780.toReal_haarMeasure_blockSet_le`,
  `Papers.arxiv_2311_13780.mem_blockSet_infinite`: strictly increasing cutoffs `(n_j)` and
  finite-union blocks `(A_j)` meeting every `x ∈ E` infinitely often with `μ(A_j) ≤ M_j⁻¹`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.13780v1`):
- Countable cylinder covering of `E`, tail cutoffs `(n_j)`, and finite-union blocks `(A_j)`
  (Section 3, L321–326): `Papers.arxiv_2311_13780.exists_cylinder_cover_of_measure_zero`,
  `Papers.arxiv_2311_13780.cutoffIdx`, `Papers.arxiv_2311_13780.blockSet`,
  `Papers.arxiv_2311_13780.haarMeasure_blockSet_le`,
  `Papers.arxiv_2311_13780.mem_blockSet_infinite`.

## Formalization Notes

`main.tex` L324 prints `∑_{k = n_j}^∞ μ(I_j) < M_j⁻¹` in place of `μ(I_k)`; formalized here with
the intended `μ(I_k)` summand (`haarMeasure_blockSet_le`). See `README.md#formalization-notes`.
-/

public section

open Filter Set Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_13780

/-! ### Section 1: Countable Cylinder Coverings of Null Sets -/

private lemma outerRegular_haarMeasure {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) :
    (Vilenkin.haarMeasure m hm).OuterRegular := by
  let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨(lt_of_lt_of_le (by decide) (hm k)).ne'⟩
  let _ : ∀ k, UniformSpace (ZMod (m k)) :=
    fun k ↦ TopologicalSpace.pseudoMetrizableSpaceUniformity (ZMod (m k))
  have _ : ∀ k, Filter.IsCountablyGenerated (uniformity (ZMod (m k))) :=
    fun k ↦ TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (ZMod (m k))
  have _ : TopologicalSpace.PseudoMetrizableSpace (Vilenkin.Group m) :=
    UniformSpace.pseudoMetrizableSpace
  have _ : BorelSpace (Vilenkin.Group m) := Pi.borelSpace
  infer_instance

private abbrev CanonCylIdx (m : ℕ → ℕ) : Type :=
  {l : List ℕ // ∀ (i : ℕ) (hi : i < l.length), l[i] < m i}

private def canonCylEmbed {m : ℕ → ℕ} (p : CanonCylIdx m) : Vilenkin.Group m :=
  fun k ↦ if h : k < p.1.length then (p.1[k] : ZMod (m k)) else 0

private def IsMinimalCyl {m : ℕ → ℕ} (U : Set (Vilenkin.Group m)) (p : CanonCylIdx m) : Prop :=
  Vilenkin.cylinder m p.1.length (canonCylEmbed p) ⊆ U ∧
    ∀ n' < p.1.length, ¬ Vilenkin.cylinder m n' (canonCylEmbed p) ⊆ U

private lemma mem_minimalCyl_of_mem_isOpen {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {U : Set (Vilenkin.Group m)} (hU : IsOpen U) {x : Vilenkin.Group m} (hx : x ∈ U) :
    ∃ p : {p : CanonCylIdx m // IsMinimalCyl U p},
      x ∈ Vilenkin.cylinder m p.1.1.length (canonCylEmbed p.1) := by
  classical
  have hm_pos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by decide) (hm k)
  let _ : ∀ k, NeZero (m k) := fun k ↦ ⟨(hm_pos k).ne'⟩
  have hex : ∃ n : ℕ, Vilenkin.cylinder m n x ⊆ U := by
    obtain ⟨I, u, hu, hsub⟩ := (isOpen_pi_iff.1 hU) x hx
    refine ⟨I.sup id + 1, fun z hz ↦ hsub fun k hk ↦ ?_⟩
    have hlt : k < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    rw [Vilenkin.mem_cylinder_iff.1 hz k hlt]
    exact (hu k hk).2
  let n₀ : ℕ := Nat.find hex
  have hn₀_sub : Vilenkin.cylinder m n₀ x ⊆ U := Nat.find_spec hex
  let p : CanonCylIdx m :=
    ⟨List.ofFn (fun i : Fin n₀ ↦ (x i.1).val), fun i hi ↦ by
      simp only [List.getElem_ofFn]
      exact ZMod.val_lt (x i)⟩
  have hlen : p.1.length = n₀ := List.length_ofFn
  have hagree : ∀ k < n₀, canonCylEmbed p k = x k := fun k hk ↦ by
    have hk' : k < p.1.length := hlen ▸ hk
    dsimp only [canonCylEmbed]
    rw [dite_eq_left hk']
    have hel : p.1[k] = (x k).val := by
      simp only [p, List.getElem_ofFn]
    rw [hel, ZMod.natCast_zmod_val]
  have hcyl_eq : Vilenkin.cylinder m p.1.length (canonCylEmbed p) =
      Vilenkin.cylinder m n₀ x := by
    rw [hlen]
    ext z
    simp only [Vilenkin.mem_cylinder_iff]
    exact ⟨fun h k hk ↦ (h k hk).trans (hagree k hk),
      fun h k hk ↦ (h k hk).trans (hagree k hk).symm⟩
  have hp_min : IsMinimalCyl U p := by
    refine ⟨hcyl_eq ▸ hn₀_sub, fun n' hn' hsub' ↦ Nat.find_min hex (hlen ▸ hn') ?_⟩
    have hcyl' : Vilenkin.cylinder m n' x = Vilenkin.cylinder m n' (canonCylEmbed p) := by
      ext z
      simp only [Vilenkin.mem_cylinder_iff]
      exact ⟨fun h k hk ↦ (h k hk).trans (hagree k (hk.trans (hlen ▸ hn'))).symm,
        fun h k hk ↦ (h k hk).trans (hagree k (hk.trans (hlen ▸ hn')))⟩
    exact hcyl' ▸ hsub'
  exact ⟨⟨p, hp_min⟩, hcyl_eq ▸ Vilenkin.mem_cylinder_self m n₀ x⟩

private lemma minimalCyl_eq_of_subset {m : ℕ → ℕ} {U : Set (Vilenkin.Group m)}
    {p₁ p₂ : {p : CanonCylIdx m // IsMinimalCyl U p}}
    (hsub : Vilenkin.cylinder m p₁.1.1.length (canonCylEmbed p₁.1) ⊆
      Vilenkin.cylinder m p₂.1.1.length (canonCylEmbed p₂.1)) :
    p₁ = p₂ := by
  have hmem : canonCylEmbed p₁.1 ∈ Vilenkin.cylinder m p₂.1.1.length (canonCylEmbed p₂.1) :=
    hsub (Vilenkin.mem_cylinder_self m _ _)
  have hagree : ∀ k < p₂.1.1.length, canonCylEmbed p₁.1 k = canonCylEmbed p₂.1 k :=
    fun k hk ↦ Vilenkin.mem_cylinder_iff.1 hmem k hk
  have hlen : p₁.1.1.length = p₂.1.1.length := by
    rcases lt_trichotomy p₁.1.1.length p₂.1.1.length with hlt | heq | hgt
    · exfalso
      have heq_cyl : Vilenkin.cylinder m p₁.1.1.length (canonCylEmbed p₂.1) =
          Vilenkin.cylinder m p₁.1.1.length (canonCylEmbed p₁.1) := by
        ext z
        simp only [Vilenkin.mem_cylinder_iff]
        exact ⟨fun h k hk ↦ (h k hk).trans (hagree k (hk.trans hlt)).symm,
          fun h k hk ↦ (h k hk).trans (hagree k (hk.trans hlt))⟩
      exact p₂.2.2 p₁.1.1.length hlt (heq_cyl ▸ p₁.2.1)
    · exact heq
    · exfalso
      have heq_cyl : Vilenkin.cylinder m p₂.1.1.length (canonCylEmbed p₁.1) =
          Vilenkin.cylinder m p₂.1.1.length (canonCylEmbed p₂.1) := by
        ext z
        simp only [Vilenkin.mem_cylinder_iff]
        exact ⟨fun h k hk ↦ (h k hk).trans (hagree k hk),
          fun h k hk ↦ (h k hk).trans (hagree k hk).symm⟩
      exact p₁.2.2 p₂.1.1.length hgt (heq_cyl ▸ p₂.2.1)
  refine Subtype.ext (Subtype.ext (List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_))
  have hci := hagree i hi₂
  dsimp only [canonCylEmbed] at hci
  rw [dite_eq_left hi₁, dite_eq_left hi₂] at hci
  have hv := congrArg ZMod.val hci
  have hb1 : p₁.1.1[i] < m i := p₁.1.2 i hi₁
  have hb2 : p₂.1.1[i] < m i := p₂.1.2 i hi₂
  rwa [ZMod.val_natCast_of_lt hb1, ZMod.val_natCast_of_lt hb2] at hv

private lemma minimalCyl_pairwise_disjoint {m : ℕ → ℕ} {U : Set (Vilenkin.Group m)} :
    Pairwise fun p₁ p₂ : {p : CanonCylIdx m // IsMinimalCyl U p} ↦
      Disjoint (Vilenkin.cylinder m p₁.1.1.length (canonCylEmbed p₁.1))
        (Vilenkin.cylinder m p₂.1.1.length (canonCylEmbed p₂.1)) := by
  intro p₁ p₂ hne
  rcases Vilenkin.cylinder_subset_or_disjoint m
      (n₁ := p₁.1.1.length) (n₂ := p₂.1.1.length)
      (canonCylEmbed p₁.1) (canonCylEmbed p₂.1) with hsub | hsub | hdisj
  · exact absurd (minimalCyl_eq_of_subset hsub) hne
  · exact absurd (minimalCyl_eq_of_subset hsub).symm hne
  · exact hdisj

/-- Existence of a countable family of cylinders `(I_{r_k}(y_k))` covering any
`Vilenkin.haarMeasure m hm`-null set `E` infinitely often with total measure `< 1`. -/
theorem exists_cylinder_cover_of_measure_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    ∃ (r : ℕ → ℕ) (y : ℕ → Vilenkin.Group m),
      (∑' k : ℕ, Vilenkin.haarMeasure m hm (Vilenkin.cylinder m (r k) (y k))) < 1 ∧
      ∀ x ∈ E, Set.Infinite {k : ℕ | x ∈ Vilenkin.cylinder m (r k) (y k)} := by
  classical
  have _ : (Vilenkin.haarMeasure m hm).OuterRegular := outerRegular_haarMeasure hm
  have hopen : ∀ j : ℕ, ∃ U : Set (Vilenkin.Group m),
      E ⊆ U ∧ IsOpen U ∧ Vilenkin.haarMeasure m hm U < (2⁻¹ : ℝ≥0∞) ^ (j + 3) := by
    intro j
    have hlt : Vilenkin.haarMeasure m hm E < (2⁻¹ : ℝ≥0∞) ^ (j + 3) := by
      rw [hE]
      exact ENNReal.pow_pos (by norm_num) _
    exact Set.exists_isOpen_lt_of_lt E _ hlt
  choose U hEU hUo hU_meas using hopen
  let Idx := Σ j : ℕ, {p : CanonCylIdx m // IsMinimalCyl (U j) p}
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat Idx
  let r : ℕ → ℕ := fun k ↦
    if h : ∃ i : Idx, enc i = k then (Classical.choose h).2.1.1.length else k + 3
  let y : ℕ → Vilenkin.Group m := fun k ↦
    if h : ∃ i : Idx, enc i = k then canonCylEmbed (Classical.choose h).2.1 else 0
  let fEnc : ℕ → ℝ≥0∞ := fun k ↦
    if h : ∃ i : Idx, enc i = k then
      Vilenkin.haarMeasure m hm
        (Vilenkin.cylinder m (Classical.choose h).2.1.1.length
          (canonCylEmbed (Classical.choose h).2.1))
    else 0
  have hbound : ∀ k : ℕ,
      Vilenkin.haarMeasure m hm (Vilenkin.cylinder m (r k) (y k)) ≤
        fEnc k + (2⁻¹ : ℝ≥0∞) ^ (k + 3) := by
    intro k
    dsimp only [r, y, fEnc]
    split_ifs with h
    · exact le_self_add
    · rw [zero_add, Vilenkin.haarMeasure_cylinder hm (k + 3) 0, ← ENNReal.inv_pow]
      exact ENNReal.inv_le_inv.2 (by exact_mod_cast Vilenkin.two_pow_le_radix hm (k + 3))
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h4 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
  have htsum_geom : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 3)) = (4⁻¹ : ℝ≥0∞) := by
    have hmul : (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 3)) =
        fun k ↦ (2⁻¹ : ℝ≥0∞) ^ 3 * (2⁻¹ : ℝ≥0∞) ^ k := funext fun k ↦ by
      rw [← pow_add, add_comm]
    rw [hmul, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h2, h4, h1,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_sub _ (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    norm_num
  have hsupp : Function.support fEnc ⊆ Set.range enc := by
    intro k hk
    by_contra hnot
    have hnot' : ¬ ∃ i : Idx, enc i = k := fun ⟨i, hi⟩ ↦ hnot ⟨i, hi⟩
    exact hk (dite_eq_right hnot')
  have htsum_idx : (∑' k : ℕ, fEnc k) =
      ∑' i : Idx, Vilenkin.haarMeasure m hm
        (Vilenkin.cylinder m i.2.1.1.length (canonCylEmbed i.2.1)) := by
    rw [← henc.tsum_eq hsupp]
    refine tsum_congr fun i ↦ ?_
    have hex : ∃ i' : Idx, enc i' = enc i := ⟨i, rfl⟩
    dsimp only [fEnc]
    rw [dite_eq_left hex, henc (Classical.choose_spec hex)]
  have hU_sum : ∀ j : ℕ,
      (∑' p : {p : CanonCylIdx m // IsMinimalCyl (U j) p},
        Vilenkin.haarMeasure m hm
          (Vilenkin.cylinder m p.1.1.length (canonCylEmbed p.1))) ≤
        (2⁻¹ : ℝ≥0∞) ^ (j + 3) := by
    intro j
    rw [← measure_iUnion (minimalCyl_pairwise_disjoint (m := m) (U := U j))
      fun p ↦ Vilenkin.measurableSet_cylinder m p.1.1.length (canonCylEmbed p.1)]
    exact (measure_mono (Set.iUnion_subset fun p ↦ p.2.1)).trans (hU_meas j).le
  have hhalf_lt : (4⁻¹ : ℝ≥0∞) + 4⁻¹ < 1 := by
    rw [h4, h1, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  refine ⟨r, y, ?_, fun x hx ↦ ?_⟩
  · calc (∑' k : ℕ, Vilenkin.haarMeasure m hm (Vilenkin.cylinder m (r k) (y k)))
        ≤ ∑' k : ℕ, (fEnc k + (2⁻¹ : ℝ≥0∞) ^ (k + 3)) := tsum_le_tsum hbound
      _ = (∑' k : ℕ, fEnc k) + ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 3) := tsum_add
      _ ≤ (4⁻¹ : ℝ≥0∞) + 4⁻¹ := by
          refine add_le_add ?_ htsum_geom.le
          rw [htsum_idx, tsum_sigma']
          exact (tsum_le_tsum hU_sum).trans htsum_geom.le
      _ < 1 := hhalf_lt
  · rw [Set.infinite_iff_exists_gt]
    intro K
    choose p hp_mem using fun j : ℕ ↦
      mem_minimalCyl_of_mem_isOpen hm (hUo j) (hEU j hx)
    let φ : ℕ → ℕ := fun j ↦ enc ⟨j, p j⟩
    have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ congrArg Sigma.fst (henc h)
    have hcard : (Finset.range (K + 1)).card < ((Finset.range (K + 2)).image φ).card := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_range, Finset.card_range]
      omega
    obtain ⟨k, hk_im, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    rw [Finset.mem_image] at hk_im
    obtain ⟨j, _, rfl⟩ := hk_im
    rw [Finset.mem_range, not_lt] at hk_not
    have hex : ∃ i : Idx, enc i = φ j := ⟨⟨j, p j⟩, rfl⟩
    have hchoose : Classical.choose hex = ⟨j, p j⟩ := henc (Classical.choose_spec hex)
    have hcyl := congrArg
      (fun a : Idx ↦ Vilenkin.cylinder m a.2.1.1.length (canonCylEmbed a.2.1)) hchoose
    have hmem_k : x ∈ Vilenkin.cylinder m (r (φ j)) (y (φ j)) := by
      simp only [r, y, dite_eq_left hex]
      rw [hcyl]
      exact hp_mem j
    exact ⟨φ j, hmem_k, by omega⟩

/-! ### Section 2: Canonical Cover Selections, Cutoff Indices, and Block Sets -/

/-- Canonical covering radii `(r_k)_{k ∈ ℕ}` for a `Vilenkin.haarMeasure m hm`-null set `E`. -/
noncomputable def coverRadius {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) : ℕ → ℕ :=
  Classical.choose (exists_cylinder_cover_of_measure_zero hm hE)

/-- Canonical covering cylinder centers `(y_k)_{k ∈ ℕ}` for a null set `E`. -/
noncomputable def coverCenter {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    ℕ → Vilenkin.Group m :=
  Classical.choose (Classical.choose_spec (exists_cylinder_cover_of_measure_zero hm hE))

/-- Total Haar measure of the canonical cylinder cover is strictly less than `1`. -/
theorem tsum_haarMeasure_coverCylinder_lt_one {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    (∑' k : ℕ, Vilenkin.haarMeasure m hm
      (Vilenkin.cylinder m (coverRadius hm hE k) (coverCenter hm hE k))) < 1 :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_cylinder_cover_of_measure_zero hm hE))).1

/-- Every point `x ∈ E` lies in infinitely many cylinders of the canonical cover. -/
theorem mem_coverCylinder_infinite {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0)
    {x : Vilenkin.Group m} (hx : x ∈ E) :
    Set.Infinite
      {k : ℕ | x ∈ Vilenkin.cylinder m (coverRadius hm hE k) (coverCenter hm hE k)} :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_cylinder_cover_of_measure_zero hm hE))).2 x hx

private lemma exists_tail_lt_inv_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (s : ℕ) :
    ∃ N : ℕ, (∑' k : ℕ, Vilenkin.haarMeasure m hm
      (Vilenkin.cylinder m (coverRadius hm hE (k + N)) (coverCenter hm hE (k + N)))) <
        (Vilenkin.radix m s : ℝ≥0∞)⁻¹ := by
  have hne : (∑' k : ℕ, Vilenkin.haarMeasure m hm
      (Vilenkin.cylinder m (coverRadius hm hE k) (coverCenter hm hE k))) ≠ ⊤ :=
    (tsum_haarMeasure_coverCylinder_lt_one hm hE).trans_le le_top |>.ne
  have htend := ENNReal.tendsto_sum_nat_add (fun k ↦ Vilenkin.haarMeasure m hm
    (Vilenkin.cylinder m (coverRadius hm hE k) (coverCenter hm hE k))) hne
  have hpos : (0 : ℝ≥0∞) < (Vilenkin.radix m s : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hpos))
  exact ⟨N, hN N le_rfl⟩

private noncomputable def tailThreshold {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (s : ℕ) : ℕ :=
  Classical.choose (exists_tail_lt_inv_radix hm hE s)

private lemma tailThreshold_spec {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (s : ℕ) :
    (∑' k : ℕ, Vilenkin.haarMeasure m hm
      (Vilenkin.cylinder m (coverRadius hm hE (k + tailThreshold hm hE s))
        (coverCenter hm hE (k + tailThreshold hm hE s)))) <
      (Vilenkin.radix m s : ℝ≥0∞)⁻¹ :=
  Classical.choose_spec (exists_tail_lt_inv_radix hm hE s)

/-- Strictly increasing cutoff indices `(n_j)_{j ∈ ℕ}` with `n_0 = 0` such that the tail of the
null-set cylinder cover from `n_j` onward has measure `< M_j⁻¹`. -/
noncomputable def cutoffIdx {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) : ℕ → ℕ
  | 0 => 0
  | j + 1 => max (cutoffIdx hm hE j + 1) (tailThreshold hm hE (j + 1))

/-- Base value `cutoffIdx hm hE 0 = 0`. -/
@[simp, grind =]
theorem cutoffIdx_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    cutoffIdx hm hE 0 = 0 := by
  rw [cutoffIdx]

private lemma cutoffIdx_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    cutoffIdx hm hE (j + 1) = max (cutoffIdx hm hE j + 1) (tailThreshold hm hE (j + 1)) := by
  rw [cutoffIdx]

/-- `cutoffIdx hm hE` is strictly increasing. -/
theorem strictMono_cutoffIdx {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    StrictMono (cutoffIdx hm hE) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [cutoffIdx_succ]
    exact (Nat.lt_succ_self (cutoffIdx hm hE j)).trans_le (le_max_left _ _)

private lemma tsum_cover_cutoffIdx_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    (∑' k : ℕ, Vilenkin.haarMeasure m hm
      (Vilenkin.cylinder m (coverRadius hm hE (k + cutoffIdx hm hE j))
        (coverCenter hm hE (k + cutoffIdx hm hE j)))) <
      (Vilenkin.radix m j : ℝ≥0∞)⁻¹ := by
  cases j with
  | zero =>
    simpa [cutoffIdx_zero, Vilenkin.radix_zero] using tsum_haarMeasure_coverCylinder_lt_one hm hE
  | succ j =>
    have hle : tailThreshold hm hE (j + 1) ≤ cutoffIdx hm hE (j + 1) := by
      rw [cutoffIdx_succ]
      exact le_max_right _ _
    let d := cutoffIdx hm hE (j + 1) - tailThreshold hm hE (j + 1)
    have hshift : ∀ k : ℕ, k + cutoffIdx hm hE (j + 1) =
        (k + d) + tailThreshold hm hE (j + 1) := by
      intro k
      dsimp only [d]
      omega
    have hinj : Function.Injective (fun k : ℕ ↦ k + d) := add_left_injective d
    have hcomp := tsum_comp_le_tsum_of_injective hinj
      (fun t ↦ Vilenkin.haarMeasure m hm
        (Vilenkin.cylinder m (coverRadius hm hE (t + tailThreshold hm hE (j + 1)))
          (coverCenter hm hE (t + tailThreshold hm hE (j + 1)))))
    have heq : (∑' k : ℕ, Vilenkin.haarMeasure m hm
        (Vilenkin.cylinder m (coverRadius hm hE (k + cutoffIdx hm hE (j + 1)))
          (coverCenter hm hE (k + cutoffIdx hm hE (j + 1))))) ≤
        ∑' k : ℕ, Vilenkin.haarMeasure m hm
          (Vilenkin.cylinder m (coverRadius hm hE (k + tailThreshold hm hE (j + 1)))
            (coverCenter hm hE (k + tailThreshold hm hE (j + 1)))) := by
      simpa only [hshift] using hcomp
    exact heq.trans_lt (tailThreshold_spec hm hE (j + 1))

/-- The `j`-th finite union of covering cylinders `A_j = ⋃ k ∈ [n_j, n_{j+1}), I_{r_k}(y_k)`. -/
noncomputable def blockSet {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    Set (Vilenkin.Group m) :=
  ⋃ k ∈ Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)),
    Vilenkin.cylinder m (coverRadius hm hE k) (coverCenter hm hE k)

/-- Definitional formula for `blockSet`. -/
theorem blockSet_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    blockSet hm hE j =
      ⋃ k ∈ Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)),
        Vilenkin.cylinder m (coverRadius hm hE k) (coverCenter hm hE k) := by
  rw [blockSet]

/-- Every `blockSet hm hE j` is measurable. -/
@[measurability]
theorem measurableSet_blockSet {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    MeasurableSet (blockSet hm hE j) := by
  rw [blockSet_def]
  exact Finset.measurableSet_biUnion _ fun k _ ↦ Vilenkin.measurableSet_cylinder m _ _

/-- Measure bound `μ(A_j) ≤ M_j⁻¹` in `ℝ≥0∞`. -/
theorem haarMeasure_blockSet_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    Vilenkin.haarMeasure m hm (blockSet hm hE j) ≤ (Vilenkin.radix m j : ℝ≥0∞)⁻¹ := by
  rw [blockSet_def]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hle : cutoffIdx hm hE j ≤ cutoffIdx hm hE (j + 1) :=
    (strictMono_cutoffIdx hm hE (Nat.lt_succ_self j)).le
  let d := cutoffIdx hm hE (j + 1) - cutoffIdx hm hE j
  have hsum_eq :
      (∑ k ∈ Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)),
        Vilenkin.haarMeasure m hm
          (Vilenkin.cylinder m (coverRadius hm hE k) (coverCenter hm hE k))) =
      ∑ t ∈ Finset.range d,
        Vilenkin.haarMeasure m hm
          (Vilenkin.cylinder m (coverRadius hm hE (t + cutoffIdx hm hE j))
            (coverCenter hm hE (t + cutoffIdx hm hE j))) := by
    refine Finset.sum_bij (fun k _ ↦ k - cutoffIdx hm hE j) (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun t ht ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · refine ⟨t + cutoffIdx hm hE j, Finset.mem_Ico.2 ?_, by omega⟩
      rw [Finset.mem_range] at ht; omega
    · rw [Finset.mem_Ico] at hk
      rw [Nat.sub_add_cancel hk.1]
  rw [hsum_eq]
  exact (sum_le_tsum (Finset.range d)).trans (tsum_cover_cutoffIdx_lt hm hE j).le

/-- Real-valued measure bound `μ(A_j).toReal ≤ (M_j : ℝ)⁻¹`. -/
theorem toReal_haarMeasure_blockSet_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    (Vilenkin.haarMeasure m hm (blockSet hm hE j)).toReal ≤ (Vilenkin.radix m j : ℝ)⁻¹ := by
  have hm_pos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by decide) (hm k)
  have h := ENNReal.toReal_mono
    (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Vilenkin.radix_ne_zero hm_pos j)))
    (haarMeasure_blockSet_le hm hE j)
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast] using h

/-- Every point `x ∈ E` belongs to `blockSet hm hE j` for infinitely many `j : ℕ`. -/
theorem mem_blockSet_infinite {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0)
    {x : Vilenkin.Group m} (hx : x ∈ E) :
    Set.Infinite {j : ℕ | x ∈ blockSet hm hE j} := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro J
  obtain ⟨k, hk_mem, hk_gt⟩ :=
    (mem_coverCylinder_infinite hm hE hx).exists_gt (cutoffIdx hm hE (J + 1))
  have hex : ∃ s : ℕ, k < cutoffIdx hm hE s :=
    ⟨k + 1, (Nat.lt_succ_self k).trans_le ((strictMono_cutoffIdx hm hE).id_le (k + 1))⟩
  let s := Nat.find hex
  have hs_lt : k < cutoffIdx hm hE s := Nat.find_spec hex
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs_eq : s = 0 := Nat.eq_zero_of_not_pos hs0
    rw [hs_eq, cutoffIdx_zero] at hs_lt
    exact Nat.not_lt_zero k hs_lt
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
  have hj_le_k : cutoffIdx hm hE j ≤ k := by
    by_contra hlt
    exact Nat.find_min hex (by omega) (not_le.1 hlt)
  have hJ1_lt_s : J + 1 < s := by
    by_contra hsJ
    have hs_le : cutoffIdx hm hE s ≤ cutoffIdx hm hE (J + 1) :=
      (strictMono_cutoffIdx hm hE).monotone (not_lt.1 hsJ)
    exact (hs_lt.trans (hs_le.trans_lt hk_gt)).false
  have hJ_lt_j : J < j := by omega
  have hk_lt_j1 : k < cutoffIdx hm hE (j + 1) := by
    rw [show j + 1 = s from hj.symm]
    exact hs_lt
  refine ⟨j, ?_, hJ_lt_j⟩
  rw [Set.mem_ofPred_eq, blockSet_def]
  exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_Ico.2 ⟨hj_le_k, hk_lt_j1⟩, hk_mem⟩

end Papers.arxiv_2311_13780
