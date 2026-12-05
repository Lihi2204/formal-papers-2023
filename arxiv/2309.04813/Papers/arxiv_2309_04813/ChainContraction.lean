module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Dmitrii Zakharov, "A Sharp Ramsey Theorem for Ordered Hypergraph Matchings",
arXiv:2309.04813, https://arxiv.org/abs/2309.04813 (Advances in Combinatorics 2025:6,
DOI: 10.19086/aic.2025.6). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2309_04813.Defs
public import Papers.arxiv_2309_04813.Patterns

/-!
# Composition Contraction along Maximal Chains

Combinatorial contraction infrastructure for the inductive proof of Theorem 4.1 in
Lisa Sauermann and Dmitrii Zakharov, *A Sharp Ramsey Theorem for Ordered Hypergraph Matchings*
(`arXiv:2309.04813`, `journal_version.tex`, Section 4, lines
577–588):

1. **Boundary contraction (`shrinkBoundary`)**: the monotone collapse
   `Fin (r' + 2) → Fin (r' + 1)` identifying positions `j` and `j + 1`.
2. **Contraction index (`contractIndex`)**: along any maximal chain
   `ch : CompMaximalChain (r' + 1) hr`, the penultimate partition `ch.seq ⟨r' - 1, _⟩` has
   length `r'`, so there is a unique boundary `⟨j.1 + 1, _⟩ ∉ (ch.seq ⟨r' - 1, _⟩).boundaries`,
   which is absent from every earlier term `ch.seq ⟨k, _⟩` (`k ≤ r' - 1`).
3. **Contracting ordered partitions and chains (`contractComp`, `contractChain`)**: contracting
   coordinate `j` turns every `c : Composition (r' + 1)` with `⟨j.1 + 1, _⟩ ∉ c.boundaries` into
   `contractComp j c hb : Composition r'`, preserving length, strict refinement, and block sizes
   away from the contracted part, and truncates `ch` to `contractChain hr' ch`.

## Main declarations

- `shrinkBoundary`, `shrinkBoundary_def`, `shrinkBoundary_zero`, `shrinkBoundary_last`,
  `shrinkBoundary_le`, `shrinkBoundary_gt`, `shrinkBoundary_strictMonoOn`, `shrinkBoundary_inj`.
- `contractIndex`, `contractIndex_notMem_penultimate`, `contractIndex_notMem_boundaries`.
- `contractComp`, `contractComp_boundaries`, `contractComp_length`, `contractComp_single`,
  `contractComp_refines`, `contractComp_sizeUpTo`, `contractComp_blocksFun`,
  `contractChain`, `contractChain_seq_eq`.

## Source correspondence

All references are to `journal_version.tex`:
- Section 4 (Proof of Theorem 4.1, lines 577–580): `shrinkBoundary`, `contractIndex`,
  `contractComp`, `contractChain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04813

open Finset

/-! ### Boundary contraction along maximal chains -/

section ContractComp

/-- Boundary-shrinking projection `Fin (r' + 2) → Fin (r' + 1)` collapsing `j` and `j + 1`. -/
def shrinkBoundary {r' : ℕ} (j : Fin r') (b : Fin (r' + 2)) : Fin (r' + 1) :=
  if h : b.1 ≤ j.1 then ⟨b.1, by omega⟩ else ⟨b.1 - 1, by omega⟩

/-- Definitional characterization of `shrinkBoundary`. -/
theorem shrinkBoundary_def {r' : ℕ} (j : Fin r') (b : Fin (r' + 2)) :
    shrinkBoundary j b = if h : b.1 ≤ j.1 then ⟨b.1, by omega⟩ else ⟨b.1 - 1, by omega⟩ := rfl

@[simp, grind =] lemma shrinkBoundary_zero {r' : ℕ} (j : Fin r') :
    shrinkBoundary j 0 = 0 := by
  simp [shrinkBoundary]

@[simp, grind =] lemma shrinkBoundary_last {r' : ℕ} (j : Fin r') :
    shrinkBoundary j (Fin.last (r' + 1)) = Fin.last r' := by
  simp only [shrinkBoundary, Fin.val_last]
  rw [dite_eq_right (by omega)]
  exact Fin.ext (by simp)

theorem shrinkBoundary_le {r' : ℕ} (j : Fin r') {b : Fin (r' + 2)} (hb : b.1 ≤ j.1) :
    (shrinkBoundary j b : ℕ) = b.1 := by
  simp [shrinkBoundary, hb]

theorem shrinkBoundary_gt {r' : ℕ} (j : Fin r') {b : Fin (r' + 2)} (hb : j.1 + 1 < b.1) :
    (shrinkBoundary j b : ℕ) = b.1 - 1 := by
  have hnot : ¬ b.1 ≤ j.1 := by omega
  simp [shrinkBoundary, hnot]

/-- `shrinkBoundary j` is strictly increasing on `Fin (r' + 2) \ {⟨j.1 + 1, _⟩}`. -/
theorem shrinkBoundary_strictMonoOn {r' : ℕ} (j : Fin r') {a b : Fin (r' + 2)}
    (ha : a.1 ≠ j.1 + 1) (hb : b.1 ≠ j.1 + 1) (hab : a < b) :
    shrinkBoundary j a < shrinkBoundary j b := by
  change (shrinkBoundary j a : ℕ) < (shrinkBoundary j b : ℕ)
  by_cases ha1 : a.1 ≤ j.1 <;> by_cases hb1 : b.1 ≤ j.1
  · rw [shrinkBoundary_le j ha1, shrinkBoundary_le j hb1]; exact hab
  · have hb2 : j.1 + 1 < b.1 := by omega
    rw [shrinkBoundary_le j ha1, shrinkBoundary_gt j hb2]; omega
  · exfalso; change a.1 < b.1 at hab; omega
  · have ha2 : j.1 + 1 < a.1 := by omega
    have hb2 : j.1 + 1 < b.1 := by omega
    rw [shrinkBoundary_gt j ha2, shrinkBoundary_gt j hb2]; omega

/-- `shrinkBoundary j` is injective away from `⟨j.1 + 1, _⟩`. -/
theorem shrinkBoundary_inj {r' : ℕ} (j : Fin r') {a b : Fin (r' + 2)}
    (ha : a.1 ≠ j.1 + 1) (hb : b.1 ≠ j.1 + 1)
    (heq : shrinkBoundary j a = shrinkBoundary j b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact ((shrinkBoundary_strictMonoOn j ha hb hlt).ne heq).elim
  · rfl
  · exact ((shrinkBoundary_strictMonoOn j hb ha hgt).ne heq.symm).elim

/-- The unique interior boundary missing from the penultimate composition of `ch`
(when `0 < r'`), representing the unique size-2 block `{j, j + 1}`. -/
noncomputable def contractIndex {r' : ℕ} (hr' : 0 < r')
    {hr : 0 < r' + 1} (ch : CompMaximalChain (r' + 1) hr) : Fin r' := by
  classical
  let iPen : Fin (r' + 1 - (Composition.single (r' + 1) hr).length) :=
    ⟨r' - 1, by rw [Composition.single_length]; omega⟩
  have hcov := ch.step_covers iPen
  have hev := (compCovers_iff_exists_insertBoundary _ _).mp hcov
  let b : Fin (r' + 2) := hev.choose
  have hb_not : b ∉ (ch.seq iPen.castSucc).boundaries := hev.choose_spec.1
  have hb0 : b.1 ≠ 0 := fun h ↦ by
    have hb_eq : b = 0 := Fin.ext h
    exact hb_not (hb_eq ▸ (ch.seq iPen.castSucc).toCompositionAsSet.zero_mem)
  have hblast : b.1 ≠ r' + 1 := fun h ↦ by
    have hb_eq : b = Fin.last (r' + 1) := Fin.ext h
    exact hb_not (hb_eq ▸ (ch.seq iPen.castSucc).toCompositionAsSet.getLast_mem)
  exact ⟨b.1 - 1, by omega⟩

/-- The boundary `⟨(contractIndex hr' ch).1 + 1, _⟩` is absent from the penultimate entry
of `ch`. -/
theorem contractIndex_notMem_penultimate {r' : ℕ} (hr' : 0 < r')
    {hr : 0 < r' + 1} (ch : CompMaximalChain (r' + 1) hr) :
    (⟨(contractIndex hr' ch).1 + 1, by omega⟩ : Fin (r' + 2)) ∉
      (ch.seq ⟨r' - 1, by rw [Composition.single_length]; omega⟩).boundaries := by
  classical
  dsimp only [contractIndex]
  set iPen : Fin (r' + 1 - (Composition.single (r' + 1) hr).length) :=
    ⟨r' - 1, by rw [Composition.single_length]; omega⟩
  have hspec := ((compCovers_iff_exists_insertBoundary _ _).mp (ch.step_covers iPen)).choose_spec
  set b := ((compCovers_iff_exists_insertBoundary _ _).mp (ch.step_covers iPen)).choose
  have hb0 : b.1 ≠ 0 := fun h ↦
    hspec.1 ((Fin.ext h : b = 0) ▸ (ch.seq iPen.castSucc).toCompositionAsSet.zero_mem)
  have hb_eq : (⟨b.1 - 1 + 1, by omega⟩ : Fin (r' + 2)) = b := Fin.ext (by dsimp only; omega)
  have hi_eq : (⟨r' - 1, by rw [Composition.single_length]; omega⟩ :
      Fin (r' + 1 - (Composition.single (r' + 1) hr).length + 1)) = iPen.castSucc :=
    Fin.ext rfl
  rw [hb_eq, hi_eq]
  exact hspec.1

/-- For every `k ≤ r' - 1` along `ch`, the boundary `⟨(contractIndex hr' ch).1 + 1, _⟩` is absent
from `(ch.seq ⟨k, _⟩).boundaries`. -/
theorem contractIndex_notMem_boundaries {r' : ℕ} (hr' : 0 < r')
    {hr : 0 < r' + 1} (ch : CompMaximalChain (r' + 1) hr)
    (k : ℕ) (hk : k ≤ r' - 1) (hk_lt : k < r' + 1 - (Composition.single (r' + 1) hr).length + 1) :
    (⟨(contractIndex hr' ch).1 + 1, by omega⟩ : Fin (r' + 2)) ∉
      (ch.seq ⟨k, hk_lt⟩).boundaries := by
  have hsub : ∀ m : ℕ, m ≤ r' - 1 →
      ∀ hm : m < r' + 1 - (Composition.single (r' + 1) hr).length + 1,
        (ch.seq ⟨m, hm⟩).boundaries ⊆
          (ch.seq ⟨r' - 1, by rw [Composition.single_length]; omega⟩).boundaries := by
    intro m hm hm_lt
    have hdiff : ∀ d : ℕ, ∀ a : ℕ, a + d = r' - 1 →
        ∀ ha : a < r' + 1 - (Composition.single (r' + 1) hr).length + 1,
          (ch.seq ⟨a, ha⟩).boundaries ⊆
            (ch.seq ⟨r' - 1, by rw [Composition.single_length]; omega⟩).boundaries := by
      intro d
      induction d with
      | zero =>
        intro a ha ha_lt
        have heq : a = r' - 1 := by omega
        subst heq
        exact Finset.Subset.refl _
      | succ d ih =>
        intro a ha ha_lt
        have ha1_lt : a < r' + 1 - (Composition.single (r' + 1) hr).length := by
          rw [Composition.single_length]; omega
        have href := ch.step_refines ⟨a, ha1_lt⟩
        have hstep := href.subset
        have hcast : (⟨a, ha1_lt⟩ :
            Fin (r' + 1 - (Composition.single (r' + 1) hr).length)).castSucc = ⟨a, ha_lt⟩ :=
          Fin.ext rfl
        have hsucc : (⟨a, ha1_lt⟩ :
            Fin (r' + 1 - (Composition.single (r' + 1) hr).length)).succ =
            ⟨a + 1, by rw [Composition.single_length] at ha1_lt ⊢; omega⟩ :=
          Fin.ext rfl
        rw [hcast, hsucc] at hstep
        exact hstep.trans (ih (a + 1) (by omega) _)
    exact hdiff ((r' - 1) - m) m (by omega) hm_lt
  intro hmem
  exact contractIndex_notMem_penultimate hr' ch (hsub k hk hk_lt hmem)

/-- Contract a composition `c : Composition (r' + 1)` with `⟨j.1 + 1, _⟩ ∉ c.boundaries` to a
composition `contractComp j c hb : Composition r'`. -/
def contractComp {r' : ℕ} (j : Fin r') (c : Composition (r' + 1))
    (_hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c.boundaries) : Composition r' :=
  (CompositionAsSet.mk (c.boundaries.image (shrinkBoundary j))
    (Finset.mem_image.mpr ⟨0, c.toCompositionAsSet.zero_mem, shrinkBoundary_zero j⟩)
    (Finset.mem_image.mpr
      ⟨Fin.last (r' + 1), c.toCompositionAsSet.getLast_mem, shrinkBoundary_last j⟩)).toComposition

@[simp, grind =] lemma contractComp_boundaries {r' : ℕ} (j : Fin r') (c : Composition (r' + 1))
    (hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c.boundaries) :
    (contractComp j c hb).boundaries = c.boundaries.image (shrinkBoundary j) :=
  CompositionAsSet.toComposition_boundaries _

/-- Contracting a composition `c` with `⟨j.1 + 1, _⟩ ∉ c.boundaries` preserves its length. -/
theorem contractComp_length {r' : ℕ} (j : Fin r') (c : Composition (r' + 1))
    (hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c.boundaries) :
    (contractComp j c hb).length = c.length := by
  have hinj : Set.InjOn (shrinkBoundary j) (c.boundaries : Set (Fin (r' + 2))) := by
    intro a ha b hb_mem heq
    have ha' : a.1 ≠ j.1 + 1 := fun h ↦ hb ((Fin.ext h : a = ⟨j.1 + 1, by omega⟩) ▸ ha)
    have hb' : b.1 ≠ j.1 + 1 := fun h ↦ hb ((Fin.ext h : b = ⟨j.1 + 1, by omega⟩) ▸ hb_mem)
    exact shrinkBoundary_inj j ha' hb' heq
  have hcard : (contractComp j c hb).boundaries.card = c.boundaries.card := by
    rw [contractComp_boundaries, Finset.card_image_of_injOn hinj]
  rw [Composition.card_boundaries_eq_succ_length,
    Composition.card_boundaries_eq_succ_length] at hcard
  omega

/-- Contracting the single-part composition `Composition.single (r' + 1) hr` yields
`Composition.single r' hr'`. -/
theorem contractComp_single {r' : ℕ} (hr' : 0 < r') {hr : 0 < r' + 1} (j : Fin r')
    (hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ (Composition.single (r' + 1) hr).boundaries) :
    contractComp j (Composition.single (r' + 1) hr) hb = Composition.single r' hr' := by
  have hlen : (contractComp j (Composition.single (r' + 1) hr) hb).length = 1 := by
    rw [contractComp_length, Composition.single_length]
  rw [Composition.eq_single_iff_length]
  exact hlen

/-- Contraction preserves strict refinement `CompRefines`. -/
theorem contractComp_refines {r' : ℕ} (j : Fin r') {c₁ c₂ : Composition (r' + 1)}
    (hb₁ : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c₁.boundaries)
    (hb₂ : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c₂.boundaries)
    (href : CompRefines c₁ c₂) :
    CompRefines (contractComp j c₁ hb₁) (contractComp j c₂ hb₂) := by
  rw [compRefines_iff, contractComp_boundaries, contractComp_boundaries]
  have hsub : c₁.boundaries.image (shrinkBoundary j) ⊆ c₂.boundaries.image (shrinkBoundary j) :=
    Finset.image_subset_image href.subset
  have hcard_lt : (c₁.boundaries.image (shrinkBoundary j)).card <
      (c₂.boundaries.image (shrinkBoundary j)).card := by
    have hinj1 : Set.InjOn (shrinkBoundary j) (c₁.boundaries : Set (Fin (r' + 2))) := by
      intro a ha b hb heq
      exact shrinkBoundary_inj j
        (fun h ↦ hb₁ ((Fin.ext h : a = ⟨j.1 + 1, by omega⟩) ▸ ha))
        (fun h ↦ hb₁ ((Fin.ext h : b = ⟨j.1 + 1, by omega⟩) ▸ hb)) heq
    have hinj2 : Set.InjOn (shrinkBoundary j) (c₂.boundaries : Set (Fin (r' + 2))) := by
      intro a ha b hb heq
      exact shrinkBoundary_inj j
        (fun h ↦ hb₂ ((Fin.ext h : a = ⟨j.1 + 1, by omega⟩) ▸ ha))
        (fun h ↦ hb₂ ((Fin.ext h : b = ⟨j.1 + 1, by omega⟩) ▸ hb)) heq
    rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
    exact Finset.card_lt_card href
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun h ↦ by rw [h] at hcard_lt; exact lt_irrefl _ hcard_lt⟩

/-- Partial sums (`sizeUpTo`) of `contractComp j c hb` agree with `c.sizeUpTo` before `j + 1` and
shift down by `1` strictly after `j + 1`. -/
theorem contractComp_sizeUpTo {r' : ℕ} (j : Fin r') (c : Composition (r' + 1))
    (hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c.boundaries)
    (k : ℕ) (hk : k ≤ c.length) :
    (contractComp j c hb).sizeUpTo k =
      if c.sizeUpTo k ≤ j.1 then c.sizeUpTo k else c.sizeUpTo k - 1 := by
  have hk_bd : k < c.length + 1 := by omega
  have hcard : (contractComp j c hb).length = c.length := contractComp_length j c hb
  let f₁ : Fin (c.length + 1) ↪o Fin (r' + 1) :=
    OrderEmbedding.ofStrictMono
      (fun m : Fin (c.length + 1) ↦ (contractComp j c hb).boundary ⟨m.1, by omega⟩)
      fun a b hab ↦ (contractComp j c hb).boundary.strictMono (Fin.mk_lt_mk.mpr hab)
  let f₂ : Fin (c.length + 1) → Fin (r' + 1) := fun m ↦ shrinkBoundary j (c.boundary m)
  have hf₂_mono : StrictMono f₂ := by
    intro a b hab
    refine shrinkBoundary_strictMonoOn j ?_ ?_ (c.boundary.strictMono hab)
    · intro h
      apply hb
      have hmem : c.boundary a ∈ c.boundaries := Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
      rwa [show (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) = c.boundary a from Fin.ext h.symm]
    · intro h
      apply hb
      have hmem : c.boundary b ∈ c.boundaries := Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
      rwa [show (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) = c.boundary b from Fin.ext h.symm]
  have himg1 : (Finset.univ.image f₁ : Finset (Fin (r' + 1))) =
      (contractComp j c hb).boundaries := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f₁, Composition.boundaries,
      Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨⟨m.1, by omega⟩, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨⟨m.1, by omega⟩, congrArg (contractComp j c hb).boundary (Fin.ext rfl)⟩
  have himg2 : (Finset.univ.image f₂ : Finset (Fin (r' + 1))) =
      (contractComp j c hb).boundaries := by
    rw [contractComp_boundaries]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f₂, Composition.boundaries,
      Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨c.boundary m, ⟨m, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨m, rfl⟩, rfl⟩; exact ⟨m, rfl⟩
  have hord : (f₁ : Fin (c.length + 1) → Fin (r' + 1)) = f₂ := by
    have hcard_b : (contractComp j c hb).boundaries.card = c.length + 1 := by
      rw [Composition.card_boundaries_eq_succ_length, hcard]
    let e₂ : Fin (c.length + 1) ↪o Fin (r' + 1) := OrderEmbedding.ofStrictMono f₂ hf₂_mono
    have hf1_eq := Finset.orderEmbOfFin_unique hcard_b (fun m ↦ by
      rw [← himg1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ m)) f₁.strictMono
    have hf2_eq := Finset.orderEmbOfFin_unique hcard_b (fun m ↦ by
      rw [← himg2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ m)) e₂.strictMono
    exact hf1_eq.trans hf2_eq.symm
  have hk_eq := congr_arg Fin.val (congr_fun hord ⟨k, hk_bd⟩)
  change (contractComp j c hb).sizeUpTo k = (shrinkBoundary j (c.boundary ⟨k, hk_bd⟩)).1 at hk_eq
  have hbd_val : (c.boundary ⟨k, hk_bd⟩ : ℕ) = c.sizeUpTo k := rfl
  rw [hk_eq]
  dsimp only [shrinkBoundary]
  by_cases hle : (c.boundary ⟨k, hk_bd⟩ : ℕ) ≤ j.1
  · have hle' : c.sizeUpTo k ≤ j.1 := hbd_val ▸ hle
    rw [dite_eq_left hle, ite_eq_left hle']
    exact hbd_val
  · have hle' : ¬ c.sizeUpTo k ≤ j.1 := fun h ↦ hle (hbd_val ▸ h)
    rw [dite_eq_right hle, ite_eq_right hle']
    change (c.boundary ⟨k, hk_bd⟩ : ℕ) - 1 = c.sizeUpTo k - 1
    rw [hbd_val]

/-- Block sizes of `contractComp j c hb`: if `c.sizeUpTo i.1 ≤ j.1 < c.sizeUpTo (i.1 + 1)`
(the unique block containing `j` and `j + 1`), block `i` loses `1`, while all other blocks keep
the exact same size. -/
theorem contractComp_blocksFun {r' : ℕ} (j : Fin r') (c : Composition (r' + 1))
    (hb : (⟨j.1 + 1, by omega⟩ : Fin (r' + 2)) ∉ c.boundaries)
    (i : Fin (contractComp j c hb).length) :
    let ic : Fin c.length := ⟨i.1, (contractComp_length j c hb) ▸ i.isLt⟩
    (contractComp j c hb).blocksFun i =
      if c.sizeUpTo ic.1 ≤ j.1 ∧ j.1 + 1 < c.sizeUpTo (ic.1 + 1) then
        c.blocksFun ic - 1
      else c.blocksFun ic := by
  intro ic
  have hlen : (contractComp j c hb).length = c.length := contractComp_length j c hb
  have hsu1 : (contractComp j c hb).sizeUpTo (i.1 + 1) =
      (contractComp j c hb).sizeUpTo i.1 + (contractComp j c hb).blocksFun i :=
    (contractComp j c hb).sizeUpTo_succ' i
  have hsu2 : c.sizeUpTo (ic.1 + 1) = c.sizeUpTo ic.1 + c.blocksFun ic := c.sizeUpTo_succ' ic
  have hsu2' : c.sizeUpTo (i.1 + 1) = c.sizeUpTo i.1 + c.blocksFun ic := hsu2
  have hc1 := contractComp_sizeUpTo j c hb i.1 (by omega)
  have hc2 := contractComp_sizeUpTo j c hb (i.1 + 1) (by omega)
  have hne1 : c.sizeUpTo i.1 ≠ j.1 + 1 := fun h ↦ by
    apply hb
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    exact ⟨⟨i.1, by omega⟩, Fin.ext h⟩
  have hne2 : c.sizeUpTo (i.1 + 1) ≠ j.1 + 1 := fun h ↦ by
    apply hb
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    exact ⟨⟨i.1 + 1, by omega⟩, Fin.ext h⟩
  have hmono : c.sizeUpTo i.1 < c.sizeUpTo (i.1 + 1) := by
    have := c.one_le_blocksFun ic; omega
  have hsu_ic : c.sizeUpTo ic.1 = c.sizeUpTo i.1 := rfl
  have hsu_ic1 : c.sizeUpTo (ic.1 + 1) = c.sizeUpTo (i.1 + 1) := rfl
  rw [hsu_ic, hsu_ic1]
  by_cases h1 : c.sizeUpTo i.1 ≤ j.1 <;> by_cases h2 : c.sizeUpTo (i.1 + 1) ≤ j.1
  · have hc1' : (contractComp j c hb).sizeUpTo i.1 = c.sizeUpTo i.1 := by
      rwa [ite_eq_left h1] at hc1
    have hc2' : (contractComp j c hb).sizeUpTo (i.1 + 1) = c.sizeUpTo (i.1 + 1) := by
      rwa [ite_eq_left h2] at hc2
    have hnot : ¬ (c.sizeUpTo i.1 ≤ j.1 ∧ j.1 + 1 < c.sizeUpTo (i.1 + 1)) := by omega
    rw [ite_eq_right hnot]
    omega
  · have hc1' : (contractComp j c hb).sizeUpTo i.1 = c.sizeUpTo i.1 := by
      rwa [ite_eq_left h1] at hc1
    have hc2' : (contractComp j c hb).sizeUpTo (i.1 + 1) = c.sizeUpTo (i.1 + 1) - 1 := by
      rwa [ite_eq_right h2] at hc2
    have hy : c.sizeUpTo i.1 ≤ j.1 ∧ j.1 + 1 < c.sizeUpTo (i.1 + 1) := by omega
    rw [ite_eq_left hy]
    omega
  · exfalso; omega
  · have hc1' : (contractComp j c hb).sizeUpTo i.1 = c.sizeUpTo i.1 - 1 := by
      rwa [ite_eq_right h1] at hc1
    have hc2' : (contractComp j c hb).sizeUpTo (i.1 + 1) = c.sizeUpTo (i.1 + 1) - 1 := by
      rwa [ite_eq_right h2] at hc2
    have hnot : ¬ (c.sizeUpTo i.1 ≤ j.1 ∧ j.1 + 1 < c.sizeUpTo (i.1 + 1)) := by omega
    rw [ite_eq_right hnot]
    omega

/-- Contract a maximal chain `ch : CompMaximalChain (r' + 1) hr` (`0 < r'`) to a maximal chain
`contractChain hr' ch : CompMaximalChain r' hr'` by dropping its last entry and applying
`contractComp (contractIndex hr' ch)`. -/
noncomputable def contractChain {r' : ℕ} (hr' : 0 < r') {hr : 0 < r' + 1}
    (ch : CompMaximalChain (r' + 1) hr) : CompMaximalChain r' hr' where
  seq k :=
    have hk_lt : k.1 < r' + 1 - (Composition.single (r' + 1) hr).length + 1 := by
      have h1 : (Composition.single r' hr').length = 1 := Composition.single_length hr'
      have h2 : (Composition.single (r' + 1) hr).length = 1 := Composition.single_length hr
      have hk : k.1 < r' - (Composition.single r' hr').length + 1 := k.isLt
      omega
    have hk_le : k.1 ≤ r' - 1 := by
      have h1 : (Composition.single r' hr').length = 1 := Composition.single_length hr'
      have hk : k.1 < r' - (Composition.single r' hr').length + 1 := k.isLt
      omega
    contractComp (contractIndex hr' ch) (ch.seq ⟨k.1, hk_lt⟩)
      (contractIndex_notMem_boundaries hr' ch k.1 hk_le hk_lt)
  head_eq := by
    have h0 : (⟨0, by rw [Composition.single_length hr]; omega⟩ :
        Fin (r' + 1 - (Composition.single (r' + 1) hr).length + 1)) =
        ⟨0, Nat.succ_pos _⟩ := Fin.ext rfl
    dsimp only
    have heq_comp : ch.seq ⟨0, by rw [Composition.single_length hr]; omega⟩ =
        Composition.single (r' + 1) hr := by rw [h0, ch.head_eq]
    rw [Composition.eq_single_iff_length, contractComp_length, heq_comp, Composition.single_length]
  step_refines i := by
    have h1 : (Composition.single r' hr').length = 1 := Composition.single_length hr'
    have h2 : (Composition.single (r' + 1) hr).length = 1 := Composition.single_length hr
    have hi : i.1 < r' - (Composition.single r' hr').length := i.isLt
    dsimp only
    refine contractComp_refines (contractIndex hr' ch) _ _ ?_
    have hk1_lt : i.1 < r' + 1 - (Composition.single (r' + 1) hr).length := by omega
    have hstep := ch.step_refines ⟨i.1, hk1_lt⟩
    have hcast : (⟨i.1, hk1_lt⟩ :
        Fin (r' + 1 - (Composition.single (r' + 1) hr).length)).castSucc =
        ⟨i.castSucc.1, by simp only [Fin.val_castSucc]; omega⟩ := Fin.ext rfl
    have hsucc : (⟨i.1, hk1_lt⟩ :
        Fin (r' + 1 - (Composition.single (r' + 1) hr).length)).succ =
        ⟨i.succ.1, by simp only [Fin.val_succ]; omega⟩ := Fin.ext rfl
    rwa [hcast, hsucc] at hstep

/-- Each term of `contractChain` contracts the corresponding term of `ch`. -/
theorem contractChain_seq_eq {r' : ℕ} (hr' : 0 < r') {hr : 0 < r' + 1}
    (ch : CompMaximalChain (r' + 1) hr)
    (k : Fin (r' - (Composition.single r' hr').length + 1))
    (hk_lt : k.1 < r' + 1 - (Composition.single (r' + 1) hr).length + 1)
    (hb : (⟨(contractIndex hr' ch).1 + 1, by omega⟩ : Fin (r' + 2)) ∉
      (ch.seq ⟨k.1, hk_lt⟩).boundaries) :
    (contractChain hr' ch).seq k =
      contractComp (contractIndex hr' ch) (ch.seq ⟨k.1, hk_lt⟩) hb :=
  rfl

end ContractComp

end Papers.arxiv_2309_04813
