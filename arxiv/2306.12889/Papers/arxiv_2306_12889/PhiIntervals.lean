module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, Jaroslav Šupina, "Conditional aggregation-based Choquet integral on discrete
   space", arXiv:2306.12889, https://arxiv.org/abs/2306.12889. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12889.Indices

/-!
# Optimal Measure-Level Intervals via `phiR` and `phiL`

This module develops the index bounds `phiR` and `phiL` for equal-measure level sets along a
nondecreasing measure enumeration, proves their monotonicity and interval-coalescing identities,
characterizes the maximal level intervals and unattained measure values of `gsf`, establishes
adjacent-step endpoint relations, and derives the resulting reduced step-function decompositions of
`gsf`.

## Main declarations

- `phiR`, `phiL`: greatest and least indices in `Fin κ` sharing the measure value `μ (F_ j).1`.
- `phiL_le`, `le_phiR`, `mu_eq_of_mem_Icc_phi`, `iUnion_halfOpen_phi_eq`, `monotone_phiL`,
  `monotone_phiR`, `phiR_eq_iff`, `phiL_eq_iff`, `phiR_lt_iff`, `phiL_lt_iff`: order and
  interval-coalescing properties of `phiR` and `phiL`.
- `gsf_eq_on_phi_interval`, `setOf_gsf_eq_mu_eq_halfOpen_phi`: exact equality between the
  `μ (F_ j).1`-level set of `gsf` on `[0, +∞)` and the `phiR`/`phiL` half-open interval.
- `not_mem_image_gsf_iff`: necessary and sufficient endpoint equality for `μ (F_ j).1` not to be
  achieved by `gsf` on `[0, +∞)`.
- `phi_strict_left_pred`, `phiR_eq_pred_of_mu_eq`, `phi_strict_right_succ`,
  `phiL_eq_succ_of_mu_eq`: adjacent-step endpoint identities.
- `gsf_eq_sum_phiR`, `gsf_eq_sum_phiL`, `gsf_eq_sum_invIdxMap_phiR`, `gsf_eq_sum_invIdxMap_phiL`:
  reduced step-function decompositions of `gsf`.

## Source correspondence

Formalizes the first half of Section 6 of `arXiv:2306.12889`:
`\eqref{phii}`, Proposition 6.1, Proposition 6.2,
Corollary 6.3, Lemma 6.4, and Proposition 6.5.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Measure-Level Index Bounds `phiR` and `phiL` -/

private lemma iUnion_halfOpen_Icc_eq {κ : ℕ} (g : Fin κ → ℝ) {a b : Fin κ} (hab : a ≤ b) :
    (⋃ l ∈ Finset.Icc a b, halfOpen (prefixMinLe g l.1) (prefixMinLt g l.1)) =
      halfOpen (prefixMinLe g b.1) (prefixMinLt g a.1) := by
  classical
  ext α
  simp only [mem_iUnion, Finset.mem_Icc, exists_prop, mem_halfOpen_iff]
  constructor
  · rintro ⟨l, ⟨hal, hlb⟩, hlo, hhi⟩
    exact ⟨(antitone_prefixMinLe g hlb).trans hlo,
      lt_of_lt_of_le hhi (antitone_prefixMinLt g hal)⟩
  · rintro ⟨hlo, hhi⟩
    let S : Finset (Fin κ) := Finset.univ.filter fun l : Fin κ ↦
      a ≤ l ∧ l ≤ b ∧ prefixMinLe g l.1 ≤ (α : WithTop ℝ)
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab, le_rfl, hlo⟩
    let l₀ := S.min' ⟨b, hbS⟩
    have hl₀_mem := Finset.mem_filter.mp (Finset.min'_mem S ⟨b, hbS⟩)
    refine ⟨l₀, ⟨hl₀_mem.2.1, hl₀_mem.2.2.1⟩, hl₀_mem.2.2.2, ?_⟩
    rcases eq_or_lt_of_le hl₀_mem.2.1 with heq | hal₀
    · rw [heq] at hhi; exact hhi
    · have hl₀_pos : 0 < l₀.1 := Nat.lt_of_le_of_lt (Nat.zero_le a.1) (Fin.lt_def.mp hal₀)
      let l' : Fin κ := ⟨l₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l₀.2⟩
      have hl'_lt : l' < l₀ := Fin.lt_def.mpr (by dsimp [l']; omega)
      have hal' : a ≤ l' := Fin.le_iff_val_le_val.mpr (by
        have hlt : a.1 < l₀.1 := Fin.lt_def.mp hal₀
        dsimp [l']; omega)
      have hl'b : l' ≤ b := hl'_lt.le.trans hl₀_mem.2.2.1
      have hnotS : l' ∉ S := fun h ↦ (Finset.min'_le S l' h).not_gt hl'_lt
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hnotS
      have hlt_prev : (α : WithTop ℝ) < prefixMinLe g l'.1 := hnotS hal' hl'b
      have hsucc : l'.1 + 1 = l₀.1 := Nat.sub_add_cancel hl₀_pos
      rwa [← hsucc, prefixMinLt_succ]

section PhiDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Greatest index `k : Fin κ` with `μ (F_ k).1 = μ (F_ j).1`. -/
noncomputable def phiR {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) : Fin κ :=
  (Finset.univ.filter fun k : Fin κ ↦ μ (F_ k).1 = μ (F_ j).1).max'
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩

/-- Definitional unfolding of `phiR`. -/
theorem phiR_def {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    phiR μ F_ j =
      (Finset.univ.filter fun k : Fin κ ↦ μ (F_ k).1 = μ (F_ j).1).max'
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩ := rfl

/-- Least index `k : Fin κ` with `μ (F_ k).1 = μ (F_ j).1`. -/
noncomputable def phiL {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) : Fin κ :=
  (Finset.univ.filter fun k : Fin κ ↦ μ (F_ k).1 = μ (F_ j).1).min'
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩

/-- Definitional unfolding of `phiL`. -/
theorem phiL_def {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    phiL μ F_ j =
      (Finset.univ.filter fun k : Fin κ ↦ μ (F_ k).1 = μ (F_ j).1).min'
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩ := rfl

/-- Measure value at `phiR μ F_ j` equals `μ (F_ j).1`. -/
theorem mu_phiR {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    μ (F_ (phiR μ F_ j)).1 = μ (F_ j).1 := by
  have hmem := Finset.max'_mem
    (Finset.univ.filter fun k : Fin κ ↦ μ (F_ k).1 = μ (F_ j).1)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Measure value at `phiL μ F_ j` equals `μ (F_ j).1`. -/
theorem mu_phiL {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    μ (F_ (phiL μ F_ j)).1 = μ (F_ j).1 := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun k : Fin κ ↦ μ (F_ k).1 = μ (F_ j).1)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Any index `k` with `μ (F_ k).1 = μ (F_ j).1` satisfies `k ≤ phiR μ F_ j`. -/
theorem le_phiR_of_mu_eq {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}} {j k : Fin κ}
    (hk : μ (F_ k).1 = μ (F_ j).1) : k ≤ phiR μ F_ j :=
  Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- Any index `k` with `μ (F_ k).1 = μ (F_ j).1` satisfies `phiL μ F_ j ≤ k`. -/
theorem phiL_le_of_mu_eq {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}} {j k : Fin κ}
    (hk : μ (F_ k).1 = μ (F_ j).1) : phiL μ F_ j ≤ k :=
  Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- Lower index bound `phiL μ F_ j ≤ j`. -/
theorem phiL_le {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    phiL μ F_ j ≤ j :=
  phiL_le_of_mu_eq rfl

/-- Upper index bound `j ≤ phiR μ F_ j`. -/
theorem le_phiR {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    j ≤ phiR μ F_ j :=
  le_phiR_of_mu_eq rfl

/-- Order comparison `phiL μ F_ j ≤ phiR μ F_ j`. -/
theorem phiL_le_phiR {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    phiL μ F_ j ≤ phiR μ F_ j :=
  (phiL_le μ F_ j).trans (le_phiR μ F_ j)

/-- Equal measures characterize equality under `phiR`. -/
theorem phiR_eq_iff {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {a b : Fin κ} :
    μ (F_ a).1 = μ (F_ b).1 ↔ phiR μ F_ a = phiR μ F_ b := by
  constructor
  · intro h
    refine le_antisymm ?_ ?_
    · exact le_phiR_of_mu_eq ((mu_phiR μ F_ a).trans h)
    · exact le_phiR_of_mu_eq ((mu_phiR μ F_ b).trans h.symm)
  · intro h
    rw [← mu_phiR μ F_ a, h, mu_phiR μ F_ b]

/-- Equal measures characterize equality under `phiL`. -/
theorem phiL_eq_iff {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {a b : Fin κ} :
    μ (F_ a).1 = μ (F_ b).1 ↔ phiL μ F_ a = phiL μ F_ b := by
  constructor
  · intro h
    refine le_antisymm ?_ ?_
    · exact phiL_le_of_mu_eq ((mu_phiL μ F_ b).trans h.symm)
    · exact phiL_le_of_mu_eq ((mu_phiL μ F_ a).trans h)
  · intro h
    rw [← mu_phiL μ F_ a, h, mu_phiL μ F_ b]

/-- Idempotence of `phiR`. -/
@[simp, grind =]
theorem phiR_phiR {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    phiR μ F_ (phiR μ F_ j) = phiR μ F_ j :=
  (phiR_eq_iff μ F_).mp (mu_phiR μ F_ j)

/-- Idempotence of `phiL`. -/
@[simp, grind =]
theorem phiL_phiL {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    phiL μ F_ (phiL μ F_ j) = phiL μ F_ j :=
  (phiL_eq_iff μ F_).mp (mu_phiL μ F_ j)

/-- Composition `phiR (phiL j) = phiR j`. -/
@[simp, grind =]
theorem phiR_phiL {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    phiR μ F_ (phiL μ F_ j) = phiR μ F_ j :=
  (phiR_eq_iff μ F_).mp (mu_phiL μ F_ j)

/-- Composition `phiL (phiR j) = phiL j`. -/
@[simp, grind =]
theorem phiL_phiR {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    phiL μ F_ (phiR μ F_ j) = phiL μ F_ j :=
  (phiL_eq_iff μ F_).mp (mu_phiR μ F_ j)

/-- At `0`, `phiL μ F_ 0 = 0`. -/
@[simp, grind =]
theorem phiL_zero {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ] (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    phiL μ F_ 0 = 0 :=
  le_antisymm (phiL_le μ F_ 0) (Fin.zero_le _)

/-- At the last index `κ - 1`, `phiR` fixes `κ - 1`. -/
@[simp, grind =]
theorem phiR_last {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ] (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    phiR μ F_ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ =
      ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ :=
  le_antisymm (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (phiR μ F_ _).2))
    (le_phiR μ F_ _)

/-- Coalescing adjacent intervals across `Finset.Icc (phiL μ F_ j) (phiR μ F_ j)`. -/
theorem iUnion_halfOpen_phi_eq {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (g : Fin κ → ℝ) (j : Fin κ) :
    (⋃ l ∈ Finset.Icc (phiL μ F_ j) (phiR μ F_ j),
        halfOpen (prefixMinLe g l.1) (prefixMinLt g l.1)) =
      halfOpen (prefixMinLe g (phiR μ F_ j).1) (prefixMinLt g (phiL μ F_ j).1) :=
  iUnion_halfOpen_Icc_eq g (phiL_le_phiR μ F_ j)

/-- Every index in `[phiL j, phiR j]` has the same measure as `F_ j`. -/
theorem mu_eq_of_mem_Icc_phi {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {j k : Fin κ}
    (hlo : phiL μ F_ j ≤ k) (hhi : k ≤ phiR μ F_ j) :
    μ (F_ k).1 = μ (F_ j).1 :=
  le_antisymm ((hF_ hhi).trans_eq (mu_phiR μ F_ j)) ((mu_phiL μ F_ j).symm.trans_le (hF_ hlo))

/-- Under a nondecreasing measure enumeration, `k ≤ phiR j` iff `μ (F_ k) ≤ μ (F_ j)`. -/
theorem le_phiR_iff {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {j k : Fin κ} :
    k ≤ phiR μ F_ j ↔ μ (F_ k).1 ≤ μ (F_ j).1 := by
  constructor
  · intro hk
    exact (hF_ hk).trans_eq (mu_phiR μ F_ j)
  · intro hle
    by_contra hlt
    rw [not_le] at hlt
    have hge : μ (F_ j).1 ≤ μ (F_ k).1 := (mu_phiR μ F_ j).symm.trans_le (hF_ hlt.le)
    exact hlt.not_ge (le_phiR_of_mu_eq (le_antisymm hle hge))

/-- Under a nondecreasing measure enumeration, `phiL j ≤ k` iff `μ (F_ j) ≤ μ (F_ k)`. -/
theorem phiL_le_iff {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {j k : Fin κ} :
    phiL μ F_ j ≤ k ↔ μ (F_ j).1 ≤ μ (F_ k).1 := by
  constructor
  · intro hk
    exact (mu_phiL μ F_ j).symm.trans_le (hF_ hk)
  · intro hle
    by_contra hlt
    rw [not_le] at hlt
    have hge : μ (F_ k).1 ≤ μ (F_ j).1 := (hF_ hlt.le).trans_eq (mu_phiL μ F_ j)
    exact hlt.not_ge (phiL_le_of_mu_eq (le_antisymm hge hle))

/-- `phiL` is monotone on a nondecreasing measure enumeration. -/
theorem monotone_phiL {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) : Monotone (phiL μ F_) := by
  intro a b hab
  exact (phiL_le_iff hF_).mpr ((hF_ hab).trans_eq (mu_phiL μ F_ b).symm)

/-- `phiR` is monotone on a nondecreasing measure enumeration. -/
theorem monotone_phiR {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) : Monotone (phiR μ F_) := by
  intro a b hab
  exact (le_phiR_iff hF_).mpr ((mu_phiR μ F_ a).trans_le (hF_ hab))

/-- Strict measure inequality characterizes strict inequality under `phiR`. -/
theorem phiR_lt_iff {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {a b : Fin κ} :
    μ (F_ a).1 < μ (F_ b).1 ↔ phiR μ F_ a < phiR μ F_ b := by
  constructor
  · intro hlt
    by_contra hle
    rw [not_lt] at hle
    have hge : μ (F_ b).1 ≤ μ (F_ a).1 :=
      (mu_phiR μ F_ b).symm.trans_le ((hF_ hle).trans_eq (mu_phiR μ F_ a))
    exact hlt.not_ge hge
  · intro hlt
    refine lt_of_le_of_ne ?_ ?_
    · exact (mu_phiR μ F_ a).symm.trans_le ((hF_ hlt.le).trans_eq (mu_phiR μ F_ b))
    · intro heq
      exact hlt.ne ((phiR_eq_iff μ F_).mp heq)

/-- Strict measure inequality characterizes strict inequality under `phiL`. -/
theorem phiL_lt_iff {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {a b : Fin κ} :
    μ (F_ a).1 < μ (F_ b).1 ↔ phiL μ F_ a < phiL μ F_ b := by
  constructor
  · intro hlt
    by_contra hle
    rw [not_lt] at hle
    have hge : μ (F_ b).1 ≤ μ (F_ a).1 :=
      (mu_phiL μ F_ b).symm.trans_le ((hF_ hle).trans_eq (mu_phiL μ F_ a))
    exact hlt.not_ge hge
  · intro hlt
    refine lt_of_le_of_ne ?_ ?_
    · exact (mu_phiL μ F_ a).symm.trans_le ((hF_ hlt.le).trans_eq (mu_phiL μ F_ b))
    · intro heq
      exact hlt.ne ((phiL_eq_iff μ F_).mp heq)

end PhiDefs

/-! ### Maximal Level Intervals and Attained Measure Values -/

section OptimalIntervals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma prefixMinLe_nonneg {ℰ : Finset (Finset ι)} {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (m : Fin κ) :
    (0 : WithTop ℝ) ≤ prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) m.1 := by
  obtain ⟨k, _, heq⟩ := exists_eq_prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) m
  rw [heq, ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact hA.apply_nonneg (mem_complCollection_iff.mp (F_ k).2) hx

private lemma exists_mem_halfOpen_prefixMin {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {α : ℝ} (hα : 0 ≤ α) :
    ∃ l : Fin κ, α ∈ halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) l.1)
      (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) l.1) := by
  let g := fun k : Fin κ ↦ A (F_ k).1ᶜ x
  let b : ℕ → WithTop ℝ := fun t ↦ prefixMinLt g t
  have hb0 : b 0 = ⊤ := prefixMinLt_zero g
  have hbm : b κ ≤ (α : WithTop ℝ) := by
    let ku := F_.symm ⟨Finset.univ, hℰ.complCollection.univ_mem⟩
    have hku_mem : (F_ ku).1ᶜ = ∅ := by simp [ku]
    have hle : b κ ≤ (A (F_ ku).1ᶜ x : WithTop ℝ) :=
      Finset.min_le (Finset.mem_image.mpr
        ⟨ku, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ku.2⟩, rfl⟩)
    rw [hku_mem, hA.apply_empty hx] at hle
    exact hle.trans (WithTop.coe_le_coe.mpr hα)
  obtain ⟨l, hl, _⟩ := existsUnique_mem_halfOpen_of_antitone (antitone_prefixMinLt g) hb0 hbm
  rw [prefixMinLt_succ] at hl
  exact ⟨l, hl⟩

/-- On the maximal level interval `[min_{k ≤ phiR j} A(x | F_kᶜ), min_{k < phiL j} A(x | F_kᶜ))`,
`gsf ℰ A μ x α` takes the value `μ (F_ j).1`. -/
theorem gsf_eq_on_phi_interval {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) (j : Fin κ) {α : ℝ}
    (hα : α ∈ halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (phiR μ F_ j).1)
      (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) (phiL μ F_ j).1)) :
    gsf ℰ A μ x α = μ (F_ j).1 := by
  rw [← iUnion_halfOpen_phi_eq μ F_ (fun k ↦ A (F_ k).1ᶜ x) j, mem_iUnion] at hα
  obtain ⟨l, hl⟩ := hα
  rw [mem_iUnion] at hl
  obtain ⟨hl_mem, hα_l⟩ := hl
  rw [Finset.mem_Icc] at hl_mem
  rw [gsf_eq_meas_on_interval hℰ hA μ hx hF_ l hα_l]
  exact mu_eq_of_mem_Icc_phi hF_ hl_mem.1 hl_mem.2

/-- Exact characterization of the level set `{α ≥ 0 | gsf ℰ A μ x α = μ (F_ j).1}` as the
half-open interval determined by `phiR μ F_ j` and `phiL μ F_ j`. -/
theorem setOf_gsf_eq_mu_eq_halfOpen_phi {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) (j : Fin κ) :
    {α : ℝ | 0 ≤ α ∧ gsf ℰ A μ x α = μ (F_ j).1} =
      halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (phiR μ F_ j).1)
        (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) (phiL μ F_ j).1) := by
  ext α
  constructor
  · rintro ⟨hα, heq⟩
    obtain ⟨l, hl⟩ := exists_mem_halfOpen_prefixMin hℰ hA hx F_ hα
    have hmu : μ (F_ l).1 = μ (F_ j).1 := by
      rw [← gsf_eq_meas_on_interval hℰ hA μ hx hF_ l hl, heq]
    rw [← iUnion_halfOpen_phi_eq μ F_ (fun k ↦ A (F_ k).1ᶜ x) j, mem_iUnion]
    refine ⟨l, mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨phiL_le_of_mu_eq hmu, le_phiR_of_mu_eq hmu⟩,
      hl⟩⟩
  · intro hα
    have hα0 : 0 ≤ α := WithTop.coe_le_coe.mp
      ((prefixMinLe_nonneg hA hx F_ (phiR μ F_ j)).trans hα.1)
    exact ⟨hα0, gsf_eq_on_phi_interval hℰ hA μ hx hF_ j hα⟩

/-- A measure value `μ (F_ j).1` is unattained by `gsf` on `[0, +∞)` if and only if the
corresponding `phiR`/`phiL` endpoints coincide. -/
theorem not_mem_image_gsf_iff {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) (j : Fin κ) :
    (∀ α : ℝ, 0 ≤ α → gsf ℰ A μ x α ≠ μ (F_ j).1) ↔
      prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (phiR μ F_ j).1 =
        prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) (phiL μ F_ j).1 := by
  have hset : (∀ α : ℝ, 0 ≤ α → gsf ℰ A μ x α ≠ μ (F_ j).1) ↔
      {α : ℝ | 0 ≤ α ∧ gsf ℰ A μ x α = μ (F_ j).1} = ∅ := by
    simp [Set.ext_iff]
  rw [hset, setOf_gsf_eq_mu_eq_halfOpen_phi hℰ hA μ hx hF_ j, halfOpen_eq_empty_iff]
  have hle : prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (phiR μ F_ j).1 ≤
      prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) (phiL μ F_ j).1 :=
    (antitone_prefixMinLe _ (Fin.le_iff_val_le_val.mp (phiL_le_phiR μ F_ j))).trans
      (prefixMinLe_le_prefixMinLt _ _)
  exact ⟨fun h ↦ le_antisymm hle h, fun h ↦ h.ge⟩

end OptimalIntervals

/-! ### Step-Jump Endpoint Relations -/

section StepJumps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At a strict upward step `μ (F_ (j - 1)) < μ (F_ j)`, `phiL j - 1 = phiR (j - 1)`. -/
theorem phiL_sub_one_eq_phiR_pred {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {j : Fin κ} (hj : 0 < j.1)
    (hmu : μ (F_ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩).1 < μ (F_ j).1) :
    (phiL μ F_ j).1 - 1 =
      (phiR μ F_ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩).1 := by
  let j' : Fin κ := ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩
  have hL : phiL μ F_ j = j := by
    refine le_antisymm (phiL_le μ F_ j) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hle_pred : phiL μ F_ j ≤ j' := Fin.le_iff_val_le_val.mpr (by
      have h1 : (phiL μ F_ j).1 < j.1 := Fin.lt_def.mp hlt
      have hj' : j'.1 = j.1 - 1 := rfl
      omega)
    have hcontra : μ (F_ j).1 ≤ μ (F_ j').1 := (mu_phiL μ F_ j).symm.trans_le (hF_ hle_pred)
    exact hmu.not_ge hcontra
  have hR : phiR μ F_ j' = j' := by
    refine le_antisymm ?_ (le_phiR μ F_ j')
    by_contra hlt
    rw [not_le] at hlt
    have hle_j : j ≤ phiR μ F_ j' := Fin.le_iff_val_le_val.mpr (by
      have h1 : j'.1 < (phiR μ F_ j').1 := Fin.lt_def.mp hlt
      have hj' : j'.1 = j.1 - 1 := rfl
      omega)
    have hcontra : μ (F_ j).1 ≤ μ (F_ j').1 := (hF_ hle_j).trans_eq (mu_phiR μ F_ j')
    exact hmu.not_ge hcontra
  rw [hL, hR]

/-- At a strict upward step `μ (F_ (j - 1)) < μ (F_ j)`, both `phiL j - 1 = phiR (j - 1)` and the
maximal level interval equals `[min_{k ≤ phiR j} A(x | F_kᶜ), min_{k ≤ phiR (j - 1)} A(x | F_kᶜ))`.
-/
theorem phi_strict_left_pred {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {j : Fin κ} (hj : 0 < j.1)
    (hmu : μ (F_ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩).1 < μ (F_ j).1) :
    (phiL μ F_ j).1 - 1 =
        (phiR μ F_ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩).1 ∧
      {α : ℝ | 0 ≤ α ∧ gsf ℰ A μ x α = μ (F_ j).1} =
        halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (phiR μ F_ j).1)
          (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
            (phiR μ F_ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩).1) := by
  have hidx := phiL_sub_one_eq_phiR_pred hF_ hj hmu
  refine ⟨hidx, ?_⟩
  rw [setOf_gsf_eq_mu_eq_halfOpen_phi hℰ hA μ hx hF_ j]
  have hpos : 0 < (phiL μ F_ j).1 := by
    by_contra h0
    have hz : (phiL μ F_ j).1 = 0 := Nat.eq_zero_of_not_pos h0
    have h0_eq : phiL μ F_ j = ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ := Fin.ext hz
    have hle : (⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ : Fin κ) ≤
        ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩ :=
      Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    have hcontra : μ (F_ j).1 ≤
        μ (F_ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩).1 :=
      (mu_phiL μ F_ j).symm.trans_le (hF_ (h0_eq ▸ hle))
    exact hmu.not_ge hcontra
  have hsucc : (phiL μ F_ j).1 =
      (phiR μ F_ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩).1 + 1 := by
    omega
  rw [hsucc, prefixMinLt_succ]

/-- At an equal step `μ (F_ j) = μ (F_ (j - 1))`, `phiR j = phiR (j - 1)`. -/
theorem phiR_eq_pred_of_mu_eq {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {j : Fin κ} (hj : 0 < j.1)
    (hmu : μ (F_ j).1 = μ (F_ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩).1) :
    phiR μ F_ j = phiR μ F_ ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩ :=
  (phiR_eq_iff μ F_).mp hmu

/-- At a strict upward step `μ (F_ j) < μ (F_ (j + 1))`, `phiR j + 1 = phiL (j + 1)`. -/
theorem phiR_add_one_eq_phiL_succ {ℰ : Finset (Finset ι)} {κ : ℕ} {μ : Finset ι → ℝ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {j : Fin κ} (hj : j.1 + 1 < κ)
    (hmu : μ (F_ j).1 < μ (F_ ⟨j.1 + 1, hj⟩).1) :
    (phiR μ F_ j).1 + 1 = (phiL μ F_ ⟨j.1 + 1, hj⟩).1 := by
  let j' : Fin κ := ⟨j.1 + 1, hj⟩
  have hR : phiR μ F_ j = j := by
    refine le_antisymm ?_ (le_phiR μ F_ j)
    by_contra hlt
    rw [not_le] at hlt
    have hle_succ : j' ≤ phiR μ F_ j := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt)
    have hcontra : μ (F_ j').1 ≤ μ (F_ j).1 := (hF_ hle_succ).trans_eq (mu_phiR μ F_ j)
    exact hmu.not_ge hcontra
  have hL : phiL μ F_ j' = j' := by
    refine le_antisymm (phiL_le μ F_ j') ?_
    by_contra hlt
    rw [not_le] at hlt
    have hle_j : phiL μ F_ j' ≤ j := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hlt)
    have hcontra : μ (F_ j').1 ≤ μ (F_ j).1 := (mu_phiL μ F_ j').symm.trans_le (hF_ hle_j)
    exact hmu.not_ge hcontra
  rw [hR, hL]

/-- At a strict upward step `μ (F_ j) < μ (F_ (j + 1))`, both `phiR j + 1 = phiL (j + 1)` and the
maximal level interval equals `[min_{k < phiL (j + 1)} A(x | F_kᶜ), min_{k < phiL j} A(x | F_kᶜ))`.
-/
theorem phi_strict_right_succ {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {j : Fin κ} (hj : j.1 + 1 < κ)
    (hmu : μ (F_ j).1 < μ (F_ ⟨j.1 + 1, hj⟩).1) :
    (phiR μ F_ j).1 + 1 = (phiL μ F_ ⟨j.1 + 1, hj⟩).1 ∧
      {α : ℝ | 0 ≤ α ∧ gsf ℰ A μ x α = μ (F_ j).1} =
        halfOpen (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) (phiL μ F_ ⟨j.1 + 1, hj⟩).1)
          (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) (phiL μ F_ j).1) := by
  have hidx := phiR_add_one_eq_phiL_succ hF_ hj hmu
  refine ⟨hidx, ?_⟩
  rw [setOf_gsf_eq_mu_eq_halfOpen_phi hℰ hA μ hx hF_ j, ← hidx, prefixMinLt_succ]

/-- At an equal step `μ (F_ j) = μ (F_ (j + 1))`, `phiL j = phiL (j + 1)`. -/
theorem phiL_eq_succ_of_mu_eq {ℰ : Finset (Finset ι)} {κ : ℕ} (μ : Finset ι → ℝ)
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {j : Fin κ} (hj : j.1 + 1 < κ)
    (hmu : μ (F_ j).1 = μ (F_ ⟨j.1 + 1, hj⟩).1) :
    phiL μ F_ j = phiL μ F_ ⟨j.1 + 1, hj⟩ :=
  (phiL_eq_iff μ F_).mp hmu

end StepJumps

/-! ### Reduced Step-Function Decompositions of `gsf` -/

section ReducedDecompositions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With `κ` as the upper strict threshold, `prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) κ = 0`. -/
theorem prefixMinLt_card_eq_zero {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {κ : ℕ} [NeZero κ] (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) :
    prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) κ = 0 := by
  have hκ : κ = (κ - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos κ)).symm
  have hstep : prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) κ =
      prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (κ - 1) :=
    (congrArg (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)) hκ).trans (prefixMinLt_succ _ _)
  rw [hstep]
  refine le_antisymm ?_
    (prefixMinLe_nonneg hA hx F_ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩)
  let ku := F_.symm ⟨Finset.univ, hℰ.complCollection.univ_mem⟩
  have hle : ku.1 ≤ κ - 1 := Nat.le_pred_of_lt ku.2
  have hku : (F_ ku).1ᶜ = ∅ := by simp [ku]
  have hmin := prefixMinLe_le_of_le (fun k ↦ A (F_ k).1ᶜ x) hle
  rw [hku, hA.apply_empty hx, WithTop.coe_zero] at hmin
  exact hmin

private lemma mu_pos_of_mem_halfOpen_phiR {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {j : Fin (κ - 1)} {α : ℝ}
    (hα : α ∈ halfOpen
      (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (phiR μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1)
      (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
        (phiR μ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1)) :
    μ (F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1 <
      μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 ∧
      phiL μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
      gsf ℰ A μ x α = μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 ∧
      0 < μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 := by
  let jp : Fin κ := ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
  let jm : Fin κ := ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩
  have hle : jm ≤ jp := Fin.le_iff_val_le_val.mpr (Nat.le_succ j.1)
  have hmu_le : μ (F_ jm).1 ≤ μ (F_ jp).1 := hF_ hle
  have hmu_ne : μ (F_ jm).1 ≠ μ (F_ jp).1 := by
    intro heq
    have hR := (phiR_eq_iff μ F_).mp heq
    rw [hR] at hα
    exact (lt_of_le_of_lt hα.1 hα.2).false
  have hmu_lt : μ (F_ jm).1 < μ (F_ jp).1 := lt_of_le_of_ne hmu_le hmu_ne
  have hidx := phiL_sub_one_eq_phiR_pred hF_ (show 0 < jp.1 from Nat.succ_pos j.1) hmu_lt
  have hL : phiL μ F_ jp = jp := by
    refine le_antisymm (phiL_le μ F_ jp) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hle' : phiL μ F_ jp ≤ jm := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hlt)
    exact hmu_lt.not_ge ((mu_phiL μ F_ jp).symm.trans_le (hF_ hle'))
  have hmem : α ∈ halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (phiR μ F_ jp).1)
      (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) (phiL μ F_ jp).1) := by
    have hpos : 0 < (phiL μ F_ jp).1 := by rw [hL]; exact Nat.succ_pos j.1
    have hsucc : (phiL μ F_ jp).1 = (phiR μ F_ jm).1 + 1 := by
      have : (phiL μ F_ jp).1 - 1 = (phiR μ F_ jm).1 := hidx
      omega
    rwa [hsucc, prefixMinLt_succ]
  have hgsf := gsf_eq_on_phi_interval hℰ hA μ hx hF_ jp hmem
  have h0 : 0 ≤ μ (F_ jm).1 := hμ.nonneg (F_ jm).2
  exact ⟨hmu_lt, hL, hgsf, h0.trans_lt hmu_lt⟩

/-- Reduced step-function decomposition of `gsf` using `phiR`. -/
theorem gsf_eq_sum_phiR {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ j : Fin (κ - 1),
      μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 *
        (halfOpen
          (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
            (phiR μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1)
          (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
            (phiR μ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1)).indicator
            (fun _ ↦ (1 : ℝ)) α := by
  have hκ_pos : 0 < κ := (F_.symm ⟨∅, hℰ.complCollection.empty_mem⟩).pos
  have : NeZero κ := ⟨hκ_pos.ne'⟩
  obtain ⟨l, hl⟩ := exists_mem_halfOpen_prefixMin hℰ hA hx F_ hα
  have hgsf_l : gsf ℰ A μ x α = μ (F_ l).1 := gsf_eq_meas_on_interval hℰ hA μ hx hF_ l hl
  have hnonneg : 0 ≤ μ (F_ l).1 := hμ.nonneg (F_ l).2
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [hgsf_l, ← h0]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hmem : α ∈ halfOpen
        (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
          (phiR μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1)
        (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
          (phiR μ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1)
    · have ⟨_, _, hgsf_j, hpos_j⟩ := mu_pos_of_mem_halfOpen_phiR hℰ hA hμ hx hF_ hmem
      linarith
    · rw [Set.indicator_of_notMem hmem, mul_zero]
  · let k₀ := phiL μ F_ l
    have hk₀_pos : 0 < k₀.1 := by
      by_contra h0
      have hz : k₀ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      have hcontra : μ (F_ l).1 = 0 := by
        rw [← mu_phiL μ F_ l]
        change μ (F_ k₀).1 = 0
        rw [hz, hF_.apply_zero hℰ hμ]
      linarith
    let j₀ : Fin (κ - 1) := ⟨k₀.1 - 1, by have := k₀.2; omega⟩
    have hj₀_succ : (⟨j₀.1 + 1, Nat.add_lt_of_lt_sub j₀.2⟩ : Fin κ) = k₀ := by
      ext; dsimp [j₀]; omega
    have hj₀_pred_lt : (⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩ : Fin κ) < k₀ :=
      Fin.lt_def.mpr (by dsimp [j₀]; omega)
    have hmu_lt : μ (F_ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩).1 <
        μ (F_ ⟨j₀.1 + 1, Nat.add_lt_of_lt_sub j₀.2⟩).1 := by
      rw [hj₀_succ]
      refine lt_of_le_of_ne (hF_ hj₀_pred_lt.le) ?_
      intro heq
      have hle : k₀ ≤ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩ :=
        phiL_le_of_mu_eq (heq.trans (mu_phiL μ F_ l))
      exact hj₀_pred_lt.not_ge hle
    have hstrict := phi_strict_left_pred hℰ hA μ hx hF_
      (show 0 < (⟨j₀.1 + 1, Nat.add_lt_of_lt_sub j₀.2⟩ : Fin κ).1 from Nat.succ_pos j₀.1) hmu_lt
    have hpred_eq : (⟨(⟨j₀.1 + 1, Nat.add_lt_of_lt_sub j₀.2⟩ : Fin κ).1 - 1,
        Nat.lt_trans (Nat.sub_lt (Nat.succ_pos j₀.1) zero_lt_one)
          (Nat.add_lt_of_lt_sub j₀.2)⟩ : Fin κ) =
        ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩ := Fin.ext (Nat.add_sub_cancel j₀.1 1)
    have hset_eq : {α : ℝ | 0 ≤ α ∧
          gsf ℰ A μ x α = μ (F_ ⟨j₀.1 + 1, Nat.add_lt_of_lt_sub j₀.2⟩).1} =
        halfOpen
          (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
            (phiR μ F_ ⟨j₀.1 + 1, Nat.add_lt_of_lt_sub j₀.2⟩).1)
          (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
            (phiR μ F_ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩).1) := by
      rw [hstrict.2, hpred_eq]
    have hj₀_mem : α ∈ halfOpen
        (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
          (phiR μ F_ ⟨j₀.1 + 1, Nat.add_lt_of_lt_sub j₀.2⟩).1)
        (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
          (phiR μ F_ ⟨j₀.1, lt_of_lt_of_le j₀.2 (Nat.sub_le _ _)⟩).1) := by
      rw [← hset_eq]
      refine ⟨hα, ?_⟩
      rw [hj₀_succ, mu_phiL μ F_ l, hgsf_l]
    symm
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem hj₀_mem, mul_one, hj₀_succ, mu_phiL μ F_ l, hgsf_l]
    · intro j _ hjne
      by_cases hmem : α ∈ halfOpen
          (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
            (phiR μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1)
          (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x)
            (phiR μ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩).1)
      · have ⟨_, hL_j, hgsf_j, _⟩ := mu_pos_of_mem_halfOpen_phiR hℰ hA hμ hx hF_ hmem
        have hmu_eq : μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 = μ (F_ l).1 :=
          hgsf_j.symm.trans hgsf_l
        have hL_eq : (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin κ) = k₀ := by
          rw [← hL_j]
          exact (phiL_eq_iff μ F_).mp hmu_eq
        exfalso
        apply hjne
        ext
        have := congrArg Fin.val hL_eq
        dsimp [j₀] at this ⊢
        omega
      · rw [Set.indicator_of_notMem hmem, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

private lemma mu_pos_of_mem_halfOpen_phiL {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {μ : Finset ι → ℝ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {j : Fin (κ - 1)} {α : ℝ}
    (hα : α ∈ halfOpen
      (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
        (if h : j.1 + 2 < κ then (phiL μ F_ ⟨j.1 + 2, h⟩).1 else κ))
      (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
        (phiL μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1)) :
    phiR μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
      gsf ℰ A μ x α = μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 := by
  let jp : Fin κ := ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
  let g := fun k : Fin κ ↦ A (F_ k).1ᶜ x
  have hmem_phi : α ∈ halfOpen (prefixMinLe g (phiR μ F_ jp).1)
      (prefixMinLt g (phiL μ F_ jp).1) ∧ phiR μ F_ jp = jp := by
    by_cases h2 : j.1 + 2 < κ
    · simp only [h2, ↓reduceDIte] at hα
      let j_next : Fin κ := ⟨j.1 + 2, h2⟩
      have hle : jp ≤ j_next := Fin.le_iff_val_le_val.mpr (Nat.le_succ (j.1 + 1))
      have hmu_ne : μ (F_ jp).1 ≠ μ (F_ j_next).1 := by
        intro heq
        have hL := (phiL_eq_iff μ F_).mp heq
        change phiL μ F_ jp = phiL μ F_ j_next at hL
        rw [hL] at hα
        exact (lt_of_le_of_lt hα.1 hα.2).false
      have hmu_lt : μ (F_ jp).1 < μ (F_ j_next).1 := lt_of_le_of_ne (hF_ hle) hmu_ne
      have hidx := phiR_add_one_eq_phiL_succ hF_ h2 hmu_lt
      have hR : phiR μ F_ jp = jp := by
        refine le_antisymm ?_ (le_phiR μ F_ jp)
        by_contra hlt
        rw [not_le] at hlt
        have hle' : j_next ≤ phiR μ F_ jp := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt)
        exact hmu_lt.not_ge ((hF_ hle').trans_eq (mu_phiR μ F_ jp))
      refine ⟨?_, hR⟩
      have hα' := hα
      change α ∈ halfOpen (prefixMinLt g (phiL μ F_ j_next).1)
        (prefixMinLt g (phiL μ F_ jp).1) at hα'
      rwa [← hidx, prefixMinLt_succ] at hα'
    · simp only [h2, ↓reduceDIte] at hα
      have hj_last : j.1 + 1 = κ - 1 := by have := j.2; omega
      have hR : phiR μ F_ jp = jp := by
        refine le_antisymm ?_ (le_phiR μ F_ jp)
        refine Fin.le_iff_val_le_val.mpr ?_
        change (phiR μ F_ jp).1 ≤ j.1 + 1
        rw [hj_last]
        exact Nat.le_pred_of_lt (phiR μ F_ jp).2
      have hsucc : κ = (phiR μ F_ jp).1 + 1 := by
        rw [hR]; change κ = (j.1 + 1) + 1; omega
      have hstep : prefixMinLt g κ = prefixMinLe g (phiR μ F_ jp).1 :=
        (congrArg (prefixMinLt g) hsucc).trans (prefixMinLt_succ g _)
      refine ⟨?_, hR⟩
      rwa [hstep] at hα
  exact ⟨hmem_phi.2, gsf_eq_on_phi_interval hℰ hA μ hx hF_ jp hmem_phi.1⟩

/-- Reduced step-function decomposition of `gsf` using `phiL`. -/
theorem gsf_eq_sum_phiL {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ j : Fin (κ - 1),
      μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 *
        (halfOpen
          (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
            (if h : j.1 + 2 < κ then (phiL μ F_ ⟨j.1 + 2, h⟩).1 else κ))
          (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
            (phiL μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1)).indicator
            (fun _ ↦ (1 : ℝ)) α := by
  have hκ_pos : 0 < κ := (F_.symm ⟨∅, hℰ.complCollection.empty_mem⟩).pos
  have : NeZero κ := ⟨hκ_pos.ne'⟩
  obtain ⟨l, hl⟩ := exists_mem_halfOpen_prefixMin hℰ hA hx F_ hα
  have hgsf_l : gsf ℰ A μ x α = μ (F_ l).1 := gsf_eq_meas_on_interval hℰ hA μ hx hF_ l hl
  have hnonneg : 0 ≤ μ (F_ l).1 := hμ.nonneg (F_ l).2
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [hgsf_l, ← h0]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_nonneg : 0 ≤ μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 :=
      hμ.nonneg (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).2
    rcases eq_or_lt_of_le hj_nonneg with hj0 | hjpos
    · rw [← hj0, zero_mul]
    · by_cases hmem : α ∈ halfOpen
          (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
            (if h : j.1 + 2 < κ then (phiL μ F_ ⟨j.1 + 2, h⟩).1 else κ))
          (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
            (phiL μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1)
      · have ⟨_, hgsf_j⟩ := mu_pos_of_mem_halfOpen_phiL hℰ hA hx hF_ hmem
        linarith
      · rw [Set.indicator_of_notMem hmem, mul_zero]
  · let k₁ := phiR μ F_ l
    have hk₁_pos : 0 < k₁.1 := by
      by_contra h0
      have hz : k₁ = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      have hcontra : μ (F_ l).1 = 0 := by
        rw [← mu_phiR μ F_ l]
        change μ (F_ k₁).1 = 0
        rw [hz, hF_.apply_zero hℰ hμ]
      linarith
    let j₁ : Fin (κ - 1) := ⟨k₁.1 - 1, by have := k₁.2; omega⟩
    have hj₁_succ : (⟨j₁.1 + 1, Nat.add_lt_of_lt_sub j₁.2⟩ : Fin κ) = k₁ := by
      ext; dsimp [j₁]; omega
    have hj₁_mem : α ∈ halfOpen
        (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
          (if h : j₁.1 + 2 < κ then (phiL μ F_ ⟨j₁.1 + 2, h⟩).1 else κ))
        (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
          (phiL μ F_ ⟨j₁.1 + 1, Nat.add_lt_of_lt_sub j₁.2⟩).1) := by
      have hα_phi : α ∈ halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (phiR μ F_ l).1)
          (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) (phiL μ F_ l).1) := by
        rw [← setOf_gsf_eq_mu_eq_halfOpen_phi hℰ hA μ hx hF_ l]
        exact ⟨hα, hgsf_l⟩
      have hL_eq : phiL μ F_ ⟨j₁.1 + 1, Nat.add_lt_of_lt_sub j₁.2⟩ = phiL μ F_ l := by
        rw [hj₁_succ]; exact phiL_phiR μ F_ l
      rw [hL_eq]
      by_cases h2 : j₁.1 + 2 < κ
      · simp only [h2, ↓reduceDIte]
        have hk₁_lt : k₁ < ⟨j₁.1 + 2, h2⟩ := Fin.lt_def.mpr (by dsimp [j₁]; omega)
        have hmu_lt : μ (F_ k₁).1 < μ (F_ ⟨j₁.1 + 2, h2⟩).1 := by
          refine lt_of_le_of_ne (hF_ hk₁_lt.le) ?_
          intro heq
          have hle : ⟨j₁.1 + 2, h2⟩ ≤ k₁ :=
            le_phiR_of_mu_eq (heq.symm.trans (mu_phiR μ F_ l))
          exact hk₁_lt.not_ge hle
        rw [← hj₁_succ] at hmu_lt
        have hidx := phiR_add_one_eq_phiL_succ hF_ h2 hmu_lt
        rw [← hidx, prefixMinLt_succ, hj₁_succ, phiR_phiR]
        exact hα_phi
      · simp only [h2, ↓reduceDIte]
        have hj₁_eq : j₁.1 = k₁.1 - 1 := rfl
        have hk₁_last : k₁.1 = κ - 1 := by
          have := hk₁_pos; have := j₁.2; omega
        have hsucc : κ = (phiR μ F_ l).1 + 1 := by change κ = k₁.1 + 1; omega
        have hstep : prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) κ =
            prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (phiR μ F_ l).1 :=
          (congrArg (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)) hsucc).trans (prefixMinLt_succ _ _)
        rw [hstep]
        exact hα_phi
    symm
    rw [Finset.sum_eq_single j₁]
    · rw [Set.indicator_of_mem hj₁_mem, mul_one, hj₁_succ, mu_phiR μ F_ l, hgsf_l]
    · intro j _ hjne
      have hj_nonneg : 0 ≤ μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 :=
        hμ.nonneg (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).2
      rcases eq_or_lt_of_le hj_nonneg with hj0 | hjpos
      · rw [← hj0, zero_mul]
      · by_cases hmem : α ∈ halfOpen
            (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
              (if h : j.1 + 2 < κ then (phiL μ F_ ⟨j.1 + 2, h⟩).1 else κ))
            (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
              (phiL μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1)
        · have ⟨hR_j, hgsf_j⟩ := mu_pos_of_mem_halfOpen_phiL hℰ hA hx hF_ hmem
          have hmu_eq : μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 = μ (F_ l).1 :=
            hgsf_j.symm.trans hgsf_l
          have hR_eq : (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin κ) = k₁ := by
            rw [← hR_j]
            exact (phiR_eq_iff μ F_).mp hmu_eq
          exfalso
          apply hjne
          ext
          have := congrArg Fin.val hR_eq
          dsimp [j₁] at this ⊢
          omega
        · rw [Set.indicator_of_notMem hmem, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j₁) hmem

/-- Reduced `invIdxMap` decomposition of `gsf` using `phiR`. -/
theorem gsf_eq_sum_invIdxMap_phiR {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ j : Fin (κ - 1),
      μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 *
        (halfOpen
          (A (E_ (invIdxMap E_ F_
            (phiR μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩))).1 x : WithTop ℝ)
          (A (E_ (invIdxMap E_ F_
            (phiR μ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩))).1 x :
              WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α := by
  rw [gsf_eq_sum_phiR hℰ hA hμ hx hF_ hα]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := prefixMinLe_eq_agg_invIdxMap hE_ F_
    (phiR μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
  have h2 := prefixMinLe_eq_agg_invIdxMap hE_ F_
    (phiR μ F_ ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)
  exact congrArg (fun s ↦ μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 *
    s.indicator (fun _ ↦ (1 : ℝ)) α) (congrArg₂ halfOpen h1 h2)

/-- Reduced `invIdxMap` decomposition of `gsf` using `phiL`. -/
theorem gsf_eq_sum_invIdxMap_phiL {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ j : Fin (κ - 1),
      μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 *
        (halfOpen
          (if h : j.1 + 2 < κ then
            if _h0 : 0 < (phiL μ F_ ⟨j.1 + 2, h⟩).1 then
              (A (E_ (invIdxMap E_ F_ ⟨(phiL μ F_ ⟨j.1 + 2, h⟩).1 - 1,
                Nat.lt_of_le_of_lt (Nat.sub_le _ _)
                  (phiL μ F_ ⟨j.1 + 2, h⟩).2⟩)).1 x : WithTop ℝ)
            else ⊤
          else (A (E_ (invIdxMap E_ F_
            ⟨κ - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _)
              (Nat.add_lt_of_lt_sub j.2)) zero_lt_one⟩)).1 x : WithTop ℝ))
          (if _h : 0 < (phiL μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 then
            (A (E_ (invIdxMap E_ F_ ⟨(phiL μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _)
                (phiL μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).2⟩)).1 x : WithTop ℝ)
          else ⊤)).indicator (fun _ ↦ (1 : ℝ)) α := by
  rw [gsf_eq_sum_phiL hℰ hA hμ hx hF_ hα]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hright := prefixMinLt_eq_agg_invIdxMap hE_ F_
    (phiL μ F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩)
  have hleft : prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)
      (if h : j.1 + 2 < κ then (phiL μ F_ ⟨j.1 + 2, h⟩).1 else κ) =
      if h : j.1 + 2 < κ then
        if _h0 : 0 < (phiL μ F_ ⟨j.1 + 2, h⟩).1 then
          (A (E_ (invIdxMap E_ F_ ⟨(phiL μ F_ ⟨j.1 + 2, h⟩).1 - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _)
              (phiL μ F_ ⟨j.1 + 2, h⟩).2⟩)).1 x : WithTop ℝ)
        else ⊤
      else (A (E_ (invIdxMap E_ F_
        ⟨κ - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _)
          (Nat.add_lt_of_lt_sub j.2)) zero_lt_one⟩)).1 x : WithTop ℝ) := by
    by_cases h : j.1 + 2 < κ
    · simp only [h, ↓reduceDIte]
      exact prefixMinLt_eq_agg_invIdxMap hE_ F_ (phiL μ F_ ⟨j.1 + 2, h⟩)
    · simp only [h, ↓reduceDIte]
      have hκ : κ = (κ - 1) + 1 := by have := j.2; omega
      have hstep : prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) κ =
          prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) (κ - 1) :=
        (congrArg (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x)) hκ).trans (prefixMinLt_succ _ _)
      rw [hstep]
      exact prefixMinLe_eq_agg_invIdxMap hE_ F_
        ⟨κ - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _)
          (Nat.add_lt_of_lt_sub j.2)) zero_lt_one⟩
  exact congrArg (fun s ↦ μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 *
    s.indicator (fun _ ↦ (1 : ℝ)) α) (congrArg₂ halfOpen hleft hright)

end ReducedDecompositions

end Papers.arxiv_2306_12889
