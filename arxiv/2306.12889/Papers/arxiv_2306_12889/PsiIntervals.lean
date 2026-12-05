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

public import Papers.arxiv_2306_12889.PhiIntervals
public import Papers.arxiv_2306_12889.ChoquetIntegral

/-!
# Optimal Value Intervals via `psiL` and `psiR`, and Integral Equivalence

This module develops the index bounds `psiL` and `psiR` for constant-prefix-minimum blocks of
`μ(E_kᶜ)` along a nondecreasing set enumeration, establishes their order and monotonicity
properties, characterizes the maximal constant-value intervals of `gsf`, proves adjacent-step
endpoint relations and reduced step-function decompositions of `gsf`, and establishes necessary
and sufficient conditions for integral equivalence and equality of generalized Choquet integrals.

## Main declarations

- `psiL`, `psiR`: least and greatest indices in `Fin κ` sharing the prefix minimum
  `prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i`.
- `psiL_eq_min_mu_eq`, `psiL_zero`, `psiL_le`, `le_psiR`, `prefixMinReal_eq_of_mem_Icc_psi`,
  `mu_E_psiL_eq_mu_F_idxMap`, `psiL_eq_iff`, `psiR_eq_iff`, `psiL_lt_iff`, `psiR_lt_iff`,
  `monotone_psiL`, `monotone_psiR`, `antitone_mu_psiL`: order and value properties of
  `psiL`/`psiR`.
- `gsf_eq_on_psi_interval`, `setOf_gsf_eq_prefixMin_eq_halfOpen_psi`: maximal level intervals of
  `gsf` via `psiL` and `psiR`.
- `psi_strict_right_succ`, `psiL_eq_succ_of_eq`, `psi_strict_left_pred`, `psiR_eq_pred_of_eq`:
  adjacent-step endpoint identities.
- `gsf_eq_sum_psiL`, `gsf_eq_sum_psiR`, `gsf_eq_sum_idxMap_psiL`, `gsf_eq_sum_idxMap_psiR`:
  reduced decompositions of `gsf` via `psiL` and `psiR`.
- `IsIntegralEquiv`, `isIntegralEquiv_iff_phi_intervals`, `isIntegralEquiv_iff_psi_intervals`,
  `isIntegralEquiv_iff_prefixMinLe_phiR`, `genChoquet_eq_of_prefixMinLe_phiR_eq`,
  `genChoquet_eq_of_isIntegralEquiv`: characterization of integral equivalence and Choquet
  equality.

## Source correspondence

Formalizes the second half of Section 6 of `arXiv:2306.12889`:
`\eqref{psii}`, Proposition 6.7, Remark 6.8 (`main.tex:1658-1668`),
Proposition 6.9, Lemma 6.10, Proposition 6.11, Definition 6.12 (`main.tex:1754`), Proposition
6.13, Remark 6.14 (`main.tex:1777-1796`), Corollary 6.15
(`main.tex:1801-1812`), and Corollary 6.19.

## Formalization Notes

Five source discrepancies in Section 6 are addressed here (with counterexamples in `Errata.lean`):
1. Remark 6.8 (`main.tex:1658-1668`) claims `μ_{(ψ^*(i))}` is antitone in `i`; only
   `antitone_mu_psiL` holds in general.
2. Lemma 6.10(ii1) reverses `<` vs `>`; `psi_strict_left_pred` uses the
   intended strict inequality `prefixMinReal ... i < prefixMinReal ... ⟨i.1 - 1, _⟩`.
3. Proposition 6.11 sets `ψ^*(-1) = 0` in the second sum;
   `gsf_eq_sum_psiR` repairs the `i = 0` lower endpoint to `A_0` (`ψ^*(-1) = -1`).
4. Remark 6.14 (`main.tex:1777-1796`) restricts `i'` to `[κ' - 1]` and omits primes;
   `isIntegralEquiv_iff_psi_intervals` ranges `i'` over `Fin κ'` with `E'`, `μ'`, and `ψ'`.
5. Corollary 6.15 (`main.tex:1809`) includes a parenthetical `psiL` alternative that fails in
   general; `isIntegralEquiv_iff_prefixMinLe_phiR` formalizes the valid primary `phiR` criterion.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Prefix-Minimum Index Bounds `psiL` and `psiR` -/

section PsiDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Least index `l : Fin κ` with `prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l` equal to
`prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i`. -/
noncomputable def psiL {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) : Fin κ :=
  (Finset.univ.filter fun l : Fin κ ↦
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- Definitional unfolding of `psiL`. -/
theorem psiL_def {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    psiL E_ μ i =
      (Finset.univ.filter fun l : Fin κ ↦
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l =
          prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i).min'
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩ := rfl

/-- Greatest index `l : Fin κ` with `prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l` equal to
`prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i`. -/
noncomputable def psiR {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) : Fin κ :=
  (Finset.univ.filter fun l : Fin κ ↦
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i).max'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- Definitional unfolding of `psiR`. -/
theorem psiR_def {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    psiR E_ μ i =
      (Finset.univ.filter fun l : Fin κ ↦
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l =
          prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i).max'
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩ := rfl

/-- Prefix minimum at `psiL E_ μ i` equals the prefix minimum at `i`. -/
theorem prefixMinReal_psiL {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) (psiL E_ μ i) =
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun l : Fin κ ↦
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Prefix minimum at `psiR E_ μ i` equals the prefix minimum at `i`. -/
theorem prefixMinReal_psiR {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) (psiR E_ μ i) =
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i := by
  have hmem := Finset.max'_mem
    (Finset.univ.filter fun l : Fin κ ↦
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Any `l` sharing the prefix minimum of `i` satisfies `psiL E_ μ i ≤ l`. -/
theorem psiL_le_of_eq {ℰ : Finset (Finset ι)} {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} {μ : Finset ι → ℝ} {i l : Fin κ}
    (hl : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l =
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i) :
    psiL E_ μ i ≤ l :=
  Finset.min'_le _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)

/-- Any `l` sharing the prefix minimum of `i` satisfies `l ≤ psiR E_ μ i`. -/
theorem le_psiR_of_eq {ℰ : Finset (Finset ι)} {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} {μ : Finset ι → ℝ} {i l : Fin κ}
    (hl : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) l =
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i) :
    l ≤ psiR E_ μ i :=
  Finset.le_max' _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)

/-- Lower index bound `psiL E_ μ i ≤ i`. -/
theorem psiL_le {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    psiL E_ μ i ≤ i :=
  psiL_le_of_eq rfl

/-- Upper index bound `i ≤ psiR E_ μ i`. -/
theorem le_psiR {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    i ≤ psiR E_ μ i :=
  le_psiR_of_eq rfl

/-- Order comparison `psiL E_ μ i ≤ psiR E_ μ i`. -/
theorem psiL_le_psiR {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    psiL E_ μ i ≤ psiR E_ μ i :=
  (psiL_le E_ μ i).trans (le_psiR E_ μ i)

/-- At `0`, `psiL E_ μ 0 = 0`. -/
@[simp, grind =]
theorem psiL_zero {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) :
    psiL E_ μ 0 = 0 :=
  le_antisymm (psiL_le E_ μ 0) (Fin.zero_le _)

/-- At the last index `κ - 1`, `psiR` fixes `κ - 1`. -/
@[simp, grind =]
theorem psiR_last {ℰ : Finset (Finset ι)} {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) :
    psiR E_ μ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ =
      ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ :=
  le_antisymm (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (psiR E_ μ _).2))
    (le_psiR E_ μ _)

/-- `psiL E_ μ i` equals the least `l` where `μ (E_ l).1ᶜ` achieves the prefix minimum. -/
theorem psiL_eq_min_mu_eq {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    psiL E_ μ i =
      (Finset.univ.filter fun l : Fin κ ↦
        μ (E_ l).1ᶜ = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i).min'
        (let h := exists_le_eq_prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i
         ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec.2.symm⟩⟩) := by
  let g := fun k : Fin κ ↦ μ (E_ k).1ᶜ
  let S := Finset.univ.filter fun l : Fin κ ↦ g l = prefixMinReal g i
  have hS : S.Nonempty :=
    let h := exists_le_eq_prefixMinReal g i
    ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec.2.symm⟩⟩
  let iStar := S.min' hS
  have hiStar_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hiStar_le_i : iStar ≤ i := by
    obtain ⟨k, hki, hgk⟩ := exists_le_eq_prefixMinReal g i
    exact (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgk.symm⟩)).trans hki
  have hpm_iStar : prefixMinReal g iStar = prefixMinReal g i := by
    refine le_antisymm ?_ (antitone_prefixMinReal g hiStar_le_i)
    calc prefixMinReal g iStar ≤ g iStar := prefixMinReal_le g le_rfl
      _ = prefixMinReal g i := hiStar_mem.2
  refine le_antisymm (psiL_le_of_eq hpm_iStar) ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk_le, hk_eq⟩ := exists_le_eq_prefixMinReal g (psiL E_ μ i)
  have hk_val : g k = prefixMinReal g i := by rw [← hk_eq, prefixMinReal_psiL]
  have hk_lt : k < iStar := hk_le.trans_lt hlt
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_val⟩
  exact hk_lt.not_ge (Finset.min'_le S k hk_mem)

/-- `μ (E_ (psiL E_ μ i)).1ᶜ` attains `prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i`. -/
theorem mu_E_psiL_eq_prefixMinReal {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    μ (E_ (psiL E_ μ i)).1ᶜ = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i := by
  rw [psiL_eq_min_mu_eq]
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun l : Fin κ ↦
      μ (E_ l).1ᶜ = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i)
    (let h := exists_le_eq_prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i
     ⟨h.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.choose_spec.2.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Every `u` in `Finset.Icc (psiL E_ μ i) (psiR E_ μ i)` has the same prefix minimum as `i`. -/
theorem prefixMinReal_eq_of_mem_Icc_psi {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) {i u : Fin κ}
    (hu : u ∈ Finset.Icc (psiL E_ μ i) (psiR E_ μ i)) :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) u = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i := by
  rw [Finset.mem_Icc] at hu
  exact le_antisymm
    ((antitone_prefixMinReal _ hu.1).trans_eq (prefixMinReal_psiL E_ μ i))
    ((prefixMinReal_psiR E_ μ i).symm.trans_le (antitone_prefixMinReal _ hu.2))

/-- Bridge between `μ (E_ (psiL E_ μ i)).1ᶜ` and `μ (F_ (idxMap E_ F_ i)).1` under a
nondecreasing measure enumeration `F_`. -/
theorem mu_E_psiL_eq_mu_F_idxMap
    {ℰ : Finset (Finset ι)} {κ : ℕ} (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    {μ : Finset ι → ℝ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) (i : Fin κ) :
    μ (E_ (psiL E_ μ i)).1ᶜ = μ (F_ (idxMap E_ F_ i)).1 := by
  rw [mu_E_psiL_eq_prefixMinReal E_ μ i, prefixMinReal_eq_mu_idxMap hF_]

/-- Equal prefix minima characterize equality under `psiL`. -/
theorem psiL_eq_iff {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) {a b : Fin κ} :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) a = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) b ↔
      psiL E_ μ a = psiL E_ μ b := by
  constructor
  · intro h
    refine le_antisymm ?_ ?_
    · exact psiL_le_of_eq ((prefixMinReal_psiL E_ μ b).trans h.symm)
    · exact psiL_le_of_eq ((prefixMinReal_psiL E_ μ a).trans h)
  · intro h
    rw [← prefixMinReal_psiL E_ μ a, h, prefixMinReal_psiL E_ μ b]

/-- Equal prefix minima characterize equality under `psiR`. -/
theorem psiR_eq_iff {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) {a b : Fin κ} :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) a = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) b ↔
      psiR E_ μ a = psiR E_ μ b := by
  constructor
  · intro h
    refine le_antisymm ?_ ?_
    · exact le_psiR_of_eq ((prefixMinReal_psiR E_ μ a).trans h)
    · exact le_psiR_of_eq ((prefixMinReal_psiR E_ μ b).trans h.symm)
  · intro h
    rw [← prefixMinReal_psiR E_ μ a, h, prefixMinReal_psiR E_ μ b]

/-- Idempotence of `psiL`. -/
@[simp, grind =]
theorem psiL_psiL {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    psiL E_ μ (psiL E_ μ i) = psiL E_ μ i :=
  (psiL_eq_iff E_ μ).mp (prefixMinReal_psiL E_ μ i)

/-- Idempotence of `psiR`. -/
@[simp, grind =]
theorem psiR_psiR {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    psiR E_ μ (psiR E_ μ i) = psiR E_ μ i :=
  (psiR_eq_iff E_ μ).mp (prefixMinReal_psiR E_ μ i)

/-- Composition `psiR (psiL i) = psiR i`. -/
@[simp, grind =]
theorem psiR_psiL {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    psiR E_ μ (psiL E_ μ i) = psiR E_ μ i :=
  (psiR_eq_iff E_ μ).mp (prefixMinReal_psiL E_ μ i)

/-- Composition `psiL (psiR i) = psiL i`. -/
@[simp, grind =]
theorem psiL_psiR {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) (i : Fin κ) :
    psiL E_ μ (psiR E_ μ i) = psiL E_ μ i :=
  (psiL_eq_iff E_ μ).mp (prefixMinReal_psiR E_ μ i)

/-- Strict prefix-minimum inequality characterizes strict inequality under `psiL`. -/
theorem psiL_lt_iff {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) {a b : Fin κ} :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) b < prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) a ↔
      psiL E_ μ a < psiL E_ μ b := by
  constructor
  · intro hlt
    by_contra hle
    rw [not_lt] at hle
    have hge : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) a ≤
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) b :=
      (prefixMinReal_psiL E_ μ a).symm.trans_le
        ((antitone_prefixMinReal _ hle).trans_eq (prefixMinReal_psiL E_ μ b))
    exact hlt.not_ge hge
  · intro hlt
    refine lt_of_le_of_ne ?_ ?_
    · exact (prefixMinReal_psiL E_ μ b).symm.trans_le
        ((antitone_prefixMinReal _ hlt.le).trans_eq (prefixMinReal_psiL E_ μ a))
    · intro heq
      exact hlt.ne ((psiL_eq_iff E_ μ).mp heq.symm)

/-- Strict prefix-minimum inequality characterizes strict inequality under `psiR`. -/
theorem psiR_lt_iff {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) {a b : Fin κ} :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) b < prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) a ↔
      psiR E_ μ a < psiR E_ μ b := by
  constructor
  · intro hlt
    by_contra hle
    rw [not_lt] at hle
    have hge : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) a ≤
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) b :=
      (prefixMinReal_psiR E_ μ a).symm.trans_le
        ((antitone_prefixMinReal _ hle).trans_eq (prefixMinReal_psiR E_ μ b))
    exact hlt.not_ge hge
  · intro hlt
    refine lt_of_le_of_ne ?_ ?_
    · exact (prefixMinReal_psiR E_ μ b).symm.trans_le
        ((antitone_prefixMinReal _ hlt.le).trans_eq (prefixMinReal_psiR E_ μ a))
    · intro heq
      exact hlt.ne ((psiR_eq_iff E_ μ).mp heq.symm)

/-- `psiL` is monotone. -/
theorem monotone_psiL {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) :
    Monotone (psiL E_ μ) := by
  intro a b hab
  rcases eq_or_lt_of_le (antitone_prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) hab) with heq | hlt
  · exact ((psiL_eq_iff E_ μ).mp heq.symm).le
  · exact ((psiL_lt_iff E_ μ).mp hlt).le

/-- `psiR` is monotone. -/
theorem monotone_psiR {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) :
    Monotone (psiR E_ μ) := by
  intro a b hab
  rcases eq_or_lt_of_le (antitone_prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) hab) with heq | hlt
  · exact ((psiR_eq_iff E_ μ).mp heq.symm).le
  · exact ((psiR_lt_iff E_ μ).mp hlt).le

/-- The map `i ↦ μ (E_ (psiL E_ μ i)).1ᶜ` is antitone. -/
theorem antitone_mu_psiL {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ) :
    Antitone fun i ↦ μ (E_ (psiL E_ μ i)).1ᶜ := by
  intro a b hab
  dsimp only
  rw [mu_E_psiL_eq_prefixMinReal E_ μ a, mu_E_psiL_eq_prefixMinReal E_ μ b]
  exact antitone_prefixMinReal _ hab

end PsiDefs

/-! ### Maximal Constant-Value Intervals of `gsf` via `psiL` and `psiR` -/

section OptimalPsiIntervals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma exists_mem_halfOpen_seqWithTop {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ m : Fin κ, α ∈ halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) m.1)
      (seqWithTop (fun k ↦ A (E_ k).1 x) (m.1 + 1)) := by
  have hκ_pos : 0 < κ := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  have : NeZero κ := ⟨hκ_pos.ne'⟩
  have ha0 : seqWithTop (fun k ↦ A (E_ k).1 x) 0 ≤ (α : WithTop ℝ) := by
    have h0fin : (0 : Fin κ).1 = 0 := rfl
    rw [← h0fin, seqWithTop_fin, hE_.apply_zero hℰ hA hx, WithTop.coe_zero]
    exact WithTop.coe_le_coe.mpr hα
  obtain ⟨m, hm, _⟩ := existsUnique_mem_halfOpen_of_monotone (monotone_seqWithTop hE_) ha0
    (seqWithTop_of_le _ le_rfl)
  exact ⟨m, hm⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma nonneg_of_mem_halfOpen_psi {ℰ : Finset (Finset ι)}
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) {a : ℕ} {b : WithTop ℝ} {α : ℝ}
    (ha : a < κ) (hα : α ∈ halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) a) b) : 0 ≤ α := by
  have h1 := hα.1
  rw [seqWithTop_def] at h1
  simp only [ha, ↓reduceDIte] at h1
  exact (hA.apply_nonneg (E_ ⟨a, ha⟩).2 hx).trans (WithTop.coe_le_coe.mp h1)

/-- On the maximal interval `[A(x | E_{psiL i}), A(x | E_{psiR i + 1}))`, `gsf ℰ A μ x α` equals
`prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i`. -/
theorem gsf_eq_on_psi_interval {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) (i : Fin κ) {α : ℝ}
    (hα : α ∈ halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) (psiL E_ μ i).1)
      (seqWithTop (fun k ↦ A (E_ k).1 x) ((psiR E_ μ i).1 + 1))) :
    gsf ℰ A μ x α = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i := by
  have hα0 := nonneg_of_mem_halfOpen_psi hA hx E_ (psiL E_ μ i).2 hα
  obtain ⟨m, hm⟩ := exists_mem_halfOpen_seqWithTop hℰ hA hx hE_ hα0
  have hlo : psiL E_ μ i ≤ m := by
    by_contra hlt
    rw [not_le] at hlt
    have hsucc : m.1 + 1 ≤ (psiL E_ μ i).1 := Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
    exact (lt_of_lt_of_le hm.2 ((monotone_seqWithTop hE_ hsucc).trans hα.1)).false
  have hhi : m ≤ psiR E_ μ i := by
    by_contra hlt
    rw [not_le] at hlt
    have hsucc : (psiR E_ μ i).1 + 1 ≤ m.1 := Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
    exact (lt_of_lt_of_le hα.2 ((monotone_seqWithTop hE_ hsucc).trans hm.1)).false
  rw [gsf_eq_prefixMin_on_interval μ hE_ m hm]
  exact prefixMinReal_eq_of_mem_Icc_psi E_ μ (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

/-- Exact characterization of `{α ≥ 0 | gsf ℰ A μ x α = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i}`
as the half-open interval determined by `psiL E_ μ i` and `psiR E_ μ i`. -/
theorem setOf_gsf_eq_prefixMin_eq_halfOpen_psi {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) (i : Fin κ) :
    {α : ℝ | 0 ≤ α ∧ gsf ℰ A μ x α = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i} =
      halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) (psiL E_ μ i).1)
        (seqWithTop (fun k ↦ A (E_ k).1 x) ((psiR E_ μ i).1 + 1)) := by
  ext α
  constructor
  · rintro ⟨hα, heq⟩
    obtain ⟨m, hm⟩ := exists_mem_halfOpen_seqWithTop hℰ hA hx hE_ hα
    have hpm : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) m =
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i := by
      rw [← gsf_eq_prefixMin_on_interval μ hE_ m hm, heq]
    have hlo : (psiL E_ μ i).1 ≤ m.1 := Fin.le_iff_val_le_val.mp (psiL_le_of_eq hpm)
    have hhi : m.1 + 1 ≤ (psiR E_ μ i).1 + 1 :=
      Nat.add_le_add_right (Fin.le_iff_val_le_val.mp (le_psiR_of_eq hpm)) 1
    exact ⟨(monotone_seqWithTop hE_ hlo).trans hm.1,
      lt_of_lt_of_le hm.2 (monotone_seqWithTop hE_ hhi)⟩
  · intro hα
    exact ⟨nonneg_of_mem_halfOpen_psi hA hx E_ (psiL E_ μ i).2 hα,
      gsf_eq_on_psi_interval hℰ hA μ hx hE_ i hα⟩

end OptimalPsiIntervals

/-! ### Adjacent-Step Endpoint Relations for `psiL` and `psiR` -/

section PsiStepJumps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At a strict downward step `prefixMinReal ... (i + 1) < prefixMinReal ... i`,
`(psiR E_ μ i).1 + 1 = (psiL E_ μ ⟨i.1 + 1, hi⟩).1`. -/
theorem psiR_add_one_eq_psiL_succ {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ)
    {i : Fin κ} (hi : i.1 + 1 < κ)
    (hlt : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) ⟨i.1 + 1, hi⟩ <
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i) :
    (psiR E_ μ i).1 + 1 = (psiL E_ μ ⟨i.1 + 1, hi⟩).1 := by
  let i' : Fin κ := ⟨i.1 + 1, hi⟩
  have hR : psiR E_ μ i = i := by
    refine le_antisymm ?_ (le_psiR E_ μ i)
    by_contra hnot
    rw [not_le] at hnot
    have hle : i' ≤ psiR E_ μ i := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hnot)
    have hcontra : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i ≤
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i' :=
      (prefixMinReal_psiR E_ μ i).symm.trans_le (antitone_prefixMinReal _ hle)
    exact hlt.not_ge hcontra
  have hL : psiL E_ μ i' = i' := by
    refine le_antisymm (psiL_le E_ μ i') ?_
    by_contra hnot
    rw [not_le] at hnot
    have hle : psiL E_ μ i' ≤ i := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hnot)
    have hcontra : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i ≤
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i' :=
      (antitone_prefixMinReal _ hle).trans_eq (prefixMinReal_psiL E_ μ i')
    exact hlt.not_ge hcontra
  rw [hR, hL]

/-- At a strict downward step `prefixMinReal ... (i + 1) < prefixMinReal ... i`, both
`psiR i + 1 = psiL (i + 1)` and the maximal constant-value interval equals
`[A(x | E_{psiL i}), A(x | E_{psiL (i + 1)}))`. -/
theorem psi_strict_right_succ {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) {i : Fin κ} (hi : i.1 + 1 < κ)
    (hlt : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) ⟨i.1 + 1, hi⟩ <
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i) :
    (psiR E_ μ i).1 + 1 = (psiL E_ μ ⟨i.1 + 1, hi⟩).1 ∧
      {α : ℝ | 0 ≤ α ∧ gsf ℰ A μ x α = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i} =
        halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) (psiL E_ μ i).1)
          (seqWithTop (fun k ↦ A (E_ k).1 x) (psiL E_ μ ⟨i.1 + 1, hi⟩).1) := by
  have hidx := psiR_add_one_eq_psiL_succ E_ μ hi hlt
  refine ⟨hidx, ?_⟩
  rw [setOf_gsf_eq_prefixMin_eq_halfOpen_psi hℰ hA μ hx hE_ i, hidx]

/-- At an equal step `prefixMinReal ... i = prefixMinReal ... (i + 1)`,
`psiL E_ μ i = psiL E_ μ ⟨i.1 + 1, hi⟩`. -/
theorem psiL_eq_succ_of_eq {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ)
    {i : Fin κ} (hi : i.1 + 1 < κ)
    (heq : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i =
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) ⟨i.1 + 1, hi⟩) :
    psiL E_ μ i = psiL E_ μ ⟨i.1 + 1, hi⟩ :=
  (psiL_eq_iff E_ μ).mp heq

/-- At a strict downward step `prefixMinReal ... i < prefixMinReal ... (i - 1)`,
`(psiL E_ μ i).1 = (psiR E_ μ ⟨i.1 - 1, _⟩).1 + 1`. -/
theorem psiL_eq_psiR_pred_add_one {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ)
    {i : Fin κ} (hi : 0 < i.1)
    (hlt : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i <
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
        ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩) :
    (psiL E_ μ i).1 =
      (psiR E_ μ ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩).1 + 1 := by
  let i' : Fin κ := ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩
  have hL : psiL E_ μ i = i := by
    refine le_antisymm (psiL_le E_ μ i) ?_
    by_contra hnot
    rw [not_le] at hnot
    have hle : psiL E_ μ i ≤ i' := Fin.le_iff_val_le_val.mpr (by
      have h1 : (psiL E_ μ i).1 < i.1 := Fin.lt_def.mp hnot
      have hi' : i'.1 = i.1 - 1 := rfl
      omega)
    have hcontra : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i' ≤
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i :=
      (antitone_prefixMinReal _ hle).trans_eq (prefixMinReal_psiL E_ μ i)
    exact hlt.not_ge hcontra
  have hR : psiR E_ μ i' = i' := by
    refine le_antisymm ?_ (le_psiR E_ μ i')
    by_contra hnot
    rw [not_le] at hnot
    have hle : i ≤ psiR E_ μ i' := Fin.le_iff_val_le_val.mpr (by
      have h1 : i'.1 < (psiR E_ μ i').1 := Fin.lt_def.mp hnot
      have hi' : i'.1 = i.1 - 1 := rfl
      omega)
    have hcontra : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i' ≤
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i :=
      (prefixMinReal_psiR E_ μ i').symm.trans_le (antitone_prefixMinReal _ hle)
    exact hlt.not_ge hcontra
  rw [hL, hR]
  exact (Nat.sub_add_cancel hi).symm

/-- At a strict downward step `prefixMinReal ... i < prefixMinReal ... (i - 1)`, both
`psiL i = psiR (i - 1) + 1` and the maximal constant-value interval equals
`[A(x | E_{psiR (i - 1) + 1}), A(x | E_{psiR i + 1}))`. -/
theorem psi_strict_left_pred {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) {i : Fin κ} (hi : 0 < i.1)
    (hlt : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i <
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
        ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩) :
    (psiL E_ μ i).1 =
        (psiR E_ μ ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩).1 + 1 ∧
      {α : ℝ | 0 ≤ α ∧ gsf ℰ A μ x α = prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i} =
        halfOpen
          (seqWithTop (fun k ↦ A (E_ k).1 x)
            ((psiR E_ μ ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩).1 + 1))
          (seqWithTop (fun k ↦ A (E_ k).1 x) ((psiR E_ μ i).1 + 1)) := by
  have hidx := psiL_eq_psiR_pred_add_one E_ μ hi hlt
  refine ⟨hidx, ?_⟩
  rw [setOf_gsf_eq_prefixMin_eq_halfOpen_psi hℰ hA μ hx hE_ i, hidx]

/-- At an equal step `prefixMinReal ... (i - 1) = prefixMinReal ... i`,
`psiR E_ μ ⟨i.1 - 1, _⟩ = psiR E_ μ i`. -/
theorem psiR_eq_pred_of_eq {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) (μ : Finset ι → ℝ)
    {i : Fin κ} (hi : 0 < i.1)
    (heq : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
        ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ =
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i) :
    psiR E_ μ ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ = psiR E_ μ i :=
  (psiR_eq_iff E_ μ).mp heq

end PsiStepJumps

/-! ### Reduced Step-Function Decompositions via `psiL` and `psiR` -/

section ReducedPsiDecompositions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma prefixMinReal_last_eq_zero_psi {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ) {κ : ℕ} [NeZero κ]
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}) :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ)
      ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ = 0 := by
  refine le_antisymm ?_ ((le_prefixMinReal_iff _).mpr fun k _ ↦
    hμ.nonneg (mem_complCollection_iff.mpr (by simp)))
  let iu := E_.symm ⟨Finset.univ, hℰ.univ_mem⟩
  have hiu : iu ≤ ⟨κ - 1, Nat.sub_lt (NeZero.pos κ) zero_lt_one⟩ :=
    Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt iu.2)
  have hle := prefixMinReal_le (fun k ↦ μ (E_ k).1ᶜ) hiu
  have heq : (E_ iu).1 = Finset.univ := by simp [iu]
  rw [heq, Finset.compl_univ, hμ.map_empty] at hle
  exact hle

private lemma val_pos_of_mem_halfOpen_psiL {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) {i : Fin (κ - 1)} {α : ℝ}
    (hα : α ∈ halfOpen
      (seqWithTop (fun k ↦ A (E_ k).1 x)
        (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)
      (seqWithTop (fun k ↦ A (E_ k).1 x)
        (psiL E_ μ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1)) :
    prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ <
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ ∧
      psiR E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ =
        ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ ∧
      gsf ℰ A μ x α =
        μ (E_ (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1ᶜ := by
  let i0 : Fin κ := ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩
  let i1 : Fin κ := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
  have hle : i0 ≤ i1 := Fin.le_iff_val_le_val.mpr (Nat.le_succ i.1)
  have hne : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i0 ≠
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i1 := by
    intro heq
    have hL := (psiL_eq_iff E_ μ (a := i0) (b := i1)).mp heq
    rw [hL] at hα
    exact (lt_of_le_of_lt hα.1 hα.2).false
  have hlt : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i1 <
      prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i0 :=
    lt_of_le_of_ne (antitone_prefixMinReal _ hle) hne.symm
  have hidx := psiR_add_one_eq_psiL_succ E_ μ (i := i0) (Nat.add_lt_of_lt_sub i.2) hlt
  have hR : psiR E_ μ i0 = i0 := by
    refine le_antisymm ?_ (le_psiR E_ μ i0)
    by_contra hnot
    rw [not_le] at hnot
    have hle' : i1 ≤ psiR E_ μ i0 := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hnot)
    have hcontra : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i0 ≤
        prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i1 :=
      (prefixMinReal_psiR E_ μ i0).symm.trans_le (antitone_prefixMinReal _ hle')
    exact hlt.not_ge hcontra
  have hmem : α ∈ halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) (psiL E_ μ i0).1)
      (seqWithTop (fun k ↦ A (E_ k).1 x) ((psiR E_ μ i0).1 + 1)) := by
    change α ∈ halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) (psiL E_ μ i0).1)
      (seqWithTop (fun k ↦ A (E_ k).1 x) (psiL E_ μ i1).1) at hα
    rwa [hidx]
  have hgsf := gsf_eq_on_psi_interval hℰ hA μ hx hE_ i0 hmem
  rw [← mu_E_psiL_eq_prefixMinReal E_ μ i0] at hgsf
  exact ⟨hlt, hR, hgsf⟩

/-- Reduced step-function decomposition of `gsf` over the intervals
`[A(x | E_{psiL i}), A(x | E_{psiL (i + 1)}))` for `x ≥ 0` and `α ≥ 0`. -/
theorem gsf_eq_sum_psiL {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ i : Fin (κ - 1),
      μ (E_ (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1ᶜ *
        (halfOpen
          (seqWithTop (fun k ↦ A (E_ k).1 x)
            (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)
          (seqWithTop (fun k ↦ A (E_ k).1 x)
            (psiL E_ μ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1)).indicator
            (fun _ ↦ (1 : ℝ)) α := by
  have hκ_pos : 0 < κ := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  have : NeZero κ := ⟨hκ_pos.ne'⟩
  let gA := fun k : Fin κ ↦ A (E_ k).1 x
  let gμ := fun k : Fin κ ↦ μ (E_ k).1ᶜ
  obtain ⟨l, hl⟩ := exists_mem_halfOpen_seqWithTop hℰ hA hx hE_ hα
  have hgsf_l : gsf ℰ A μ x α = prefixMinReal gμ l := gsf_eq_prefixMin_on_interval μ hE_ l hl
  have hnonneg : 0 ≤ prefixMinReal gμ l := (le_prefixMinReal_iff gμ).mpr fun k _ ↦
    hμ.nonneg (mem_complCollection_iff.mpr (by simp))
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [hgsf_l, ← h0]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hmem : α ∈ halfOpen
        (seqWithTop gA (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)
        (seqWithTop gA (psiL E_ μ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1)
    · have ⟨_, _, hgsf_i⟩ := val_pos_of_mem_halfOpen_psiL hℰ hA μ hx hE_ hmem
      have hmu0 : μ (E_ (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1ᶜ = 0 := by
        linarith
      rw [hmu0, zero_mul]
    · rw [Set.indicator_of_notMem hmem, mul_zero]
  · let k₁ := psiR E_ μ l
    have hk₁_lt_last : k₁.1 < κ - 1 := by
      by_contra hge
      rw [not_lt] at hge
      have hlast : k₁ = ⟨κ - 1, Nat.sub_lt hκ_pos zero_lt_one⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt k₁.2) hge)
      have hcontra : prefixMinReal gμ l = 0 := by
        rw [← prefixMinReal_psiR E_ μ l]
        change prefixMinReal gμ k₁ = 0
        rw [hlast, prefixMinReal_last_eq_zero_psi hℰ hμ E_]
      linarith
    let i₀ : Fin (κ - 1) := ⟨k₁.1, hk₁_lt_last⟩
    have hi₀_eq : (⟨i₀.1, lt_of_lt_of_le i₀.2 (Nat.sub_le _ _)⟩ : Fin κ) = k₁ := by
      ext; rfl
    have hlt_succ : prefixMinReal gμ ⟨i₀.1 + 1, Nat.add_lt_of_lt_sub i₀.2⟩ <
        prefixMinReal gμ k₁ := by
      refine lt_of_le_of_ne (antitone_prefixMinReal gμ (Fin.le_iff_val_le_val.mpr (by
        dsimp [i₀]; omega))) ?_
      intro heq
      have hle : ⟨i₀.1 + 1, Nat.add_lt_of_lt_sub i₀.2⟩ ≤ k₁ :=
        le_psiR_of_eq (heq.trans (prefixMinReal_psiR E_ μ l))
      have hval := Fin.le_iff_val_le_val.mp hle
      dsimp [i₀] at hval
      omega
    have hidx := psiR_add_one_eq_psiL_succ E_ μ (Nat.add_lt_of_lt_sub i₀.2) hlt_succ
    have hi₀_mem : α ∈ halfOpen
        (seqWithTop gA (psiL E_ μ ⟨i₀.1, lt_of_lt_of_le i₀.2 (Nat.sub_le _ _)⟩).1)
        (seqWithTop gA (psiL E_ μ ⟨i₀.1 + 1, Nat.add_lt_of_lt_sub i₀.2⟩).1) := by
      have hα_psi : α ∈ halfOpen (seqWithTop gA (psiL E_ μ l).1)
          (seqWithTop gA ((psiR E_ μ l).1 + 1)) := by
        rw [← setOf_gsf_eq_prefixMin_eq_halfOpen_psi hℰ hA μ hx hE_ l]
        exact ⟨hα, hgsf_l⟩
      rw [hi₀_eq, psiL_psiR, ← hidx, psiR_psiR]
      exact hα_psi
    symm
    rw [Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hi₀_mem, mul_one, hi₀_eq, psiL_psiR,
        mu_E_psiL_eq_prefixMinReal E_ μ l, hgsf_l]
    · intro i _ hine
      by_cases hmem : α ∈ halfOpen
          (seqWithTop gA (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)
          (seqWithTop gA (psiL E_ μ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1)
      · have ⟨_, hR_i, hgsf_i⟩ := val_pos_of_mem_halfOpen_psiL hℰ hA μ hx hE_ hmem
        have hpm_eq : prefixMinReal gμ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ =
            prefixMinReal gμ l := by
          rw [← mu_E_psiL_eq_prefixMinReal E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩,
            ← hgsf_i, hgsf_l]
        have hR_eq : (⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ : Fin κ) = k₁ := by
          rw [← hR_i]
          exact (psiR_eq_iff E_ μ).mp hpm_eq
        exfalso
        apply hine
        ext
        have := congrArg Fin.val hR_eq
        dsimp [i₀] at this ⊢
        exact this
      · rw [Set.indicator_of_notMem hmem, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

private lemma val_pos_of_mem_halfOpen_psiR {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {κ : ℕ} {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}}
    (hE_ : IsNondecSetEnum ℰ A x E_) {i : Fin (κ - 1)} {α : ℝ}
    (hα : α ∈ halfOpen
      (seqWithTop (fun k ↦ A (E_ k).1 x)
        (if hi : 0 < i.1 then
          (psiR E_ μ ⟨i.1 - 1,
            Nat.lt_trans (Nat.sub_lt hi zero_lt_one)
              (lt_of_lt_of_le i.2 (Nat.sub_le _ _))⟩).1 + 1
        else 0))
      (seqWithTop (fun k ↦ A (E_ k).1 x)
        ((psiR E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 + 1))) :
    psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ =
        ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ ∧
      gsf ℰ A μ x α =
        μ (E_ (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1ᶜ := by
  have hκ_pos : 0 < κ := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  have : NeZero κ := ⟨hκ_pos.ne'⟩
  let i0 : Fin κ := ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩
  have hL_and_mem : psiL E_ μ i0 = i0 ∧
      α ∈ halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) (psiL E_ μ i0).1)
        (seqWithTop (fun k ↦ A (E_ k).1 x) ((psiR E_ μ i0).1 + 1)) := by
    by_cases hi : 0 < i.1
    · simp only [hi, ↓reduceDIte] at hα
      let ip : Fin κ := ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) i0.2⟩
      have hle : ip ≤ i0 := Fin.le_iff_val_le_val.mpr (Nat.sub_le i.1 1)
      have hne : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) ip ≠
          prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i0 := by
        intro heq
        have hR := (psiR_eq_iff E_ μ (a := ip) (b := i0)).mp heq
        rw [hR] at hα
        exact (lt_of_le_of_lt hα.1 hα.2).false
      have hlt : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i0 <
          prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) ip :=
        lt_of_le_of_ne (antitone_prefixMinReal _ hle) hne.symm
      have hidx := psiL_eq_psiR_pred_add_one E_ μ (show 0 < i0.1 from hi) hlt
      have hL : psiL E_ μ i0 = i0 := by
        refine le_antisymm (psiL_le E_ μ i0) ?_
        by_contra hnot
        rw [not_le] at hnot
        have hle' : psiL E_ μ i0 ≤ ip := Fin.le_iff_val_le_val.mpr (by
          have h1 : (psiL E_ μ i0).1 < i0.1 := Fin.lt_def.mp hnot
          have hip : ip.1 = i0.1 - 1 := rfl
          omega)
        have hcontra : prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) ip ≤
            prefixMinReal (fun k ↦ μ (E_ k).1ᶜ) i0 :=
          (antitone_prefixMinReal _ hle').trans_eq (prefixMinReal_psiL E_ μ i0)
        exact hlt.not_ge hcontra
      refine ⟨hL, ?_⟩
      change α ∈ halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) ((psiR E_ μ ip).1 + 1))
        (seqWithTop (fun k ↦ A (E_ k).1 x) ((psiR E_ μ i0).1 + 1)) at hα
      have hidx' : (psiL E_ μ i0).1 = (psiR E_ μ ip).1 + 1 := hidx
      rwa [hidx']
    · simp only [hi, ↓reduceDIte] at hα
      have hz : i0 = 0 := Fin.ext (Nat.eq_zero_of_not_pos hi)
      have hL : psiL E_ μ i0 = i0 := by rw [hz, psiL_zero]
      refine ⟨hL, ?_⟩
      rw [hL]
      change α ∈ halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) 0)
        (seqWithTop (fun k ↦ A (E_ k).1 x) ((psiR E_ μ i0).1 + 1)) at hα
      have hi0_val : i0.1 = 0 := Nat.eq_zero_of_not_pos hi
      rwa [hi0_val]
  have hgsf := gsf_eq_on_psi_interval hℰ hA μ hx hE_ i0 hL_and_mem.2
  rw [← mu_E_psiL_eq_prefixMinReal E_ μ i0] at hgsf
  exact ⟨hL_and_mem.1, hgsf⟩

/-- Reduced step-function decomposition of `gsf` using `psiR` right endpoints (starting at index
`0` for `i = 0`) for `x ≥ 0` and `α ≥ 0`. -/
theorem gsf_eq_sum_psiR {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ i : Fin (κ - 1),
      μ (E_ (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1ᶜ *
        (halfOpen
          (seqWithTop (fun k ↦ A (E_ k).1 x)
            (if hi : 0 < i.1 then
              (psiR E_ μ ⟨i.1 - 1,
                Nat.lt_trans (Nat.sub_lt hi zero_lt_one)
                  (lt_of_lt_of_le i.2 (Nat.sub_le _ _))⟩).1 + 1
            else 0))
          (seqWithTop (fun k ↦ A (E_ k).1 x)
            ((psiR E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 + 1))).indicator
            (fun _ ↦ (1 : ℝ)) α := by
  have hκ_pos : 0 < κ := (E_.symm ⟨∅, hℰ.empty_mem⟩).pos
  have : NeZero κ := ⟨hκ_pos.ne'⟩
  let gA := fun k : Fin κ ↦ A (E_ k).1 x
  let gμ := fun k : Fin κ ↦ μ (E_ k).1ᶜ
  obtain ⟨l, hl⟩ := exists_mem_halfOpen_seqWithTop hℰ hA hx hE_ hα
  have hgsf_l : gsf ℰ A μ x α = prefixMinReal gμ l := gsf_eq_prefixMin_on_interval μ hE_ l hl
  have hnonneg : 0 ≤ prefixMinReal gμ l := (le_prefixMinReal_iff gμ).mpr fun k _ ↦
    hμ.nonneg (mem_complCollection_iff.mpr (by simp))
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [hgsf_l, ← h0]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hmem : α ∈ halfOpen
        (seqWithTop gA
          (if hi : 0 < i.1 then
            (psiR E_ μ ⟨i.1 - 1,
              Nat.lt_trans (Nat.sub_lt hi zero_lt_one)
                (lt_of_lt_of_le i.2 (Nat.sub_le _ _))⟩).1 + 1
          else 0))
        (seqWithTop gA ((psiR E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 + 1))
    · have ⟨_, hgsf_i⟩ := val_pos_of_mem_halfOpen_psiR hℰ hA μ hx hE_ hmem
      have hmu0 : μ (E_ (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1ᶜ = 0 := by
        linarith
      rw [hmu0, zero_mul]
    · rw [Set.indicator_of_notMem hmem, mul_zero]
  · let k₀ := psiL E_ μ l
    have hk₀_lt_last : k₀.1 < κ - 1 := by
      by_contra hge
      rw [not_lt] at hge
      have hlast : k₀ = ⟨κ - 1, Nat.sub_lt hκ_pos zero_lt_one⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt k₀.2) hge)
      have hcontra : prefixMinReal gμ l = 0 := by
        rw [← prefixMinReal_psiL E_ μ l]
        change prefixMinReal gμ k₀ = 0
        rw [hlast, prefixMinReal_last_eq_zero_psi hℰ hμ E_]
      linarith
    let i₀ : Fin (κ - 1) := ⟨k₀.1, hk₀_lt_last⟩
    have hi₀_eq : (⟨i₀.1, lt_of_lt_of_le i₀.2 (Nat.sub_le _ _)⟩ : Fin κ) = k₀ := by
      ext; rfl
    have hα_psi : α ∈ halfOpen (seqWithTop gA (psiL E_ μ l).1)
        (seqWithTop gA ((psiR E_ μ l).1 + 1)) := by
      rw [← setOf_gsf_eq_prefixMin_eq_halfOpen_psi hℰ hA μ hx hE_ l]
      exact ⟨hα, hgsf_l⟩
    have hi₀_mem : α ∈ halfOpen
        (seqWithTop gA
          (if hi : 0 < i₀.1 then
            (psiR E_ μ ⟨i₀.1 - 1,
              Nat.lt_trans (Nat.sub_lt hi zero_lt_one)
                (lt_of_lt_of_le i₀.2 (Nat.sub_le _ _))⟩).1 + 1
          else 0))
        (seqWithTop gA ((psiR E_ μ ⟨i₀.1, lt_of_lt_of_le i₀.2 (Nat.sub_le _ _)⟩).1 + 1)) := by
      rw [hi₀_eq, psiR_psiL]
      by_cases hi : 0 < i₀.1
      · simp only [hi, ↓reduceDIte]
        have hlt_pred : prefixMinReal gμ k₀ <
            prefixMinReal gμ ⟨k₀.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) k₀.2⟩ := by
          refine lt_of_le_of_ne (antitone_prefixMinReal gμ (Fin.le_iff_val_le_val.mpr
            (Nat.sub_le k₀.1 1))) ?_
          intro heq
          have hle : k₀ ≤ ⟨k₀.1 - 1, Nat.lt_trans (Nat.sub_lt hi zero_lt_one) k₀.2⟩ :=
            psiL_le_of_eq (heq.symm.trans (prefixMinReal_psiL E_ μ l))
          have hval := Fin.le_iff_val_le_val.mp hle
          dsimp at hval
          have : 0 < k₀.1 := hi
          omega
        have hidx := psiL_eq_psiR_pred_add_one E_ μ (show 0 < k₀.1 from hi) hlt_pred
        rw [psiL_psiL] at hidx
        change α ∈ halfOpen
          (seqWithTop gA ((psiR E_ μ ⟨k₀.1 - 1,
            Nat.lt_trans (Nat.sub_lt hi zero_lt_one) k₀.2⟩).1 + 1))
          (seqWithTop gA ((psiR E_ μ l).1 + 1))
        rwa [← hidx]
      · simp only [hi, ↓reduceDIte]
        have hk₀0 : (psiL E_ μ l).1 = 0 := Nat.eq_zero_of_not_pos hi
        rwa [← hk₀0]
    symm
    rw [Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hi₀_mem, mul_one, hi₀_eq, psiL_psiL,
        mu_E_psiL_eq_prefixMinReal E_ μ l, hgsf_l]
    · intro i _ hine
      by_cases hmem : α ∈ halfOpen
          (seqWithTop gA
            (if hi : 0 < i.1 then
              (psiR E_ μ ⟨i.1 - 1,
                Nat.lt_trans (Nat.sub_lt hi zero_lt_one)
                  (lt_of_lt_of_le i.2 (Nat.sub_le _ _))⟩).1 + 1
            else 0))
          (seqWithTop gA ((psiR E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 + 1))
      · have ⟨hL_i, hgsf_i⟩ := val_pos_of_mem_halfOpen_psiR hℰ hA μ hx hE_ hmem
        have hpm_eq : prefixMinReal gμ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ =
            prefixMinReal gμ l := by
          rw [← mu_E_psiL_eq_prefixMinReal E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩,
            ← hgsf_i, hgsf_l]
        have hL_eq : (⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ : Fin κ) = k₀ := by
          rw [← hL_i]
          exact (psiL_eq_iff E_ μ).mp hpm_eq
        exfalso
        apply hine
        ext
        have := congrArg Fin.val hL_eq
        dsimp [i₀] at this ⊢
        exact this
      · rw [Set.indicator_of_notMem hmem, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- Reduced step-function decomposition of `gsf` combining `idxMap` measure weights with `psiL`
interval endpoints for `x ≥ 0` and `α ≥ 0`. -/
theorem gsf_eq_sum_idxMap_psiL {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ i : Fin (κ - 1),
      μ (F_ (idxMap E_ F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1 *
        (halfOpen
          (seqWithTop (fun k ↦ A (E_ k).1 x)
            (psiL E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1)
          (seqWithTop (fun k ↦ A (E_ k).1 x)
            (psiL E_ μ ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩).1)).indicator
            (fun _ ↦ (1 : ℝ)) α := by
  rw [gsf_eq_sum_psiL hℰ hA hμ hx hE_ hα]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mu_E_psiL_eq_mu_F_idxMap E_ hF_]

/-- Reduced step-function decomposition of `gsf` combining `idxMap` measure weights with `psiR`
interval endpoints (starting at index `0` for `i = 0`) for `x ≥ 0` and `α ≥ 0`. -/
theorem gsf_eq_sum_idxMap_psiR {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    {E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ}} (hE_ : IsNondecSetEnum ℰ A x E_)
    {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α = ∑ i : Fin (κ - 1),
      μ (F_ (idxMap E_ F_ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)).1 *
        (halfOpen
          (seqWithTop (fun k ↦ A (E_ k).1 x)
            (if hi : 0 < i.1 then
              (psiR E_ μ ⟨i.1 - 1,
                Nat.lt_trans (Nat.sub_lt hi zero_lt_one)
                  (lt_of_lt_of_le i.2 (Nat.sub_le _ _))⟩).1 + 1
            else 0))
          (seqWithTop (fun k ↦ A (E_ k).1 x)
            ((psiR E_ μ ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1 + 1))).indicator
            (fun _ ↦ (1 : ℝ)) α := by
  rw [gsf_eq_sum_psiR hℰ hA hμ hx hE_ hα]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mu_E_psiL_eq_mu_F_idxMap E_ hF_]

end ReducedPsiDecompositions

/-! ### Integral Equivalence and Generalized Choquet Integral Equality -/

section IntegralEquivalence

/-- Two tuples `(ℰ₁, A₁, μ₁, x₁)` and `(ℰ₂, A₂, μ₂, x₂)` are integral-equivalent if their
generalized survival functions coincide on `[0, +∞)`. -/
def IsIntegralEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ℰ₁ : Finset (Finset ι₁)) (A₁ : Finset ι₁ → (ι₁ → ℝ) → ℝ)
    (μ₁ : Finset ι₁ → ℝ) (x₁ : ι₁ → ℝ)
    (ℰ₂ : Finset (Finset ι₂)) (A₂ : Finset ι₂ → (ι₂ → ℝ) → ℝ)
    (μ₂ : Finset ι₂ → ℝ) (x₂ : ι₂ → ℝ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → gsf ℰ₁ A₁ μ₁ x₁ α = gsf ℰ₂ A₂ μ₂ x₂ α

/-- Definitional unfolding of `IsIntegralEquiv`. -/
theorem isIntegralEquiv_def {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (ℰ₁ : Finset (Finset ι₁)) (A₁ : Finset ι₁ → (ι₁ → ℝ) → ℝ)
    (μ₁ : Finset ι₁ → ℝ) (x₁ : ι₁ → ℝ)
    (ℰ₂ : Finset (Finset ι₂)) (A₂ : Finset ι₂ → (ι₂ → ℝ) → ℝ)
    (μ₂ : Finset ι₂ → ℝ) (x₂ : ι₂ → ℝ) :
    IsIntegralEquiv ℰ₁ A₁ μ₁ x₁ ℰ₂ A₂ μ₂ x₂ =
      (∀ α : ℝ, 0 ≤ α → gsf ℰ₁ A₁ μ₁ x₁ α = gsf ℰ₂ A₂ μ₂ x₂ α) := rfl

/-- Characterization of `IsIntegralEquiv`. -/
@[simp, grind =]
theorem isIntegralEquiv_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {ℰ₁ : Finset (Finset ι₁)} {A₁ : Finset ι₁ → (ι₁ → ℝ) → ℝ}
    {μ₁ : Finset ι₁ → ℝ} {x₁ : ι₁ → ℝ}
    {ℰ₂ : Finset (Finset ι₂)} {A₂ : Finset ι₂ → (ι₂ → ℝ) → ℝ}
    {μ₂ : Finset ι₂ → ℝ} {x₂ : ι₂ → ℝ} :
    IsIntegralEquiv ℰ₁ A₁ μ₁ x₁ ℰ₂ A₂ μ₂ x₂ ↔
      ∀ α : ℝ, 0 ≤ α → gsf ℰ₁ A₁ μ₁ x₁ α = gsf ℰ₂ A₂ μ₂ x₂ α := Iff.rfl

/-- Reflexivity of `IsIntegralEquiv`. -/
theorem IsIntegralEquiv.refl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ)
    (μ : Finset ι → ℝ) (x : ι → ℝ) :
    IsIntegralEquiv ℰ A μ x ℰ A μ x :=
  fun _ _ ↦ rfl

/-- Symmetry of `IsIntegralEquiv`. -/
theorem IsIntegralEquiv.symm {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {ℰ₁ : Finset (Finset ι₁)} {A₁ : Finset ι₁ → (ι₁ → ℝ) → ℝ}
    {μ₁ : Finset ι₁ → ℝ} {x₁ : ι₁ → ℝ}
    {ℰ₂ : Finset (Finset ι₂)} {A₂ : Finset ι₂ → (ι₂ → ℝ) → ℝ}
    {μ₂ : Finset ι₂ → ℝ} {x₂ : ι₂ → ℝ}
    (h : IsIntegralEquiv ℰ₁ A₁ μ₁ x₁ ℰ₂ A₂ μ₂ x₂) :
    IsIntegralEquiv ℰ₂ A₂ μ₂ x₂ ℰ₁ A₁ μ₁ x₁ :=
  fun α hα ↦ (h α hα).symm

/-- Transitivity of `IsIntegralEquiv`. -/
theorem IsIntegralEquiv.trans {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {ℰ₁ : Finset (Finset ι₁)} {A₁ : Finset ι₁ → (ι₁ → ℝ) → ℝ}
    {μ₁ : Finset ι₁ → ℝ} {x₁ : ι₁ → ℝ}
    {ℰ₂ : Finset (Finset ι₂)} {A₂ : Finset ι₂ → (ι₂ → ℝ) → ℝ}
    {μ₂ : Finset ι₂ → ℝ} {x₂ : ι₂ → ℝ}
    {ℰ₃ : Finset (Finset ι₃)} {A₃ : Finset ι₃ → (ι₃ → ℝ) → ℝ}
    {μ₃ : Finset ι₃ → ℝ} {x₃ : ι₃ → ℝ}
    (h₁₂ : IsIntegralEquiv ℰ₁ A₁ μ₁ x₁ ℰ₂ A₂ μ₂ x₂)
    (h₂₃ : IsIntegralEquiv ℰ₂ A₂ μ₂ x₂ ℰ₃ A₃ μ₃ x₃) :
    IsIntegralEquiv ℰ₁ A₁ μ₁ x₁ ℰ₃ A₃ μ₃ x₃ :=
  fun α hα ↦ (h₁₂ α hα).trans (h₂₃ α hα)

private lemma eq_of_halfOpen_eq_of_lt {a₁ b₁ a₂ b₂ : WithTop ℝ}
    (ha₁ : a₁ ≠ ⊤) (ha₂ : a₂ ≠ ⊤) (hlt₁ : a₁ < b₁)
    (heq : halfOpen a₁ b₁ = halfOpen a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.mp ha₁
  obtain ⟨r₂, hr₂⟩ := WithTop.ne_top_iff_exists.mp ha₂
  have hr₁_mem : r₁ ∈ halfOpen a₁ b₁ := ⟨hr₁.symm.le, hr₁.symm ▸ hlt₁⟩
  have hr₁_mem2 : r₁ ∈ halfOpen a₂ b₂ := heq ▸ hr₁_mem
  have hlt₂ : a₂ < b₂ := lt_of_le_of_lt hr₁_mem2.1 hr₁_mem2.2
  have hr₂_mem : r₂ ∈ halfOpen a₂ b₂ := ⟨hr₂.symm.le, hr₂.symm ▸ hlt₂⟩
  have hr₂_mem1 : r₂ ∈ halfOpen a₁ b₁ := heq ▸ hr₂_mem
  have ha : a₁ = a₂ := le_antisymm (hr₂.symm ▸ hr₂_mem1.1) (hr₁.symm ▸ hr₁_mem2.1)
  have hb : b₁ = b₂ := by
    rcases lt_trichotomy b₁ b₂ with hlt | heqb | hgt
    · have hb₁_ne : b₁ ≠ ⊤ := hlt.ne_top
      obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hb₁_ne
      have hs₁_mem2 : s₁ ∈ halfOpen a₂ b₂ :=
        ⟨ha ▸ (hs₁.symm ▸ hlt₁.le), hs₁.symm ▸ hlt⟩
      have hs₁_mem1 : s₁ ∈ halfOpen a₁ b₁ := heq ▸ hs₁_mem2
      exact absurd (hs₁ ▸ hs₁_mem1.2) (lt_irrefl _)
    · exact heqb
    · have hb₂_ne : b₂ ≠ ⊤ := hgt.ne_top
      obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hb₂_ne
      have hs₂_mem1 : s₂ ∈ halfOpen a₁ b₁ :=
        ⟨ha.symm ▸ (hs₂.symm ▸ hlt₂.le), hs₂.symm ▸ hgt⟩
      have hs₂_mem2 : s₂ ∈ halfOpen a₂ b₂ := heq.symm ▸ hs₂_mem1
      exact absurd (hs₂ ▸ hs₂_mem2.2) (lt_irrefl _)
  exact ⟨ha, hb⟩

private lemma exists_mem_halfOpen_prefixMin_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {κ : ℕ}
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) {α : ℝ} (hα : 0 ≤ α) :
    ∃ j : Fin κ, α ∈ halfOpen (prefixMinLe (fun k ↦ A (F_ k).1ᶜ x) j.1)
      (prefixMinLt (fun k ↦ A (F_ k).1ᶜ x) j.1) := by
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
  obtain ⟨j, hj, _⟩ := existsUnique_mem_halfOpen_of_antitone (antitone_prefixMinLt g) hb0 hbm
  rw [prefixMinLt_succ] at hj
  exact ⟨j, hj⟩

/-- Necessary and sufficient condition for `IsIntegralEquiv` in terms of matching nonempty
`phiR`/`phiL` level intervals and measure values. -/
theorem isIntegralEquiv_iff_phi_intervals {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {ℰ₁ : Finset (Finset ι₁)} (hℰ₁ : IsCollection ℰ₁)
    {A₁ : Finset ι₁ → (ι₁ → ℝ) → ℝ} (hA₁ : IsFCA ℰ₁ A₁) (μ₁ : Finset ι₁ → ℝ)
    {x₁ : ι₁ → ℝ} (hx₁ : ∀ i, 0 ≤ x₁ i) {κ₁ : ℕ}
    {F₁_ : Fin κ₁ ≃ {F : Finset ι₁ // F ∈ complCollection ℰ₁}}
    (hF₁_ : IsNondecMeasEnum ℰ₁ μ₁ F₁_)
    {ℰ₂ : Finset (Finset ι₂)} (hℰ₂ : IsCollection ℰ₂)
    {A₂ : Finset ι₂ → (ι₂ → ℝ) → ℝ} (hA₂ : IsFCA ℰ₂ A₂) (μ₂ : Finset ι₂ → ℝ)
    {x₂ : ι₂ → ℝ} (hx₂ : ∀ i, 0 ≤ x₂ i) {κ₂ : ℕ}
    {F₂_ : Fin κ₂ ≃ {F : Finset ι₂ // F ∈ complCollection ℰ₂}}
    (hF₂_ : IsNondecMeasEnum ℰ₂ μ₂ F₂_) :
    IsIntegralEquiv ℰ₁ A₁ μ₁ x₁ ℰ₂ A₂ μ₂ x₂ ↔
      ∀ j : Fin κ₁,
        prefixMinLe (fun k ↦ A₁ (F₁_ k).1ᶜ x₁) (phiR μ₁ F₁_ j).1 <
          prefixMinLt (fun k ↦ A₁ (F₁_ k).1ᶜ x₁) (phiL μ₁ F₁_ j).1 →
        ∃ j' : Fin κ₂,
          μ₁ (F₁_ j).1 = μ₂ (F₂_ j').1 ∧
          prefixMinLe (fun k ↦ A₁ (F₁_ k).1ᶜ x₁) (phiR μ₁ F₁_ j).1 =
            prefixMinLe (fun k ↦ A₂ (F₂_ k).1ᶜ x₂) (phiR μ₂ F₂_ j').1 ∧
          prefixMinLt (fun k ↦ A₁ (F₁_ k).1ᶜ x₁) (phiL μ₁ F₁_ j).1 =
            prefixMinLt (fun k ↦ A₂ (F₂_ k).1ᶜ x₂) (phiL μ₂ F₂_ j').1 := by
  let g₁ := fun k : Fin κ₁ ↦ A₁ (F₁_ k).1ᶜ x₁
  let g₂ := fun k : Fin κ₂ ↦ A₂ (F₂_ k).1ᶜ x₂
  constructor
  · intro hEq j hlt
    obtain ⟨k₀, _, hk₀⟩ := exists_eq_prefixMinLe g₁ (phiR μ₁ F₁_ j)
    let a : ℝ := g₁ k₀
    have ha0 : 0 ≤ a := hA₁.apply_nonneg (mem_complCollection_iff.mp (F₁_ k₀).2) hx₁
    have ha_mem : a ∈ halfOpen (prefixMinLe g₁ (phiR μ₁ F₁_ j).1)
        (prefixMinLt g₁ (phiL μ₁ F₁_ j).1) := ⟨hk₀.le, hk₀ ▸ hlt⟩
    have hgsf1 : gsf ℰ₁ A₁ μ₁ x₁ a = μ₁ (F₁_ j).1 :=
      gsf_eq_on_phi_interval hℰ₁ hA₁ μ₁ hx₁ hF₁_ j ha_mem
    have hgsf2 : gsf ℰ₂ A₂ μ₂ x₂ a = μ₁ (F₁_ j).1 := (hEq a ha0).symm.trans hgsf1
    obtain ⟨j', hj'⟩ := exists_mem_halfOpen_prefixMin_aux hℰ₂ hA₂ hx₂ F₂_ ha0
    have hmu : μ₁ (F₁_ j).1 = μ₂ (F₂_ j').1 := by
      rw [← hgsf2, gsf_eq_meas_on_interval hℰ₂ hA₂ μ₂ hx₂ hF₂_ j' hj']
    have hset : halfOpen (prefixMinLe g₁ (phiR μ₁ F₁_ j).1) (prefixMinLt g₁ (phiL μ₁ F₁_ j).1) =
        halfOpen (prefixMinLe g₂ (phiR μ₂ F₂_ j').1) (prefixMinLt g₂ (phiL μ₂ F₂_ j').1) := by
      rw [← setOf_gsf_eq_mu_eq_halfOpen_phi hℰ₁ hA₁ μ₁ hx₁ hF₁_ j,
        ← setOf_gsf_eq_mu_eq_halfOpen_phi hℰ₂ hA₂ μ₂ hx₂ hF₂_ j']
      ext α
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hα, he⟩ ↦ ⟨hα, (hEq α hα).symm.trans (he.trans hmu)⟩,
        fun ⟨hα, he⟩ ↦ ⟨hα, (hEq α hα).trans (he.trans hmu.symm)⟩⟩
    obtain ⟨k₂, _, hk₂⟩ := exists_eq_prefixMinLe g₂ (phiR μ₂ F₂_ j')
    have h12 := eq_of_halfOpen_eq_of_lt (hk₀ ▸ WithTop.coe_ne_top) (hk₂ ▸ WithTop.coe_ne_top)
      hlt hset
    exact ⟨j', hmu, h12.1, h12.2⟩
  · intro hcond α hα
    obtain ⟨j, hj⟩ := exists_mem_halfOpen_prefixMin_aux hℰ₁ hA₁ hx₁ F₁_ hα
    have hj_mem : α ∈ halfOpen (prefixMinLe g₁ (phiR μ₁ F₁_ j).1)
        (prefixMinLt g₁ (phiL μ₁ F₁_ j).1) :=
      ⟨(antitone_prefixMinLe g₁ (Fin.le_iff_val_le_val.mp (le_phiR μ₁ F₁_ j))).trans hj.1,
        lt_of_lt_of_le hj.2
          (antitone_prefixMinLt g₁ (Fin.le_iff_val_le_val.mp (phiL_le μ₁ F₁_ j)))⟩
    have hlt : prefixMinLe g₁ (phiR μ₁ F₁_ j).1 < prefixMinLt g₁ (phiL μ₁ F₁_ j).1 :=
      lt_of_le_of_lt hj_mem.1 hj_mem.2
    obtain ⟨j', hmu, hL, hR⟩ := hcond j hlt
    have hj'_mem : α ∈ halfOpen (prefixMinLe g₂ (phiR μ₂ F₂_ j').1)
        (prefixMinLt g₂ (phiL μ₂ F₂_ j').1) := by
      rwa [← hL, ← hR]
    rw [gsf_eq_on_phi_interval hℰ₁ hA₁ μ₁ hx₁ hF₁_ j hj_mem,
      gsf_eq_on_phi_interval hℰ₂ hA₂ μ₂ hx₂ hF₂_ j' hj'_mem, hmu]

/-- Necessary and sufficient condition for `IsIntegralEquiv` in terms of matching nonempty
`psiL`/`psiR` constant-value intervals and prefix-minimum values. -/
theorem isIntegralEquiv_iff_psi_intervals {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {ℰ₁ : Finset (Finset ι₁)} (hℰ₁ : IsCollection ℰ₁)
    {A₁ : Finset ι₁ → (ι₁ → ℝ) → ℝ} (hA₁ : IsFCA ℰ₁ A₁) (μ₁ : Finset ι₁ → ℝ)
    {x₁ : ι₁ → ℝ} (hx₁ : ∀ i, 0 ≤ x₁ i) {κ₁ : ℕ}
    {E₁_ : Fin κ₁ ≃ {E : Finset ι₁ // E ∈ ℰ₁}} (hE₁_ : IsNondecSetEnum ℰ₁ A₁ x₁ E₁_)
    {ℰ₂ : Finset (Finset ι₂)} (hℰ₂ : IsCollection ℰ₂)
    {A₂ : Finset ι₂ → (ι₂ → ℝ) → ℝ} (hA₂ : IsFCA ℰ₂ A₂) (μ₂ : Finset ι₂ → ℝ)
    {x₂ : ι₂ → ℝ} (hx₂ : ∀ i, 0 ≤ x₂ i) {κ₂ : ℕ}
    {E₂_ : Fin κ₂ ≃ {E : Finset ι₂ // E ∈ ℰ₂}} (hE₂_ : IsNondecSetEnum ℰ₂ A₂ x₂ E₂_) :
    IsIntegralEquiv ℰ₁ A₁ μ₁ x₁ ℰ₂ A₂ μ₂ x₂ ↔
      ∀ i : Fin κ₁,
        seqWithTop (fun k ↦ A₁ (E₁_ k).1 x₁) (psiL E₁_ μ₁ i).1 <
          seqWithTop (fun k ↦ A₁ (E₁_ k).1 x₁) ((psiR E₁_ μ₁ i).1 + 1) →
        ∃ i' : Fin κ₂,
          μ₁ (E₁_ (psiL E₁_ μ₁ i)).1ᶜ = μ₂ (E₂_ (psiL E₂_ μ₂ i')).1ᶜ ∧
          A₁ (E₁_ (psiL E₁_ μ₁ i)).1 x₁ = A₂ (E₂_ (psiL E₂_ μ₂ i')).1 x₂ ∧
          seqWithTop (fun k ↦ A₁ (E₁_ k).1 x₁) ((psiR E₁_ μ₁ i).1 + 1) =
            seqWithTop (fun k ↦ A₂ (E₂_ k).1 x₂) ((psiR E₂_ μ₂ i').1 + 1) := by
  let gA₁ := fun k : Fin κ₁ ↦ A₁ (E₁_ k).1 x₁
  let gA₂ := fun k : Fin κ₂ ↦ A₂ (E₂_ k).1 x₂
  let gμ₁ := fun k : Fin κ₁ ↦ μ₁ (E₁_ k).1ᶜ
  let gμ₂ := fun k : Fin κ₂ ↦ μ₂ (E₂_ k).1ᶜ
  constructor
  · intro hEq i hlt
    let a : ℝ := gA₁ (psiL E₁_ μ₁ i)
    have ha0 : 0 ≤ a := hA₁.apply_nonneg (E₁_ _).2 hx₁
    have ha_seq : (a : WithTop ℝ) = seqWithTop gA₁ (psiL E₁_ μ₁ i).1 :=
      (seqWithTop_fin gA₁ (psiL E₁_ μ₁ i)).symm
    have ha_mem : a ∈ halfOpen (seqWithTop gA₁ (psiL E₁_ μ₁ i).1)
        (seqWithTop gA₁ ((psiR E₁_ μ₁ i).1 + 1)) := ⟨ha_seq.symm.le, ha_seq ▸ hlt⟩
    have hgsf1 : gsf ℰ₁ A₁ μ₁ x₁ a = prefixMinReal gμ₁ i :=
      gsf_eq_on_psi_interval hℰ₁ hA₁ μ₁ hx₁ hE₁_ i ha_mem
    obtain ⟨i', hi'⟩ := exists_mem_halfOpen_seqWithTop hℰ₂ hA₂ hx₂ hE₂_ ha0
    have hpm : prefixMinReal gμ₁ i = prefixMinReal gμ₂ i' := by
      rw [← hgsf1, hEq a ha0, gsf_eq_prefixMin_on_interval μ₂ hE₂_ i' hi']
    have hmu : μ₁ (E₁_ (psiL E₁_ μ₁ i)).1ᶜ = μ₂ (E₂_ (psiL E₂_ μ₂ i')).1ᶜ := by
      rw [mu_E_psiL_eq_prefixMinReal E₁_ μ₁ i, mu_E_psiL_eq_prefixMinReal E₂_ μ₂ i', hpm]
    have hset : halfOpen (seqWithTop gA₁ (psiL E₁_ μ₁ i).1)
          (seqWithTop gA₁ ((psiR E₁_ μ₁ i).1 + 1)) =
        halfOpen (seqWithTop gA₂ (psiL E₂_ μ₂ i').1)
          (seqWithTop gA₂ ((psiR E₂_ μ₂ i').1 + 1)) := by
      rw [← setOf_gsf_eq_prefixMin_eq_halfOpen_psi hℰ₁ hA₁ μ₁ hx₁ hE₁_ i,
        ← setOf_gsf_eq_prefixMin_eq_halfOpen_psi hℰ₂ hA₂ μ₂ hx₂ hE₂_ i']
      ext α
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hα, he⟩ ↦ ⟨hα, (hEq α hα).symm.trans (he.trans hpm)⟩,
        fun ⟨hα, he⟩ ↦ ⟨hα, (hEq α hα).trans (he.trans hpm.symm)⟩⟩
    have hne₁ : seqWithTop gA₁ (psiL E₁_ μ₁ i).1 ≠ ⊤ := by
      rw [seqWithTop_fin]; exact WithTop.coe_ne_top
    have hne₂ : seqWithTop gA₂ (psiL E₂_ μ₂ i').1 ≠ ⊤ := by
      rw [seqWithTop_fin]; exact WithTop.coe_ne_top
    have h12 := eq_of_halfOpen_eq_of_lt hne₁ hne₂ hlt hset
    have hAeq : A₁ (E₁_ (psiL E₁_ μ₁ i)).1 x₁ = A₂ (E₂_ (psiL E₂_ μ₂ i')).1 x₂ := by
      have hL := h12.1
      change seqWithTop gA₁ (psiL E₁_ μ₁ i).1 = seqWithTop gA₂ (psiL E₂_ μ₂ i').1 at hL
      rw [seqWithTop_fin, seqWithTop_fin, WithTop.coe_eq_coe] at hL
      exact hL
    exact ⟨i', hmu, hAeq, h12.2⟩
  · intro hcond α hα
    obtain ⟨i, hi⟩ := exists_mem_halfOpen_seqWithTop hℰ₁ hA₁ hx₁ hE₁_ hα
    have hi_mem : α ∈ halfOpen (seqWithTop gA₁ (psiL E₁_ μ₁ i).1)
        (seqWithTop gA₁ ((psiR E₁_ μ₁ i).1 + 1)) :=
      ⟨(monotone_seqWithTop hE₁_ (Fin.le_iff_val_le_val.mp (psiL_le E₁_ μ₁ i))).trans hi.1,
        lt_of_lt_of_le hi.2 (monotone_seqWithTop hE₁_
          (Nat.add_le_add_right (Fin.le_iff_val_le_val.mp (le_psiR E₁_ μ₁ i)) 1))⟩
    have hlt : seqWithTop gA₁ (psiL E₁_ μ₁ i).1 <
        seqWithTop gA₁ ((psiR E₁_ μ₁ i).1 + 1) := lt_of_le_of_lt hi_mem.1 hi_mem.2
    obtain ⟨i', hmu, hAeq, hR⟩ := hcond i hlt
    have hL : seqWithTop gA₁ (psiL E₁_ μ₁ i).1 = seqWithTop gA₂ (psiL E₂_ μ₂ i').1 := by
      rw [seqWithTop_fin, seqWithTop_fin]
      exact congrArg ((↑) : ℝ → WithTop ℝ) hAeq
    have hi'_mem : α ∈ halfOpen (seqWithTop gA₂ (psiL E₂_ μ₂ i').1)
        (seqWithTop gA₂ ((psiR E₂_ μ₂ i').1 + 1)) := by
      rwa [← hL, ← hR]
    rw [gsf_eq_on_psi_interval hℰ₁ hA₁ μ₁ hx₁ hE₁_ i hi_mem,
      gsf_eq_on_psi_interval hℰ₂ hA₂ μ₂ hx₂ hE₂_ i' hi'_mem,
      ← mu_E_psiL_eq_prefixMinReal E₁_ μ₁ i, ← mu_E_psiL_eq_prefixMinReal E₂_ μ₂ i', hmu]

/-- For a fixed collection `ℰ` and measure `μ` sorted by `F_`, `(ℰ, A₁, μ, x₁)` and
`(ℰ, A₂, μ, x₂)` are integral-equivalent if and only if their `prefixMinLe` values agree at
`phiR μ F_ j` for every `j`. -/
theorem isIntegralEquiv_iff_prefixMinLe_phiR {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A₁ A₂ : Finset ι → (ι → ℝ) → ℝ} (hA₁ : IsFCA ℰ A₁) (hA₂ : IsFCA ℰ A₂)
    (μ : Finset ι → ℝ) {x₁ x₂ : ι → ℝ} (hx₁ : ∀ i, 0 ≤ x₁ i) (hx₂ : ∀ i, 0 ≤ x₂ i)
    {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_) :
    IsIntegralEquiv ℰ A₁ μ x₁ ℰ A₂ μ x₂ ↔
      ∀ j : Fin κ,
        prefixMinLe (fun k ↦ A₁ (F_ k).1ᶜ x₁) (phiR μ F_ j).1 =
          prefixMinLe (fun k ↦ A₂ (F_ k).1ᶜ x₂) (phiR μ F_ j).1 := by
  let g₁ := fun k : Fin κ ↦ A₁ (F_ k).1ᶜ x₁
  let g₂ := fun k : Fin κ ↦ A₂ (F_ k).1ᶜ x₂
  have hlt_eq : ∀ {j : Fin κ}
      (ih : ∀ k : Fin κ, (phiR μ F_ k).1 < (phiR μ F_ j).1 →
        prefixMinLe g₁ (phiR μ F_ k).1 = prefixMinLe g₂ (phiR μ F_ k).1),
      prefixMinLt g₁ (phiL μ F_ j).1 = prefixMinLt g₂ (phiL μ F_ j).1 := by
    intro j ih
    let l := phiL μ F_ j
    rcases Nat.eq_zero_or_pos l.1 with hl0 | hl_pos
    · change prefixMinLt g₁ l.1 = prefixMinLt g₂ l.1
      rw [hl0, prefixMinLt_zero, prefixMinLt_zero]
    · let jp : Fin κ := ⟨l.1 - 1, Nat.lt_trans (Nat.sub_lt hl_pos zero_lt_one) l.2⟩
      have hmu_lt : μ (F_ jp).1 < μ (F_ l).1 := by
        refine lt_of_le_of_ne (hF_ (Fin.le_iff_val_le_val.mpr (Nat.sub_le l.1 1))) ?_
        intro heq
        have hle : l ≤ jp := phiL_le_of_mu_eq (heq.trans (mu_phiL μ F_ j))
        have hval := Fin.le_iff_val_le_val.mp hle
        dsimp [l, jp] at hval
        omega
      have hidx := phiL_sub_one_eq_phiR_pred hF_ hl_pos hmu_lt
      rw [phiL_phiL] at hidx
      have hl_succ : l.1 = (phiR μ F_ jp).1 + 1 := by
        have h1 : l.1 - 1 = (phiR μ F_ jp).1 := hidx
        omega
      have hlt_r : (phiR μ F_ jp).1 < (phiR μ F_ j).1 := by
        have hle : (phiR μ F_ jp).1 + 1 ≤ (phiR μ F_ j).1 := by
          rw [← hl_succ]
          exact Fin.le_iff_val_le_val.mp (phiL_le_phiR μ F_ j)
        omega
      change prefixMinLt g₁ l.1 = prefixMinLt g₂ l.1
      rw [hl_succ, prefixMinLt_succ, prefixMinLt_succ]
      exact ih jp hlt_r
  constructor
  · intro hEq
    have hstrong : ∀ n : ℕ, ∀ j : Fin κ, (phiR μ F_ j).1 = n →
        prefixMinLe g₁ (phiR μ F_ j).1 = prefixMinLe g₂ (phiR μ F_ j).1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih_n =>
        intro j hjn
        have hb : prefixMinLt g₁ (phiL μ F_ j).1 = prefixMinLt g₂ (phiL μ F_ j).1 :=
          hlt_eq fun k hk ↦ ih_n (phiR μ F_ k).1 (hjn ▸ hk) k rfl
        let a₁ := prefixMinLe g₁ (phiR μ F_ j).1
        let a₂ := prefixMinLe g₂ (phiR μ F_ j).1
        let b := prefixMinLt g₁ (phiL μ F_ j).1
        have ha₁b : a₁ ≤ b :=
          (antitone_prefixMinLe g₁ (Fin.le_iff_val_le_val.mp (phiL_le_phiR μ F_ j))).trans
            (prefixMinLe_le_prefixMinLt g₁ (phiL μ F_ j).1)
        have ha₂b : a₂ ≤ b := by
          change prefixMinLe g₂ (phiR μ F_ j).1 ≤ prefixMinLt g₁ (phiL μ F_ j).1
          rw [hb]
          exact (antitone_prefixMinLe g₂ (Fin.le_iff_val_le_val.mp (phiL_le_phiR μ F_ j))).trans
            (prefixMinLe_le_prefixMinLt g₂ (phiL μ F_ j).1)
        rcases eq_or_lt_of_le ha₁b with heq1 | hlt1
        · rcases eq_or_lt_of_le ha₂b with heq2 | hlt2
          · exact heq1.trans heq2.symm
          · dsimp only [a₂, b] at hlt2
            rw [hb] at hlt2
            obtain ⟨j', hmu, hL, _⟩ :=
              (isIntegralEquiv_iff_phi_intervals hℰ hA₂ μ hx₂ hF_ hℰ hA₁ μ hx₁ hF_).mp
                hEq.symm j hlt2
            have hR_eq : phiR μ F_ j' = phiR μ F_ j := (phiR_eq_iff μ F_).mp hmu.symm
            rw [hR_eq] at hL
            exact hL.symm
        · obtain ⟨j', hmu, hL, _⟩ :=
            (isIntegralEquiv_iff_phi_intervals hℰ hA₁ μ hx₁ hF_ hℰ hA₂ μ hx₂ hF_).mp
              hEq j hlt1
          have hR_eq : phiR μ F_ j' = phiR μ F_ j := (phiR_eq_iff μ F_).mp hmu.symm
          rw [hR_eq] at hL
          exact hL
    intro j
    exact hstrong (phiR μ F_ j).1 j rfl
  · intro hmin
    rw [isIntegralEquiv_iff_phi_intervals hℰ hA₁ μ hx₁ hF_ hℰ hA₂ μ hx₂ hF_]
    intro j _
    exact ⟨j, rfl, hmin j, hlt_eq fun k _ ↦ hmin k⟩

/-- Equal generalized survival functions yield equal generalized Choquet integrals. -/
theorem genChoquet_eq_of_isIntegralEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {ℰ₁ : Finset (Finset ι₁)} {A₁ : Finset ι₁ → (ι₁ → ℝ) → ℝ}
    {μ₁ : Finset ι₁ → ℝ} {x₁ : ι₁ → ℝ}
    {ℰ₂ : Finset (Finset ι₂)} {A₂ : Finset ι₂ → (ι₂ → ℝ) → ℝ}
    {μ₂ : Finset ι₂ → ℝ} {x₂ : ι₂ → ℝ}
    (h : IsIntegralEquiv ℰ₁ A₁ μ₁ x₁ ℰ₂ A₂ μ₂ x₂) :
    genChoquet ℰ₁ A₁ μ₁ x₁ = genChoquet ℰ₂ A₂ μ₂ x₂ := by
  rw [genChoquet_def, genChoquet_def]
  exact setIntegral_congr_fun measurableSet_Ici fun α hα ↦ h α hα

/-- Equal `prefixMinLe` values at `phiR μ F_ j` for all `j : Fin κ` imply equality of the
generalized Choquet integrals `genChoquet ℰ A₁ μ x₁ = genChoquet ℰ A₂ μ x₂`. -/
theorem genChoquet_eq_of_prefixMinLe_phiR_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A₁ A₂ : Finset ι → (ι → ℝ) → ℝ} (hA₁ : IsFCA ℰ A₁) (hA₂ : IsFCA ℰ A₂)
    (μ : Finset ι → ℝ) {x₁ x₂ : ι → ℝ} (hx₁ : ∀ i, 0 ≤ x₁ i) (hx₂ : ∀ i, 0 ≤ x₂ i)
    {κ : ℕ} {F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}}
    (hF_ : IsNondecMeasEnum ℰ μ F_)
    (hmin : ∀ j : Fin κ,
      prefixMinLe (fun k ↦ A₁ (F_ k).1ᶜ x₁) (phiR μ F_ j).1 =
        prefixMinLe (fun k ↦ A₂ (F_ k).1ᶜ x₂) (phiR μ F_ j).1) :
    genChoquet ℰ A₁ μ x₁ = genChoquet ℰ A₂ μ x₂ :=
  genChoquet_eq_of_isIntegralEquiv
    ((isIntegralEquiv_iff_prefixMinLe_phiR hℰ hA₁ hA₂ μ hx₁ hx₂ hF_).mpr hmin)

end IntegralEquivalence

end Papers.arxiv_2306_12889
