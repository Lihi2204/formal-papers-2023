module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18337.Monomials

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Same-Degree Affine Reparameterization, Systems `(k2)`/`(k10)`, and Lemma 1

Formalizes the affine reparameterization control-polygon construction, Proposition 1(i) (`←`),
equations `(e10)`, `(e4)`, `(e6)`, Lemma 1 (including dihedral transposition for `n = m`), and
systems `(k2)` and `(k10)` from Section 2.1 of Krassimira Vlachkova, *Testing tensor product
Bézier surfaces for coincidence: A comprehensive solution* (`arXiv:2310.18337v1`), over an
arbitrary real vector space `E` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_18337.affineMonomialCoeff`,
  `Papers.arxiv_2310_18337.reparamTPBAffine`,
  `Papers.arxiv_2310_18337.evalTPB_reparamTPBAffine`,
  `Papers.arxiv_2310_18337.tpbLocus_reparamTPBAffine`.
- `Papers.arxiv_2310_18337.haveCoincidence_of_hasAffineReparam`,
  `Papers.arxiv_2310_18337.haveCoincidence_of_hasDihedralAffineReparam`.
- `Papers.arxiv_2310_18337.SameDegSysK2`, `Papers.arxiv_2310_18337.SameDegSysK10`,
  `Papers.arxiv_2310_18337.tpbRho_eq_of_affineReparam`,
  `Papers.arxiv_2310_18337.tpbRho10_eq_of_affineReparam`,
  `Papers.arxiv_2310_18337.tpbRho01_eq_of_affineReparam`.
- `Papers.arxiv_2310_18337.sameDegSysK2_of_affineReparam`,
  `Papers.arxiv_2310_18337.sameDegSysK2_of_hasAffineReparam`,
  `Papers.arxiv_2310_18337.collinear_tpbRho_of_hasAffineReparam`,
  `Papers.arxiv_2310_18337.coplanar_tpbRho10_of_hasAffineReparam`,
  `Papers.arxiv_2310_18337.coplanar_tpbRho01_of_hasAffineReparam`,
  `Papers.arxiv_2310_18337.sameDegSysK2_or_gridTranspose_of_hasDihedralAffineReparam`,
  `Papers.arxiv_2310_18337.collinear_tpbRho_of_hasDihedralAffineReparam`.

## Source correspondence

- Proposition 1(i) (`←`, lines 173–181): `haveCoincidence_of_hasAffineReparam`,
  `haveCoincidence_of_hasDihedralAffineReparam`.
- Equations `(e10)`, `(e4)`, `(e6)` and Lemma 1 (lines 208–282): `tpbRho_eq_of_affineReparam`,
  `tpbRho10_eq_of_affineReparam`, `tpbRho01_eq_of_affineReparam`,
  `collinear_tpbRho_of_hasAffineReparam`, `coplanar_tpbRho10_of_hasAffineReparam`,
  `coplanar_tpbRho01_of_hasAffineReparam`.
- Remark 4 (lines 284–286): `reparamTPBAffine`, `evalTPB_reparamTPBAffine`.
- Systems `(k2)` and `(k10)` (lines 289–325): `SameDegSysK2`, `SameDegSysK10`.

## Formalization Notes

- Proposition 1(i) (`→`, lines 173–181): `HaveCoincidence` does not in general imply
  `HasAffineReparam` (even for irreducible equal-degree surfaces, `gridTranspose` swaps `(s, t)`
  when `n = m`, and `HaveCoincidence` permits higher-degree or non-affine reparametrizations).
  Only the sound `←` directions are proved here; the counterexample to `→` lives in
  `ErrataCounterexamples.lean`.
- Lemma 1 (lines 208–282): `(e4)` requires `1 ≤ n` and `(e6)` requires `1 ≤ m` (supplied for
  irreducible surfaces by `IsIrreducibleTPB.pos_degrees`); line 276 writes $s = 0$ instead of
  $t = 0$ when evaluating $\partial^{n+m-1}/\partial s^n \partial t^{m-1}$; under
  `HasDihedralAffineReparam` with `n = m`, `(k2)`/`(k10)` may hold for `gridTranspose p₂` rather
  than `p₂`.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section AffineReparam

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma affine_pow_eq_sum (n i : ℕ) (hi : i ≤ n) (a b s : ℝ) :
    ((1 - s) * a + s * b) ^ i = ∑ k : Fin (n + 1),
      (if k.1 ≤ i then (i.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i - k.1) else 0) * s ^ k.1 := by
  have h1 : ((1 - s) * a + s * b) ^ i = ((b - a) * s + a) ^ i := by ring_nf
  rw [h1, add_pow, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (if k ≤ i then (i.choose k : ℝ) * (b - a) ^ k * a ^ (i - k) else 0) * s ^ k)]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.range (i + 1))
    (Finset.range_mono (Nat.succ_le_succ hi)) fun k hk hnot ↦ by
      have hik : ¬ k ≤ i := fun hle ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [hik]]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [hki, ↓reduceIte, mul_pow]
  ring

/-- Monomial coefficients of `evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d)` in
`(s, t)`. -/
noncomputable def affineMonomialCoeff {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a b c d : ℝ) (k : Fin (n + 1)) (l : Fin (m + 1)) : E :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    ((if k.1 ≤ i.1 then (i.1.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i.1 - k.1) else 0) *
     (if l.1 ≤ j.1 then (j.1.choose l.1 : ℝ) * (d - c) ^ l.1 * c ^ (j.1 - l.1) else 0)) •
      tpbMonomialCoeff p₁ i j

/-- Definitional unfolding of `affineMonomialCoeff`. -/
lemma affineMonomialCoeff_def {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a b c d : ℝ) :
    affineMonomialCoeff p₁ a b c d = fun k l ↦
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        ((if k.1 ≤ i.1 then (i.1.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i.1 - k.1) else 0) *
         (if l.1 ≤ j.1 then (j.1.choose l.1 : ℝ) * (d - c) ^ l.1 * c ^ (j.1 - l.1) else 0)) •
          tpbMonomialCoeff p₁ i j := by rfl

private lemma evalTPB_affine_eq_sum_monomial {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a b c d s t : ℝ) :
    evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d) =
      ∑ k : Fin (n + 1), ∑ l : Fin (m + 1),
        (s ^ k.1 * t ^ l.1) • affineMonomialCoeff p₁ a b c d k l := by
  rw [evalTPB_eq_sum_monomial]
  have hexp : ∀ i : Fin (n + 1), ∀ j : Fin (m + 1),
      (((1 - s) * a + s * b) ^ i.1 * ((1 - t) * c + t * d) ^ j.1) • tpbMonomialCoeff p₁ i j =
        ∑ k : Fin (n + 1), ∑ l : Fin (m + 1), (s ^ k.1 * t ^ l.1) •
          (((if k.1 ≤ i.1 then (i.1.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i.1 - k.1) else 0) *
            (if l.1 ≤ j.1 then (j.1.choose l.1 : ℝ) * (d - c) ^ l.1 * c ^ (j.1 - l.1) else 0)) •
              tpbMonomialCoeff p₁ i j) := by
    intro i j
    rw [affine_pow_eq_sum n i.1 (Nat.lt_succ_iff.mp i.isLt) a b s,
      affine_pow_eq_sum m j.1 (Nat.lt_succ_iff.mp j.isLt) c d t, Finset.sum_mul_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul]
    congr 1; ring
  simp_rw [hexp]
  calc (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), ∑ k : Fin (n + 1), ∑ l : Fin (m + 1),
        (s ^ k.1 * t ^ l.1) •
          (((if k.1 ≤ i.1 then (i.1.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i.1 - k.1) else 0) *
            (if l.1 ≤ j.1 then (j.1.choose l.1 : ℝ) * (d - c) ^ l.1 * c ^ (j.1 - l.1) else 0)) •
              tpbMonomialCoeff p₁ i j))
      = ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
          (s ^ k.1 * t ^ l.1) •
            (((if k.1 ≤ i.1 then
                (i.1.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i.1 - k.1) else 0) *
              (if l.1 ≤ j.1 then
                (j.1.choose l.1 : ℝ) * (d - c) ^ l.1 * c ^ (j.1 - l.1) else 0)) •
                tpbMonomialCoeff p₁ i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : Fin (n + 1), ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
          (s ^ k.1 * t ^ l.1) •
            (((if k.1 ≤ i.1 then
                (i.1.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i.1 - k.1) else 0) *
              (if l.1 ≤ j.1 then
                (j.1.choose l.1 : ℝ) * (d - c) ^ l.1 * c ^ (j.1 - l.1) else 0)) •
                tpbMonomialCoeff p₁ i j) := Finset.sum_comm
    _ = ∑ k : Fin (n + 1), ∑ l : Fin (m + 1),
          (s ^ k.1 * t ^ l.1) • affineMonomialCoeff p₁ a b c d k l := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
              (s ^ k.1 * t ^ l.1) •
                (((if k.1 ≤ i.1 then
                    (i.1.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i.1 - k.1) else 0) *
                  (if l.1 ≤ j.1 then
                    (j.1.choose l.1 : ℝ) * (d - c) ^ l.1 * c ^ (j.1 - l.1) else 0)) •
                    tpbMonomialCoeff p₁ i j))
            = ∑ i : Fin (n + 1), ∑ l : Fin (m + 1), ∑ j : Fin (m + 1),
                (s ^ k.1 * t ^ l.1) •
                  (((if k.1 ≤ i.1 then
                      (i.1.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i.1 - k.1) else 0) *
                    (if l.1 ≤ j.1 then
                      (j.1.choose l.1 : ℝ) * (d - c) ^ l.1 * c ^ (j.1 - l.1) else 0)) •
                      tpbMonomialCoeff p₁ i j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ l : Fin (m + 1), ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
                (s ^ k.1 * t ^ l.1) •
                  (((if k.1 ≤ i.1 then
                      (i.1.choose k.1 : ℝ) * (b - a) ^ k.1 * a ^ (i.1 - k.1) else 0) *
                    (if l.1 ≤ j.1 then
                      (j.1.choose l.1 : ℝ) * (d - c) ^ l.1 * c ^ (j.1 - l.1) else 0)) •
                      tpbMonomialCoeff p₁ i j) := Finset.sum_comm
          _ = ∑ l : Fin (m + 1),
                (s ^ k.1 * t ^ l.1) • affineMonomialCoeff p₁ a b c d k l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [affineMonomialCoeff_def, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.smul_sum]

/-- Control polygon of the affine reparameterization `evalTPB p₁ ((1-s)*a+s*b) ((1-t)*c+t*d)`
(Remark 4). -/
noncomputable def reparamTPBAffine {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a b c d : ℝ) : Fin (n + 1) → Fin (m + 1) → E :=
  monomialToTPB (affineMonomialCoeff p₁ a b c d)

/-- Definitional unfolding of `reparamTPBAffine`. -/
lemma reparamTPBAffine_def {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E) (a b c d : ℝ) :
    reparamTPBAffine p₁ a b c d = monomialToTPB (affineMonomialCoeff p₁ a b c d) := by rfl

/-- Evaluation of `reparamTPBAffine p₁ a b c d` at `(s, t)`. -/
@[simp]
theorem evalTPB_reparamTPBAffine {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a b c d s t : ℝ) :
    evalTPB (reparamTPBAffine p₁ a b c d) s t =
      evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d) := by
  rw [reparamTPBAffine_def, evalTPB_monomialToTPB, evalTPB_affine_eq_sum_monomial]

private lemma affine_image_Icc (a b u : ℝ) :
    (∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) * a + s * b = u) ↔ u ∈ Set.Icc (min a b) (max a b) := by
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have h1s : 0 ≤ 1 - s := by linarith
    refine ⟨?_, ?_⟩
    · nlinarith [min_le_left a b, min_le_right a b]
    · nlinarith [le_max_left a b, le_max_right a b]
  · rintro ⟨hlo, hhi⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · refine ⟨(u - a) / (b - a), ⟨div_nonneg (by linarith [min_eq_left hab.le]) (by linarith),
        div_le_one_of_le₀ (by linarith [max_eq_right hab.le]) (by linarith)⟩, ?_⟩
      have hne : b - a ≠ 0 := by linarith
      calc (1 - (u - a) / (b - a)) * a + (u - a) / (b - a) * b
          = a + ((u - a) / (b - a)) * (b - a) := by ring
        _ = u := by rw [div_mul_cancel₀ _ hne]; ring
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [min_self, max_self] at hlo hhi
      linarith
    · refine ⟨(a - u) / (a - b), ⟨div_nonneg (by linarith [max_eq_left hab.le]) (by linarith),
        div_le_one_of_le₀ (by linarith [min_eq_right hab.le]) (by linarith)⟩, ?_⟩
      have hne : a - b ≠ 0 := by linarith
      calc (1 - (a - u) / (a - b)) * a + (a - u) / (a - b) * b
          = a - ((a - u) / (a - b)) * (a - b) := by ring
        _ = u := by rw [div_mul_cancel₀ _ hne]; ring

/-- Locus of `reparamTPBAffine p₁ a b c d` over `[0, 1]²`. -/
lemma tpbLocus_reparamTPBAffine {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (a b c d : ℝ) :
    tpbLocus (reparamTPBAffine p₁ a b c d) =
      { x | ∃ u ∈ Set.Icc (min a b) (max a b),
        ∃ v ∈ Set.Icc (min c d) (max c d), evalTPB p₁ u v = x } := by
  ext x
  simp only [mem_tpbLocus_iff, evalTPB_reparamTPBAffine]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨_, (affine_image_Icc a b _).mp ⟨s, hs, rfl⟩,
      _, (affine_image_Icc c d _).mp ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    rcases (affine_image_Icc a b u).mpr hu with ⟨s, hs, rfl⟩
    rcases (affine_image_Icc c d v).mpr hv with ⟨t, ht, rfl⟩
    exact ⟨s, hs, t, ht, rfl⟩

end AffineReparam

section Proposition1Converse

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma haveCoincidence_of_eval_box {n₁ m₁ n₂ m₂ : ℕ}
    {p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E} {p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E}
    (a b c d : ℝ)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ u ∈ Set.Icc (min a b) (max a b), ∃ v ∈ Set.Icc (min c d) (max c d),
        evalTPB p₁ u v = evalTPB p₂ s t) :
    HaveCoincidence p₁ p₂ := by
  let A : ℝ := min 0 (min a b)
  let B : ℝ := max 1 (max a b)
  let C : ℝ := min 0 (min c d)
  let D : ℝ := max 1 (max c d)
  have hAB : min A B = A ∧ max A B = B := by
    have hle : A ≤ B := (min_le_left _ _).trans (zero_le_one.trans (le_max_left _ _))
    exact ⟨min_eq_left hle, max_eq_right hle⟩
  have hCD : min C D = C ∧ max C D = D := by
    have hle : C ≤ D := (min_le_left _ _).trans (zero_le_one.trans (le_max_left _ _))
    exact ⟨min_eq_left hle, max_eq_right hle⟩
  rw [haveCoincidence_iff]
  refine ⟨n₁, m₁, reparamTPBAffine p₁ A B C D, ?_, ?_⟩
  · intro x hx
    rw [mem_tpbLocus_iff] at hx
    rcases hx with ⟨u, hu, v, hv, rfl⟩
    rw [tpbLocus_reparamTPBAffine, hAB.1, hAB.2, hCD.1, hCD.2]
    exact ⟨u, ⟨(min_le_left _ _).trans hu.1, hu.2.trans (le_max_left _ _)⟩,
      v, ⟨(min_le_left _ _).trans hv.1, hv.2.trans (le_max_left _ _)⟩, rfl⟩
  · intro x hx
    rw [mem_tpbLocus_iff] at hx
    rcases hx with ⟨s, hs, t, ht, rfl⟩
    rcases hsub s hs t ht with ⟨u, hu, v, hv, heq⟩
    rw [tpbLocus_reparamTPBAffine, hAB.1, hAB.2, hCD.1, hCD.2]
    exact ⟨u, ⟨(min_le_right _ _).trans hu.1, hu.2.trans (le_max_right _ _)⟩,
      v, ⟨(min_le_right _ _).trans hv.1, hv.2.trans (le_max_right _ _)⟩, heq⟩

/-- Proposition 1(i) (`←`): an axis-aligned affine reparameterization `HasAffineReparam p₁ p₂`
witnesses `HaveCoincidence p₁ p₂`. -/
theorem haveCoincidence_of_hasAffineReparam {n₁ m₁ n₂ m₂ : ℕ}
    {p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E} {p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E}
    (h : HasAffineReparam p₁ p₂) : HaveCoincidence p₁ p₂ := by
  rw [hasAffineReparam_iff] at h
  rcases h with ⟨a, b, c, d, heq⟩
  refine haveCoincidence_of_eval_box a b c d fun s hs t ht ↦ ?_
  exact ⟨_, (affine_image_Icc a b _).mp ⟨s, hs, rfl⟩,
    _, (affine_image_Icc c d _).mp ⟨t, ht, rfl⟩, (heq s t).symm⟩

/-- Proposition 1(i) (`←`, dihedral variant): `HasDihedralAffineReparam p₁ p₂` witnesses
`HaveCoincidence p₁ p₂`. -/
theorem haveCoincidence_of_hasDihedralAffineReparam {n₁ m₁ n₂ m₂ : ℕ}
    {p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E} {p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E}
    (h : HasDihedralAffineReparam p₁ p₂) : HaveCoincidence p₁ p₂ := by
  rw [hasDihedralAffineReparam_iff] at h
  rcases h with haff | ⟨_, a, b, c, d, heq⟩
  · exact haveCoincidence_of_hasAffineReparam haff
  · refine haveCoincidence_of_eval_box a b c d fun s hs t ht ↦ ?_
    exact ⟨_, (affine_image_Icc a b _).mp ⟨t, ht, rfl⟩,
      _, (affine_image_Icc c d _).mp ⟨s, hs, rfl⟩, (heq s t).symm⟩

end Proposition1Converse

section Lemma1AndSystems

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Nonlinear algebraic system `(k2)` for same-degree TPB surface coincidence. -/
def SameDegSysK2 {n m : ℕ} (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E)
    (κ a b c d : ℝ) : Prop :=
  tpbRho p₂ = κ • tpbRho p₁ ∧
  tpbRho10 p₂ = ((b - a) ^ (n - 1) * (d - c) ^ m) • (a • tpbRho p₁ + tpbRho10 p₁) ∧
  tpbRho01 p₂ = ((b - a) ^ n * (d - c) ^ (m - 1)) • (c • tpbRho p₁ + tpbRho01 p₁) ∧
  κ = (b - a) ^ n * (d - c) ^ m

/-- Characterization of `SameDegSysK2`. -/
lemma sameDegSysK2_iff {n m : ℕ} (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E) (κ a b c d : ℝ) :
    SameDegSysK2 p₁ p₂ κ a b c d ↔
      tpbRho p₂ = κ • tpbRho p₁ ∧
      tpbRho10 p₂ = ((b - a) ^ (n - 1) * (d - c) ^ m) • (a • tpbRho p₁ + tpbRho10 p₁) ∧
      tpbRho01 p₂ = ((b - a) ^ n * (d - c) ^ (m - 1)) • (c • tpbRho p₁ + tpbRho01 p₁) ∧
      κ = (b - a) ^ n * (d - c) ^ m := by rfl

/-- Equivalent decoupled linear-plus-degree system `(k10)` for same-degree TPB coincidence. -/
def SameDegSysK10 {n m : ℕ} (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E)
    (κ a b c d : ℝ) : Prop :=
  tpbRho p₂ = κ • tpbRho p₁ ∧
  b • tpbRho10 p₂ - a • (tpbRho p₂ + tpbRho10 p₂) = κ • tpbRho10 p₁ ∧
  d • tpbRho01 p₂ - c • (tpbRho p₂ + tpbRho01 p₂) = κ • tpbRho01 p₁ ∧
  κ = (b - a) ^ n * (d - c) ^ m

/-- Characterization of `SameDegSysK10`. -/
lemma sameDegSysK10_iff {n m : ℕ} (p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E) (κ a b c d : ℝ) :
    SameDegSysK10 p₁ p₂ κ a b c d ↔
      tpbRho p₂ = κ • tpbRho p₁ ∧
      b • tpbRho10 p₂ - a • (tpbRho p₂ + tpbRho10 p₂) = κ • tpbRho10 p₁ ∧
      d • tpbRho01 p₂ - c • (tpbRho p₂ + tpbRho01 p₂) = κ • tpbRho01 p₁ ∧
      κ = (b - a) ^ n * (d - c) ^ m := by rfl

private lemma affineMonomialCoeff_last_last {n m : ℕ}
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (a b c d : ℝ) :
    affineMonomialCoeff p₁ a b c d ⟨n, Nat.lt_succ_self n⟩ ⟨m, Nat.lt_succ_self m⟩ =
      ((b - a) ^ n * (d - c) ^ m) • tpbRho p₁ := by
  rw [affineMonomialCoeff_def]
  dsimp only
  rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
  · rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
    · rw [tpbMonomialCoeff_last_last]; simp
    · intro j _ hj
      have hjm : ¬ m ≤ j.1 := by
        have hlt := j.isLt
        have hne : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
        omega
      simp [hjm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro i _ hi
    have hin : ¬ n ≤ i.1 := by
      have hlt := i.isLt
      have hne : i.1 ≠ n := fun h ↦ hi (Fin.ext h)
      omega
    simp [hin]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma affineMonomialCoeff_pred_last {n m : ℕ} (hn : 1 ≤ n)
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (a b c d : ℝ) :
    affineMonomialCoeff p₁ a b c d ⟨n - 1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ =
      (n : ℝ) • (((b - a) ^ (n - 1) * (d - c) ^ m) • (a • tpbRho p₁ + tpbRho10 p₁)) := by
  rw [affineMonomialCoeff_def]
  dsimp only
  have hinner : ∀ i : Fin (n + 1),
      (∑ j : Fin (m + 1),
        ((if n - 1 ≤ i.1 then
            (i.1.choose (n - 1) : ℝ) * (b - a) ^ (n - 1) * a ^ (i.1 - (n - 1))
          else 0) *
          (if m ≤ j.1 then (j.1.choose m : ℝ) * (d - c) ^ m * c ^ (j.1 - m) else 0)) •
            tpbMonomialCoeff p₁ i j) =
        (if n - 1 ≤ i.1 then
          ((i.1.choose (n - 1) : ℝ) * (b - a) ^ (n - 1) * a ^ (i.1 - (n - 1)) * (d - c) ^ m) •
            tpbMonomialCoeff p₁ i ⟨m, Nat.lt_succ_self m⟩
        else 0) := by
    intro i
    rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
    · by_cases hi : n - 1 ≤ i.1
      · simp [hi]
      · simp [hi]
    · intro j _ hj
      have hjm : ¬ m ≤ j.1 := by
        have hlt := j.isLt
        have hne : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
        omega
      simp [hjm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  have hnchoose : (n.choose (n - 1) : ℝ) = n := by
    have h1 : n.choose (n - 1) = n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
        Nat.choose_one_right]
    exact_mod_cast h1
  have hsplit : ∑ i : Fin (n + 1),
      (if n - 1 ≤ i.1 then
        ((i.1.choose (n - 1) : ℝ) * (b - a) ^ (n - 1) * a ^ (i.1 - (n - 1)) * (d - c) ^ m) •
          tpbMonomialCoeff p₁ i ⟨m, Nat.lt_succ_self m⟩
      else 0) =
      ((b - a) ^ (n - 1) * (d - c) ^ m) • tpbMonomialCoeff p₁ ⟨n - 1, by omega⟩
        ⟨m, Nat.lt_succ_self m⟩ +
      ((n : ℝ) * (b - a) ^ (n - 1) * a * (d - c) ^ m) •
        tpbMonomialCoeff p₁ ⟨n, Nat.lt_succ_self n⟩ ⟨m, Nat.lt_succ_self m⟩ := by
    rw [← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))),
      Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · rw [add_comm]
      have hnle : n - 1 ≤ n := by omega
      have hnsub : n - (n - 1) = 1 := by omega
      simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
        one_mul, mul_one, hnle, hnchoose, hnsub, pow_one]
    · intro i hi hni
      have hne : i ≠ ⟨n, Nat.lt_succ_self n⟩ := (Finset.mem_erase.mp hi).1
      have hlt : ¬ n - 1 ≤ i.1 := by
        have := i.isLt
        have : i.1 ≠ n := fun h ↦ hne (Fin.ext h)
        have : i.1 ≠ n - 1 := fun h ↦ hni (Fin.ext h)
        omega
      simp [hlt]
    · intro hmem
      exfalso
      apply hmem
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
  rw [hsplit, tpbMonomialCoeff_pred_last hn, tpbMonomialCoeff_last_last]
  simp only [smul_smul, smul_add]
  module

private lemma affineMonomialCoeff_last_pred {n m : ℕ} (hm : 1 ≤ m)
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (a b c d : ℝ) :
    affineMonomialCoeff p₁ a b c d ⟨n, Nat.lt_succ_self n⟩ ⟨m - 1, by omega⟩ =
      (m : ℝ) • (((b - a) ^ n * (d - c) ^ (m - 1)) • (c • tpbRho p₁ + tpbRho01 p₁)) := by
  rw [affineMonomialCoeff_def]
  dsimp only
  rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
  · have hmchoose : (m.choose (m - 1) : ℝ) = m := by
      have h1 : m.choose (m - 1) = m := by
        rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega,
          Nat.choose_one_right]
      exact_mod_cast h1
    have hsplit : ∑ j : Fin (m + 1),
        (((if n ≤ n then (n.choose n : ℝ) * (b - a) ^ n * a ^ (n - n) else 0) *
          if m - 1 ≤ j.1 then
            (j.1.choose (m - 1) : ℝ) * (d - c) ^ (m - 1) * c ^ (j.1 - (m - 1))
          else 0)) • tpbMonomialCoeff p₁ ⟨n, Nat.lt_succ_self n⟩ j =
        ((b - a) ^ n * (d - c) ^ (m - 1)) •
          tpbMonomialCoeff p₁ ⟨n, Nat.lt_succ_self n⟩ ⟨m - 1, by omega⟩ +
        ((b - a) ^ n * (m : ℝ) * (d - c) ^ (m - 1) * c) •
          tpbMonomialCoeff p₁ ⟨n, Nat.lt_succ_self n⟩ ⟨m, Nat.lt_succ_self m⟩ := by
      rw [← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))),
        Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · rw [add_comm]
        have hmle : m - 1 ≤ m := by omega
        have hmsub : m - (m - 1) = 1 := by omega
        simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
          one_mul, mul_one, hmle, hmchoose, hmsub, pow_one, mul_assoc]
      · intro j hj hjm
        have hne : j ≠ ⟨m, Nat.lt_succ_self m⟩ := (Finset.mem_erase.mp hj).1
        have hlt : ¬ m - 1 ≤ j.1 := by
          have := j.isLt
          have : j.1 ≠ m := fun h ↦ hne (Fin.ext h)
          have : j.1 ≠ m - 1 := fun h ↦ hjm (Fin.ext h)
          omega
        simp [hlt]
      · intro hmem
        exfalso
        apply hmem
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
    rw [hsplit, tpbMonomialCoeff_last_pred hm, tpbMonomialCoeff_last_last]
    simp only [smul_smul, smul_add]
    module
  · intro i _ hi
    have hin : ¬ n ≤ i.1 := by
      have hlt := i.isLt
      have hne : i.1 ≠ n := fun h ↦ hi (Fin.ext h)
      omega
    simp [hin]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Equation `(e10)`: `tpbRho p₂ = ((b - a)^n * (d - c)^m) • tpbRho p₁` under affine
reparameterization. -/
theorem tpbRho_eq_of_affineReparam {n m : ℕ} {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E}
    {a b c d : ℝ}
    (h : ∀ s t : ℝ, evalTPB p₂ s t = evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d)) :
    tpbRho p₂ = ((b - a) ^ n * (d - c) ^ m) • tpbRho p₁ := by
  have hmono := monomial_coeffs_unique (tpbMonomialCoeff p₂) (affineMonomialCoeff p₁ a b c d)
    fun s t ↦ by
      rw [← evalTPB_eq_sum_monomial, ← evalTPB_affine_eq_sum_monomial]
      exact h s t
  have htop := hmono ⟨n, Nat.lt_succ_self n⟩ ⟨m, Nat.lt_succ_self m⟩
  rwa [tpbMonomialCoeff_last_last, affineMonomialCoeff_last_last] at htop

/-- Equation `(e4)`: formula for `tpbRho10 p₂` under affine reparameterization (`1 ≤ n`). -/
theorem tpbRho10_eq_of_affineReparam {n m : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} {a b c d : ℝ}
    (h : ∀ s t : ℝ, evalTPB p₂ s t = evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d)) :
    tpbRho10 p₂ = ((b - a) ^ (n - 1) * (d - c) ^ m) • (a • tpbRho p₁ + tpbRho10 p₁) := by
  have hmono := monomial_coeffs_unique (tpbMonomialCoeff p₂) (affineMonomialCoeff p₁ a b c d)
    fun s t ↦ by
      rw [← evalTPB_eq_sum_monomial, ← evalTPB_affine_eq_sum_monomial]
      exact h s t
  have hsub := hmono ⟨n - 1, by omega⟩ ⟨m, Nat.lt_succ_self m⟩
  rw [tpbMonomialCoeff_pred_last hn, affineMonomialCoeff_pred_last hn] at hsub
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv := congrArg ((n : ℝ)⁻¹ • ·) hsub
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hn0, one_smul, one_smul] at hinv
  exact hinv

/-- Equation `(e6)`: formula for `tpbRho01 p₂` under affine reparameterization (`1 ≤ m`). -/
theorem tpbRho01_eq_of_affineReparam {n m : ℕ} (hm : 1 ≤ m)
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} {a b c d : ℝ}
    (h : ∀ s t : ℝ, evalTPB p₂ s t = evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d)) :
    tpbRho01 p₂ = ((b - a) ^ n * (d - c) ^ (m - 1)) • (c • tpbRho p₁ + tpbRho01 p₁) := by
  have hmono := monomial_coeffs_unique (tpbMonomialCoeff p₂) (affineMonomialCoeff p₁ a b c d)
    fun s t ↦ by
      rw [← evalTPB_eq_sum_monomial, ← evalTPB_affine_eq_sum_monomial]
      exact h s t
  have hsub := hmono ⟨n, Nat.lt_succ_self n⟩ ⟨m - 1, by omega⟩
  rw [tpbMonomialCoeff_last_pred hm, affineMonomialCoeff_last_pred hm] at hsub
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv := congrArg ((m : ℝ)⁻¹ • ·) hsub
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hm0, one_smul, one_smul] at hinv
  exact hinv

/-- Lemma 1 (system `(k2)`): parameters `(a, b, c, d)` of an affine reparameterization solve
`SameDegSysK2` when `1 ≤ n` and `1 ≤ m`. -/
theorem sameDegSysK2_of_affineReparam {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} {a b c d : ℝ}
    (h : ∀ s t : ℝ, evalTPB p₂ s t = evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d)) :
    SameDegSysK2 p₁ p₂ ((b - a) ^ n * (d - c) ^ m) a b c d :=
  ⟨tpbRho_eq_of_affineReparam h, tpbRho10_eq_of_affineReparam hn h,
    tpbRho01_eq_of_affineReparam hm h, rfl⟩

/-- Lemma 1 (system `(k2)` from `HasAffineReparam`). -/
theorem sameDegSysK2_of_hasAffineReparam {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} (h : HasAffineReparam p₁ p₂) :
    ∃ κ a b c d : ℝ, SameDegSysK2 p₁ p₂ κ a b c d := by
  rw [hasAffineReparam_iff] at h
  rcases h with ⟨a, b, c, d, heq⟩
  exact ⟨_, a, b, c, d, sameDegSysK2_of_affineReparam hn hm heq⟩

private lemma collinear_zero_pair_smul (v : E) (κ : ℝ) :
    Collinear ℝ ({0, v, κ • v} : Set E) := by
  rw [collinear_iff_of_mem (by simp : (0 : E) ∈ ({0, v, κ • v} : Set E))]
  refine ⟨v, fun p hp ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨κ, by simp⟩

private lemma coplanar_of_zero_mem_subset_span_two {s : Set E} (h0 : (0 : E) ∈ s) (u v : E)
    (hsub : ∀ x ∈ s, x ∈ Submodule.span ℝ ({u, v} : Set E)) :
    Coplanar ℝ s := by
  classical
  rw [Coplanar]
  have hset : ({u, v} : Set E) = (↑({u, v} : Finset E) : Set E) := by simp
  have hvec : vectorSpan ℝ s ≤ Submodule.span ℝ (↑({u, v} : Finset E) : Set E) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ h0, Submodule.span_le]
    rintro y ⟨x, hx, rfl⟩
    dsimp only
    rw [vsub_eq_sub, sub_zero, ← hset]
    exact hsub x hx
  have hcard : (({u, v} : Finset E).card : Cardinal) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  exact (Submodule.rank_mono hvec).trans ((rank_span_finset_le {u, v}).trans hcard)

/-- Lemma 1(i): under `HasAffineReparam`, `{0, ρ₁, ρ₂}` is collinear. -/
theorem collinear_tpbRho_of_hasAffineReparam {n m : ℕ}
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} (h : HasAffineReparam p₁ p₂) :
    Collinear ℝ ({0, tpbRho p₁, tpbRho p₂} : Set E) := by
  rw [hasAffineReparam_iff] at h
  rcases h with ⟨a, b, c, d, heq⟩
  rw [tpbRho_eq_of_affineReparam heq]
  exact collinear_zero_pair_smul _ _

/-- Lemma 1(ii): under `HasAffineReparam`, `{0, ρ₁, ρ₂, ρ₁^{1,0}, ρ₂^{1,0}}` is coplanar. -/
theorem coplanar_tpbRho10_of_hasAffineReparam {n m : ℕ}
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} (h : HasAffineReparam p₁ p₂) :
    Coplanar ℝ ({0, tpbRho p₁, tpbRho p₂, tpbRho10 p₁, tpbRho10 p₂} : Set E) := by
  rw [hasAffineReparam_iff] at h
  rcases h with ⟨a, b, c, d, heq⟩
  have hρ := tpbRho_eq_of_affineReparam heq
  refine coplanar_of_zero_mem_subset_span_two (by simp) (tpbRho p₁) (tpbRho10 p₁) fun x hx ↦ ?_
  have hu : tpbRho p₁ ∈ Submodule.span ℝ ({tpbRho p₁, tpbRho10 p₁} : Set E) :=
    Submodule.subset_span (by simp)
  have hv : tpbRho10 p₁ ∈ Submodule.span ℝ ({tpbRho p₁, tpbRho10 p₁} : Set E) :=
    Submodule.subset_span (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Submodule.zero_mem _
  · exact hu
  · rw [hρ]; exact Submodule.smul_mem _ _ hu
  · exact hv
  · by_cases hn : 1 ≤ n
    · rw [tpbRho10_eq_of_affineReparam hn heq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hu) hv)
    · have hn0 : n = 0 := by omega
      subst hn0
      simp only [tpbRho10_def, Nat.cast_zero, div_zero, zero_smul]
      exact Submodule.zero_mem _

/-- Lemma 1(iii): under `HasAffineReparam`, `{0, ρ₁, ρ₂, ρ₁^{0,1}, ρ₂^{0,1}}` is coplanar. -/
theorem coplanar_tpbRho01_of_hasAffineReparam {n m : ℕ}
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} (h : HasAffineReparam p₁ p₂) :
    Coplanar ℝ ({0, tpbRho p₁, tpbRho p₂, tpbRho01 p₁, tpbRho01 p₂} : Set E) := by
  rw [hasAffineReparam_iff] at h
  rcases h with ⟨a, b, c, d, heq⟩
  have hρ := tpbRho_eq_of_affineReparam heq
  refine coplanar_of_zero_mem_subset_span_two (by simp) (tpbRho p₁) (tpbRho01 p₁) fun x hx ↦ ?_
  have hu : tpbRho p₁ ∈ Submodule.span ℝ ({tpbRho p₁, tpbRho01 p₁} : Set E) :=
    Submodule.subset_span (by simp)
  have hv : tpbRho01 p₁ ∈ Submodule.span ℝ ({tpbRho p₁, tpbRho01 p₁} : Set E) :=
    Submodule.subset_span (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Submodule.zero_mem _
  · exact hu
  · rw [hρ]; exact Submodule.smul_mem _ _ hu
  · exact hv
  · by_cases hm : 1 ≤ m
    · rw [tpbRho01_eq_of_affineReparam hm heq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hu) hv)
    · have hm0 : m = 0 := by omega
      subst hm0
      simp only [tpbRho01_def, Nat.cast_zero, div_zero, zero_smul]
      exact Submodule.zero_mem _

/-- Transposing a square `(n, n)` control polygon preserves `tpbRho`. -/
@[simp]
lemma tpbRho_gridTranspose {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) :
    tpbRho (gridTranspose p) = tpbRho p := by
  simp only [tpbRho_def, gridTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [add_comm (n - i.1)]; ring

/-- Transposing a square `(n, n)` control polygon swaps `tpbRho10` to `tpbRho01`. -/
@[simp]
lemma tpbRho10_gridTranspose {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) :
    tpbRho10 (gridTranspose p) = tpbRho01 p := by
  simp only [tpbRho10_def, tpbRho01_def, gridTranspose_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [add_comm (n - i.1)]; ring

/-- Transposing a square `(n, n)` control polygon swaps `tpbRho01` to `tpbRho10`. -/
@[simp]
lemma tpbRho01_gridTranspose {n : ℕ} (p : Fin (n + 1) → Fin (n + 1) → E) :
    tpbRho01 (gridTranspose p) = tpbRho10 p := by
  simp only [tpbRho01_def, tpbRho10_def, gridTranspose_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [add_comm (n - i.1)]; ring

/-- Lemma 1 (dihedral variant for `n = m`): `HasDihedralAffineReparam` yields `SameDegSysK2`
for `p₂` or `gridTranspose p₂`. -/
theorem sameDegSysK2_or_gridTranspose_of_hasDihedralAffineReparam {n : ℕ} (hn : 1 ≤ n)
    {p₁ p₂ : Fin (n + 1) → Fin (n + 1) → E} (h : HasDihedralAffineReparam p₁ p₂) :
    (∃ κ a b c d : ℝ, SameDegSysK2 p₁ p₂ κ a b c d) ∨
      (∃ κ a b c d : ℝ, SameDegSysK2 p₁ (gridTranspose p₂) κ a b c d) := by
  rw [hasDihedralAffineReparam_iff] at h
  rcases h with haff | ⟨_, a, b, c, d, heq⟩
  · exact Or.inl (sameDegSysK2_of_hasAffineReparam hn hn haff)
  · refine Or.inr ⟨_, a, b, c, d, sameDegSysK2_of_affineReparam hn hn fun s t ↦ ?_⟩
    rw [evalTPB_gridTranspose]
    exact heq t s

/-- Lemma 1(i) under `HasDihedralAffineReparam` for same-degree surfaces. -/
theorem collinear_tpbRho_of_hasDihedralAffineReparam {n m : ℕ}
    {p₁ p₂ : Fin (n + 1) → Fin (m + 1) → E} (h : HasDihedralAffineReparam p₁ p₂) :
    Collinear ℝ ({0, tpbRho p₁, tpbRho p₂} : Set E) := by
  rw [hasDihedralAffineReparam_iff] at h
  rcases h with haff | ⟨hnm, a, b, c, d, heq⟩
  · exact collinear_tpbRho_of_hasAffineReparam haff
  · subst hnm
    have heq' : ∀ s t : ℝ, evalTPB (gridTranspose p₂) s t =
        evalTPB p₁ ((1 - s) * a + s * b) ((1 - t) * c + t * d) := fun s t ↦ by
      rw [evalTPB_gridTranspose]
      exact heq t s
    have hρ := tpbRho_eq_of_affineReparam heq'
    rw [tpbRho_gridTranspose] at hρ
    rw [hρ]
    exact collinear_zero_pair_smul _ _

end Lemma1AndSystems

end Papers.arxiv_2310_18337
