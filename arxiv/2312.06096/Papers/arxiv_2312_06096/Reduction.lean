module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "On quotients of numerical
   semigroups for almost arithmetic progressions", arXiv:2312.06096,
   https://arxiv.org/abs/2312.06096, DOI: https://doi.org/10.1142/S0218196725500341. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_06096.Quotient

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Apéry-Set Reduction for Quotients of Numerical Semigroups

Formalization of Section 2 and the
integer-parameter generalization noted in Section 4 of Feihu Liu,
*On quotients of numerical semigroups for almost arithmetic progressions*, `arXiv:2312.06096`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2312_06096.mem_closure_insert_range_iff`,
  `Papers.arxiv_2312_06096.coprime_of_setGcd_insert_range_int`,
  `Papers.arxiv_2312_06096.coprime_of_setGcd_insert_range_mul`,
  `Papers.arxiv_2312_06096.two_mul_dvd_sub_mul_sub_one`: indexed generator membership,
  coprimality extraction, and parity divisibility.
- `Papers.arxiv_2312_06096.IsCoeffsRepr`, `Papers.arxiv_2312_06096.IsCoeffsReprNat`,
  `Papers.arxiv_2312_06096.minIntCoeffSum`, `Papers.arxiv_2312_06096.minCoeffSum`,
  `Papers.arxiv_2312_06096.quotientAperyCand`,
  `Papers.arxiv_2312_06096.natQuotientAperyCand`: guarded minimum-sum problem `O_B(M)` over `ℤ`
  and `ℕ` and intermediate quotient Apéry candidate `N_{dr,p}(m)`.
- `Papers.arxiv_2312_06096.isLeast_aperyElem_numericalQuotient_int`,
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_int_eq_csInf`,
  `Papers.arxiv_2312_06096.isLeast_aperyElem_numericalQuotient`,
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_eq_sInf`,
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_eq_of_isLeast`,
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_int_eq_of_isLeast`: Apéry-set reduction
  for `⟨a, ha + d b₁, …, ha + d bₖ⟩ / p` over both `ℤ` (`d ≠ 0`, `ha + dbᵢ > 0`) and `ℕ`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2312.06096`).

- Section 2:
  `Papers.arxiv_2312_06096.minCoeffSum`, `Papers.arxiv_2312_06096.minIntCoeffSum`,
  `Papers.arxiv_2312_06096.quotientAperyCand`, `Papers.arxiv_2312_06096.natQuotientAperyCand`,
  `Papers.arxiv_2312_06096.isLeast_aperyElem_numericalQuotient`,
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_eq_sInf`,
  `Papers.arxiv_2312_06096.isLeast_aperyElem_numericalQuotient_int`,
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_int_eq_csInf`.
- Section 4 (Concluding Remark, `lines 449–451`):
  `Papers.arxiv_2312_06096.isLeast_aperyElem_numericalQuotient_int`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06096

open AddSubmonoid

section ClosureRangeAndGcd

/-- Membership characterization for `AddSubmonoid.closure (insert a (Set.range g))`. -/
theorem mem_closure_insert_range_iff {k a n : ℕ} {g : Fin k → ℕ} :
    n ∈ AddSubmonoid.closure (insert a (Set.range g)) ↔
      ∃ (u : ℕ) (x : Fin k → ℕ), n = u * a + ∑ i, x i * g i := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨i, rfl⟩
      · exact ⟨1, 0, by simp⟩
      · refine ⟨0, Pi.single i 1, ?_⟩
        simp [Pi.single_apply]
    | zero => exact ⟨0, 0, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      obtain ⟨u₁, x₁, rfl⟩ := ih₁
      obtain ⟨u₂, x₂, rfl⟩ := ih₂
      refine ⟨u₁ + u₂, x₁ + x₂, ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
  · rintro ⟨u, x, rfl⟩
    refine add_mem ?_ (AddSubmonoid.sum_mem _ fun i _ ↦ ?_)
    · simpa [smul_eq_mul] using nsmul_mem (subset_closure (Set.mem_insert a _)) u
    · simpa [smul_eq_mul] using nsmul_mem
        (subset_closure (Set.mem_insert_of_mem a (Set.mem_range_self i))) (x i)

/-- If `insert a (Set.range fun i ↦ (h * a + d * b i).toNat)` has gcd `1` with all terms
nonnegative, then `a` is coprime to `d.natAbs`. -/
theorem coprime_of_setGcd_insert_range_int {k a h : ℕ} {d : ℤ} {b : Fin k → ℤ}
    (hnonneg : ∀ i, 0 ≤ (h : ℤ) * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ ((h : ℤ) * a + d * b i).toNat)) = 1) :
    a.Coprime d.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set c := a.gcd d.natAbs
  have hca : c ∣ a := Nat.gcd_dvd_left a d.natAbs
  have hcd : c ∣ d.natAbs := Nat.gcd_dvd_right a d.natAbs
  have hcd_z : (c : ℤ) ∣ d := Int.natCast_dvd.mpr hcd
  have hca_z : (c : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr hca
  have hc_set : c ∣ Nat.setGcd (insert a (Set.range fun i ↦ ((h : ℤ) * a + d * b i).toNat)) := by
    rw [Nat.dvd_setGcd_iff]
    rintro m (rfl | ⟨i, rfl⟩)
    · exact hca
    · rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (hnonneg i)]
      exact dvd_add (dvd_mul_of_dvd_right hca_z _) (dvd_mul_of_dvd_left hcd_z _)
  rw [hgcd] at hc_set
  exact Nat.dvd_one.mp hc_set

/-- If `insert a (Set.range fun i ↦ d * b i)` has gcd `1`, then `a.Coprime d` and
`insert a (Set.range b)` also has gcd `1`. -/
theorem coprime_of_setGcd_insert_range_mul {k a d : ℕ} {b : Fin k → ℕ}
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ d * b i)) = 1) :
    a.Coprime d ∧ Nat.setGcd (insert a (Set.range b)) = 1 := by
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : a.gcd d ∣ Nat.setGcd (insert a (Set.range fun i ↦ d * b i)) := by
      rw [Nat.dvd_setGcd_iff]
      rintro m (hm | ⟨i, rfl⟩)
      · exact hm ▸ Nat.gcd_dvd_left a d
      · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right a d) _
    rw [hgcd] at hdvd
    exact Nat.dvd_one.mp hdvd
  · refine Nat.dvd_one.mp ?_
    rw [← hgcd, Nat.dvd_setGcd_iff]
    rintro m (hm | ⟨i, rfl⟩)
    · subst hm; exact Nat.setGcd_dvd_of_mem (Set.mem_insert _ _)
    · exact dvd_mul_of_dvd_right
        (Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem a (Set.mem_range_self i))) _

/-- Parity divisibility: if `p ∣ a` and `a.Coprime d`, then `2 * p ∣ (a - p) * (d - 1)`. -/
theorem two_mul_dvd_sub_mul_sub_one {a d p : ℕ} (hpa : p ∣ a) (had : a.Coprime d) :
    2 * p ∣ (a - p) * (d - 1) := by
  obtain ⟨q, rfl⟩ := hpa
  rcases Nat.eq_zero_or_pos q with rfl | _
  · simp
  have hsub : p * q - p = p * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hsub, mul_assoc, mul_comm 2 p]
  refine mul_dvd_mul_left p ?_
  have hqd : q.Coprime d := had.coprime_dvd_left (dvd_mul_left q p)
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hd_odd : Odd d := by
      rw [← Nat.not_even_iff_odd]
      intro hd_even
      have h2 : 2 ∣ q.gcd d := Nat.dvd_gcd (even_iff_two_dvd.mp ⟨k, hk⟩)
        (even_iff_two_dvd.mp hd_even)
      rw [hqd.gcd_eq_one] at h2
      omega
    obtain ⟨m, hm⟩ := hd_odd
    exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
  · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _

end ClosureRangeAndGcd

section CoeffSumMinimization

/-- Representability of an integer `M` as a nonnegative integer combination `∑ i, x i * b i`. -/
def IsCoeffsRepr {k : ℕ} (b : Fin k → ℤ) (M : ℤ) : Prop :=
  ∃ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M

/-- Characterization of `IsCoeffsRepr`. -/
@[simp, grind =]
theorem isCoeffsRepr_iff {k : ℕ} {b : Fin k → ℤ} {M : ℤ} :
    IsCoeffsRepr b M ↔ ∃ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M := by
  rfl

/-- Representability of a natural number `M` as a natural-number combination `∑ i, x i * b i`. -/
def IsCoeffsReprNat {k : ℕ} (b : Fin k → ℕ) (M : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, ∑ i, x i * b i = M

/-- Characterization of `IsCoeffsReprNat`. -/
@[simp, grind =]
theorem isCoeffsReprNat_iff {k : ℕ} {b : Fin k → ℕ} {M : ℕ} :
    IsCoeffsReprNat b M ↔ ∃ x : Fin k → ℕ, ∑ i, x i * b i = M := by
  rfl

/-- Cast compatibility between `IsCoeffsRepr` and `IsCoeffsReprNat`. -/
theorem isCoeffsRepr_natCast_iff {k : ℕ} {b : Fin k → ℕ} {M : ℕ} :
    IsCoeffsRepr (fun i ↦ (b i : ℤ)) (M : ℤ) ↔ IsCoeffsReprNat b M := by
  simp only [isCoeffsRepr_iff, isCoeffsReprNat_iff]
  refine exists_congr fun x ↦ ?_
  norm_cast

/-- Minimum coefficient sum `O_B(M) = min {∑ i, x i | ∑ i, x i * b i = M, x i ∈ ℕ}` over `ℤ`
(defaulting to `0` when `M` is not representable). -/
noncomputable def minIntCoeffSum {k : ℕ} (b : Fin k → ℤ) (M : ℤ) : ℕ :=
  sInf {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M ∧ ∑ i, x i = s}

/-- Definitional unfolding of `minIntCoeffSum`. -/
theorem minIntCoeffSum_def {k : ℕ} (b : Fin k → ℤ) (M : ℤ) :
    minIntCoeffSum b M =
      sInf {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M ∧ ∑ i, x i = s} := by
  rfl

/-- `minIntCoeffSum b 0 = 0` via the zero coefficient tuple. -/
@[simp, grind =]
theorem minIntCoeffSum_zero {k : ℕ} (b : Fin k → ℤ) : minIntCoeffSum b 0 = 0 := by
  rw [minIntCoeffSum_def]
  exact Nat.le_zero.mp (Nat.sInf_le ⟨0, by simp, by simp⟩)

/-- Any representation `∑ i, (x i : ℤ) * b i = M` bounds `minIntCoeffSum b M` from above. -/
theorem minIntCoeffSum_le {k : ℕ} {b : Fin k → ℤ} {M : ℤ} {x : Fin k → ℕ}
    (hx : ∑ i, (x i : ℤ) * b i = M) :
    minIntCoeffSum b M ≤ ∑ i, x i := by
  rw [minIntCoeffSum_def]
  exact Nat.sInf_le ⟨x, hx, rfl⟩

/-- Whenever `IsCoeffsRepr b M`, there is a coefficient tuple achieving `minIntCoeffSum b M`. -/
theorem exists_eq_minIntCoeffSum {k : ℕ} {b : Fin k → ℤ} {M : ℤ} (hM : IsCoeffsRepr b M) :
    ∃ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M ∧ ∑ i, x i = minIntCoeffSum b M := by
  obtain ⟨x₀, hx₀⟩ := hM
  rw [minIntCoeffSum_def]
  exact Nat.sInf_mem (s := {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M ∧ ∑ i, x i = s})
    ⟨∑ i, x₀ i, x₀, hx₀, rfl⟩

/-- `minIntCoeffSum b M` is the least coefficient sum when `M` is representable. -/
theorem isLeast_minIntCoeffSum {k : ℕ} {b : Fin k → ℤ} {M : ℤ} (hM : IsCoeffsRepr b M) :
    IsLeast {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M ∧ ∑ i, x i = s}
      (minIntCoeffSum b M) := by
  obtain ⟨x, hx, hsum⟩ := exists_eq_minIntCoeffSum hM
  refine ⟨⟨x, hx, hsum⟩, fun s ⟨y, hy, hsy⟩ ↦ ?_⟩
  rw [← hsy]
  exact minIntCoeffSum_le hy

/-- Uniqueness characterization of `minIntCoeffSum`. -/
theorem minIntCoeffSum_eq_of_isLeast {k : ℕ} {b : Fin k → ℤ} {M : ℤ} {w : ℕ}
    (hw : IsLeast {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M ∧ ∑ i, x i = s} w) :
    minIntCoeffSum b M = w := by
  rw [minIntCoeffSum_def]
  exact hw.csInf_eq

/-- Equivalent characterization of `minIntCoeffSum b M = w` when `IsCoeffsRepr b M`. -/
theorem minIntCoeffSum_eq_iff {k : ℕ} {b : Fin k → ℤ} {M : ℤ} (hM : IsCoeffsRepr b M) (w : ℕ) :
    minIntCoeffSum b M = w ↔
      (∃ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M ∧ ∑ i, x i = w) ∧
        ∀ x : Fin k → ℕ, ∑ i, (x i : ℤ) * b i = M → w ≤ ∑ i, x i := by
  constructor
  · rintro rfl
    exact ⟨exists_eq_minIntCoeffSum hM, fun x hx ↦ minIntCoeffSum_le hx⟩
  · rintro ⟨⟨x, hx, hxw⟩, hmin⟩
    exact minIntCoeffSum_eq_of_isLeast ⟨⟨x, hx, hxw⟩, fun s ⟨y, hy, hsy⟩ ↦ hsy ▸ hmin y hy⟩

/-- Minimum coefficient sum `O_B(M) = min {∑ i, x i | ∑ i, x i * b i = M, x i ∈ ℕ}` over `ℕ`
(defaulting to `0` when `M` is not representable). -/
noncomputable def minCoeffSum {k : ℕ} (b : Fin k → ℕ) (M : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, x i * b i = M ∧ ∑ i, x i = s}

/-- Definitional unfolding of `minCoeffSum`. -/
theorem minCoeffSum_def {k : ℕ} (b : Fin k → ℕ) (M : ℕ) :
    minCoeffSum b M =
      sInf {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, x i * b i = M ∧ ∑ i, x i = s} := by
  rfl

/-- `minCoeffSum b M` agrees with `minIntCoeffSum` on coerced `ℕ`-tuples. -/
theorem minCoeffSum_eq_minIntCoeffSum {k : ℕ} (b : Fin k → ℕ) (M : ℕ) :
    minCoeffSum b M = minIntCoeffSum (fun i ↦ (b i : ℤ)) M := by
  rw [minCoeffSum_def, minIntCoeffSum_def]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ and_congr_left fun _ ↦ ?_
  norm_cast

/-- `minCoeffSum b 0 = 0` via the zero coefficient tuple. -/
@[simp, grind =]
theorem minCoeffSum_zero {k : ℕ} (b : Fin k → ℕ) : minCoeffSum b 0 = 0 := by
  rw [minCoeffSum_eq_minIntCoeffSum, Nat.cast_zero, minIntCoeffSum_zero]

/-- Any representation `∑ i, x i * b i = M` bounds `minCoeffSum b M` from above. -/
theorem minCoeffSum_le {k : ℕ} {b : Fin k → ℕ} {M : ℕ} {x : Fin k → ℕ}
    (hx : ∑ i, x i * b i = M) :
    minCoeffSum b M ≤ ∑ i, x i := by
  rw [minCoeffSum_def]
  exact Nat.sInf_le ⟨x, hx, rfl⟩

/-- Whenever `IsCoeffsReprNat b M`, there is a coefficient tuple achieving `minCoeffSum b M`. -/
theorem exists_eq_minCoeffSum {k : ℕ} {b : Fin k → ℕ} {M : ℕ} (hM : IsCoeffsReprNat b M) :
    ∃ x : Fin k → ℕ, ∑ i, x i * b i = M ∧ ∑ i, x i = minCoeffSum b M := by
  obtain ⟨x₀, hx₀⟩ := hM
  rw [minCoeffSum_def]
  exact Nat.sInf_mem (s := {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, x i * b i = M ∧ ∑ i, x i = s})
    ⟨∑ i, x₀ i, x₀, hx₀, rfl⟩

/-- `minCoeffSum b M` is the least coefficient sum when `M` is representable in `ℕ`. -/
theorem isLeast_minCoeffSum {k : ℕ} {b : Fin k → ℕ} {M : ℕ} (hM : IsCoeffsReprNat b M) :
    IsLeast {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, x i * b i = M ∧ ∑ i, x i = s}
      (minCoeffSum b M) := by
  obtain ⟨x, hx, hsum⟩ := exists_eq_minCoeffSum hM
  refine ⟨⟨x, hx, hsum⟩, fun s ⟨y, hy, hsy⟩ ↦ ?_⟩
  rw [← hsy]
  exact minCoeffSum_le hy

/-- Uniqueness characterization of `minCoeffSum`. -/
theorem minCoeffSum_eq_of_isLeast {k : ℕ} {b : Fin k → ℕ} {M w : ℕ}
    (hw : IsLeast {s : ℕ | ∃ x : Fin k → ℕ, ∑ i, x i * b i = M ∧ ∑ i, x i = s} w) :
    minCoeffSum b M = w := by
  rw [minCoeffSum_def]
  exact hw.csInf_eq

/-- Equivalent characterization of `minCoeffSum b M = w` when `IsCoeffsReprNat b M`. -/
theorem minCoeffSum_eq_iff {k : ℕ} {b : Fin k → ℕ} {M : ℕ} (hM : IsCoeffsReprNat b M) (w : ℕ) :
    minCoeffSum b M = w ↔
      (∃ x : Fin k → ℕ, ∑ i, x i * b i = M ∧ ∑ i, x i = w) ∧
        ∀ x : Fin k → ℕ, ∑ i, x i * b i = M → w ≤ ∑ i, x i := by
  constructor
  · rintro rfl
    exact ⟨exists_eq_minCoeffSum hM, fun x hx ↦ minCoeffSum_le hx⟩
  · rintro ⟨⟨x, hx, hxw⟩, hmin⟩
    exact minCoeffSum_eq_of_isLeast ⟨⟨x, hx, hxw⟩, fun s ⟨y, hy, hsy⟩ ↦ hsy ▸ hmin y hy⟩

/-- Intermediate quotient Apéry candidate
`N_{dr,p}(m) = O_B(m a + r p) * (h a / p) + (m a / p + r) d` over `ℤ`. -/
noncomputable def quotientAperyCand {k : ℕ} (a h p r : ℕ) (d : ℤ) (b : Fin k → ℤ)
    (m : ℤ) : ℤ :=
  (minIntCoeffSum b (m * a + r * p) : ℤ) * ((h * a / p : ℕ) : ℤ) +
    (m * ((a / p : ℕ) : ℤ) + r) * d

/-- Definitional unfolding of `quotientAperyCand`. -/
theorem quotientAperyCand_def {k : ℕ} (a h p r : ℕ) (d : ℤ) (b : Fin k → ℤ) (m : ℤ) :
    quotientAperyCand a h p r d b m =
      (minIntCoeffSum b (m * a + r * p) : ℤ) * ((h * a / p : ℕ) : ℤ) +
        (m * ((a / p : ℕ) : ℤ) + r) * d := by
  rfl

/-- Evaluation lemma for `quotientAperyCand`. -/
@[simp, grind =]
theorem quotientAperyCand_eq {k : ℕ} (a h p r : ℕ) (d : ℤ) (b : Fin k → ℤ) (m : ℤ) :
    quotientAperyCand a h p r d b m =
      (minIntCoeffSum b (m * a + r * p) : ℤ) * ((h * a / p : ℕ) : ℤ) +
        (m * ((a / p : ℕ) : ℤ) + r) * d := by
  rw [quotientAperyCand_def]

/-- Natural-number intermediate quotient Apéry candidate
`N_{dr,p}(m) = O_B(m a + r p) * (h a / p) + (m a / p + r) d`. -/
noncomputable def natQuotientAperyCand {k : ℕ} (a h d p : ℕ) (b : Fin k → ℕ)
    (r m : ℕ) : ℕ :=
  minCoeffSum b (m * a + r * p) * (h * a / p) + (m * (a / p) + r) * d

/-- Definitional unfolding of `natQuotientAperyCand`. -/
theorem natQuotientAperyCand_def {k : ℕ} (a h d p : ℕ) (b : Fin k → ℕ) (r m : ℕ) :
    natQuotientAperyCand a h d p b r m =
      minCoeffSum b (m * a + r * p) * (h * a / p) + (m * (a / p) + r) * d := by
  rfl

/-- Evaluation lemma for `natQuotientAperyCand`. -/
@[simp, grind =]
theorem natQuotientAperyCand_eq {k : ℕ} (a h d p : ℕ) (b : Fin k → ℕ) (r m : ℕ) :
    natQuotientAperyCand a h d p b r m =
      minCoeffSum b (m * a + r * p) * (h * a / p) + (m * (a / p) + r) * d := by
  rw [natQuotientAperyCand_def]

/-- Cast compatibility between `natQuotientAperyCand` and `quotientAperyCand`. -/
theorem natQuotientAperyCand_cast_int {k : ℕ} (a h d p : ℕ) (b : Fin k → ℕ) (r m : ℕ) :
    (natQuotientAperyCand a h d p b r m : ℤ) =
      quotientAperyCand a h p r (d : ℤ) (fun i ↦ (b i : ℤ)) (m : ℤ) := by
  rw [natQuotientAperyCand_def, quotientAperyCand_def, minCoeffSum_eq_minIntCoeffSum]
  push_cast
  rfl

end CoeffSumMinimization

section AperyReduction

private lemma modEq_of_mul_modEq_mul_int {a : ℕ} {d x y : ℤ}
    (hd : a.Coprime d.natAbs) (h : d * x ≡ d * y [ZMOD (a : ℤ)]) : x ≡ y [ZMOD (a : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  have hdvd_nat : a ∣ d.natAbs * (y - x).natAbs := by
    rw [← Int.natAbs_mul, ← Int.natCast_dvd]
    simpa [mul_sub] using h
  exact Int.natCast_dvd.mpr (hd.dvd_of_dvd_mul_left hdvd_nat)

private lemma natCast_modEq_of_mul_modEq_int {a p q : ℕ} (ha : 0 < a) (hp : 0 < p) (hpa : p ∣ a)
    {r_int : ℤ} (h : (p : ℤ) * q ≡ (p : ℤ) * r_int [ZMOD (a : ℤ)]) :
    q ≡ (r_int % ((a / p : ℕ) : ℤ)).toNat [MOD a / p] := by
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp
  rw [Int.modEq_iff_dvd] at h
  have hpa_eq : (a : ℤ) = (p : ℤ) * ((a / p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hpa).symm
  have hdvd : ((a / p : ℕ) : ℤ) ∣ r_int - q := by
    rw [hpa_eq, ← mul_sub] at h
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne')).mp h
  have hmod_z : (q : ℤ) ≡ r_int [ZMOD ((a / p : ℕ) : ℤ)] := Int.modEq_iff_dvd.mpr hdvd
  have hpos_z : (0 : ℤ) < ((a / p : ℕ) : ℤ) := Int.natCast_pos.mpr hap_pos
  have hmod_r : r_int ≡ ((r_int % ((a / p : ℕ) : ℤ)).toNat : ℤ) [ZMOD ((a / p : ℕ) : ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos_z.ne')]
    exact (Int.mod_modEq _ _).symm
  exact Int.natCast_modEq_iff.mp (hmod_z.trans hmod_r)

/-- **Apéry-set reduction over `ℤ`** (Proposition `\ref{0202}` and Section 4 Concluding Remark):
for `0 < a`, `0 < p` with `p ∣ a`, `d : ℤ`, `b : Fin k → ℤ` with `0 < h a + d bᵢ` for all `i`,
coprime generators `A = (a, h a + d b₁, …, h a + d bₖ)`, and `r : ℕ`, the Apéry element
`N_{dr, p}` of `(⟨A⟩ / p)` in residue class `dr mod (a / p)` is the minimum of
`quotientAperyCand a h p r d b m` over all `m : ℤ` for which `m a + r p` is representable by `b`.
-/
theorem isLeast_aperyElem_numericalQuotient_int {k a h p r : ℕ} {d : ℤ} {b : Fin k → ℤ}
    (ha : 0 < a) (hp : 0 < p) (hpa : p ∣ a)
    (hpos : ∀ i, 0 < (h : ℤ) * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ ((h : ℤ) * a + d * b i).toNat)) = 1) :
    IsLeast
      {n : ℤ | ∃ m : ℤ, IsCoeffsRepr b (m * a + r * p) ∧
        n = quotientAperyCand a h p r d b m}
      (aperyElem (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i ↦
        ((h : ℤ) * a + d * b i).toNat))) p) (a / p)
        ((d * (r : ℤ) % ((a / p : ℕ) : ℤ)).toNat) : ℤ) := by
  let g : Fin k → ℕ := fun i ↦ ((h : ℤ) * a + d * b i).toNat
  let S : AddSubmonoid ℕ := AddSubmonoid.closure (insert a (Set.range g))
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hgcd
  have hQ : (numericalQuotient S p).IsNumericalSemigroup :=
    isNumericalSemigroup_numericalQuotient hS p
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp
  have hpa_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
  have hpa_z : (p : ℤ) * ((a / p : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast hpa_eq
  have had : a.Coprime d.natAbs :=
    coprime_of_setGcd_insert_range_int (fun i ↦ (hpos i).le) hgcd
  let r' : ℕ := (d * (r : ℤ) % ((a / p : ℕ) : ℤ)).toNat
  let w : ℕ := aperyElem (numericalQuotient S p) (a / p) r'
  have hw_least : IsLeast {x ∈ numericalQuotient S p | x ≡ r' [MOD a / p]} w :=
    isLeast_aperyElem hQ hap_pos r'
  have hg_z : ∀ i, (g i : ℤ) = (h : ℤ) * a + d * b i :=
    fun i ↦ Int.toNat_of_nonneg (hpos i).le
  have hha_eq : (p : ℤ) * ((h * a / p : ℕ) : ℤ) = (h : ℤ) * a := by
    exact_mod_cast Nat.mul_div_cancel' (dvd_mul_of_dvd_right hpa h)
  have hcand_val : ∀ (m : ℤ) (x : Fin k → ℕ), ∑ i, (x i : ℤ) * b i = m * a + r * p →
      (p : ℤ) * (((∑ i, x i : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) +
          (m * ((a / p : ℕ) : ℤ) + r) * d) = ((∑ i, x i * g i : ℕ) : ℤ) := by
    intro m x hx
    push_cast
    calc
      (p : ℤ) * ((∑ i, (x i : ℤ)) * ((h * a / p : ℕ) : ℤ) +
          (m * ((a / p : ℕ) : ℤ) + r) * d)
        = (∑ i, (x i : ℤ)) * ((p : ℤ) * ((h * a / p : ℕ) : ℤ)) +
            d * (m * ((p : ℤ) * ((a / p : ℕ) : ℤ)) + r * p) := by ring
      _ = (∑ i, (x i : ℤ)) * ((h : ℤ) * a) + d * (m * a + r * p) := by rw [hha_eq, hpa_z]
      _ = (∑ i, (x i : ℤ)) * ((h : ℤ) * a) + d * ∑ i, (x i : ℤ) * b i := by rw [hx]
      _ = ∑ i, (x i : ℤ) * ((h : ℤ) * a + d * b i) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, (x i : ℤ) * (g i : ℤ) := Finset.sum_congr rfl fun i _ ↦ by rw [hg_z]
  have hcand_mod : ∀ (m : ℤ) (x : Fin k → ℕ), ∑ i, (x i : ℤ) * b i = m * a + r * p →
      (w : ℤ) ≤ ((∑ i, x i : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) +
          (m * ((a / p : ℕ) : ℤ) + r) * d := by
    intro m x hx
    set val : ℤ :=
      ((∑ i, x i : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) + (m * ((a / p : ℕ) : ℤ) + r) * d
    have hval_mul : (p : ℤ) * val = ((∑ i, x i * g i : ℕ) : ℤ) := hcand_val m x hx
    have hval0 : 0 ≤ val :=
      nonneg_of_mul_nonneg_right (hval_mul.symm ▸ Int.natCast_nonneg _) (Int.natCast_pos.mpr hp)
    set q : ℕ := val.toNat
    have hq_z : (q : ℤ) = val := Int.toNat_of_nonneg hval0
    have hpq : p * q = ∑ i, x i * g i := by
      exact_mod_cast (hq_z.symm ▸ hval_mul)
    have hq_mem : q ∈ numericalQuotient S p := by
      rw [mem_numericalQuotient_iff, hpq]
      exact mem_closure_insert_range_iff.mpr ⟨0, x, by simp⟩
    have hmod_z : (p : ℤ) * q ≡ (p : ℤ) * (d * r) [ZMOD (a : ℤ)] := by
      have heq_q : (p : ℤ) * q =
          ((∑ i, x i : ℕ) : ℤ) * ((h : ℤ) * a) + d * (m * a) + (p : ℤ) * (d * r) := by
        rw [hq_z]
        calc
          (p : ℤ) * (((∑ i, x i : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) +
              (m * ((a / p : ℕ) : ℤ) + r) * d)
            = ((∑ i, x i : ℕ) : ℤ) * ((p : ℤ) * ((h * a / p : ℕ) : ℤ)) +
                d * m * ((p : ℤ) * ((a / p : ℕ) : ℤ)) + (p : ℤ) * (d * r) := by ring
          _ = ((∑ i, x i : ℕ) : ℤ) * ((h : ℤ) * a) + d * (m * a) + (p : ℤ) * (d * r) := by
              rw [hha_eq, hpa_z]; ring
      rw [heq_q, Int.modEq_iff_dvd]
      refine ⟨-(((∑ i, x i : ℕ) : ℤ) * h + d * m), ?_⟩
      ring
    have hq_mod : q ≡ r' [MOD a / p] := natCast_modEq_of_mul_modEq_int ha hp hpa hmod_z
    have hw_le : (w : ℤ) ≤ q := Int.ofNat_le.mpr (hw_least.2 ⟨hq_mem, hq_mod⟩)
    linarith [hq_z]
  constructor
  · have hpw_mem : p * w ∈ S := mem_numericalQuotient_iff.mp hw_least.1.1
    obtain ⟨u, x, hux⟩ := mem_closure_insert_range_iff.mp hpw_mem
    have hu0 : u = 0 := by
      by_contra hu_ne
      have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero hu_ne
      have hpw_ge : a ≤ p * w := by
        calc
          a = 1 * a := (one_mul a).symm
          _ ≤ u * a := Nat.mul_le_mul_right a hu_pos
          _ ≤ u * a + ∑ i, x i * g i := Nat.le_add_right _ _
          _ = p * w := hux.symm
      have hw_ge : a / p ≤ w := by
        rw [← hpa_eq] at hpw_ge
        exact Nat.le_of_mul_le_mul_left hpw_ge hp
      have hsub_mem : w - a / p ∈ numericalQuotient S p := by
        rw [mem_numericalQuotient_iff]
        have hmul_sub : p * (w - a / p) = (u - 1) * a + ∑ i, x i * g i := by
          rw [Nat.mul_sub_left_distrib, hpa_eq, hux]
          have hua : a ≤ u * a := Nat.le_mul_of_pos_left a hu_pos
          have hsub_a : u * a - a = (u - 1) * a := by rw [Nat.sub_mul, one_mul]
          omega
        rw [hmul_sub]
        exact mem_closure_insert_range_iff.mpr ⟨u - 1, x, rfl⟩
      have hsub_mod : w - a / p ≡ r' [MOD a / p] := by
        have hmod_w := hw_least.1.2
        rw [← Nat.sub_add_cancel hw_ge] at hmod_w
        simpa [Nat.ModEq, Nat.add_mod_right] using hmod_w
      have hw_le_sub : w ≤ w - a / p := hw_least.2 ⟨hsub_mem, hsub_mod⟩
      omega
    subst hu0
    rw [zero_mul, zero_add] at hux
    have hpw_z : (p : ℤ) * w =
        ((∑ i, x i : ℕ) : ℤ) * ((h : ℤ) * a) + d * ∑ i, (x i : ℤ) * b i := by
      have hx_z : ((p * w : ℕ) : ℤ) = ((∑ i, x i * g i : ℕ) : ℤ) := congrArg Nat.cast hux
      push_cast at hx_z ⊢
      rw [hx_z, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hg_z i]
      ring
    have hmod_w_r : (w : ℤ) ≡ d * (r : ℤ) [ZMOD ((a / p : ℕ) : ℤ)] := by
      have hw_mod := Int.natCast_modEq_iff.mpr hw_least.1.2
      have hap_z : (0 : ℤ) < ((a / p : ℕ) : ℤ) := Int.natCast_pos.mpr hap_pos
      have hr'_z : (r' : ℤ) = d * (r : ℤ) % ((a / p : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hap_z.ne')
      rw [hr'_z] at hw_mod
      exact hw_mod.trans (Int.mod_modEq _ _)
    have hmod_pw : (p : ℤ) * w ≡ d * ((r : ℤ) * p) [ZMOD (a : ℤ)] := by
      obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod_w_r
      rw [Int.modEq_iff_dvd]
      refine ⟨c, ?_⟩
      linear_combination (p : ℤ) * hc + c * hpa_z
    have hmod_dx : d * ∑ i, (x i : ℤ) * b i ≡ d * ((r : ℤ) * p) [ZMOD (a : ℤ)] := by
      have hmod_left : d * ∑ i, (x i : ℤ) * b i ≡ (p : ℤ) * w [ZMOD (a : ℤ)] := by
        rw [hpw_z, Int.modEq_iff_dvd]
        exact ⟨((∑ i, x i : ℕ) : ℤ) * h, by ring⟩
      exact hmod_left.trans hmod_pw
    have hmod_x : ∑ i, (x i : ℤ) * b i ≡ (r : ℤ) * p [ZMOD (a : ℤ)] :=
      modEq_of_mul_modEq_mul_int had hmod_dx
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod_x.symm
    have hsum_eq : ∑ i, (x i : ℤ) * b i = m * a + r * p := by linarith
    refine ⟨m, ⟨x, hsum_eq⟩, ?_⟩
    have hw_cand_eq : (w : ℤ) =
        ((∑ i, x i : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) + (m * ((a / p : ℕ) : ℤ) + r) * d := by
      apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne')
      have h1 := hcand_val m x hsum_eq
      have hx_eq : ((∑ i, x i * g i : ℕ) : ℤ) = (p : ℤ) * w := by exact_mod_cast hux.symm
      linarith
    rw [quotientAperyCand_def, hw_cand_eq]
    rcases Nat.eq_zero_or_pos h with rfl | hh_pos
    · simp
    · have hhap_pos : 0 < h * a / p :=
        Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hh_pos ha) (dvd_mul_of_dvd_right hpa h)) hp
      have hx_least : minIntCoeffSum b (m * a + r * p) = ∑ i, x i := by
        refine minIntCoeffSum_eq_of_isLeast ⟨⟨x, hsum_eq, rfl⟩, fun s ⟨y, hy, hsy⟩ ↦ ?_⟩
        rw [← hsy]
        have hle := hcand_mod m y hy
        rw [hw_cand_eq] at hle
        have hmul_z : ((∑ i, x i : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) ≤
            ((∑ i, y i : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) := by linarith
        exact Nat.le_of_mul_le_mul_right (by exact_mod_cast hmul_z) hhap_pos
      rw [hx_least]
  · rintro n ⟨m, hm_repr, rfl⟩
    obtain ⟨x, hx, hx_min⟩ := exists_eq_minIntCoeffSum hm_repr
    rw [quotientAperyCand_def, ← hx_min]
    exact hcand_mod m x hx

/-- `csInf` form of **Apéry-set reduction over `ℤ`** (Proposition `\ref{0202}` and
Equation `\eqref{0203}` over `ℤ`). -/
theorem aperyElem_numericalQuotient_int_eq_csInf {k a h p r : ℕ} {d : ℤ} {b : Fin k → ℤ}
    (ha : 0 < a) (hp : 0 < p) (hpa : p ∣ a)
    (hpos : ∀ i, 0 < (h : ℤ) * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ ((h : ℤ) * a + d * b i).toNat)) = 1) :
    (aperyElem (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i ↦
        ((h : ℤ) * a + d * b i).toNat))) p) (a / p)
        ((d * (r : ℤ) % ((a / p : ℕ) : ℤ)).toNat) : ℤ) =
      sInf {n : ℤ | ∃ m : ℤ, IsCoeffsRepr b (m * a + r * p) ∧
        n = quotientAperyCand a h p r d b m} :=
  (isLeast_aperyElem_numericalQuotient_int ha hp hpa hpos hgcd).csInf_eq.symm

/-- **Apéry-set reduction over `ℕ`** (Proposition `\ref{0202}` and Equation `\eqref{0203}`):
for `0 < a`, `d : ℕ`, `0 < p` with `p ∣ a`, `b : Fin k → ℕ` with `0 < h a + d bᵢ`,
coprime generators `A = (a, h a + d b₁, …, h a + d bₖ)`, and `0 ≤ r < a / p`, the Apéry element
`N_{dr, p}` of `(⟨A⟩ / p)` in residue class `dr mod (a / p)` is the least element of
`{natQuotientAperyCand a h d p b r m | m ∈ ℕ, IsCoeffsReprNat b (m a + r p)}`. -/
theorem isLeast_aperyElem_numericalQuotient {k a h d p r : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (hp : 0 < p) (hpa : p ∣ a)
    (hpos : ∀ i, 0 < h * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ h * a + d * b i)) = 1)
    (hr : r < a / p) :
    IsLeast
      {n : ℕ | ∃ m : ℕ, IsCoeffsReprNat b (m * a + r * p) ∧
        n = natQuotientAperyCand a h d p b r m}
      (aperyElem (numericalQuotient
          (AddSubmonoid.closure (insert a (Set.range fun i ↦ h * a + d * b i))) p)
        (a / p) (d * r)) := by
  have hpos_z : ∀ i, 0 < (h : ℤ) * a + (d : ℤ) * (b i : ℤ) := fun i ↦ by exact_mod_cast hpos i
  have hfun : (fun i ↦ ((h : ℤ) * a + (d : ℤ) * (b i : ℤ)).toNat) =
      fun i ↦ h * a + d * b i := funext fun i ↦ by
    exact_mod_cast Int.toNat_of_nonneg (hpos_z i).le
  have hgcd_z : Nat.setGcd (insert a (Set.range fun i ↦
      ((h : ℤ) * a + (d : ℤ) * (b i : ℤ)).toNat)) = 1 := by
    rw [hfun]
    exact hgcd
  have hleast_z := isLeast_aperyElem_numericalQuotient_int (r := r) ha hp hpa hpos_z hgcd_z
  have hr_eq : ((d : ℤ) * (r : ℤ) % ((a / p : ℕ) : ℤ)).toNat = (d * r) % (a / p) := by norm_cast
  have hap_eq : aperyElem (numericalQuotient (AddSubmonoid.closure
      (insert a (Set.range fun i ↦ h * a + d * b i))) p) (a / p) (d * r) =
      aperyElem (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i ↦
        ((h : ℤ) * a + (d : ℤ) * (b i : ℤ)).toNat))) p)
        (a / p) ((d : ℤ) * (r : ℤ) % ((a / p : ℕ) : ℤ)).toNat := by
    rw [hfun, hr_eq, aperyElem_mod]
  rw [hap_eq]
  have hm_nonneg : ∀ (m : ℤ), IsCoeffsRepr (fun i ↦ (b i : ℤ)) (m * a + r * p) → 0 ≤ m := by
    rintro m ⟨x, hx⟩
    have hsum_nonneg : (0 : ℤ) ≤ m * a + r * p := by
      rw [← hx]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hrp_lt : r * p < a := by
      calc
        r * p < (a / p) * p := Nat.mul_lt_mul_of_pos_right hr hp
        _ = a := by rw [mul_comm]; exact Nat.mul_div_cancel' hpa
    by_contra! hm_neg
    have hmul_le : m * (a : ℤ) ≤ -1 * (a : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    linarith
  constructor
  · rcases hleast_z.1 with ⟨m, hm_repr, hm_eq⟩
    obtain ⟨m_n, rfl⟩ := Int.eq_ofNat_of_zero_le (hm_nonneg m hm_repr)
    have hm_nat : IsCoeffsReprNat b (m_n * a + r * p) := by
      rw [← isCoeffsRepr_natCast_iff]
      simpa using hm_repr
    refine ⟨m_n, hm_nat, ?_⟩
    rw [← Int.ofNat_inj, natQuotientAperyCand_cast_int]
    simpa using hm_eq
  · rintro n ⟨m, hm_nat, rfl⟩
    have hm_z : IsCoeffsRepr (fun i ↦ (b i : ℤ)) ((m : ℤ) * a + r * p) := by
      rw [← isCoeffsRepr_natCast_iff] at hm_nat
      simpa using hm_nat
    exact_mod_cast hleast_z.2 ⟨(m : ℤ), hm_z, natQuotientAperyCand_cast_int a h d p b r m⟩

/-- `sInf` form of **Apéry-set reduction over `ℕ`** (Proposition `\ref{0202}` and
Equation `\eqref{0203}`). -/
theorem aperyElem_numericalQuotient_eq_sInf {k a h d p r : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (hp : 0 < p) (hpa : p ∣ a)
    (hpos : ∀ i, 0 < h * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ h * a + d * b i)) = 1)
    (hr : r < a / p) :
    aperyElem (numericalQuotient
          (AddSubmonoid.closure (insert a (Set.range fun i ↦ h * a + d * b i))) p)
        (a / p) (d * r) =
      sInf {n : ℕ | ∃ m : ℕ, IsCoeffsReprNat b (m * a + r * p) ∧
        n = natQuotientAperyCand a h d p b r m} :=
  (isLeast_aperyElem_numericalQuotient ha hp hpa hpos hgcd hr).csInf_eq.symm

/-- Direct evaluation criterion for `aperyElem` via a minimizing `m₀ : ℕ` in
`natQuotientAperyCand`. -/
theorem aperyElem_numericalQuotient_eq_of_isLeast {k a h d p r m₀ : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (hp : 0 < p) (hpa : p ∣ a)
    (hpos : ∀ i, 0 < h * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ h * a + d * b i)) = 1)
    (hr : r < a / p)
    (hm₀ : IsCoeffsReprNat b (m₀ * a + r * p))
    (hmin : ∀ m : ℕ, IsCoeffsReprNat b (m * a + r * p) →
      natQuotientAperyCand a h d p b r m₀ ≤ natQuotientAperyCand a h d p b r m) :
    aperyElem (numericalQuotient
          (AddSubmonoid.closure (insert a (Set.range fun i ↦ h * a + d * b i))) p)
        (a / p) (d * r) =
      natQuotientAperyCand a h d p b r m₀ :=
  (isLeast_aperyElem_numericalQuotient ha hp hpa hpos hgcd hr).unique
    ⟨⟨m₀, hm₀, rfl⟩, fun _ ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ hmin m hm⟩

/-- Direct evaluation criterion for `aperyElem` via an explicit minimizing value `w : ℤ` over
`m : ℤ` in `quotientAperyCand`. -/
theorem aperyElem_numericalQuotient_int_eq_of_isLeast {k a h p r : ℕ} {d : ℤ} {b : Fin k → ℤ}
    {w : ℤ} (ha : 0 < a) (hp : 0 < p) (hpa : p ∣ a)
    (hpos : ∀ i, 0 < (h : ℤ) * a + d * b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ ((h : ℤ) * a + d * b i).toNat)) = 1)
    (hw_mem : ∃ m₀ : ℤ, IsCoeffsRepr b (m₀ * a + r * p) ∧
      w = quotientAperyCand a h p r d b m₀)
    (hw_le : ∀ m : ℤ, IsCoeffsRepr b (m * a + r * p) →
      w ≤ quotientAperyCand a h p r d b m) :
    (aperyElem (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i ↦
        ((h : ℤ) * a + d * b i).toNat))) p) (a / p)
        ((d * (r : ℤ) % ((a / p : ℕ) : ℤ)).toNat) : ℤ) = w :=
  (isLeast_aperyElem_numericalQuotient_int ha hp hpa hpos hgcd).unique
    ⟨hw_mem, fun _ ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ hw_le m hm⟩

end AperyReduction

end Papers.arxiv_2312_06096
