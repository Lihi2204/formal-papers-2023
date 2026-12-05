module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2307_10645.Height
public import Papers.arxiv_2307_10645.PolynomialCert

/-!
# Bridge Between Degree-Batch Certificates and Cantor Table Sets

Connects `Papers.arxiv_2307_10645.checkDegreeBatchBool` from `PolynomialCert` to
`Papers.arxiv_2307_10645.cantorRealDegreeSet` and `Papers.arxiv_2307_10645.phiCount` from
`Height`, and supplies generic closed-form root and refined-interval verification lemmas for
Tables 1--7 and Table 9 of Wolfdieter Lang, *Cantor's List of Real Algebraic Numbers of Heights
1 to 7* (`arXiv:2307.10645v1`, `https://arxiv.org/abs/2307.10645`,
`CantorAlgNr.tex`).

## Main declarations

* `Papers.arxiv_2307_10645.cantorRealDegreeSet_eq_of_checkDegreeBatchBool`,
  `Papers.arxiv_2307_10645.phiCount_eq_of_checkDegreeBatchBool`,
  `Papers.arxiv_2307_10645.cantorRealDegreeSet_eq_empty_of_checkDegreeBatchBool`: exact
  characterization of `cantorRealDegreeSet n k` and `phiCount n k` from a passing batch certificate
  (`k ≤ 5`).
* `Papers.arxiv_2307_10645.bracketRoot_mem_cantorRealDegreeSet_of_batch`,
  `Papers.arxiv_2307_10645.cantorHeight_bracketRoot_of_batch`,
  `Papers.arxiv_2307_10645.natDegree_minpoly_bracketRoot_of_batch`,
  `Papers.arxiv_2307_10645.bracketRoot_mem_Ioo_of_batch`,
  `Papers.arxiv_2307_10645.aeval_bracketRoot_of_batch`,
  `Papers.arxiv_2307_10645.primitiveMinpoly_bracketRoot_of_batch`: certified height, degree,
  minimal polynomial, and isolating-interval properties for batch root entries.
* `Papers.arxiv_2307_10645.hasBatchBracket`, `Papers.arxiv_2307_10645.checkRatInt`,
  `Papers.arxiv_2307_10645.checkQuadSurdInt`, `Papers.arxiv_2307_10645.checkGoldenSurdInt`,
  `Papers.arxiv_2307_10645.checkPureRootPosInt`, `Papers.arxiv_2307_10645.checkPureRootNegInt`,
  `Papers.arxiv_2307_10645.checkSubBracket`, and `*_of_hasBatch` corollaries: decidable pure-`ℤ`
  entry lookup, closed-form verification, and 10-digit sub-interval refinement certificates.

## Source correspondence

* `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Sections 1--2,
  Tables 1--7 and Table 9: exhaustive characterization and closed-form/interval verification of
  real algebraic numbers of heights `n ≤ 7` and degrees `k ≤ 5`.
-/

@[expose] public section

namespace Papers.arxiv_2307_10645

open Polynomial

private lemma cantorRealDegreeSet_eq_certSet (n k : ℕ) :
    cantorRealDegreeSet n k =
      {x : ℝ | ∃ P : ℤ[X], P.IsPrimitive ∧ 0 < P.leadingCoeff ∧ Irreducible P ∧
        P.natDegree = k ∧
        (∑ j ∈ Finset.range (k + 1), (P.coeff j).natAbs) + k - 1 = n ∧
        (2 ≤ k → P.coeff 0 ≠ 0) ∧ aeval x P = 0} := by
  rw [cantorRealDegreeSet_eq_biUnion_roots]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset, mem_cantorPolySet,
    exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, ⟨hprim, hlc, hirr, hdeg, hht⟩, hx⟩
    have hP0 : P ≠ 0 := hirr.ne_zero
    have hmap0 : P.map (Int.castRingHom ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP0
    rw [Polynomial.mem_roots hmap0, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← algebraMap_int_eq, ← Polynomial.aeval_def] at hx
    refine ⟨P, hprim, hlc, hirr, hdeg, ?_, fun hk2 ↦ ?_, hx⟩
    · simpa [cantorHeightPoly_def, cantorK_def, hdeg] using hht
    · intro hc0
      obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hQ0 : Q ≠ 0 := fun h ↦ by
        rw [h, mul_zero] at hQ
        exact hP0 hQ
      have hQdeg : Q.natDegree = P.natDegree - 1 := by
        have := congrArg Polynomial.natDegree hQ
        rw [Polynomial.natDegree_mul X_ne_zero hQ0, Polynomial.natDegree_X] at this
        omega
      rcases hirr.isUnit_or_isUnit hQ with hu | hu
      · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
      · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by omega)
  · rintro ⟨P, hprim, hlc, hirr, hdeg, hsum, _, hx⟩
    have hP0 : P ≠ 0 := hirr.ne_zero
    have hmap0 : P.map (Int.castRingHom ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP0
    refine ⟨P, ⟨hprim, hlc, hirr, hdeg, ?_⟩, ?_⟩
    · simpa [cantorHeightPoly_def, cantorK_def, hdeg] using hsum
    · rw [Polynomial.mem_roots hmap0, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← algebraMap_int_eq, ← Polynomial.aeval_def]
      exact hx

private lemma intListToPoly_replicate_zero (k : ℕ) (a : ℤ) :
    intListToPoly (List.replicate k 0 ++ [a]) = C a * X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, intListToPoly_cons, map_zero, zero_add, ih,
      pow_succ']
    ring

private lemma intListToPoly_binomial {m : ℕ} (hm : 1 ≤ m) (a₀ aₖ : ℤ) :
    intListToPoly (a₀ :: List.replicate (m - 1) 0 ++ [aₖ]) = C aₖ * X ^ m + C a₀ := by
  rw [List.cons_append, intListToPoly_cons, intListToPoly_replicate_zero, ← mul_assoc,
    mul_comm X (C aₖ), mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, add_comm]

/-- A passing `checkDegreeBatchBool n k batch` certificate (`k ≤ 5`) identifies
`cantorRealDegreeSet n k`, proves duplicate-freeness of `batchRoots batch`, and determines
`phiCount n k`. -/
theorem cantorRealDegreeSet_eq_of_checkDegreeBatchBool {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true) :
    cantorRealDegreeSet n k = ((batchRoots batch).toFinset : Set ℝ) ∧
      (batchRoots batch).Nodup ∧
      phiCount n k = (batch.map fun e ↦ e.2.length).sum := by
  have hc := cantorRoots_of_checkDegreeBatchBool hk5 hbatch
  refine ⟨(cantorRealDegreeSet_eq_certSet n k).trans hc.1, hc.2.1, ?_⟩
  rw [phiCount_def, cantorRealDegreeSet_eq_certSet, hc.2.2]

/-- Extracts `phiCount n k` directly from a passing `checkDegreeBatchBool n k batch`
certificate (`k ≤ 5`). -/
theorem phiCount_eq_of_checkDegreeBatchBool {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true) :
    phiCount n k = (batch.map fun e ↦ e.2.length).sum :=
  (cantorRealDegreeSet_eq_of_checkDegreeBatchBool hk5 hbatch).2.2

/-- If a certified batch (`k ≤ 5`) has no brackets, then `cantorRealDegreeSet n k = ∅`. -/
theorem cantorRealDegreeSet_eq_empty_of_checkDegreeBatchBool {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    (hsum0 : (batch.map fun e ↦ e.2.length).sum = 0) :
    cantorRealDegreeSet n k = ∅ := by
  have hphi := phiCount_eq_of_checkDegreeBatchBool hk5 hbatch
  rw [hsum0, phiCount_def, Set.ncard_eq_zero (finite_cantorRealDegreeSet n k)] at hphi
  exact hphi

/-- Every bracketed root in a certified batch (`k ≤ 5`) lies in `cantorRealDegreeSet n k`. -/
theorem bracketRoot_mem_cantorRealDegreeSet_of_batch {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs) :
    bracketRoot l p₁ p₂ q ∈ cantorRealDegreeSet n k := by
  rw [(cantorRealDegreeSet_eq_of_checkDegreeBatchBool hk5 hbatch).1, Finset.mem_coe,
    List.mem_toFinset, mem_batchRoots_iff]
  exact ⟨(l, bs), hmem, (p₁, p₂, q), hb, rfl⟩

/-- Every bracketed root in a certified batch (`k ≤ 5`) has Cantor height `n`. -/
theorem cantorHeight_bracketRoot_of_batch {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs) :
    cantorHeight (bracketRoot l p₁ p₂ q) = n :=
  (mem_cantorRealDegreeSet.mp
    (bracketRoot_mem_cantorRealDegreeSet_of_batch hk5 hbatch hmem hb)).2.1

/-- Every bracketed root in a certified batch (`k ≤ 5`) has algebraic degree `k` over `ℚ`. -/
theorem natDegree_minpoly_bracketRoot_of_batch {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs) :
    (minpoly ℚ (bracketRoot l p₁ p₂ q)).natDegree = k :=
  (mem_cantorRealDegreeSet.mp
    (bracketRoot_mem_cantorRealDegreeSet_of_batch hk5 hbatch hmem hb)).2.2

/-- Every bracketed root in a certified batch lies strictly in `(p₁ / q, p₂ / q)`. -/
theorem bracketRoot_mem_Ioo_of_batch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs) :
    bracketRoot l p₁ p₂ q ∈ Set.Ioo ((p₁ : ℝ) / q) ((p₂ : ℝ) / q) :=
  bracketRoot_mem_Ioo (checkDegreeBatchBool_entry_spec hbatch hmem hb).2.2

/-- Every bracketed root in a certified batch vanishes at `intListToPoly l`. -/
theorem aeval_bracketRoot_of_batch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs) :
    aeval (bracketRoot l p₁ p₂ q) (intListToPoly l) = 0 :=
  aeval_bracketRoot (checkDegreeBatchBool_entry_spec hbatch hmem hb).2.2

/-- Every bracketed root in a certified batch has primitive minimal polynomial
`intListToPoly l`. -/
theorem primitiveMinpoly_bracketRoot_of_batch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs) :
    TauCeti.primitiveMinpoly (bracketRoot l p₁ p₂ q) = intListToPoly l :=
  let hspec := checkDegreeBatchBool_entry_spec hbatch hmem hb
  primitiveMinpoly_bracketRoot hspec.1 hspec.2.2

/-- Uniquely identifies a certified batch bracket root with any root `x` inside
`(p₁ / q, p₂ / q)`. -/
theorem bracketRoot_eq_of_batch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs)
    {x : ℝ} (hroot : aeval x (intListToPoly l) = 0)
    (hx : x ∈ Set.Ioo ((p₁ : ℝ) / q) ((p₂ : ℝ) / q)) :
    bracketRoot l p₁ p₂ q = x := by
  obtain ⟨hirr, hchk, _⟩ := checkDegreeBatchBool_entry_spec hbatch hmem hb
  exact bracketRoot_eq_of_isRoot
    (irreducible_intListToPoly_of_isIrredSmallBool hirr).ne_zero hchk hb hroot hx

/-- Closed-form identification for rational degree-`1` batch entries. -/
theorem bracketRoot_eq_rat_of_batch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {a₀ a₁ : ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : ([a₀, a₁], bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs)
    {x : ℚ} (hroot : (a₁ : ℚ) * x + (a₀ : ℚ) = 0)
    (hlo : (p₁ : ℚ) / q < x) (hhi : x < (p₂ : ℚ) / q) :
    bracketRoot [a₀, a₁] p₁ p₂ q = (x : ℝ) := by
  refine bracketRoot_eq_of_batch hbatch hmem hb ?_ ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hrootR : (a₁ : ℝ) * (x : ℝ) + (a₀ : ℝ) = 0 := by exact_mod_cast hroot
  rw [intListToPoly_cons, intListToPoly_cons, intListToPoly_nil, mul_zero, add_zero,
    map_add, map_mul, aeval_X, aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast]
  linarith

/-- Isolates `√d` strictly inside `Set.Ioo a b` from rational squaring bounds. -/
theorem sqrt_mem_Ioo_of_sq {d a b : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b)
    (h1 : a ^ 2 < d) (h2 : d < b ^ 2) :
    √d ∈ Set.Ioo a b := by
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg d) (by rw [hsq]; exact h1),
    lt_of_pow_lt_pow_left₀ 2 hb (by rw [hsq]; exact h2)⟩

/-- Isolates `r ^ ((1 : ℝ) / m)` strictly inside `Set.Ioo a b` from `m`-th power bounds. -/
theorem rpow_inv_mem_Ioo {m : ℕ} (hm : 0 < m) {r a b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h1 : a ^ m < r) (h2 : r < b ^ m) :
    r ^ ((1 : ℝ) / m) ∈ Set.Ioo a b := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpow : (r ^ ((1 : ℝ) / m)) ^ m = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr, one_div, inv_mul_cancel₀ hm0, Real.rpow_one]
  exact ⟨lt_of_pow_lt_pow_left₀ m (Real.rpow_nonneg hr _) (by rw [hpow]; exact h1),
    lt_of_pow_lt_pow_left₀ m hb (by rw [hpow]; exact h2)⟩

/-- Closed-form identification for quadratic surd entries `((a : ℝ) + (b : ℝ) * √d) / c`. -/
theorem bracketRoot_eq_quadSurd_of_batch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {c₀ c₁ c₂ : ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : ([c₀, c₁, c₂], bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs)
    {a b c d r₁ r₂ : ℚ} (hc : 0 < c) (hd : 0 ≤ d) (hr₂ : 0 ≤ r₂)
    (hs₁ : r₁ ^ 2 < d) (hs₂ : d < r₂ ^ 2)
    (h1 : (c₂ : ℚ) * (a ^ 2 + b ^ 2 * d) + (c₁ : ℚ) * a * c + (c₀ : ℚ) * c ^ 2 = 0)
    (h2 : 2 * (c₂ : ℚ) * a * b + (c₁ : ℚ) * c * b = 0)
    (hlo : ((p₁ : ℚ) / q) * c < a + b * (if 0 ≤ b then r₁ else r₂))
    (hhi : a + b * (if 0 ≤ b then r₂ else r₁) < ((p₂ : ℚ) / q) * c) :
    bracketRoot [c₀, c₁, c₂] p₁ p₂ q = ((a : ℝ) + (b : ℝ) * √(d : ℝ)) / (c : ℝ) := by
  refine bracketRoot_eq_of_batch hbatch hmem hb ?_ ?_
  · have hcR : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc.ne'
    have hsq : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Rat.cast_nonneg.mpr hd)
    have h1R : (c₂ : ℝ) * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 * (d : ℝ)) +
        (c₁ : ℝ) * (a : ℝ) * (c : ℝ) + (c₀ : ℝ) * (c : ℝ) ^ 2 = 0 := by exact_mod_cast h1
    have h2R : 2 * (c₂ : ℝ) * (a : ℝ) * (b : ℝ) + (c₁ : ℝ) * (c : ℝ) * (b : ℝ) = 0 := by
      exact_mod_cast h2
    rw [intListToPoly_cons, intListToPoly_cons, intListToPoly_cons, intListToPoly_nil,
      mul_zero, add_zero, map_add, map_mul, map_add, map_mul, aeval_X, aeval_C, aeval_C,
      aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast, eq_intCast]
    field_simp
    linear_combination h1R + √(d : ℝ) * h2R + (c₂ : ℝ) * (b : ℝ) ^ 2 * hsq
  · have hs₁R : (r₁ : ℝ) ^ 2 < (d : ℝ) := by exact_mod_cast hs₁
    have hs₂R : (d : ℝ) < (r₂ : ℝ) ^ 2 := by exact_mod_cast hs₂
    have hmem_sqrt := sqrt_mem_Ioo_of_sq (Rat.cast_nonneg.mpr hd) (Rat.cast_nonneg.mpr hr₂)
      hs₁R hs₂R
    obtain ⟨hr₁_lt, hlt_r₂⟩ := hmem_sqrt
    have hcR : (0 : ℝ) < c := Rat.cast_pos.mpr hc
    rw [Set.mem_Ioo, lt_div_iff₀ hcR, div_lt_iff₀ hcR]
    by_cases hb0 : 0 ≤ b
    · have hbR : (0 : ℝ) ≤ b := Rat.cast_nonneg.mpr hb0
      have hloR : ((p₁ : ℝ) / q) * c < (a : ℝ) + (b : ℝ) * (r₁ : ℝ) := by
        have := hlo; rw [ite_eq_left hb0] at this; exact_mod_cast this
      have hhiR : (a : ℝ) + (b : ℝ) * (r₂ : ℝ) < ((p₂ : ℝ) / q) * c := by
        have := hhi; rw [ite_eq_left hb0] at this; exact_mod_cast this
      exact ⟨lt_of_lt_of_le hloR (by gcongr), lt_of_le_of_lt (by gcongr) hhiR⟩
    · have hbR : (b : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (le_of_not_ge hb0)
      have hloR : ((p₁ : ℝ) / q) * c < (a : ℝ) + (b : ℝ) * (r₂ : ℝ) := by
        have := hlo; rw [ite_eq_right hb0] at this; exact_mod_cast this
      have hhiR : (a : ℝ) + (b : ℝ) * (r₁ : ℝ) < ((p₂ : ℝ) / q) * c := by
        have := hhi; rw [ite_eq_right hb0] at this; exact_mod_cast this
      exact ⟨lt_of_lt_of_le hloR (by nlinarith), lt_of_le_of_lt (by nlinarith) hhiR⟩

/-- Closed-form identification for positive pure `m`-th root entries
`u * r ^ ((1 : ℝ) / m)` of binomial polynomials `aₖ X^m + a₀`. -/
theorem bracketRoot_eq_pureRoot_pos_of_batch {n k m : ℕ} (hm : 1 ≤ m)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {a₀ aₖ : ℤ} {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)}
    (hl : l = a₀ :: List.replicate (m - 1) 0 ++ [aₖ]) (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs)
    {r u : ℚ} (hr : 0 ≤ r) (hu : 0 < u) (hak : aₖ ≠ 0) (hp₂ : 0 ≤ p₂)
    (heq : u ^ m * r = -(a₀ : ℚ) / (aₖ : ℚ))
    (hlo : (((p₁ : ℚ) / q) / u) ^ m < r) (hhi : r < (((p₂ : ℚ) / q) / u) ^ m) :
    bracketRoot l p₁ p₂ q = (u : ℝ) * (r : ℝ) ^ ((1 : ℝ) / m) := by
  have hrR : (0 : ℝ) ≤ (r : ℝ) := Rat.cast_nonneg.mpr hr
  have huR : (0 : ℝ) < (u : ℝ) := Rat.cast_pos.mpr hu
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_r : ((r : ℝ) ^ ((1 : ℝ) / m)) ^ m = (r : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrR, one_div, inv_mul_cancel₀ hm0, Real.rpow_one]
  refine bracketRoot_eq_of_batch hbatch hmem hb ?_ ?_
  · rw [hl, intListToPoly_binomial hm]
    have hakR : (aₖ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hak
    have heqR : (u : ℝ) ^ m * (r : ℝ) = -(a₀ : ℝ) / (aₖ : ℝ) := by exact_mod_cast heq
    rw [map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_C, algebraMap_int_eq,
      eq_intCast, eq_intCast, mul_pow, hpow_r, heqR]
    field_simp [hakR]
    ring
  · have hloR : (((p₁ : ℝ) / q) / u) ^ m < (r : ℝ) := by exact_mod_cast hlo
    have hhiR : (r : ℝ) < (((p₂ : ℝ) / q) / u) ^ m := by exact_mod_cast hhi
    have hp₂R : (0 : ℝ) ≤ p₂ := by exact_mod_cast hp₂
    have hmem_r := rpow_inv_mem_Ioo hm hrR (by positivity) hloR hhiR
    rw [Set.mem_Ioo] at hmem_r ⊢
    rw [div_lt_iff₀ huR] at hmem_r
    rw [lt_div_iff₀ huR] at hmem_r
    exact ⟨by linarith, by linarith⟩

/-- Closed-form identification for negative pure `m`-th root entries
`-(u * r ^ ((1 : ℝ) / m))` of binomial polynomials `aₖ X^m + a₀`. -/
theorem bracketRoot_eq_pureRoot_neg_of_batch {n k m : ℕ} (hm : 1 ≤ m)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {a₀ aₖ : ℤ} {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)}
    (hl : l = a₀ :: List.replicate (m - 1) 0 ++ [aₖ]) (hmem : (l, bs) ∈ batch)
    {p₁ p₂ : ℤ} {q : ℕ} (hb : (p₁, p₂, q) ∈ bs)
    {r u : ℚ} (hr : 0 ≤ r) (hu : 0 < u) (hak : aₖ ≠ 0) (hp₁ : p₁ ≤ 0)
    (heq : (-u) ^ m * r = -(a₀ : ℚ) / (aₖ : ℚ))
    (hlo : (-((p₂ : ℚ) / q) / u) ^ m < r) (hhi : r < (-((p₁ : ℚ) / q) / u) ^ m) :
    bracketRoot l p₁ p₂ q = -((u : ℝ) * (r : ℝ) ^ ((1 : ℝ) / m)) := by
  have hrR : (0 : ℝ) ≤ (r : ℝ) := Rat.cast_nonneg.mpr hr
  have huR : (0 : ℝ) < (u : ℝ) := Rat.cast_pos.mpr hu
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_r : ((r : ℝ) ^ ((1 : ℝ) / m)) ^ m = (r : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrR, one_div, inv_mul_cancel₀ hm0, Real.rpow_one]
  refine bracketRoot_eq_of_batch hbatch hmem hb ?_ ?_
  · rw [hl, intListToPoly_binomial hm]
    have hakR : (aₖ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hak
    have heqR : (-(u : ℝ)) ^ m * (r : ℝ) = -(a₀ : ℝ) / (aₖ : ℝ) := by exact_mod_cast heq
    rw [map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_C, algebraMap_int_eq,
      eq_intCast, eq_intCast,
      show -((u : ℝ) * (r : ℝ) ^ ((1 : ℝ) / m)) = -(u : ℝ) * (r : ℝ) ^ ((1 : ℝ) / m) by ring,
      mul_pow, hpow_r, heqR]
    field_simp [hakR]
    ring
  · have hp₁R : (p₁ : ℝ) ≤ 0 := by exact_mod_cast hp₁
    have hloR : (-((p₂ : ℝ) / q) / u) ^ m < (r : ℝ) := by exact_mod_cast hlo
    have hhiR : (r : ℝ) < (-((p₁ : ℝ) / q) / u) ^ m := by exact_mod_cast hhi
    have hmem_r := rpow_inv_mem_Ioo hm hrR
      (div_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hp₁R (Nat.cast_nonneg q)))
        huR.le) hloR hhiR
    rw [Set.mem_Ioo] at hmem_r ⊢
    rw [div_lt_iff₀ huR] at hmem_r
    rw [lt_div_iff₀ huR] at hmem_r
    exact ⟨by linarith, by linarith⟩

section HasBatchBracket

/-- Computable lookup checking that `batch` contains polynomial `l` with bracket `(p₁, p₂, q)`. -/
def hasBatchBracket (batch : List (List ℤ × List (ℤ × ℤ × ℕ)))
    (l : List ℤ) (p₁ p₂ : ℤ) (q : ℕ) : Bool :=
  batch.any fun (l', bs) ↦ (l' == l) && bs.contains (p₁, p₂, q)

/-- Extracts witness list membership `(l, bs) ∈ batch` and `(p₁, p₂, q) ∈ bs` from
`hasBatchBracket batch l p₁ p₂ q = true`. -/
theorem exists_mem_of_hasBatchBracket {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ} (h : hasBatchBracket batch l p₁ p₂ q = true) :
    ∃ bs : List (ℤ × ℤ × ℕ), (l, bs) ∈ batch ∧ (p₁, p₂, q) ∈ bs := by
  simp only [hasBatchBracket, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with ⟨⟨l', bs⟩, hmem, rfl, hb⟩
  exact ⟨bs, hmem, hb⟩

/-- Every bracket entry located via `hasBatchBracket` in a certified batch lies strictly in
`(p₁ / q, p₂ / q)`. -/
theorem bracketRoot_mem_Ioo_of_hasBatch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch l p₁ p₂ q = true) :
    bracketRoot l p₁ p₂ q ∈ Set.Ioo ((p₁ : ℝ) / q) ((p₂ : ℝ) / q) := by
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  exact bracketRoot_mem_Ioo_of_batch hbatch hmem hb

/-- Every bracket entry located via `hasBatchBracket` in a certified batch (`k ≤ 5`) lies in
`cantorRealDegreeSet n k`. -/
theorem bracketRoot_mem_cantorRealDegreeSet_of_hasBatch {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch l p₁ p₂ q = true) :
    bracketRoot l p₁ p₂ q ∈ cantorRealDegreeSet n k := by
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  exact bracketRoot_mem_cantorRealDegreeSet_of_batch hk5 hbatch hmem hb

/-- Every bracket entry located via `hasBatchBracket` in a certified batch (`k ≤ 5`) has Cantor
height `n`. -/
theorem cantorHeight_bracketRoot_of_hasBatch {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch l p₁ p₂ q = true) :
    cantorHeight (bracketRoot l p₁ p₂ q) = n := by
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  exact cantorHeight_bracketRoot_of_batch hk5 hbatch hmem hb

/-- Every bracket entry located via `hasBatchBracket` in a certified batch (`k ≤ 5`) has degree
`k` over `ℚ`. -/
theorem natDegree_minpoly_bracketRoot_of_hasBatch {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch l p₁ p₂ q = true) :
    (minpoly ℚ (bracketRoot l p₁ p₂ q)).natDegree = k := by
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  exact natDegree_minpoly_bracketRoot_of_batch hk5 hbatch hmem hb

/-- Every bracket entry located via `hasBatchBracket` in a certified batch has primitive minimal
polynomial `intListToPoly l`. -/
theorem primitiveMinpoly_bracketRoot_of_hasBatch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch l p₁ p₂ q = true) :
    TauCeti.primitiveMinpoly (bracketRoot l p₁ p₂ q) = intListToPoly l := by
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  exact primitiveMinpoly_bracketRoot_of_batch hbatch hmem hb

/-- Uniquely identifies a certified batch bracket root located via `hasBatchBracket` with any root
`x` inside `(p₁ / q, p₂ / q)`. -/
theorem bracketRoot_eq_of_hasBatch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch l p₁ p₂ q = true)
    {x : ℝ} (hroot : aeval x (intListToPoly l) = 0)
    (hx : x ∈ Set.Ioo ((p₁ : ℝ) / q) ((p₂ : ℝ) / q)) :
    bracketRoot l p₁ p₂ q = x := by
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  exact bracketRoot_eq_of_batch hbatch hmem hb hroot hx

/-- Pure-integer sub-interval check verifying `(p₁' / q', p₂' / q') ⊆ (p₁ / q, p₂ / q)` and a sign
change of `intListToPoly l` across `(p₁' / q', p₂' / q')`. -/
def checkSubBracket (l : List ℤ) (p₁ p₂ : ℤ) (q : ℕ) (p₁' p₂' : ℤ) (q' : ℕ) : Bool :=
  decide (0 < q) && decide (p₁ * (q' : ℤ) ≤ p₁' * (q : ℤ)) &&
    decide (p₂' * (q : ℤ) ≤ p₂ * (q' : ℤ)) &&
    checkBracket l p₁' p₂' q'

/-- Refines a coarse batch bracket `(p₁ / q, p₂ / q)` to a tight decimal interval
`(p₁' / q', p₂' / q')` via `checkSubBracket`. -/
theorem bracketRoot_mem_subIoo_of_hasBatch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch l p₁ p₂ q = true)
    {p₁' p₂' : ℤ} {q' : ℕ}
    (hsub : checkSubBracket l p₁ p₂ q p₁' p₂' q' = true) :
    bracketRoot l p₁ p₂ q ∈ Set.Ioo ((p₁' : ℝ) / q') ((p₂' : ℝ) / q') := by
  simp only [checkSubBracket, Bool.and_eq_true, decide_eq_true_eq] at hsub
  rcases hsub with ⟨⟨⟨hq, hle1⟩, hle2⟩, hbr'⟩
  have hq' : 0 < q' := (checkBracket_eq_true_iff.mp hbr').1.2
  obtain ⟨x, hx1, hx2, hroot⟩ := exists_root_of_checkBracket hbr'
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq'R : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'
  have h1 : (p₁ : ℝ) / q ≤ (p₁' : ℝ) / q' := by
    rw [div_le_div_iff₀ hqR hq'R]; exact_mod_cast hle1
  have h2 : (p₂' : ℝ) / q' ≤ (p₂ : ℝ) / q := by
    rw [div_le_div_iff₀ hq'R hqR]; exact_mod_cast hle2
  have heq := bracketRoot_eq_of_hasBatch hbatch hhas hroot ⟨h1.trans_lt hx1, hx2.trans_le h2⟩
  rw [heq]
  exact ⟨hx1, hx2⟩

/-- Pure-integer check verifying that `num / den` solves `a₁ * X + a₀ = 0` inside
`(p₁ / q, p₂ / q)`. -/
def checkRatInt (a₀ a₁ p₁ p₂ : ℤ) (q : ℕ) (num : ℤ) (den : ℕ) : Bool :=
  decide (0 < q) && decide (0 < den) &&
    decide (a₁ * num + a₀ * (den : ℤ) = 0) &&
    decide (p₁ * (den : ℤ) < num * (q : ℤ)) &&
    decide (num * (q : ℤ) < p₂ * (den : ℤ))

/-- Closed-form identification for rational degree-`1` batch entries via `checkRatInt`. -/
theorem bracketRoot_eq_ratInt_of_hasBatch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {a₀ a₁ p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch [a₀, a₁] p₁ p₂ q = true)
    {num : ℤ} {den : ℕ} (hchk : checkRatInt a₀ a₁ p₁ p₂ q num den = true) :
    bracketRoot [a₀, a₁] p₁ p₂ q = (num : ℝ) / (den : ℝ) := by
  simp only [checkRatInt, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hq, hden⟩, hroot⟩, hlo⟩, hhi⟩
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have hdQ : (0 : ℚ) < den := Nat.cast_pos.mpr hden
  have h := bracketRoot_eq_rat_of_batch hbatch hmem hb (x := (num : ℚ) / den)
    (by
      have hrootQ : (a₁ : ℚ) * num + (a₀ : ℚ) * den = 0 := by exact_mod_cast hroot
      rw [mul_div_assoc', div_add' _ _ _ hdQ.ne', div_eq_zero_iff]
      exact Or.inl hrootQ)
    (by rw [div_lt_div_iff₀ hqQ hdQ]; exact_mod_cast hlo)
    (by rw [div_lt_div_iff₀ hdQ hqQ]; exact_mod_cast hhi)
  simpa using h

/-- Pure-integer check verifying that `(a + b * √(dn / dd)) / c` solves `c₂ X^2 + c₁ X + c₀ = 0`
and lies strictly inside `(p₁ / q, p₂ / q)` using scale-`s` square-root bounds `(r₁, r₂)`. -/
def checkQuadSurdInt (c₀ c₁ c₂ p₁ p₂ : ℤ) (q : ℕ)
    (a b c dn : ℤ) (dd : ℕ) (r₁ r₂ : ℤ) (s : ℕ) : Bool :=
  decide (0 < q) && decide (0 < c) && decide (0 ≤ dn) && decide (0 < dd) &&
    decide (0 < s) && decide (0 ≤ r₂) &&
    decide (r₁ ^ 2 * (dd : ℤ) < dn * (s : ℤ) ^ 2) &&
    decide (dn * (s : ℤ) ^ 2 < r₂ ^ 2 * (dd : ℤ)) &&
    decide (c₂ * (a ^ 2 * (dd : ℤ) + b ^ 2 * dn) + c₁ * a * c * (dd : ℤ) +
      c₀ * c ^ 2 * (dd : ℤ) = 0) &&
    decide (2 * c₂ * a * b + c₁ * c * b = 0) &&
    decide (p₁ * c * (s : ℤ) < (q : ℤ) * (a * (s : ℤ) + b * (if 0 ≤ b then r₁ else r₂))) &&
    decide ((q : ℤ) * (a * (s : ℤ) + b * (if 0 ≤ b then r₂ else r₁)) < p₂ * c * (s : ℤ))

/-- Closed-form identification for quadratic surd entries `((a : ℝ) + b * √(dn / dd)) / c`
via `checkQuadSurdInt`. -/
theorem bracketRoot_eq_quadSurdInt_of_hasBatch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {c₀ c₁ c₂ p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch [c₀, c₁, c₂] p₁ p₂ q = true)
    {a b c dn : ℤ} {dd : ℕ} {r₁ r₂ : ℤ} {s : ℕ}
    (hchk : checkQuadSurdInt c₀ c₁ c₂ p₁ p₂ q a b c dn dd r₁ r₂ s = true) :
    bracketRoot [c₀, c₁, c₂] p₁ p₂ q =
      ((a : ℝ) + (b : ℝ) * √((dn : ℝ) / (dd : ℝ))) / (c : ℝ) := by
  simp only [checkQuadSurdInt, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hc⟩, hdn⟩, hdd⟩, hs⟩, hr₂⟩, hs₁⟩, hs₂⟩, h1⟩, h2⟩, hlo⟩, hhi⟩
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have hddQ : (0 : ℚ) < dd := Nat.cast_pos.mpr hdd
  have hsQ : (0 : ℚ) < s := Nat.cast_pos.mpr hs
  have hs₂Q : (0 : ℚ) < (s : ℚ) ^ 2 := sq_pos_of_pos hsQ
  have h1' : (c₂ : ℚ) * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 * ((dn : ℚ) / dd)) +
      (c₁ : ℚ) * a * c + (c₀ : ℚ) * c ^ 2 = 0 := by
    have h1Q : (c₂ : ℚ) * ((a : ℚ) ^ 2 * dd + (b : ℚ) ^ 2 * dn) +
        (c₁ : ℚ) * a * c * dd + (c₀ : ℚ) * c ^ 2 * dd = 0 := by exact_mod_cast h1
    field_simp [hddQ.ne']
    linarith [h1Q]
  have h2' : 2 * (c₂ : ℚ) * a * b + (c₁ : ℚ) * c * b = 0 := by exact_mod_cast h2
  have hb_ite1 : (if (0 : ℚ) ≤ (b : ℚ) then (r₁ : ℚ) / s else (r₂ : ℚ) / s) =
      ((if 0 ≤ b then r₁ else r₂ : ℤ) : ℚ) / s := by
    by_cases hb0 : 0 ≤ b <;> simp [hb0]
  have hb_ite2 : (if (0 : ℚ) ≤ (b : ℚ) then (r₂ : ℚ) / s else (r₁ : ℚ) / s) =
      ((if 0 ≤ b then r₂ else r₁ : ℤ) : ℚ) / s := by
    by_cases hb0 : 0 ≤ b <;> simp [hb0]
  have hlo' :
      ((p₁ : ℚ) / q) * c < (a : ℚ) + b * (if (0 : ℚ) ≤ b then (r₁ : ℚ) / s else r₂ / s) := by
    rw [hb_ite1]
    have hloQ : (p₁ : ℚ) * c * s < q * (a * s + b * (if 0 ≤ b then r₁ else r₂)) := by
      exact_mod_cast hlo
    field_simp
    by_cases hb0 : 0 ≤ b <;> simp [hb0] at hloQ ⊢ <;> linarith
  have hhi' :
      (a : ℚ) + b * (if (0 : ℚ) ≤ b then (r₂ : ℚ) / s else r₁ / s) < ((p₂ : ℚ) / q) * c := by
    rw [hb_ite2]
    have hhiQ : (q : ℚ) * (a * s + b * (if 0 ≤ b then r₂ else r₁)) < p₂ * c * s := by
      exact_mod_cast hhi
    field_simp
    by_cases hb0 : 0 ≤ b <;> simp [hb0] at hhiQ ⊢ <;> linarith
  have h := bracketRoot_eq_quadSurd_of_batch hbatch hmem hb (a := a) (b := b) (c := c)
    (d := (dn : ℚ) / dd) (r₁ := (r₁ : ℚ) / s) (r₂ := (r₂ : ℚ) / s)
    (Int.cast_pos.mpr hc) (div_nonneg (by exact_mod_cast hdn) hddQ.le)
    (div_nonneg (by exact_mod_cast hr₂) hsQ.le)
    (by rw [div_pow, div_lt_div_iff₀ hs₂Q hddQ]; exact_mod_cast hs₁)
    (by rw [div_pow, div_lt_div_iff₀ hddQ hs₂Q]; exact_mod_cast hs₂)
    h1' h2' hlo' hhi'
  simpa using h

/-- Pure-integer check verifying that `((u : ℝ) + v * Real.goldenRatio) / d` solves
`c₂ X^2 + c₁ X + c₀ = 0` inside `(p₁ / q, p₂ / q)`. -/
def checkGoldenSurdInt (c₀ c₁ c₂ p₁ p₂ : ℤ) (q : ℕ) (u v : ℤ) (d : ℕ) : Bool :=
  decide (0 < d) &&
    checkQuadSurdInt c₀ c₁ c₂ p₁ p₂ q (2 * u + v) v (2 * (d : ℤ)) 5 1 22360 22361 10000

/-- Closed-form identification for quadratic golden-ratio entries
`((u : ℝ) + v * Real.goldenRatio) / d` via `checkGoldenSurdInt`. -/
theorem bracketRoot_eq_goldenSurdInt_of_hasBatch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {c₀ c₁ c₂ p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch [c₀, c₁, c₂] p₁ p₂ q = true)
    {u v : ℤ} {d : ℕ}
    (hchk : checkGoldenSurdInt c₀ c₁ c₂ p₁ p₂ q u v d = true) :
    bracketRoot [c₀, c₁, c₂] p₁ p₂ q =
      ((u : ℝ) + (v : ℝ) * Real.goldenRatio) / (d : ℝ) := by
  simp only [checkGoldenSurdInt, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hd, hquad⟩
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [bracketRoot_eq_quadSurdInt_of_hasBatch hbatch hhas hquad, Real.goldenRatio]
  push_cast
  rw [div_one]
  field_simp [hdR]
  ring

/-- Pure-integer check verifying that `(un / ud) * (rn / rd) ^ (1 / m)` is a positive root of
`aₖ X^m + a₀` strictly inside `(p₁ / q, p₂ / q)`. -/
def checkPureRootPosInt (m : ℕ) (a₀ aₖ p₁ p₂ : ℤ) (q : ℕ)
    (rn : ℤ) (rd : ℕ) (un : ℤ) (ud : ℕ) : Bool :=
  decide (1 ≤ m) && decide (0 < q) && decide (0 ≤ rn) && decide (0 < rd) &&
    decide (0 < un) && decide (0 < ud) && decide (aₖ ≠ 0) && decide (0 ≤ p₁) &&
    decide (0 ≤ p₂) &&
    decide (un ^ m * rn * aₖ = -a₀ * (ud : ℤ) ^ m * (rd : ℤ)) &&
    decide ((p₁ * (ud : ℤ)) ^ m * (rd : ℤ) < rn * ((q : ℤ) * un) ^ m) &&
    decide (rn * ((q : ℤ) * un) ^ m < (p₂ * (ud : ℤ)) ^ m * (rd : ℤ))

/-- Closed-form identification for positive pure `m`-th root entries
`(un / ud) * (rn / rd) ^ (1 / m)` via `checkPureRootPosInt`. -/
theorem bracketRoot_eq_pureRoot_posInt_of_hasBatch {n k m : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {a₀ aₖ : ℤ} {l : List ℤ}
    (hl : l = a₀ :: List.replicate (m - 1) 0 ++ [aₖ])
    {p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch l p₁ p₂ q = true)
    {rn : ℤ} {rd : ℕ} {un : ℤ} {ud : ℕ}
    (hchk : checkPureRootPosInt m a₀ aₖ p₁ p₂ q rn rd un ud = true) :
    bracketRoot l p₁ p₂ q =
      ((un : ℝ) / (ud : ℝ)) * ((rn : ℝ) / (rd : ℝ)) ^ ((1 : ℝ) / m) := by
  simp only [checkPureRootPosInt, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hq⟩, hrn⟩, hrd⟩, hun⟩, hud⟩, hak⟩, _⟩, hp₂⟩, heq⟩, hlo⟩, hhi⟩
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have hrdQ : (0 : ℚ) < rd := Nat.cast_pos.mpr hrd
  have hunQ : (0 : ℚ) < un := Int.cast_pos.mpr hun
  have hudQ : (0 : ℚ) < ud := Nat.cast_pos.mpr hud
  have hdenQ : (0 : ℚ) < ((q : ℚ) * un) ^ m := pow_pos (mul_pos hqQ hunQ) m
  have hakQ : (aₖ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hak
  have heq' : ((un : ℚ) / ud) ^ m * ((rn : ℚ) / rd) = -(a₀ : ℚ) / aₖ := by
    have heqQ : ((un : ℚ) ^ m * rn) * aₖ = -(a₀ : ℚ) * (ud : ℚ) ^ m * rd := by exact_mod_cast heq
    rw [div_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero m hudQ.ne') hrdQ.ne') hakQ]
    linear_combination heqQ
  have hlo' : (((p₁ : ℚ) / q) / ((un : ℚ) / ud)) ^ m < (rn : ℚ) / rd := by
    rw [div_div_div_eq, div_pow, div_lt_div_iff₀ hdenQ hrdQ]
    exact_mod_cast hlo
  have hhi' : (rn : ℚ) / rd < (((p₂ : ℚ) / q) / ((un : ℚ) / ud)) ^ m := by
    rw [div_div_div_eq, div_pow, div_lt_div_iff₀ hrdQ hdenQ]
    exact_mod_cast hhi
  have h := bracketRoot_eq_pureRoot_pos_of_batch hm hbatch hl hmem hb
    (div_nonneg (by exact_mod_cast hrn) hrdQ.le) (div_pos hunQ hudQ) hak hp₂ heq' hlo' hhi'
  simpa using h

/-- Pure-integer check verifying that `-((un / ud) * (rn / rd) ^ (1 / m))` is a negative root of
`aₖ X^m + a₀` strictly inside `(p₁ / q, p₂ / q)`. -/
def checkPureRootNegInt (m : ℕ) (a₀ aₖ p₁ p₂ : ℤ) (q : ℕ)
    (rn : ℤ) (rd : ℕ) (un : ℤ) (ud : ℕ) : Bool :=
  decide (1 ≤ m) && decide (0 < q) && decide (0 ≤ rn) && decide (0 < rd) &&
    decide (0 < un) && decide (0 < ud) && decide (aₖ ≠ 0) && decide (p₁ ≤ 0) &&
    decide (p₂ ≤ 0) &&
    decide ((-un) ^ m * rn * aₖ = -a₀ * (ud : ℤ) ^ m * (rd : ℤ)) &&
    decide ((-p₂ * (ud : ℤ)) ^ m * (rd : ℤ) < rn * ((q : ℤ) * un) ^ m) &&
    decide (rn * ((q : ℤ) * un) ^ m < (-p₁ * (ud : ℤ)) ^ m * (rd : ℤ))

/-- Closed-form identification for negative pure `m`-th root entries
`-((un / ud) * (rn / rd) ^ (1 / m))` via `checkPureRootNegInt`. -/
theorem bracketRoot_eq_pureRoot_negInt_of_hasBatch {n k m : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {a₀ aₖ : ℤ} {l : List ℤ}
    (hl : l = a₀ :: List.replicate (m - 1) 0 ++ [aₖ])
    {p₁ p₂ : ℤ} {q : ℕ}
    (hhas : hasBatchBracket batch l p₁ p₂ q = true)
    {rn : ℤ} {rd : ℕ} {un : ℤ} {ud : ℕ}
    (hchk : checkPureRootNegInt m a₀ aₖ p₁ p₂ q rn rd un ud = true) :
    bracketRoot l p₁ p₂ q =
      -(((un : ℝ) / (ud : ℝ)) * ((rn : ℝ) / (rd : ℝ)) ^ ((1 : ℝ) / m)) := by
  simp only [checkPureRootNegInt, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hq⟩, hrn⟩, hrd⟩, hun⟩, hud⟩, hak⟩, hp₁⟩, _⟩, heq⟩, hlo⟩, hhi⟩
  obtain ⟨bs, hmem, hb⟩ := exists_mem_of_hasBatchBracket hhas
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have hrdQ : (0 : ℚ) < rd := Nat.cast_pos.mpr hrd
  have hunQ : (0 : ℚ) < un := Int.cast_pos.mpr hun
  have hudQ : (0 : ℚ) < ud := Nat.cast_pos.mpr hud
  have hdenQ : (0 : ℚ) < ((q : ℚ) * un) ^ m := pow_pos (mul_pos hqQ hunQ) m
  have hakQ : (aₖ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hak
  have heq' : (-((un : ℚ) / ud)) ^ m * ((rn : ℚ) / rd) = -(a₀ : ℚ) / aₖ := by
    have heqQ : ((-un : ℚ) ^ m * rn) * aₖ = -(a₀ : ℚ) * (ud : ℚ) ^ m * rd := by exact_mod_cast heq
    rw [← neg_div, div_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero m hudQ.ne') hrdQ.ne') hakQ]
    linear_combination heqQ
  have hlo' : (-((p₂ : ℚ) / q) / ((un : ℚ) / ud)) ^ m < (rn : ℚ) / rd := by
    rw [neg_div, div_div_div_eq, ← neg_div, div_pow, div_lt_div_iff₀ hdenQ hrdQ, ← neg_mul]
    exact_mod_cast hlo
  have hhi' : (rn : ℚ) / rd < (-((p₁ : ℚ) / q) / ((un : ℚ) / ud)) ^ m := by
    rw [neg_div, div_div_div_eq, ← neg_div, div_pow, div_lt_div_iff₀ hrdQ hdenQ, ← neg_mul]
    exact_mod_cast hhi
  have h := bracketRoot_eq_pureRoot_neg_of_batch hm hbatch hl hmem hb
    (div_nonneg (by exact_mod_cast hrn) hrdQ.le) (div_pos hunQ hudQ) hak hp₁ heq' hlo' hhi'
  simpa using h

/-- Flattened list of `(l, p₁, p₂, q)` entries corresponding 1-to-1 with `batchRoots batch`. -/
def batchEntries (batch : List (List ℤ × List (ℤ × ℤ × ℕ))) : List (List ℤ × ℤ × ℤ × ℕ) :=
  batch.flatMap fun (l, bs) ↦ bs.map fun b ↦ (l, b.1, b.2.1, b.2.2)

/-- Unfolding lemma for `batchEntries`. -/
theorem batchEntries_def (batch : List (List ℤ × List (ℤ × ℤ × ℕ))) :
    batchEntries batch =
      batch.flatMap fun (l, bs) ↦ bs.map fun b ↦ (l, b.1, b.2.1, b.2.2) := rfl

@[simp]
theorem length_batchEntries (batch : List (List ℤ × List (ℤ × ℤ × ℕ))) :
    (batchEntries batch).length = (batchRoots batch).length := by
  induction batch with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨l, bs⟩
    rw [batchEntries_def, List.flatMap_cons, ← batchEntries_def, batchRoots_cons,
      List.length_append, List.length_append, List.length_map, List.length_map, ih]

private lemma forall₂_append_aux {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {r₁ r₂ : List β} (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- For a certified batch (`k ≤ 5`), `batchRoots batch` pairs 1-to-1 with `batchEntries batch`,
certifying height `n`, degree `k`, primitive minimal polynomial `intListToPoly l`, root vanishing,
and strict inclusion in `(p₁ / q, p₂ / q)` for every entry simultaneously. -/
theorem forall₂_batchRoots_batchEntries {n k : ℕ} (hk5 : k ≤ 5)
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true) :
    List.Forall₂
      (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
        x ∈ cantorRealDegreeSet n k ∧
          TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
          aeval x (intListToPoly e.1) = 0 ∧
          x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
      (batchRoots batch) (batchEntries batch) := by
  have hmem_imp : ∀ e ∈ batch,
      List.Forall₂
        (fun x (d : List ℤ × ℤ × ℤ × ℕ) ↦
          x ∈ cantorRealDegreeSet n k ∧
            TauCeti.primitiveMinpoly x = intListToPoly d.1 ∧
            aeval x (intListToPoly d.1) = 0 ∧
            x ∈ Set.Ioo ((d.2.1 : ℝ) / d.2.2.2) ((d.2.2.1 : ℝ) / d.2.2.2))
        (e.2.map fun b ↦ bracketRoot e.1 b.1 b.2.1 b.2.2)
        (e.2.map fun b ↦ (e.1, b.1, b.2.1, b.2.2)) := by
    rintro ⟨l, bs⟩ hmem
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun ⟨p₁, p₂, q⟩ hb ↦ ?_
    exact ⟨bracketRoot_mem_cantorRealDegreeSet_of_batch hk5 hbatch hmem hb,
      primitiveMinpoly_bracketRoot_of_batch hbatch hmem hb,
      aeval_bracketRoot_of_batch hbatch hmem hb,
      bracketRoot_mem_Ioo_of_batch hbatch hmem hb⟩
  have : ∀ sub : List (List ℤ × List (ℤ × ℤ × ℕ)),
      (∀ e ∈ sub, e ∈ batch) →
      List.Forall₂
        (fun x (e : List ℤ × ℤ × ℤ × ℕ) ↦
          x ∈ cantorRealDegreeSet n k ∧
            TauCeti.primitiveMinpoly x = intListToPoly e.1 ∧
            aeval x (intListToPoly e.1) = 0 ∧
            x ∈ Set.Ioo ((e.2.1 : ℝ) / e.2.2.2) ((e.2.2.1 : ℝ) / e.2.2.2))
        (batchRoots sub) (batchEntries sub) := by
    intro sub hsub
    induction sub with
    | nil => exact List.Forall₂.nil
    | cons e rest ih =>
      rcases e with ⟨l, bs⟩
      rw [batchRoots_cons, batchEntries_def, List.flatMap_cons, ← batchEntries_def]
      exact forall₂_append_aux (hmem_imp (l, bs) (hsub _ List.mem_cons_self))
        (ih fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
  exact this batch fun _ h ↦ h

/-- Every polynomial row `(l, bs)` in a certified batch has its bracketed roots in strictly
increasing order (Section 1, Remark (h)). -/
theorem pairwise_lt_row_of_batch {n k : ℕ}
    {batch : List (List ℤ × List (ℤ × ℤ × ℕ))}
    (hbatch : checkDegreeBatchBool n k batch = true)
    {l : List ℤ} {bs : List (ℤ × ℤ × ℕ)} (hmem : (l, bs) ∈ batch) :
    (bs.map fun b ↦ bracketRoot l b.1 b.2.1 b.2.2).Pairwise (· < ·) := by
  rcases bs with _ | ⟨⟨p₁, p₂, q⟩, rest⟩
  · simp
  · exact pairwise_lt_map_bracketRoot
      (checkDegreeBatchBool_entry_spec hbatch hmem List.mem_cons_self).2.1

end HasBatchBracket

end Papers.arxiv_2307_10645
