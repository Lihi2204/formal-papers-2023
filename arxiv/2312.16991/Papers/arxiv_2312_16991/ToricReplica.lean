module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import Papers.arxiv_2312_16991.ToricPreparation

/-!
# Toric Code Replica Spin-Set Bijection, Hamiltonian, and Partition Function

Formalizes the replica spin-set bijection between computational configurations `ToricConfig L` and
bit-flip error subsets `Finset (ToricEdge L)`, plaquette spin variables `plaquetteSpin`, the
effective Zeeman field `toricReplicaField`, the replica spin Hamiltonian `toricReplicaH`, the
Boltzmann product factorization `exp_neg_toricReplicaH_eq`, the partition function `toricReplicaZ`,
the logical matching factor `toricLogicalMatchFactor`, and the Gibbs expectation
`toricReplicaExpect`. Replica trace identities and asymptotic limits are formalized downstream in
`ToricReplicaTraces` and `ToricReplicaLimits`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.cOfSpin`, `spinOfSet`, `toricSpinEquiv`, `plaquetteSpin`: spin-set
  bijection, plaquette spin variables, and coboundary / homology bridge identities (SI Eq. S81).
- `Papers.arxiv_2312_16991.toricReplicaField`, `toricReplicaH`, `exp_neg_toricReplicaH_eq`,
  `toricReplicaZ`, `toricLogicalMatchFactor`, `toricReplicaExpect`: replica Hamiltonian, Boltzmann
  weight factorization, partition function, logical matching indicator, and Gibbs expectation
  (Main Text Eqs. 13–14, SI Eqs. S81–S85).

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eqs.
(13)–(14) and Supplemental Information Sec. SIII, Eqs. (S81), (S83)–(S85).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Section 1: Replica Spin-Set Bijection and Plaquette Spins -/

/-- Error edge subset `c*(σ) = {e | σ_e = false}` corresponding to Ising spins `η_e = ±1`
(SI Eq. S81). -/
def cOfSpin {L : ℕ} [NeZero L] (σ : ToricConfig L) : Finset (ToricEdge L) :=
  Finset.univ.filter fun e ↦ !σ e

/-- Definitional expansion of `cOfSpin`. -/
theorem cOfSpin_def {L : ℕ} [NeZero L] (σ : ToricConfig L) :
    cOfSpin σ = Finset.univ.filter fun e ↦ !σ e := by rfl

/-- Membership characterization for `cOfSpin`. -/
@[simp, grind =]
theorem mem_cOfSpin_iff {L : ℕ} [NeZero L] (σ : ToricConfig L) (e : ToricEdge L) :
    e ∈ cOfSpin σ ↔ σ e = false := by
  simp [cOfSpin_def]

/-- Ising spin configuration `σ(c)` assigning `-1` (`false`) to `e ∈ c` and `+1` (`true`) to
`e ∉ c`. -/
def spinOfSet {L : ℕ} (c : Finset (ToricEdge L)) : ToricConfig L :=
  fun e ↦ decide (e ∉ c)

/-- Definitional expansion of `spinOfSet`. -/
theorem spinOfSet_def {L : ℕ} (c : Finset (ToricEdge L)) :
    spinOfSet c = fun e ↦ decide (e ∉ c) := by rfl

/-- Coordinatewise evaluation of `spinOfSet`. -/
@[simp, grind =]
theorem spinOfSet_apply {L : ℕ} (c : Finset (ToricEdge L)) (e : ToricEdge L) :
    spinOfSet c e = decide (e ∉ c) := by rfl

/-- `spinOfSet` is a left inverse to `cOfSpin`. -/
@[simp]
theorem spinOfSet_cOfSpin {L : ℕ} [NeZero L] (σ : ToricConfig L) :
    spinOfSet (cOfSpin σ) = σ := by
  ext e
  by_cases h : σ e <;> simp [h]

/-- `cOfSpin` is a left inverse to `spinOfSet`. -/
@[simp]
theorem cOfSpin_spinOfSet {L : ℕ} [NeZero L] (c : Finset (ToricEdge L)) :
    cOfSpin (spinOfSet c) = c := by
  ext e
  by_cases h : e ∈ c <;> simp [h]

/-- Canonical equivalence between Ising spin configurations `ToricConfig L` and bit-flip edge
subsets `Finset (ToricEdge L)`. -/
def toricSpinEquiv (L : ℕ) [NeZero L] : ToricConfig L ≃ Finset (ToricEdge L) where
  toFun := cOfSpin
  invFun := spinOfSet
  left_inv := spinOfSet_cOfSpin
  right_inv := cOfSpin_spinOfSet

/-- Forward evaluation of `toricSpinEquiv`. -/
@[simp, grind =]
theorem toricSpinEquiv_apply (L : ℕ) [NeZero L] (σ : ToricConfig L) :
    toricSpinEquiv L σ = cOfSpin σ := by rfl

/-- Inverse evaluation of `toricSpinEquiv`. -/
@[simp, grind =]
theorem toricSpinEquiv_symm_apply (L : ℕ) [NeZero L] (c : Finset (ToricEdge L)) :
    (toricSpinEquiv L).symm c = spinOfSet c := by rfl

/-- Ising spin `isingSpin (σ e)` in terms of membership `e ∈ cOfSpin σ`. -/
theorem isingSpin_eq_ite_cOfSpin {L : ℕ} [NeZero L] (σ : ToricConfig L) (e : ToricEdge L) :
    ProbabilityTheory.isingSpin (σ e) = if e ∈ cOfSpin σ then -1 else 1 := by
  by_cases h : σ e <;> simp [ProbabilityTheory.isingSpin_def, h]

/-- Total magnetization `∑ e, isingSpin (σ e)` equals `2 L² - 2 |c*(σ)|`. -/
theorem sum_isingSpin_eq_sub_card_cOfSpin {L : ℕ} [NeZero L] (σ : ToricConfig L) :
    (∑ e : ToricEdge L, ProbabilityTheory.isingSpin (σ e)) =
      (2 * L ^ 2 : ℝ) - 2 * ((cOfSpin σ).card : ℝ) := by
  have hle : (cOfSpin σ).card ≤ 2 * L ^ 2 := by
    calc (cOfSpin σ).card ≤ (Finset.univ : Finset (ToricEdge L)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * L ^ 2 := by rw [Finset.card_univ, card_toricEdge]
  have hcast : ((2 * L ^ 2 - (cOfSpin σ).card : ℕ) : ℝ) =
      (2 * L ^ 2 : ℝ) - ((cOfSpin σ).card : ℝ) := by
    rw [Nat.cast_sub hle]; push_cast; rfl
  simp_rw [isingSpin_eq_ite_cOfSpin]
  rw [← Finset.sum_sdiff (Finset.subset_univ (cOfSpin σ))]
  have h1 : (∑ e ∈ cOfSpin σ, if e ∈ cOfSpin σ then (-1 : ℝ) else 1) =
      -((cOfSpin σ).card : ℝ) := by
    rw [Finset.sum_congr rfl fun e he ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot he).elim]
    simp
  have h2 : (∑ e ∈ Finset.univ \ cOfSpin σ, if e ∈ cOfSpin σ then (-1 : ℝ) else 1) =
      (2 * L ^ 2 : ℝ) - ((cOfSpin σ).card : ℝ) := by
    rw [Finset.sum_congr rfl fun e he ↦
      ite_eq_right_iff.mpr fun hmem ↦ ((Finset.mem_sdiff.mp he).2 hmem).elim]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_toricEdge, hcast]
  rw [h1, h2]
  ring

/-- Error-set cardinality `|c*(σ)| = (2 L² - ∑ e, isingSpin (σ e)) / 2`. -/
theorem card_cOfSpin_eq {L : ℕ} [NeZero L] (σ : ToricConfig L) :
    ((cOfSpin σ).card : ℝ) =
      ((2 * L ^ 2 : ℝ) - ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (σ e)) / 2 := by
  linarith [sum_isingSpin_eq_sub_card_cOfSpin σ]

/-- Multi-spin product `isingSpinProd A σ` equals `(-1) ^ |c*(σ) ∩ A|`. -/
theorem isingSpinProd_eq_neg_one_pow_inter_cOfSpin {L : ℕ} [NeZero L]
    (A : Finset (ToricEdge L)) (σ : ToricConfig L) :
    ProbabilityTheory.isingSpinProd A σ = (-1 : ℝ) ^ (cOfSpin σ ∩ A).card := by
  rw [ProbabilityTheory.isingSpinProd_def]
  simp_rw [isingSpin_eq_ite_cOfSpin]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2
  ext e
  simp [and_comm]

/-- A plaquette `p` lies in `coboundary (cOfSpin σ)` iff its plaquette spin product is `-1`
(SI Eq. S81). -/
theorem mem_coboundary_cOfSpin_iff {L : ℕ} [NeZero L] (σ : ToricConfig L) (p : ToricSite L) :
    p ∈ coboundary (cOfSpin σ) ↔
      ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ = -1 := by
  rw [mem_coboundary_iff, isingSpinProd_eq_neg_one_pow_inter_cOfSpin]
  by_cases ho : Odd (cOfSpin σ ∩ plaquetteBoundary p).card
  · simp [ho, ho.neg_one_pow]
  · have he : Even (cOfSpin σ ∩ plaquetteBoundary p).card := Nat.not_odd_iff_even.mp ho
    simp only [ho, he.neg_one_pow, false_iff]
    norm_num

/-- Plaquette spin variable `U_p(σ) = ∏_{e ∈ ∂p} σ_e ∈ {-1, 1}` (SI Eq. S81). -/
def plaquetteSpin {L : ℕ} (σ : ToricConfig L) (p : ToricSite L) : ℝ :=
  ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ

/-- Definitional expansion of `plaquetteSpin`. -/
theorem plaquetteSpin_def {L : ℕ} (σ : ToricConfig L) (p : ToricSite L) :
    plaquetteSpin σ p = ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ := by rfl

/-- Every `plaquetteSpin σ p` squares to `1`. -/
@[simp]
theorem plaquetteSpin_sq {L : ℕ} (σ : ToricConfig L) (p : ToricSite L) :
    plaquetteSpin σ p ^ 2 = 1 := by
  rw [plaquetteSpin_def, sq, ProbabilityTheory.isingSpinProd_mul_isingSpinProd, symmDiff_self,
    Finset.bot_eq_empty, ProbabilityTheory.isingSpinProd_empty]

/-- Every `plaquetteSpin σ p` takes values in `{-1, 1}`. -/
theorem plaquetteSpin_eq_one_or_neg_one {L : ℕ} (σ : ToricConfig L) (p : ToricSite L) :
    plaquetteSpin σ p = 1 ∨ plaquetteSpin σ p = -1 :=
  sq_eq_one_iff.mp (plaquetteSpin_sq σ p)

/-- Characterization of `p ∈ coboundary (cOfSpin σ)` in terms of `plaquetteSpin`. -/
theorem plaquetteSpin_eq_ite_coboundary {L : ℕ} [NeZero L] (σ : ToricConfig L)
    (p : ToricSite L) :
    plaquetteSpin σ p = if p ∈ coboundary (cOfSpin σ) then -1 else 1 := by
  rcases plaquetteSpin_eq_one_or_neg_one σ p with h | h
  · have hnot : p ∉ coboundary (cOfSpin σ) := by
      rw [mem_coboundary_cOfSpin_iff, ← plaquetteSpin_def, h]
      norm_num
    simp [h, hnot]
  · have hmem : p ∈ coboundary (cOfSpin σ) := by
      rw [mem_coboundary_cOfSpin_iff, ← plaquetteSpin_def]
      exact h
    simp [h, hmem]

/-- Two spin configurations induce identical coboundaries iff all plaquette spins agree
(SI Eq. S81). -/
theorem coboundary_cOfSpin_eq_iff {L : ℕ} [NeZero L] (σ₁ σ₂ : ToricConfig L) :
    coboundary (cOfSpin σ₁) = coboundary (cOfSpin σ₂) ↔
      ∀ p : ToricSite L, plaquetteSpin σ₁ p = plaquetteSpin σ₂ p := by
  simp only [Finset.ext_iff, mem_coboundary_cOfSpin_iff, ← plaquetteSpin_def]
  refine ⟨fun h p ↦ ?_, fun h p ↦ by rw [h p]⟩
  rcases plaquetteSpin_eq_one_or_neg_one σ₁ p with h1 | h1 <;>
    rcases plaquetteSpin_eq_one_or_neg_one σ₂ p with h2 | h2
  · rw [h1, h2]
  · exfalso
    have hp := (h p).mpr h2
    linarith
  · exfalso
    have hp := (h p).mp h1
    linarith
  · rw [h1, h2]

/-- Exact coboundary defect count `|∂*(c*(σ₁) ∆ c*(σ₂))| = (L² - ∑_p U_p(σ₁) U_p(σ₂)) / 2`
(SI Eq. S81). -/
theorem card_coboundary_symmDiff_cOfSpin {L : ℕ} [NeZero L] (σ₁ σ₂ : ToricConfig L) :
    ((coboundary (symmDiff (cOfSpin σ₁) (cOfSpin σ₂))).card : ℝ) =
      ((L ^ 2 : ℝ) - ∑ p : ToricSite L, plaquetteSpin σ₁ p * plaquetteSpin σ₂ p) / 2 := by
  have hterm : ∀ p : ToricSite L,
      (if p ∈ coboundary (symmDiff (cOfSpin σ₁) (cOfSpin σ₂)) then (1 : ℝ) else 0) =
        (1 - plaquetteSpin σ₁ p * plaquetteSpin σ₂ p) / 2 := fun p ↦ by
    simp only [coboundary_symmDiff, Finset.mem_symmDiff, mem_coboundary_cOfSpin_iff,
      ← plaquetteSpin_def]
    rcases plaquetteSpin_eq_one_or_neg_one σ₁ p with h1 | h1 <;>
      rcases plaquetteSpin_eq_one_or_neg_one σ₂ p with h2 | h2 <;>
      simp [h1, h2]
    all_goals norm_num
  have hsum : (∑ p : ToricSite L,
      if p ∈ coboundary (symmDiff (cOfSpin σ₁) (cOfSpin σ₂)) then (1 : ℝ) else 0) =
      ((coboundary (symmDiff (cOfSpin σ₁) (cOfSpin σ₂))).card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← hsum, Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, card_toricSite, nsmul_eq_mul, mul_one]
  push_cast
  rfl

private lemma isingSpinProd_logicalZLoop1_eq_ite {L : ℕ} [NeZero L] (σ : ToricConfig L) :
    ProbabilityTheory.isingSpinProd (logicalZLoop1 L) σ =
      if (logicalClass (cOfSpin σ)).1 then -1 else 1 := by
  rw [isingSpinProd_eq_neg_one_pow_inter_cOfSpin, logicalClass_def]
  dsimp only
  by_cases ho : Odd (cOfSpin σ ∩ logicalZLoop1 L).card
  · simp [ho, ho.neg_one_pow]
  · simp [ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow]

private lemma isingSpinProd_logicalZLoop2_eq_ite {L : ℕ} [NeZero L] (σ : ToricConfig L) :
    ProbabilityTheory.isingSpinProd (logicalZLoop2 L) σ =
      if (logicalClass (cOfSpin σ)).2 then -1 else 1 := by
  rw [isingSpinProd_eq_neg_one_pow_inter_cOfSpin, logicalClass_def]
  dsimp only
  by_cases ho : Odd (cOfSpin σ ∩ logicalZLoop2 L).card
  · simp [ho, ho.neg_one_pow]
  · simp [ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow]

/-! ### Section 2: Replica Hamiltonian, Partition Function, and Logical Matching -/

/-- Effective Zeeman magnetic field `h(p) = (1/2) log((1 - p) / p)` associated to bit-flip error
probability `p` (Main Text Eq. 13, SI Eq. S81). -/
def toricReplicaField (p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 - p) / p)

/-- Definitional expansion of `toricReplicaField`. -/
theorem toricReplicaField_def (p : ℝ) :
    toricReplicaField p = (1 / 2 : ℝ) * Real.log ((1 - p) / p) := by rfl

/-- At `p = 1 / 2`, `toricReplicaField (1 / 2) = 0`. -/
theorem toricReplicaField_half : toricReplicaField (1 / 2) = 0 := by
  rw [toricReplicaField_def]
  norm_num

/-- Identity `(2 cosh(h(p)))² = (p (1 - p))⁻¹` for `0 < p < 1`. -/
theorem two_mul_cosh_toricReplicaField_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 * Real.cosh (toricReplicaField p)) ^ 2 = (p * (1 - p))⁻¹ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h2h : Real.exp (2 * toricReplicaField p) = (1 - p) / p := by
    rw [toricReplicaField_def, show 2 * ((1 / 2 : ℝ) * Real.log ((1 - p) / p)) =
      Real.log ((1 - p) / p) by ring, Real.exp_log (div_pos h1p hp0)]
  have hm2h : Real.exp (-(2 * toricReplicaField p)) = p / (1 - p) := by
    rw [Real.exp_neg, h2h, inv_div]
  rw [Real.cosh_eq]
  have hexp : (2 * ((Real.exp (toricReplicaField p) +
      Real.exp (-toricReplicaField p)) / 2)) ^ 2 =
      Real.exp (2 * toricReplicaField p) + 2 + Real.exp (-(2 * toricReplicaField p)) := by
    have h1 : Real.exp (2 * toricReplicaField p) = Real.exp (toricReplicaField p) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    have h2 : Real.exp (-(2 * toricReplicaField p)) = Real.exp (-toricReplicaField p) ^ 2 := by
      rw [show -(2 * toricReplicaField p) = -toricReplicaField p + -toricReplicaField p by ring,
        Real.exp_add, sq]
    have h3 : Real.exp (toricReplicaField p) * Real.exp (-toricReplicaField p) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, h2]
    linear_combination 2 * h3
  rw [hexp, h2h, hm2h]
  field_simp [hp0.ne', h1p.ne']
  ring

/-- Single-replica bit-flip error weight `p(c*(σ)) = exp(h ∑_e σ_e) / (2 cosh h)^{2 L²}`
for `0 < p < 1` (SI Eq. S81). -/
theorem toricBitFlipProb_cOfSpin (L : ℕ) [NeZero L] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (σ : ToricConfig L) :
    toricBitFlipProb L p (cOfSpin σ) =
      Real.exp (toricReplicaField p * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (σ e)) /
        (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let k := (cOfSpin σ).card
  have hk : k ≤ 2 * L ^ 2 := by
    calc k ≤ (Finset.univ : Finset (ToricEdge L)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * L ^ 2 := by rw [Finset.card_univ, card_toricEdge]
  have h2h : Real.exp (2 * toricReplicaField p) = (1 - p) / p := by
    rw [toricReplicaField_def, show 2 * ((1 / 2 : ℝ) * Real.log ((1 - p) / p)) =
      Real.log ((1 - p) / p) by ring, Real.exp_log (div_pos h1p hp0)]
  have hexp_num :
      Real.exp (toricReplicaField p * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (σ e)) =
        ((1 - p) / p) ^ (L ^ 2) / ((1 - p) / p) ^ k := by
    rw [sum_isingSpin_eq_sub_card_cOfSpin]
    have hsplit : toricReplicaField p * ((2 * L ^ 2 : ℝ) - 2 * (k : ℝ)) =
        ((L ^ 2 : ℕ) : ℝ) * (2 * toricReplicaField p) -
          ((k : ℕ) : ℝ) * (2 * toricReplicaField p) := by
      push_cast; ring
    rw [hsplit, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, h2h]
  have hcosh_den : (2 * Real.cosh (toricReplicaField p)) ^ (2 * L ^ 2) =
      (p * (1 - p))⁻¹ ^ (L ^ 2) := by
    rw [pow_mul, two_mul_cosh_toricReplicaField_sq hp0 hp1]
  have h1p_pow : (1 - p) ^ (2 * L ^ 2 - k) * (1 - p) ^ k = ((1 - p) ^ (L ^ 2)) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hk, mul_comm 2 (L ^ 2), pow_mul]
  rw [toricBitFlipProb_def, hexp_num, hcosh_den]
  change p ^ k * (1 - p) ^ (2 * L ^ 2 - k) = _
  rw [div_pow, div_pow, inv_pow, mul_pow]
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero _ hp0.ne'
  have hpL_ne : p ^ (L ^ 2) ≠ 0 := pow_ne_zero _ hp0.ne'
  have h1pk_ne : (1 - p) ^ k ≠ 0 := pow_ne_zero _ h1p.ne'
  have h1pL_ne : (1 - p) ^ (L ^ 2) ≠ 0 := pow_ne_zero _ h1p.ne'
  field_simp [hpk_ne, hpL_ne, h1pk_ne, h1pL_ne]
  exact h1p_pow

/-- Replica classical spin Hamiltonian `H({η_e^(α)})` (Main Text Eq. 13, SI Eq. S83). -/
def toricReplicaH (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ)
    (η : Fin R → ToricConfig L) : ℝ :=
  -(∑ α : Fin R,
    (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e) +
      (1 / 2 : ℝ) * Real.log (Real.cosh β) *
        ∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p +
      Real.log (1 + Real.tanh β ^ (L ^ 2) *
        if (∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p)
        then 1 else 0)))

/-- Definitional expansion of `toricReplicaH`. -/
theorem toricReplicaH_def (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ)
    (η : Fin R → ToricConfig L) :
    toricReplicaH L R β h η =
      -(∑ α : Fin R,
        (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e) +
          (1 / 2 : ℝ) * Real.log (Real.cosh β) *
            ∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p +
          Real.log (1 + Real.tanh β ^ (L ^ 2) *
            if (∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p)
            then 1 else 0))) := by rfl

private lemma exp_half_log_cosh_pow (β : ℝ) (n : ℕ) :
    Real.exp ((n : ℝ) / 2 * Real.log (Real.cosh β)) = Real.sqrt (Real.cosh β) ^ n := by
  have hsq : Real.exp ((1 / 2 : ℝ) * Real.log (Real.cosh β)) ^ 2 = Real.cosh β := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * ((1 / 2 : ℝ) * Real.log (Real.cosh β)) =
      Real.log (Real.cosh β) by push_cast; ring, Real.exp_log (Real.cosh_pos β)]
  have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log (Real.cosh β)) = Real.sqrt (Real.cosh β) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
  rw [show (n : ℝ) / 2 * Real.log (Real.cosh β) =
    (n : ℕ) * ((1 / 2 : ℝ) * Real.log (Real.cosh β)) by ring, Real.exp_nat_mul, hsqrt]

/-- Exact Boltzmann factor product expansion for `exp (-toricReplicaH L R β h η)` in terms of
coboundary defects. -/
theorem exp_neg_toricReplicaH_eq (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ)
    (η : Fin R → ToricConfig L) :
    Real.exp (-toricReplicaH L R β h η) =
      Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * (1 + Real.tanh β ^ (L ^ 2)) ^ R *
        ∏ α : Fin R,
          (Real.exp (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
            (Real.cosh β ^
              (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ *
            ((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
                then 1 else 0)) /
              (1 + Real.tanh β ^ (L ^ 2)))) := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  have ht_ne : 1 + Real.tanh β ^ (L ^ 2) ≠ 0 := (one_add_tanh_pow_pos hL1 β).ne'
  rw [toricReplicaH_def, neg_neg, Real.exp_sum]
  have hfac : ∀ α : Fin R,
      Real.exp (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e) +
        (1 / 2 : ℝ) * Real.log (Real.cosh β) *
          ∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p +
        Real.log (1 + Real.tanh β ^ (L ^ 2) *
          if (∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p)
          then 1 else 0)) =
      Real.sqrt (Real.cosh β) ^ (L ^ 2) * (1 + Real.tanh β ^ (L ^ 2)) *
        (Real.exp (h * ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
          (Real.cosh β ^
            (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ *
          ((1 + Real.tanh β ^ (L ^ 2) *
            (if coboundary (cOfSpin (η α)) = coboundary (cOfSpin (η (α + 1)))
              then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2)))) := fun α ↦ by
    let d := (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card
    have hd : (∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p) =
        (L ^ 2 : ℝ) - 2 * (d : ℝ) := by
      linarith [card_coboundary_symmDiff_cOfSpin (η α) (η (α + 1))]
    have hcosh_term : Real.exp ((1 / 2 : ℝ) * Real.log (Real.cosh β) *
        ∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p) =
        Real.sqrt (Real.cosh β) ^ (L ^ 2) * (Real.cosh β ^ d)⁻¹ := by
      rw [hd, show (1 / 2 : ℝ) * Real.log (Real.cosh β) * ((L ^ 2 : ℝ) - 2 * (d : ℝ)) =
        ((L ^ 2 : ℕ) : ℝ) / 2 * Real.log (Real.cosh β) - (d : ℕ) * Real.log (Real.cosh β) by
          push_cast; ring,
        Real.exp_sub, div_eq_mul_inv, exp_half_log_cosh_pow, Real.exp_nat_mul,
        Real.exp_log (Real.cosh_pos β)]
    have hlog_pos : 0 < 1 + Real.tanh β ^ (L ^ 2) *
        (if (∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p)
          then (1 : ℝ) else 0) := by
      split_ifs
      · simpa using one_add_tanh_pow_pos hL1 β
      · norm_num
    rw [Real.exp_add, Real.exp_add, hcosh_term, Real.exp_log hlog_pos]
    simp only [← coboundary_cOfSpin_eq_iff (η α) (η (α + 1))]
    change _ = Real.sqrt (Real.cosh β) ^ (L ^ 2) * (1 + Real.tanh β ^ (L ^ 2)) *
      (Real.exp _ * (Real.cosh β ^ d)⁻¹ * _)
    field_simp [ht_ne]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]

/-- Replica classical partition function `Z(β, h) = ∑_η exp(-H(η))` (SI Eq. S83). -/
def toricReplicaZ (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ) : ℝ :=
  ∑ η : Fin R → ToricConfig L, Real.exp (-toricReplicaH L R β h η)

/-- Definitional expansion of `toricReplicaZ`. -/
theorem toricReplicaZ_def (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ) :
    toricReplicaZ L R β h =
      ∑ η : Fin R → ToricConfig L, Real.exp (-toricReplicaH L R β h η) := by rfl

/-- Strict positivity `0 < toricReplicaZ L R β h`. -/
theorem toricReplicaZ_pos (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ) :
    0 < toricReplicaZ L R β h := by
  rw [toricReplicaZ_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Logical-class replica matching indicator `∏ α l, (1 + ∏_{e ∈ l} η_e^(α) η_e^(α+1)) / 2`
(Main Text Eq. 14, SI Eq. S84). -/
def toricLogicalMatchFactor (L R : ℕ) [NeZero L] [NeZero R]
    (η : Fin R → ToricConfig L) : ℝ :=
  ∏ α : Fin R,
    (((1 + ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η α) *
        ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η (α + 1))) / 2) *
      ((1 + ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η α) *
        ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η (α + 1))) / 2))

/-- Definitional expansion of `toricLogicalMatchFactor`. -/
theorem toricLogicalMatchFactor_def (L R : ℕ) [NeZero L] [NeZero R]
    (η : Fin R → ToricConfig L) :
    toricLogicalMatchFactor L R η =
      ∏ α : Fin R,
        (((1 + ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η α) *
            ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η (α + 1))) / 2) *
          ((1 + ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η α) *
            ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η (α + 1))) / 2)) := by rfl

/-- `toricLogicalMatchFactor` equals the `0/1` indicator that all replicas share the same
homological class `logicalClass (cOfSpin (η α))` (SI Eq. S84). -/
theorem toricLogicalMatchFactor_eq_ite (L R : ℕ) [NeZero L] [NeZero R]
    (η : Fin R → ToricConfig L) :
    toricLogicalMatchFactor L R η =
      if ∀ α : Fin R, logicalClass (cOfSpin (η α)) = logicalClass (cOfSpin (η (α + 1)))
      then 1 else 0 := by
  have hfac : ∀ α : Fin R,
      (((1 + ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η α) *
          ProbabilityTheory.isingSpinProd (logicalZLoop1 L) (η (α + 1))) / 2) *
        ((1 + ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η α) *
          ProbabilityTheory.isingSpinProd (logicalZLoop2 L) (η (α + 1))) / 2)) =
      if logicalClass (cOfSpin (η α)) = logicalClass (cOfSpin (η (α + 1)))
      then 1 else 0 := fun α ↦ by
    rw [isingSpinProd_logicalZLoop1_eq_ite, isingSpinProd_logicalZLoop1_eq_ite,
      isingSpinProd_logicalZLoop2_eq_ite, isingSpinProd_logicalZLoop2_eq_ite]
    simp only [Prod.ext_iff]
    rcases logicalClass (cOfSpin (η α)) with ⟨_ | _, _ | _⟩ <;>
      rcases logicalClass (cOfSpin (η (α + 1))) with ⟨_ | _, _ | _⟩ <;> norm_num
  rw [toricLogicalMatchFactor_def]
  simp_rw [hfac]
  by_cases h : ∀ α : Fin R, logicalClass (cOfSpin (η α)) = logicalClass (cOfSpin (η (α + 1)))
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot h).elim)]
    exact Finset.prod_eq_one fun α _ ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot (h α)).elim
  · push Not at h
    obtain ⟨α₀, hα₀⟩ := h
    rw [ite_eq_right_iff.mpr (fun hall ↦ (hα₀ (hall α₀)).elim)]
    exact Finset.prod_eq_zero (Finset.mem_univ α₀)
      (ite_eq_right_iff.mpr fun heq ↦ (hα₀ heq).elim)

/-- Nonnegativity of `toricLogicalMatchFactor`. -/
theorem toricLogicalMatchFactor_nonneg (L R : ℕ) [NeZero L] [NeZero R]
    (η : Fin R → ToricConfig L) :
    0 ≤ toricLogicalMatchFactor L R η := by
  rw [toricLogicalMatchFactor_eq_ite]
  split_ifs <;> norm_num

/-- `toricLogicalMatchFactor` evaluates to `1` on the uniform all-`+1` configuration. -/
@[simp]
theorem toricLogicalMatchFactor_true (L R : ℕ) [NeZero L] [NeZero R] :
    toricLogicalMatchFactor L R (fun _ _ ↦ true) = 1 := by
  rw [toricLogicalMatchFactor_eq_ite]
  simp

/-- Gibbs expectation value `⟨f⟩` under the replica Hamiltonian `toricReplicaH`
(Main Text Eq. 14, SI Eq. S85). -/
def toricReplicaExpect (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ)
    (f : (Fin R → ToricConfig L) → ℝ) : ℝ :=
  (∑ η : Fin R → ToricConfig L, Real.exp (-toricReplicaH L R β h η) * f η) /
    toricReplicaZ L R β h

/-- Definitional expansion of `toricReplicaExpect`. -/
theorem toricReplicaExpect_def (L R : ℕ) [NeZero L] [NeZero R] (β h : ℝ)
    (f : (Fin R → ToricConfig L) → ℝ) :
    toricReplicaExpect L R β h f =
      (∑ η : Fin R → ToricConfig L, Real.exp (-toricReplicaH L R β h η) * f η) /
        toricReplicaZ L R β h := by rfl

/-- Strict positivity of `toricReplicaExpect L R β h (toricLogicalMatchFactor L R)`. -/
theorem toricReplicaExpect_toricLogicalMatchFactor_pos (L R : ℕ) [NeZero L] [NeZero R]
    (β h : ℝ) :
    0 < toricReplicaExpect L R β h (toricLogicalMatchFactor L R) := by
  rw [toricReplicaExpect_def]
  refine div_pos ?_ (toricReplicaZ_pos L R β h)
  refine Finset.sum_pos' (fun η _ ↦ mul_nonneg (Real.exp_pos _).le
      (toricLogicalMatchFactor_nonneg L R η)) ?_
  refine ⟨fun _ _ ↦ true, Finset.mem_univ _, ?_⟩
  rw [toricLogicalMatchFactor_true, mul_one]
  exact Real.exp_pos _

end Papers.arxiv_2312_16991
