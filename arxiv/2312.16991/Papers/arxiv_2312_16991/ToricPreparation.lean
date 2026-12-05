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

public import Papers.arxiv_2312_16991.ToricPOVM
public import Papers.arxiv_2312_16991.Defs

/-!
# Imperfect POVM-Prepared 2D Toric Code States and Exact gKL Matrix Elements

Formalizes the four orthonormal imperfect logical codewords `toricLogicalVec` and encoding isometry
`toricEncodeIso` prepared by the noisy plaquette-measurement POVM on the `L × L` periodic torus
(`2 ≤ L`), the ground-sector overlap `toricGroundOverlap`, exact logical matrix elements
`⟨q₁|_L X_c |q₂⟩_L`, the single-qubit bit-flip noise channel `toricBitFlipProb` and
`toricBitFlipKraus`, the `QECSystem` instantiation `toricImperfectQEC`, exact generalized
Knill–Laflamme matrix elements `(Λ + B)_{c₁ c₂, q₁ q₂}`, `λ_{c₁ c₂}`, `Λ_{c₁ c₂, q₁ q₂}`, and
`B_{c₁ c₂, q₁ q₂}`, and non-vanishing distance-independent single-edge AQEC violation. All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.toricPlusVec`, `toricLogicalVec`, `toricEncodeIso`,
  `toricGroundOverlap`, `toricEncodeIso_isometry`: orthonormal imperfect logical basis states and
  exact matrix elements of Pauli-`X` strings.
- `Papers.arxiv_2312_16991.toricBitFlipProb`, `toricBitFlipKraus`, `toricImperfectQEC`:
  single-qubit bit-flip noise channel and `QECSystem` instantiation.
- `Papers.arxiv_2312_16991.toricImperfectQEC_aqecTotalMatrix_apply`,
  `toricImperfectQEC_aqecLambdaScalar`, `toricImperfectQEC_aqecLambdaMatrix_apply`,
  `toricImperfectQEC_aqecBMatrix_apply`, `toricImperfectQEC_aqecBMatrix_empty_singleton`,
  `toricImperfectQEC_aqecRelativeEntropy_pos`: exact gKL matrix elements and strictly positive AQEC
  relative entropy for all finite `β` and `0 < p < 1`.

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eq. (12),
Main Text p. 4, and Supplemental Information Sec. SIII, Eqs. (S69)–(S72) and (S74)–(S80).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Section 1: Imperfect Logical Codewords and Encoding Isometry -/

/-- Normalized uniform superposition `|+⟩^{⊗ n}` on `ToricConfig L` with amplitude `2^{-L²}`. -/
def toricPlusVec (L : ℕ) : ToricConfig L → ℂ :=
  fun _ ↦ (((2 : ℝ) ^ (L ^ 2))⁻¹ : ℂ)

/-- Definitional expansion of `toricPlusVec`. -/
theorem toricPlusVec_def (L : ℕ) :
    toricPlusVec L = fun _ : ToricConfig L ↦ (((2 : ℝ) ^ (L ^ 2))⁻¹ : ℂ) := by rfl

/-- Evaluation of `toricPlusVec`. -/
@[simp, grind =]
theorem toricPlusVec_apply (L : ℕ) (σ : ToricConfig L) :
    toricPlusVec L σ = (((2 : ℝ) ^ (L ^ 2))⁻¹ : ℂ) := by rfl

/-- Normalized imperfect logical basis state `|q⟩_L` (`q : Bool × Bool`, indexing
`{|++⟩_L, |-+⟩_L, |+-⟩_L, |--⟩_L}`) prepared by the plaquette POVM `s_p = +1`
(Main Text Eq. 12, SI Eq. S69). -/
def toricLogicalVec (L : ℕ) [NeZero L] (β : ℝ) (q : Bool × Bool) : ToricConfig L → ℂ :=
  fun σ ↦
    (((Real.sqrt (toricGaugeZ L β))⁻¹ *
      ProbabilityTheory.isingSpinProd (logicalZSupport L q) σ *
      Real.exp ((β / 2) * ∑ p : ToricSite L,
        ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) : ℝ) : ℂ)

/-- Definitional expansion of `toricLogicalVec`. -/
theorem toricLogicalVec_def (L : ℕ) [NeZero L] (β : ℝ) (q : Bool × Bool) :
    toricLogicalVec L β q = fun σ ↦
      (((Real.sqrt (toricGaugeZ L β))⁻¹ *
        ProbabilityTheory.isingSpinProd (logicalZSupport L q) σ *
        Real.exp ((β / 2) * ∑ p : ToricSite L,
          ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) : ℝ) : ℂ) := by rfl

/-- Coordinatewise evaluation of `toricLogicalVec`. -/
@[simp, grind =]
theorem toricLogicalVec_apply (L : ℕ) [NeZero L] (β : ℝ) (q : Bool × Bool)
    (σ : ToricConfig L) :
    toricLogicalVec L β q σ =
      (((Real.sqrt (toricGaugeZ L β))⁻¹ *
        ProbabilityTheory.isingSpinProd (logicalZSupport L q) σ *
        Real.exp ((β / 2) * ∑ p : ToricSite L,
          ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) : ℝ) : ℂ) := by rfl

/-- Post-selected POVM state `toricPOVMKraus L β (fun _ ↦ true) *ᵥ toricPlusVec L` is strictly
proportional to `|++⟩_L = toricLogicalVec L β (false, false)` (Main Text Eq. 12, SI Eq. S69). -/
theorem toricPOVMKraus_true_mulVec_toricPlusVec (L : ℕ) [NeZero L] (β : ℝ) :
    toricPOVMKraus L β (fun _ ↦ true) *ᵥ toricPlusVec L =
      ((((2 : ℝ) ^ (L ^ 2))⁻¹ * (Real.sqrt (2 * Real.cosh β))⁻¹ ^ (L ^ 2) *
          Real.sqrt (toricGaugeZ L β) : ℝ) : ℂ) •
        toricLogicalVec L β (false, false) := by
  ext σ
  rw [toricPOVMKraus_eq_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, toricPlusVec_apply,
    toricLogicalVec_apply, logicalZSupport_false_false, ProbabilityTheory.isingSpinProd_empty,
    mul_one, smul_eq_mul]
  simp only [ProbabilityTheory.isingSpin_true, one_mul, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]
  congr 1
  have hZ : Real.sqrt (toricGaugeZ L β) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (toricGaugeZ_pos L β)
  field_simp [hZ]

/-- Applying logical `Z_q` (`pauliZString (logicalZSupport L q)`) to `|++⟩_L` produces `|q⟩_L`
(Main Text Eq. 12, SI Eq. S69). -/
theorem pauliZString_logicalZSupport_mulVec_false_false (L : ℕ) [NeZero L] (β : ℝ)
    (q : Bool × Bool) :
    pauliZString (logicalZSupport L q) *ᵥ toricLogicalVec L β (false, false) =
      toricLogicalVec L β q := by
  ext σ
  rw [pauliZString_def, Matrix.mulVec_diagonal, toricLogicalVec_apply, toricLogicalVec_apply,
    logicalZSupport_false_false, ProbabilityTheory.isingSpinProd_empty, mul_one,
    ← Complex.ofReal_mul]
  congr 1; ring

/-- Action of any `pauliXString c` on `toricLogicalVec L β q`. -/
theorem pauliXString_mulVec_toricLogicalVec (L : ℕ) [NeZero L] (β : ℝ)
    (c : Finset (ToricEdge L)) (q : Bool × Bool) (σ : ToricConfig L) :
    (pauliXString c *ᵥ toricLogicalVec L β q) σ =
      toricLogicalVec L β q (flipEdges c σ) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [pauliXString_apply]
  rw [Finset.sum_eq_single (flipEdges c σ)]
  · simp
  · intro τ _ hτ; simp [hτ]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Dual loop `X_{l₂*}` acts on `|q⟩_L` with eigenvalue `(-1)^{q₁}` when `2 ≤ L` (SI p. 13). -/
theorem pauliXString_dualXLoop2_mulVec_toricLogicalVec {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (β : ℝ) (q : Bool × Bool) :
    pauliXString (dualXLoop2 L) *ᵥ toricLogicalVec L β q =
      (if q.1 then (-1 : ℂ) else 1) • toricLogicalVec L β q := by
  ext σ
  rw [pauliXString_mulVec_toricLogicalVec, Pi.smul_apply, toricLogicalVec_apply,
    toricLogicalVec_apply, isingSpinProd_flipEdges]
  have hplaq : ∀ p : ToricSite L,
      ProbabilityTheory.isingSpinProd (plaquetteBoundary p) (flipEdges (dualXLoop2 L) σ) =
        ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ := fun p ↦ by
    rw [isingSpinProd_plaquetteBoundary_flipEdges, coboundary_dualXLoop2 hL]
    simp
  simp_rw [hplaq]
  have hsign : ((-1 : ℝ) ^ (dualXLoop2 L ∩ logicalZSupport L q).card : ℂ) =
      if q.1 then (-1 : ℂ) else 1 := by
    rcases q with ⟨_ | _, _ | _⟩ <;>
      simp [Finset.inter_union_distrib_left]
  rw [smul_eq_mul, ← hsign]
  push_cast; ring

/-- Dual loop `X_{l₁*}` acts on `|q⟩_L` with eigenvalue `(-1)^{q₂}` when `2 ≤ L` (SI p. 13). -/
theorem pauliXString_dualXLoop1_mulVec_toricLogicalVec {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (β : ℝ) (q : Bool × Bool) :
    pauliXString (dualXLoop1 L) *ᵥ toricLogicalVec L β q =
      (if q.2 then (-1 : ℂ) else 1) • toricLogicalVec L β q := by
  ext σ
  rw [pauliXString_mulVec_toricLogicalVec, Pi.smul_apply, toricLogicalVec_apply,
    toricLogicalVec_apply, isingSpinProd_flipEdges]
  have hplaq : ∀ p : ToricSite L,
      ProbabilityTheory.isingSpinProd (plaquetteBoundary p) (flipEdges (dualXLoop1 L) σ) =
        ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ := fun p ↦ by
    rw [isingSpinProd_plaquetteBoundary_flipEdges, coboundary_dualXLoop1 hL]
    simp
  simp_rw [hplaq]
  have hsign : ((-1 : ℝ) ^ (dualXLoop1 L ∩ logicalZSupport L q).card : ℂ) =
      if q.2 then (-1 : ℂ) else 1 := by
    rcases q with ⟨_ | _, _ | _⟩ <;>
      simp [Finset.inter_union_distrib_left]
  rw [smul_eq_mul, ← hsign]
  push_cast; ring

/-- Encoding matrix `V : Bool × Bool → ToricConfig L` of the four imperfect toric logical states. -/
def toricEncodeIso (L : ℕ) [NeZero L] (β : ℝ) : Matrix (ToricConfig L) (Bool × Bool) ℂ :=
  Matrix.of fun σ q ↦ toricLogicalVec L β q σ

/-- Definitional expansion of `toricEncodeIso`. -/
theorem toricEncodeIso_def (L : ℕ) [NeZero L] (β : ℝ) :
    toricEncodeIso L β = Matrix.of fun σ q ↦ toricLogicalVec L β q σ := by rfl

/-- Entrywise evaluation of `toricEncodeIso`. -/
@[simp, grind =]
theorem toricEncodeIso_apply (L : ℕ) [NeZero L] (β : ℝ) (σ : ToricConfig L)
    (q : Bool × Bool) :
    toricEncodeIso L β σ q = toricLogicalVec L β q σ := by rfl

/-- Ground-sector overlap `⟨++|_L X_c |++⟩_L` as a real function of `(L, β, c)` (SI Eq. S74). -/
def toricGroundOverlap (L : ℕ) [NeZero L] (β : ℝ) (c : Finset (ToricEdge L)) : ℝ :=
  (Real.cosh β ^ (coboundary c).card)⁻¹ *
    ((1 + Real.tanh β ^ (L ^ 2) * (if coboundary c = ∅ then 1 else 0)) /
      (1 + Real.tanh β ^ (L ^ 2)))

/-- Definitional expansion of `toricGroundOverlap`. -/
theorem toricGroundOverlap_def (L : ℕ) [NeZero L] (β : ℝ) (c : Finset (ToricEdge L)) :
    toricGroundOverlap L β c =
      (Real.cosh β ^ (coboundary c).card)⁻¹ *
        ((1 + Real.tanh β ^ (L ^ 2) * (if coboundary c = ∅ then 1 else 0)) /
          (1 + Real.tanh β ^ (L ^ 2))) := by rfl

/-- `toricGroundOverlap L β ∅` equals `1` when `1 ≤ L`. -/
@[simp]
theorem toricGroundOverlap_empty (L : ℕ) [NeZero L] (β : ℝ) :
    toricGroundOverlap L β ∅ = 1 := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  rw [toricGroundOverlap_def, coboundary_empty, Finset.card_empty, pow_zero, inv_one, one_mul]
  simp [div_self (one_add_tanh_pow_pos hL1 β).ne']

/-- Strict positivity `0 < toricGroundOverlap L β c` for every `L` (`[NeZero L]`), `β`, and `c`. -/
theorem toricGroundOverlap_pos (L : ℕ) [NeZero L] (β : ℝ) (c : Finset (ToricEdge L)) :
    0 < toricGroundOverlap L β c := by
  have hL1 : 1 ≤ L ^ 2 := by
    have : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  rw [toricGroundOverlap_def]
  refine mul_pos (inv_pos.mpr (pow_pos (Real.cosh_pos β) _))
    (div_pos ?_ (one_add_tanh_pow_pos hL1 β))
  split_ifs
  · simpa using one_add_tanh_pow_pos hL1 β
  · norm_num

/-- Exact logical matrix elements `⟨q₁|_L X_c |q₂⟩_L` in terms of `toricGroundOverlap`
for `2 ≤ L` (SI Eqs. S74, S76, S77). -/
theorem toricEncodeIso_conjTranspose_mul_pauliXString_mul (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (β : ℝ) (c : Finset (ToricEdge L)) (q₁ q₂ : Bool × Bool) :
    ((toricEncodeIso L β)ᴴ * pauliXString c * toricEncodeIso L β) q₁ q₂ =
      if q₁ = q₂ then
        (commSign c q₂ : ℂ) * ((Real.cosh β ^ (coboundary c).card)⁻¹ : ℂ) *
          (((1 + Real.tanh β ^ (L ^ 2) * (if coboundary c = ∅ then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2)) : ℝ) : ℂ)
      else 0 := by
  have hentry : ∀ r₁ r₂ : Bool × Bool, ∀ M : Matrix (ToricConfig L) (ToricConfig L) ℂ,
      ((toricEncodeIso L β)ᴴ * M * toricEncodeIso L β) r₁ r₂ =
        ∑ σ : ToricConfig L,
          star (toricLogicalVec L β r₁ σ) * (M *ᵥ toricLogicalVec L β r₂) σ := by
    intro r₁ r₂ M
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.conjTranspose_apply, toricEncodeIso_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
    congr 1
  by_cases hq : q₁ = q₂
  · subst hq
    simp only [↓reduceIte]
    rw [hentry]
    simp_rw [pauliXString_mulVec_toricLogicalVec]
    have hterm : ∀ σ : ToricConfig L,
        star (toricLogicalVec L β q₁ σ) * toricLogicalVec L β q₁ (flipEdges c σ) =
          (((toricGaugeZ L β)⁻¹ * commSign c q₁ *
            Real.exp (β * ∑ p ∈ Finset.univ \ coboundary c,
              ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) : ℝ) : ℂ) := fun σ ↦ by
      rw [toricLogicalVec_apply, toricLogicalVec_apply, RCLike.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      congr 1
      rw [isingSpinProd_flipEdges, ← commSign_def]
      have hsq_spin : ProbabilityTheory.isingSpinProd (logicalZSupport L q₁) σ *
          ProbabilityTheory.isingSpinProd (logicalZSupport L q₁) σ = 1 := by
        rw [ProbabilityTheory.isingSpinProd_mul_isingSpinProd, symmDiff_self,
          Finset.bot_eq_empty, ProbabilityTheory.isingSpinProd_empty]
      have hsq_Z : (Real.sqrt (toricGaugeZ L β))⁻¹ * (Real.sqrt (toricGaugeZ L β))⁻¹ =
          (toricGaugeZ L β)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (toricGaugeZ_pos L β).le]
      have hexp : Real.exp ((β / 2) * ∑ p : ToricSite L,
            ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) *
          Real.exp ((β / 2) * ∑ p : ToricSite L,
            ProbabilityTheory.isingSpinProd (plaquetteBoundary p) (flipEdges c σ)) =
          Real.exp (β * ∑ p ∈ Finset.univ \ coboundary c,
            ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) := by
        rw [← Real.exp_add]
        congr 1
        rw [← mul_add, ← Finset.sum_add_distrib,
          ← Finset.sum_sdiff (Finset.subset_univ (coboundary c))]
        have hzero : (∑ p ∈ coboundary c,
            (ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ +
              ProbabilityTheory.isingSpinProd (plaquetteBoundary p) (flipEdges c σ))) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            rw [isingSpinProd_plaquetteBoundary_flipEdges]; simp only [hp, ↓reduceIte]; ring
        have htwo : (∑ p ∈ Finset.univ \ coboundary c,
            (ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ +
              ProbabilityTheory.isingSpinProd (plaquetteBoundary p) (flipEdges c σ))) =
            2 * ∑ p ∈ Finset.univ \ coboundary c,
              ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [isingSpinProd_plaquetteBoundary_flipEdges]
          simp only [(Finset.mem_sdiff.mp hp).2, ↓reduceIte]; ring
        rw [hzero, add_zero, htwo]; ring
      calc _ = ((Real.sqrt (toricGaugeZ L β))⁻¹ * (Real.sqrt (toricGaugeZ L β))⁻¹) *
            commSign c q₁ *
            (ProbabilityTheory.isingSpinProd (logicalZSupport L q₁) σ *
              ProbabilityTheory.isingSpinProd (logicalZSupport L q₁) σ) *
            (Real.exp ((β / 2) * ∑ p : ToricSite L,
                ProbabilityTheory.isingSpinProd (plaquetteBoundary p) σ) *
              Real.exp ((β / 2) * ∑ p : ToricSite L,
                ProbabilityTheory.isingSpinProd (plaquetteBoundary p) (flipEdges c σ))) := by ring
        _ = _ := by rw [hsq_Z, hsq_spin, mul_one, hexp]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, ← toricDefectZ_def]
    have hcard_le : (coboundary c).card ≤ L ^ 2 := by
      calc (coboundary c).card ≤ (Finset.univ : Finset (ToricSite L)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = L ^ 2 := by rw [Finset.card_univ, card_toricSite]
    have hL1 : 1 ≤ L ^ 2 := by nlinarith
    have hcosh_split : Real.cosh β ^ (L ^ 2) =
        Real.cosh β ^ (L ^ 2 - (coboundary c).card) * Real.cosh β ^ (coboundary c).card := by
      rw [← pow_add, Nat.sub_add_cancel hcard_le]
    have hreal : (toricGaugeZ L β)⁻¹ * commSign c q₁ * toricDefectZ L β (coboundary c) =
        commSign c q₁ * (Real.cosh β ^ (coboundary c).card)⁻¹ *
          ((1 + Real.tanh β ^ (L ^ 2) * (if coboundary c = ∅ then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2))) := by
      rw [toricDefectZ_eq L hL β (coboundary c), toricGaugeZ_eq_cosh_mul_one_add_tanh L hL β,
        hcosh_split]
      have h2_ne : ((2 : ℝ) ^ (2 * L ^ 2)) ≠ 0 := by positivity
      have hc1_ne : Real.cosh β ^ (L ^ 2 - (coboundary c).card) ≠ 0 :=
        pow_ne_zero _ (Real.cosh_pos β).ne'
      have hc2_ne : Real.cosh β ^ (coboundary c).card ≠ 0 :=
        pow_ne_zero _ (Real.cosh_pos β).ne'
      have ht_ne : 1 + Real.tanh β ^ (L ^ 2) ≠ 0 := (one_add_tanh_pow_pos hL1 β).ne'
      field_simp [h2_ne, hc1_ne, hc2_ne, ht_ne]
    rw [hreal]
    push_cast; ring
  · simp only [hq, ↓reduceIte]
    have hsymm : ∀ d : Finset (ToricEdge L), ∀ s₁ s₂ : ℂ,
        pauliXString d *ᵥ toricLogicalVec L β q₁ = s₁ • toricLogicalVec L β q₁ →
        pauliXString d *ᵥ toricLogicalVec L β q₂ = s₂ • toricLogicalVec L β q₂ →
        star s₁ * s₂ = -1 →
        ((toricEncodeIso L β)ᴴ * pauliXString c * toricEncodeIso L β) q₁ q₂ = 0 := by
      intro d s₁ s₂ hd₁ hd₂ hneg
      have hcomm : pauliXString c * pauliXString d = pauliXString d * pauliXString c := by
        rw [pauliXString_mul_pauliXString, pauliXString_mul_pauliXString, symmDiff_comm]
      have hself : ((toricEncodeIso L β)ᴴ * pauliXString c * toricEncodeIso L β) q₁ q₂ =
          (star s₁ * s₂) *
            ((toricEncodeIso L β)ᴴ * pauliXString c * toricEncodeIso L β) q₁ q₂ := by
        calc ((toricEncodeIso L β)ᴴ * pauliXString c * toricEncodeIso L β) q₁ q₂
            = ((toricEncodeIso L β)ᴴ * (pauliXString c * (pauliXString d * pauliXString d)) *
                toricEncodeIso L β) q₁ q₂ := by
                rw [pauliXString_mul_self, Matrix.mul_one]
          _ = ((pauliXString d * toricEncodeIso L β)ᴴ * pauliXString c *
                (pauliXString d * toricEncodeIso L β)) q₁ q₂ := by
                have hmat : (toricEncodeIso L β)ᴴ * (pauliXString c *
                      (pauliXString d * pauliXString d)) * toricEncodeIso L β =
                    (pauliXString d * toricEncodeIso L β)ᴴ * pauliXString c *
                      (pauliXString d * toricEncodeIso L β) := by
                  rw [Matrix.conjTranspose_mul, conjTranspose_pauliXString]
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (pauliXString c) (pauliXString d), hcomm,
                    Matrix.mul_assoc]
                exact congr_fun₂ hmat q₁ q₂
          _ = ∑ σ : ToricConfig L,
                star ((pauliXString d *ᵥ toricLogicalVec L β q₁) σ) *
                  (pauliXString c *ᵥ (pauliXString d *ᵥ toricLogicalVec L β q₂)) σ := by
                rw [Matrix.mul_assoc, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun σ _ ↦ ?_
                have hv : ∀ r, ∀ τ, (pauliXString d * toricEncodeIso L β) τ r =
                    (pauliXString d *ᵥ toricLogicalVec L β r) τ := fun r τ ↦ by
                  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]; rfl
                simp only [Matrix.conjTranspose_apply, hv, Matrix.mul_apply, Matrix.mulVec,
                  dotProduct]
          _ = _ := by
                rw [hd₁, hd₂, Matrix.mulVec_smul]
                have hrearr : ∀ σ : ToricConfig L,
                    star (toricLogicalVec L β q₁ σ) * star s₁ *
                      (s₂ * (pauliXString c *ᵥ toricLogicalVec L β q₂) σ) =
                    (star s₁ * s₂) * (star (toricLogicalVec L β q₁ σ) *
                      (pauliXString c *ᵥ toricLogicalVec L β q₂) σ) := fun _ ↦ by ring
                simp only [Pi.smul_apply, smul_eq_mul, star_mul, hrearr]
                rw [← Finset.mul_sum, hentry]
      rw [hneg, neg_one_mul] at hself
      linear_combination hself / 2
    by_cases hq1 : q₁.1 ≠ q₂.1
    · refine hsymm (dualXLoop2 L) (if q₁.1 then -1 else 1) (if q₂.1 then -1 else 1)
        (pauliXString_dualXLoop2_mulVec_toricLogicalVec hL β q₁)
        (pauliXString_dualXLoop2_mulVec_toricLogicalVec hL β q₂) ?_
      rcases q₁ with ⟨_ | _, _⟩ <;> rcases q₂ with ⟨_ | _, _⟩
      · exact (hq1 rfl).elim
      · norm_num
      · norm_num
      · exact (hq1 rfl).elim
    · push Not at hq1
      have hq2 : q₁.2 ≠ q₂.2 := fun h ↦ hq (Prod.ext hq1 h)
      refine hsymm (dualXLoop1 L) (if q₁.2 then -1 else 1) (if q₂.2 then -1 else 1)
        (pauliXString_dualXLoop1_mulVec_toricLogicalVec hL β q₁)
        (pauliXString_dualXLoop1_mulVec_toricLogicalVec hL β q₂) ?_
      rcases q₁ with ⟨_, _ | _⟩ <;> rcases q₂ with ⟨_, _ | _⟩
      · exact (hq2 rfl).elim
      · norm_num
      · norm_num
      · exact (hq2 rfl).elim

/-- Compact form of `⟨q₁|_L X_c |q₂⟩_L` using `toricGroundOverlap` (SI Eq. S77). -/
theorem toricEncodeIso_conjTranspose_mul_pauliXString_mul_eq_overlap (L : ℕ) [NeZero L]
    (hL : 2 ≤ L) (β : ℝ) (c : Finset (ToricEdge L)) (q₁ q₂ : Bool × Bool) :
    ((toricEncodeIso L β)ᴴ * pauliXString c * toricEncodeIso L β) q₁ q₂ =
      if q₁ = q₂ then ((commSign c q₂ * toricGroundOverlap L β c : ℝ) : ℂ) else 0 := by
  rw [toricEncodeIso_conjTranspose_mul_pauliXString_mul L hL β c q₁ q₂, toricGroundOverlap_def]
  by_cases hq : q₁ = q₂
  · simp only [hq, ↓reduceIte]; push_cast; ring
  · simp [hq]

/-- Exact orthonormality `(toricEncodeIso L β)ᴴ * toricEncodeIso L β = 1` of the four imperfect
toric logical codewords when `2 ≤ L` (Main Text Eq. 12, SI Eq. S69). -/
theorem toricEncodeIso_isometry (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β : ℝ) :
    (toricEncodeIso L β)ᴴ * toricEncodeIso L β = 1 := by
  ext q₁ q₂
  have h := toricEncodeIso_conjTranspose_mul_pauliXString_mul_eq_overlap L hL β ∅ q₁ q₂
  rw [pauliXString_empty, Matrix.mul_one] at h
  rw [h, Matrix.one_apply]
  by_cases hq : q₁ = q₂
  · subst hq; simp
  · simp [hq]

/-! ### Section 2: Bit-Flip Noise, `toricImperfectQEC`, and Exact gKL Matrix Elements -/

/-- Independent single-qubit bit-flip error probability `p(c) = p^{|c|} (1 - p)^{2 L² - |c|}`
on `ToricEdge L` (SI Eqs. S70–S71). -/
def toricBitFlipProb (L : ℕ) (p : ℝ) (c : Finset (ToricEdge L)) : ℝ :=
  p ^ c.card * (1 - p) ^ (2 * L ^ 2 - c.card)

/-- Definitional expansion of `toricBitFlipProb`. -/
theorem toricBitFlipProb_def (L : ℕ) (p : ℝ) (c : Finset (ToricEdge L)) :
    toricBitFlipProb L p c = p ^ c.card * (1 - p) ^ (2 * L ^ 2 - c.card) := by rfl

/-- Nonnegativity of `toricBitFlipProb` for `0 ≤ p ≤ 1`. -/
theorem toricBitFlipProb_nonneg {L : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Finset (ToricEdge L)) :
    0 ≤ toricBitFlipProb L p c := by
  rw [toricBitFlipProb_def]
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- Strict positivity of `toricBitFlipProb` for `0 < p < 1`. -/
theorem toricBitFlipProb_pos {L : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (c : Finset (ToricEdge L)) :
    0 < toricBitFlipProb L p c := by
  rw [toricBitFlipProb_def]
  exact mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)

/-- Normalization `∑ c, toricBitFlipProb L p c = 1` over `Finset (ToricEdge L)` (SI Eq. S71). -/
theorem sum_toricBitFlipProb (L : ℕ) [NeZero L] (p : ℝ) :
    (∑ c : Finset (ToricEdge L), toricBitFlipProb L p c) = 1 := by
  have hprod := Finset.prod_add (fun _ : ToricEdge L ↦ p) (fun _ : ToricEdge L ↦ 1 - p)
    (Finset.univ : Finset (ToricEdge L))
  have hlhs : (∏ _ ∈ (Finset.univ : Finset (ToricEdge L)), (p + (1 - p))) = 1 := by
    simp
  rw [hlhs, Finset.powerset_univ] at hprod
  rw [← hprod.symm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [toricBitFlipProb_def, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ c), Finset.card_univ, card_toricEdge]

/-- Kraus operator `E_c = √(p(c)) X_c` of the single-qubit bit-flip channel (SI Eq. S70). -/
def toricBitFlipKraus (L : ℕ) [NeZero L] (p : ℝ) (c : Finset (ToricEdge L)) :
    Matrix (ToricConfig L) (ToricConfig L) ℂ :=
  ((Real.sqrt (toricBitFlipProb L p c) : ℝ) : ℂ) • pauliXString c

/-- Definitional expansion of `toricBitFlipKraus`. -/
theorem toricBitFlipKraus_def (L : ℕ) [NeZero L] (p : ℝ) (c : Finset (ToricEdge L)) :
    toricBitFlipKraus L p c =
      ((Real.sqrt (toricBitFlipProb L p c) : ℝ) : ℂ) • pauliXString c := by rfl

/-- Product `E_{c₁}ᴴ * E_{c₂} = √(p(c₁) p(c₂)) X_{c₁ ∆ c₂}` for `0 ≤ p ≤ 1`. -/
theorem toricBitFlipKraus_conjTranspose_mul (L : ℕ) [NeZero L] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ : Finset (ToricEdge L)) :
    (toricBitFlipKraus L p c₁)ᴴ * toricBitFlipKraus L p c₂ =
      ((Real.sqrt (toricBitFlipProb L p c₁ * toricBitFlipProb L p c₂) : ℝ) : ℂ) •
        pauliXString (symmDiff c₁ c₂) := by
  rw [toricBitFlipKraus_def, toricBitFlipKraus_def, Matrix.conjTranspose_smul,
    conjTranspose_pauliXString, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pauliXString_mul_pauliXString, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (toricBitFlipProb_nonneg hp0 hp1 c₁)]

/-- Trace-preservation identity `∑ c, E_cᴴ * E_c = 1` for `0 ≤ p ≤ 1` (SI Eq. S70). -/
theorem sum_conjTranspose_mul_toricBitFlipKraus (L : ℕ) [NeZero L] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ c : Finset (ToricEdge L),
      (toricBitFlipKraus L p c)ᴴ * toricBitFlipKraus L p c) = 1 := by
  have hterm : ∀ c : Finset (ToricEdge L),
      (toricBitFlipKraus L p c)ᴴ * toricBitFlipKraus L p c =
        ((toricBitFlipProb L p c : ℝ) : ℂ) • (1 : Matrix (ToricConfig L) (ToricConfig L) ℂ) := by
    intro c
    rw [toricBitFlipKraus_conjTranspose_mul L hp0 hp1 c c, symmDiff_self, Finset.bot_eq_empty,
      pauliXString_empty, Real.sqrt_mul_self (toricBitFlipProb_nonneg hp0 hp1 c)]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, sum_toricBitFlipProb,
    Complex.ofReal_one, one_smul]

/-- Complete `QECSystem` instantiation of the imperfectly POVM-prepared 2D toric code on an
`L × L` torus (`2 ≤ L`) under single-qubit Pauli-`X` bit-flip noise (Main Text Eq. 12,
SI Eqs. S69–S71). -/
abbrev toricImperfectQEC (L : ℕ) (hL : 2 ≤ L) (β p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QECSystem where
  Q := ToricConfig L
  CodeIdx := Bool × Bool
  ErrIdx := Finset (ToricEdge L)
  fintypeQ := let _ : NeZero L := ⟨by omega⟩; inferInstance
  decQ := let _ : NeZero L := ⟨by omega⟩; inferInstance
  fintypeCode := inferInstance
  decCode := inferInstance
  nonemptyCode := inferInstance
  fintypeErr := let _ : NeZero L := ⟨by omega⟩; inferInstance
  decErr := inferInstance
  encodeIso := let _ : NeZero L := ⟨by omega⟩; toricEncodeIso L β
  isometry := let _ : NeZero L := ⟨by omega⟩; toricEncodeIso_isometry L hL β
  kraus := let _ : NeZero L := ⟨by omega⟩; toricBitFlipKraus L p
  trace_preserving := let _ : NeZero L := ⟨by omega⟩;
    sum_conjTranspose_mul_toricBitFlipKraus L hp0 hp1

/-- Code subspace dimension of `toricImperfectQEC` equals `4`. -/
@[simp]
theorem toricImperfectQEC_codeDim (L : ℕ) (hL : 2 ≤ L) (β p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (toricImperfectQEC L hL β p hp0 hp1).codeDim = 4 := by
  rw [QECSystem.codeDim_def]
  simp

private lemma ite_coboundary_symmDiff_eq_empty {L : ℕ} [NeZero L]
    (c₁ c₂ : Finset (ToricEdge L)) :
    (if coboundary (symmDiff c₁ c₂) = ∅ then (1 : ℝ) else 0) =
      if coboundary c₁ = coboundary c₂ then 1 else 0 := by
  by_cases h : coboundary c₁ = coboundary c₂
  · have h' : coboundary (symmDiff c₁ c₂) = ∅ :=
      (coboundary_symmDiff_eq_empty_iff c₁ c₂).mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : coboundary (symmDiff c₁ c₂) ≠ ∅ :=
      mt (coboundary_symmDiff_eq_empty_iff c₁ c₂).mp h
    simp only [h, h', ↓reduceIte]

/-- Exact matrix elements of `Λ + B` (`aqecTotalMatrix`) for `toricImperfectQEC`
(SI Eqs. S78–S79). -/
theorem toricImperfectQEC_aqecTotalMatrix_apply (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ : Finset (ToricEdge L)) (q₁ q₂ : Bool × Bool) :
    (toricImperfectQEC L hL β p hp0 hp1).aqecTotalMatrix (c₁, q₁) (c₂, q₂) =
      if q₁ = q₂ then
        (1 / 4 : ℂ) *
          ((Real.sqrt (toricBitFlipProb L p c₁ * toricBitFlipProb L p c₂) : ℝ) : ℂ) *
          (commSign (symmDiff c₁ c₂) q₂ : ℂ) *
          ((Real.cosh β ^ (coboundary (symmDiff c₁ c₂)).card)⁻¹ : ℂ) *
          (((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary c₁ = coboundary c₂ then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2)) : ℝ) : ℂ)
      else 0 := by
  rw [QECSystem.aqecTotalMatrix_apply, toricImperfectQEC_codeDim]
  have h4 : ((4 : ℕ) : ℂ)⁻¹ = (1 / 4 : ℂ) := by norm_num
  have hprod : (toricImperfectQEC L hL β p hp0 hp1).encodeIsoᴴ *
        ((toricImperfectQEC L hL β p hp0 hp1).kraus c₁)ᴴ *
        (toricImperfectQEC L hL β p hp0 hp1).kraus c₂ *
        (toricImperfectQEC L hL β p hp0 hp1).encodeIso =
      (toricEncodeIso L β)ᴴ * ((toricBitFlipKraus L p c₁)ᴴ * toricBitFlipKraus L p c₂) *
        toricEncodeIso L β := by
    have hmul : (toricEncodeIso L β)ᴴ * (toricBitFlipKraus L p c₁)ᴴ * toricBitFlipKraus L p c₂ *
          toricEncodeIso L β =
        (toricEncodeIso L β)ᴴ * ((toricBitFlipKraus L p c₁)ᴴ * toricBitFlipKraus L p c₂) *
          toricEncodeIso L β := by
      simp only [Matrix.mul_assoc]
    rw [← hmul]
  rw [h4, hprod, toricBitFlipKraus_conjTranspose_mul L hp0 hp1 c₁ c₂, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    toricEncodeIso_conjTranspose_mul_pauliXString_mul L hL β (symmDiff c₁ c₂) q₁ q₂,
    ite_coboundary_symmDiff_eq_empty c₁ c₂]
  by_cases hq : q₁ = q₂
  · subst hq; simp only [↓reduceIte]; ring
  · simp [hq]

/-- Compact form of `(toricImperfectQEC ...).aqecTotalMatrix` using `toricGroundOverlap`
(SI Eq. S78). -/
theorem toricImperfectQEC_aqecTotalMatrix_eq_overlap (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (β p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ : Finset (ToricEdge L))
    (q₁ q₂ : Bool × Bool) :
    (toricImperfectQEC L hL β p hp0 hp1).aqecTotalMatrix (c₁, q₁) (c₂, q₂) =
      if q₁ = q₂ then
        (((1 / 4 : ℝ) * Real.sqrt (toricBitFlipProb L p c₁ * toricBitFlipProb L p c₂) *
          commSign (symmDiff c₁ c₂) q₂ *
          toricGroundOverlap L β (symmDiff c₁ c₂) : ℝ) : ℂ)
      else 0 := by
  rw [toricImperfectQEC_aqecTotalMatrix_apply L hL β p hp0 hp1 c₁ c₂ q₁ q₂,
    toricGroundOverlap_def, ite_coboundary_symmDiff_eq_empty c₁ c₂]
  by_cases hq : q₁ = q₂
  · simp only [hq, ↓reduceIte]; push_cast; ring
  · simp [hq]

/-- Exact Knill–Laflamme scalar `λ_{c₁, c₂}` (`aqecLambdaScalar`) for `toricImperfectQEC`
(SI Eq. S80). -/
theorem toricImperfectQEC_aqecLambdaScalar (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ : Finset (ToricEdge L)) :
    (toricImperfectQEC L hL β p hp0 hp1).aqecLambdaScalar c₁ c₂ =
      if logicalClass c₁ = logicalClass c₂ then
        ((Real.sqrt (toricBitFlipProb L p c₁ * toricBitFlipProb L p c₂) *
          toricGroundOverlap L β (symmDiff c₁ c₂) : ℝ) : ℂ)
      else 0 := by
  have htr := congr_fun₂
    (toricImperfectQEC L hL β p hp0 hp1).partialTraceRight_aqecTotalMatrix c₁ c₂
  rw [Matrix.partialTraceRight_apply, Matrix.transpose_apply, QECSystem.envState_apply] at htr
  rw [← htr]
  simp only [toricImperfectQEC_aqecTotalMatrix_eq_overlap L hL β p hp0 hp1 c₁ c₂, ↓reduceIte,
    ← Complex.ofReal_sum]
  have hsum : (∑ q : Bool × Bool,
      (1 / 4 : ℝ) * Real.sqrt (toricBitFlipProb L p c₁ * toricBitFlipProb L p c₂) *
        commSign (symmDiff c₁ c₂) q * toricGroundOverlap L β (symmDiff c₁ c₂)) =
      (1 / 4 : ℝ) * Real.sqrt (toricBitFlipProb L p c₁ * toricBitFlipProb L p c₂) *
        toricGroundOverlap L β (symmDiff c₁ c₂) *
        ∑ q : Bool × Bool, commSign (symmDiff c₁ c₂) q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum, sum_commSign_symmDiff]
  by_cases hl : logicalClass c₁ = logicalClass c₂
  · simp only [hl, ↓reduceIte]; push_cast; ring
  · simp [hl]

/-- Exact matrix elements of `Λ` (`aqecLambdaMatrix`) for `toricImperfectQEC` (SI Eq. S80). -/
theorem toricImperfectQEC_aqecLambdaMatrix_apply (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ : Finset (ToricEdge L)) (q₁ q₂ : Bool × Bool) :
    (toricImperfectQEC L hL β p hp0 hp1).aqecLambdaMatrix (c₁, q₁) (c₂, q₂) =
      if logicalClass c₁ = logicalClass c₂ ∧ q₁ = q₂ then
        (1 / 4 : ℂ) *
          ((Real.sqrt (toricBitFlipProb L p c₁ * toricBitFlipProb L p c₂) : ℝ) : ℂ) *
          ((Real.cosh β ^ (coboundary (symmDiff c₁ c₂)).card)⁻¹ : ℂ) *
          (((1 + Real.tanh β ^ (L ^ 2) *
              (if coboundary c₁ = coboundary c₂ then 1 else 0)) /
            (1 + Real.tanh β ^ (L ^ 2)) : ℝ) : ℂ)
      else 0 := by
  rw [QECSystem.aqecLambdaMatrix_apply, toricImperfectQEC_codeDim,
    toricImperfectQEC_aqecLambdaScalar L hL β p hp0 hp1 c₁ c₂, toricGroundOverlap_def,
    ite_coboundary_symmDiff_eq_empty c₁ c₂]
  by_cases hq : q₁ = q₂ <;> by_cases hl : logicalClass c₁ = logicalClass c₂
  · simp only [hl, hq, and_self, ↓reduceIte]; push_cast; ring
  · simp [hl, hq]
  · simp [hl, hq]
  · simp [hl, hq]

/-- Exact matrix elements of the AQEC deviation matrix `B` (`aqecBMatrix`) for
`toricImperfectQEC`: vanishes when `logicalClass c₁ = logicalClass c₂` or `q₁ ≠ q₂`, and equals
`(Λ + B)_{(c₁, q₁), (c₂, q₂)}` when `logicalClass c₁ ≠ logicalClass c₂` and `q₁ = q₂`. -/
theorem toricImperfectQEC_aqecBMatrix_apply (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c₁ c₂ : Finset (ToricEdge L)) (q₁ q₂ : Bool × Bool) :
    (toricImperfectQEC L hL β p hp0 hp1).aqecBMatrix (c₁, q₁) (c₂, q₂) =
      if logicalClass c₁ ≠ logicalClass c₂ ∧ q₁ = q₂ then
        (((1 / 4 : ℝ) * Real.sqrt (toricBitFlipProb L p c₁ * toricBitFlipProb L p c₂) *
          commSign (symmDiff c₁ c₂) q₂ *
          toricGroundOverlap L β (symmDiff c₁ c₂) : ℝ) : ℂ)
      else 0 := by
  rw [QECSystem.aqecBMatrix_def, Matrix.sub_apply,
    toricImperfectQEC_aqecTotalMatrix_eq_overlap L hL β p hp0 hp1 c₁ c₂ q₁ q₂,
    QECSystem.aqecLambdaMatrix_apply, toricImperfectQEC_codeDim,
    toricImperfectQEC_aqecLambdaScalar L hL β p hp0 hp1 c₁ c₂]
  by_cases hq : q₁ = q₂
  · subst hq
    by_cases hl : logicalClass c₁ = logicalClass c₂
    · have hc0 : logicalClass (symmDiff c₁ c₂) = (false, false) :=
        (logicalClass_symmDiff_eq_false_iff c₁ c₂).mpr hl
      have hcs : commSign (symmDiff c₁ c₂) q₁ = 1 := by
        rw [commSign_eq_ite, hc0]; simp
      simp only [hl, ne_eq, not_true_eq_false, false_and, ↓reduceIte, hcs, mul_one]
      push_cast; ring
    · simp [hl]
  · simp [hq]

/-- Exact single-edge local-error AQEC matrix element
`B_{(∅, (false, false)), ({e}, (false, false))}` for `e ∈ logicalZLoop1 L`
(Main Text p. 4, line 465): nonzero for all `0 < p < 1` and finite `β`, and independent of code
distance `L` up to the `(1 - p)^{L²}` vacuum amplitude. -/
theorem toricImperfectQEC_aqecBMatrix_empty_singleton (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (β p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {e : ToricEdge L} (he : e ∈ logicalZLoop1 L) :
    (toricImperfectQEC L hL β p hp0 hp1).aqecBMatrix (∅, (false, false)) ({e}, (false, false)) =
      (((1 / 4 : ℝ) * (1 - p) ^ (L ^ 2) * Real.sqrt (p * (1 - p) ^ (2 * L ^ 2 - 1)) *
        (Real.cosh β ^ 2 * (1 + Real.tanh β ^ (L ^ 2)))⁻¹ : ℝ) : ℂ) := by
  have hl_ne :
      logicalClass (∅ : Finset (ToricEdge L)) ≠ logicalClass ({e} : Finset (ToricEdge L)) := by
    rw [logicalClass_empty, logicalClass_def]
    have hi : ({e} : Finset (ToricEdge L)) ∩ logicalZLoop1 L = {e} :=
      Finset.singleton_inter_of_mem he
    rw [hi, Finset.card_singleton]
    simp [odd_one]
  have hsd : symmDiff (∅ : Finset (ToricEdge L)) {e} = {e} := by simp
  rw [toricImperfectQEC_aqecBMatrix_apply L hL β p hp0 hp1 ∅ {e} (false, false) (false, false)]
  simp only [hl_ne, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hsd, commSign_false_false,
    mul_one]
  congr 1
  have hprob0 : toricBitFlipProb L p ∅ = ((1 - p) ^ (L ^ 2)) ^ 2 := by
    rw [toricBitFlipProb_def, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, ← pow_mul,
      mul_comm 2 (L ^ 2)]
  have hprob1 : toricBitFlipProb L p {e} = p * (1 - p) ^ (2 * L ^ 2 - 1) := by
    rw [toricBitFlipProb_def, Finset.card_singleton, pow_one]
  have hsqrt : Real.sqrt (toricBitFlipProb L p ∅ * toricBitFlipProb L p {e}) =
      (1 - p) ^ (L ^ 2) * Real.sqrt (p * (1 - p) ^ (2 * L ^ 2 - 1)) := by
    rw [hprob0, hprob1, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg (sub_nonneg.mpr hp1) _)]
  have hov : toricGroundOverlap L β {e} =
      (Real.cosh β ^ 2 * (1 + Real.tanh β ^ (L ^ 2)))⁻¹ := by
    rw [toricGroundOverlap_def, coboundary_singleton_card hL e]
    simp only [coboundary_singleton_ne_empty hL e, ↓reduceIte, mul_zero, add_zero, mul_inv,
      one_div]
  rw [hsqrt, hov]; ring

/-- Non-vanishing of `aqecBMatrix` and strictly positive `aqecRelativeEntropy` for every finite
`β : ℝ`, `2 ≤ L`, and `0 < p < 1`: imperfect POVM preparation violates exact Knill–Laflamme even
for single-qubit errors (Main Text p. 4, line 465). -/
theorem toricImperfectQEC_aqecRelativeEntropy_pos (L : ℕ) (hL : 2 ≤ L) (β p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (toricImperfectQEC L hL β p hp0.le hp1.le).aqecBMatrix
        (∅, (false, false)) ({(false, 0, 0)}, (false, false)) ≠ 0 ∧
      0 < (toricImperfectQEC L hL β p hp0.le hp1.le).aqecRelativeEntropy := by
  let _ : NeZero L := ⟨by omega⟩
  have he : ((false, 0, 0) : ToricEdge L) ∈ logicalZLoop1 L := by simp
  have hL1 : 1 ≤ L ^ 2 := by nlinarith
  have hB_eq := toricImperfectQEC_aqecBMatrix_empty_singleton L hL β p hp0.le hp1.le he
  have hB_ne : (toricImperfectQEC L hL β p hp0.le hp1.le).aqecBMatrix
      (∅, (false, false)) ({(false, 0, 0)}, (false, false)) ≠ 0 := by
    rw [hB_eq, Complex.ofReal_ne_zero]
    have h1 : 0 < (1 - p) ^ (L ^ 2) := pow_pos (sub_pos.mpr hp1) _
    have h2 : 0 < Real.sqrt (p * (1 - p) ^ (2 * L ^ 2 - 1)) :=
      Real.sqrt_pos.mpr (mul_pos hp0 (pow_pos (sub_pos.mpr hp1) _))
    have h3 : 0 < (Real.cosh β ^ 2 * (1 + Real.tanh β ^ (L ^ 2)))⁻¹ :=
      inv_pos.mpr (mul_pos (pow_pos (Real.cosh_pos β) 2) (one_add_tanh_pow_pos hL1 β))
    positivity
  refine ⟨hB_ne, ?_⟩
  have hmat_ne : (toricImperfectQEC L hL β p hp0.le hp1.le).aqecBMatrix ≠ 0 := fun h0 ↦
    hB_ne (by rw [h0, Matrix.zero_apply])
  have hent_ne : (toricImperfectQEC L hL β p hp0.le hp1.le).aqecRelativeEntropy ≠ 0 :=
    mt (toricImperfectQEC L hL β p hp0.le hp1.le).aqecRelativeEntropy_eq_zero_iff.mp hmat_ne
  exact lt_of_le_of_ne (toricImperfectQEC L hL β p hp0.le hp1.le).aqecRelativeEntropy_nonneg
    hent_ne.symm

end Papers.arxiv_2312_16991
