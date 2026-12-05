module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.PositiveHopfieldOverlaps

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hopfield Overlap Bridges: `q`-Stationarity and `(bin, sph)` Factorization

Under standard Lean axioms, this module formalizes the first two parts of Section 3.1.2
(`hopflrdt.tex:1448–1601`) of Stojnic (*Studying Hopfield models via fully lifted random duality
theory*, `arXiv:2312.00071v1`):

1. **`q`-stationarity equivalence (`eq:ovlpeq1`)**: `barPsiRdQDeriv_eq_ovlpPFormula_sub`,
   `barPsiRdQDeriv_eq_zero_iff_ovlpPFormula`, `hasDerivAt_barPsiRd_q_zero_iff_ovlpPFormula`, and
   `hasDerivWithinAt_barPsiRd_q_zero_iff_ovlpPFormula` (valid for both `s = 1` and `s = -1`).
2. **Exact `(bin, sph)` algebraic and measure-theoretic factorization**: `discreteD0Bin`,
   `discreteD0Sph`, `discreteCBin`, `discreteASph`, `discreteCSph`, `discreteZBin`,
   `discreteZSph`, `discreteGamma0Bin`, `discreteGamma0Sph`, `discreteGammaKBin`,
   `discreteGammaKSph`, `discreteOverlapXBin`, `discreteOverlapYSph`, `discreteZetaSeq_prod_mul`,
   `discretePhiOpIter_prod_mul`, `discreteOverlapX_eq_bin`, and `discreteOverlapY_eq_sph`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. `q`-stationarity equivalence (`eq:ovlpeq1`) -/

/-- Exact relation between `barPsiRdQDeriv` and `ovlpPFormula` (`eq:ovlpeq1`). -/
theorem barPsiRdQDeriv_eq_ovlpPFormula_sub {d : ℕ} (p q c : Fin (d + 2) → ℝ) (j : Fin d) :
    barPsiRdQDeriv p q c j =
      ((c j.castSucc.succ - c j.succ.succ) / 2) * (ovlpPFormula d q c j - p j.castSucc.succ) :=
  barPsiRdQDeriv_def p q c j

/-- `q`-derivative vanishing equivalence `barPsiRdQDeriv p q c j = 0 ↔ p_{j+1} = ovlpPFormula`
for nondegenerate weights `c_{j+1} ≠ c_{j+2}`. -/
theorem barPsiRdQDeriv_eq_zero_iff_ovlpPFormula {d : ℕ} {p q c : Fin (d + 2) → ℝ} (j : Fin d)
    (hc_ne : c j.castSucc.succ ≠ c j.succ.succ) :
    barPsiRdQDeriv p q c j = 0 ↔ p j.castSucc.succ = ovlpPFormula d q c j := by
  rw [barPsiRdQDeriv_eq_ovlpPFormula_sub, mul_eq_zero]
  have hpre : (c j.castSucc.succ - c j.succ.succ) / 2 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hc_ne) two_ne_zero
  simp only [hpre, false_or, sub_eq_zero]
  exact eq_comm

/-- Interior `q`-stationarity equivalence for `barPsiRd` (valid for all `γSq, s : ℝ`). -/
theorem hasDerivAt_barPsiRd_q_zero_iff_ovlpPFormula {d : ℕ} (α : ℝ)
    {p q c : Fin (d + 2) → ℝ} (h : HasSflRdtAdmissibleParams d p q c) (γSq s : ℝ) (j : Fin d)
    (hlo : q j.succ.succ < q j.castSucc.succ) (hhi : q j.castSucc.succ < q j.castSucc.castSucc)
    (hc_ne : c j.castSucc.succ ≠ c j.succ.succ) :
    HasDerivAt (fun t ↦ barPsiRd α d p (Function.update q j.castSucc.succ t) c γSq s)
        0 (q j.castSucc.succ) ↔
      p j.castSucc.succ = ovlpPFormula d q c j := by
  have hd := hasDerivAt_barPsiRd_q α h γSq s j hlo hhi
  rw [← barPsiRdQDeriv_eq_zero_iff_ovlpPFormula (p := p) j hc_ne]
  exact ⟨fun h0 ↦ hd.unique h0, fun hz ↦ hz ▸ hd⟩

/-- Interval `q`-stationarity equivalence for `barPsiRd` on `[q_{j+2}, q_j]` (valid for all
`γSq, s : ℝ`). -/
theorem hasDerivWithinAt_barPsiRd_q_zero_iff_ovlpPFormula {d : ℕ} (α : ℝ)
    {p q c : Fin (d + 2) → ℝ} (h : HasSflRdtAdmissibleParams d p q c) (γSq s : ℝ) (j : Fin d)
    (hlt : q j.succ.succ < q j.castSucc.castSucc) (hc_ne : c j.castSucc.succ ≠ c j.succ.succ) :
    HasDerivWithinAt (fun t ↦ barPsiRd α d p (Function.update q j.castSucc.succ t) c γSq s)
        0 (Icc (q j.succ.succ) (q j.castSucc.castSucc)) (q j.castSucc.succ) ↔
      p j.castSucc.succ = ovlpPFormula d q c j := by
  have hd := hasDerivWithinAt_barPsiRd_q α h γSq s j
  have hmem : q j.castSucc.succ ∈ Icc (q j.succ.succ) (q j.castSucc.castSucc) :=
    ⟨h.2.2.2.2.2.1 (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_succ j)),
      h.2.2.2.2.2.1 (Fin.castSucc_le_succ j.castSucc)⟩
  rw [← barPsiRdQDeriv_eq_zero_iff_ovlpPFormula (p := p) j hc_ne]
  exact ⟨fun h0 ↦ (uniqueDiffOn_Icc hlt _ hmem).eq_deriv _ hd h0, fun hz ↦ hz ▸ hd⟩

/-! ### 2. Exact `(bin, sph)` algebraic and cascade factorization -/

/-- Purely binary part of `discreteD0`. -/
@[expose] def discreteD0Bin {d n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (c : Fin (d + 1) → ℝ)
    (h : Fin (d + 1) → Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (∑ k : Fin (d + 1), c k * h k j) * x j

lemma discreteD0Bin_def {d n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (c : Fin (d + 1) → ℝ)
    (h : Fin (d + 1) → Fin n → ℝ) :
    discreteD0Bin x c h = ∑ j : Fin n, (∑ k : Fin (d + 1), c k * h k j) * x j := rfl

/-- Purely spherical part of `discreteD0`. -/
@[expose] def discreteD0Sph {d m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (b : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, y i * (∑ k : Fin (d + 1), b k * u k i)

lemma discreteD0Sph_def {d m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (b : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) :
    discreteD0Sph y b u = ∑ i : Fin m, y i * (∑ k : Fin (d + 1), b k * u k i) := rfl

/-- Purely binary Boltzmann factor `C_bin^{(i₁)} = exp(β D_0^{(bin)}(x^{(i₁)}))`. -/
@[expose] def discreteCBin {d n l₁ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (c : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β : ℝ) (i₁ : Fin l₁) : ℝ :=
  Real.exp (β * discreteD0Bin (x_set i₁) c h)

lemma discreteCBin_def {d n l₁ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (c : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β : ℝ) (i₁ : Fin l₁) :
    discreteCBin x_set c h β i₁ = Real.exp (β * discreteD0Bin (x_set i₁) c h) := rfl

/-- Purely spherical Boltzmann factor `A_sph^{(i₂)} = exp(β D_0^{(sph)}(y^{(i₂)}))`. -/
@[expose] def discreteASph {d m l₂ : ℕ} (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (β : ℝ) (i₂ : Fin l₂) : ℝ :=
  Real.exp (β * discreteD0Sph (y_set i₂) b u)

lemma discreteASph_def {d m l₂ : ℕ} (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (β : ℝ) (i₂ : Fin l₂) :
    discreteASph y_set b u β i₂ = Real.exp (β * discreteD0Sph (y_set i₂) b u) := rfl

/-- Purely spherical inner partition sum `C_sph = ∑_{i₂} A_sph^{(i₂)}`. -/
@[expose] def discreteCSph {d m l₂ : ℕ} (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (β : ℝ) : ℝ :=
  ∑ i₂ : Fin l₂, discreteASph y_set b u β i₂

lemma discreteCSph_def {d m l₂ : ℕ} (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (β : ℝ) :
    discreteCSph y_set b u β = ∑ i₂ : Fin l₂, discreteASph y_set b u β i₂ := rfl

/-- Purely binary signed partition function `Z_bin = ∑_{i₁} (C_bin^{(i₁)})^s`. -/
@[expose] def discreteZBin {d n l₁ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (c : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ) : ℝ :=
  ∑ i₁ : Fin l₁, (discreteCBin x_set c h β i₁) ^ s

lemma discreteZBin_def {d n l₁ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (c : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ) :
    discreteZBin x_set c h β s = ∑ i₁ : Fin l₁, (discreteCBin x_set c h β i₁) ^ s := rfl

/-- Purely spherical partition factor `Z_sph = C_sph ^ s`. -/
@[expose] def discreteZSph {d m l₂ : ℕ} (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (β s : ℝ) : ℝ :=
  (discreteCSph y_set b u β) ^ s

lemma discreteZSph_def {d m l₂ : ℕ} (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (β s : ℝ) :
    discreteZSph y_set b u β s = (discreteCSph y_set b u β) ^ s := rfl

/-- Purely binary base Gibbs weight `γ_0^{(bin)}(i₁) = (C_bin^{(i₁)})^s / Z_bin`. -/
@[expose] def discreteGamma0Bin {d n l₁ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (c : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ) (i₁ : Fin l₁) : ℝ :=
  (discreteCBin x_set c h β i₁) ^ s / discreteZBin x_set c h β s

lemma discreteGamma0Bin_def {d n l₁ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (c : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ) (i₁ : Fin l₁) :
    discreteGamma0Bin x_set c h β s i₁ =
      (discreteCBin x_set c h β i₁) ^ s / discreteZBin x_set c h β s := rfl

/-- Purely spherical base Gibbs weight `γ_0^{(sph)}(i₂) = A_sph^{(i₂)} / C_sph`. -/
@[expose] def discreteGamma0Sph {d m l₂ : ℕ} (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (β : ℝ) (i₂ : Fin l₂) : ℝ :=
  discreteASph y_set b u β i₂ / discreteCSph y_set b u β

lemma discreteGamma0Sph_def {d m l₂ : ℕ} (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (β : ℝ) (i₂ : Fin l₂) :
    discreteGamma0Sph y_set b u β i₂ =
      discreteASph y_set b u β i₂ / discreteCSph y_set b u β := rfl

/-- Purely binary two-replica `k₁`-level overlap weight `γ_{k₁+1}^{(bin)}(i₁, p₁)`. -/
@[expose] def discreteGammaKBin {k₁ r_out n l₁ : ℕ}
    (μ_in : Fin k₁ → Measure (Fin n → ℝ)) (μ_out : Fin r_out → Measure (Fin n → ℝ))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (c : Fin (k₁ + r_out + 1) → ℝ)
    (h_out : Fin n → ℝ) (β s : ℝ) (i₁ p₁ : Fin l₁) : ℝ :=
  let pack (v_out : Fin r_out → Fin n → ℝ) (v_in : Fin k₁ → Fin n → ℝ) :=
    Fin.snoc (α := fun _ ↦ Fin n → ℝ) (Fin.append v_in v_out) h_out
  let Z_full (v_out) (v_in) := discreteZBin x_set c (pack v_out v_in) β s
  discretePhiOpIter μ_out m_out (fun v_out ↦ discreteZetaSeq μ_in m_in (Z_full v_out))
    (fun v_out ↦
      discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦
        discreteGamma0Bin x_set c (pack v_out v_in) β s i₁) *
      discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦
        discreteGamma0Bin x_set c (pack v_out v_in) β s p₁))

lemma discreteGammaKBin_def {k₁ r_out n l₁ : ℕ}
    (μ_in : Fin k₁ → Measure (Fin n → ℝ)) (μ_out : Fin r_out → Measure (Fin n → ℝ))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (c : Fin (k₁ + r_out + 1) → ℝ)
    (h_out : Fin n → ℝ) (β s : ℝ) (i₁ p₁ : Fin l₁) :
    discreteGammaKBin μ_in μ_out m_in m_out x_set c h_out β s i₁ p₁ =
      let pack (v_out : Fin r_out → Fin n → ℝ) (v_in : Fin k₁ → Fin n → ℝ) :=
        Fin.snoc (α := fun _ ↦ Fin n → ℝ) (Fin.append v_in v_out) h_out
      let Z_full (v_out) (v_in) := discreteZBin x_set c (pack v_out v_in) β s
      discretePhiOpIter μ_out m_out (fun v_out ↦ discreteZetaSeq μ_in m_in (Z_full v_out))
        (fun v_out ↦
          discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦
            discreteGamma0Bin x_set c (pack v_out v_in) β s i₁) *
          discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦
            discreteGamma0Bin x_set c (pack v_out v_in) β s p₁)) := rfl

/-- Purely spherical two-replica `k₁`-level overlap weight `γ_{k₁+1}^{(sph)}(i₂, p₂)`. -/
@[expose] def discreteGammaKSph {k₁ r_out m l₂ : ℕ}
    (μ_in : Fin k₁ → Measure (Fin m → ℝ)) (μ_out : Fin r_out → Measure (Fin m → ℝ))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b : Fin (k₁ + r_out + 1) → ℝ)
    (u_out : Fin m → ℝ) (β s : ℝ) (i₂ p₂ : Fin l₂) : ℝ :=
  let pack (v_out : Fin r_out → Fin m → ℝ) (v_in : Fin k₁ → Fin m → ℝ) :=
    Fin.snoc (α := fun _ ↦ Fin m → ℝ) (Fin.append v_in v_out) u_out
  let Z_full (v_out) (v_in) := discreteZSph y_set b (pack v_out v_in) β s
  discretePhiOpIter μ_out m_out (fun v_out ↦ discreteZetaSeq μ_in m_in (Z_full v_out))
    (fun v_out ↦
      discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦
        discreteGamma0Sph y_set b (pack v_out v_in) β i₂) *
      discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦
        discreteGamma0Sph y_set b (pack v_out v_in) β p₂))

lemma discreteGammaKSph_def {k₁ r_out m l₂ : ℕ}
    (μ_in : Fin k₁ → Measure (Fin m → ℝ)) (μ_out : Fin r_out → Measure (Fin m → ℝ))
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b : Fin (k₁ + r_out + 1) → ℝ)
    (u_out : Fin m → ℝ) (β s : ℝ) (i₂ p₂ : Fin l₂) :
    discreteGammaKSph μ_in μ_out m_in m_out y_set b u_out β s i₂ p₂ =
      let pack (v_out : Fin r_out → Fin m → ℝ) (v_in : Fin k₁ → Fin m → ℝ) :=
        Fin.snoc (α := fun _ ↦ Fin m → ℝ) (Fin.append v_in v_out) u_out
      let Z_full (v_out) (v_in) := discreteZSph y_set b (pack v_out v_in) β s
      discretePhiOpIter μ_out m_out (fun v_out ↦ discreteZetaSeq μ_in m_in (Z_full v_out))
        (fun v_out ↦
          discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦
            discreteGamma0Sph y_set b (pack v_out v_in) β i₂) *
          discretePhiOpIter μ_in m_in (Z_full v_out) (fun v_in ↦
            discreteGamma0Sph y_set b (pack v_out v_in) β p₂)) := rfl

/-- Purely binary finite-system `x`-overlap `q̂_{k₁}^{(bin)}`. -/
@[expose] def discreteOverlapXBin {k₁ r_out n l₁ : ℕ}
    (μ_in : Fin k₁ → Measure (Fin n → ℝ)) (μ_out : Fin r_out → Measure (Fin n → ℝ))
    (μ_end : Measure (Fin n → ℝ)) (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (c : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ) : ℝ :=
  ∫ h_out, ∑ i₁ : Fin l₁, ∑ p₁ : Fin l₁,
    discreteGammaKBin μ_in μ_out m_in m_out x_set c h_out β s i₁ p₁ *
      (∑ j : Fin n, x_set i₁ j * x_set p₁ j) ∂μ_end

lemma discreteOverlapXBin_def {k₁ r_out n l₁ : ℕ}
    (μ_in : Fin k₁ → Measure (Fin n → ℝ)) (μ_out : Fin r_out → Measure (Fin n → ℝ))
    (μ_end : Measure (Fin n → ℝ)) (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (c : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ) :
    discreteOverlapXBin μ_in μ_out μ_end m_in m_out x_set c β s =
      ∫ h_out, ∑ i₁ : Fin l₁, ∑ p₁ : Fin l₁,
        discreteGammaKBin μ_in μ_out m_in m_out x_set c h_out β s i₁ p₁ *
          (∑ j : Fin n, x_set i₁ j * x_set p₁ j) ∂μ_end := rfl

/-- Purely spherical finite-system `y`-overlap `p̂_{k₁}^{(sph)}`. -/
@[expose] def discreteOverlapYSph {k₁ r_out m l₂ : ℕ}
    (μ_in : Fin k₁ → Measure (Fin m → ℝ)) (μ_out : Fin r_out → Measure (Fin m → ℝ))
    (μ_end : Measure (Fin m → ℝ)) (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ) : ℝ :=
  ∫ u_out, ∑ i₂ : Fin l₂, ∑ p₂ : Fin l₂,
    discreteGammaKSph μ_in μ_out m_in m_out y_set b u_out β s i₂ p₂ *
      (∑ i : Fin m, y_set i₂ i * y_set p₂ i) ∂μ_end

lemma discreteOverlapYSph_def {k₁ r_out m l₂ : ℕ}
    (μ_in : Fin k₁ → Measure (Fin m → ℝ)) (μ_out : Fin r_out → Measure (Fin m → ℝ))
    (μ_end : Measure (Fin m → ℝ)) (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ) :
    discreteOverlapYSph μ_in μ_out μ_end m_in m_out y_set b β s =
      ∫ u_out, ∑ i₂ : Fin l₂, ∑ p₂ : Fin l₂,
        discreteGammaKSph μ_in μ_out m_in m_out y_set b u_out β s i₂ p₂ *
          (∑ i : Fin m, y_set i₂ i * y_set p₂ i) ∂μ_end := rfl

lemma discreteCBin_pos {d n l₁ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (c : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β : ℝ) (i₁ : Fin l₁) :
    0 < discreteCBin x_set c h β i₁ := Real.exp_pos _

lemma discreteCSph_pos {d m l₂ : ℕ} (hl₂ : 0 < l₂)
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (β : ℝ) : 0 < discreteCSph y_set b u β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hl₂⟩, Finset.mem_univ _⟩

lemma discreteZBin_pos {d n l₁ : ℕ} (hl₁ : 0 < l₁)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (c : Fin (d + 1) → ℝ)
    (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ) : 0 < discreteZBin x_set c h β s :=
  Finset.sum_pos (fun i₁ _ ↦ Real.rpow_pos_of_pos (discreteCBin_pos x_set c h β i₁) s)
    ⟨⟨0, hl₁⟩, Finset.mem_univ _⟩

private lemma discreteZBin_nonneg {d n l₁ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (c : Fin (d + 1) → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ) :
    0 ≤ discreteZBin x_set c h β s :=
  Finset.sum_nonneg fun i₁ _ ↦ Real.rpow_nonneg (discreteCBin_pos x_set c h β i₁).le s

private lemma discreteZSph_nonneg {d m l₂ : ℕ} (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (β s : ℝ) :
    0 ≤ discreteZSph y_set b u β s :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) s

lemma discreteZSph_pos {d m l₂ : ℕ} (hl₂ : 0 < l₂)
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (β s : ℝ) : 0 < discreteZSph y_set b u β s :=
  Real.rpow_pos_of_pos (discreteCSph_pos hl₂ y_set b u β) s

lemma discreteD0_eq_add {d m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) :
    discreteD0 x y b c u h = discreteD0Sph y b u + discreteD0Bin x c h := rfl

lemma discreteA_eq_mul {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β : ℝ)
    (i₁ : Fin l₁) (i₂ : Fin l₂) :
    discreteA x_set y_set b c u h β i₁ i₂ =
      discreteCBin x_set c h β i₁ * discreteASph y_set b u β i₂ := by
  rw [discreteA_def, discreteD0_eq_add, mul_add, Real.exp_add, mul_comm]; rfl

lemma discreteC_eq_mul {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β : ℝ) (i₁ : Fin l₁) :
    discreteC x_set y_set b c u h β i₁ =
      discreteCBin x_set c h β i₁ * discreteCSph y_set b u β := by
  rw [discreteC_def, discreteCSph_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i₂ _ ↦ discreteA_eq_mul x_set y_set b c u h β i₁ i₂

lemma discreteZ_eq_mul {d m n l₁ l₂ : ℕ} (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n))
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b c : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ) (β s : ℝ) :
    discreteZ x_set y_set b c u h β s =
      discreteZBin x_set c h β s * discreteZSph y_set b u β s := by
  rw [discreteZ_def, discreteZBin_def, discreteZSph_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [discreteC_eq_mul, Real.mul_rpow (discreteCBin_pos x_set c h β i₁).le
    (by rw [discreteCSph_def]; exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)]

lemma discreteGamma0_eq_mul {d m n l₁ l₂ : ℕ} (hl₂ : 0 < l₂)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Fin m → ℝ) (h : Fin (d + 1) → Fin n → ℝ)
    (β s : ℝ) (i₁ : Fin l₁) (i₂ : Fin l₂) :
    discreteGamma0 x_set y_set b c u h β s i₁ i₂ =
      discreteGamma0Bin x_set c h β s i₁ * discreteGamma0Sph y_set b u β i₂ := by
  rw [discreteGamma0_def, discreteC_eq_mul, discreteA_eq_mul, discreteZ_eq_mul,
    Real.mul_rpow (discreteCBin_pos x_set c h β i₁).le (discreteCSph_pos hl₂ y_set b u β).le,
    ← discreteZSph_def, mul_div_mul_right _ _ (discreteZSph_pos hl₂ y_set b u β s).ne',
    mul_div_mul_left _ _ (discreteCBin_pos x_set c h β i₁).ne']
  rfl

lemma discreteZetaSeq_nonneg {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) (m_seq : Fin (k + 1) → ℝ) {Z : (Fin k → Ω) → ℝ},
      (∀ w, 0 ≤ Z w) → 0 ≤ discreteZetaSeq μ m_seq Z
  | 0, _, _, _, hZ => by rw [discreteZetaSeq_zero]; exact hZ _
  | _ + 1, _, _, _, hZ => by
      rw [discreteZetaSeq_succ]
      exact integral_nonneg fun v ↦ Real.rpow_nonneg
        (discreteZetaSeq_nonneg _ _ fun w ↦ hZ (Fin.snoc w v)) _

private lemma snoc_proj_fst {k : ℕ} {Ω₁ Ω₂ : Type*} (w : Fin k → Ω₁ × Ω₂) (v : Ω₁ × Ω₂) :
    (fun i : Fin (k + 1) ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).1) =
      Fin.snoc (α := fun _ ↦ Ω₁) (fun i ↦ (w i).1) v.1 := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

private lemma snoc_proj_snd {k : ℕ} {Ω₁ Ω₂ : Type*} (w : Fin k → Ω₁ × Ω₂) (v : Ω₁ × Ω₂) :
    (fun i : Fin (k + 1) ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).2) =
      Fin.snoc (α := fun _ ↦ Ω₂) (fun i ↦ (w i).2) v.2 := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Multiplicative factorization of `discreteZetaSeq` across product measures. -/
theorem discreteZetaSeq_prod_mul {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] :
    ∀ {k : ℕ} (μ₁ : Fin k → Measure Ω₁) (μ₂ : Fin k → Measure Ω₂)
      [∀ i, SFinite (μ₁ i)] [∀ i, SFinite (μ₂ i)] (m_seq : Fin (k + 1) → ℝ)
      {Z₁ : (Fin k → Ω₁) → ℝ} {Z₂ : (Fin k → Ω₂) → ℝ},
      (∀ w₁, 0 ≤ Z₁ w₁) → (∀ w₂, 0 ≤ Z₂ w₂) →
      discreteZetaSeq (fun i ↦ (μ₁ i).prod (μ₂ i)) m_seq
          (fun w ↦ Z₁ (fun i ↦ (w i).1) * Z₂ (fun i ↦ (w i).2)) =
        discreteZetaSeq μ₁ m_seq Z₁ * discreteZetaSeq μ₂ m_seq Z₂
  | 0, _, _, _, _, _, _, _, _, _ => by
      simp only [discreteZetaSeq_zero]
      congr 1 <;> exact congrArg _ (Subsingleton.elim _ _)
  | k + 1, μ₁, μ₂, _, _, m_seq, Z₁, Z₂, hZ₁, hZ₂ => by
      rw [discreteZetaSeq_succ, discreteZetaSeq_succ, discreteZetaSeq_succ]
      let μ₁' (i : Fin k) := μ₁ i.castSucc; let μ₂' (i : Fin k) := μ₂ i.castSucc
      let m' (i : Fin (k + 1)) := m_seq i.castSucc
      let e := m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc
      have hpt (v : Ω₁ × Ω₂) :
          (discreteZetaSeq (fun i : Fin k ↦ (μ₁' i).prod (μ₂' i)) m' (fun w ↦
            Z₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).1) *
            Z₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).2))) ^ e =
          (discreteZetaSeq μ₁' m' fun w₁ ↦ Z₁ (Fin.snoc w₁ v.1)) ^ e *
            (discreteZetaSeq μ₂' m' fun w₂ ↦ Z₂ (Fin.snoc w₂ v.2)) ^ e := by
        have heq : (fun w : Fin k → Ω₁ × Ω₂ ↦
            Z₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).1) *
            Z₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).2)) = fun w ↦
            (fun w₁ ↦ Z₁ (Fin.snoc w₁ v.1)) (fun i ↦ (w i).1) *
            (fun w₂ ↦ Z₂ (Fin.snoc w₂ v.2)) (fun i ↦ (w i).2) :=
          funext fun w ↦ by rw [snoc_proj_fst, snoc_proj_snd]
        have hsub := discreteZetaSeq_prod_mul μ₁' μ₂' m'
          (Z₁ := fun w₁ ↦ Z₁ (Fin.snoc w₁ v.1)) (Z₂ := fun w₂ ↦ Z₂ (Fin.snoc w₂ v.2))
          (fun _ ↦ hZ₁ _) (fun _ ↦ hZ₂ _)
        rw [heq, hsub]
        exact Real.mul_rpow (discreteZetaSeq_nonneg _ _ fun _ ↦ hZ₁ _)
          (discreteZetaSeq_nonneg _ _ fun _ ↦ hZ₂ _)
      exact (integral_congr_ae (ae_of_all _ hpt)).trans
        (MeasureTheory.integral_prod_mul (μ := μ₁ (Fin.last k)) (ν := μ₂ (Fin.last k))
          (fun v₁ ↦ (discreteZetaSeq μ₁' m' fun w₁ ↦ Z₁ (Fin.snoc w₁ v₁)) ^ e)
          (fun v₂ ↦ (discreteZetaSeq μ₂' m' fun w₂ ↦ Z₂ (Fin.snoc w₂ v₂)) ^ e))

/-- Multiplicative factorization of `discretePhiOpIter` across product measures. -/
theorem discretePhiOpIter_prod_mul {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] :
    ∀ {k : ℕ} (μ₁ : Fin k → Measure Ω₁) (μ₂ : Fin k → Measure Ω₂)
      [∀ i, SFinite (μ₁ i)] [∀ i, SFinite (μ₂ i)] (m_seq : Fin (k + 1) → ℝ)
      {Z₁ : (Fin k → Ω₁) → ℝ} {Z₂ : (Fin k → Ω₂) → ℝ}
      (F₁ : (Fin k → Ω₁) → ℝ) (F₂ : (Fin k → Ω₂) → ℝ),
      (∀ w₁, 0 ≤ Z₁ w₁) → (∀ w₂, 0 ≤ Z₂ w₂) →
      discretePhiOpIter (fun i ↦ (μ₁ i).prod (μ₂ i)) m_seq
          (fun w ↦ Z₁ (fun i ↦ (w i).1) * Z₂ (fun i ↦ (w i).2))
          (fun w ↦ F₁ (fun i ↦ (w i).1) * F₂ (fun i ↦ (w i).2)) =
        discretePhiOpIter μ₁ m_seq Z₁ F₁ * discretePhiOpIter μ₂ m_seq Z₂ F₂
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [discretePhiOpIter_zero]
      congr 1 <;> exact congrArg _ (Subsingleton.elim _ _)
  | k + 1, μ₁, μ₂, _, _, m_seq, Z₁, Z₂, F₁, F₂, hZ₁, hZ₂ => by
      rw [discretePhiOpIter_succ, discretePhiOpIter_succ, discretePhiOpIter_succ,
        discretePhiOp_def, discretePhiOp_def, discretePhiOp_def]
      let μ₁' (i : Fin k) := μ₁ i.castSucc; let μ₂' (i : Fin k) := μ₂ i.castSucc
      let m' (i : Fin (k + 1)) := m_seq i.castSucc
      let e := m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc
      have hden := discreteZetaSeq_prod_mul μ₁ μ₂ m_seq hZ₁ hZ₂
      have hpt (v : Ω₁ × Ω₂) :
          ((discreteZetaSeq (fun i : Fin k ↦ (μ₁' i).prod (μ₂' i)) m' (fun w ↦
              Z₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).1) *
              Z₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).2))) ^ e /
            discreteZetaSeq (fun i ↦ (μ₁ i).prod (μ₂ i)) m_seq
              (fun w ↦ Z₁ (fun i ↦ (w i).1) * Z₂ (fun i ↦ (w i).2))) *
            discretePhiOpIter (fun i : Fin k ↦ (μ₁' i).prod (μ₂' i)) m'
              (fun w ↦ Z₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).1) *
                Z₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).2))
              (fun w ↦ F₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).1) *
                F₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).2)) =
          (((discreteZetaSeq μ₁' m' fun w₁ ↦ Z₁ (Fin.snoc w₁ v.1)) ^ e /
              discreteZetaSeq μ₁ m_seq Z₁) *
            discretePhiOpIter μ₁' m' (fun w₁ ↦ Z₁ (Fin.snoc w₁ v.1))
              (fun w₁ ↦ F₁ (Fin.snoc w₁ v.1))) *
          (((discreteZetaSeq μ₂' m' fun w₂ ↦ Z₂ (Fin.snoc w₂ v.2)) ^ e /
              discreteZetaSeq μ₂ m_seq Z₂) *
            discretePhiOpIter μ₂' m' (fun w₂ ↦ Z₂ (Fin.snoc w₂ v.2))
              (fun w₂ ↦ F₂ (Fin.snoc w₂ v.2))) := by
        have hZe : (fun w : Fin k → Ω₁ × Ω₂ ↦
            Z₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).1) *
            Z₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).2)) = fun w ↦
            (fun w₁ ↦ Z₁ (Fin.snoc w₁ v.1)) (fun i ↦ (w i).1) *
            (fun w₂ ↦ Z₂ (Fin.snoc w₂ v.2)) (fun i ↦ (w i).2) :=
          funext fun w ↦ by rw [snoc_proj_fst, snoc_proj_snd]
        have hFe : (fun w : Fin k → Ω₁ × Ω₂ ↦
            F₁ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).1) *
            F₂ (fun i ↦ (Fin.snoc (α := fun _ ↦ Ω₁ × Ω₂) w v i).2)) = fun w ↦
            (fun w₁ ↦ F₁ (Fin.snoc w₁ v.1)) (fun i ↦ (w i).1) *
            (fun w₂ ↦ F₂ (Fin.snoc w₂ v.2)) (fun i ↦ (w i).2) :=
          funext fun w ↦ by rw [snoc_proj_fst, snoc_proj_snd]
        have hZsub := discreteZetaSeq_prod_mul μ₁' μ₂' m'
          (Z₁ := fun w₁ ↦ Z₁ (Fin.snoc w₁ v.1)) (Z₂ := fun w₂ ↦ Z₂ (Fin.snoc w₂ v.2))
          (fun _ ↦ hZ₁ _) (fun _ ↦ hZ₂ _)
        have hPsub := discretePhiOpIter_prod_mul μ₁' μ₂' m'
          (Z₁ := fun w₁ ↦ Z₁ (Fin.snoc w₁ v.1)) (Z₂ := fun w₂ ↦ Z₂ (Fin.snoc w₂ v.2))
          (fun w₁ ↦ F₁ (Fin.snoc w₁ v.1)) (fun w₂ ↦ F₂ (Fin.snoc w₂ v.2))
          (fun _ ↦ hZ₁ _) (fun _ ↦ hZ₂ _)
        rw [hZe, hFe, hZsub, hPsub, hden, Real.mul_rpow (discreteZetaSeq_nonneg _ _ fun _ ↦ hZ₁ _)
          (discreteZetaSeq_nonneg _ _ fun _ ↦ hZ₂ _)]
        simp only [div_eq_mul_inv, mul_inv]; ring
      exact (integral_congr_ae (ae_of_all _ hpt)).trans
        (MeasureTheory.integral_prod_mul (μ := μ₁ (Fin.last k)) (ν := μ₂ (Fin.last k))
          (fun v₁ ↦ ((discreteZetaSeq μ₁' m' fun w₁ ↦ Z₁ (Fin.snoc w₁ v₁)) ^ e /
            discreteZetaSeq μ₁ m_seq Z₁) *
            discretePhiOpIter μ₁' m' (fun w₁ ↦ Z₁ (Fin.snoc w₁ v₁))
              (fun w₁ ↦ F₁ (Fin.snoc w₁ v₁)))
          (fun v₂ ↦ ((discreteZetaSeq μ₂' m' fun w₂ ↦ Z₂ (Fin.snoc w₂ v₂)) ^ e /
            discreteZetaSeq μ₂ m_seq Z₂) *
            discretePhiOpIter μ₂' m' (fun w₂ ↦ Z₂ (Fin.snoc w₂ v₂))
              (fun w₂ ↦ F₂ (Fin.snoc w₂ v₂))))

private lemma pack_proj_fst {k₁ r_out : ℕ} {α β : Type*}
    (v_out : Fin r_out → α × β) (v_in : Fin k₁ → α × β) (u_out : α × β) :
    (fun k ↦ (Fin.snoc (α := fun _ ↦ α × β) (Fin.append v_in v_out) u_out k).1) =
      Fin.snoc (α := fun _ ↦ α)
        (Fin.append (fun i ↦ (v_in i).1) (fun i ↦ (v_out i).1)) u_out.1 := by
  ext k; refine Fin.lastCases (by simp) (fun i ↦ ?_) k
  simp only [Fin.snoc_castSucc]; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

private lemma pack_proj_snd {k₁ r_out : ℕ} {α β : Type*}
    (v_out : Fin r_out → α × β) (v_in : Fin k₁ → α × β) (u_out : α × β) :
    (fun k ↦ (Fin.snoc (α := fun _ ↦ α × β) (Fin.append v_in v_out) u_out k).2) =
      Fin.snoc (α := fun _ ↦ β)
        (Fin.append (fun i ↦ (v_in i).2) (fun i ↦ (v_out i).2)) u_out.2 := by
  ext k; refine Fin.lastCases (by simp) (fun i ↦ ?_) k
  simp only [Fin.snoc_castSucc]; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

private lemma discreteGammaK_prod_mul {k₁ r_out m n l₁ l₂ : ℕ} (hl₂ : 0 < l₂)
    (μ_in_sph : Fin k₁ → Measure (Fin m → ℝ)) (μ_in_bin : Fin k₁ → Measure (Fin n → ℝ))
    (μ_out_sph : Fin r_out → Measure (Fin m → ℝ)) (μ_out_bin : Fin r_out → Measure (Fin n → ℝ))
    [∀ i, SFinite (μ_in_sph i)] [∀ i, SFinite (μ_in_bin i)]
    [∀ i, SFinite (μ_out_sph i)] [∀ i, SFinite (μ_out_bin i)]
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (k₁ + r_out + 1) → ℝ) (u_out : (Fin m → ℝ) × (Fin n → ℝ)) (β s : ℝ)
    (i₁ : Fin l₁) (i₂ : Fin l₂) (p₁ : Fin l₁) (p₂ : Fin l₂) :
    discreteGammaK (fun i ↦ (μ_in_sph i).prod (μ_in_bin i))
        (fun i ↦ (μ_out_sph i).prod (μ_out_bin i))
        m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂ =
      discreteGammaKSph μ_in_sph μ_out_sph m_in m_out y_set b u_out.1 β s i₂ p₂ *
        discreteGammaKBin μ_in_bin μ_out_bin m_in m_out x_set c u_out.2 β s i₁ p₁ := by
  let Z₁ w_out w_in := discreteZSph y_set b (Fin.snoc (Fin.append w_in w_out) u_out.1) β s
  let Z₂ w_out w_in := discreteZBin x_set c (Fin.snoc (Fin.append w_in w_out) u_out.2) β s
  let G₁ j₂ w_out w_in := discreteGamma0Sph y_set b (Fin.snoc (Fin.append w_in w_out) u_out.1) β j₂
  let G₂ j₁ w_out w_in :=
    discreteGamma0Bin x_set c (Fin.snoc (Fin.append w_in w_out) u_out.2) β s j₁
  let mkAll (v_out : Fin r_out → (Fin m → ℝ) × (Fin n → ℝ))
      (v_in : Fin k₁ → (Fin m → ℝ) × (Fin n → ℝ)) :=
    Fin.snoc (α := fun _ ↦ (Fin m → ℝ) × (Fin n → ℝ)) (Fin.append v_in v_out) u_out
  have hZ v_out : (fun v_in ↦ discreteZ x_set y_set b c (fun k ↦ (mkAll v_out v_in k).1)
      (fun k ↦ (mkAll v_out v_in k).2) β s) =
      fun v_in ↦ Z₁ (fun i ↦ (v_out i).1) (fun i ↦ (v_in i).1) *
        Z₂ (fun i ↦ (v_out i).2) (fun i ↦ (v_in i).2) := funext fun v_in ↦ by
    dsimp only [Z₁, Z₂, mkAll]; rw [pack_proj_fst, pack_proj_snd, discreteZ_eq_mul, mul_comm]
  have hG j₁ j₂ v_out :
      (fun v_in ↦ discreteGamma0 x_set y_set b c (fun k ↦ (mkAll v_out v_in k).1)
        (fun k ↦ (mkAll v_out v_in k).2) β s j₁ j₂) =
      fun v_in ↦ G₁ j₂ (fun i ↦ (v_out i).1) (fun i ↦ (v_in i).1) *
        G₂ j₁ (fun i ↦ (v_out i).2) (fun i ↦ (v_in i).2) := funext fun v_in ↦ by
    dsimp only [G₁, G₂, mkAll]
    rw [pack_proj_fst, pack_proj_snd, discreteGamma0_eq_mul hl₂, mul_comm]
  let F₁ (w_out : Fin r_out → Fin m → ℝ) :=
    discretePhiOpIter μ_in_sph m_in (Z₁ w_out) (G₁ i₂ w_out) *
    discretePhiOpIter μ_in_sph m_in (Z₁ w_out) (G₁ p₂ w_out)
  let F₂ (w_out : Fin r_out → Fin n → ℝ) :=
    discretePhiOpIter μ_in_bin m_in (Z₂ w_out) (G₂ i₁ w_out) *
    discretePhiOpIter μ_in_bin m_in (Z₂ w_out) (G₂ p₁ w_out)
  have hZ_mid : (fun v_out ↦ discreteZetaSeq (fun i ↦ (μ_in_sph i).prod (μ_in_bin i)) m_in
      (fun v_in ↦ discreteZ x_set y_set b c (fun k ↦ (mkAll v_out v_in k).1)
        (fun k ↦ (mkAll v_out v_in k).2) β s)) =
      fun v_out ↦ discreteZetaSeq μ_in_sph m_in (Z₁ fun i ↦ (v_out i).1) *
        discreteZetaSeq μ_in_bin m_in (Z₂ fun i ↦ (v_out i).2) := funext fun v_out ↦ by
    rw [hZ v_out]
    exact discreteZetaSeq_prod_mul μ_in_sph μ_in_bin m_in
      (Z₁ := Z₁ fun i ↦ (v_out i).1) (Z₂ := Z₂ fun i ↦ (v_out i).2)
      (fun _ ↦ discreteZSph_nonneg _ _ _ _ _) (fun _ ↦ discreteZBin_nonneg _ _ _ _ _)
  have hF_mid : (fun v_out ↦
      discretePhiOpIter (fun i ↦ (μ_in_sph i).prod (μ_in_bin i)) m_in
        (fun v_in ↦ discreteZ x_set y_set b c (fun k ↦ (mkAll v_out v_in k).1)
          (fun k ↦ (mkAll v_out v_in k).2) β s)
        (fun v_in ↦ discreteGamma0 x_set y_set b c (fun k ↦ (mkAll v_out v_in k).1)
          (fun k ↦ (mkAll v_out v_in k).2) β s i₁ i₂) *
      discretePhiOpIter (fun i ↦ (μ_in_sph i).prod (μ_in_bin i)) m_in
        (fun v_in ↦ discreteZ x_set y_set b c (fun k ↦ (mkAll v_out v_in k).1)
          (fun k ↦ (mkAll v_out v_in k).2) β s)
        (fun v_in ↦ discreteGamma0 x_set y_set b c (fun k ↦ (mkAll v_out v_in k).1)
          (fun k ↦ (mkAll v_out v_in k).2) β s p₁ p₂)) =
      fun v_out ↦ F₁ (fun i ↦ (v_out i).1) * F₂ (fun i ↦ (v_out i).2) := funext fun v_out ↦ by
    have hp1 := discretePhiOpIter_prod_mul μ_in_sph μ_in_bin m_in
      (Z₁ := Z₁ fun i ↦ (v_out i).1) (Z₂ := Z₂ fun i ↦ (v_out i).2)
      (G₁ i₂ fun i ↦ (v_out i).1) (G₂ i₁ fun i ↦ (v_out i).2)
      (fun _ ↦ discreteZSph_nonneg _ _ _ _ _) (fun _ ↦ discreteZBin_nonneg _ _ _ _ _)
    have hp2 := discretePhiOpIter_prod_mul μ_in_sph μ_in_bin m_in
      (Z₁ := Z₁ fun i ↦ (v_out i).1) (Z₂ := Z₂ fun i ↦ (v_out i).2)
      (G₁ p₂ fun i ↦ (v_out i).1) (G₂ p₁ fun i ↦ (v_out i).2)
      (fun _ ↦ discreteZSph_nonneg _ _ _ _ _) (fun _ ↦ discreteZBin_nonneg _ _ _ _ _)
    rw [hZ v_out, hG i₁ i₂ v_out, hG p₁ p₂ v_out, hp1, hp2]
    dsimp only [F₁, F₂]; ring
  have houter := discretePhiOpIter_prod_mul μ_out_sph μ_out_bin m_out
    (Z₁ := fun w_out ↦ discreteZetaSeq μ_in_sph m_in (Z₁ w_out))
    (Z₂ := fun w_out ↦ discreteZetaSeq μ_in_bin m_in (Z₂ w_out)) F₁ F₂
    (fun _ ↦ discreteZetaSeq_nonneg _ _ fun _ ↦ discreteZSph_nonneg _ _ _ _ _)
    (fun _ ↦ discreteZetaSeq_nonneg _ _ fun _ ↦ discreteZBin_nonneg _ _ _ _ _)
  rw [discreteGammaK_def, discreteGammaKSph_def, discreteGammaKBin_def]
  dsimp only
  rw [hZ_mid, hF_mid]; exact houter

lemma measurable_snoc_pair {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] :
    Measurable (fun p : Ω × (Fin k → Ω) ↦ Fin.snoc (α := fun _ ↦ Ω) p.2 p.1) :=
  measurable_pi_iff.mpr fun i ↦ Fin.lastCases (by simp [measurable_fst])
    (fun j ↦ by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_snd) i

lemma measurable_snoc_const {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (v : Ω) :
    Measurable (fun w : Fin k → Ω ↦ Fin.snoc (α := fun _ ↦ Ω) w v) :=
  measurable_snoc_pair.comp (measurable_const.prodMk measurable_id)

lemma measurable_discreteZetaSeq_param.{u} {α Ω : Type u} [MeasurableSpace α]
    [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) [∀ i, SFinite (μ i)] (m_seq : Fin (k + 1) → ℝ)
      {Z : α → (Fin k → Ω) → ℝ}, Measurable (fun p : α × (Fin k → Ω) ↦ Z p.1 p.2) →
      Measurable (fun a : α ↦ discreteZetaSeq μ m_seq (Z a))
  | 0, _, _, _, _, hZ => by
      simp_rw [discreteZetaSeq_zero]; exact hZ.comp (measurable_id.prodMk measurable_const)
  | k + 1, μ, _, m_seq, Z, hZ => by
      simp_rw [discreteZetaSeq_succ]
      have hZ' : Measurable (fun p : (α × Ω) × (Fin k → Ω) ↦
          Z p.1.1 (Fin.snoc (α := fun _ ↦ Ω) p.2 p.1.2)) :=
        hZ.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snoc_pair.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      exact ((measurable_discreteZetaSeq_param (fun i ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
        (Z := fun (p : α × Ω) (w : Fin k → Ω) ↦ Z p.1 (Fin.snoc (α := fun _ ↦ Ω) w p.2))
        hZ').pow_const _).stronglyMeasurable.integral_prod_right.measurable

lemma measurable_discretePhiOpIter_param.{u} {α Ω : Type u} [MeasurableSpace α]
    [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) [∀ i, SFinite (μ i)] (m_seq : Fin (k + 1) → ℝ)
      {Z F : α → (Fin k → Ω) → ℝ},
      Measurable (fun p : α × (Fin k → Ω) ↦ Z p.1 p.2) →
      Measurable (fun p : α × (Fin k → Ω) ↦ F p.1 p.2) →
      Measurable (fun a : α ↦ discretePhiOpIter μ m_seq (Z a) (F a))
  | 0, _, _, _, _, _, _, hF => by
      simp_rw [discretePhiOpIter_zero]; exact hF.comp (measurable_id.prodMk measurable_const)
  | k + 1, μ, _, m_seq, Z, F, hZ, hF => by
      simp_rw [discretePhiOpIter_succ, discretePhiOp_def]
      have hsn : Measurable (fun p : (α × Ω) × (Fin k → Ω) ↦
          (p.1.1, Fin.snoc (α := fun _ ↦ Ω) p.2 p.1.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_snoc_pair.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hZi := measurable_discreteZetaSeq_param (fun i ↦ μ i.castSucc)
        (fun i ↦ m_seq i.castSucc) (Z := fun (p : α × Ω) w ↦ Z p.1 (Fin.snoc w p.2))
        (hZ.comp hsn)
      have hFi := measurable_discretePhiOpIter_param (fun i ↦ μ i.castSucc)
        (fun i ↦ m_seq i.castSucc) (Z := fun (p : α × Ω) w ↦ Z p.1 (Fin.snoc w p.2))
        (F := fun (p : α × Ω) w ↦ F p.1 (Fin.snoc w p.2)) (hZ.comp hsn) (hF.comp hsn)
      exact (((hZi.pow_const _).div
        ((measurable_discreteZetaSeq_param μ m_seq hZ).comp measurable_fst)).mul
        hFi).stronglyMeasurable.integral_prod_right.measurable

private lemma discretePhiOpIter_one {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (m_seq : Fin (k + 1) → ℝ) {Z : (Fin k → Ω) → ℝ},
      (∀ w, 0 < Z w) → DiscreteZetaIntegrable μ m_seq Z →
      discretePhiOpIter μ m_seq Z (fun _ ↦ 1) = 1
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, μ, _, m_seq, Z, hZ, hint => by
      rw [discretePhiOpIter_succ]
      simp_rw [discretePhiOpIter_one (fun i ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
        (fun _ ↦ hZ _) (hint.1 _)]
      exact discretePhiOp_one μ m_seq Z (discreteZetaSeq_pos μ m_seq hZ hint).ne'

/-- Recursive integrability predicate for the finite-system nested Parisi expectation
`discretePhiOpIter μ m_seq Z F`. -/
@[expose] def DiscretePhiIntegrable {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ}, (Fin k → Measure Ω) → (Fin (k + 1) → ℝ) →
      ((Fin k → Ω) → ℝ) → ((Fin k → Ω) → ℝ) → Prop
  | 0, _, _, _, _ => True
  | k + 1, μ, m_seq, Z, F =>
      (∀ v, DiscretePhiIntegrable (fun i ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
        (fun w ↦ Z (Fin.snoc w v)) (fun w ↦ F (Fin.snoc w v))) ∧
      Integrable (fun v : Ω ↦
        ((discreteZetaSeq (fun i ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
            (fun w ↦ Z (Fin.snoc w v))) ^
          (m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc) /
          discreteZetaSeq μ m_seq Z) *
          discretePhiOpIter (fun i ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
            (fun w ↦ Z (Fin.snoc w v)) (fun w ↦ F (Fin.snoc w v))) (μ (Fin.last k))

lemma discretePhiOpIter_sum {ι Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) (m_seq : Fin (k + 1) → ℝ)
      {Z : (Fin k → Ω) → ℝ} (s : Finset ι) (F : ι → (Fin k → Ω) → ℝ),
      (∀ i ∈ s, DiscretePhiIntegrable μ m_seq Z (F i)) →
      discretePhiOpIter μ m_seq Z (fun w ↦ ∑ i ∈ s, F i w) =
        ∑ i ∈ s, discretePhiOpIter μ m_seq Z (F i)
  | 0, _, _, _, _, _, _ => by simp_rw [discretePhiOpIter_zero]
  | k + 1, μ, m_seq, Z, s, F, hF => by
      rw [discretePhiOpIter_succ, discretePhiOp_def]
      simp_rw [discretePhiOpIter_succ, discretePhiOp_def]
      have hinner (v : Ω) := discretePhiOpIter_sum (fun i ↦ μ i.castSucc)
        (fun i ↦ m_seq i.castSucc) s (fun i w ↦ F i (Fin.snoc w v)) (Z := fun w ↦ Z (Fin.snoc w v))
        fun i hi ↦ (hF i hi).1 v
      exact (integral_congr_ae (ae_of_all _ fun v ↦ by rw [hinner v, Finset.mul_sum])).trans
        (integral_finsetSum s fun i hi ↦ (hF i hi).2)

lemma discretePhiIntegrable_of_bd {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (m_seq : Fin (k + 1) → ℝ) {Z F : (Fin k → Ω) → ℝ} {C : ℝ},
      0 ≤ C → Measurable Z → Measurable F → (∀ w, 0 < Z w) →
      DiscreteZetaIntegrable μ m_seq Z → (∀ w, |F w| ≤ C) →
      DiscretePhiIntegrable μ m_seq Z F ∧ |discretePhiOpIter μ m_seq Z F| ≤ C
  | 0, _, _, _, _, _, _, _, _, _, _, _, hbd => ⟨trivial, hbd _⟩
  | k + 1, μ, _, m_seq, Z, F, C, hC, hZm, hFm, hZp, hint, hbd => by
      let μ' (i : Fin k) := μ i.castSucc; let m' (i : Fin (k + 1)) := m_seq i.castSucc
      let w (v : Ω) := (discreteZetaSeq μ' m' fun w₁ ↦ Z (Fin.snoc w₁ v)) ^
        (m_seq (Fin.last (k + 1)) / m_seq (Fin.last k).castSucc) / discreteZetaSeq μ m_seq Z
      have hw_nn v : 0 ≤ w v := div_nonneg (Real.rpow_nonneg
        (discreteZetaSeq_nonneg _ _ fun _ ↦ (hZp _).le) _) (discreteZetaSeq_pos μ m_seq hZp hint).le
      have hw_sum : ∫ v : Ω, w v ∂(μ (Fin.last k)) = 1 := by
        simpa [discretePhiOp_def, mul_one] using
          discretePhiOp_one μ m_seq Z (discreteZetaSeq_pos μ m_seq hZp hint).ne'
      have ih v := discretePhiIntegrable_of_bd μ' m' hC (hZm.comp (measurable_snoc_const v))
        (hFm.comp (measurable_snoc_const v)) (fun _ ↦ hZp _) (hint.1 v) (fun _ ↦ hbd _)
      have hg_m := measurable_discretePhiOpIter_param μ' m'
        (Z := fun v w₁ ↦ Z (Fin.snoc w₁ v)) (F := fun v w₁ ↦ F (Fin.snoc w₁ v))
        (hZm.comp measurable_snoc_pair) (hFm.comp measurable_snoc_pair)
      have hint_phi : Integrable (fun v : Ω ↦ w v *
          discretePhiOpIter μ' m' (fun w₁ ↦ Z (Fin.snoc w₁ v)) (fun w₁ ↦ F (Fin.snoc w₁ v)))
          (μ (Fin.last k)) := by
        refine ((hint.2.div_const (discreteZetaSeq μ m_seq Z)).const_mul C).mono'
          ((hint.2.div_const (discreteZetaSeq μ m_seq Z)).aestronglyMeasurable.mul
            hg_m.aestronglyMeasurable) (ae_of_all _ fun v ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn v), mul_comm C]
        exact mul_le_mul_of_nonneg_left (ih v).2 (hw_nn v)
      refine ⟨⟨fun v ↦ (ih v).1, hint_phi⟩, ?_⟩
      rw [discretePhiOpIter_succ, discretePhiOp_def]
      calc |∫ v, w v * discretePhiOpIter μ' m' (fun w₁ ↦ Z (Fin.snoc w₁ v))
              (fun w₁ ↦ F (Fin.snoc w₁ v)) ∂(μ (Fin.last k))|
          ≤ ∫ v, ‖w v * discretePhiOpIter μ' m' (fun w₁ ↦ Z (Fin.snoc w₁ v))
              (fun w₁ ↦ F (Fin.snoc w₁ v))‖ ∂(μ (Fin.last k)) :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ v, C * w v ∂(μ (Fin.last k)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((hint.2.div_const _).const_mul C) (ae_of_all _ fun v ↦ ?_)
            dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn v), mul_comm C]
            exact mul_le_mul_of_nonneg_left (ih v).2 (hw_nn v)
        _ = C := by rw [integral_const_mul, hw_sum, mul_one]

lemma measurable_discreteLin_pack {k₁ r_out m : ℕ}
    (u_out : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin m)) (a : Fin (k₁ + r_out + 1) → ℝ) :
    Measurable (fun p : (Fin r_out → Fin m → ℝ) × (Fin k₁ → Fin m → ℝ) ↦
      ∑ i : Fin m, w i * ∑ k : Fin (k₁ + r_out + 1), a k *
        Fin.snoc (α := fun _ ↦ Fin m → ℝ) (Fin.append p.2 p.1) u_out k i) := by
  have hp : Continuous (fun p : (Fin r_out → Fin m → ℝ) × (Fin k₁ → Fin m → ℝ) ↦
      Fin.snoc (α := fun _ ↦ Fin m → ℝ) (Fin.append p.2 p.1) u_out) :=
    continuous_pi fun k ↦ Fin.lastCases (by simp only [Fin.snoc_last]; exact continuous_const)
      (fun i ↦ by
        simp only [Fin.snoc_castSucc]
        exact Fin.addCases
          (fun j ↦ by simp only [Fin.append_left]; exact (continuous_apply j).comp continuous_snd)
          (fun j ↦ by simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_fst)
          i) k
  have hc k i : Continuous (fun p : (Fin r_out → Fin m → ℝ) × (Fin k₁ → Fin m → ℝ) ↦
      Fin.snoc (α := fun _ ↦ Fin m → ℝ) (Fin.append p.2 p.1) u_out k i) :=
    (continuous_apply i).comp ((continuous_apply k).comp hp)
  exact Continuous.measurable (by fun_prop)

lemma measurable_discreteCBin_rpow_pack {k₁ r_out n l₁ : ℕ} (h_out : Fin n → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (c : Fin (k₁ + r_out + 1) → ℝ)
    (β s : ℝ) (i₁ : Fin l₁) :
    Measurable (fun p : (Fin r_out → Fin n → ℝ) × (Fin k₁ → Fin n → ℝ) ↦
      (discreteCBin x_set c (Fin.snoc (Fin.append p.2 p.1) h_out) β i₁) ^ s) := by
  have hm : Measurable (fun p : (Fin r_out → Fin n → ℝ) × (Fin k₁ → Fin n → ℝ) ↦
      discreteD0Bin (x_set i₁) c (Fin.snoc (Fin.append p.2 p.1) h_out)) := by
    convert measurable_discreteLin_pack (k₁ := k₁) (r_out := r_out) h_out (x_set i₁) c using 2
      with p
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  exact (Real.measurable_exp.comp (hm.const_mul β)).pow_const s

lemma abs_div_sum_le_one {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (i : ι) : |a i / ∑ j : ι, a j| ≤ 1 := by
  have hle := Finset.single_le_sum (fun j _ ↦ (ha j).le) (Finset.mem_univ i)
  have hS : 0 < ∑ j : ι, a j := lt_of_lt_of_le (ha i) hle
  rw [abs_of_nonneg (div_nonneg (ha i).le hS.le)]; exact (div_le_one hS).mpr hle

private lemma sum_discretePhiOpIter_mul_eq_one {k₁ r_out l : ℕ} {α : Type*} [MeasurableSpace α]
    (μ_in : Fin k₁ → Measure α) (μ_out : Fin r_out → Measure α)
    [∀ i, IsProbabilityMeasure (μ_in i)] [∀ i, IsProbabilityMeasure (μ_out i)]
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (Z_in : (Fin r_out → α) → (Fin k₁ → α) → ℝ)
    (γ : Fin l → (Fin r_out → α) → (Fin k₁ → α) → ℝ)
    (hZ_m : Measurable (fun p : (Fin r_out → α) × (Fin k₁ → α) ↦ Z_in p.1 p.2))
    (hγ_m : ∀ i, Measurable (fun p : (Fin r_out → α) × (Fin k₁ → α) ↦ γ i p.1 p.2))
    (hZ_pos : ∀ v_out v_in, 0 < Z_in v_out v_in) (hγ_bd : ∀ i v_out v_in, |γ i v_out v_in| ≤ 1)
    (hγ_sum : ∀ v_out v_in, ∑ i : Fin l, γ i v_out v_in = 1)
    (hint_in : ∀ v_out, DiscreteZetaIntegrable μ_in m_in (Z_in v_out))
    (hint_out : DiscreteZetaIntegrable μ_out m_out
      (fun v_out ↦ discreteZetaSeq μ_in m_in (Z_in v_out))) :
    ∑ i : Fin l, ∑ p : Fin l, discretePhiOpIter μ_out m_out
        (fun v_out ↦ discreteZetaSeq μ_in m_in (Z_in v_out))
        (fun v_out ↦ discretePhiOpIter μ_in m_in (Z_in v_out) (γ i v_out) *
          discretePhiOpIter μ_in m_in (Z_in v_out) (γ p v_out)) = 1 := by
  let Z_out (v_out) := discreteZetaSeq μ_in m_in (Z_in v_out)
  have hZ_out_m : Measurable Z_out := measurable_discreteZetaSeq_param μ_in m_in hZ_m
  have hZ_out_pos v_out : 0 < Z_out v_out :=
    discreteZetaSeq_pos μ_in m_in (hZ_pos v_out) (hint_in v_out)
  let G (ip : Fin l × Fin l) (v_out) :=
    discretePhiOpIter μ_in m_in (Z_in v_out) (γ ip.1 v_out) *
    discretePhiOpIter μ_in m_in (Z_in v_out) (γ ip.2 v_out)
  have hG_m ip : Measurable (G ip) :=
    (measurable_discretePhiOpIter_param μ_in m_in hZ_m (hγ_m ip.1)).mul
      (measurable_discretePhiOpIter_param μ_in m_in hZ_m (hγ_m ip.2))
  have hphi_in i v_out := discretePhiIntegrable_of_bd μ_in m_in zero_le_one
    (hZ_m.comp (measurable_const.prodMk measurable_id))
    ((hγ_m i).comp (measurable_const.prodMk measurable_id))
    (hZ_pos v_out) (hint_in v_out) (hγ_bd i v_out)
  have hG_bd ip v_out : |G ip v_out| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul (hphi_in ip.1 v_out).2 (hphi_in ip.2 v_out).2
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hG_int ip := (discretePhiIntegrable_of_bd μ_out m_out zero_le_one hZ_out_m (hG_m ip)
    hZ_out_pos hint_out (hG_bd ip)).1
  have hpair : (∑ i : Fin l, ∑ p : Fin l, discretePhiOpIter μ_out m_out Z_out (G (i, p))) =
      ∑ ip : Fin l × Fin l, discretePhiOpIter μ_out m_out Z_out (G ip) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  change (∑ i : Fin l, ∑ p : Fin l, discretePhiOpIter μ_out m_out Z_out (G (i, p))) = 1
  rw [hpair, ← discretePhiOpIter_sum μ_out m_out Finset.univ G fun ip _ ↦ hG_int ip]
  have hinner_one (v_out : Fin r_out → α) : (∑ ip : Fin l × Fin l, G ip v_out) = 1 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]; dsimp only [G]; rw [← Finset.sum_mul_sum]
    have hsum_in : (∑ i : Fin l, discretePhiOpIter μ_in m_in (Z_in v_out) (γ i v_out)) = 1 := by
      rw [← discretePhiOpIter_sum μ_in m_in Finset.univ (fun i ↦ γ i v_out) (Z := Z_in v_out)
        fun i _ ↦ (hphi_in i v_out).1]
      simp_rw [hγ_sum v_out]; exact discretePhiOpIter_one μ_in m_in (hZ_pos v_out) (hint_in v_out)
    rw [hsum_in, one_mul]
  simp_rw [hinner_one]; exact discretePhiOpIter_one μ_out m_out hZ_out_pos hint_out

private lemma sum_prod_swap_mul {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (a : α₂ → α₂ → ℝ) (b : α₁ → α₁ → ℝ) :
    (∑ i₁ : α₁, ∑ i₂ : α₂, ∑ p₁ : α₁, ∑ p₂ : α₂, a i₂ p₂ * b i₁ p₁) =
      (∑ i₂ : α₂, ∑ p₂ : α₂, a i₂ p₂) * (∑ i₁ : α₁, ∑ p₁ : α₁, b i₁ p₁) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  calc ∑ i₁ : α₁, ∑ p₁ : α₁, ∑ p₂ : α₂, a i₂ p₂ * b i₁ p₁
      = ∑ i₁ : α₁, ∑ p₂ : α₂, ∑ p₁ : α₁, a i₂ p₂ * b i₁ p₁ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p₂ : α₂, ∑ i₁ : α₁, ∑ p₁ : α₁, a i₂ p₂ * b i₁ p₁ := Finset.sum_comm

private lemma discreteGammaKSph_sum_eq_one {k₁ r_out m l₂ : ℕ} (hl₂ : 0 < l₂)
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m)) (b : Fin (k₁ + r_out + 1) → ℝ)
    (u_out : Fin m → ℝ) (β s : ℝ)
    (hint_in : ∀ v_out : Fin r_out → Fin m → ℝ,
      DiscreteZetaIntegrable (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) m_in
        (fun v_in ↦ discreteZSph y_set b (Fin.snoc (Fin.append v_in v_out) u_out) β s))
    (hint_out : DiscreteZetaIntegrable
        (fun _ : Fin r_out ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) m_out
        (fun v_out ↦ discreteZetaSeq
          (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) m_in
          (fun v_in ↦ discreteZSph y_set b (Fin.snoc (Fin.append v_in v_out) u_out) β s))) :
    (∑ i₂ : Fin l₂, ∑ p₂ : Fin l₂,
      discreteGammaKSph (fun _ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (fun _ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        m_in m_out y_set b u_out β s i₂ p₂) = 1 := by
  have hCSph_m : Measurable (fun p : (Fin r_out → Fin m → ℝ) × (Fin k₁ → Fin m → ℝ) ↦
      discreteCSph y_set b (Fin.snoc (Fin.append p.2 p.1) u_out) β) :=
    Finset.measurable_sum Finset.univ fun i₂ _ ↦ Real.measurable_exp.comp
      ((measurable_discreteLin_pack u_out (y_set i₂) b).const_mul β)
  refine sum_discretePhiOpIter_mul_eq_one _ _ m_in m_out _ _ (hCSph_m.pow_const s)
    (fun i₂ ↦ (Real.measurable_exp.comp
      ((measurable_discreteLin_pack u_out (y_set i₂) b).const_mul β)).div hCSph_m)
    (fun _ _ ↦ discreteZSph_pos hl₂ _ _ _ _ _)
    (fun i₂ _ _ ↦ abs_div_sum_le_one (discreteASph y_set b _ β) (fun _ ↦ Real.exp_pos _) i₂)
    (fun _ _ ↦ by
      simp_rw [discreteGamma0Sph_def, ← Finset.sum_div, ← discreteCSph_def]
      exact div_self (discreteCSph_pos hl₂ _ _ _ _).ne')
    hint_in hint_out

private lemma discreteGammaKBin_sum_eq_one {k₁ r_out n l₁ : ℕ} (hl₁ : 0 < l₁)
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (c : Fin (k₁ + r_out + 1) → ℝ)
    (h_out : Fin n → ℝ) (β s : ℝ)
    (hint_in : ∀ v_out : Fin r_out → Fin n → ℝ,
      DiscreteZetaIntegrable (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) m_in
        (fun v_in ↦ discreteZBin x_set c (Fin.snoc (Fin.append v_in v_out) h_out) β s))
    (hint_out : DiscreteZetaIntegrable
        (fun _ : Fin r_out ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) m_out
        (fun v_out ↦ discreteZetaSeq
          (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) m_in
          (fun v_in ↦ discreteZBin x_set c (Fin.snoc (Fin.append v_in v_out) h_out) β s))) :
    (∑ i₁ : Fin l₁, ∑ p₁ : Fin l₁,
      discreteGammaKBin (fun _ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (fun _ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        m_in m_out x_set c h_out β s i₁ p₁) = 1 := by
  have hC_m := measurable_discreteCBin_rpow_pack (k₁ := k₁) (r_out := r_out) h_out x_set c β s
  have hZ_m : Measurable (fun p : (Fin r_out → Fin n → ℝ) × (Fin k₁ → Fin n → ℝ) ↦
      discreteZBin x_set c (Fin.snoc (Fin.append p.2 p.1) h_out) β s) :=
    Finset.measurable_sum Finset.univ fun i₁ _ ↦ hC_m i₁
  refine sum_discretePhiOpIter_mul_eq_one _ _ m_in m_out _ _ hZ_m (fun i₁ ↦ (hC_m i₁).div hZ_m)
    (fun _ _ ↦ discreteZBin_pos hl₁ _ _ _ _ _)
    (fun i₁ _ _ ↦ abs_div_sum_le_one (fun j₁ ↦ (discreteCBin x_set c _ β j₁) ^ s)
      (fun _ ↦ Real.rpow_pos_of_pos (discreteCBin_pos _ _ _ _ _) s) i₁)
    (fun _ _ ↦ by
      simp_rw [discreteGamma0Bin_def, ← Finset.sum_div, ← discreteZBin_def]
      exact div_self (discreteZBin_pos hl₁ _ _ _ _ _).ne')
    hint_in hint_out

/-- Exact reduction of `discreteOverlapX` to the purely binary `discreteOverlapXBin` under
`sflRdtLevelMeasure m n` whenever `0 < l₂` and `DiscreteZetaIntegrable` holds for `C_sph^s`. -/
theorem discreteOverlapX_eq_bin {k₁ r_out m n l₁ l₂ : ℕ} (hl₂ : 0 < l₂)
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ)
    (hint_in : ∀ (u_out : Fin m → ℝ) (v_out : Fin r_out → Fin m → ℝ),
      DiscreteZetaIntegrable (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) m_in
        (fun v_in ↦ discreteZSph y_set b
          (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (Fin.append v_in v_out) u_out) β s))
    (hint_out : ∀ u_out : Fin m → ℝ,
      DiscreteZetaIntegrable (fun _ : Fin r_out ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        m_out (fun v_out ↦ discreteZetaSeq
          (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) m_in
          (fun v_in ↦ discreteZSph y_set b
            (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (Fin.append v_in v_out) u_out) β s))) :
    discreteOverlapX (fun _ : Fin k₁ ↦ sflRdtLevelMeasure m n)
        (fun _ : Fin r_out ↦ sflRdtLevelMeasure m n) (sflRdtLevelMeasure m n)
        m_in m_out x_set y_set b c β s =
      discreteOverlapXBin (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (fun _ : Fin r_out ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) m_in m_out x_set c β s := by
  let μm := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let μn := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let f (u₁ : Fin m → ℝ) := ∑ i₂ : Fin l₂, ∑ p₂ : Fin l₂,
    discreteGammaKSph (fun _ ↦ μm) (fun _ ↦ μm) m_in m_out y_set b u₁ β s i₂ p₂
  let g (u₂ : Fin n → ℝ) := ∑ i₁ : Fin l₁, ∑ p₁ : Fin l₁,
    discreteGammaKBin (fun _ ↦ μn) (fun _ ↦ μn) m_in m_out x_set c u₂ β s i₁ p₁ *
      (∑ j : Fin n, x_set i₁ j * x_set p₁ j)
  have hsum_pt (u_out : (Fin m → ℝ) × (Fin n → ℝ)) :
      (∑ i₁ : Fin l₁, ∑ i₂ : Fin l₂, ∑ p₁ : Fin l₁, ∑ p₂ : Fin l₂,
        discreteGammaK (fun _ ↦ sflRdtLevelMeasure m n) (fun _ ↦ sflRdtLevelMeasure m n)
          m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂ *
          (∑ j : Fin n, x_set i₁ j * x_set p₁ j)) = f u_out.1 * g u_out.2 := by
    have hgk i₁ i₂ p₁ p₂ := discreteGammaK_prod_mul hl₂ (fun _ ↦ μm) (fun _ ↦ μn) (fun _ ↦ μm)
      (fun _ ↦ μn) m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂
    rw [show (fun _ : Fin k₁ ↦ sflRdtLevelMeasure m n) = fun i ↦ ((fun _ ↦ μm) i).prod
        ((fun _ ↦ μn) i) from rfl,
      show (fun _ : Fin r_out ↦ sflRdtLevelMeasure m n) = fun i ↦ ((fun _ ↦ μm) i).prod
        ((fun _ ↦ μn) i) from rfl]
    simp_rw [hgk, mul_assoc]; exact sum_prod_swap_mul _ _
  have hs_one (u₁ : Fin m → ℝ) : f u₁ = 1 :=
    discreteGammaKSph_sum_eq_one hl₂ m_in m_out y_set b u₁ β s (hint_in u₁) (hint_out u₁)
  calc discreteOverlapX (fun _ ↦ sflRdtLevelMeasure m n) (fun _ ↦ sflRdtLevelMeasure m n)
        (sflRdtLevelMeasure m n) m_in m_out x_set y_set b c β s
      = ∫ u_out : (Fin m → ℝ) × (Fin n → ℝ), f u_out.1 * g u_out.2 ∂(μm.prod μn) := by
        rw [discreteOverlapX_def, sflRdtLevelMeasure_def]
        exact integral_congr_ae (ae_of_all _ hsum_pt)
    _ = (∫ u₁, f u₁ ∂μm) * (∫ u₂, g u₂ ∂μn) :=
        MeasureTheory.integral_prod_mul (μ := μm) (ν := μn) f g
    _ = discreteOverlapXBin (fun _ ↦ μn) (fun _ ↦ μn) μn m_in m_out x_set c β s := by
        simp_rw [hs_one, integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul]; rfl

/-- Exact reduction of `discreteOverlapY` to the purely spherical `discreteOverlapYSph` under
`sflRdtLevelMeasure m n` whenever `0 < l₁` and `DiscreteZetaIntegrable` holds for `Z_bin`. -/
theorem discreteOverlapY_eq_sph {k₁ r_out m n l₁ l₂ : ℕ} (hl₁ : 0 < l₁)
    (m_in : Fin (k₁ + 1) → ℝ) (m_out : Fin (r_out + 1) → ℝ)
    (x_set : Fin l₁ → EuclideanSpace ℝ (Fin n)) (y_set : Fin l₂ → EuclideanSpace ℝ (Fin m))
    (b c : Fin (k₁ + r_out + 1) → ℝ) (β s : ℝ)
    (hint_in : ∀ (h_out : Fin n → ℝ) (v_out : Fin r_out → Fin n → ℝ),
      DiscreteZetaIntegrable (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) m_in
        (fun v_in ↦ discreteZBin x_set c
          (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (Fin.append v_in v_out) h_out) β s))
    (hint_out : ∀ h_out : Fin n → ℝ,
      DiscreteZetaIntegrable (fun _ : Fin r_out ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        m_out (fun v_out ↦ discreteZetaSeq
          (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) m_in
          (fun v_in ↦ discreteZBin x_set c
            (Fin.snoc (α := fun _ ↦ Fin n → ℝ) (Fin.append v_in v_out) h_out) β s))) :
    discreteOverlapY (fun _ : Fin k₁ ↦ sflRdtLevelMeasure m n)
        (fun _ : Fin r_out ↦ sflRdtLevelMeasure m n) (sflRdtLevelMeasure m n)
        m_in m_out x_set y_set b c β s =
      discreteOverlapYSph (fun _ : Fin k₁ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (fun _ : Fin r_out ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) m_in m_out y_set b β s := by
  rcases Nat.eq_zero_or_pos l₂ with rfl | hl₂
  · simp [discreteOverlapY_def, discreteOverlapYSph_def]
  let μm := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let μn := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let f (u₁ : Fin m → ℝ) := ∑ i₂ : Fin l₂, ∑ p₂ : Fin l₂,
    discreteGammaKSph (fun _ ↦ μm) (fun _ ↦ μm) m_in m_out y_set b u₁ β s i₂ p₂ *
      (∑ i : Fin m, y_set i₂ i * y_set p₂ i)
  let g (u₂ : Fin n → ℝ) := ∑ i₁ : Fin l₁, ∑ p₁ : Fin l₁,
    discreteGammaKBin (fun _ ↦ μn) (fun _ ↦ μn) m_in m_out x_set c u₂ β s i₁ p₁
  have hsum_pt (u_out : (Fin m → ℝ) × (Fin n → ℝ)) :
      (∑ i₁ : Fin l₁, ∑ i₂ : Fin l₂, ∑ p₁ : Fin l₁, ∑ p₂ : Fin l₂,
        discreteGammaK (fun _ ↦ sflRdtLevelMeasure m n) (fun _ ↦ sflRdtLevelMeasure m n)
          m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂ *
          (∑ i : Fin m, y_set i₂ i * y_set p₂ i)) = f u_out.1 * g u_out.2 := by
    have hgk i₁ i₂ p₁ p₂ := discreteGammaK_prod_mul hl₂ (fun _ ↦ μm) (fun _ ↦ μn) (fun _ ↦ μm)
      (fun _ ↦ μn) m_in m_out x_set y_set b c u_out β s i₁ i₂ p₁ p₂
    rw [show (fun _ : Fin k₁ ↦ sflRdtLevelMeasure m n) = fun i ↦ ((fun _ ↦ μm) i).prod
        ((fun _ ↦ μn) i) from rfl,
      show (fun _ : Fin r_out ↦ sflRdtLevelMeasure m n) = fun i ↦ ((fun _ ↦ μm) i).prod
        ((fun _ ↦ μn) i) from rfl]
    simp_rw [hgk, mul_right_comm _ _ (∑ i : Fin m, y_set _ i * y_set _ i)]
    exact sum_prod_swap_mul _ _
  have hb_one (u₂ : Fin n → ℝ) : g u₂ = 1 :=
    discreteGammaKBin_sum_eq_one hl₁ m_in m_out x_set c u₂ β s (hint_in u₂) (hint_out u₂)
  calc discreteOverlapY (fun _ ↦ sflRdtLevelMeasure m n) (fun _ ↦ sflRdtLevelMeasure m n)
        (sflRdtLevelMeasure m n) m_in m_out x_set y_set b c β s
      = ∫ u_out : (Fin m → ℝ) × (Fin n → ℝ), f u_out.1 * g u_out.2 ∂(μm.prod μn) := by
        rw [discreteOverlapY_def, sflRdtLevelMeasure_def]
        exact integral_congr_ae (ae_of_all _ hsum_pt)
    _ = (∫ u₁, f u₁ ∂μm) * (∫ u₂, g u₂ ∂μn) :=
        MeasureTheory.integral_prod_mul (μ := μm) (ν := μn) f g
    _ = discreteOverlapYSph (fun _ ↦ μm) (fun _ ↦ μm) μm m_in m_out y_set b β s := by
        simp_rw [hb_one, integral_const, probReal_univ, smul_eq_mul, mul_one]; rfl


end Papers.arxiv_2312_00071
