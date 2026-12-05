module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2306_02905.Defs

import Mathlib.Data.List.Sort
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Mixed Newton Boundaries, Weighted Homogeneous Parts, and Face Functions

This module formalizes two-dimensional mixed Newton polygon combinatorics, radially weighted
homogeneous decompositions, face functions, Wirtinger derivative commutation properties, ordered
compact $1$-faces, extreme and non-extreme $0$-faces, convenience, and niceness for mixed
polynomials $f : \mathbb{C}^2 \to \mathbb{C}$, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.02905».radialExp`, `Papers.«arxiv-2306.02905».radialSupport`,
  `Papers.«arxiv-2306.02905».WeightVec`, `Papers.«arxiv-2306.02905».radialWeight`,
  `Papers.«arxiv-2306.02905».monomialRadialDeg`: radial exponent $\nu + \mu \in \mathbb{N}^2$,
  radial support $\mathrm{supp}(f)$, positive weight vectors $P = (p_1, p_2)$, slopes, primitive
  reduction, and monomial radial degree.
- `Papers.«arxiv-2306.02905».minRadialDeg`, `Papers.«arxiv-2306.02905».minRadialDegNat`,
  `Papers.«arxiv-2306.02905».homogPart`, `Papers.«arxiv-2306.02905».faceFunction`,
  `Papers.«arxiv-2306.02905».IsRadiallyWeightedHomogeneous`: minimal radial degree $d(P; f)$,
  weighted homogeneous part $f_{(d, P)}$, face function $f_P$, real weighted scaling,
  multiplicativity, and lowest-weight addition/subtraction laws.
- `Papers.«arxiv-2306.02905».pderiv_homogPart`,
  `Papers.«arxiv-2306.02905».minRadialDeg_le_pderiv_add`,
  `Papers.«arxiv-2306.02905».pderiv_faceFunction_ne_zero_iff`,
  `Papers.«arxiv-2306.02905».pderiv_faceFunction_eq_faceFunction_pderiv_iff`: commutation of formal
  Wirtinger partial derivatives with weighted homogeneous parts and face functions.
- `Papers.«arxiv-2306.02905».faceSupport`, `Papers.«arxiv-2306.02905».vertexPoly`,
  `Papers.«arxiv-2306.02905».newtonBoundarySupport`,
  `Papers.«arxiv-2306.02905».newtonPrincipalPart`, `Papers.«arxiv-2306.02905».oneFaceWeights`,
  `Papers.«arxiv-2306.02905».extremeVertexLeft`, `Papers.«arxiv-2306.02905».extremeVertexRight`,
  `Papers.«arxiv-2306.02905».IsNonExtremeVertex`, `Papers.«arxiv-2306.02905».IsConvenient`,
  `Papers.«arxiv-2306.02905».IsNice`: Newton boundary $\Gamma_f$, Newton principal part $f_\Gamma$,
  strictly slope-ordered compact $1$-faces $P_1 \succ \dots \succ P_N$, extreme and non-extreme
  vertices, convenience, and niceness.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`), Section 2 (lines 516, 561–710), Section 3 (lines 772–798),
Section 4 (lines 1250, 1261), and Section 5 (lines 1476–1501).
-/

public section

open scoped Topology ComplexConjugate

namespace Papers.arxiv_2306_02905

/-! ### Radial exponents, radial support, and positive weight vectors -/

/-- The radial exponent $\nu + \mu = (m_0 + m_1, m_2 + m_3) \in \mathbb{N}^2$ of a mixed monomial
exponent $m = (\nu_1, \mu_1, \nu_2, \mu_2)$. -/
def radialExp (m : Fin 4 →₀ ℕ) : ℕ × ℕ := (m 0 + m 1, m 2 + m 3)

theorem radialExp_def (m : Fin 4 →₀ ℕ) : radialExp m = (m 0 + m 1, m 2 + m 3) := by rfl
@[simp, grind =] theorem radialExp_fst (m : Fin 4 →₀ ℕ) : (radialExp m).1 = m 0 + m 1 := by rfl
@[simp, grind =] theorem radialExp_snd (m : Fin 4 →₀ ℕ) : (radialExp m).2 = m 2 + m 3 := by rfl
@[simp, grind =] theorem radialExp_zero : radialExp 0 = (0, 0) := by rfl

@[simp, grind =] theorem radialExp_add (m₁ m₂ : Fin 4 →₀ ℕ) :
    radialExp (m₁ + m₂) =
      ((radialExp m₁).1 + (radialExp m₂).1, (radialExp m₁).2 + (radialExp m₂).2) := by
  ext <;> simp [radialExp_def] <;> omega

private noncomputable def conjExp (m : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  m.embDomain ⟨conjVar, conjVar_involutive.injective⟩

private theorem conjExp_apply (m : Fin 4 →₀ ℕ) (i : Fin 4) : conjExp m i = m (conjVar i) := by
  have heq : conjExp m (conjVar (conjVar i)) = m (conjVar i) :=
    Finsupp.embDomain_apply_self ⟨conjVar, conjVar_involutive.injective⟩ m (conjVar i)
  rwa [conjVar_conjVar] at heq

private theorem conjExp_conjExp (m : Fin 4 →₀ ℕ) : conjExp (conjExp m) = m := by
  ext i; simp [conjExp_apply]

private theorem radialExp_conjExp (m : Fin 4 →₀ ℕ) : radialExp (conjExp m) = radialExp m := by
  ext <;> simp [radialExp_def, conjExp_apply] <;> omega

private theorem conjMixed_monomial (d : Fin 4 →₀ ℕ) (c : ℂ) :
    conjMixed (MvPolynomial.monomial d c) = MvPolynomial.monomial (conjExp d) (conj c) := by
  induction d using Finsupp.induction with
  | zero => simp [conjExp]
  | single_add i n m _ _ ih =>
    have hadd : conjExp (Finsupp.single i n + m) = Finsupp.single (conjVar i) n + conjExp m := by
      ext j; simp only [conjExp_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (by rw [h1, conjVar_conjVar])
      · exfalso; exact h1 (by rw [← h2, conjVar_conjVar])
      · rfl
    have hmon1 : MvPolynomial.monomial (Finsupp.single i n + m) c =
        MvPolynomial.X i ^ n * MvPolynomial.monomial m c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hmon2 : MvPolynomial.monomial (Finsupp.single (conjVar i) n + conjExp m) (conj c) =
        MvPolynomial.X (conjVar i) ^ n * MvPolynomial.monomial (conjExp m) (conj c) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon1, conjMixed_mul, conjMixed_pow, conjMixed_X, ih, hadd, hmon2]

private theorem coeff_conjMixed (f : MixedPolynomial) (m : Fin 4 →₀ ℕ) :
    (conjMixed f).coeff m = conj (f.coeff (conjExp m)) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [conjMixed_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by rw [← h1, conjExp_conjExp])
    · exfalso; exact h1 (by rw [h2, conjExp_conjExp])
    · simp
  | add p q hp hq => simp [hp, hq]

/-- The radial support $\mathrm{supp}(f) = \{\nu + \mu : c_{\nu, \mu} \neq 0\} \subseteq
\mathbb{N}^2$ of a mixed polynomial $f$. -/
def radialSupport (f : MixedPolynomial) : Finset (ℕ × ℕ) :=
  f.support.image radialExp

theorem radialSupport_def (f : MixedPolynomial) : radialSupport f = f.support.image radialExp := by
  rfl

@[simp, grind =] theorem mem_radialSupport_iff {f : MixedPolynomial} {w : ℕ × ℕ} :
    w ∈ radialSupport f ↔ ∃ m ∈ f.support, radialExp m = w := by
  rw [radialSupport_def, Finset.mem_image]

@[simp, grind =] theorem radialSupport_zero : radialSupport 0 = ∅ := by simp [radialSupport_def]

@[simp, grind =] theorem radialSupport_eq_empty_iff {f : MixedPolynomial} :
    radialSupport f = ∅ ↔ f = 0 := by
  rw [radialSupport_def, Finset.image_eq_empty, MvPolynomial.support_eq_empty]

theorem radialSupport_nonempty_iff {f : MixedPolynomial} :
    (radialSupport f).Nonempty ↔ f ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, not_iff_not, radialSupport_eq_empty_iff]

@[simp, grind =] theorem radialSupport_neg (f : MixedPolynomial) :
    radialSupport (-f) = radialSupport f := by
  have hsupp : (-f).support = f.support := by ext m; simp [MvPolynomial.mem_support_iff]
  rw [radialSupport_def, radialSupport_def, hsupp]

@[simp, grind =] theorem radialSupport_C_mul {c : ℂ} (hc : c ≠ 0) (f : MixedPolynomial) :
    radialSupport (MvPolynomial.C c * f) = radialSupport f := by
  have hsupp : (MvPolynomial.C c * f).support = f.support := by
    ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hc]
  rw [radialSupport_def, radialSupport_def, hsupp]

@[simp, grind =] theorem radialSupport_conjMixed (f : MixedPolynomial) :
    radialSupport (conjMixed f) = radialSupport f := by
  ext w; simp only [mem_radialSupport_iff, MvPolynomial.mem_support_iff]
  refine ⟨fun ⟨m, hm, hw⟩ ↦ ?_, fun ⟨m, hm, hw⟩ ↦ ?_⟩
  · rw [coeff_conjMixed, map_ne_zero] at hm
    exact ⟨conjExp m, hm, (radialExp_conjExp m).trans hw⟩
  · refine ⟨conjExp m, ?_, (radialExp_conjExp m).trans hw⟩
    rwa [coeff_conjMixed, conjExp_conjExp, map_ne_zero]

/-- A positive weight vector $P = (p_1, p_2) \in (\mathbb{N}_{>0})^2$. -/
@[ext]
structure WeightVec where
  /-- First positive weight coordinate $p_1 > 0$ (weight of $u$ and $\bar{u}$). -/
  p1 : ℕ
  /-- Second positive weight coordinate $p_2 > 0$ (weight of $v$ and $\bar{v}$). -/
  p2 : ℕ
  /-- Strict positivity of $p_1$. -/
  hp1 : 0 < p1
  /-- Strict positivity of $p_2$. -/
  hp2 : 0 < p2
  deriving DecidableEq

/-- Convenience constructor for positive weight vectors $(p_1, p_2)$ with positivity discharged by
`decide` on concrete numerals. -/
def mkWeightVec (p1 p2 : ℕ) (hp1 : 0 < p1 := by decide) (hp2 : 0 < p2 := by decide) : WeightVec :=
  ⟨p1, p2, hp1, hp2⟩

@[simp, grind =] theorem mkWeightVec_p1 (p1 p2 : ℕ) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    (mkWeightVec p1 p2 hp1 hp2).p1 = p1 := by rfl
@[simp, grind =] theorem mkWeightVec_p2 (p1 p2 : ℕ) (hp1 : 0 < p1) (hp2 : 0 < p2) :
    (mkWeightVec p1 p2 hp1 hp2).p2 = p2 := by rfl

theorem WeightVec.p1_ne_zero (P : WeightVec) : P.p1 ≠ 0 := P.hp1.ne'
theorem WeightVec.p2_ne_zero (P : WeightVec) : P.p2 ≠ 0 := P.hp2.ne'

/-- Rational slope ratio $k = p_1 / p_2 \in \mathbb{Q}_{>0}$ of a positive weight vector $P$. -/
def WeightVec.slope (P : WeightVec) : ℚ := (P.p1 : ℚ) / (P.p2 : ℚ)

theorem WeightVec.slope_def (P : WeightVec) : P.slope = (P.p1 : ℚ) / (P.p2 : ℚ) := by rfl

theorem WeightVec.slope_pos (P : WeightVec) : 0 < P.slope :=
  div_pos (Nat.cast_pos.mpr P.hp1) (Nat.cast_pos.mpr P.hp2)

theorem WeightVec.slope_lt_iff {P Q : WeightVec} :
    P.slope < Q.slope ↔ P.p1 * Q.p2 < Q.p1 * P.p2 := by
  rw [WeightVec.slope_def, WeightVec.slope_def,
    div_lt_div_iff₀ (Nat.cast_pos.mpr P.hp2) (Nat.cast_pos.mpr Q.hp2)]
  exact_mod_cast Iff.rfl

theorem WeightVec.slope_le_iff {P Q : WeightVec} :
    P.slope ≤ Q.slope ↔ P.p1 * Q.p2 ≤ Q.p1 * P.p2 := by
  rw [WeightVec.slope_def, WeightVec.slope_def,
    div_le_div_iff₀ (Nat.cast_pos.mpr P.hp2) (Nat.cast_pos.mpr Q.hp2)]
  exact_mod_cast Iff.rfl

theorem WeightVec.slope_eq_iff {P Q : WeightVec} :
    P.slope = Q.slope ↔ P.p1 * Q.p2 = Q.p1 * P.p2 := by
  rw [le_antisymm_iff, WeightVec.slope_le_iff, WeightVec.slope_le_iff, le_antisymm_iff]

/-- A positive weight vector $P = (p_1, p_2)$ is primitive if $\gcd(p_1, p_2) = 1$. -/
def WeightVec.IsPrimitive (P : WeightVec) : Prop := Nat.Coprime P.p1 P.p2

theorem WeightVec.isPrimitive_def (P : WeightVec) : P.IsPrimitive ↔ Nat.Coprime P.p1 P.p2 := by rfl

/-- Primitive reduction $(p_1 / \gcd(p_1, p_2), p_2 / \gcd(p_1, p_2))$ of a weight vector $P$. -/
def WeightVec.toPrim (P : WeightVec) : WeightVec where
  p1 := P.p1 / Nat.gcd P.p1 P.p2
  p2 := P.p2 / Nat.gcd P.p1 P.p2
  hp1 := Nat.div_pos (Nat.le_of_dvd P.hp1 (Nat.gcd_dvd_left P.p1 P.p2))
    (Nat.gcd_pos_of_pos_left P.p2 P.hp1)
  hp2 := Nat.div_pos (Nat.le_of_dvd P.hp2 (Nat.gcd_dvd_right P.p1 P.p2))
    (Nat.gcd_pos_of_pos_left P.p2 P.hp1)

theorem WeightVec.isPrimitive_toPrim (P : WeightVec) : P.toPrim.IsPrimitive :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left P.p2 P.hp1)

@[simp, grind =] theorem WeightVec.slope_toPrim (P : WeightVec) : P.toPrim.slope = P.slope := by
  rw [WeightVec.slope_eq_iff]
  set g := Nat.gcd P.p1 P.p2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left P.p2 P.hp1
  have h1 : P.toPrim.p1 * g = P.p1 := Nat.div_mul_cancel (Nat.gcd_dvd_left P.p1 P.p2)
  have h2 : P.toPrim.p2 * g = P.p2 := Nat.div_mul_cancel (Nat.gcd_dvd_right P.p1 P.p2)
  apply Nat.eq_of_mul_eq_mul_right hg
  calc P.toPrim.p1 * P.p2 * g = (P.toPrim.p1 * g) * P.p2 := by ring
    _ = P.p1 * P.p2 := by rw [h1]
    _ = P.p1 * (P.toPrim.p2 * g) := by rw [h2]
    _ = P.p1 * P.toPrim.p2 * g := by ring

theorem WeightVec.toPrim_eq_self_of_isPrimitive {P : WeightVec} (h : P.IsPrimitive) :
    P.toPrim = P := by
  have hg : Nat.gcd P.p1 P.p2 = 1 := h
  ext <;> simp [WeightVec.toPrim, hg]

theorem WeightVec.eq_of_isPrimitive_of_slope_eq {P Q : WeightVec}
    (hP : P.IsPrimitive) (hQ : Q.IsPrimitive) (hs : P.slope = Q.slope) : P = Q := by
  have hmul : P.p1 * Q.p2 = Q.p1 * P.p2 := WeightVec.slope_eq_iff.mp hs
  have hp1 : P.p1 = Q.p1 := Nat.dvd_antisymm
    (hP.dvd_of_dvd_mul_right ⟨Q.p2, hmul.symm⟩) (hQ.dvd_of_dvd_mul_right ⟨P.p2, hmul⟩)
  rw [hp1] at hmul
  have hp2 : P.p2 = Q.p2 := (Nat.eq_of_mul_eq_mul_left Q.hp1 hmul).symm
  ext <;> assumption

theorem WeightVec.toPrim_eq_iff_slope_eq {P Q : WeightVec} :
    P.toPrim = Q.toPrim ↔ P.slope = Q.slope :=
  ⟨fun h ↦ by rw [← P.slope_toPrim, h, Q.slope_toPrim],
    fun h ↦ WeightVec.eq_of_isPrimitive_of_slope_eq P.isPrimitive_toPrim Q.isPrimitive_toPrim
      (by rw [P.slope_toPrim, Q.slope_toPrim, h])⟩

/-- Strict decreasing slope relation $P \succ Q \iff Q.\mathrm{slope} < P.\mathrm{slope}$ ordering
compact $1$-faces of the Newton boundary from steepest to shallowest. -/
def WeightVec.SlopeGt (P Q : WeightVec) : Prop := Q.slope < P.slope

theorem WeightVec.slopeGt_def (P Q : WeightVec) : P.SlopeGt Q ↔ Q.slope < P.slope := by rfl

/-- Coordinate swap $(p_1, p_2) \mapsto (p_2, p_1)$ on positive weight vectors `WeightVec`. -/
@[expose] def swapWeight (P : WeightVec) : WeightVec := mkWeightVec P.p2 P.p1 P.hp2 P.hp1

@[simp, grind =] theorem swapWeight_p1 (P : WeightVec) : (swapWeight P).p1 = P.p2 :=
  mkWeightVec_p1 P.p2 P.p1 P.hp2 P.hp1
@[simp, grind =] theorem swapWeight_p2 (P : WeightVec) : (swapWeight P).p2 = P.p1 :=
  mkWeightVec_p2 P.p2 P.p1 P.hp2 P.hp1
@[simp, grind =] theorem swapWeight_swapWeight (P : WeightVec) : swapWeight (swapWeight P) = P := by
  ext <;> simp
@[simp, grind =] theorem swapWeight_slope_lt_iff {P Q : WeightVec} :
    (swapWeight P).slope < (swapWeight Q).slope ↔ Q.slope < P.slope := by
  rw [WeightVec.slope_lt_iff, WeightVec.slope_lt_iff]; simp only [swapWeight_p1, swapWeight_p2]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
@[simp, grind =] theorem swapWeight_slope_le_iff {P Q : WeightVec} :
    (swapWeight P).slope ≤ (swapWeight Q).slope ↔ Q.slope ≤ P.slope := by
  rw [WeightVec.slope_le_iff, WeightVec.slope_le_iff]; simp only [swapWeight_p1, swapWeight_p2]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
@[simp, grind =] theorem isPrimitive_swapWeight_iff {P : WeightVec} :
    (swapWeight P).IsPrimitive ↔ P.IsPrimitive := by
  rw [WeightVec.isPrimitive_def, WeightVec.isPrimitive_def, swapWeight_p1, swapWeight_p2]
  exact Nat.coprime_comm

/-- Variable weight assignment $(p_1, p_1, p_2, p_2)$ on `Fin 4` associated with $P = (p_1, p_2)$.
-/
def varWeight (P : WeightVec) : Fin 4 → ℕ := ![P.p1, P.p1, P.p2, P.p2]

theorem varWeight_def (P : WeightVec) : varWeight P = ![P.p1, P.p1, P.p2, P.p2] := by rfl
@[simp, grind =] theorem varWeight_zero (P : WeightVec) : varWeight P 0 = P.p1 := by rfl
@[simp, grind =] theorem varWeight_one (P : WeightVec) : varWeight P 1 = P.p1 := by rfl
@[simp, grind =] theorem varWeight_two (P : WeightVec) : varWeight P 2 = P.p2 := by rfl
@[simp, grind =] theorem varWeight_three (P : WeightVec) : varWeight P 3 = P.p2 := by rfl

@[simp, grind =] theorem varWeight_conjVar (P : WeightVec) (i : Fin 4) :
    varWeight P (conjVar i) = varWeight P i := by fin_cases i <;> simp

theorem varWeight_pos (P : WeightVec) (i : Fin 4) : 0 < varWeight P i := by
  fin_cases i <;> simp [P.hp1, P.hp2]

/-- Linear weight function $\ell_P(w_1, w_2) = p_1 w_1 + p_2 w_2$ on $\mathbb{N}^2$. -/
def radialWeight (P : WeightVec) (w : ℕ × ℕ) : ℕ := P.p1 * w.1 + P.p2 * w.2

theorem radialWeight_def (P : WeightVec) (w : ℕ × ℕ) :
    radialWeight P w = P.p1 * w.1 + P.p2 * w.2 := by rfl
@[simp, grind =] theorem radialWeight_zero (P : WeightVec) : radialWeight P (0, 0) = 0 := by
  simp [radialWeight_def]

/-- Radial degree $\mathrm{rdeg}_P(M_{\nu, \mu}) = p_1 (\nu_1 + \mu_1) + p_2 (\nu_2 + \mu_2)$ of a
mixed monomial exponent $m \in \mathbb{N}^4$. -/
def monomialRadialDeg (P : WeightVec) (m : Fin 4 →₀ ℕ) : ℕ :=
  radialWeight P (radialExp m)

theorem monomialRadialDeg_def (P : WeightVec) (m : Fin 4 →₀ ℕ) :
    monomialRadialDeg P m = radialWeight P (radialExp m) := by rfl
@[simp, grind =] theorem monomialRadialDeg_zero (P : WeightVec) : monomialRadialDeg P 0 = 0 := by
  simp [monomialRadialDeg_def]

@[simp, grind =] theorem monomialRadialDeg_add (P : WeightVec) (m₁ m₂ : Fin 4 →₀ ℕ) :
    monomialRadialDeg P (m₁ + m₂) = monomialRadialDeg P m₁ + monomialRadialDeg P m₂ := by
  simp only [monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd,
    Finsupp.add_apply]; ring

@[simp, grind =] theorem monomialRadialDeg_single (P : WeightVec) (i : Fin 4) (n : ℕ) :
    monomialRadialDeg P (Finsupp.single i n) = n * varWeight P i := by
  fin_cases i <;> simp [monomialRadialDeg_def, radialWeight_def, radialExp_def] <;> ring

private theorem monomialRadialDeg_conjExp (P : WeightVec) (m : Fin 4 →₀ ℕ) :
    monomialRadialDeg P (conjExp m) = monomialRadialDeg P m := by
  rw [monomialRadialDeg_def, radialExp_conjExp, ← monomialRadialDeg_def]

theorem weight_varWeight_eq_monomialRadialDeg (P : WeightVec) (m : Fin 4 →₀ ℕ) :
    Finsupp.weight (varWeight P) m = monomialRadialDeg P m := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype]
  · rw [Fin.sum_univ_four]
    simp only [smul_eq_mul, varWeight_zero, varWeight_one, varWeight_two, varWeight_three,
      monomialRadialDeg_def, radialWeight_def, radialExp_fst, radialExp_snd]; ring
  · intro i; exact zero_smul ℕ (varWeight P i)

/-! ### Minimal radial degree, weighted homogeneous parts, and face functions -/

/-- Minimal radial degree $d(P; f) \in \mathbb{N} \cup \{\top\}$ of a mixed polynomial $f$ with
respect to $P$, taking value $\top$ at $f = 0$. -/
def minRadialDeg (P : WeightVec) (f : MixedPolynomial) : WithTop ℕ :=
  (radialSupport f).inf fun w ↦ (radialWeight P w : WithTop ℕ)

theorem minRadialDeg_def (P : WeightVec) (f : MixedPolynomial) :
    minRadialDeg P f = (radialSupport f).inf fun w ↦ (radialWeight P w : WithTop ℕ) := by rfl
@[simp, grind =] theorem minRadialDeg_zero (P : WeightVec) : minRadialDeg P 0 = ⊤ := by
  simp [minRadialDeg_def]

/-- Natural-valued minimal radial degree of $f$ with respect to $P$ (defaulting to $0$ when
$f = 0$). -/
def minRadialDegNat (P : WeightVec) (f : MixedPolynomial) : ℕ :=
  if hf : (radialSupport f).Nonempty then (radialSupport f).inf' hf (radialWeight P) else 0

theorem minRadialDegNat_def (P : WeightVec) (f : MixedPolynomial) :
    minRadialDegNat P f =
      if hf : (radialSupport f).Nonempty then (radialSupport f).inf' hf (radialWeight P) else 0 :=
  by rfl
@[simp, grind =] theorem minRadialDegNat_zero (P : WeightVec) : minRadialDegNat P 0 = 0 := by
  simp [minRadialDegNat_def]

theorem minRadialDegNat_le_of_mem_radialSupport {P : WeightVec} {f : MixedPolynomial} {w : ℕ × ℕ}
    (hw : w ∈ radialSupport f) : minRadialDegNat P f ≤ radialWeight P w := by
  have hne : (radialSupport f).Nonempty := ⟨w, hw⟩
  rw [minRadialDegNat_def]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le (radialWeight P) hw

theorem exists_mem_radialSupport_eq_minRadialDegNat {P : WeightVec} {f : MixedPolynomial}
    (hf : f ≠ 0) : ∃ w ∈ radialSupport f, radialWeight P w = minRadialDegNat P f := by
  have hne : (radialSupport f).Nonempty := radialSupport_nonempty_iff.mpr hf
  rw [minRadialDegNat_def]; simp only [hne, ↓reduceDIte]
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hne (radialWeight P)
  exact ⟨w, hw, heq.symm⟩

theorem minRadialDeg_of_ne_zero {f : MixedPolynomial} (hf : f ≠ 0) (P : WeightVec) :
    minRadialDeg P f = (minRadialDegNat P f : WithTop ℕ) := by
  apply le_antisymm
  · obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hf (P := P)
    rw [← heq]; exact Finset.inf_le hw
  · refine Finset.le_inf fun w hw ↦ ?_; exact_mod_cast minRadialDegNat_le_of_mem_radialSupport hw

@[simp, grind =] theorem minRadialDeg_eq_top_iff {P : WeightVec} {f : MixedPolynomial} :
    minRadialDeg P f = ⊤ ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hf; rw [minRadialDeg_of_ne_zero hf] at h; exact WithTop.coe_ne_top h

theorem minRadialDeg_ne_top_iff {P : WeightVec} {f : MixedPolynomial} :
    minRadialDeg P f ≠ ⊤ ↔ f ≠ 0 := minRadialDeg_eq_top_iff.not

theorem minRadialDeg_le_of_mem_support {P : WeightVec} {f : MixedPolynomial} {m : Fin 4 →₀ ℕ}
    (hm : m ∈ f.support) : minRadialDeg P f ≤ (monomialRadialDeg P m : WithTop ℕ) := by
  rw [monomialRadialDeg_def]; exact Finset.inf_le (mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)

@[simp, grind =] theorem minRadialDeg_neg (P : WeightVec) (f : MixedPolynomial) :
    minRadialDeg P (-f) = minRadialDeg P f := by simp [minRadialDeg_def]
@[simp, grind =] theorem minRadialDegNat_neg (P : WeightVec) (f : MixedPolynomial) :
    minRadialDegNat P (-f) = minRadialDegNat P f := by simp [minRadialDegNat_def]
@[simp, grind =] theorem minRadialDeg_conjMixed (P : WeightVec) (f : MixedPolynomial) :
    minRadialDeg P (conjMixed f) = minRadialDeg P f := by simp [minRadialDeg_def]
@[simp, grind =] theorem minRadialDegNat_conjMixed (P : WeightVec) (f : MixedPolynomial) :
    minRadialDegNat P (conjMixed f) = minRadialDegNat P f := by simp [minRadialDegNat_def]

/-- The radially weighted homogeneous component $f_{(d, P)}$ of $f$ of radial degree $d$ with
respect to $P$. -/
noncomputable def homogPart (P : WeightVec) (d : ℕ) (f : MixedPolynomial) : MixedPolynomial :=
  MvPolynomial.weightedHomogeneousComponent (varWeight P) d f

theorem homogPart_def (P : WeightVec) (d : ℕ) (f : MixedPolynomial) :
    homogPart P d f = MvPolynomial.weightedHomogeneousComponent (varWeight P) d f := by rfl

@[simp, grind =] theorem coeff_homogPart (P : WeightVec) (d : ℕ) (f : MixedPolynomial)
    (m : Fin 4 →₀ ℕ) :
    (homogPart P d f).coeff m = if monomialRadialDeg P m = d then f.coeff m else 0 := by
  rw [homogPart_def, MvPolynomial.coeff_weightedHomogeneousComponent,
    weight_varWeight_eq_monomialRadialDeg]

theorem mem_support_homogPart_iff {P : WeightVec} {d : ℕ} {f : MixedPolynomial} {m : Fin 4 →₀ ℕ} :
    m ∈ (homogPart P d f).support ↔ m ∈ f.support ∧ monomialRadialDeg P m = d := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_homogPart]
  split_ifs with h <;> simp [h]

@[simp, grind =] theorem homogPart_zero (P : WeightVec) (d : ℕ) : homogPart P d 0 = 0 := map_zero _
@[simp, grind =] theorem homogPart_add (P : WeightVec) (d : ℕ) (f g : MixedPolynomial) :
    homogPart P d (f + g) = homogPart P d f + homogPart P d g := map_add _ f g
@[simp, grind =] theorem homogPart_sub (P : WeightVec) (d : ℕ) (f g : MixedPolynomial) :
    homogPart P d (f - g) = homogPart P d f - homogPart P d g := map_sub _ f g
@[simp, grind =] theorem homogPart_neg (P : WeightVec) (d : ℕ) (f : MixedPolynomial) :
    homogPart P d (-f) = -homogPart P d f := map_neg _ f
@[simp, grind =] theorem homogPart_smul (P : WeightVec) (d : ℕ) (c : ℂ) (f : MixedPolynomial) :
    homogPart P d (c • f) = c • homogPart P d f := map_smul _ c f

@[simp, grind =] theorem homogPart_C_mul (P : WeightVec) (d : ℕ) (c : ℂ) (f : MixedPolynomial) :
    homogPart P d (MvPolynomial.C c * f) = MvPolynomial.C c * homogPart P d f := by
  ext m; rw [coeff_homogPart, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_homogPart]
  split_ifs <;> simp

@[simp, grind =] theorem homogPart_homogPart (P : WeightVec) (d₁ d₂ : ℕ) (f : MixedPolynomial) :
    homogPart P d₁ (homogPart P d₂ f) = if d₂ = d₁ then homogPart P d₂ f else 0 := by
  ext m; rw [coeff_homogPart, coeff_homogPart]; split_ifs with h1 h2 h2 <;> simp_all

@[simp, grind =] theorem homogPart_conjMixed (P : WeightVec) (d : ℕ) (f : MixedPolynomial) :
    homogPart P d (conjMixed f) = conjMixed (homogPart P d f) := by
  ext m; rw [coeff_homogPart, coeff_conjMixed, coeff_conjMixed, coeff_homogPart,
    monomialRadialDeg_conjExp]; split_ifs <;> simp

theorem homogPart_eq_zero_of_lt {P : WeightVec} {d : ℕ} {f : MixedPolynomial}
    (h : (d : WithTop ℕ) < minRadialDeg P f) : homogPart P d f = 0 := by
  ext m; rw [coeff_homogPart]
  split_ifs with hm; swap; · simp
  simp only [AddMonoidAlgebra.coeff_zero]; by_contra hne
  exact not_le_of_gt h (hm ▸ minRadialDeg_le_of_mem_support (MvPolynomial.mem_support_iff.mpr hne))

theorem sum_homogPart_eq_self (P : WeightVec) (f : MixedPolynomial) :
    ∑ d ∈ f.support.image (monomialRadialDeg P), homogPart P d f = f := by
  ext m; rw [MvPolynomial.coeff_sum]; simp only [coeff_homogPart]
  by_cases hm : m ∈ f.support
  · simp [Finset.mem_image_of_mem (monomialRadialDeg P) hm]
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

/-- Real weighted scaling law for $f_{(d, P)}$: evaluating at $(r^{p_1} u, r^{p_2} v)$ scales the
value by $r^d$ for every $r \in \mathbb{R}$. -/
theorem evalMixed_homogPart_scale (P : WeightVec) (d : ℕ) (f : MixedPolynomial)
    (r : ℝ) (u v : ℂ) :
    evalMixed (homogPart P d f) (mkC2 ((r : ℂ) ^ P.p1 * u) ((r : ℂ) ^ P.p2 * v)) =
      (r : ℂ) ^ d * evalMixed (homogPart P d f) (mkC2 u v) := by
  have hhom : (homogPart P d f).IsWeightedHomogeneous (varWeight P) d :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d f
  have hassign : evalAssign (mkC2 ((r : ℂ) ^ P.p1 * u) ((r : ℂ) ^ P.p2 * v)) =
      fun i ↦ (r : ℂ) ^ varWeight P i * evalAssign (mkC2 u v) i := by
    ext i; fin_cases i <;> simp
  rw [evalMixed_def, evalMixed_def, hassign, ← MvPolynomial.coe_aeval_eq_eval,
    ← MvPolynomial.coe_aeval_eq_eval]
  exact hhom.aeval_pow_mul (r : ℂ) (evalAssign (mkC2 u v))

/-- The $P$-face function $f_P$ of a mixed polynomial $f$, collecting all monomials of minimal
radial degree $d(P; f)$ (and equal to $0$ when $f = 0$). -/
noncomputable def faceFunction (P : WeightVec) (f : MixedPolynomial) : MixedPolynomial :=
  homogPart P (minRadialDegNat P f) f

theorem faceFunction_eq_homogPart (P : WeightVec) (f : MixedPolynomial) :
    faceFunction P f = homogPart P (minRadialDegNat P f) f := by rfl

theorem faceFunction_def (P : WeightVec) (f : MixedPolynomial) :
    faceFunction P f = if f = 0 then 0 else homogPart P (minRadialDegNat P f) f := by
  split_ifs with hf <;> simp [faceFunction_eq_homogPart, hf]

@[simp, grind =] theorem faceFunction_zero (P : WeightVec) : faceFunction P 0 = 0 := by
  simp [faceFunction_eq_homogPart]

@[simp, grind =] theorem coeff_faceFunction (P : WeightVec) (f : MixedPolynomial)
    (m : Fin 4 →₀ ℕ) :
    (faceFunction P f).coeff m =
      if monomialRadialDeg P m = minRadialDegNat P f then f.coeff m else 0 :=
  coeff_homogPart P (minRadialDegNat P f) f m

@[simp, grind =] theorem faceFunction_eq_zero_iff {P : WeightVec} {f : MixedPolynomial} :
    faceFunction P f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hf
  obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hf (P := P)
  obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
  have hc : (faceFunction P f).coeff m = 0 := by simp [h]
  rw [coeff_faceFunction, monomialRadialDeg_def] at hc; simp only [heq, ↓reduceIte] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

@[simp, grind =] theorem minRadialDeg_faceFunction (P : WeightVec) (f : MixedPolynomial) :
    minRadialDeg P (faceFunction P f) = minRadialDeg P f := by
  by_cases hf : f = 0
  · simp [hf]
  · have hff : faceFunction P f ≠ 0 := faceFunction_eq_zero_iff.not.mpr hf
    rw [minRadialDeg_of_ne_zero hff, minRadialDeg_of_ne_zero hf]; congr 1; apply le_antisymm
    · obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hf (P := P)
      obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
      have hm' : m ∈ (faceFunction P f).support := by
        rw [faceFunction_eq_homogPart, mem_support_homogPart_iff]; exact ⟨hm, heq⟩
      have hle := minRadialDegNat_le_of_mem_radialSupport (P := P)
        (mem_radialSupport_iff.mpr ⟨m, hm', rfl⟩)
      rwa [heq] at hle
    · obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hff (P := P)
      obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
      rw [faceFunction_eq_homogPart, mem_support_homogPart_iff] at hm
      rw [← heq, ← monomialRadialDeg_def, hm.2]

@[simp, grind =] theorem minRadialDegNat_faceFunction (P : WeightVec) (f : MixedPolynomial) :
    minRadialDegNat P (faceFunction P f) = minRadialDegNat P f := by
  by_cases hf : f = 0
  · simp [hf]
  · have hff : faceFunction P f ≠ 0 := faceFunction_eq_zero_iff.not.mpr hf
    have h := minRadialDeg_faceFunction P f
    rw [minRadialDeg_of_ne_zero hff, minRadialDeg_of_ne_zero hf] at h; exact_mod_cast h

@[simp, grind =] theorem faceFunction_faceFunction (P : WeightVec) (f : MixedPolynomial) :
    faceFunction P (faceFunction P f) = faceFunction P f := by
  rw [faceFunction_eq_homogPart, minRadialDegNat_faceFunction, faceFunction_eq_homogPart,
    homogPart_homogPart]; simp

theorem faceFunction_eq_of_slope_eq {P Q : WeightVec} (h : P.slope = Q.slope)
    (f : MixedPolynomial) : faceFunction P f = faceFunction Q f := by
  by_cases hf : f = 0; · simp [hf]
  have hmul : P.p1 * Q.p2 = Q.p1 * P.p2 := WeightVec.slope_eq_iff.mp h
  have hrel (w : ℕ × ℕ) : Q.p2 * radialWeight P w = P.p2 * radialWeight Q w := by
    simp only [radialWeight_def]; linear_combination w.1 * hmul
  have hle_iff (w₁ w₂ : ℕ × ℕ) :
      radialWeight P w₁ ≤ radialWeight P w₂ ↔ radialWeight Q w₁ ≤ radialWeight Q w₂ := by
    constructor <;> intro hle
    · have h1 := Nat.mul_le_mul_left Q.p2 hle
      rw [hrel w₁, hrel w₂] at h1; exact Nat.le_of_mul_le_mul_left h1 P.hp2
    · have h1 := Nat.mul_le_mul_left P.p2 hle
      rw [← hrel w₁, ← hrel w₂] at h1; exact Nat.le_of_mul_le_mul_left h1 Q.hp2
  ext m; rw [coeff_faceFunction, coeff_faceFunction]
  by_cases hm : m ∈ f.support
  · have hw : radialExp m ∈ radialSupport f := mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩
    obtain ⟨wP, hwP, heqP⟩ := exists_mem_radialSupport_eq_minRadialDegNat hf (P := P)
    obtain ⟨wQ, hwQ, heqQ⟩ := exists_mem_radialSupport_eq_minRadialDegNat hf (P := Q)
    have hmin_iff : monomialRadialDeg P m = minRadialDegNat P f ↔
        monomialRadialDeg Q m = minRadialDegNat Q f := by
      simp only [monomialRadialDeg_def]; constructor <;> intro heq
      · refine le_antisymm ?_ (minRadialDegNat_le_of_mem_radialSupport hw)
        rw [← heqQ, ← hle_iff, heq]; exact minRadialDegNat_le_of_mem_radialSupport hwQ
      · refine le_antisymm ?_ (minRadialDegNat_le_of_mem_radialSupport hw)
        rw [← heqP, hle_iff, heq]; exact minRadialDegNat_le_of_mem_radialSupport hwP
    split_ifs with h1 h2 <;> simp_all
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

@[simp, grind =] theorem faceFunction_toPrim (P : WeightVec) (f : MixedPolynomial) :
    faceFunction P.toPrim f = faceFunction P f :=
  faceFunction_eq_of_slope_eq P.slope_toPrim f

@[simp, grind =] theorem faceFunction_neg (P : WeightVec) (f : MixedPolynomial) :
    faceFunction P (-f) = -faceFunction P f := by
  rw [faceFunction_eq_homogPart, minRadialDegNat_neg, homogPart_neg, ← faceFunction_eq_homogPart]

@[simp, grind =] theorem faceFunction_conjMixed (P : WeightVec) (f : MixedPolynomial) :
    faceFunction P (conjMixed f) = conjMixed (faceFunction P f) := by
  rw [faceFunction_eq_homogPart, minRadialDegNat_conjMixed, homogPart_conjMixed,
    ← faceFunction_eq_homogPart]

theorem faceFunction_C_mul (P : WeightVec) (c : ℂ) (f : MixedPolynomial) :
    faceFunction P (MvPolynomial.C c * f) = MvPolynomial.C c * faceFunction P f := by
  by_cases hc : c = 0
  · simp [hc]
  · have hd : minRadialDegNat P (MvPolynomial.C c * f) = minRadialDegNat P f := by
      simp [minRadialDegNat_def, radialSupport_C_mul hc]
    rw [faceFunction_eq_homogPart, hd, homogPart_C_mul, ← faceFunction_eq_homogPart]

theorem evalMixed_faceFunction_scale (P : WeightVec) (f : MixedPolynomial) (r : ℝ) (u v : ℂ) :
    evalMixed (faceFunction P f) (mkC2 ((r : ℂ) ^ P.p1 * u) ((r : ℂ) ^ P.p2 * v)) =
      (r : ℂ) ^ minRadialDegNat P f * evalMixed (faceFunction P f) (mkC2 u v) :=
  evalMixed_homogPart_scale P (minRadialDegNat P f) f r u v

private theorem homogPart_minRadialDegNat_add_mul (P : WeightVec) (f g : MixedPolynomial) :
    homogPart P (minRadialDegNat P f + minRadialDegNat P g) (f * g) =
      faceFunction P f * faceFunction P g := by
  ext m; rw [coeff_homogPart, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [coeff_faceFunction, coeff_faceFunction]
    by_cases h0 : f.coeff x.1 * g.coeff x.2 = 0; · split_ifs <;> simp [h0]
    have hx1 := minRadialDegNat_le_of_mem_radialSupport (P := P)
      (mem_radialSupport_iff.mpr ⟨x.1, MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h0),
        rfl⟩)
    have hx2 := minRadialDegNat_le_of_mem_radialSupport (P := P)
      (mem_radialSupport_iff.mpr ⟨x.2, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h0),
        rfl⟩)
    rw [← monomialRadialDeg_def] at hx1 hx2
    have hsum : monomialRadialDeg P x.1 + monomialRadialDeg P x.2 =
        minRadialDegNat P f + minRadialDegNat P g := by
      rw [← monomialRadialDeg_add, Finset.mem_antidiagonal.mp hx, hm]
    simp [show monomialRadialDeg P x.1 = minRadialDegNat P f by omega,
      show monomialRadialDeg P x.2 = minRadialDegNat P g by omega]
  · symm; refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_faceFunction, coeff_faceFunction]
    have hsum : monomialRadialDeg P x.1 + monomialRadialDeg P x.2 = monomialRadialDeg P m := by
      rw [← monomialRadialDeg_add, Finset.mem_antidiagonal.mp hx]
    split_ifs with h1 h2 <;> simp_all

@[simp, grind =] theorem minRadialDeg_mul (P : WeightVec) (f g : MixedPolynomial) :
    minRadialDeg P (f * g) = minRadialDeg P f + minRadialDeg P g := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  rw [minRadialDeg_of_ne_zero hf, minRadialDeg_of_ne_zero hg, ← Nat.cast_add]
  apply le_antisymm
  · have hprod_ne : faceFunction P f * faceFunction P g ≠ 0 :=
      mul_ne_zero (faceFunction_eq_zero_iff.not.mpr hf) (faceFunction_eq_zero_iff.not.mpr hg)
    rw [← homogPart_minRadialDegNat_add_mul P f g] at hprod_ne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
    rw [mem_support_homogPart_iff] at hm; exact hm.2 ▸ minRadialDeg_le_of_mem_support hm.1
  · refine Finset.le_inf fun w hw ↦ ?_
    obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hx1 := minRadialDegNat_le_of_mem_radialSupport (P := P)
      (mem_radialSupport_iff.mpr ⟨x.1, MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne),
        rfl⟩)
    have hx2 := minRadialDegNat_le_of_mem_radialSupport (P := P)
      (mem_radialSupport_iff.mpr ⟨x.2, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne),
        rfl⟩)
    rw [← monomialRadialDeg_def] at hx1 hx2
    have hsum : monomialRadialDeg P x.1 + monomialRadialDeg P x.2 = radialWeight P (radialExp m) :=
      by rw [← monomialRadialDeg_add, Finset.mem_antidiagonal.mp hx, monomialRadialDeg_def]
    exact_mod_cast (by omega : minRadialDegNat P f + minRadialDegNat P g ≤ _)

@[simp, grind =] theorem faceFunction_mul (P : WeightVec) (f g : MixedPolynomial) :
    faceFunction P (f * g) = faceFunction P f * faceFunction P g := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  have hdeg := minRadialDeg_mul P f g
  rw [minRadialDeg_of_ne_zero hfg, minRadialDeg_of_ne_zero hf, minRadialDeg_of_ne_zero hg,
    ← Nat.cast_add] at hdeg
  have hdeg' : minRadialDegNat P (f * g) = minRadialDegNat P f + minRadialDegNat P g := by
    exact_mod_cast hdeg
  rw [faceFunction_eq_homogPart, hdeg', homogPart_minRadialDegNat_add_mul]

theorem min_le_minRadialDeg_add (P : WeightVec) (f g : MixedPolynomial) :
    min (minRadialDeg P f) (minRadialDeg P g) ≤ minRadialDeg P (f + g) := by
  refine Finset.le_inf fun w hw ↦ ?_
  obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmf | hmg
  · exact le_trans (min_le_left _ _) (minRadialDeg_le_of_mem_support hmf)
  · exact le_trans (min_le_right _ _) (minRadialDeg_le_of_mem_support hmg)

theorem minRadialDeg_add_of_lt {P : WeightVec} {f g : MixedPolynomial}
    (h : minRadialDeg P f < minRadialDeg P g) :
    minRadialDeg P (f + g) = minRadialDeg P f := by
  have hf : f ≠ 0 := minRadialDeg_ne_top_iff.mp (ne_top_of_lt h)
  rw [minRadialDeg_of_ne_zero hf] at h ⊢
  have hne : homogPart P (minRadialDegNat P f) (f + g) ≠ 0 := by
    rw [homogPart_add, homogPart_eq_zero_of_lt h, add_zero, ← faceFunction_eq_homogPart]
    exact faceFunction_eq_zero_iff.not.mpr hf
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
  rw [mem_support_homogPart_iff] at hm
  apply le_antisymm
  · have hle := minRadialDeg_le_of_mem_support (P := P) hm.1; rwa [hm.2] at hle
  · have hmin := min_le_minRadialDeg_add P f g
    rwa [minRadialDeg_of_ne_zero hf, min_eq_left h.le] at hmin

theorem faceFunction_add_of_lt {P : WeightVec} {f g : MixedPolynomial}
    (h : minRadialDeg P f < minRadialDeg P g) :
    faceFunction P (f + g) = faceFunction P f := by
  have hf : f ≠ 0 := minRadialDeg_ne_top_iff.mp (ne_top_of_lt h)
  have hdeg := minRadialDeg_add_of_lt h
  have hfg : f + g ≠ 0 := minRadialDeg_ne_top_iff.mp (hdeg ▸ minRadialDeg_ne_top_iff.mpr hf)
  rw [minRadialDeg_of_ne_zero hfg, minRadialDeg_of_ne_zero hf] at hdeg
  have hdeg' : minRadialDegNat P (f + g) = minRadialDegNat P f := by exact_mod_cast hdeg
  have hlt_g : (minRadialDegNat P f : WithTop ℕ) < minRadialDeg P g := by
    rwa [← minRadialDeg_of_ne_zero hf]
  rw [faceFunction_eq_homogPart, hdeg', homogPart_add, homogPart_eq_zero_of_lt hlt_g, add_zero,
    ← faceFunction_eq_homogPart]

theorem minRadialDeg_add_of_gt {P : WeightVec} {f g : MixedPolynomial}
    (h : minRadialDeg P g < minRadialDeg P f) : minRadialDeg P (f + g) = minRadialDeg P g := by
  rw [add_comm]; exact minRadialDeg_add_of_lt h

theorem faceFunction_add_of_gt {P : WeightVec} {f g : MixedPolynomial}
    (h : minRadialDeg P g < minRadialDeg P f) : faceFunction P (f + g) = faceFunction P g := by
  rw [add_comm]; exact faceFunction_add_of_lt h

theorem minRadialDeg_add_of_eq {P : WeightVec} {f g : MixedPolynomial}
    (heq : minRadialDeg P f = minRadialDeg P g) (hne : faceFunction P f + faceFunction P g ≠ 0) :
    minRadialDeg P (f + g) = minRadialDeg P f := by
  have hf : f ≠ 0 := fun hf0 ↦ hne <| by
    have hg0 : g = 0 := minRadialDeg_eq_top_iff.mp (heq.symm.trans (by simp [hf0]))
    simp [hf0, hg0]
  have hg : g ≠ 0 := minRadialDeg_ne_top_iff.mp (heq ▸ minRadialDeg_ne_top_iff.mpr hf)
  have hd : minRadialDegNat P f = minRadialDegNat P g := by
    have h1 := heq; rw [minRadialDeg_of_ne_zero hf, minRadialDeg_of_ne_zero hg] at h1
    exact_mod_cast h1
  have hhom : homogPart P (minRadialDegNat P f) (f + g) ≠ 0 := by
    rw [homogPart_add, ← faceFunction_eq_homogPart, hd, ← faceFunction_eq_homogPart]; exact hne
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hhom
  rw [mem_support_homogPart_iff] at hm
  apply le_antisymm
  · rw [minRadialDeg_of_ne_zero hf]
    have hle := minRadialDeg_le_of_mem_support (P := P) hm.1; rwa [hm.2] at hle
  · have hmin := min_le_minRadialDeg_add P f g; rwa [← heq, min_self] at hmin

theorem faceFunction_add_of_eq {P : WeightVec} {f g : MixedPolynomial}
    (heq : minRadialDeg P f = minRadialDeg P g) (hne : faceFunction P f + faceFunction P g ≠ 0) :
    faceFunction P (f + g) = faceFunction P f + faceFunction P g := by
  have hf : f ≠ 0 := fun hf0 ↦ hne <| by
    have hg0 : g = 0 := minRadialDeg_eq_top_iff.mp (heq.symm.trans (by simp [hf0]))
    simp [hf0, hg0]
  have hg : g ≠ 0 := minRadialDeg_ne_top_iff.mp (heq ▸ minRadialDeg_ne_top_iff.mpr hf)
  have hdeg := minRadialDeg_add_of_eq heq hne
  have hfg : f + g ≠ 0 := minRadialDeg_ne_top_iff.mp (hdeg ▸ minRadialDeg_ne_top_iff.mpr hf)
  have hd_fg : minRadialDegNat P (f + g) = minRadialDegNat P f := by
    rw [minRadialDeg_of_ne_zero hfg, minRadialDeg_of_ne_zero hf] at hdeg; exact_mod_cast hdeg
  have hd_g : minRadialDegNat P f = minRadialDegNat P g := by
    rw [minRadialDeg_of_ne_zero hf, minRadialDeg_of_ne_zero hg] at heq; exact_mod_cast heq
  rw [faceFunction_eq_homogPart, hd_fg, homogPart_add, ← faceFunction_eq_homogPart, hd_g,
    ← faceFunction_eq_homogPart]

theorem min_le_minRadialDeg_sub (P : WeightVec) (f g : MixedPolynomial) :
    min (minRadialDeg P f) (minRadialDeg P g) ≤ minRadialDeg P (f - g) := by
  rw [sub_eq_add_neg, ← minRadialDeg_neg P g]; exact min_le_minRadialDeg_add P f (-g)

theorem minRadialDeg_sub_of_lt {P : WeightVec} {f g : MixedPolynomial}
    (h : minRadialDeg P f < minRadialDeg P g) : minRadialDeg P (f - g) = minRadialDeg P f := by
  rw [sub_eq_add_neg]; exact minRadialDeg_add_of_lt (by simpa using h)

theorem faceFunction_sub_of_lt {P : WeightVec} {f g : MixedPolynomial}
    (h : minRadialDeg P f < minRadialDeg P g) : faceFunction P (f - g) = faceFunction P f := by
  rw [sub_eq_add_neg]; exact faceFunction_add_of_lt (by simpa using h)

theorem minRadialDeg_sub_of_gt {P : WeightVec} {f g : MixedPolynomial}
    (h : minRadialDeg P g < minRadialDeg P f) : minRadialDeg P (f - g) = minRadialDeg P g := by
  rw [sub_eq_add_neg, ← minRadialDeg_neg P g]; exact minRadialDeg_add_of_gt (by simpa using h)

theorem faceFunction_sub_of_gt {P : WeightVec} {f g : MixedPolynomial}
    (h : minRadialDeg P g < minRadialDeg P f) : faceFunction P (f - g) = -faceFunction P g := by
  rw [sub_eq_add_neg, faceFunction_add_of_gt (by simpa using h), faceFunction_neg]

theorem minRadialDeg_sub_of_eq {P : WeightVec} {f g : MixedPolynomial}
    (heq : minRadialDeg P f = minRadialDeg P g) (hne : faceFunction P f - faceFunction P g ≠ 0) :
    minRadialDeg P (f - g) = minRadialDeg P f := by
  rw [sub_eq_add_neg]
  exact minRadialDeg_add_of_eq (by simpa using heq) (by rwa [faceFunction_neg, ← sub_eq_add_neg])

theorem faceFunction_sub_of_eq {P : WeightVec} {f g : MixedPolynomial}
    (heq : minRadialDeg P f = minRadialDeg P g) (hne : faceFunction P f - faceFunction P g ≠ 0) :
    faceFunction P (f - g) = faceFunction P f - faceFunction P g := by
  rw [sub_eq_add_neg, faceFunction_add_of_eq (by simpa using heq)
    (by rwa [faceFunction_neg, ← sub_eq_add_neg]), faceFunction_neg, ← sub_eq_add_neg]

/-- A mixed polynomial $f$ is radially weighted homogeneous of radial degree $d$ with respect to $P$
if $f_{(d, P)} = f$. -/
def IsRadiallyWeightedHomogeneousOf (P : WeightVec) (d : ℕ) (f : MixedPolynomial) : Prop :=
  homogPart P d f = f

theorem isRadiallyWeightedHomogeneousOf_def (P : WeightVec) (d : ℕ) (f : MixedPolynomial) :
    IsRadiallyWeightedHomogeneousOf P d f ↔ homogPart P d f = f := by rfl

/-- A mixed polynomial $f$ is radially weighted homogeneous of radial type if $f_P = f$ for some
positive weight vector $P$. -/
def IsRadiallyWeightedHomogeneous (f : MixedPolynomial) : Prop :=
  ∃ P : WeightVec, faceFunction P f = f

theorem isRadiallyWeightedHomogeneous_def (f : MixedPolynomial) :
    IsRadiallyWeightedHomogeneous f ↔ ∃ P : WeightVec, faceFunction P f = f := by rfl

theorem isRadiallyWeightedHomogeneousOf_faceFunction (P : WeightVec) (f : MixedPolynomial) :
    IsRadiallyWeightedHomogeneousOf P (minRadialDegNat P f) (faceFunction P f) := by
  rw [isRadiallyWeightedHomogeneousOf_def, faceFunction_eq_homogPart, homogPart_homogPart]; simp

theorem isRadiallyWeightedHomogeneous_faceFunction (P : WeightVec) (f : MixedPolynomial) :
    IsRadiallyWeightedHomogeneous (faceFunction P f) := ⟨P, faceFunction_faceFunction P f⟩

/-! ### Commutation of Wirtinger partial derivatives with `homogPart` and `faceFunction` -/

/-- Formal Wirtinger differentiation $\partial_i$ shifts radial degree by `varWeight P i`:
$\partial_i (f_{(d, P)}) = (\partial_i f)_{(d - w_i, P)}$ when $w_i \le d$, and $0$ otherwise. -/
theorem pderiv_homogPart (P : WeightVec) (d : ℕ) (i : Fin 4) (f : MixedPolynomial) :
    MvPolynomial.pderiv i (homogPart P d f) =
      if varWeight P i ≤ d then homogPart P (d - varWeight P i) (MvPolynomial.pderiv i f) else 0 :=
  by
  ext m
  rw [MvPolynomial.coeff_pderiv, coeff_homogPart, monomialRadialDeg_add, monomialRadialDeg_single,
    one_mul]
  split_ifs with h1 h2
  · rw [coeff_homogPart, MvPolynomial.coeff_pderiv]
    simp [show monomialRadialDeg P m = d - varWeight P i by omega]
  · exfalso; omega
  · rw [coeff_homogPart]; simp [show monomialRadialDeg P m ≠ d - varWeight P i by omega]
  · simp

/-- Lower bound on the minimal radial degree of a Wirtinger partial derivative:
$d(P; f) \le d(P; \partial_i f) + w_i$. -/
theorem minRadialDeg_le_pderiv_add (P : WeightVec) (i : Fin 4) (f : MixedPolynomial) :
    minRadialDeg P f ≤ minRadialDeg P (MvPolynomial.pderiv i f) + (varWeight P i : WithTop ℕ) := by
  by_cases hp : MvPolynomial.pderiv i f = 0; · simp [hp]
  rw [minRadialDeg_of_ne_zero hp, ← Nat.cast_add]
  obtain ⟨w, hw, heq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hp (P := P)
  obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hdeg : monomialRadialDeg P (m + Finsupp.single i 1) =
      minRadialDegNat P (MvPolynomial.pderiv i f) + varWeight P i := by
    rw [monomialRadialDeg_add, monomialRadialDeg_single, one_mul, monomialRadialDeg_def, heq]
  have hle := minRadialDeg_le_of_mem_support (P := P) hmem; rwa [hdeg] at hle

/-- For $f \neq 0$, the Wirtinger derivative $\partial_i (f_P)$ is nonzero if and only if
$d(P; \partial_i f) + w_i = d(P; f)$. -/
theorem pderiv_faceFunction_ne_zero_iff {P : WeightVec} {i : Fin 4} {f : MixedPolynomial}
    (hf : f ≠ 0) :
    MvPolynomial.pderiv i (faceFunction P f) ≠ 0 ↔
      minRadialDeg P (MvPolynomial.pderiv i f) + (varWeight P i : WithTop ℕ) =
        minRadialDeg P f := by
  rw [faceFunction_eq_homogPart, pderiv_homogPart]; set d := minRadialDegNat P f
  constructor
  · intro hne
    have hle : varWeight P i ≤ d := by by_contra h; simp [h] at hne
    simp only [hle, ↓reduceIte] at hne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
    rw [mem_support_homogPart_iff] at hm
    apply le_antisymm _ (minRadialDeg_le_pderiv_add P i f)
    have h1 : minRadialDeg P (MvPolynomial.pderiv i f) ≤ ((d - varWeight P i : ℕ) : WithTop ℕ) :=
      hm.2 ▸ minRadialDeg_le_of_mem_support (P := P) hm.1
    have h2 : minRadialDeg P (MvPolynomial.pderiv i f) + (varWeight P i : WithTop ℕ) ≤
        ((d - varWeight P i : ℕ) : WithTop ℕ) + (varWeight P i : WithTop ℕ) :=
      add_comm (varWeight P i : WithTop ℕ) _ ▸
        add_comm (varWeight P i : WithTop ℕ) _ ▸ add_le_add_right h1 (varWeight P i : WithTop ℕ)
    rwa [← Nat.cast_add, Nat.sub_add_cancel hle, ← minRadialDeg_of_ne_zero hf] at h2
  · intro heq
    rw [minRadialDeg_of_ne_zero hf] at heq
    have hp : MvPolynomial.pderiv i f ≠ 0 := by intro hp0; simp [hp0] at heq
    rw [minRadialDeg_of_ne_zero hp, ← Nat.cast_add] at heq
    have heq' : minRadialDegNat P (MvPolynomial.pderiv i f) + varWeight P i = d := by
      exact_mod_cast heq
    simp only [show varWeight P i ≤ d by omega, ↓reduceIte,
      show d - varWeight P i = minRadialDegNat P (MvPolynomial.pderiv i f) by omega,
      ← faceFunction_eq_homogPart]
    exact faceFunction_eq_zero_iff.not.mpr hp

/-- When $\partial_i (f_P) \neq 0$, differentiation and taking the $P$-face function commute:
$\partial_i (f_P) = (\partial_i f)_P$. -/
theorem pderiv_faceFunction_eq_of_ne_zero {P : WeightVec} {i : Fin 4} {f : MixedPolynomial}
    (hne : MvPolynomial.pderiv i (faceFunction P f) ≠ 0) :
    MvPolynomial.pderiv i (faceFunction P f) = faceFunction P (MvPolynomial.pderiv i f) := by
  have hf : f ≠ 0 := by intro hf0; simp [hf0] at hne
  have heq := (pderiv_faceFunction_ne_zero_iff hf).mp hne
  have hp : MvPolynomial.pderiv i f ≠ 0 := by
    intro hp0; rw [hp0, minRadialDeg_zero, WithTop.top_add, minRadialDeg_of_ne_zero hf] at heq
    exact WithTop.top_ne_coe heq
  rw [minRadialDeg_of_ne_zero hf, minRadialDeg_of_ne_zero hp, ← Nat.cast_add] at heq
  have heq' : minRadialDegNat P (MvPolynomial.pderiv i f) + varWeight P i =
      minRadialDegNat P f := by exact_mod_cast heq
  rw [faceFunction_eq_homogPart, pderiv_homogPart]
  simp [show varWeight P i ≤ minRadialDegNat P f by omega,
    show minRadialDegNat P f - varWeight P i = minRadialDegNat P (MvPolynomial.pderiv i f) by omega,
    faceFunction_eq_homogPart]

/-- When $f \neq 0$ and $\partial_i (f_P) = 0$, the strict degree inequality
$d(P; f) < d(P; \partial_i f) + w_i$ holds. -/
theorem minRadialDeg_lt_pderiv_add_of_pderiv_faceFunction_eq_zero {P : WeightVec} {i : Fin 4}
    {f : MixedPolynomial} (hf : f ≠ 0) (h0 : MvPolynomial.pderiv i (faceFunction P f) = 0) :
    minRadialDeg P f < minRadialDeg P (MvPolynomial.pderiv i f) + (varWeight P i : WithTop ℕ) :=
  lt_of_le_of_ne (minRadialDeg_le_pderiv_add P i f)
    (fun heq ↦ (pderiv_faceFunction_ne_zero_iff hf).mpr heq.symm h0)

/-- Full equivalence for Wirtinger derivative commutation: when $\partial_i f \neq 0$,
$\partial_i (f_P) = (\partial_i f)_P \iff \partial_i (f_P) \neq 0 \iff
d(P; \partial_i f) + w_i = d(P; f)$. -/
theorem pderiv_faceFunction_eq_faceFunction_pderiv_iff {P : WeightVec} {i : Fin 4}
    {f : MixedPolynomial} (hp : MvPolynomial.pderiv i f ≠ 0) :
    (MvPolynomial.pderiv i (faceFunction P f) = faceFunction P (MvPolynomial.pderiv i f) ↔
        MvPolynomial.pderiv i (faceFunction P f) ≠ 0) ∧
      (MvPolynomial.pderiv i (faceFunction P f) ≠ 0 ↔
        minRadialDeg P (MvPolynomial.pderiv i f) + (varWeight P i : WithTop ℕ) =
          minRadialDeg P f) := by
  have hf : f ≠ 0 := by intro hf0; simp [hf0] at hp
  refine ⟨⟨fun heq ↦ ?_, pderiv_faceFunction_eq_of_ne_zero⟩, pderiv_faceFunction_ne_zero_iff hf⟩
  rw [heq]; exact faceFunction_eq_zero_iff.not.mpr hp

/-- Truncated homogeneous-part identity at degree $d(P; f) - w_i$: both $(\partial_i f)_{(d - w_i,
P)}$ and $((\partial_i f)_P)_{(d - w_i, P)}$ coincide with $\partial_i (f_P)$ whenever $w_i \le d$.
-/
theorem homogPart_sub_varWeight_pderiv_eq (P : WeightVec) (i : Fin 4) (f : MixedPolynomial) :
    (if varWeight P i ≤ minRadialDegNat P f then
        homogPart P (minRadialDegNat P f - varWeight P i) (MvPolynomial.pderiv i f)
      else 0) = MvPolynomial.pderiv i (faceFunction P f) ∧
      (if varWeight P i ≤ minRadialDegNat P f then
          homogPart P (minRadialDegNat P f - varWeight P i)
            (faceFunction P (MvPolynomial.pderiv i f))
        else 0) = MvPolynomial.pderiv i (faceFunction P f) := by
  refine ⟨(pderiv_homogPart P (minRadialDegNat P f) i f).symm, ?_⟩
  split_ifs with hle
  · have hf : f ≠ 0 := fun hf0 ↦ by
      simp only [hf0, minRadialDegNat_zero] at hle; exact not_lt_of_ge hle (varWeight_pos P i)
    by_cases hne : MvPolynomial.pderiv i (faceFunction P f) = 0
    · rw [hne]
      have hlt := minRadialDeg_lt_pderiv_add_of_pderiv_faceFunction_eq_zero hf hne
      rw [minRadialDeg_of_ne_zero hf] at hlt
      apply homogPart_eq_zero_of_lt; rw [minRadialDeg_faceFunction]
      by_cases hp : MvPolynomial.pderiv i f = 0; · simp [hp]
      rw [minRadialDeg_of_ne_zero hp] at hlt ⊢; rw [← Nat.cast_add] at hlt
      have hlt' : minRadialDegNat P f <
          minRadialDegNat P (MvPolynomial.pderiv i f) + varWeight P i := by exact_mod_cast hlt
      exact_mod_cast (by omega : minRadialDegNat P f - varWeight P i < _)
    · have heq := pderiv_faceFunction_eq_of_ne_zero hne
      have hd := (pderiv_faceFunction_ne_zero_iff hf).mp hne
      have hp : MvPolynomial.pderiv i f ≠ 0 := by
        intro hp0; rw [hp0, minRadialDeg_zero, WithTop.top_add, minRadialDeg_of_ne_zero hf] at hd
        exact WithTop.top_ne_coe hd
      rw [minRadialDeg_of_ne_zero hf, minRadialDeg_of_ne_zero hp, ← Nat.cast_add] at hd
      have hd' : minRadialDegNat P (MvPolynomial.pderiv i f) + varWeight P i =
          minRadialDegNat P f := by exact_mod_cast hd
      rw [← heq, show minRadialDegNat P f - varWeight P i =
          minRadialDegNat P (MvPolynomial.pderiv i f) by omega,
        heq, faceFunction_eq_homogPart, homogPart_homogPart]; simp
  · rw [faceFunction_eq_homogPart, pderiv_homogPart]; simp [hle]

/-! ### Newton boundary, ordered 1-faces, vertices, convenience, and niceness -/

/-- Support $\Delta(P; f) \cap \mathrm{supp}(f)$ of the $P$-face of $f$: radial exponents in
$\mathrm{supp}(f)$ achieving the minimal $P$-weight $d(P; f)$. -/
def faceSupport (P : WeightVec) (f : MixedPolynomial) : Finset (ℕ × ℕ) :=
  (radialSupport f).filter fun w ↦ radialWeight P w = minRadialDegNat P f

theorem faceSupport_def (P : WeightVec) (f : MixedPolynomial) :
    faceSupport P f = (radialSupport f).filter fun w ↦ radialWeight P w = minRadialDegNat P f :=
  by rfl

@[simp, grind =] theorem mem_faceSupport_iff {P : WeightVec} {f : MixedPolynomial} {w : ℕ × ℕ} :
    w ∈ faceSupport P f ↔ w ∈ radialSupport f ∧ radialWeight P w = minRadialDegNat P f := by
  rw [faceSupport_def, Finset.mem_filter]

theorem mem_faceSupport_iff_forall_le {P : WeightVec} {f : MixedPolynomial} {w : ℕ × ℕ} :
    w ∈ faceSupport P f ↔
      w ∈ radialSupport f ∧ ∀ w' ∈ radialSupport f, radialWeight P w ≤ radialWeight P w' := by
  rw [mem_faceSupport_iff]
  refine ⟨fun ⟨hw, heq⟩ ↦ ⟨hw, fun w' hw' ↦ heq ▸ minRadialDegNat_le_of_mem_radialSupport hw'⟩,
    fun ⟨hw, hle⟩ ↦ ⟨hw, le_antisymm ?_ (minRadialDegNat_le_of_mem_radialSupport hw)⟩⟩
  have hne : (radialSupport f).Nonempty := ⟨w, hw⟩
  rw [minRadialDegNat_def]; simp only [hne, ↓reduceDIte]; exact Finset.le_inf' hne _ hle

@[simp, grind =] theorem radialSupport_faceFunction (P : WeightVec) (f : MixedPolynomial) :
    radialSupport (faceFunction P f) = faceSupport P f := by
  ext w; simp only [mem_radialSupport_iff, mem_faceSupport_iff, faceFunction_eq_homogPart,
    mem_support_homogPart_iff, monomialRadialDeg_def]
  exact ⟨fun ⟨m, ⟨hm, hdeg⟩, hw⟩ ↦ ⟨⟨m, hm, hw⟩, hw ▸ hdeg⟩,
    fun ⟨⟨m, hm, hw⟩, hdeg⟩ ↦ ⟨m, ⟨hm, hw.symm ▸ hdeg⟩, hw⟩⟩

@[simp, grind =] theorem faceSupport_zero (P : WeightVec) : faceSupport P 0 = ∅ := by
  rw [← radialSupport_faceFunction, faceFunction_zero, radialSupport_zero]

@[simp, grind =] theorem faceSupport_eq_empty_iff {P : WeightVec} {f : MixedPolynomial} :
    faceSupport P f = ∅ ↔ f = 0 := by
  rw [← radialSupport_faceFunction, radialSupport_eq_empty_iff, faceFunction_eq_zero_iff]

theorem faceSupport_nonempty_iff {P : WeightVec} {f : MixedPolynomial} :
    (faceSupport P f).Nonempty ↔ f ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, not_iff_not, faceSupport_eq_empty_iff]

theorem faceSupport_eq_of_slope_eq {P Q : WeightVec} (h : P.slope = Q.slope) (f : MixedPolynomial) :
    faceSupport P f = faceSupport Q f := by
  rw [← radialSupport_faceFunction, faceFunction_eq_of_slope_eq h, radialSupport_faceFunction]

@[simp, grind =] theorem faceSupport_toPrim (P : WeightVec) (f : MixedPolynomial) :
    faceSupport P.toPrim f = faceSupport P f := faceSupport_eq_of_slope_eq P.slope_toPrim f

theorem faceFunction_eq_of_faceSupport_eq {P Q : WeightVec} {f : MixedPolynomial}
    (h : faceSupport P f = faceSupport Q f) : faceFunction P f = faceFunction Q f := by
  ext m; rw [coeff_faceFunction, coeff_faceFunction]
  by_cases hm : m ∈ f.support
  · have hw : radialExp m ∈ radialSupport f := mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩
    have hiff : monomialRadialDeg P m = minRadialDegNat P f ↔
        monomialRadialDeg Q m = minRadialDegNat Q f := by
      have hP : monomialRadialDeg P m = minRadialDegNat P f ↔ radialExp m ∈ faceSupport P f := by
        rw [mem_faceSupport_iff, monomialRadialDeg_def]; exact ⟨fun he ↦ ⟨hw, he⟩, And.right⟩
      have hQ : monomialRadialDeg Q m = minRadialDegNat Q f ↔ radialExp m ∈ faceSupport Q f := by
        rw [mem_faceSupport_iff, monomialRadialDeg_def]; exact ⟨fun he ↦ ⟨hw, he⟩, And.right⟩
      rw [hP, hQ, h]
    split_ifs with h1 h2 <;> simp_all
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

/-- Vertex mixed polynomial $f_{\{w\}}$ summing all monomials of $f$ with radial exponent $w \in
\mathbb{N}^2$. -/
noncomputable def vertexPoly (w : ℕ × ℕ) (f : MixedPolynomial) : MixedPolynomial :=
  ∑ m ∈ f.support with radialExp m = w, MvPolynomial.monomial m (f.coeff m)

theorem vertexPoly_def (w : ℕ × ℕ) (f : MixedPolynomial) :
    vertexPoly w f = ∑ m ∈ f.support with radialExp m = w, MvPolynomial.monomial m (f.coeff m) :=
  by rfl

@[simp, grind =] theorem coeff_vertexPoly (w : ℕ × ℕ) (f : MixedPolynomial) (m : Fin 4 →₀ ℕ) :
    (vertexPoly w f).coeff m = if radialExp m = w then f.coeff m else 0 := by
  rw [vertexPoly_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' (f.support.filter fun d ↦ radialExp d = w) m f.coeff]
  simp only [Finset.mem_filter]
  by_cases hm : m ∈ f.support
  · simp [hm]
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

@[simp, grind =] theorem vertexPoly_zero (w : ℕ × ℕ) : vertexPoly w 0 = 0 := by ext m; simp

@[simp, grind =] theorem vertexPoly_eq_zero_iff {w : ℕ × ℕ} {f : MixedPolynomial} :
    vertexPoly w f = 0 ↔ w ∉ radialSupport f := by
  rw [mem_radialSupport_iff]; constructor
  · rintro h ⟨m, hm, rfl⟩
    have hc : (vertexPoly (radialExp m) f).coeff m = 0 := by simp [h]
    rw [coeff_vertexPoly] at hc; simp only [↓reduceIte] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  · intro h; ext m; rw [coeff_vertexPoly]
    split_ifs with hw
    · simp only [AddMonoidAlgebra.coeff_zero]; by_contra hne
      exact h ⟨m, MvPolynomial.mem_support_iff.mpr hne, hw⟩
    · simp

theorem faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton {P : WeightVec}
    {f : MixedPolynomial} {w : ℕ × ℕ} (h : faceSupport P f = {w}) :
    faceFunction P f = vertexPoly w f := by
  ext m; rw [coeff_faceFunction, coeff_vertexPoly]
  by_cases hm : m ∈ f.support
  · have hw : radialExp m ∈ radialSupport f := mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩
    have hiff : monomialRadialDeg P m = minRadialDegNat P f ↔ radialExp m = w := by
      have hmem : radialExp m ∈ faceSupport P f ↔ radialExp m = w := by rw [h, Finset.mem_singleton]
      rw [← hmem, mem_faceSupport_iff, monomialRadialDeg_def]
      exact ⟨fun he ↦ ⟨hw, he⟩, And.right⟩
    split_ifs with h1 h2 <;> simp_all
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

@[simp, grind =] theorem faceFunction_vertexPoly (P : WeightVec) (w : ℕ × ℕ) (f : MixedPolynomial) :
    faceFunction P (vertexPoly w f) = vertexPoly w f := by
  by_cases hw : w ∈ radialSupport f
  · have hsupp : radialSupport (vertexPoly w f) = {w} := by
      ext z; simp only [mem_radialSupport_iff, MvPolynomial.mem_support_iff, coeff_vertexPoly,
        Finset.mem_singleton]
      refine ⟨fun ⟨m, hm, hz⟩ ↦ ?_, fun hzw ↦ ?_⟩
      · split_ifs at hm with hr
        · exact hz.symm.trans hr
        · exact absurd rfl hm
      · obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
        exact ⟨m, by simp [MvPolynomial.mem_support_iff.mp hm], hzw.symm⟩
    have hfs : faceSupport P (vertexPoly w f) = {w} := by
      ext z; rw [mem_faceSupport_iff_forall_le, hsupp]
      simp only [Finset.mem_singleton, forall_eq]; exact ⟨And.left, fun h ↦ ⟨h, by rw [h]⟩⟩
    rw [faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs]
    ext m; simp only [coeff_vertexPoly]; split_ifs <;> rfl
  · rw [vertexPoly_eq_zero_iff.mpr hw, faceFunction_zero]

/-- Set of lattice points in $\mathrm{supp}(f)$ lying on the compact Newton boundary $\Gamma_f$. -/
noncomputable def newtonBoundarySupport (f : MixedPolynomial) : Finset (ℕ × ℕ) := by
  classical exact (radialSupport f).filter fun w ↦ ∃ P : WeightVec, w ∈ faceSupport P f

@[simp, grind =] theorem mem_newtonBoundarySupport_iff {f : MixedPolynomial} {w : ℕ × ℕ} :
    w ∈ newtonBoundarySupport f ↔ ∃ P : WeightVec, w ∈ faceSupport P f := by
  classical
  change w ∈ (radialSupport f).filter (fun w ↦ ∃ P : WeightVec, w ∈ faceSupport P f) ↔ _
  rw [Finset.mem_filter]; exact ⟨And.right, fun ⟨P, hP⟩ ↦ ⟨(mem_faceSupport_iff.mp hP).1, P, hP⟩⟩

theorem newtonBoundarySupport_subset_radialSupport (f : MixedPolynomial) :
    newtonBoundarySupport f ⊆ radialSupport f := fun _ hw ↦
  let ⟨_, hP⟩ := mem_newtonBoundarySupport_iff.mp hw; (mem_faceSupport_iff.mp hP).1

/-- The Newton principal part $f_\Gamma$ summing all monomials of $f$ whose radial exponent lies on
the Newton boundary $\Gamma_f$. -/
noncomputable def newtonPrincipalPart (f : MixedPolynomial) : MixedPolynomial :=
  ∑ w ∈ newtonBoundarySupport f, vertexPoly w f

theorem newtonPrincipalPart_def (f : MixedPolynomial) :
    newtonPrincipalPart f = ∑ w ∈ newtonBoundarySupport f, vertexPoly w f := by rfl

theorem coeff_newtonPrincipalPart_of_mem {f : MixedPolynomial} {m : Fin 4 →₀ ℕ}
    (h : radialExp m ∈ newtonBoundarySupport f) :
    (newtonPrincipalPart f).coeff m = f.coeff m := by
  rw [newtonPrincipalPart_def, MvPolynomial.coeff_sum]; simp only [coeff_vertexPoly]; simp [h]

theorem coeff_newtonPrincipalPart_of_notMem {f : MixedPolynomial} {m : Fin 4 →₀ ℕ}
    (h : radialExp m ∉ newtonBoundarySupport f) : (newtonPrincipalPart f).coeff m = 0 := by
  rw [newtonPrincipalPart_def, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [coeff_vertexPoly]; simp [show radialExp m ≠ w from fun heq ↦ h (heq ▸ hw)]

@[simp, grind =] theorem newtonPrincipalPart_zero : newtonPrincipalPart 0 = 0 := by
  ext m; rw [coeff_newtonPrincipalPart_of_notMem]; · simp
  intro h; obtain ⟨P, hP⟩ := mem_newtonBoundarySupport_iff.mp h; simp at hP

@[simp, grind =] theorem radialSupport_newtonPrincipalPart (f : MixedPolynomial) :
    radialSupport (newtonPrincipalPart f) = newtonBoundarySupport f := by
  ext w; simp only [mem_radialSupport_iff, MvPolynomial.mem_support_iff]; constructor
  · rintro ⟨m, hm, rfl⟩; by_contra hnot; exact hm (coeff_newtonPrincipalPart_of_notMem hnot)
  · intro hw
    obtain ⟨m, hm, rfl⟩ :=
      mem_radialSupport_iff.mp (newtonBoundarySupport_subset_radialSupport f hw)
    exact ⟨m, coeff_newtonPrincipalPart_of_mem hw ▸ MvPolynomial.mem_support_iff.mp hm, rfl⟩

@[simp, grind =] theorem faceSupport_newtonPrincipalPart (P : WeightVec) (f : MixedPolynomial) :
    faceSupport P (newtonPrincipalPart f) = faceSupport P f := by
  ext w; simp only [mem_faceSupport_iff_forall_le, radialSupport_newtonPrincipalPart]; constructor
  · rintro ⟨hw, hle⟩
    refine ⟨newtonBoundarySupport_subset_radialSupport f hw, fun w' hw' ↦ ?_⟩
    obtain ⟨w₀, hw₀⟩ := faceSupport_nonempty_iff (P := P).mpr
      (radialSupport_nonempty_iff.mp ⟨w', hw'⟩)
    exact le_trans (hle w₀ (mem_newtonBoundarySupport_iff.mpr ⟨P, hw₀⟩))
      ((mem_faceSupport_iff_forall_le.mp hw₀).2 w' hw')
  · rintro ⟨hw, hle⟩
    exact ⟨mem_newtonBoundarySupport_iff.mpr ⟨P, mem_faceSupport_iff_forall_le.mpr ⟨hw, hle⟩⟩,
      fun w' hw' ↦ hle w' (newtonBoundarySupport_subset_radialSupport f hw')⟩

@[simp, grind =] theorem faceFunction_newtonPrincipalPart (P : WeightVec) (f : MixedPolynomial) :
    faceFunction P (newtonPrincipalPart f) = faceFunction P f := by
  ext m; rw [coeff_faceFunction, coeff_faceFunction]
  by_cases hm : m ∈ f.support
  · have hw : radialExp m ∈ radialSupport f := mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩
    by_cases hfs : radialExp m ∈ faceSupport P f
    · have hnb : radialExp m ∈ newtonBoundarySupport f := mem_newtonBoundarySupport_iff.mpr ⟨P, hfs⟩
      have hd1 : monomialRadialDeg P m = minRadialDegNat P (newtonPrincipalPart f) :=
        (mem_faceSupport_iff.mp ((faceSupport_newtonPrincipalPart P f).symm ▸ hfs)).2
      have hd2 : monomialRadialDeg P m = minRadialDegNat P f := (mem_faceSupport_iff.mp hfs).2
      have hdeq : minRadialDegNat P (newtonPrincipalPart f) = minRadialDegNat P f :=
        hd1.symm.trans hd2
      simp [hd2, hdeq, coeff_newtonPrincipalPart_of_mem hnb]
    · have hd2 : monomialRadialDeg P m ≠ minRadialDegNat P f := fun he ↦
        hfs (mem_faceSupport_iff.mpr ⟨hw, he⟩)
      by_cases hnb : radialExp m ∈ newtonBoundarySupport f
      · have hw' : radialExp m ∈ radialSupport (newtonPrincipalPart f) := by
          rwa [radialSupport_newtonPrincipalPart]
        have hd1 : monomialRadialDeg P m ≠ minRadialDegNat P (newtonPrincipalPart f) := fun he ↦
          hfs (faceSupport_newtonPrincipalPart P f ▸ mem_faceSupport_iff.mpr ⟨hw', he⟩)
        simp [hd1, hd2]
      · simp [hd2, coeff_newtonPrincipalPart_of_notMem hnb]
  · have hc0 : f.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
    have hc0' : (newtonPrincipalPart f).coeff m = 0 := by
      by_cases hnb : radialExp m ∈ newtonBoundarySupport f
      · rw [coeff_newtonPrincipalPart_of_mem hnb, hc0]
      · exact coeff_newtonPrincipalPart_of_notMem hnb
    simp [hc0, hc0']

/-- A positive weight vector $P$ defines a compact $1$-face of $\Gamma_f$ if $P$ is primitive and
its face support in $\mathrm{supp}(f)$ contains at least two distinct lattice points. -/
def IsOneFaceWeight (f : MixedPolynomial) (P : WeightVec) : Prop :=
  P.IsPrimitive ∧ 2 ≤ (faceSupport P f).card

theorem isOneFaceWeight_def (f : MixedPolynomial) (P : WeightVec) :
    IsOneFaceWeight f P ↔ P.IsPrimitive ∧ 2 ≤ (faceSupport P f).card := by rfl

/-- Every face support of cardinality at least $2$ contains a pair of points ordered strictly in
opposite directions along the two axes. -/
theorem exists_ordered_pair_of_two_le_card_faceSupport {f : MixedPolynomial}
    {P : WeightVec} (hcard : 2 ≤ (faceSupport P f).card) :
    ∃ w₁ ∈ faceSupport P f, ∃ w₂ ∈ faceSupport P f,
      w₁.1 < w₂.1 ∧ w₂.2 < w₁.2 ∧ P.p1 * (w₂.1 - w₁.1) = P.p2 * (w₁.2 - w₂.2) := by
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (faceSupport P f).card)
  have heq_ab : radialWeight P a = radialWeight P b :=
    (mem_faceSupport_iff.mp ha).2.trans (mem_faceSupport_iff.mp hb).2.symm
  have hne1 : a.1 ≠ b.1 := fun h1 ↦ hab <| Prod.ext h1 <| by
    simp only [radialWeight_def, h1] at heq_ab; have hp2 := P.hp2; nlinarith
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have hlt2 : b.2 < a.2 := by
      simp only [radialWeight_def] at heq_ab; have hp1 := P.hp1; have hp2 := P.hp2; nlinarith
    refine ⟨a, ha, b, hb, hlt, hlt2, ?_⟩
    simp only [radialWeight_def] at heq_ab; zify [hlt.le, hlt2.le]; linarith
  · have hlt2 : a.2 < b.2 := by
      simp only [radialWeight_def] at heq_ab; have hp1 := P.hp1; have hp2 := P.hp2; nlinarith
    refine ⟨b, hb, a, ha, hgt, hlt2, ?_⟩
    simp only [radialWeight_def] at heq_ab; zify [hgt.le, hlt2.le]; linarith

private def chordPairs (f : MixedPolynomial) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (radialSupport f ×ˢ radialSupport f).filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.2 < p.1.2

private def chordToWeight (p : (ℕ × ℕ) × (ℕ × ℕ)) : WeightVec :=
  if h : p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then
    (mkWeightVec (p.1.2 - p.2.2) (p.2.1 - p.1.1) (by omega) (by omega)).toPrim
  else mkWeightVec 1 1

private def oneFaceWeightFinset (f : MixedPolynomial) : Finset WeightVec :=
  ((chordPairs f).image chordToWeight).filter fun P ↦
    Nat.Coprime P.p1 P.p2 ∧ 2 ≤ (faceSupport P f).card

private theorem mem_oneFaceWeightFinset_iff {f : MixedPolynomial} {P : WeightVec} :
    P ∈ oneFaceWeightFinset f ↔ IsOneFaceWeight f P := by
  rw [oneFaceWeightFinset, Finset.mem_filter, isOneFaceWeight_def, WeightVec.isPrimitive_def]
  refine ⟨And.right, fun ⟨hprim, hcard⟩ ↦ ⟨?_, hprim, hcard⟩⟩
  obtain ⟨w₁, hw₁, w₂, hw₂, h1, h2, hmul⟩ := exists_ordered_pair_of_two_le_card_faceSupport hcard
  refine Finset.mem_image.mpr ⟨(w₁, w₂), ?_, ?_⟩
  · rw [chordPairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨(mem_faceSupport_iff.mp hw₁).1, (mem_faceSupport_iff.mp hw₂).1⟩, h1, h2⟩
  · have hcond : w₁.1 < w₂.1 ∧ w₂.2 < w₁.2 := ⟨h1, h2⟩
    simp only [chordToWeight, hcond]
    apply WeightVec.eq_of_isPrimitive_of_slope_eq (WeightVec.isPrimitive_toPrim _)
      (WeightVec.isPrimitive_def P |>.mpr hprim)
    rw [WeightVec.slope_toPrim, WeightVec.slope_eq_iff]
    simp only [mkWeightVec_p1, mkWeightVec_p2]; linarith

/-- Finite list of primitive weight vectors $(P_1, \dots, P_N)$ corresponding to the compact
$1$-faces of $\Gamma_f$, sorted in strictly decreasing slope order $P_1 \succ \dots \succ P_N$. -/
noncomputable def oneFaceWeights (f : MixedPolynomial) : List WeightVec :=
  (oneFaceWeightFinset f).toList.mergeSort fun P Q ↦ decide (Q.slope ≤ P.slope)

@[simp, grind =] theorem mem_oneFaceWeights_iff {f : MixedPolynomial} {P : WeightVec} :
    P ∈ oneFaceWeights f ↔ IsOneFaceWeight f P := by
  rw [oneFaceWeights, List.mem_mergeSort, Finset.mem_toList, mem_oneFaceWeightFinset_iff]

theorem nodup_oneFaceWeights (f : MixedPolynomial) : (oneFaceWeights f).Nodup := by
  rw [oneFaceWeights, List.nodup_mergeSort]; exact Finset.nodup_toList _

theorem pairwise_slopeGt_oneFaceWeights (f : MixedPolynomial) :
    List.Pairwise WeightVec.SlopeGt (oneFaceWeights f) := by
  have hge : List.Pairwise (fun P Q : WeightVec ↦ Q.slope ≤ P.slope) (oneFaceWeights f) := by
    have hp := List.pairwise_mergeSort (le := fun P Q : WeightVec ↦ decide (Q.slope ≤ P.slope))
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total b.slope a.slope)
      (oneFaceWeightFinset f).toList
    simpa [oneFaceWeights] using hp
  have hne : List.Pairwise (· ≠ ·) (oneFaceWeights f) :=
    List.nodup_iff_pairwise_ne.mp (nodup_oneFaceWeights f)
  refine (hge.and hne).imp_of_mem fun {P Q} hP hQ h ↦ ?_
  rw [WeightVec.slopeGt_def]
  exact lt_of_le_of_ne h.1 fun heq ↦ h.2 <|
    WeightVec.eq_of_isPrimitive_of_slope_eq (mem_oneFaceWeights_iff.mp hP).1
      (mem_oneFaceWeights_iff.mp hQ).1 heq.symm

@[simp, grind =] theorem oneFaceWeights_zero : oneFaceWeights 0 = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro P hP
  have hcard := (mem_oneFaceWeights_iff.mp hP).2; simp at hcard

@[simp, grind =] theorem oneFaceWeights_newtonPrincipalPart (f : MixedPolynomial) :
    oneFaceWeights (newtonPrincipalPart f) = oneFaceWeights f := by
  have hfin : oneFaceWeightFinset (newtonPrincipalPart f) = oneFaceWeightFinset f := by
    ext P; simp [mem_oneFaceWeightFinset_iff, isOneFaceWeight_def]
  simp [oneFaceWeights, hfin]

theorem ne_zero_of_mem_oneFaceWeights {f : MixedPolynomial} {P : WeightVec}
    (hP : P ∈ oneFaceWeights f) : f ≠ 0 := by intro hf0; rw [hf0] at hP; simp at hP

/-- A lattice point $w \in \mathbb{N}^2$ is a compact $0$-face (vertex) of $\Gamma_f$ if $f \neq 0$
and $w$ is the unique point in the $P$-face support for some positive weight vector $P$. -/
def IsCompactVertex (f : MixedPolynomial) (w : ℕ × ℕ) : Prop :=
  f ≠ 0 ∧ ∃ P : WeightVec, faceSupport P f = {w}

theorem isCompactVertex_def (f : MixedPolynomial) (w : ℕ × ℕ) :
    IsCompactVertex f w ↔ f ≠ 0 ∧ ∃ P : WeightVec, faceSupport P f = {w} := by rfl

/-- Top-left extreme vertex of $\Gamma_f$, minimizing the first coordinate in $\mathrm{supp}(f)$ and
then the second coordinate (defaulting to $(0, 0)$ when $f = 0$). -/
def extremeVertexLeft (f : MixedPolynomial) : ℕ × ℕ :=
  if hf : (radialSupport f).Nonempty then
    let a₀ := (radialSupport f).inf' hf Prod.fst
    let S₁ := (radialSupport f).filter fun w ↦ w.1 = a₀
    have hS₁ : S₁.Nonempty := by
      obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hf Prod.fst
      exact ⟨w, Finset.mem_filter.mpr ⟨hw, heq.symm⟩⟩
    (a₀, S₁.inf' hS₁ Prod.snd)
  else (0, 0)

/-- Bottom-right extreme vertex of $\Gamma_f$, minimizing the second coordinate in
$\mathrm{supp}(f)$ and then the first coordinate (defaulting to $(0, 0)$ when $f = 0$). -/
def extremeVertexRight (f : MixedPolynomial) : ℕ × ℕ :=
  if hf : (radialSupport f).Nonempty then
    let b₀ := (radialSupport f).inf' hf Prod.snd
    let S₂ := (radialSupport f).filter fun w ↦ w.2 = b₀
    have hS₂ : S₂.Nonempty := by
      obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hf Prod.snd
      exact ⟨w, Finset.mem_filter.mpr ⟨hw, heq.symm⟩⟩
    (S₂.inf' hS₂ Prod.fst, b₀)
  else (0, 0)

@[simp, grind =] theorem extremeVertexLeft_zero : extremeVertexLeft 0 = (0, 0) := by
  simp [extremeVertexLeft]

@[simp, grind =] theorem extremeVertexRight_zero : extremeVertexRight 0 = (0, 0) := by
  simp [extremeVertexRight]

theorem extremeVertexLeft_mem {f : MixedPolynomial} (hf : f ≠ 0) :
    extremeVertexLeft f ∈ radialSupport f := by
  have hne : (radialSupport f).Nonempty := radialSupport_nonempty_iff.mpr hf
  simp only [extremeVertexLeft, hne, ↓reduceDIte]
  set a₀ := (radialSupport f).inf' hne Prod.fst
  set S₁ := (radialSupport f).filter fun w ↦ w.1 = a₀
  have hS₁ : S₁.Nonempty := by
    obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hne Prod.fst
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, heq.symm⟩⟩
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hS₁ Prod.snd
  obtain ⟨hw_rad, hw1⟩ := Finset.mem_filter.mp hw
  rwa [show (a₀, S₁.inf' hS₁ Prod.snd) = w from Prod.ext hw1.symm heq]

theorem extremeVertexLeft_le {f : MixedPolynomial} {w : ℕ × ℕ} (hw : w ∈ radialSupport f) :
    (extremeVertexLeft f).1 < w.1 ∨
      ((extremeVertexLeft f).1 = w.1 ∧ (extremeVertexLeft f).2 ≤ w.2) := by
  have hne : (radialSupport f).Nonempty := ⟨w, hw⟩
  simp only [extremeVertexLeft, hne, ↓reduceDIte]
  rcases lt_or_eq_of_le (Finset.inf'_le Prod.fst hw) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Finset.inf'_le Prod.snd (Finset.mem_filter.mpr ⟨hw, heq.symm⟩)⟩

theorem extremeVertexRight_mem {f : MixedPolynomial} (hf : f ≠ 0) :
    extremeVertexRight f ∈ radialSupport f := by
  have hne : (radialSupport f).Nonempty := radialSupport_nonempty_iff.mpr hf
  simp only [extremeVertexRight, hne, ↓reduceDIte]
  set b₀ := (radialSupport f).inf' hne Prod.snd
  set S₂ := (radialSupport f).filter fun w ↦ w.2 = b₀
  have hS₂ : S₂.Nonempty := by
    obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hne Prod.snd
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, heq.symm⟩⟩
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' hS₂ Prod.fst
  obtain ⟨hw_rad, hw2⟩ := Finset.mem_filter.mp hw
  rwa [show (S₂.inf' hS₂ Prod.fst, b₀) = w from Prod.ext heq hw2.symm]

theorem extremeVertexRight_le {f : MixedPolynomial} {w : ℕ × ℕ} (hw : w ∈ radialSupport f) :
    (extremeVertexRight f).2 < w.2 ∨
      ((extremeVertexRight f).2 = w.2 ∧ (extremeVertexRight f).1 ≤ w.1) := by
  have hne : (radialSupport f).Nonempty := ⟨w, hw⟩
  simp only [extremeVertexRight, hne, ↓reduceDIte]
  rcases lt_or_eq_of_le (Finset.inf'_le Prod.snd hw) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Finset.inf'_le Prod.fst (Finset.mem_filter.mpr ⟨hw, heq.symm⟩)⟩

/-- A compact vertex $w$ of $\Gamma_f$ is non-extreme if it lies on at least two distinct compact
$1$-faces of $\Gamma_f$. -/
def IsNonExtremeVertex (f : MixedPolynomial) (w : ℕ × ℕ) : Prop :=
  ∃ P Q, P ∈ oneFaceWeights f ∧ Q ∈ oneFaceWeights f ∧ P ≠ Q ∧
    w ∈ faceSupport P f ∧ w ∈ faceSupport Q f

theorem isNonExtremeVertex_def (f : MixedPolynomial) (w : ℕ × ℕ) :
    IsNonExtremeVertex f w ↔
      ∃ P Q, P ∈ oneFaceWeights f ∧ Q ∈ oneFaceWeights f ∧ P ≠ Q ∧
        w ∈ faceSupport P f ∧ w ∈ faceSupport Q f := by rfl

@[simp, grind =] theorem isNonExtremeVertex_newtonPrincipalPart_iff {f : MixedPolynomial}
    {w : ℕ × ℕ} : IsNonExtremeVertex (newtonPrincipalPart f) w ↔ IsNonExtremeVertex f w := by
  simp [isNonExtremeVertex_def]

/-- A mixed polynomial $f$ is $u$-convenient if $\mathrm{supp}(f)$ contains a point $(a, 0)$ with
$a > 0$ on the positive horizontal axis. -/
def IsUConvenient (f : MixedPolynomial) : Prop := ∃ a > 0, (a, 0) ∈ radialSupport f

/-- A mixed polynomial $f$ is $v$-convenient if $\mathrm{supp}(f)$ contains a point $(0, b)$ with
$b > 0$ on the positive vertical axis. -/
def IsVConvenient (f : MixedPolynomial) : Prop := ∃ b > 0, (0, b) ∈ radialSupport f

/-- A mixed polynomial $f$ is convenient if it is both $u$-convenient and $v$-convenient. -/
def IsConvenient (f : MixedPolynomial) : Prop := IsUConvenient f ∧ IsVConvenient f

theorem isUConvenient_def (f : MixedPolynomial) :
    IsUConvenient f ↔ ∃ a > 0, (a, 0) ∈ radialSupport f := by rfl
theorem isVConvenient_def (f : MixedPolynomial) :
    IsVConvenient f ↔ ∃ b > 0, (0, b) ∈ radialSupport f := by rfl
theorem isConvenient_def (f : MixedPolynomial) :
    IsConvenient f ↔ IsUConvenient f ∧ IsVConvenient f := by rfl

/-- A mixed polynomial $f$ has a nice Newton boundary if for every non-extreme vertex $w$ of
$\Gamma_f$, the vertex polynomial $f_{\{w\}}$ has no roots in the open algebraic torus
$(\mathbb{C}^*)^2$. -/
def IsNice (f : MixedPolynomial) : Prop :=
  ∀ w, IsNonExtremeVertex f w → zeroSet (vertexPoly w f) ∩ torusC2 = ∅

theorem isNice_def (f : MixedPolynomial) :
    IsNice f ↔ ∀ w, IsNonExtremeVertex f w → zeroSet (vertexPoly w f) ∩ torusC2 = ∅ := by rfl

end Papers.arxiv_2306_02905
