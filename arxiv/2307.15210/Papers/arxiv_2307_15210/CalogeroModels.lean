module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Bethan Turner, "Integrable
   scattering theory with higher derivative Hamiltonians", arXiv:2307.15210 (v1),
   https://arxiv.org/abs/2307.15210v1, DOI: https://doi.org/10.1140/epjp/s13360-023-04726-3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2307_15210.Defs
public import Papers.arxiv_2307_15210.LaxAndCharges

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Higher-Charge $A_2$-Calogero Analytical Solution and Explicit EOMs

Formalization of Section 4 and Section 5 EOMs (`Calogero.tex:248–380`) of `arXiv:2307.15210v1`
under standard Lean axioms: explicit $A_2$ $Q_2$- and $Q_3$-flow EOMs, Marchioro's analytical
$A_2$-Calogero solution (ODE, Lax pair, invariants, initial data, `t → ±∞` asymptotics, zero
phase shifts, and Galilean shift invariance, incorporating errata at `Calogero.tex:291–294, 365`).
-/

public section

namespace Papers.arxiv_2307_15210

open scoped InnerProductSpace Real Topology
open Filter

/-! ### 1. Shared Utilities & Explicit $A_2$ Equations of Motion (`Calogero.tex:251, 311–378`) -/

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2
private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
private lemma sqrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by positivity)
private lemma sqrt2_pow4 : Real.sqrt 2 ^ 4 = 4 := by
  linear_combination (Real.sqrt 2 ^ 2 + 2) * sqrt2_sq
private lemma sqrt3_pow4 : Real.sqrt 3 ^ 4 = 9 := by
  linear_combination (Real.sqrt 3 ^ 2 + 3) * sqrt3_sq
private lemma sqrt2_pow6 : Real.sqrt 2 ^ 6 = 8 := by
  linear_combination (Real.sqrt 2 ^ 4 + 2 * Real.sqrt 2 ^ 2 + 4) * sqrt2_sq
private lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by positivity)]; norm_num
private theorem hasDerivAt_fin3_iff {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    HasDerivAt q v t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ q s i) (v i) t := by
  refine ⟨fun h i ↦ by simpa [Function.comp_def] using
    (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t h, fun h ↦ ?_⟩
  refine ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (h i).smul_const
    (EuclideanSpace.basisFun (Fin 3) ℝ i)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    ).congr_deriv ?_ <;> (ext k; simp [EuclideanSpace.basisFun_apply, Pi.single_apply])
private theorem hasDerivAt_prod_fin3_iff {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} {t : ℝ} : HasDerivAt (fun s ↦ (f₁ s, f₂ s)) (v₁, v₂) t ↔
      HasDerivAt f₁ v₁ t ∧ HasDerivAt f₂ v₂ t :=
  ⟨fun h ↦ ⟨hasDerivAt_iff_hasFDerivAt.mpr (h.hasFDerivAt.fst.congr_fderiv (by ext; simp)),
    hasDerivAt_iff_hasFDerivAt.mpr (h.hasFDerivAt.snd.congr_fderiv (by ext; simp))⟩,
    fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩
private lemma sum_erase_fin3 (f : Fin 3 → ℝ) (i : Fin 3) : ∑ k ∈ Finset.univ.erase i, f k =
    match i with | 0 => f 1 + f 2 | 1 => f 0 + f 2 | 2 => f 0 + f 1 := by
  revert i; refine forall_fin3 ?_ ?_ ?_ <;>
    (rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three]; dsimp; ring)
private lemma a2GradQ_neg_eq_erase {f fp : ℝ → ℝ} (g : ℝ) (c : Fin 3 → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hdist : ∀ i j : Fin 3, i ≠ j → q i ≠ q j)
    (hodd : ∀ x, x ≠ 0 → f (-x) = -f x) (heven : ∀ x, x ≠ 0 → fp (-x) = fp x)
    (w : Fin 3 → Fin 3 → ℝ) (h01 : w 0 1 = c 0 ∧ w 1 0 = c 0)
    (h12 : w 1 2 = c 1 ∧ w 2 1 = c 1) (h02 : w 0 2 = c 2 ∧ w 2 0 = c 2) (i : Fin 3) :
    -(2 * g * ∑ j : Fin 3, a2Root j i * c j * f ⟪a2Root j, q⟫_ℝ * fp ⟪a2Root j, q⟫_ℝ) =
      2 * g * ∑ k ∈ Finset.univ.erase i, -(w i k * f (q i - q k) * fp (q i - q k)) := by
  have hd (a b : Fin 3) (hab : a ≠ b) := sub_ne_zero.mpr (hdist a b hab)
  rw [show 2 * g * ∑ k ∈ Finset.univ.erase i, -(w i k * f (q i - q k) * fp (q i - q k)) =
      -(2 * g * ∑ k ∈ Finset.univ.erase i, w i k * f (q i - q k) * fp (q i - q k)) by
    rw [Finset.sum_neg_distrib]; ring]
  congr 2; rw [Fin.sum_univ_three, sum_erase_fin3, inner_a2Root_zero, inner_a2Root_one,
    inner_a2Root_two]
  revert i; refine forall_fin3 ?_ ?_ ?_ <;> simp only [a2Root_zero, a2Root_one, a2Root_two,
    typeAPosRoot_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · rw [h01.1, h02.1]; ring
  · rw [h01.2, h12.1, show q 1 - q 0 = -(q 0 - q 1) by ring, hodd _ (hd 0 1 (by decide)),
      heven _ (hd 0 1 (by decide))]; ring
  · rw [h02.2, h12.2, show q 2 - q 0 = -(q 0 - q 2) by ring, show q 2 - q 1 = -(q 1 - q 2) by ring,
      hodd _ (hd 0 2 (by decide)), heven _ (hd 0 2 (by decide)), hodd _ (hd 1 2 (by decide)),
      heven _ (hd 1 2 (by decide))]; ring
private lemma a2Q2_eom_of_odd_even (rhs : ℝ → ℝ) {f fp : ℝ → ℝ} (g : ℝ)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hdist : ∀ i j : Fin 3, i ≠ j → q t i ≠ q t j)
    (hd : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (hodd : ∀ x, x ≠ 0 → f (-x) = -f x) (heven : ∀ x, x ≠ 0 → fp (-x) = fp x)
    (hrhs : ∀ x, x ≠ 0 → -(f x * fp x) = rhs x) : A2Q2FlowODE f fp g q p t ↔
      (∀ i : Fin 3, HasDerivAt (fun s ↦ q s i) (p t i) t) ∧ (∀ i : Fin 3,
        HasDerivAt (fun s ↦ p s i) (2 * g * ∑ k ∈ Finset.univ.erase i, rhs (q t i - q t k)) t) := by
  rw [a2Q2FlowODE_iff_hamiltonianVectorField g hd, hamiltonianVectorField_a2Q2 g hd,
    hasDerivAt_prod_fin3_iff, hasDerivAt_fin3_iff, hasDerivAt_fin3_iff]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  have h := a2GradQ_neg_eq_erase g (fun _ ↦ 1) hdist hodd heven (fun _ _ ↦ 1)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ i
  simp only [mul_one, one_mul] at h; rw [show (-a2Q2GradQ f fp g (q t)) i =
    2 * g * ∑ k ∈ Finset.univ.erase i, rhs (q t i - q t k) from by
      rw [PiLp.neg_apply, a2Q2GradQ_apply, h]; congr 1; exact Finset.sum_congr rfl fun k hk ↦
        hrhs _ (sub_ne_zero.mpr (hdist i k (Finset.ne_of_mem_erase hk).symm))]
private lemma a2Q3_eom_of_odd_even (f2 : ℝ → ℝ) (rhs : ℝ → ℝ → ℝ) {f fp : ℝ → ℝ} (g : ℝ)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hdist : ∀ i j : Fin 3, i ≠ j → q t i ≠ q t j)
    (hd : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ)
    (hodd : ∀ x, x ≠ 0 → f (-x) = -f x) (heven : ∀ x, x ≠ 0 → fp (-x) = fp x)
    (hf2 : ∀ x, x ≠ 0 → f x ^ 2 = f2 x) (hrhs : ∀ a x, x ≠ 0 → -(a * f x * fp x) = rhs a x) :
    A2Q3FlowODE f fp g q p t ↔ (∀ i : Fin 3, HasDerivAt (fun s ↦ q s i)
      (p t i ^ 2 + g * ∑ k ∈ Finset.univ.erase i, f2 (q t i - q t k)) t) ∧ (∀ i : Fin 3,
        HasDerivAt (fun s ↦ p s i)
          (2 * g * ∑ k ∈ Finset.univ.erase i, rhs (p t i + p t k) (q t i - q t k)) t) := by
  rw [a2Q3FlowODE_iff_hamiltonianVectorField g hd, hamiltonianVectorField_a2Q3 g hd,
    hasDerivAt_prod_fin3_iff, hasDerivAt_fin3_iff, hasDerivAt_fin3_iff]
  have hd' (a b : Fin 3) (hab : a ≠ b) := sub_ne_zero.mpr (hdist a b hab)
  have h01 := hd' 0 1 (by decide); have h12 := hd' 1 2 (by decide); have h02 := hd' 0 2 (by decide)
  have hf2e : ∀ x, x ≠ 0 → f2 (-x) = f2 x := fun x hx ↦ by
    rw [← hf2 _ (neg_ne_zero.mpr hx), hodd _ hx, neg_sq, hf2 _ hx]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
  · rw [show a2Q3GradP f g (q t, p t) i = p t i ^ 2 + g * ∑ k ∈ Finset.univ.erase i,
        f2 (q t i - q t k) from by
      rw [sum_erase_fin3]; revert i; refine forall_fin3 ?_ ?_ ?_
      · simp only [a2Q3GradP_zero, inner_a2Root_zero, inner_a2Root_two, hf2 _ h01, hf2 _ h02]
      · simp only [a2Q3GradP_one, inner_a2Root_zero, inner_a2Root_one,
          show q t 1 - q t 0 = -(q t 0 - q t 1) by ring, hf2 _ h01, hf2 _ h12, hf2e _ h01]
      · simp only [a2Q3GradP_two, inner_a2Root_one, inner_a2Root_two,
          show q t 2 - q t 0 = -(q t 0 - q t 2) by ring,
          show q t 2 - q t 1 = -(q t 1 - q t 2) by ring, hf2 _ h12, hf2 _ h02, hf2e _ h02,
          hf2e _ h12]; ring]
  · have h := a2GradQ_neg_eq_erase g (a2PairMom (p t)) hdist hodd heven (fun a b ↦ p t a + p t b)
      ⟨(a2PairMom_zero _).symm, by rw [a2PairMom_zero]; ring⟩
      ⟨(a2PairMom_one _).symm, by rw [a2PairMom_one]; ring⟩
      ⟨(a2PairMom_two _).symm, by rw [a2PairMom_two]; ring⟩ i
    rw [show (-a2Q3GradQ f fp g (q t, p t)) i = 2 * g * ∑ k ∈ Finset.univ.erase i,
      rhs (p t i + p t k) (q t i - q t k) from by
        rw [PiLp.neg_apply, a2Q3GradQ_apply, h]; congr 1; exact Finset.sum_congr rfl fun k hk ↦
          hrhs _ _ (hd' i k (Finset.ne_of_mem_erase hk).symm)]
private lemma roots_hasDerivAt {f fp : ℝ → ℝ} (hd : ∀ ⦃x⦄, x ≠ 0 → HasDerivAt f (fp x) x)
    {q : EuclideanSpace ℝ (Fin 3)} (hdist : ∀ i j : Fin 3, i ≠ j → q i ≠ q j) :
    ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q⟫_ℝ) ⟪a2Root j, q⟫_ℝ := forall_fin3
  (hd (by simpa using sub_ne_zero.mpr (hdist 0 1 (by decide))))
  (hd (by simpa using sub_ne_zero.mpr (hdist 1 2 (by decide))))
  (hd (by simpa using sub_ne_zero.mpr (hdist 0 2 (by decide))))
/-- Explicit $A_2$-Calogero $Q_2$-flow equations of motion (`Calogero.tex:251`). -/
theorem a2Calogero_q2_eom_iff (g : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hdist : ∀ i j : Fin 3, i ≠ j → q t i ≠ q t j) : A2Q2FlowODE calogeroF calogeroFp g q p t ↔
      (∀ i : Fin 3, HasDerivAt (fun s ↦ q s i) (p t i) t) ∧ (∀ i : Fin 3, HasDerivAt
        (fun s ↦ p s i) (2 * g * ∑ k ∈ Finset.univ.erase i, 1 / (q t i - q t k) ^ 3) t) :=
  a2Q2_eom_of_odd_even (fun x ↦ 1 / x ^ 3) g hdist
    (roots_hasDerivAt (fun _ ↦ hasDerivAt_calogeroF) hdist) (fun _ _ ↦ by simp [calogeroF_apply])
    (fun _ _ ↦ by simp [calogeroFp_apply]) fun x hx ↦ by
      rw [calogeroF_apply, calogeroFp_apply]; field_simp [hx]
/-- Explicit $A_2$-Calogero $Q_3$-flow equations of motion (`Calogero.tex:311–312`). -/
theorem a2Calogero_q3_eom_iff (g : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hdist : ∀ i j : Fin 3, i ≠ j → q t i ≠ q t j) : A2Q3FlowODE calogeroF calogeroFp g q p t ↔
      (∀ i : Fin 3, HasDerivAt (fun s ↦ q s i) (p t i ^ 2 + g * ∑ k ∈ Finset.univ.erase i,
        1 / (q t i - q t k) ^ 2) t) ∧ (∀ i : Fin 3, HasDerivAt (fun s ↦ p s i)
          (2 * g * ∑ k ∈ Finset.univ.erase i, (p t i + p t k) / (q t i - q t k) ^ 3) t) :=
  a2Q3_eom_of_odd_even (fun x ↦ 1 / x ^ 2) (fun a x ↦ a / x ^ 3) g hdist
    (roots_hasDerivAt (fun _ ↦ hasDerivAt_calogeroF) hdist) (fun _ _ ↦ by simp [calogeroF_apply])
    (fun _ _ ↦ by simp [calogeroFp_apply]) (fun _ _ ↦ by simp [calogeroF_apply])
    fun _ x hx ↦ by rw [calogeroF_apply, calogeroFp_apply]; field_simp [hx]
/-- Explicit $A_2$-Calogero–Moser $Q_2$-flow equations of motion (`Calogero.tex:373`). -/
theorem a2CM_q2_eom_iff (g : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hdist : ∀ i j : Fin 3, i ≠ j → q t i ≠ q t j) :
    A2Q2FlowODE calogeroMoserF calogeroMoserFp g q p t ↔
      (∀ i : Fin 3, HasDerivAt (fun s ↦ q s i) (p t i) t) ∧ (∀ i : Fin 3, HasDerivAt
        (fun s ↦ p s i) (2 * g * ∑ k ∈ Finset.univ.erase i, Real.coth (q t i - q t k) /
          Real.sinh (q t i - q t k) ^ 2) t) :=
  a2Q2_eom_of_odd_even (fun x ↦ Real.coth x / Real.sinh x ^ 2) g hdist
    (roots_hasDerivAt (fun _ ↦ hasDerivAt_calogeroMoserF) hdist)
    (fun _ _ ↦ by simp [calogeroMoserF_apply, Real.sinh_neg])
    (fun _ _ ↦ by simp [calogeroMoserFp_apply, Real.cosh_neg, Real.sinh_neg])
    fun _ _ ↦ by rw [calogeroMoserF_apply, calogeroMoserFp_apply, Real.coth_def]; ring
/-- Explicit $A_2$-Calogero–Moser $Q_3$-flow equations of motion (`Calogero.tex:377–378`). -/
theorem a2CM_q3_eom_iff (g : ℝ) (q p : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hdist : ∀ i j : Fin 3, i ≠ j → q t i ≠ q t j) :
    A2Q3FlowODE calogeroMoserF calogeroMoserFp g q p t ↔
      (∀ i : Fin 3, HasDerivAt (fun s ↦ q s i) (p t i ^ 2 + g * ∑ k ∈ Finset.univ.erase i,
        1 / Real.sinh (q t i - q t k) ^ 2) t) ∧ (∀ i : Fin 3, HasDerivAt (fun s ↦ p s i)
          (2 * g * ∑ k ∈ Finset.univ.erase i, (p t i + p t k) * Real.coth (q t i - q t k) /
            Real.sinh (q t i - q t k) ^ 2) t) :=
  a2Q3_eom_of_odd_even (fun x ↦ 1 / Real.sinh x ^ 2)
    (fun a x ↦ a * Real.coth x / Real.sinh x ^ 2) g hdist
    (roots_hasDerivAt (fun _ ↦ hasDerivAt_calogeroMoserF) hdist)
    (fun _ _ ↦ by simp [calogeroMoserF_apply, Real.sinh_neg])
    (fun _ _ ↦ by simp [calogeroMoserFp_apply, Real.cosh_neg, Real.sinh_neg])
    (fun _ _ ↦ by simp [calogeroMoserF_apply])
    fun _ _ _ ↦ by rw [calogeroMoserF_apply, calogeroMoserFp_apply, Real.coth_def]; ring

/-! ### 2. Marchioro Analytical $A_2$-Calogero Solution (`Calogero.tex:253–273`) -/

/-- Parameter $\kappa = \sqrt{1 - 9g / (2B^2)}$ in Marchioro's solution (`Calogero.tex:264`). -/
noncomputable def marchioroKappa (g B : ℝ) : ℝ := Real.sqrt (1 - 9 * g / (2 * B ^ 2))
theorem marchioroKappa_def (g B : ℝ) :
    marchioroKappa g B = Real.sqrt (1 - 9 * g / (2 * B ^ 2)) := by rfl
/-- Radial coordinate $r(t) = \sqrt{B^2 / E + 2 E (t - t_0)^2}$ (`Calogero.tex:263`). -/
noncomputable def marchioroR (E B t₀ t : ℝ) : ℝ := Real.sqrt (B ^ 2 / E + 2 * E * (t - t₀) ^ 2)
theorem marchioroR_def (E B t₀ t : ℝ) :
    marchioroR E B t₀ t = Real.sqrt (B ^ 2 / E + 2 * E * (t - t₀) ^ 2) := by rfl
/-- Auxiliary angle $\theta(t)$ (`Calogero.tex:261`). -/
noncomputable def marchioroTheta (E B g φ₀ t₀ t : ℝ) : ℝ :=
  Real.arcsin (Real.cos (3 * φ₀) / marchioroKappa g B) -
    3 * Real.arctan (Real.sqrt 2 * E * (t - t₀) / B)
theorem marchioroTheta_def (E B g φ₀ t₀ t : ℝ) : marchioroTheta E B g φ₀ t₀ t =
    Real.arcsin (Real.cos (3 * φ₀) / marchioroKappa g B) -
      3 * Real.arctan (Real.sqrt 2 * E * (t - t₀) / B) := by rfl
/-- Polar angle $\phi(t) = \frac{1}{3} \arccos(\kappa \sin\theta(t))$ (`Calogero.tex:261`). -/
noncomputable def marchioroPhi (E B g φ₀ t₀ t : ℝ) : ℝ :=
  (1 / 3 : ℝ) * Real.arccos (marchioroKappa g B * Real.sin (marchioroTheta E B g φ₀ t₀ t))
theorem marchioroPhi_def (E B g φ₀ t₀ t : ℝ) : marchioroPhi E B g φ₀ t₀ t = (1 / 3 : ℝ) *
    Real.arccos (marchioroKappa g B * Real.sin (marchioroTheta E B g φ₀ t₀ t)) := by rfl
private noncomputable def marchioroTrig (φ : ℝ) : Fin 3 → ℝ
  | 0 => (1 / Real.sqrt 6) * Real.cos φ + (1 / Real.sqrt 2) * Real.sin φ
  | 1 => (1 / Real.sqrt 6) * Real.cos φ - (1 / Real.sqrt 2) * Real.sin φ
  | 2 => -(2 / Real.sqrt 6) * Real.cos φ
private noncomputable def marchioroTrigDeriv (φ : ℝ) : Fin 3 → ℝ
  | 0 => -(1 / Real.sqrt 6) * Real.sin φ + (1 / Real.sqrt 2) * Real.cos φ
  | 1 => -(1 / Real.sqrt 6) * Real.sin φ - (1 / Real.sqrt 2) * Real.cos φ
  | 2 => (2 / Real.sqrt 6) * Real.sin φ
/-- Marchioro analytical trajectory $q(t)$ (`Calogero.tex:255–257`). -/
noncomputable def marchioroQ (R₀ R₁ E B g φ₀ t₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let r := marchioroR E B t₀ t; let φ := marchioroPhi E B g φ₀ t₀ t
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => R₀ + R₁ * t + (1 / Real.sqrt 6) * r * Real.cos φ + (1 / Real.sqrt 2) * r * Real.sin φ
    | 1 => R₀ + R₁ * t + (1 / Real.sqrt 6) * r * Real.cos φ - (1 / Real.sqrt 2) * r * Real.sin φ
    | 2 => R₀ + R₁ * t - (2 / Real.sqrt 6) * r * Real.cos φ
@[simp] theorem marchioroQ_zero (R₀ R₁ E B g φ₀ t₀ t : ℝ) : marchioroQ R₀ R₁ E B g φ₀ t₀ t 0 =
    R₀ + R₁ * t + (1 / Real.sqrt 6) * marchioroR E B t₀ t * Real.cos (marchioroPhi E B g φ₀ t₀ t) +
      (1 / Real.sqrt 2) * marchioroR E B t₀ t * Real.sin (marchioroPhi E B g φ₀ t₀ t) := by rfl
@[simp] theorem marchioroQ_one (R₀ R₁ E B g φ₀ t₀ t : ℝ) : marchioroQ R₀ R₁ E B g φ₀ t₀ t 1 =
    R₀ + R₁ * t + (1 / Real.sqrt 6) * marchioroR E B t₀ t * Real.cos (marchioroPhi E B g φ₀ t₀ t) -
      (1 / Real.sqrt 2) * marchioroR E B t₀ t * Real.sin (marchioroPhi E B g φ₀ t₀ t) := by rfl
@[simp] theorem marchioroQ_two (R₀ R₁ E B g φ₀ t₀ t : ℝ) : marchioroQ R₀ R₁ E B g φ₀ t₀ t 2 =
    R₀ + R₁ * t - (2 / Real.sqrt 6) * marchioroR E B t₀ t *
      Real.cos (marchioroPhi E B g φ₀ t₀ t) := by rfl
/-- Radial velocity $\dot{r}(t) = 2 E (t - t_0) / r(t)$. -/
noncomputable def marchioroRp (E B t₀ t : ℝ) : ℝ := 2 * E * (t - t₀) / marchioroR E B t₀ t
theorem marchioroRp_def (E B t₀ t : ℝ) :
    marchioroRp E B t₀ t = 2 * E * (t - t₀) / marchioroR E B t₀ t := by rfl
/-- Angular velocity $\dot{\phi}(t)$ (`Calogero.tex:261`). -/
noncomputable def marchioroPhip (E B g φ₀ t₀ t : ℝ) : ℝ :=
  Real.sqrt 2 * B * marchioroKappa g B * Real.cos (marchioroTheta E B g φ₀ t₀ t) /
    (marchioroR E B t₀ t ^ 2 * Real.sin (3 * marchioroPhi E B g φ₀ t₀ t))
theorem marchioroPhip_def (E B g φ₀ t₀ t : ℝ) : marchioroPhip E B g φ₀ t₀ t =
    Real.sqrt 2 * B * marchioroKappa g B * Real.cos (marchioroTheta E B g φ₀ t₀ t) /
      (marchioroR E B t₀ t ^ 2 * Real.sin (3 * marchioroPhi E B g φ₀ t₀ t)) := by rfl
/-- Momentum trajectory $p(t) = \dot{q}(t)$ for Marchioro's analytical solution. -/
noncomputable def marchioroP (R₁ E B g φ₀ t₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let r := marchioroR E B t₀ t; let φ := marchioroPhi E B g φ₀ t₀ t
  let rp := marchioroRp E B t₀ t; let φp := marchioroPhip E B g φ₀ t₀ t
  let dζ := rp * Real.cos φ - r * φp * Real.sin φ; let dη := rp * Real.sin φ + r * φp * Real.cos φ
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => R₁ + (1 / Real.sqrt 6) * dζ + (1 / Real.sqrt 2) * dη
    | 1 => R₁ + (1 / Real.sqrt 6) * dζ - (1 / Real.sqrt 2) * dη
    | 2 => R₁ - (2 / Real.sqrt 6) * dζ
@[simp] theorem marchioroP_zero (R₁ E B g φ₀ t₀ t : ℝ) : marchioroP R₁ E B g φ₀ t₀ t 0 =
    R₁ + (1 / Real.sqrt 6) * (marchioroRp E B t₀ t * Real.cos (marchioroPhi E B g φ₀ t₀ t) -
      marchioroR E B t₀ t * marchioroPhip E B g φ₀ t₀ t * Real.sin (marchioroPhi E B g φ₀ t₀ t)) +
    (1 / Real.sqrt 2) * (marchioroRp E B t₀ t * Real.sin (marchioroPhi E B g φ₀ t₀ t) +
      marchioroR E B t₀ t * marchioroPhip E B g φ₀ t₀ t * Real.cos (marchioroPhi E B g φ₀ t₀ t)) :=
  by rfl
@[simp] theorem marchioroP_one (R₁ E B g φ₀ t₀ t : ℝ) : marchioroP R₁ E B g φ₀ t₀ t 1 =
    R₁ + (1 / Real.sqrt 6) * (marchioroRp E B t₀ t * Real.cos (marchioroPhi E B g φ₀ t₀ t) -
      marchioroR E B t₀ t * marchioroPhip E B g φ₀ t₀ t * Real.sin (marchioroPhi E B g φ₀ t₀ t)) -
    (1 / Real.sqrt 2) * (marchioroRp E B t₀ t * Real.sin (marchioroPhi E B g φ₀ t₀ t) +
      marchioroR E B t₀ t * marchioroPhip E B g φ₀ t₀ t * Real.cos (marchioroPhi E B g φ₀ t₀ t)) :=
  by rfl
@[simp] theorem marchioroP_two (R₁ E B g φ₀ t₀ t : ℝ) : marchioroP R₁ E B g φ₀ t₀ t 2 =
    R₁ - (2 / Real.sqrt 6) * (marchioroRp E B t₀ t * Real.cos (marchioroPhi E B g φ₀ t₀ t) -
      marchioroR E B t₀ t * marchioroPhip E B g φ₀ t₀ t * Real.sin (marchioroPhi E B g φ₀ t₀ t)) :=
  by rfl
/-- Initial scale parameter $\lambda$ in terms of initial coordinates (`Calogero.tex:272`). -/
noncomputable def marchioroLambda (q₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (q₀ 0 ^ 2 + q₀ 1 ^ 2 + q₀ 2 ^ 2 - q₀ 0 * q₀ 1 - q₀ 0 * q₀ 2 - q₀ 1 * q₀ 2)
theorem marchioroLambda_def (q₀ : EuclideanSpace ℝ (Fin 3)) : marchioroLambda q₀ = Real.sqrt
    (q₀ 0 ^ 2 + q₀ 1 ^ 2 + q₀ 2 ^ 2 - q₀ 0 * q₀ 1 - q₀ 0 * q₀ 2 - q₀ 1 * q₀ 2) := by rfl
/-- Initial angle $\phi_0$ from initial coordinates (`Calogero.tex:268`). -/
noncomputable def marchioroPhi₀FromInit (q₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos ((q₀ 0 + q₀ 1 - 2 * q₀ 2) / (2 * marchioroLambda q₀))
theorem marchioroPhi₀FromInit_def (q₀ : EuclideanSpace ℝ (Fin 3)) : marchioroPhi₀FromInit q₀ =
    Real.arccos ((q₀ 0 + q₀ 1 - 2 * q₀ 2) / (2 * marchioroLambda q₀)) := by rfl
/-- Angular constant $B = \lambda \sqrt{2 E / 3}$ from initial coordinates (`Calogero.tex:268`). -/
noncomputable def marchioroBFromInit (E : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  marchioroLambda q₀ * Real.sqrt ((2 / 3 : ℝ) * E)
theorem marchioroBFromInit_def (E : ℝ) (q₀ : EuclideanSpace ℝ (Fin 3)) :
    marchioroBFromInit E q₀ = marchioroLambda q₀ * Real.sqrt ((2 / 3 : ℝ) * E) := by rfl

/-! ### 3. Marchioro ODE Verification, Invariants, and Initial Evaluation -/

private lemma marchioroQ_eq_trig (R₀ R₁ E B g φ₀ t₀ t : ℝ) (i : Fin 3) :
    marchioroQ R₀ R₁ E B g φ₀ t₀ t i =
      R₀ + R₁ * t + marchioroR E B t₀ t * marchioroTrig (marchioroPhi E B g φ₀ t₀ t) i := by
  revert i; refine forall_fin3 ?_ ?_ ?_ <;> (simp [marchioroTrig]; ring)
private lemma marchioroP_eq_trig (R₁ E B g φ₀ t₀ t : ℝ) (i : Fin 3) :
    marchioroP R₁ E B g φ₀ t₀ t i = R₁ + marchioroRp E B t₀ t * marchioroTrig
      (marchioroPhi E B g φ₀ t₀ t) i + marchioroR E B t₀ t * marchioroPhip E B g φ₀ t₀ t *
        marchioroTrigDeriv (marchioroPhi E B g φ₀ t₀ t) i := by
  revert i; refine forall_fin3 ?_ ?_ ?_ <;> (simp [marchioroTrig, marchioroTrigDeriv]; ring)
private lemma marchioroKappa_bounds {g B : ℝ} (hg : 0 < g) (hB : 0 < B)
    (hκ : 9 * g < 2 * B ^ 2) : 0 < marchioroKappa g B ∧ marchioroKappa g B < 1 ∧
      marchioroKappa g B ^ 2 = 1 - 9 * g / (2 * B ^ 2) := by
  have h1 : 0 < 1 - 9 * g / (2 * B ^ 2) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hκ)
  rw [marchioroKappa_def]
  exact ⟨Real.sqrt_pos.mpr h1, (Real.sqrt_lt' one_pos).mpr
    (by linarith [show 0 < 9 * g / (2 * B ^ 2) by positivity]), Real.sq_sqrt h1.le⟩
private lemma marchioroR_pos (E B t₀ t : ℝ) (hE : 0 < E) (hB : 0 < B) :
    0 < marchioroR E B t₀ t ∧ marchioroR E B t₀ t ^ 2 = B ^ 2 / E + 2 * E * (t - t₀) ^ 2 := by
  have hpos : 0 < B ^ 2 / E + 2 * E * (t - t₀) ^ 2 := by positivity
  rw [marchioroR_def]; exact ⟨Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩
private lemma marchioroPhi_range (E B g φ₀ t₀ t : ℝ) (hg : 0 < g) (hB : 0 < B)
    (hκ : 9 * g < 2 * B ^ 2) : 0 < marchioroPhi E B g φ₀ t₀ t ∧
      marchioroPhi E B g φ₀ t₀ t < π / 3 ∧ 0 < Real.sin (3 * marchioroPhi E B g φ₀ t₀ t) ∧
      Real.cos (3 * marchioroPhi E B g φ₀ t₀ t) =
        marchioroKappa g B * Real.sin (marchioroTheta E B g φ₀ t₀ t) ∧
      Real.sin (3 * marchioroPhi E B g φ₀ t₀ t) =
        Real.sqrt (1 - (marchioroKappa g B * Real.sin (marchioroTheta E B g φ₀ t₀ t)) ^ 2) ∧
      marchioroKappa g B * Real.sin (marchioroTheta E B g φ₀ t₀ t) ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨hκpos, hκlt, _⟩ := marchioroKappa_bounds hg hB hκ
  have habs : |marchioroKappa g B * Real.sin (marchioroTheta E B g φ₀ t₀ t)| < 1 := by
    rw [abs_mul, abs_of_pos hκpos]
    exact (mul_le_of_le_one_right hκpos.le (Real.abs_sin_le_one _)).trans_lt hκlt
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp habs
  have h3φ : 3 * marchioroPhi E B g φ₀ t₀ t =
      Real.arccos (marchioroKappa g B * Real.sin (marchioroTheta E B g φ₀ t₀ t)) := by
    rw [marchioroPhi_def]; ring
  refine ⟨by linarith [Real.arccos_pos.mpr hu_hi], by linarith [Real.arccos_lt_pi.mpr hu_lo],
    ?_, ?_, ?_, ⟨hu_lo, hu_hi⟩⟩
  · rw [h3φ]
    exact Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hu_hi) (Real.arccos_lt_pi.mpr hu_lo)
  · rw [h3φ]; exact Real.cos_arccos hu_lo.le hu_hi.le
  · rw [h3φ]; exact Real.sin_arccos _
/-- For any `t : ℝ`, `marchioroPhi` stays strictly in `(0, π / 3)`. -/
theorem marchioroPhi_mem_Ioo {E B g φ₀ t₀ : ℝ} (hg : 0 < g) (hB : 0 < B)
    (hκ : 9 * g < 2 * B ^ 2) (t : ℝ) :
    0 < marchioroPhi E B g φ₀ t₀ t ∧ marchioroPhi E B g φ₀ t₀ t < π / 3 :=
  let h := marchioroPhi_range E B g φ₀ t₀ t hg hB hκ; ⟨h.1, h.2.1⟩
private lemma sin_three_mul_real (φ : ℝ) :
    Real.sin (3 * φ) = 3 * Real.sin φ * Real.cos φ ^ 2 - Real.sin φ ^ 3 := by
  rw [show 3 * φ = 2 * φ + φ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination Real.sin φ * Real.sin_sq_add_cos_sq φ
private lemma cos_three_mul_real (φ : ℝ) :
    Real.cos (3 * φ) = Real.cos φ ^ 3 - 3 * Real.sin φ ^ 2 * Real.cos φ := by
  rw [show 3 * φ = 2 * φ + φ by ring, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']; ring
private lemma sin_three_mul_fact (φ : ℝ) : Real.sin (3 * φ) =
    Real.sin φ * (Real.sqrt 3 * Real.cos φ - Real.sin φ) *
      (Real.sqrt 3 * Real.cos φ + Real.sin φ) := by
  rw [sin_three_mul_real]; linear_combination -(Real.sin φ * Real.cos φ ^ 2) * sqrt3_sq
private lemma root3_cos_sub_sin_pos_of_Ioo {φ : ℝ} (h0 : 0 < φ) (hpi : φ < π / 3) :
    0 < Real.sin φ ∧ 0 < Real.sqrt 3 * Real.cos φ - Real.sin φ := by
  have hs2 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < π / 3 - φ) (by linarith [Real.pi_pos])
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hs2
  exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]), by linarith⟩
private lemma marchioroQ_diffs (R₀ R₁ E B g φ₀ t₀ t : ℝ) :
    marchioroQ R₀ R₁ E B g φ₀ t₀ t 0 - marchioroQ R₀ R₁ E B g φ₀ t₀ t 1 =
        Real.sqrt 2 * marchioroR E B t₀ t * Real.sin (marchioroPhi E B g φ₀ t₀ t) ∧
      marchioroQ R₀ R₁ E B g φ₀ t₀ t 1 - marchioroQ R₀ R₁ E B g φ₀ t₀ t 2 =
        (marchioroR E B t₀ t / Real.sqrt 2) * (Real.sqrt 3 *
          Real.cos (marchioroPhi E B g φ₀ t₀ t) - Real.sin (marchioroPhi E B g φ₀ t₀ t)) ∧
      marchioroQ R₀ R₁ E B g φ₀ t₀ t 0 - marchioroQ R₀ R₁ E B g φ₀ t₀ t 2 =
        (marchioroR E B t₀ t / Real.sqrt 2) * (Real.sqrt 3 *
          Real.cos (marchioroPhi E B g φ₀ t₀ t) + Real.sin (marchioroPhi E B g φ₀ t₀ t)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [marchioroQ_zero, marchioroQ_one, marchioroQ_two]
  · field_simp; ring_nf; rw [sqrt2_sq]; ring
  · rw [sqrt6_eq]; field_simp; ring_nf; rw [sqrt3_sq]; ring
  · rw [sqrt6_eq]; field_simp; ring_nf; rw [sqrt3_sq]; ring
/-- Strict spatial ordering `q₂(t) < q₁(t) < q₀(t)` along Marchioro's trajectory for all `t : ℝ`.
-/
theorem marchioro_ordering {R₀ R₁ E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) (t : ℝ) :
    marchioroQ R₀ R₁ E B g φ₀ t₀ t 2 < marchioroQ R₀ R₁ E B g φ₀ t₀ t 1 ∧
      marchioroQ R₀ R₁ E B g φ₀ t₀ t 1 < marchioroQ R₀ R₁ E B g φ₀ t₀ t 0 := by
  obtain ⟨h0, hpi⟩ := marchioroPhi_mem_Ioo (E := E) (φ₀ := φ₀) (t₀ := t₀) hg hB hκ t
  obtain ⟨_, _⟩ := root3_cos_sub_sin_pos_of_Ioo h0 hpi
  obtain ⟨_, _⟩ := marchioroR_pos E B t₀ t hE hB
  obtain ⟨hq10, hq21, _⟩ := marchioroQ_diffs R₀ R₁ E B g φ₀ t₀ t
  exact ⟨sub_pos.mp (by rw [hq21]; positivity), sub_pos.mp (by rw [hq10]; positivity)⟩
/-- Pairwise non-collision along Marchioro's trajectory for all `t : ℝ`. -/
theorem marchioro_noncollision {R₀ R₁ E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) (t : ℝ) (i j : Fin 3) (hij : i ≠ j) :
    marchioroQ R₀ R₁ E B g φ₀ t₀ t i ≠ marchioroQ R₀ R₁ E B g φ₀ t₀ t j := by
  obtain ⟨h21, h10⟩ := marchioro_ordering (R₀ := R₀) (R₁ := R₁) (φ₀ := φ₀) (t₀ := t₀) hE hB hg hκ t
  have h20 := h21.trans h10
  revert i j hij; exact forall_fin3
    (forall_fin3 (fun h ↦ absurd rfl h) (fun _ ↦ h10.ne') (fun _ ↦ h20.ne'))
    (forall_fin3 (fun _ ↦ h10.ne) (fun h ↦ absurd rfl h) (fun _ ↦ h21.ne'))
    (forall_fin3 (fun _ ↦ h20.ne) (fun _ ↦ h21.ne) (fun h ↦ absurd rfl h))
/-- Center-of-mass coordinate along Marchioro's trajectory (`Calogero.tex:255–257`). -/
theorem marchioro_comCoord (R₀ R₁ E B g φ₀ t₀ t : ℝ) :
    comCoord (marchioroQ R₀ R₁ E B g φ₀ t₀ t, marchioroP R₁ E B g φ₀ t₀ t) = 3 * (R₀ + R₁ * t) := by
  rw [comCoord_def, Fin.sum_univ_three]; simp; ring
/-- Total momentum along Marchioro's trajectory. -/
theorem marchioro_a2Q1 (R₀ R₁ E B g φ₀ t₀ t : ℝ) :
    a2Q1 (marchioroQ R₀ R₁ E B g φ₀ t₀ t, marchioroP R₁ E B g φ₀ t₀ t) = 3 * R₁ := by
  rw [a2Q1_def]; simp; ring
private lemma marchioro_rp_phip_sq {E B g φ₀ t₀ t : ℝ} (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) :
    marchioroRp E B t₀ t ^ 2 = 2 * E - 2 * B ^ 2 / marchioroR E B t₀ t ^ 2 ∧
      marchioroR E B t₀ t ^ 2 * marchioroPhip E B g φ₀ t₀ t ^ 2 = 2 * B ^ 2 /
        marchioroR E B t₀ t ^ 2 -
          9 * g / (marchioroR E B t₀ t ^ 2 * Real.sin (3 * marchioroPhi E B g φ₀ t₀ t) ^ 2) := by
  obtain ⟨hrpos, hr2⟩ := marchioroR_pos E B t₀ t hE hB
  obtain ⟨_, _, hs3pos, hcos3, _, _⟩ := marchioroPhi_range E B g φ₀ t₀ t hg hB hκ
  obtain ⟨_, _, hκ2⟩ := marchioroKappa_bounds hg hB hκ
  refine ⟨?_, ?_⟩
  · rw [marchioroRp_def, div_pow, show (2 * E * (t - t₀)) ^ 2 = 2 * E * marchioroR E B t₀ t ^ 2 -
      2 * B ^ 2 by rw [hr2]; field_simp [hE.ne']; ring]; field_simp [hrpos.ne']
  · rw [marchioroPhip_def, div_pow, show (Real.sqrt 2 * B * marchioroKappa g B * Real.cos
      (marchioroTheta E B g φ₀ t₀ t)) ^ 2 = 2 * B ^ 2 * Real.sin (3 * marchioroPhi E B g φ₀ t₀ t)
        ^ 2 - 9 * g by rw [mul_pow, mul_pow, mul_pow, sqrt2_sq, Real.cos_sq', mul_sub, mul_one,
          mul_assoc (2 * B ^ 2), ← mul_pow, ← hcos3, Real.cos_sq', hκ2]; field_simp [hB.ne']; ring]
    field_simp [hrpos.ne', hs3pos.ne']
/-- Conserved energy `Q₂ = (3 / 2) * R₁^2 + E` along Marchioro's analytical solution. -/
theorem marchioro_energy {R₀ R₁ E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) (t : ℝ) :
    a2Q2 calogeroF g (marchioroQ R₀ R₁ E B g φ₀ t₀ t, marchioroP R₁ E B g φ₀ t₀ t) =
      (3 / 2 : ℝ) * R₁ ^ 2 + E := by
  obtain ⟨hrpos, _⟩ := marchioroR_pos E B t₀ t hE hB
  obtain ⟨_, _, hs3pos, _, _, _⟩ := marchioroPhi_range E B g φ₀ t₀ t hg hB hκ
  obtain ⟨hrp2, hφp2⟩ := marchioro_rp_phip_sq (E := E) (φ₀ := φ₀) (t₀ := t₀) (t := t) hE hB hg hκ
  obtain ⟨hd01, hd12, hd02⟩ := marchioroQ_diffs R₀ R₁ E B g φ₀ t₀ t
  set r := marchioroR E B t₀ t; set φ := marchioroPhi E B g φ₀ t₀ t; set s := Real.sin φ
  set c := Real.cos φ; set m := Real.sqrt 3 * c - s; set p := Real.sqrt 3 * c + s
  have hs3_eq : Real.sin (3 * φ) = s * m * p := sin_three_mul_fact φ
  have ⟨hs, hm, hp⟩ : s ≠ 0 ∧ m ≠ 0 ∧ p ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact hs3pos.ne' (by rw [hs3_eq, h]; ring)
  have hpot : 1 / (Real.sqrt 2 * r * s) ^ 2 + 1 / (r / Real.sqrt 2 * m) ^ 2 +
      1 / (r / Real.sqrt 2 * p) ^ 2 = 9 / (2 * r ^ 2 * Real.sin (3 * φ) ^ 2) := by
    calc _ = (1 / r ^ 2) * (1 / (2 * s ^ 2) + 2 / m ^ 2 + 2 / p ^ 2) := by
          field_simp [hrpos.ne', hs, hm, hp]; rw [sqrt2_sq, sqrt2_pow4]; ring
      _ = _ := by
          rw [hs3_eq]; field_simp [hrpos.ne', hs, hm, hp]; dsimp [m, p]; ring_nf
          rw [sqrt3_sq, sqrt3_pow4]
          linear_combination 9 * (c ^ 2 + s ^ 2 + 1) * Real.sin_sq_add_cos_sq φ
  have hkin : (1 / 2 : ℝ) * (marchioroP R₁ E B g φ₀ t₀ t 0 ^ 2 + marchioroP R₁ E B g φ₀ t₀ t 1 ^ 2
        + marchioroP R₁ E B g φ₀ t₀ t 2 ^ 2) = (3 / 2 : ℝ) * R₁ ^ 2 +
      (1 / 2 : ℝ) * (marchioroRp E B t₀ t ^ 2 + r ^ 2 * marchioroPhip E B g φ₀ t₀ t ^ 2) := by
    simp only [marchioroP_zero, marchioroP_one, marchioroP_two, one_div]; ring_nf
    simp only [inv_pow, sqrt2_sq, sqrt6_sq]; ring_nf; linear_combination
      (marchioroRp E B t₀ t ^ 2 / 2 + r ^ 2 * marchioroPhip E B g φ₀ t₀ t ^ 2 / 2) *
        Real.sin_sq_add_cos_sq φ
  rw [a2Q2_def, inner_a2Root_zero, inner_a2Root_one, inner_a2Root_two, calogeroF_apply,
    calogeroF_apply, calogeroF_apply, hd01, hd12, hd02, hkin, hrp2, hφp2]
  simp only [one_div, inv_pow] at hpot ⊢; linear_combination g * hpot
private lemma hasDerivAt_marchioroTrig (φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun x ↦ marchioroTrig x i) (marchioroTrigDeriv φ i) φ := by
  have hc := Real.hasDerivAt_cos φ; have hs := Real.hasDerivAt_sin φ
  revert i; refine forall_fin3 ?_ ?_ ?_ <;> (simp only [marchioroTrig, marchioroTrigDeriv]; first
    | exact ((hc.const_mul _).add (hs.const_mul _)).congr_deriv (by ring)
    | exact ((hc.const_mul _).sub (hs.const_mul _)).congr_deriv (by ring)
    | exact (hc.const_mul _).congr_deriv (by ring))
private lemma hasDerivAt_marchioroTrigDeriv (φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun x ↦ marchioroTrigDeriv x i) (-marchioroTrig φ i) φ := by
  have hc := Real.hasDerivAt_cos φ; have hs := Real.hasDerivAt_sin φ
  revert i; refine forall_fin3 ?_ ?_ ?_ <;> (simp only [marchioroTrig, marchioroTrigDeriv]; first
    | exact ((hs.const_mul _).add (hc.const_mul _)).congr_deriv (by ring)
    | exact ((hs.const_mul _).sub (hc.const_mul _)).congr_deriv (by ring)
    | exact (hs.const_mul _).congr_deriv (by ring))
private lemma hasDerivAt_marchioroR (E B t₀ : ℝ) (hE : 0 < E) (hB : 0 < B) (t : ℝ) :
    HasDerivAt (marchioroR E B t₀) (marchioroRp E B t₀ t) t := by
  have hpos : 0 < B ^ 2 / E + 2 * E * (t - t₀) ^ 2 := by positivity
  refine ((((((hasDerivAt_id' t).sub_const t₀).fun_pow 2).const_mul (2 * E)).const_add
    (B ^ 2 / E)).sqrt hpos.ne').congr_deriv ?_
  rw [marchioroRp_def, marchioroR_def]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
private lemma hasDerivAt_marchioroTheta (E B g φ₀ t₀ : ℝ) (hE : 0 < E) (hB : 0 < B) (t : ℝ) :
    HasDerivAt (marchioroTheta E B g φ₀ t₀) (-3 * Real.sqrt 2 * B / marchioroR E B t₀ t ^ 2) t := by
  obtain ⟨hrpos, hr2⟩ := marchioroR_pos E B t₀ t hE hB
  refine ((((Real.hasDerivAt_arctan _).comp t ((((hasDerivAt_id' t).sub_const t₀).const_mul
    (Real.sqrt 2 * E)).div_const B)).const_mul 3).const_sub _).congr_deriv ?_
  rw [show 1 + (Real.sqrt 2 * E * (t - t₀) / B) ^ 2 = E * marchioroR E B t₀ t ^ 2 / B ^ 2 by
    rw [hr2]; field_simp [hB.ne', hE.ne']; rw [sqrt2_sq]; ring]
  field_simp [hB.ne', hE.ne', hrpos.ne']
private lemma hasDerivAt_marchioroPhi (E B g φ₀ t₀ : ℝ) (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) (t : ℝ) :
    HasDerivAt (marchioroPhi E B g φ₀ t₀) (marchioroPhip E B g φ₀ t₀ t) t := by
  obtain ⟨_, _, hs3pos, _, hs3eq, hu⟩ := marchioroPhi_range E B g φ₀ t₀ t hg hB hκ
  obtain ⟨hrpos, _⟩ := marchioroR_pos E B t₀ t hE hB
  refine (((Real.hasDerivAt_arccos hu.1.ne' hu.2.ne).comp t (((hasDerivAt_marchioroTheta E B g φ₀ t₀
    hE hB t).sin).const_mul (marchioroKappa g B))).const_mul (1 / 3 : ℝ)).congr_deriv ?_
  rw [← hs3eq, marchioroPhip_def]; field_simp [hrpos.ne', hs3pos.ne']
private lemma hasDerivAt_marchioroRp (E B t₀ : ℝ) (hE : 0 < E) (hB : 0 < B) (t : ℝ) :
    HasDerivAt (marchioroRp E B t₀) (2 * B ^ 2 / marchioroR E B t₀ t ^ 3) t := by
  obtain ⟨hrpos, hr2⟩ := marchioroR_pos E B t₀ t hE hB
  refine ((by simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul (2 * E) :
    HasDerivAt (fun s ↦ 2 * E * (s - t₀)) (2 * E) t).div
      (hasDerivAt_marchioroR E B t₀ hE hB t) hrpos.ne').congr_deriv ?_
  rw [marchioroRp_def]; field_simp [hrpos.ne']; rw [hr2]; field_simp [hE.ne']; ring
private lemma hasDerivAt_marchioroPhip (E B g φ₀ t₀ : ℝ) (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) (t : ℝ) : HasDerivAt (marchioroPhip E B g φ₀ t₀)
      (27 * g * Real.cos (3 * marchioroPhi E B g φ₀ t₀ t) /
          (marchioroR E B t₀ t ^ 4 * Real.sin (3 * marchioroPhi E B g φ₀ t₀ t) ^ 3) -
        2 * marchioroRp E B t₀ t * marchioroPhip E B g φ₀ t₀ t / marchioroR E B t₀ t) t := by
  obtain ⟨hrpos, _⟩ := marchioroR_pos E B t₀ t hE hB
  obtain ⟨_, _, hs3pos, hcos3, _, _⟩ := marchioroPhi_range E B g φ₀ t₀ t hg hB hκ
  obtain ⟨_, hφp2⟩ := marchioro_rp_phip_sq (E := E) (φ₀ := φ₀) (t₀ := t₀) (t := t) hE hB hg hκ
  have hnum : HasDerivAt (fun s ↦ Real.sqrt 2 * B * marchioroKappa g B *
      Real.cos (marchioroTheta E B g φ₀ t₀ s))
      (6 * B ^ 2 * Real.cos (3 * marchioroPhi E B g φ₀ t₀ t) / marchioroR E B t₀ t ^ 2) t :=
    (((hasDerivAt_marchioroTheta E B g φ₀ t₀ hE hB t).cos).const_mul _).congr_deriv
      (by rw [hcos3]; field_simp [hrpos.ne']; rw [sqrt2_sq]; ring)
  refine (hnum.div (((hasDerivAt_marchioroR E B t₀ hE hB t).fun_pow 2).fun_mul
    (((hasDerivAt_marchioroPhi E B g φ₀ t₀ hE hB hg hκ t).const_mul 3).sin))
    (mul_ne_zero (pow_ne_zero 2 hrpos.ne') hs3pos.ne')).congr_deriv ?_
  rw [show Real.sqrt 2 * B * marchioroKappa g B * Real.cos (marchioroTheta E B g φ₀ t₀ t) =
      marchioroPhip E B g φ₀ t₀ t * marchioroR E B t₀ t ^ 2 *
        Real.sin (3 * marchioroPhi E B g φ₀ t₀ t) by
    rw [marchioroPhip_def]; field_simp [hrpos.ne', hs3pos.ne']]
  field_simp [hrpos.ne', hs3pos.ne'] at hφp2 ⊢
  linear_combination -3 * Real.cos (3 * marchioroPhi E B g φ₀ t₀ t) * hφp2
private lemma marchioro_force_match_trig {r φ g : ℝ} (hr : r ≠ 0) (hs3 : Real.sin (3 * φ) ≠ 0)
    (i : Fin 3) : (9 * g / (r ^ 3 * Real.sin (3 * φ) ^ 3)) *
      (Real.sin (3 * φ) * marchioroTrig φ i + 3 * Real.cos (3 * φ) * marchioroTrigDeriv φ i) =
      2 * g * ∑ k ∈ Finset.univ.erase i,
        1 / (r * marchioroTrig φ i - r * marchioroTrig φ k) ^ 3 := by
  have hs3_eq := sin_three_mul_fact φ; set s := Real.sin φ; set c := Real.cos φ
  set m := Real.sqrt 3 * c - s; set p := Real.sqrt 3 * c + s
  have ⟨hs, hm, hp⟩ : s ≠ 0 ∧ m ≠ 0 ∧ p ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact hs3 (by rw [hs3_eq, h]; ring)
  have hd01 : r * marchioroTrig φ 0 - r * marchioroTrig φ 1 = Real.sqrt 2 * r * s := by
    simp only [marchioroTrig]; field_simp; rw [sqrt2_sq]; ring
  have hd12 : r * marchioroTrig φ 1 - r * marchioroTrig φ 2 = (r / Real.sqrt 2) * m := by
    simp only [marchioroTrig]; rw [sqrt6_eq]; field_simp; dsimp [m]; ring_nf; rw [sqrt3_sq]; ring
  have hd02 : r * marchioroTrig φ 0 - r * marchioroTrig φ 2 = (r / Real.sqrt 2) * p := by
    simp only [marchioroTrig]; rw [sqrt6_eq]; field_simp; dsimp [p]; ring_nf; rw [sqrt3_sq]; ring
  set Z := (9 / Real.sin (3 * φ) ^ 3) * (Real.sin (3 * φ) * c - 3 * Real.cos (3 * φ) * s)
  set H := (9 / Real.sin (3 * φ) ^ 3) * (Real.sin (3 * φ) * s + 3 * Real.cos (3 * φ) * c)
  have hZ : (1 / Real.sqrt 6) * Z = 2 * Real.sqrt 2 * (1 / m ^ 3 + 1 / p ^ 3) := by
    have hmp3 : m ^ 3 + p ^ 3 = 6 * Real.sqrt 3 * c := by
      dsimp [m, p]; ring_nf; rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sqrt3_sq]
      linear_combination 6 * Real.sqrt 3 * c * Real.sin_sq_add_cos_sq φ
    rw [show 1 / m ^ 3 + 1 / p ^ 3 = 6 * Real.sqrt 3 * c / (m ^ 3 * p ^ 3) by
      field_simp [hm, hp]; rw [← hmp3]; ring]
    dsimp [Z]; rw [show Real.sin (3 * φ) * c - 3 * Real.cos (3 * φ) * s = 8 * s ^ 3 * c by
      rw [sin_three_mul_real, cos_three_mul_real]; ring, hs3_eq, sqrt6_eq]
    field_simp [hs, hm, hp]; ring_nf; rw [sqrt2_sq, sqrt3_sq]; ring
  have hH : (1 / Real.sqrt 2) * H =
      1 / (Real.sqrt 2 * s ^ 3) + 2 * Real.sqrt 2 * (1 / p ^ 3 - 1 / m ^ 3) := by
    rw [show 1 / (Real.sqrt 2 * s ^ 3) + 2 * Real.sqrt 2 * (1 / p ^ 3 - 1 / m ^ 3) =
        ((m * p) ^ 3 + 4 * s ^ 3 * (m ^ 3 - p ^ 3)) / (Real.sqrt 2 * s ^ 3 * m ^ 3 * p ^ 3) by
      field_simp [hs, hm, hp]; rw [sqrt2_sq]; ring]
    dsimp [H]; rw [show Real.sin (3 * φ) * s + 3 * Real.cos (3 * φ) * c =
        3 * c ^ 4 - 6 * s ^ 2 * c ^ 2 - s ^ 4 by rw [sin_three_mul_real, cos_three_mul_real]; ring,
      hs3_eq]; field_simp [hs, hm, hp]
    rw [show m ^ 3 * p ^ 3 = (m * p) ^ 3 by ring, show m * p = 3 * c ^ 2 - s ^ 2 by
      dsimp [m, p]; ring_nf; rw [sqrt3_sq]; ring, show m ^ 3 - p ^ 3 = -2 * s * (9 * c ^ 2 + s ^ 2)
      by dsimp [m, p]; ring_nf; rw [sqrt3_sq]; ring]
    linear_combination -9 * (3 * c ^ 4 - 6 * s ^ 2 * c ^ 2 - s ^ 4) * Real.sin_sq_add_cos_sq φ
  rw [sum_erase_fin3]; revert i; refine forall_fin3 ?_ ?_ ?_
  · rw [show (9 * g / (r ^ 3 * Real.sin (3 * φ) ^ 3)) * (Real.sin (3 * φ) * marchioroTrig φ 0 +
        3 * Real.cos (3 * φ) * marchioroTrigDeriv φ 0) = g * ((1 / Real.sqrt 6) * Z +
        (1 / Real.sqrt 2) * H) / r ^ 3 by simp only [marchioroTrig, marchioroTrigDeriv, Z, H]; ring,
      hd01, hd02, hZ, hH]; field_simp [hr, hs, hp]; simp only [sqrt2_sq, sqrt2_pow6]; ring
  · rw [show (9 * g / (r ^ 3 * Real.sin (3 * φ) ^ 3)) * (Real.sin (3 * φ) * marchioroTrig φ 1 +
        3 * Real.cos (3 * φ) * marchioroTrigDeriv φ 1) = g * ((1 / Real.sqrt 6) * Z -
        (1 / Real.sqrt 2) * H) / r ^ 3 by simp only [marchioroTrig, marchioroTrigDeriv, Z, H]; ring,
      show r * marchioroTrig φ 1 - r * marchioroTrig φ 0 = -(Real.sqrt 2 * r * s) by linarith,
      hd12, hZ, hH]; field_simp [hr, hs, hm]; simp only [sqrt2_sq, sqrt2_pow6]; ring
  · rw [show (9 * g / (r ^ 3 * Real.sin (3 * φ) ^ 3)) * (Real.sin (3 * φ) * marchioroTrig φ 2 +
        3 * Real.cos (3 * φ) * marchioroTrigDeriv φ 2) = g * (-2 * ((1 / Real.sqrt 6) * Z)) / r ^ 3
        by simp only [marchioroTrig, marchioroTrigDeriv, Z]; ring,
      show r * marchioroTrig φ 2 - r * marchioroTrig φ 0 = -(r / Real.sqrt 2 * p) by linarith,
      show r * marchioroTrig φ 2 - r * marchioroTrig φ 1 = -(r / Real.sqrt 2 * m) by linarith,
      hZ]; field_simp [hr, hm, hp]; simp only [sqrt2_sq]; ring
/-- Marchioro's analytical trajectory `(marchioroQ, marchioroP)` satisfies the $A_2$-Calogero
$Q_2$-flow Hamilton equations (`A2Q2FlowODE`) for every `t : ℝ` (`Calogero.tex:251–265`). -/
theorem marchioro_satisfies_q2_eom {R₀ R₁ E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) (t : ℝ) : A2Q2FlowODE calogeroF calogeroFp g
      (marchioroQ R₀ R₁ E B g φ₀ t₀) (marchioroP R₁ E B g φ₀ t₀) t := by
  have hdist := marchioro_noncollision (R₀ := R₀) (R₁ := R₁) (φ₀ := φ₀) (t₀ := t₀) hE hB hg hκ t
  rw [a2Calogero_q2_eom_iff g _ _ t hdist]
  obtain ⟨hrpos, _⟩ := marchioroR_pos E B t₀ t hE hB
  obtain ⟨_, _, hs3pos, _, _, _⟩ := marchioroPhi_range E B g φ₀ t₀ t hg hB hκ
  obtain ⟨_, hφp2⟩ := marchioro_rp_phip_sq (E := E) (φ₀ := φ₀) (t₀ := t₀) (t := t) hE hB hg hκ
  have hr := hasDerivAt_marchioroR E B t₀ hE hB t
  have hφ := hasDerivAt_marchioroPhi E B g φ₀ t₀ hE hB hg hκ t
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (((by simpa using ((hasDerivAt_id' t).const_mul R₁).const_add R₀ :
        HasDerivAt (fun s ↦ R₀ + R₁ * s) R₁ t).fun_add (hr.fun_mul
          ((hasDerivAt_marchioroTrig _ i).comp t hφ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ marchioroQ_eq_trig R₀ R₁ E B g φ₀ t₀ s i)).congr_deriv ?_
    dsimp [Function.comp_def]; rw [marchioroP_eq_trig]; ring
  · have hp := ((hasDerivAt_const t R₁).fun_add ((hasDerivAt_marchioroRp E B t₀ hE hB t).fun_mul
      ((hasDerivAt_marchioroTrig _ i).comp t hφ))).fun_add ((hr.fun_mul
        (hasDerivAt_marchioroPhip E B g φ₀ t₀ hE hB hg hκ t)).fun_mul
          ((hasDerivAt_marchioroTrigDeriv _ i).comp t hφ))
    refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      marchioroP_eq_trig R₁ E B g φ₀ t₀ s i)).congr_deriv ?_
    set r := marchioroR E B t₀ t; set φ := marchioroPhi E B g φ₀ t₀ t
    set rp := marchioroRp E B t₀ t; set φp := marchioroPhip E B g φ₀ t₀ t
    change r ^ 2 * φp ^ 2 = 2 * B ^ 2 / r ^ 2 - 9 * g / (r ^ 2 * Real.sin (3 * φ) ^ 2) at hφp2
    have hrpp : 2 * B ^ 2 / r ^ 3 - r * φp ^ 2 = 9 * g / (r ^ 3 * Real.sin (3 * φ) ^ 2) := by
      rw [show r * φp ^ 2 = r ^ 2 * φp ^ 2 / r by field_simp [hrpos.ne'], hφp2]
      field_simp [hrpos.ne', hs3pos.ne']; ring
    have hmid : (0 : ℝ) + (2 * B ^ 2 / r ^ 3 * ((fun x ↦ marchioroTrig x i) ∘
          marchioroPhi E B g φ₀ t₀) t + rp * (marchioroTrigDeriv φ i * φp)) +
        ((rp * φp + r * (27 * g * Real.cos (3 * φ) / (r ^ 4 * Real.sin (3 * φ) ^ 3) -
          2 * rp * φp / r)) * ((fun x ↦ marchioroTrigDeriv x i) ∘ marchioroPhi E B g φ₀ t₀) t +
          r * φp * (-marchioroTrig φ i * φp)) =
        (9 * g / (r ^ 3 * Real.sin (3 * φ) ^ 3)) * (Real.sin (3 * φ) *
          marchioroTrig φ i + 3 * Real.cos (3 * φ) * marchioroTrigDeriv φ i) := by
      have hmid0 : (0 : ℝ) + (2 * B ^ 2 / r ^ 3 * ((fun x ↦ marchioroTrig x i) ∘
            marchioroPhi E B g φ₀ t₀) t + rp * (marchioroTrigDeriv φ i * φp)) +
          ((rp * φp + r * (27 * g * Real.cos (3 * φ) / (r ^ 4 * Real.sin (3 * φ) ^ 3) -
            2 * rp * φp / r)) * ((fun x ↦ marchioroTrigDeriv x i) ∘
              marchioroPhi E B g φ₀ t₀) t + r * φp * (-marchioroTrig φ i * φp)) =
          marchioroTrig φ i * (2 * B ^ 2 / r ^ 3 - r * φp ^ 2) +
            marchioroTrigDeriv φ i * (r * (27 * g * Real.cos (3 * φ) /
              (r ^ 4 * Real.sin (3 * φ) ^ 3) - 2 * rp * φp / r) + 2 * rp * φp) := by
        dsimp [Function.comp_def]; ring
      rw [hmid0, hrpp]; field_simp [hrpos.ne', hs3pos.ne']; ring
    rw [hmid, marchioro_force_match_trig hrpos.ne' hs3pos.ne' i]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
      congr 2; simp only [marchioroQ_eq_trig]; ring)
/-- Marchioro's analytical solution gives a Lax pair `(a2LaxL, a2LaxM2)` for all `t : ℝ`. -/
theorem marchioro_isLaxPairAt {R₀ R₁ E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) (t : ℝ) : Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF g
      (marchioroQ R₀ R₁ E B g φ₀ t₀ s, marchioroP R₁ E B g φ₀ t₀ s))
      (fun s ↦ a2LaxM2 calogeroF calogeroFp g (marchioroQ R₀ R₁ E B g φ₀ t₀ s)) t := by
  have hdist := marchioro_noncollision (R₀ := R₀) (R₁ := R₁) (φ₀ := φ₀) (t₀ := t₀) hE hB hg hκ t
  have h01 := sub_ne_zero.mpr (hdist 0 1 (by decide))
  have h12 := sub_ne_zero.mpr (hdist 1 2 (by decide))
  exact isLaxPairAt_a2LaxM2_of_flow hg.le (roots_hasDerivAt (fun _ ↦ hasDerivAt_calogeroF) hdist)
    (by simpa [calogeroF_apply] using h01) (by simpa [calogeroF_apply] using h12)
    (a2M2Compat_calogero h01 h12 (sub_ne_zero.mpr (hdist 0 2 (by decide))))
    (marchioro_satisfies_q2_eom hE hB hg hκ t)
private lemma marchioro_init_geom {q₀ : EuclideanSpace ℝ (Fin 3)}
    (h21 : q₀ 2 < q₀ 1) (h10 : q₀ 1 < q₀ 0) :
    let ζ₀ := (q₀ 0 + q₀ 1 - 2 * q₀ 2) / Real.sqrt 6
    let η₀ := (q₀ 0 - q₀ 1) / Real.sqrt 2
    0 < ζ₀ ∧ 0 < η₀ ∧ η₀ ^ 2 < 3 * ζ₀ ^ 2 ∧ 0 < marchioroLambda q₀ ∧
      marchioroLambda q₀ * Real.sqrt (2 / 3 : ℝ) = Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2) ∧
      (q₀ 0 + q₀ 1 - 2 * q₀ 2) / (2 * marchioroLambda q₀) = ζ₀ / Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2) := by
  set ζ₀ := (q₀ 0 + q₀ 1 - 2 * q₀ 2) / Real.sqrt 6; set η₀ := (q₀ 0 - q₀ 1) / Real.sqrt 2
  have hη : 0 < η₀ := div_pos (sub_pos.mpr h10) (Real.sqrt_pos.mpr (by positivity))
  have hζ : 0 < ζ₀ := div_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
  have h3_gt : η₀ < Real.sqrt 3 * ζ₀ := by
    have hd : Real.sqrt 3 * ζ₀ - η₀ = Real.sqrt 2 * (q₀ 1 - q₀ 2) := by
      dsimp [ζ₀, η₀]; rw [sqrt6_eq]; field_simp; ring_nf; rw [sqrt2_sq]
    linarith [mul_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)) (sub_pos.mpr h21)]
  have hlam_eq : marchioroLambda q₀ * Real.sqrt (2 / 3 : ℝ) = Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2) := by
    have hnn : 0 ≤ q₀ 0 ^ 2 + q₀ 1 ^ 2 + q₀ 2 ^ 2 - q₀ 0 * q₀ 1 - q₀ 0 * q₀ 2 - q₀ 1 * q₀ 2 := by
      nlinarith [sq_nonneg (q₀ 0 - q₀ 1), sq_nonneg (q₀ 1 - q₀ 2), sq_nonneg (q₀ 0 - q₀ 2)]
    rw [marchioroLambda_def, ← Real.sqrt_mul hnn, show ζ₀ ^ 2 + η₀ ^ 2 = (2 / 3 : ℝ) *
      (q₀ 0 ^ 2 + q₀ 1 ^ 2 + q₀ 2 ^ 2 - q₀ 0 * q₀ 1 - q₀ 0 * q₀ 2 - q₀ 1 * q₀ 2) by
      dsimp [ζ₀, η₀]; field_simp; ring_nf; rw [sqrt2_sq, sqrt6_sq]; ring]; congr 1; ring
  have hlam_pos : 0 < marchioroLambda q₀ :=
    pos_of_mul_pos_left (hlam_eq.symm ▸ Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  refine ⟨hζ, hη, by nlinarith [sqrt3_sq], hlam_pos, hlam_eq, ?_⟩
  rw [← hlam_eq]; dsimp [ζ₀]; field_simp [hlam_pos.ne']
  rw [mul_assoc _ (Real.sqrt 6) _, show Real.sqrt 6 * Real.sqrt (2 / 3 : ℝ) = 2 by
    rw [← Real.sqrt_mul (by positivity), show (6 : ℝ) * (2 / 3) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]]; ring
/-- Under strict ordering `q₀ 2 < q₀ 1 < q₀ 0`, the initial angle `marchioroPhi₀FromInit q₀`
lies in `(0, π / 3)`. -/
theorem marchioroPhi₀FromInit_mem_Ioo {q₀ : EuclideanSpace ℝ (Fin 3)}
    (h21 : q₀ 2 < q₀ 1) (h10 : q₀ 1 < q₀ 0) :
    0 < marchioroPhi₀FromInit q₀ ∧ marchioroPhi₀FromInit q₀ < π / 3 := by
  obtain ⟨hζ, hη, hsq, _, _, h2lam⟩ := marchioro_init_geom h21 h10
  set ζ₀ := (q₀ 0 + q₀ 1 - 2 * q₀ 2) / Real.sqrt 6; set η₀ := (q₀ 0 - q₀ 1) / Real.sqrt 2
  have hrad : 0 < ζ₀ ^ 2 + η₀ ^ 2 := by positivity
  have hx0 : 0 < ζ₀ / Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2) := div_pos hζ (Real.sqrt_pos.mpr hrad)
  have hx1 : (1 / 4 : ℝ) < (ζ₀ / Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hrad.le, lt_div_iff₀ hrad]; linarith
  have hx2 : (ζ₀ / Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt hrad.le, div_lt_one hrad]; linarith [sq_pos_of_pos hη]
  rw [marchioroPhi₀FromInit_def, h2lam, show π / 3 = Real.arccos (1 / 2) by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
  exact ⟨Real.arccos_pos.mpr (by nlinarith), Real.arccos_lt_arccos (by norm_num) (by nlinarith)
    (by nlinarith)⟩
/-- Evaluation of Marchioro's analytical solution at `t = t₀` recovers `q₀`, sets the radial
momentum `⟪q₀, p(t₀)⟫ = 0`, and achieves energy `E` (`Calogero.tex:266–273`). -/
theorem marchioro_init_eval {E g t₀ : ℝ} (hE : 0 < E) (hg : 0 < g)
    {q₀ : EuclideanSpace ℝ (Fin 3)} (hsum : q₀ 0 + q₀ 1 + q₀ 2 = 0)
    (h21 : q₀ 2 < q₀ 1) (h10 : q₀ 1 < q₀ 0) (hκ : 9 * g < 2 * marchioroBFromInit E q₀ ^ 2)
    (hφ₀ : Real.cos (3 * marchioroPhi₀FromInit q₀) ^ 2 <
      1 - 9 * g / (2 * marchioroBFromInit E q₀ ^ 2)) :
    let φ₀ := marchioroPhi₀FromInit q₀; let B := marchioroBFromInit E q₀
    0 < B ∧ marchioroPhi E B g φ₀ t₀ t₀ = φ₀ ∧ marchioroQ 0 0 E B g φ₀ t₀ t₀ = q₀ ∧
      ⟪q₀, marchioroP 0 E B g φ₀ t₀ t₀⟫_ℝ = 0 ∧
      a2Q2 calogeroF g (q₀, marchioroP 0 E B g φ₀ t₀ t₀) = E := by
  set φ₀ := marchioroPhi₀FromInit q₀; set B := marchioroBFromInit E q₀
  obtain ⟨hφ0, hφpi⟩ := marchioroPhi₀FromInit_mem_Ioo h21 h10
  obtain ⟨hζ, hη, _, hlam_pos, hlam_eq, h2lam⟩ := marchioro_init_geom h21 h10
  set ζ₀ := (q₀ 0 + q₀ 1 - 2 * q₀ 2) / Real.sqrt 6; set η₀ := (q₀ 0 - q₀ 1) / Real.sqrt 2
  have hrad : 0 < ζ₀ ^ 2 + η₀ ^ 2 := by positivity
  have hBpos : 0 < B := mul_pos hlam_pos (Real.sqrt_pos.mpr (by positivity))
  have hr₀ : marchioroR E B t₀ t₀ = Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2) := by
    dsimp only [B]
    rw [marchioroR_def, sub_self, zero_pow (by decide), mul_zero, add_zero, marchioroBFromInit_def,
      mul_pow, Real.sq_sqrt (by positivity), show marchioroLambda q₀ ^ 2 * (2 / 3 * E) / E =
        (marchioroLambda q₀ * Real.sqrt (2 / 3)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hE.ne'],
      Real.sqrt_sq (mul_nonneg hlam_pos.le (Real.sqrt_nonneg _)), hlam_eq]
  have hφ₀_def : φ₀ = Real.arccos (ζ₀ / Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2)) := by
    dsimp [φ₀]; rw [marchioroPhi₀FromInit_def, h2lam]
  have hle : |ζ₀ / Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2)| ≤ 1 := by
    rw [abs_of_pos (div_pos hζ (Real.sqrt_pos.mpr hrad)), div_le_one (Real.sqrt_pos.mpr hrad)]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg η₀])
  obtain ⟨hκpos, _, hκ2⟩ := marchioroKappa_bounds hg hBpos hκ
  have hsin_eq :
      Real.sin (marchioroTheta E B g φ₀ t₀ t₀) = Real.cos (3 * φ₀) / marchioroKappa g B := by
    rw [marchioroTheta_def, sub_self, mul_zero, zero_div, Real.arctan_zero, mul_zero, sub_zero]
    refine Real.sin_arcsin' (abs_le.mp ?_); rw [abs_div, abs_of_pos hκpos, div_le_one hκpos]
    exact abs_le_of_sq_le_sq (by rw [hκ2]; exact hφ₀.le) hκpos.le
  have hφ_eq : marchioroPhi E B g φ₀ t₀ t₀ = φ₀ := by
    rw [marchioroPhi_def, hsin_eq, mul_div_cancel₀ _ hκpos.ne',
      Real.arccos_cos (by linarith) (by linarith)]; ring
  have hcos_φ₀ : Real.cos φ₀ = ζ₀ / Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2) := by
    rw [hφ₀_def, Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2]
  have hsin_φ₀ : Real.sin φ₀ = η₀ / Real.sqrt (ζ₀ ^ 2 + η₀ ^ 2) := by
    rw [hφ₀_def, Real.sin_arccos, div_pow, Real.sq_sqrt hrad.le, one_sub_div hrad.ne',
      add_sub_cancel_left, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hη.le]
  have hq_eq : marchioroQ 0 0 E B g φ₀ t₀ t₀ = q₀ := by
    have hrc : marchioroR E B t₀ t₀ * Real.cos (marchioroPhi E B g φ₀ t₀ t₀) = ζ₀ := by
      rw [hφ_eq, hr₀, hcos_φ₀, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hrad).ne']
    have hrs : marchioroR E B t₀ t₀ * Real.sin (marchioroPhi E B g φ₀ t₀ t₀) = η₀ := by
      rw [hφ_eq, hr₀, hsin_φ₀, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hrad).ne']
    ext i; revert i; refine forall_fin3 ?_ ?_ ?_ <;>
      ( simp only [marchioroQ_zero, marchioroQ_one, marchioroQ_two, mul_assoc (1 / Real.sqrt 6),
          mul_assoc (1 / Real.sqrt 2), mul_assoc (2 / Real.sqrt 6), hrc, hrs]
        dsimp [ζ₀, η₀]; field_simp; ring_nf; simp only [sqrt2_sq, sqrt6_sq]; linarith)
  refine ⟨hBpos, hφ_eq, hq_eq, ?_, ?_⟩
  · rw [← hq_eq, PiLp.inner_apply, Fin.sum_univ_three]
    have hrp0 : marchioroRp E B t₀ t₀ = 0 := by simp [marchioroRp_def]
    simp only [marchioroQ_zero, marchioroQ_one, marchioroQ_two, marchioroP_zero, marchioroP_one,
      marchioroP_two, hrp0, RCLike.inner_apply, conj_trivial]
    field_simp; ring_nf; rw [sqrt2_sq, sqrt6_sq]; ring
  · rw [← hq_eq]
    simpa using marchioro_energy (R₀ := 0) (R₁ := 0) (φ₀ := φ₀) (t₀ := t₀) hE hBpos hg hκ t₀

/-! ### 4. Marchioro Asymptotics, Zero Phase Shift & Galilean Shift (`Calogero.tex:275–365`) -/

/-- Repaired asymptotic angle $\varphi = \frac{1}{3} \arccos(\sqrt{\kappa^2 - \cos^2(3\phi_0)})$
(`Calogero.tex:294`). -/
noncomputable def marchioroPhiInf (g B φ₀ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * Real.arccos (Real.sqrt (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2))
theorem marchioroPhiInf_def (g B φ₀ : ℝ) : marchioroPhiInf g B φ₀ = (1 / 3 : ℝ) *
    Real.arccos (Real.sqrt (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2)) := by rfl
/-- Asymptotic momenta $p_i^a$ for the $A_2$-Calogero Marchioro solution (`Calogero.tex:290`). -/
noncomputable def marchioroPInf (E g B φ₀ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let φ := marchioroPhiInf g B φ₀
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => Real.sqrt E * (Real.cos φ / Real.sqrt 3 + Real.sin φ)
    | 1 => Real.sqrt E * (Real.cos φ / Real.sqrt 3 - Real.sin φ)
    | 2 => -Real.sqrt E * (2 / Real.sqrt 3) * Real.cos φ
@[simp] theorem marchioroPInf_zero (E g B φ₀ : ℝ) : marchioroPInf E g B φ₀ 0 = Real.sqrt E *
    (Real.cos (marchioroPhiInf g B φ₀) / Real.sqrt 3 + Real.sin (marchioroPhiInf g B φ₀)) := by rfl
@[simp] theorem marchioroPInf_one (E g B φ₀ : ℝ) : marchioroPInf E g B φ₀ 1 = Real.sqrt E *
    (Real.cos (marchioroPhiInf g B φ₀) / Real.sqrt 3 - Real.sin (marchioroPhiInf g B φ₀)) := by rfl
@[simp] theorem marchioroPInf_two (E g B φ₀ : ℝ) : marchioroPInf E g B φ₀ 2 =
    -Real.sqrt E * (2 / Real.sqrt 3) * Real.cos (marchioroPhiInf g B φ₀) := by rfl
/-- Repaired asymptotic coordinate intercepts $q_i^a$ (`Calogero.tex:291–292`). -/
noncomputable def marchioroQInf (E g B φ₀ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let φ := marchioroPhiInf g B φ₀
  let c := B * Real.cos (3 * φ₀) /
    (3 * Real.sqrt E * Real.sqrt (1 + 9 * g / B ^ 2 + Real.cos (6 * φ₀)))
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => c * (3 * Real.cos φ - Real.sqrt 3 * Real.sin φ)
    | 1 => c * (-3 * Real.cos φ - Real.sqrt 3 * Real.sin φ)
    | 2 => c * (2 * Real.sqrt 3 * Real.sin φ)
@[simp] theorem marchioroQInf_zero (E g B φ₀ : ℝ) : marchioroQInf E g B φ₀ 0 =
    B * Real.cos (3 * φ₀) / (3 * Real.sqrt E * Real.sqrt (1 + 9 * g / B ^ 2 + Real.cos (6 * φ₀))) *
      (3 * Real.cos (marchioroPhiInf g B φ₀) - Real.sqrt 3 * Real.sin (marchioroPhiInf g B φ₀)) :=
  by rfl
@[simp] theorem marchioroQInf_one (E g B φ₀ : ℝ) : marchioroQInf E g B φ₀ 1 =
    B * Real.cos (3 * φ₀) / (3 * Real.sqrt E * Real.sqrt (1 + 9 * g / B ^ 2 + Real.cos (6 * φ₀))) *
      (-3 * Real.cos (marchioroPhiInf g B φ₀) - Real.sqrt 3 * Real.sin (marchioroPhiInf g B φ₀)) :=
  by rfl
@[simp] theorem marchioroQInf_two (E g B φ₀ : ℝ) : marchioroQInf E g B φ₀ 2 =
    B * Real.cos (3 * φ₀) / (3 * Real.sqrt E * Real.sqrt (1 + 9 * g / B ^ 2 + Real.cos (6 * φ₀))) *
      (2 * Real.sqrt 3 * Real.sin (marchioroPhiInf g B φ₀)) := by rfl
/-- Total asymptotic momentum vanishes when `R₁ = 0`. -/
theorem marchioroPInf_sum_eq_zero (E g B φ₀ : ℝ) : ∑ i : Fin 3, marchioroPInf E g B φ₀ i = 0 := by
  rw [Fin.sum_univ_three]; simp only [marchioroPInf_zero, marchioroPInf_one, marchioroPInf_two]
  ring
/-- Total asymptotic coordinate intercept vanishes when `R₀ = R₁ = t₀ = 0`. -/
theorem marchioroQInf_sum_eq_zero (E g B φ₀ : ℝ) : ∑ i : Fin 3, marchioroQInf E g B φ₀ i = 0 := by
  rw [Fin.sum_univ_three]; simp only [marchioroQInf_zero, marchioroQInf_one, marchioroQInf_two]
  ring
private lemma marchioroPhiInf_range {g B φ₀ : ℝ} (hg : 0 < g) (hB : 0 < B)
    (hκ : 9 * g < 2 * B ^ 2) (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2)) :
    0 < marchioroPhiInf g B φ₀ ∧ marchioroPhiInf g B φ₀ < π / 6 ∧
      Real.cos (3 * marchioroPhiInf g B φ₀) =
        Real.sqrt (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2) ∧
      0 < Real.sin (3 * marchioroPhiInf g B φ₀) ∧
      Real.sqrt (1 + 9 * g / B ^ 2 + Real.cos (6 * φ₀)) =
        Real.sqrt 2 * Real.sin (3 * marchioroPhiInf g B φ₀) := by
  obtain ⟨_, _, hκ2⟩ := marchioroKappa_bounds hg hB hκ
  set x := Real.sqrt (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2)
  have hdp : 0 < marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2 := by rw [hκ2]; linarith
  have hxlt : x < 1 := (Real.sqrt_lt' one_pos).mpr (by
    rw [hκ2]; linarith [sq_nonneg (Real.cos (3 * φ₀)), show 0 < 9 * g / (2 * B ^ 2) by positivity])
  have h3φ : 3 * marchioroPhiInf g B φ₀ = Real.arccos x := by rw [marchioroPhiInf_def]; ring
  have hs3 : 0 < Real.sin (3 * marchioroPhiInf g B φ₀) := by
    rw [h3φ]; exact Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hxlt)
      (by linarith [Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hdp), Real.pi_pos])
  have hxge : (-1 : ℝ) ≤ x := by
    dsimp [x]; linarith [Real.sqrt_nonneg (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2)]
  refine ⟨by linarith [Real.arccos_pos.mpr hxlt],
    by linarith [Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hdp)],
    by rw [h3φ]; exact Real.cos_arccos hxge hxlt.le, hs3, ?_⟩
  rw [show Real.sin (3 * marchioroPhiInf g B φ₀) = Real.sqrt (1 - x ^ 2) by
    rw [h3φ, Real.sin_arccos], ← Real.sqrt_mul (by positivity)]; congr 1
  rw [show x ^ 2 = 1 - 9 * g / (2 * B ^ 2) - Real.cos (3 * φ₀) ^ 2 by
      dsimp [x]; rw [Real.sq_sqrt hdp.le, hκ2],
    show Real.cos (6 * φ₀) = 2 * Real.cos (3 * φ₀) ^ 2 - 1 by
      rw [show 6 * φ₀ = 2 * (3 * φ₀) by ring, Real.cos_two_mul]]; ring
/-- Ordering of asymptotic momenta `p₂^a < p₁^a < p₀^a` (`Calogero.tex:330–331`). -/
theorem marchioroPInf_ordering {E g B φ₀ : ℝ} (hE : 0 < E) (hg : 0 < g) (hB : 0 < B)
    (hκ : 9 * g < 2 * B ^ 2) (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2)) :
    marchioroPInf E g B φ₀ 2 < marchioroPInf E g B φ₀ 1 ∧
      marchioroPInf E g B φ₀ 1 < marchioroPInf E g B φ₀ 0 := by
  obtain ⟨h0, _⟩ := marchioroPhiInf_range hg hB hκ hφ₀
  obtain ⟨hs, h3⟩ := root3_cos_sub_sin_pos_of_Ioo h0 (by linarith [Real.pi_pos])
  have hEpos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  simp only [marchioroPInf_zero, marchioroPInf_one, marchioroPInf_two]
  refine ⟨sub_pos.mp ?_, by nlinarith⟩
  rw [show Real.sqrt E * (Real.cos _ / Real.sqrt 3 - Real.sin _) - -Real.sqrt E * (2 / Real.sqrt 3)
    * Real.cos _ = Real.sqrt E * (Real.sqrt 3 * Real.cos _ - Real.sin _) by
      field_simp; ring_nf; rw [sqrt3_sq]]; positivity
private lemma marchioro_theta_asymp_trig {g B φ₀ σ : ℝ} (hg : 0 < g) (hB : 0 < B)
    (hκ : 9 * g < 2 * B ^ 2) (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2))
    (hσ : σ = 1 ∨ σ = -1) :
    let α := Real.arcsin (Real.cos (3 * φ₀) / marchioroKappa g B)
    Real.sin α = Real.cos (3 * φ₀) / marchioroKappa g B ∧
      marchioroKappa g B * Real.sin (α - σ * (3 * (π / 2))) =
        σ * Real.sqrt (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2) ∧
      Real.cos (α - σ * (3 * (π / 2))) = -σ * Real.sin α := by
  obtain ⟨hκpos, _, hκ2⟩ := marchioroKappa_bounds hg hB hκ
  have hle : |Real.cos (3 * φ₀) / marchioroKappa g B| ≤ 1 := by
    rw [abs_div, abs_of_pos hκpos, div_le_one hκpos]
    exact abs_le_of_sq_le_sq (by rw [hκ2]; exact hφ₀.le) hκpos.le
  have hsa := Real.sin_arcsin' (abs_le.mp hle)
  have hca : marchioroKappa g B * Real.cos (Real.arcsin (Real.cos (3 * φ₀) / marchioroKappa g B)) =
      Real.sqrt (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2) := by
    rw [Real.cos_arcsin, div_pow, one_sub_div (pow_ne_zero 2 hκpos.ne'),
      Real.sqrt_div (by rw [hκ2]; linarith), Real.sqrt_sq hκpos.le, mul_div_cancel₀ _ hκpos.ne']
  have hs32 : Real.sin (3 * (π / 2)) = -1 := by
    rw [show (3 : ℝ) * (π / 2) = π + π / 2 by ring, Real.sin_add]; simp
  have hc32 : Real.cos (3 * (π / 2)) = 0 := by
    rw [show (3 : ℝ) * (π / 2) = π + π / 2 by ring, Real.cos_add]; simp
  rcases hσ with rfl | rfl
  · simp only [one_mul, Real.sin_sub, Real.cos_sub, hs32, hc32]
    exact ⟨hsa, by simpa using hca, by ring⟩
  · simp only [neg_one_mul, sub_neg_eq_add, Real.sin_add, Real.cos_add, hs32, hc32]
    exact ⟨hsa, by simpa using congrArg Neg.neg hca, by ring⟩
private lemma marchioroPInf_eq_trig {E g B φ₀ : ℝ} (hE : 0 < E) (i : Fin 3) :
    Real.sqrt (2 * E) * marchioroTrig (marchioroPhiInf g B φ₀) i = marchioroPInf E g B φ₀ i := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  revert i; refine forall_fin3 ?_ ?_ ?_ <;>
    ( simp only [marchioroTrig, marchioroPInf_zero, marchioroPInf_one, marchioroPInf_two]
      rw [Real.sqrt_mul (by positivity) E, sqrt6_eq]; field_simp)
private lemma marchioro_trig_rev (φ : ℝ) (i : Fin 3) :
    -marchioroTrig (π / 3 - φ) i = marchioroTrig φ (Fin.rev i) ∧
      marchioroTrigDeriv (π / 3 - φ) i = marchioroTrigDeriv φ (Fin.rev i) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  revert i; refine forall_fin3 ?_ ?_ ?_ <;>
    ( simp only [marchioroTrig, marchioroTrigDeriv, show Fin.rev (0 : Fin 3) = 2 from rfl,
        show Fin.rev (1 : Fin 3) = 1 from rfl, show Fin.rev (2 : Fin 3) = 0 from rfl,
        Real.cos_sub, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      constructor <;> (rw [sqrt6_eq]; field_simp [h2, h3]))
  · ring_nf; simp only [sqrt3_sq]; ring
  · ring_nf; simp only [sqrt3_sq]; ring
  · ring_nf; simp only [sqrt3_sq]; ring
  · ring_nf; simp only [sqrt3_sq]; ring
  · ring_nf
private lemma marchioro_phi_lim_eq (g B φ₀ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (1 / 3 : ℝ) * Real.arccos (σ * Real.sqrt (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2)) =
      (if σ = 1 then marchioroPhiInf g B φ₀ else π / 3 - marchioroPhiInf g B φ₀) ∧
      Real.sin (3 * (if σ = 1 then marchioroPhiInf g B φ₀ else π / 3 - marchioroPhiInf g B φ₀)) =
        Real.sin (3 * marchioroPhiInf g B φ₀) := by
  rcases hσ with rfl | rfl
  · simp [marchioroPhiInf_def]
  · simp only [show (-1 : ℝ) = 1 ↔ False by norm_num, ↓reduceIte, neg_one_mul, Real.arccos_neg,
      marchioroPhiInf_def]
    exact ⟨by ring, by
      rw [show 3 * (π / 3 - 1 / 3 * Real.arccos (Real.sqrt _)) = π - Real.arccos (Real.sqrt _) by
        ring, Real.sin_pi_sub]; ring_nf⟩
private lemma marchioro_p_lim_eq {E g B φ₀ σ : ℝ} (hE : 0 < E) (hσ : σ = 1 ∨ σ = -1) (i : Fin 3) :
    σ * Real.sqrt (2 * E) * marchioroTrig
        (if σ = 1 then marchioroPhiInf g B φ₀ else π / 3 - marchioroPhiInf g B φ₀) i =
      marchioroPInf E g B φ₀ (if σ = 1 then i else Fin.rev i) := by
  rcases hσ with rfl | rfl
  · simpa using marchioroPInf_eq_trig hE i
  · simp only [show (-1 : ℝ) = 1 ↔ False by norm_num, ↓reduceIte, neg_one_mul]
    rw [neg_mul, ← mul_neg, (marchioro_trig_rev (marchioroPhiInf g B φ₀) i).1]
    exact marchioroPInf_eq_trig hE (Fin.rev i)
private lemma marchioro_r_inv_mul {E B t₀ t σ : ℝ} (hE : 0 < E) (hσ : σ = 1 ∨ σ = -1)
    (hst : 0 < σ * (t - t₀)) :
    σ * (t - t₀) * Real.sqrt (2 * E + (B ^ 2 / E) * (t - t₀)⁻¹ ^ 2) = marchioroR E B t₀ t := by
  have hne : t - t₀ ≠ 0 := fun h ↦ by simp [h] at hst
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [marchioroR_def, ← Real.sqrt_sq hst.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; rw [mul_pow, hσ2, one_mul]; field_simp [hne, hE.ne']; ring
private lemma tendsto_marchioroP_dir {R₁ E B g φ₀ t₀ σ : ℝ} {F : Filter ℝ}
    (i : Fin 3) (hE : 0 < E) (hB : 0 < B) (hg : 0 < g) (hκ : 9 * g < 2 * B ^ 2)
    (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2)) (hσ : σ = 1 ∨ σ = -1)
    (hF_sgn : ∀ᶠ t in F, 0 < σ * (t - t₀))
    (hF_atan : Tendsto (fun t ↦ Real.arctan (Real.sqrt 2 * E * (t - t₀) / B)) F (𝓝 (σ * (π / 2))))
    (ht2 : Tendsto (fun t ↦ (t - t₀) ^ 2) F atTop) :
    Tendsto (fun t ↦ marchioroP R₁ E B g φ₀ t₀ t i) F
      (𝓝 (R₁ + marchioroPInf E g B φ₀ (if σ = 1 then i else Fin.rev i))) := by
  have hden : Tendsto (fun t ↦ Real.sqrt (2 * E + (B ^ 2 / E) * (t - t₀)⁻¹ ^ 2)) F
      (𝓝 (Real.sqrt (2 * E))) := by
    simpa only [add_zero, div_eq_mul_inv, inv_pow] using
      ((tendsto_const_nhds (x := 2 * E)).add (tendsto_const_nhds.div_atTop ht2)).sqrt
  have hrp : Tendsto (marchioroRp E B t₀) F (𝓝 (σ * Real.sqrt (2 * E))) := by
    refine (?_ : Tendsto (fun t ↦ σ * (2 * E / Real.sqrt (2 * E + (B ^ 2 / E) * (t - t₀)⁻¹ ^ 2)))
        F _).congr' (hF_sgn.mono fun t hst ↦ ?_)
    · convert ((tendsto_const_nhds (x := 2 * E)).div hden
        (Real.sqrt_pos.mpr (by positivity)).ne').const_mul σ using 2
      congr 1; rw [eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.mul_self_sqrt (by positivity)]
    · have hne : t - t₀ ≠ 0 := fun h ↦ by simp [h] at hst
      rw [marchioroRp_def, ← marchioro_r_inv_mul hE hσ hst]; field_simp [hne]
      rcases hσ with rfl | rfl <;> ring
  let φ_lim := if σ = 1 then marchioroPhiInf g B φ₀ else π / 3 - marchioroPhiInf g B φ₀
  obtain ⟨_, hsin_val, _⟩ := marchioro_theta_asymp_trig hg hB hκ hφ₀ hσ
  have hφ : Tendsto (marchioroPhi E B g φ₀ t₀) F (𝓝 φ_lim) := by
    dsimp only [φ_lim]; rw [← (marchioro_phi_lim_eq g B φ₀ hσ).1, ← hsin_val,
      show σ * (3 * (π / 2)) = 3 * (σ * (π / 2)) by ring]
    have hth : Tendsto (fun t ↦ marchioroTheta E B g φ₀ t₀ t) F
        (𝓝 (Real.arcsin (Real.cos (3 * φ₀) / marchioroKappa g B) - 3 * (σ * (π / 2)))) := by
      simp only [marchioroTheta_def]
      exact tendsto_const_nhds.sub (hF_atan.const_mul 3)
    have harg : Tendsto (fun t ↦ marchioroKappa g B * Real.sin (marchioroTheta E B g φ₀ t₀ t)) F
        (𝓝 (marchioroKappa g B * Real.sin
          (Real.arcsin (Real.cos (3 * φ₀) / marchioroKappa g B) - 3 * (σ * (π / 2))))) :=
      (Real.continuous_sin.continuousAt.tendsto.comp hth).const_mul (marchioroKappa g B)
    change Tendsto (fun t ↦ marchioroPhi E B g φ₀ t₀ t) F _
    simp only [marchioroPhi_def]
    exact (Real.continuous_arccos.continuousAt.tendsto.comp harg).const_mul (1 / 3 : ℝ)
  have hRF : Tendsto (fun t ↦ marchioroR E B t₀ t) F atTop := by
    simpa only [marchioroR_def, Function.comp_def] using Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_left _ (B ^ 2 / E) (ht2.const_mul_atTop (by positivity)))
  have hbound (t : ℝ) :
      |marchioroR E B t₀ t * marchioroPhip E B g φ₀ t₀ t| ≤
        Real.sqrt 2 * B / marchioroR E B t₀ t := by
    obtain ⟨hrpos, _⟩ := marchioroR_pos E B t₀ t hE hB
    obtain ⟨_, hφp2⟩ := marchioro_rp_phip_sq (E := E) (φ₀ := φ₀) (t₀ := t₀) (t := t) hE hB hg hκ
    have hnn : 0 ≤ 9 * g / (marchioroR E B t₀ t ^ 2 *
        Real.sin (3 * marchioroPhi E B g φ₀ t₀ t) ^ 2) := by positivity
    exact abs_le_of_sq_le_sq
      (by rw [mul_pow, hφp2, div_pow, mul_pow, sqrt2_sq]; linarith) (by positivity)
  have hrφp : Tendsto (fun t ↦ marchioroR E B t₀ t * marchioroPhip E B g φ₀ t₀ t) F (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds.div_atTop hRF).neg)
      (tendsto_const_nhds.div_atTop hRF) (fun t ↦ (abs_le.mp (hbound t)).1)
      (fun t ↦ (abs_le.mp (hbound t)).2)
  have hc := Real.continuous_cos.continuousAt.tendsto.comp hφ
  have hs := Real.continuous_sin.continuousAt.tendsto.comp hφ
  have hT : Tendsto (fun t ↦ marchioroTrig (marchioroPhi E B g φ₀ t₀ t) i) F
      (𝓝 (marchioroTrig φ_lim i)) := by
    fin_cases i <;> dsimp [marchioroTrig]
    · exact (hc.const_mul _).add (hs.const_mul _)
    · exact (hc.const_mul _).sub (hs.const_mul _)
    · exact hc.const_mul _
  have hTd : Tendsto (fun t ↦ marchioroTrigDeriv (marchioroPhi E B g φ₀ t₀ t) i) F
      (𝓝 (marchioroTrigDeriv φ_lim i)) := by
    fin_cases i <;> dsimp [marchioroTrigDeriv]
    · exact (hs.const_mul _).add (hc.const_mul _)
    · exact (hs.const_mul _).sub (hc.const_mul _)
    · exact hs.const_mul _
  rw [← marchioro_p_lim_eq hE hσ i]
  simpa [marchioroP_eq_trig, zero_mul, add_zero] using
    ((tendsto_const_nhds (x := R₁)).add (hrp.mul hT)).add (hrφp.mul hTd)
/-- Convergence of Marchioro momenta `marchioroP` as `t → +∞` (`Calogero.tex:285, 290`). -/
theorem tendsto_marchioroP_atTop {R₁ E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2))
    (i : Fin 3) :
    Tendsto (fun t ↦ marchioroP R₁ E B g φ₀ t₀ t i) atTop (𝓝 (R₁ + marchioroPInf E g B φ₀ i)) := by
  have hsub : Tendsto (fun t ↦ t - t₀) atTop atTop := by
    simpa [sub_eq_add_neg] using (tendsto_id : Tendsto id atTop atTop).atTop_add tendsto_const_nhds
  simpa using tendsto_marchioroP_dir (R₁ := R₁) i hE hB hg hκ hφ₀ (Or.inl rfl)
    ((eventually_gt_atTop t₀).mono fun _ h ↦ by simpa using sub_pos.mpr h)
    (by
      rw [show (fun t : ℝ ↦ Real.arctan (Real.sqrt 2 * E * (t - t₀) / B)) =
        fun t ↦ Real.arctan ((Real.sqrt 2 * E / B) * (t - t₀)) by ext t; congr 1; ring]
      simpa only [one_mul, Function.comp_def] using (Real.tendsto_arctan_atTop.comp
        (hsub.const_mul_atTop (by positivity))).mono_right nhdsWithin_le_nhds)
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hsub)
/-- Convergence of Marchioro momenta `marchioroP` as `t → -∞`, matching `p_i^- = p_{4-i}^a`
(`Calogero.tex:286`). -/
theorem tendsto_marchioroP_atBot {R₁ E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B) (hg : 0 < g)
    (hκ : 9 * g < 2 * B ^ 2) (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2))
    (i : Fin 3) : Tendsto (fun t ↦ marchioroP R₁ E B g φ₀ t₀ t i) atBot
      (𝓝 (R₁ + marchioroPInf E g B φ₀ (Fin.rev i))) := by
  have hsub : Tendsto (fun t ↦ t - t₀) atBot atBot := by
    simpa [sub_eq_add_neg] using (tendsto_id : Tendsto id atBot atBot).atBot_add tendsto_const_nhds
  simpa only [show (-1 : ℝ) = 1 ↔ False by norm_num, ↓reduceIte] using
    tendsto_marchioroP_dir (R₁ := R₁) i hE hB hg hκ hφ₀ (Or.inr rfl)
      ((eventually_lt_atBot t₀).mono fun _ h ↦ mul_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr h))
      (by
        rw [show (fun t : ℝ ↦ Real.arctan (Real.sqrt 2 * E * (t - t₀) / B)) =
          fun t ↦ Real.arctan ((Real.sqrt 2 * E / B) * (t - t₀)) by ext t; congr 1; ring]
        simpa only [neg_one_mul, Function.comp_def] using (Real.tendsto_arctan_atBot.comp
          (hsub.const_mul_atBot (by positivity))).mono_right nhdsWithin_le_nhds)
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_abs_atBot_atTop.comp hsub)).congr fun t ↦ sq_abs (t - t₀))
private lemma marchioro_asymptote_deriv_match {E g B φ₀ : ℝ} (hE : 0 < E) (hg : 0 < g)
    (hB : 0 < B) (hκ : 9 * g < 2 * B ^ 2)
    (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2)) (i : Fin 3) :
    Real.sqrt (2 * E) * marchioroTrigDeriv (marchioroPhiInf g B φ₀) i *
        (B * Real.cos (3 * φ₀) / (Real.sqrt 2 * E * Real.sin (3 * marchioroPhiInf g B φ₀))) =
      marchioroQInf E g B φ₀ i := by
  obtain ⟨_, _, _, hs3pos, hsden⟩ := marchioroPhiInf_range hg hB hκ hφ₀
  have hE0 : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  revert i; refine forall_fin3 ?_ ?_ ?_ <;>
    ( simp only [marchioroTrigDeriv, marchioroQInf_zero, marchioroQInf_one, marchioroQInf_two]
      rw [hsden, Real.sqrt_mul (by positivity) E, sqrt6_eq]; field_simp [hE0, hs3pos.ne']
      ring_nf; simp only [sqrt3_sq, Real.sq_sqrt hE.le]; ring)
private lemma tendsto_marchioroQ_asymptote_dir {E B g φ₀ t₀ σ : ℝ} {F : Filter ℝ}
    (i : Fin 3) (hE : 0 < E) (hB : 0 < B) (hg : 0 < g) (hκ : 9 * g < 2 * B ^ 2)
    (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2)) (hσ : σ = 1 ∨ σ = -1)
    (hs_tend : Tendsto (fun t ↦ (t - t₀)⁻¹) F (𝓝[≠] (0 : ℝ)))
    (hF_sign : ∀ᶠ t in F, 0 < σ * (t - t₀)) :
    let idx := if σ = 1 then i else Fin.rev i
    Tendsto (fun t ↦ marchioroQ 0 0 E B g φ₀ t₀ t i - marchioroPInf E g B φ₀ idx * (t - t₀))
      F (𝓝 (marchioroQInf E g B φ₀ idx)) := by
  obtain ⟨hκpos, _, hκ2⟩ := marchioroKappa_bounds hg hB hκ
  obtain ⟨_, _, _, hs3pos, _⟩ := marchioroPhiInf_range hg hB hκ hφ₀
  obtain ⟨hsa, hsin_val, hcos_val⟩ := marchioro_theta_asymp_trig hg hB hκ hφ₀ hσ
  obtain ⟨hφ_lim, hsin3_lim⟩ := marchioro_phi_lim_eq (g := g) (B := B) (φ₀ := φ₀) hσ
  let idx := if σ = 1 then i else Fin.rev i; let c₀ : ℝ := σ * (3 * (π / 2))
  let φ_lim := if σ = 1 then marchioroPhiInf g B φ₀ else π / 3 - marchioroPhiInf g B φ₀
  let p_lim := marchioroPInf E g B φ₀ idx; let q_lim := marchioroQInf E g B φ₀ idx
  have hF_θ : ∀ᶠ t in F, marchioroTheta E B g φ₀ t₀ t =
      Real.arcsin (Real.cos (3 * φ₀) / marchioroKappa g B) - c₀ +
        3 * Real.arctan (B * (t - t₀)⁻¹ / (Real.sqrt 2 * E)) := hF_sign.mono fun t hst ↦ by
    have hne : t - t₀ ≠ 0 := fun h ↦ by simp [h] at hst
    have hinv : Real.sqrt 2 * E * (t - t₀) / B = (B * (t - t₀)⁻¹ / (Real.sqrt 2 * E))⁻¹ := by
      field_simp [hB.ne', hE.ne', hne]
    rcases hσ with rfl | rfl
    · rw [marchioroTheta_def, hinv, Real.arctan_inv_of_pos
        (div_pos (mul_pos hB (inv_pos.mpr (by linarith))) (by positivity))]
      dsimp [c₀]; ring
    · rw [marchioroTheta_def, hinv, Real.arctan_inv_of_neg (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hB (inv_lt_zero.mpr (by linarith))) (by positivity))]
      dsimp [c₀]; ring
  have hq_lim : Real.sqrt (2 * E) * marchioroTrigDeriv φ_lim i * (B * Real.cos (3 * φ₀) /
      (Real.sqrt 2 * E * Real.sin (3 * marchioroPhiInf g B φ₀))) = q_lim := by
    rcases hσ with rfl | rfl
    · simpa [q_lim, idx, φ_lim] using marchioro_asymptote_deriv_match hE hg hB hκ hφ₀ i
    · simp only [q_lim, idx, φ_lim, show (-1 : ℝ) = 1 ↔ False by norm_num, ↓reduceIte]
      rw [(marchioro_trig_rev (marchioroPhiInf g B φ₀) i).2]
      exact marchioro_asymptote_deriv_match hE hg hB hκ hφ₀ (Fin.rev i)
  let ρ : ℝ → ℝ := fun s ↦ Real.sqrt (2 * E + (B ^ 2 / E) * s ^ 2)
  let θs : ℝ → ℝ := fun s ↦ Real.arcsin (Real.cos (3 * φ₀) / marchioroKappa g B) - c₀ +
    3 * Real.arctan (B * s / (Real.sqrt 2 * E))
  let φs : ℝ → ℝ := fun s ↦ (1 / 3 : ℝ) * Real.arccos (marchioroKappa g B * Real.sin (θs s))
  let G : ℝ → ℝ := fun s ↦ σ * ρ s * marchioroTrig (φs s) i
  have hθ0 : θs 0 = Real.arcsin (Real.cos (3 * φ₀) / marchioroKappa g B) - c₀ := by simp [θs]
  have hφ0 : φs 0 = φ_lim := by dsimp [φs]; rw [hθ0, hsin_val, hφ_lim]
  have hx_lt : marchioroKappa g B * Real.sin (θs 0) ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hdp : 0 < marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2 := by rw [hκ2]; linarith
    have hrt : Real.sqrt (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by rw [hκ2]; linarith [sq_nonneg (Real.cos (3 * φ₀)),
        show 0 < 9 * g / (2 * B ^ 2) by positivity])
    rw [hθ0, hsin_val]; rcases hσ with rfl | rfl <;>
      exact ⟨by linarith [Real.sqrt_pos.mpr hdp], by linarith [Real.sqrt_pos.mpr hdp]⟩
  have hφ_deriv : HasDerivAt φs (σ * (B * Real.cos (3 * φ₀) /
      (Real.sqrt 2 * E * Real.sin (3 * marchioroPhiInf g B φ₀)))) 0 := by
    have ha : HasDerivAt (fun s ↦ B * s / (Real.sqrt 2 * E)) (B / (Real.sqrt 2 * E)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul B).div_const (Real.sqrt 2 * E)
    have hθ_d : HasDerivAt θs (3 * B / (Real.sqrt 2 * E)) 0 := by
      refine ((((Real.hasDerivAt_arctan _).comp 0 ha).const_mul 3).const_add _).congr_deriv ?_
      simp; ring
    refine (((Real.hasDerivAt_arccos hx_lt.1.ne' hx_lt.2.ne).comp 0
      ((hθ_d.sin).const_mul (marchioroKappa g B))).const_mul (1 / 3 : ℝ)).congr_deriv ?_
    have h1 : Real.arccos (marchioroKappa g B * Real.sin (θs 0)) = 3 * φ_lim := by
      have := congrArg (3 * ·) hφ0; dsimp [φs] at this; linarith
    rw [show Real.sqrt (1 - (marchioroKappa g B * Real.sin (θs 0)) ^ 2) =
        Real.sin (3 * marchioroPhiInf g B φ₀) by rw [← Real.sin_arccos, h1, hsin3_lim],
      hθ0, hcos_val, hsa]; field_simp [hκpos.ne', hs3pos.ne']
  have hG_deriv : HasDerivAt G q_lim 0 := by
    have hρ_d : HasDerivAt ρ 0 0 := by
      simpa [ρ] using (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (B ^ 2 / E)).const_add
        (2 * E)).sqrt (by positivity)
    refine ((hρ_d.const_mul σ).mul ((hasDerivAt_marchioroTrig (φs 0) i).comp 0
      hφ_deriv)).congr_deriv ?_
    rw [mul_zero, zero_mul, zero_add, show ρ 0 = Real.sqrt (2 * E) by simp [ρ], hφ0, ← hq_lim]
    rcases hσ with rfl | rfl <;> ring
  have hG0 : G 0 = p_lim := by
    dsimp [G, ρ]; rw [show 2 * E + B ^ 2 / E * 0 ^ 2 = 2 * E by ring, hφ0]
    exact marchioro_p_lim_eq hE hσ i
  have hev : (fun t ↦ marchioroQ 0 0 E B g φ₀ t₀ t i - p_lim * (t - t₀)) =ᶠ[F]
      fun t ↦ slope G 0 (t - t₀)⁻¹ := by
    filter_upwards [hF_sign, hF_θ] with t hst hθt
    have hne : t - t₀ ≠ 0 := fun h ↦ by simp [h] at hst
    rw [show marchioroQ 0 0 E B g φ₀ t₀ t i = (t - t₀) * G (t - t₀)⁻¹ by
      rw [marchioroQ_eq_trig, zero_add, zero_mul, zero_add, marchioroPhi_def, hθt,
        ← marchioro_r_inv_mul hE hσ hst]; dsimp [G, ρ, φs, θs]; ring,
      slope_def_field, sub_zero, hG0]; field_simp [hne]
  exact Tendsto.congr' hev.symm ((hasDerivAt_iff_tendsto_slope.mp hG_deriv).comp hs_tend)
/-- Asymptotic trajectory convergence as `t → +∞` (`Calogero.tex:276–278, 285, 290–292`). -/
theorem tendsto_marchioroQ_asymptote_atTop {E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B)
    (hg : 0 < g) (hκ : 9 * g < 2 * B ^ 2)
    (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2)) (i : Fin 3) :
    Tendsto (fun t ↦ marchioroQ 0 0 E B g φ₀ t₀ t i - marchioroPInf E g B φ₀ i * (t - t₀))
      atTop (𝓝 (marchioroQInf E g B φ₀ i)) := by
  have hsub : Tendsto (fun t ↦ t - t₀) atTop atTop := by
    simpa [sub_eq_add_neg] using (tendsto_id : Tendsto id atTop atTop).atTop_add tendsto_const_nhds
  simpa using tendsto_marchioroQ_asymptote_dir i hE hB hg hκ hφ₀ (Or.inl rfl)
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp hsub,
      (eventually_gt_atTop t₀).mono fun _ ht ↦ inv_ne_zero (sub_pos.mpr ht).ne'⟩)
    ((eventually_gt_atTop t₀).mono fun _ ht ↦ by linarith)
/-- Asymptotic trajectory convergence as `t → -∞` (`Calogero.tex:279–281, 286, 290–292`). -/
theorem tendsto_marchioroQ_asymptote_atBot {E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B)
    (hg : 0 < g) (hκ : 9 * g < 2 * B ^ 2)
    (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2)) (i : Fin 3) :
    Tendsto (fun t ↦ marchioroQ 0 0 E B g φ₀ t₀ t i -
        marchioroPInf E g B φ₀ (Fin.rev i) * (t - t₀))
      atBot (𝓝 (marchioroQInf E g B φ₀ (Fin.rev i))) := by
  have hsub : Tendsto (fun t ↦ t - t₀) atBot atBot := by
    simpa [sub_eq_add_neg] using (tendsto_id : Tendsto id atBot atBot).atBot_add tendsto_const_nhds
  simpa [show (-1 : ℝ) = 1 ↔ False by norm_num] using
    tendsto_marchioroQ_asymptote_dir i hE hB hg hκ hφ₀ (Or.inr rfl)
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atBot_zero.comp hsub,
        (eventually_lt_atBot t₀).mono fun _ ht ↦ inv_ne_zero (sub_neg.mpr ht).ne⟩)
      ((eventually_lt_atBot t₀).mono fun _ ht ↦ by linarith)
/-- Zero overall classical phase shifts `δᵢ = 0` for the $A_2$-Calogero Marchioro solution
(`Calogero.tex:340–342`). -/
theorem marchioro_phaseShift_eq_zero {R₀ E B g φ₀ t₀ : ℝ} (hE : 0 < E) (hB : 0 < B)
    (hg : 0 < g) (hκ : 9 * g < 2 * B ^ 2)
    (hφ₀ : Real.cos (3 * φ₀) ^ 2 < 1 - 9 * g / (2 * B ^ 2)) (i : Fin 3) :
    Tendsto (fun t ↦ marchioroQ R₀ 0 E B g φ₀ t₀ t i -
        marchioroQ R₀ 0 E B g φ₀ t₀ (-t) (Fin.rev i) - 2 * marchioroPInf E g B φ₀ i * t)
      atTop (𝓝 0) := by
  have ht_bot := (tendsto_marchioroQ_asymptote_atBot (t₀ := t₀) hE hB hg hκ hφ₀ (Fin.rev i)).comp
    tendsto_neg_atTop_atBot
  rw [Fin.rev_rev] at ht_bot
  have hdiff := (tendsto_marchioroQ_asymptote_atTop (t₀ := t₀) hE hB hg hκ hφ₀ i).sub ht_bot
  rw [sub_self] at hdiff
  refine hdiff.congr fun t ↦ ?_
  have hR0 : ∀ s j, marchioroQ R₀ 0 E B g φ₀ t₀ s j = R₀ + marchioroQ 0 0 E B g φ₀ t₀ s j :=
    fun s j ↦ by simp [marchioroQ_eq_trig]
  rw [hR0 t i, hR0 (-t) (Fin.rev i)]; dsimp [Function.comp_def]; ring
/-- Galilean momentum shift invariance for the $A_2$ $Q_2$-flow (`Calogero.tex:365`). -/
theorem a2Calogero_galileanShift (f fp : ℝ → ℝ) (g c : ℝ)
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ t (j : Fin 3), HasDerivAt f (fp ⟪a2Root j, q t⟫_ℝ) ⟪a2Root j, q t⟫_ℝ) :
    let ones : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    (∀ t, a2Q1 (q t, p t + c • ones) = a2Q1 (q t, p t) + 3 * c) ∧
      (∀ t (s : ℝ), a2Q2GradQ f fp g (q t + s • ones) = a2Q2GradQ f fp g (q t)) ∧
      ((∀ t, A2Q2FlowODE f fp g q p t) →
        ∀ t, A2Q2FlowODE f fp g (fun s ↦ q s + (c * s) • ones) (fun s ↦ p s + c • ones) t) ∧
      (∀ t (i : Fin 3), a2Q3GradP f g (q t, p t + c • ones) i =
        a2Q3GradP f g (q t, p t) i + 2 * c * p t i + c ^ 2) := by
  let ones : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hroot : ∀ t (s : ℝ) (j : Fin 3), ⟪a2Root j, q t + s • ones⟫_ℝ = ⟪a2Root j, q t⟫_ℝ :=
    fun t s ↦ forall_fin3 (by simp [ones]) (by simp [ones]) (by simp [ones])
  refine ⟨fun t ↦ by rw [a2Q1_def, a2Q1_def]; simp; ring,
    fun t s ↦ by rw [a2Q2GradQ_def, a2Q2GradQ_def]; congr 2; ext j; rw [hroot t s j],
    fun hode t ↦ ?_, fun t i ↦ by fin_cases i <;> simp [a2Q3GradP_zero, a2Q3GradP_one,
      a2Q3GradP_two] <;> ring⟩
  have hf_shift : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q t + (c * t) • ones⟫_ℝ)
      ⟪a2Root j, q t + (c * t) • ones⟫_ℝ := fun j ↦ by rw [hroot t (c * t) j]; exact hf t j
  rw [a2Q2FlowODE_iff_hamiltonianVectorField g hf_shift,
    hamiltonianVectorField_a2Q2 g hf_shift, hasDerivAt_prod_fin3_iff]
  have hode_t := hode t
  rw [a2Q2FlowODE_iff_hamiltonianVectorField g (hf t),
    hamiltonianVectorField_a2Q2 g (hf t), hasDerivAt_prod_fin3_iff] at hode_t
  rw [show a2Q2GradQ f fp g (q t + (c * t) • ones) = a2Q2GradQ f fp g (q t) by
    rw [a2Q2GradQ_def, a2Q2GradQ_def]; congr 2; ext j; rw [hroot t (c * t) j]]
  exact ⟨hode_t.1.add (by simpa using ((hasDerivAt_id' t).const_mul c).smul_const ones),
    hode_t.2.add_const (c • ones)⟩


end Papers.arxiv_2307_15210
