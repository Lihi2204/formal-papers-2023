module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.RelativeMinimax
public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.WeightedAlternation
public import Papers.arxiv_2307_15600.Extrema
public import Papers.arxiv_2307_15600.SignedMonic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Set.Card

/-!
# Scale Invariance, Monotonicity in $\rho$, and Minimax Leading-Sign Theorem

Formalizes Section 4.4 (*Method for choosing an optimal value for $c$*) together with the exact
degree-$n$ and leading-coefficient sign $(-1)^n$ theorem referenced in Section 6 of Mike Day,
*Generalising the Fast Reciprocal Square Root Algorithm* (`arXiv:2307.15600v1`).

## Main declarations

- `Papers.arxiv_2307_15600.rho`, `Papers.arxiv_2307_15600.zHat`,
  `Papers.arxiv_2307_15600.weightedBestUniformError_posRootWeight_eq_unit`: interval aspect ratio
  $\rho(c) = z_{\max}(c) / z_{\min}(c)$, normalized coordinate $\widehat{z} = z / z_{\min}(c)$,
  integer-shift invariance, and scale-invariance of relative-error polynomial approximation.
- `Papers.arxiv_2307_15600.stationaryPoly`, `Papers.arxiv_2307_15600.hasDerivAt_unitRelError`,
  `Papers.arxiv_2307_15600.equioscillation_endpoints_unit`,
  `Papers.arxiv_2307_15600.ncard_extremePoints_unit_eq`,
  `Papers.arxiv_2307_15600.weightedBestUniformError_unit_strictMono`: derivative and
  stationary-point bound for relative error on $[1, \rho]$, forced endpoint equioscillation, exact
  $n + 2$ count of extremal points, and strict monotonicity of the degree-$n$ minimax error in
  $\rho$.
- `Papers.arxiv_2307_15600.weightedBestUniformApproximant_posRootWeight_degree_and_sign`: exact
  degree $n$ and leading-coefficient sign $(-1)^n$ of the relative-error minimax polynomial for
  $z^{-1/b}$ on $[z_1, z_2]$.

## Source correspondence

- Section 4.4 (`optimal_c.tex`, Eq. `\eqref{eq:rho}`): `rho`, `zHat`,
  `weightedBestUniformError_posRootWeight_eq_unit`, `stationaryPoly`,
  `hasDerivAt_unitRelError`, `equioscillation_endpoints_unit`, `ncard_extremePoints_unit_eq`,
  `weightedBestUniformError_unit_strictMono`.
- Section 6 (`use_of_monics.tex`, line 13):
  `weightedBestUniformApproximant_posRootWeight_degree_and_sign`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_15600

open scoped Polynomial
open Filter Topology

@[expose] public section

/-! ### Section 4.4: Interval Ratio $\rho(c)$, Scale-Invariance, and Strict Monotonicity -/

/-- The auxiliary interval aspect ratio $\rho(c) = z_{\max}(c) / z_{\min}(c)$. -/
noncomputable def rho (a b : ℕ) (c : ℝ) : ℝ := zMax a b c / zMin a b c

/-- Definitional unfolding of `rho`. -/
theorem rho_def (a b : ℕ) (c : ℝ) : rho a b c = zMax a b c / zMin a b c := rfl

/-- `rho a b c` is strictly positive for all $a, b \in \mathbb{N}$ and $c \in \mathbb{R}$. -/
theorem rho_pos (a b : ℕ) (c : ℝ) : 0 < rho a b c := div_pos (zMax_pos a b c) (zMin_pos a b c)

/-- For $a, b > 0$ and any $c \in \mathbb{R}$, the aspect ratio satisfies $1 < \rho(c)$. -/
theorem one_lt_rho {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) : 1 < rho a b c :=
  (one_lt_div (zMin_pos a b c)).mpr (zMin_lt_zMax ha hb c)

/-- `rho a b` is invariant under integer shifts of $c$. -/
@[simp, grind =]
theorem rho_add_int (a b : ℕ) (c : ℝ) (s : ℤ) : rho a b (c + (s : ℝ)) = rho a b c := by
  rw [rho_def, rho_def, zMax_add_int, zMin_add_int,
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ s ≠ 0)]

/-- The normalized auxiliary coordinate $\widehat{z}(z) = z / z_{\min}(c)$. -/
noncomputable def zHat (a b : ℕ) (c z : ℝ) : ℝ := z / zMin a b c

/-- Definitional unfolding of `zHat`. -/
theorem zHat_def (a b : ℕ) (c z : ℝ) : zHat a b c z = z / zMin a b c := rfl

/-- Membership in $[1, \rho(c)]$ under $\widehat{z}$ is equivalent to membership in
$[z_{\min}(c), z_{\max}(c)]$. -/
theorem zHat_mem_Icc_iff (a b : ℕ) (c z : ℝ) :
    zHat a b c z ∈ Set.Icc 1 (rho a b c) ↔ z ∈ Set.Icc (zMin a b c) (zMax a b c) := by
  have hz_pos : 0 < zMin a b c := zMin_pos a b c
  rw [zHat_def, rho_def, Set.mem_Icc, Set.mem_Icc, one_le_div hz_pos,
    div_le_div_iff_of_pos_right hz_pos]

/-- The linear rescaling $\widehat{z}$ maps $[z_{\min}(c), z_{\max}(c)]$ onto $[1, \rho(c)]$. -/
theorem image_zHat_Icc (a b : ℕ) (c : ℝ) :
    zHat a b c '' Set.Icc (zMin a b c) (zMax a b c) = Set.Icc 1 (rho a b c) := by
  have hz_pos : 0 < zMin a b c := zMin_pos a b c
  ext u
  exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ (zHat_mem_Icc_iff a b c z).mpr hz,
    fun hu ↦ ⟨zMin a b c * u, (zHat_mem_Icc_iff a b c _).mp (by
      rwa [zHat_def, mul_div_cancel_left₀ u hz_pos.ne']),
      by rw [zHat_def, mul_div_cancel_left₀ u hz_pos.ne']⟩⟩

private lemma scale_comp_mem_degreeLE {n : ℕ} (α β : ℝ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    α • p.comp (Polynomial.C β * Polynomial.X) ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE] at hp ⊢
  refine (Polynomial.degree_smul_le α _).trans ?_
  by_cases h0 : p.comp (Polynomial.C β * Polynomial.X) = 0
  · rw [h0, Polynomial.degree_zero]; exact bot_le
  · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_le, Polynomial.natDegree_comp]
    have hdeg1 : (Polynomial.C β * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le β Polynomial.X).trans (by simp)
    have hp_nat : p.natDegree ≤ n := Polynomial.natDegree_le_of_degree_le hp
    exact (Nat.mul_le_mul_left p.natDegree hdeg1).trans (by simpa using hp_nat)

private lemma norm_posRootWeight_mul_sub_eq_unit (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (p : ℝ[X]) :
    ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ =
      ‖posRootWeight b zero_lt_one *
        (invRootMap b zero_lt_one -
          (z₁ ^ (1 / (b : ℝ)) • p.comp (Polynomial.C z₁ * Polynomial.X)).toContinuousMapOn
            (Set.Icc 1 (z₂ / z₁)))‖ := by
  set q : ℝ[X] := z₁ ^ (1 / (b : ℝ)) • p.comp (Polynomial.C z₁ * Polynomial.X)
  have hpoint : ∀ u : ℝ, 0 < u →
      1 - (z₁ * u) ^ (1 / (b : ℝ)) * p.eval (z₁ * u) = 1 - u ^ (1 / (b : ℝ)) * q.eval u := by
    intro u hu
    have hq : q.eval u = z₁ ^ (1 / (b : ℝ)) * p.eval (z₁ * u) := by
      simp [q, Polynomial.eval_smul, Polynomial.eval_comp, smul_eq_mul]
    rw [hq, Real.mul_rpow hz₁.le hu.le]; ring
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ ?_
    have hu_mem : z.1 / z₁ ∈ Set.Icc 1 (z₂ / z₁) :=
      ⟨(one_le_div hz₁).mpr z.2.1, (div_le_div_iff_of_pos_right hz₁).mpr z.2.2⟩
    have hle := ContinuousMap.norm_coe_le_norm
      (posRootWeight b zero_lt_one *
        (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 (z₂ / z₁))))
      ⟨z.1 / z₁, hu_mem⟩
    rw [Real.norm_eq_abs, posRootWeight_mul_sub_apply,
      ← hpoint (z.1 / z₁) (lt_of_lt_of_le zero_lt_one hu_mem.1),
      mul_div_cancel₀ z.1 hz₁.ne', ← posRootWeight_mul_sub_apply b hz₁ p z] at hle
    simpa [Real.norm_eq_abs] using hle
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u ↦ ?_
    have hz_mem : z₁ * u.1 ∈ Set.Icc z₁ z₂ :=
      ⟨le_mul_of_one_le_right hz₁.le u.2.1, (le_div_iff₀' hz₁).mp u.2.2⟩
    have hle := ContinuousMap.norm_coe_le_norm
      (posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂)))
      ⟨z₁ * u.1, hz_mem⟩
    rw [Real.norm_eq_abs, posRootWeight_mul_sub_apply,
      hpoint u.1 (lt_of_lt_of_le zero_lt_one u.2.1),
      ← posRootWeight_mul_sub_apply b zero_lt_one q u] at hle
    simpa [Real.norm_eq_abs] using hle

/-- **Scale-invariance of relative-error polynomial approximation**: the degree-$n$ minimax
relative error of $z^{-1/b}$ on $[z_1, z_2]$ depends only on the aspect ratio $z_2 / z_1$ and
equals the minimax relative error on $[1, z_2 / z_1]$. -/
theorem weightedBestUniformError_posRootWeight_eq_unit (b n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) :
    Polynomial.weightedBestUniformError z₁ z₂ n (posRootWeight b hz₁) (invRootMap b hz₁) =
      Polynomial.weightedBestUniformError 1 (z₂ / z₁) n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq_deg, hq_err⟩ := Polynomial.exists_weightedBestUniformApproximant 1 (z₂ / z₁) n
      (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one)
    let p : ℝ[X] := z₁ ^ (-(1 / (b : ℝ))) • q.comp (Polynomial.C z₁⁻¹ * Polynomial.X)
    have hcomp_eq : z₁ ^ (1 / (b : ℝ)) • p.comp (Polynomial.C z₁ * Polynomial.X) = q := by
      have hpow : z₁ ^ (1 / (b : ℝ)) * z₁ ^ (-(1 / (b : ℝ))) = 1 := by
        rw [← Real.rpow_add hz₁, add_neg_cancel, Real.rpow_zero]
      have hlin : (Polynomial.C z₁⁻¹ * Polynomial.X).comp (Polynomial.C z₁ * Polynomial.X) =
          Polynomial.X := by
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hz₁.ne', map_one, one_mul]
      simp only [p, Polynomial.smul_comp, smul_smul, hpow, one_smul, Polynomial.comp_assoc, hlin,
        Polynomial.comp_X]
    calc Polynomial.weightedBestUniformError z₁ z₂ n (posRootWeight b hz₁) (invRootMap b hz₁)
        ≤ ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ :=
          Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _
            (scale_comp_mem_degreeLE _ _ hq_deg)
      _ = ‖posRootWeight b zero_lt_one *
            (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 (z₂ / z₁)))‖ := by
          rw [norm_posRootWeight_mul_sub_eq_unit b hz₁ p, hcomp_eq]
      _ = Polynomial.weightedBestUniformError 1 (z₂ / z₁) n
            (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) := hq_err
  · obtain ⟨p, hp_deg, hp_err⟩ := Polynomial.exists_weightedBestUniformApproximant z₁ z₂ n
      (posRootWeight b hz₁) (invRootMap b hz₁)
    let q : ℝ[X] := z₁ ^ (1 / (b : ℝ)) • p.comp (Polynomial.C z₁ * Polynomial.X)
    calc Polynomial.weightedBestUniformError 1 (z₂ / z₁) n
            (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one)
        ≤ ‖posRootWeight b zero_lt_one *
            (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 (z₂ / z₁)))‖ :=
          Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _
            (scale_comp_mem_degreeLE _ _ hp_deg)
      _ = ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ :=
          (norm_posRootWeight_mul_sub_eq_unit b hz₁ p).symm
      _ = Polynomial.weightedBestUniformError z₁ z₂ n
            (posRootWeight b hz₁) (invRootMap b hz₁) := hp_err

/-- The stationary-point polynomial $q(\widehat{z}) + b \widehat{z} q'(\widehat{z})$ governing the
critical points of the relative error $1 - \widehat{z}^{1/b} q(\widehat{z})$. -/
noncomputable def stationaryPoly (b : ℕ) (q : ℝ[X]) : ℝ[X] :=
  q + Polynomial.C (b : ℝ) * Polynomial.X * Polynomial.derivative q

/-- Definitional unfolding of `stationaryPoly`. -/
theorem stationaryPoly_def (b : ℕ) (q : ℝ[X]) :
    stationaryPoly b q = q + Polynomial.C (b : ℝ) * Polynomial.X * Polynomial.derivative q := rfl

/-- Derivative formula for the unit-interval relative error function
$t \mapsto 1 - t^{1/b} q(t)$ at any $z > 0$. -/
theorem hasDerivAt_unitRelError {b : ℕ} (hb : 0 < b) (q : ℝ[X]) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ (1 / (b : ℝ)) * q.eval t)
      (-(1 / (b : ℝ)) * z ^ (1 / (b : ℝ) - 1) * (stationaryPoly b q).eval z) z := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / (b : ℝ)))
      ((1 / (b : ℝ)) * z ^ (1 / (b : ℝ) - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hsub := (hasDerivAt_const z (1 : ℝ)).sub (h1.mul (q.hasDerivAt z))
  refine hsub.congr_deriv ?_
  have hz_pow : z ^ (1 / (b : ℝ)) = z ^ (1 / (b : ℝ) - 1) * z := by
    rw [Real.rpow_sub_one hz.ne', div_mul_cancel₀ _ hz.ne']
  rw [stationaryPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    zero_sub]
  rw [hz_pow]; field_simp [hb_ne]

/-- For any $b \in \mathbb{N}$ and nonzero polynomial $q$, `stationaryPoly b q` is nonzero. -/
theorem stationaryPoly_ne_zero {b : ℕ} {q : ℝ[X]} (hq : q ≠ 0) :
    stationaryPoly b q ≠ 0 := by
  intro hzero
  set d : ℕ := q.natDegree
  have hcoeff0 : (stationaryPoly b q).coeff d = 0 := by rw [hzero]; simp
  have hcoeff_deriv : (Polynomial.C (b : ℝ) * Polynomial.X * Polynomial.derivative q).coeff d =
      (b : ℝ) * (d : ℝ) * q.coeff d := by
    rw [mul_assoc, Polynomial.coeff_C_mul]
    cases d with
    | zero => simp
    | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  rw [stationaryPoly_def, Polynomial.coeff_add, hcoeff_deriv] at hcoeff0
  have hfac : (1 + (b : ℝ) * (d : ℝ)) * q.coeff d = 0 := by linarith
  have hpos : (0 : ℝ) < 1 + (b : ℝ) * (d : ℝ) := by positivity
  exact mul_ne_zero hpos.ne' (Polynomial.leadingCoeff_ne_zero.mpr hq) hfac

/-- If $q \in \mathcal{P}_n$, then `stationaryPoly b q` also belongs to $\mathcal{P}_n$. -/
theorem stationaryPoly_mem_degreeLE (b : ℕ) {n : ℕ} {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLE ℝ n) :
    stationaryPoly b q ∈ Polynomial.degreeLE ℝ n := by
  rw [stationaryPoly_def]
  refine add_mem hq ?_
  rw [Polynomial.mem_degreeLE] at hq ⊢
  by_cases hd : Polynomial.derivative q = 0
  · rw [hd, mul_zero, Polynomial.degree_zero]; exact bot_le
  · have hq_nat : q.natDegree ≤ n := Polynomial.natDegree_le_of_degree_le hq
    have hq_pos : 1 ≤ q.natDegree := by
      by_contra hlt
      have hq_c : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      exact hd (by rw [hq_c, Polynomial.derivative_C])
    have h1 : (Polynomial.C (b : ℝ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le (b : ℝ) Polynomial.X).trans (by simp)
    have hdeg_le : (Polynomial.C (b : ℝ) * Polynomial.X * Polynomial.derivative q).natDegree ≤ n :=
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add h1 (Polynomial.natDegree_derivative_le q))).trans (by omega)
    exact Polynomial.degree_le_natDegree.trans (by exact_mod_cast hdeg_le)

/-- For any $q \in \mathcal{P}_n$, `stationaryPoly b q` has at most $n$ distinct real roots. -/
theorem card_roots_stationaryPoly_le (b : ℕ) {n : ℕ} {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLE ℝ n) :
    (stationaryPoly b q).roots.toFinset.card ≤ n := by
  have hnat : (stationaryPoly b q).natDegree ≤ n :=
    Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp (stationaryPoly_mem_degreeLE b hq))
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hnat)

/-- On any nondegenerate interval $[1, \rho]$ with $\rho > 1$ and $b > 0$, the best degree-$n$
relative uniform approximation error to $z^{-1/b}$ is strictly positive. -/
theorem weightedBestUniformError_unit_pos {b : ℕ} (hb : 0 < b) {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) :
    0 < Polynomial.weightedBestUniformError 1 ρ n
      (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) := by
  refine lt_of_le_of_ne (Polynomial.weightedBestUniformError_nonneg _ _ _ _ _) (fun hzero ↦ ?_)
  obtain ⟨q, _, hq_err⟩ := Polynomial.exists_weightedBestUniformApproximant 1 ρ n
    (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one)
  rw [← hzero] at hq_err
  have hres0 : posRootWeight b zero_lt_one *
      (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ)) = 0 :=
    norm_eq_zero.mp hq_err
  let R : ℝ[X] := Polynomial.X * q ^ b - 1
  have hR_ne : R ≠ 0 := fun h0 ↦ by simpa [R] using congrArg (Polynomial.eval 0) h0
  have hR_root : ∀ t ∈ Set.Icc 1 ρ, t ∈ R.roots.toFinset := fun t ht ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot]
    have hpt : ((posRootWeight b zero_lt_one *
        (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ)) :
          C(Set.Icc 1 ρ, ℝ)) ⟨t, ht⟩) = 0 := by rw [hres0]; rfl
    rw [posRootWeight_mul_sub_apply] at hpt
    have hmul1 : t ^ (1 / (b : ℝ)) * q.eval t = 1 := by linarith
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hpowb : (t ^ (1 / (b : ℝ)) * q.eval t) ^ b = 1 := by rw [hmul1, one_pow]
    rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / (b : ℝ))) b, ← Real.rpow_mul ht_pos.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hb.ne'), Real.rpow_one] at hpowb
    simp [R, hpowb]
  exact (Set.Icc_infinite hρ) (R.roots.toFinset.finite_toSet.subset hR_root)

private lemma bestApproximant_unit_ne_zero {b : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ) {n : ℕ} {q : ℝ[X]}
    (hq_err : ‖posRootWeight b zero_lt_one *
        (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ))‖ =
      Polynomial.weightedBestUniformError 1 ρ n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one)) :
    q ≠ 0 := by
  intro hq0
  have hlt1 : Polynomial.weightedBestUniformError 1 ρ n
      (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) < 1 := by
    rw [posRootWeight_def]
    exact Polynomial.weightedBestUniformError_invWeight_lt_one hρ n
      (invRootMap b zero_lt_one) (invRootMap_pos b zero_lt_one)
  have hpt := ContinuousMap.norm_coe_le_norm
    (posRootWeight b zero_lt_one *
      (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ)))
    ⟨1, Set.left_mem_Icc.mpr hρ⟩
  rw [Real.norm_eq_abs, posRootWeight_mul_sub_apply, hq_err, hq0, Polynomial.eval_zero, mul_zero,
    sub_zero, abs_one] at hpt
  linarith

private lemma stationaryPoly_eval_eq_zero_of_interior_extr {b : ℕ} (hb : 0 < b) {ρ E : ℝ}
    (q : ℝ[X]) (hq_bound : ∀ t ∈ Set.Icc 1 ρ, |1 - t ^ (1 / (b : ℝ)) * q.eval t| ≤ E)
    {z : ℝ} (hz : z ∈ Set.Ioo 1 ρ)
    (hatt : |1 - z ^ (1 / (b : ℝ)) * q.eval z| = E) :
    (stationaryPoly b q).eval z = 0 := by
  set e : ℝ → ℝ := fun t ↦ 1 - t ^ (1 / (b : ℝ)) * q.eval t
  have hnhds : Set.Icc 1 ρ ∈ 𝓝 z :=
    Filter.mem_of_superset (Ioo_mem_nhds hz.1 hz.2) Set.Ioo_subset_Icc_self
  have hderiv0 : deriv e z = 0 := by
    rcases abs_eq (hatt ▸ abs_nonneg _) |>.mp hatt with hpos | hneg
    · exact IsLocalMax.deriv_eq_zero (Filter.mem_of_superset hnhds fun t ht ↦ by
        have hle := (abs_le.mp (hq_bound t ht)).2; change e t ≤ e z; linarith)
    · exact IsLocalMin.deriv_eq_zero (Filter.mem_of_superset hnhds fun t ht ↦ by
        have hle := (abs_le.mp (hq_bound t ht)).1; change e z ≤ e t; linarith)
  have hz_pos : 0 < z := lt_trans zero_lt_one hz.1
  rw [(hasDerivAt_unitRelError hb q hz_pos).deriv] at hderiv0
  have hpref : -(1 / (b : ℝ)) * z ^ (1 / (b : ℝ) - 1) ≠ 0 := by
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hrpow_pos : 0 < z ^ (1 / (b : ℝ) - 1) := Real.rpow_pos_of_pos hz_pos _
    exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hb_pos.ne')) hrpow_pos.ne'
  exact (mul_eq_zero.mp hderiv0).resolve_left hpref

private lemma card_image_castSucc_eq {n : ℕ} {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x) :
    (Finset.univ.image fun j : Fin (n + 1) ↦ x j.castSucc).card = n + 1 := by
  have hinj : Function.Injective (fun j : Fin (n + 1) ↦ x j.castSucc) :=
    hx_mono.injective.comp (Fin.castSucc_injective (n + 1))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma card_image_succ_eq {n : ℕ} {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x) :
    (Finset.univ.image fun j : Fin (n + 1) ↦ x j.succ).card = n + 1 := by
  have hinj : Function.Injective (fun j : Fin (n + 1) ↦ x j.succ) :=
    hx_mono.injective.comp (Fin.succ_injective (n + 1))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **Forced endpoint equioscillation**: for the degree-$n$ relative-error minimax polynomial $q$
on $[1, \rho]$ ($\rho > 1$, $b > 0$), every equioscillating $(n + 2)$-tuple of nodes must include
both endpoints $1$ and $\rho$. -/
theorem equioscillation_endpoints_unit {b n : ℕ} (hb : 0 < b) {ρ : ℝ} (hρ : 1 < ρ)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ n)
    (hq_err : ‖posRootWeight b zero_lt_one *
        (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ))‖ =
      Polynomial.weightedBestUniformError 1 ρ n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one))
    {x : Fin (n + 2) → ℝ} (hx_mono : StrictMono x) (hx : ∀ k, x k ∈ Set.Icc 1 ρ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin (n + 2),
      1 - (x k) ^ (1 / (b : ℝ)) * q.eval (x k) =
        σ * (-1) ^ (k : ℕ) *
          ‖posRootWeight b zero_lt_one *
            (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ))‖) :
    x 0 = 1 ∧ x (Fin.last (n + 1)) = ρ := by
  set E : ℝ := ‖posRootWeight b zero_lt_one *
    (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ))‖
  have hq0 : q ≠ 0 := bestApproximant_unit_ne_zero hρ.le hq_err
  have hst_ne : stationaryPoly b q ≠ 0 := stationaryPoly_ne_zero hq0
  have hcard_le : (stationaryPoly b q).roots.toFinset.card ≤ n := card_roots_stationaryPoly_le b hq
  have hbound : ∀ t ∈ Set.Icc 1 ρ, |1 - t ^ (1 / (b : ℝ)) * q.eval t| ≤ E := fun t ht ↦ by
    have hle := ContinuousMap.norm_coe_le_norm
      (posRootWeight b zero_lt_one *
        (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ))) ⟨t, ht⟩
    rwa [Real.norm_eq_abs, posRootWeight_mul_sub_apply] at hle
  have hatt : ∀ k : Fin (n + 2), |1 - (x k) ^ (1 / (b : ℝ)) * q.eval (x k)| = E := fun k ↦ by
    rw [halt k, abs_mul, abs_mul]
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [hσ_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul, abs_of_nonneg (norm_nonneg _)]
  have hmem_root : ∀ k : Fin (n + 2), x k ∈ Set.Ioo 1 ρ →
      x k ∈ (stationaryPoly b q).roots.toFinset := fun k hk ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hst_ne, Polynomial.IsRoot]
    exact stationaryPoly_eval_eq_zero_of_interior_extr hb q hbound hk (hatt k)
  constructor
  · by_contra hne
    have hsub : (Finset.univ.image fun j : Fin (n + 1) ↦ x j.castSucc) ⊆
        (stationaryPoly b q).roots.toFinset := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      exact hmem_root j.castSucc
        ⟨lt_of_lt_of_le (lt_of_le_of_ne (hx 0).1 (Ne.symm hne)) (hx_mono.monotone (Fin.zero_le _)),
          lt_of_lt_of_le (hx_mono (Fin.castSucc_lt_last j)) (hx (Fin.last (n + 1))).2⟩
    have hcard_img := card_image_castSucc_eq hx_mono
    have := (Finset.card_le_card hsub).trans hcard_le; omega
  · by_contra hne
    have hsub : (Finset.univ.image fun j : Fin (n + 1) ↦ x j.succ) ⊆
        (stationaryPoly b q).roots.toFinset := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      exact hmem_root j.succ ⟨lt_of_le_of_lt (hx 0).1 (hx_mono (Fin.succ_pos j)),
        lt_of_le_of_lt (hx_mono.monotone (Fin.le_last _))
          (lt_of_le_of_ne (hx (Fin.last (n + 1))).2 hne)⟩
    have hcard_img := card_image_succ_eq hx_mono
    have := (Finset.card_le_card hsub).trans hcard_le; omega

/-- **Exact count of extremal deviation points on $[1, \rho]$**: for $b > 0$, $\rho > 1$, and $q$
achieving the degree-$n$ minimax relative error on $[1, \rho]$, the set of all points attaining the
peak relative error is finite and has cardinality exactly $n + 2$ (the two endpoints $1, \rho$ plus
the $n$ roots of `stationaryPoly b q` in $(1, \rho)$). -/
theorem ncard_extremePoints_unit_eq {b n : ℕ} (hb : 0 < b) {ρ : ℝ} (hρ : 1 < ρ)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ n)
    (hq_err : ‖posRootWeight b zero_lt_one *
        (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ))‖ =
      Polynomial.weightedBestUniformError 1 ρ n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one)) :
    let E := ‖posRootWeight b zero_lt_one *
      (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ))‖
    let S : Set ℝ := {z ∈ Set.Icc 1 ρ | |1 - z ^ (1 / (b : ℝ)) * q.eval z| = E}
    S.Finite ∧ S.ncard = n + 2 := by
  intro E S
  have hq0 : q ≠ 0 := bestApproximant_unit_ne_zero hρ.le hq_err
  have hst_ne : stationaryPoly b q ≠ 0 := stationaryPoly_ne_zero hq0
  have hcard_le : (stationaryPoly b q).roots.toFinset.card ≤ n := card_roots_stationaryPoly_le b hq
  have hbound : ∀ t ∈ Set.Icc 1 ρ, |1 - t ^ (1 / (b : ℝ)) * q.eval t| ≤ E := fun t ht ↦ by
    have hle := ContinuousMap.norm_coe_le_norm
      (posRootWeight b zero_lt_one *
        (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ))) ⟨t, ht⟩
    rwa [Real.norm_eq_abs, posRootWeight_mul_sub_apply] at hle
  let T : Set ℝ := insert 1 (insert ρ ((stationaryPoly b q).roots.toFinset : Set ℝ))
  have hT_fin : T.Finite :=
    (((stationaryPoly b q).roots.toFinset.finite_toSet).insert ρ).insert 1
  have hS_sub : S ⊆ T := by
    intro z hz
    by_cases h1 : z = 1
    · exact Or.inl h1
    · by_cases h2 : z = ρ
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ?_)
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hst_ne, Polynomial.IsRoot]
        exact stationaryPoly_eval_eq_zero_of_interior_extr hb q hbound
          ⟨lt_of_le_of_ne hz.1.1 (Ne.symm h1), lt_of_le_of_ne hz.1.2 h2⟩ hz.2
  have hS_fin : S.Finite := hT_fin.subset hS_sub
  have hT_ncard : T.ncard ≤ n + 2 := by
    have h1 : T.ncard ≤ (insert ρ ((stationaryPoly b q).roots.toFinset : Set ℝ)).ncard + 1 :=
      Set.ncard_insert_le 1 _
    have h2 : (insert ρ ((stationaryPoly b q).roots.toFinset : Set ℝ)).ncard ≤
        ((stationaryPoly b q).roots.toFinset : Set ℝ).ncard + 1 :=
      Set.ncard_insert_le ρ _
    have h3 : ((stationaryPoly b q).roots.toFinset : Set ℝ).ncard =
        (stationaryPoly b q).roots.toFinset.card := Set.ncard_coe_finset _
    omega
  have hS_le : S.ncard ≤ n + 2 := (Set.ncard_le_ncard hS_sub hT_fin).trans hT_ncard
  obtain ⟨_, x, hx, σ, hx_mono, hσ, halt⟩ := Polynomial.isWeightedUniformEquioscillatingOn_iff.mp
    ((Polynomial.weightedBestUniformError_eq_norm_iff_isWeightedUniformEquioscillatingOn hρ n
      (posRootWeight_pos b zero_lt_one) (invRootMap b zero_lt_one) hq).mp hq_err)
  have hrange_sub : Set.range x ⊆ S := by
    rintro _ ⟨k, rfl⟩
    refine ⟨hx k, ?_⟩
    have hpt : 1 - (x k) ^ (1 / (b : ℝ)) * q.eval (x k) = σ * (-1) ^ (k : ℕ) * E := by
      rw [← posRootWeight_mul_sub_apply b zero_lt_one q ⟨x k, hx k⟩]
      exact halt k
    rw [hpt, abs_mul, abs_mul]
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [hσ_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul, abs_of_nonneg (norm_nonneg _)]
  have hrange_ncard : (Set.range x).ncard = n + 2 := by
    rw [Set.ncard_range_of_injective hx_mono.injective, Nat.card_fin]
  have hS_ge : n + 2 ≤ S.ncard := hrange_ncard ▸ Set.ncard_le_ncard hrange_sub hS_fin
  exact ⟨hS_fin, le_antisymm hS_le hS_ge⟩

/-- **Strict monotonicity of minimax relative error in $\rho$**: for $b > 0$, every polynomial
degree $n$, and $1 \le \rho_1 < \rho_2$, the degree-$n$ minimax relative error of $z^{-1/b}$ on
$[1, \rho_1]$ is strictly smaller than on $[1, \rho_2]$. -/
theorem weightedBestUniformError_unit_strictMono {b : ℕ} (hb : 0 < b) (n : ℕ)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 1 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) :
    Polynomial.weightedBestUniformError 1 ρ₁ n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) <
      Polynomial.weightedBestUniformError 1 ρ₂ n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) := by
  have hρ₂ : 1 < ρ₂ := lt_of_le_of_lt hρ₁ hρ₁₂
  rcases eq_or_lt_of_le hρ₁ with rfl | hρ₁_gt
  · have hzero : Polynomial.weightedBestUniformError 1 1 n
        (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one) = 0 := by
      refine le_antisymm ?_ (Polynomial.weightedBestUniformError_nonneg _ _ _ _ _)
      have hC_deg : (Polynomial.C (1 : ℝ)) ∈ Polynomial.degreeLE ℝ n :=
        Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans (by exact_mod_cast Nat.zero_le n))
      refine (Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _ hC_deg).trans
        ((ContinuousMap.norm_le _ le_rfl).mpr fun z ↦ ?_)
      have hz1 : z.1 = 1 := le_antisymm z.2.2 z.2.1
      rw [Real.norm_eq_abs, posRootWeight_mul_sub_apply, hz1, Real.one_rpow, Polynomial.eval_C,
        mul_one, sub_self, abs_zero]
    rw [hzero]; exact weightedBestUniformError_unit_pos hb hρ₂ n
  · set E₁ : ℝ := Polynomial.weightedBestUniformError 1 ρ₁ n
      (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one)
    set E₂ : ℝ := Polynomial.weightedBestUniformError 1 ρ₂ n
      (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one)
    obtain ⟨q, hq_deg, hq_err⟩ := Polynomial.exists_weightedBestUniformApproximant 1 ρ₂ n
      (posRootWeight b zero_lt_one) (invRootMap b zero_lt_one)
    have hbound2 : ∀ t ∈ Set.Icc 1 ρ₂, |1 - t ^ (1 / (b : ℝ)) * q.eval t| ≤ E₂ := fun t ht ↦ by
      have hle := ContinuousMap.norm_coe_le_norm
        (posRootWeight b zero_lt_one *
          (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ₂))) ⟨t, ht⟩
      rwa [Real.norm_eq_abs, posRootWeight_mul_sub_apply, hq_err] at hle
    have hnorm_le : ‖posRootWeight b zero_lt_one *
          (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ₁))‖ ≤ E₂ :=
      (ContinuousMap.norm_le _ (Polynomial.weightedBestUniformError_nonneg _ _ _ _ _)).mpr
        fun z ↦ by
          rw [Real.norm_eq_abs, posRootWeight_mul_sub_apply]
          exact hbound2 z.1 ⟨z.2.1, z.2.2.trans hρ₁₂.le⟩
    refine lt_of_le_of_ne
      ((Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _ hq_deg).trans hnorm_le)
      fun hEq ↦ ?_
    have hq_opt1 : ‖posRootWeight b zero_lt_one *
          (invRootMap b zero_lt_one - q.toContinuousMapOn (Set.Icc 1 ρ₁))‖ = E₁ :=
      le_antisymm (hEq ▸ hnorm_le)
        (Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _ hq_deg)
    obtain ⟨_, x, hx, σ, hx_mono, hσ, halt⟩ :=
      Polynomial.isWeightedUniformEquioscillatingOn_iff.mp
        ((Polynomial.weightedBestUniformError_eq_norm_iff_isWeightedUniformEquioscillatingOn
          hρ₁_gt n (posRootWeight_pos b zero_lt_one) (invRootMap b zero_lt_one) hq_deg).mp
            hq_opt1)
    have hq0 : q ≠ 0 := bestApproximant_unit_ne_zero hρ₂.le hq_err
    have hst_ne : stationaryPoly b q ≠ 0 := stationaryPoly_ne_zero hq0
    have hcard_le : (stationaryPoly b q).roots.toFinset.card ≤ n :=
      card_roots_stationaryPoly_le b hq_deg
    have hsub : (Finset.univ.image fun j : Fin (n + 1) ↦ x j.succ) ⊆
        (stationaryPoly b q).roots.toFinset := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hst_ne, Polynomial.IsRoot]
      have hatt_j : |1 - (x j.succ) ^ (1 / (b : ℝ)) * q.eval (x j.succ)| = E₂ := by
        have hval : 1 - (x j.succ) ^ (1 / (b : ℝ)) * q.eval (x j.succ) =
            σ * (-1) ^ ((j.succ : ℕ)) * E₂ := by
          rw [← hEq, ← hq_opt1, ← halt j.succ]
          exact (posRootWeight_mul_sub_apply b zero_lt_one q ⟨x j.succ, hx j.succ⟩).symm
        rw [hval, abs_mul, abs_mul]
        have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [hσ_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul,
          abs_of_nonneg (Polynomial.weightedBestUniformError_nonneg _ _ _ _ _)]
      exact stationaryPoly_eval_eq_zero_of_interior_extr hb q hbound2
        ⟨lt_of_le_of_lt (hx 0).1 (hx_mono (Fin.succ_pos j)), lt_of_le_of_lt (hx j.succ).2 hρ₁₂⟩
        hatt_j
    have hcard_img := card_image_succ_eq hx_mono
    have := (Finset.card_le_card hsub).trans hcard_le; omega

private lemma iterate_deriv_rpow_neg_inv (b : ℕ) :
    ∀ k : ℕ, ∀ z ∈ Set.Ioi (0 : ℝ),
      (deriv^[k] (fun t : ℝ ↦ t ^ (-(1 / (b : ℝ))))) z =
        (-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, (1 / (b : ℝ) + (j : ℝ))) *
          z ^ (-(1 / (b : ℝ)) - (k : ℝ)) := by
  intro k
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hev : (deriv^[k] (fun t : ℝ ↦ t ^ (-(1 / (b : ℝ))))) =ᶠ[nhds z]
        fun t : ℝ ↦ (-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, (1 / (b : ℝ) + (j : ℝ))) *
          t ^ (-(1 / (b : ℝ)) - (k : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with t ht
      exact ih t ht
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / (b : ℝ)) - (k : ℝ)))
        ((-(1 / (b : ℝ)) - (k : ℝ)) * z ^ (-(1 / (b : ℝ)) - (k : ℝ) - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz.ne')
    have hmul := hpow.const_mul
      ((-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, (1 / (b : ℝ) + (j : ℝ))))
    rw [Function.iterate_succ_apply', (hmul.congr_of_eventuallyEq hev).deriv,
      Finset.prod_range_succ, pow_succ]
    have hexp : -(1 / (b : ℝ)) - (k : ℝ) - 1 = -(1 / (b : ℝ)) - ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp]; ring

private lemma iterate_deriv_poly_eval (p : ℝ[X]) :
    ∀ k : ℕ, ∀ z : ℝ,
      (deriv^[k] (fun t : ℝ ↦ p.eval t)) z = (Polynomial.derivative^[k] p).eval z := by
  intro k
  induction k with
  | zero => intro z; simp
  | succ k ih =>
    intro z
    have hfun : deriv^[k] (fun t : ℝ ↦ p.eval t) =
        fun t : ℝ ↦ (Polynomial.derivative^[k] p).eval t := funext ih
    rw [Function.iterate_succ_apply', hfun, (Polynomial.derivative^[k] p).hasDerivAt z |>.deriv,
      Function.iterate_succ_apply']

private lemma iterate_deriv_sub_Ioi {f g : ℝ → ℝ}
    (hf : ∀ k : ℕ, ∀ z ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv^[k] f) z)
    (hg : ∀ k : ℕ, ∀ z ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv^[k] g) z) :
    ∀ k : ℕ, ∀ z ∈ Set.Ioi (0 : ℝ),
      (deriv^[k] (fun t ↦ f t - g t)) z = (deriv^[k] f) z - (deriv^[k] g) z := by
  intro k
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    have hev : (deriv^[k] (fun t ↦ f t - g t)) =ᶠ[nhds z]
        fun t ↦ (deriv^[k] f) t - (deriv^[k] g) t := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with t ht
      exact ih t ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (((hf k z hz).hasDerivAt.sub (hg k z hz).hasDerivAt).congr_of_eventuallyEq hev).deriv

private lemma rolle_iterate {u v : ℝ} (h : ℝ → ℝ) :
    ∀ m : ℕ, (∀ k < m, ∀ z ∈ Set.Ioo u v, DifferentiableAt ℝ (deriv^[k] h) z) →
      ∀ x : Fin (m + 1) → ℝ, StrictMono x → (∀ i, x i ∈ Set.Ioo u v) → (∀ i, h (x i) = 0) →
        ∃ η ∈ Set.Ioo u v, (deriv^[m] h) η = 0 := by
  intro m
  induction m generalizing h with
  | zero =>
    intro _ x _ hx_mem hx0
    exact ⟨x 0, hx_mem 0, by simpa using hx0 0⟩
  | succ m ih =>
    intro hdiff x hx_mono hx_mem hx0
    have hstep : ∀ i : Fin (m + 1), ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv h y = 0 := by
      intro i
      have hlt : x i.castSucc < x i.succ := hx_mono Fin.castSucc_lt_succ
      have hcont : ContinuousOn h (Set.Icc (x i.castSucc) (x i.succ)) := fun t ht ↦
        (hdiff 0 (Nat.zero_lt_succ m) t ⟨lt_of_lt_of_le (hx_mem i.castSucc).1 ht.1,
          lt_of_le_of_lt ht.2 (hx_mem i.succ).2⟩).continuousAt.continuousWithinAt
      exact exists_deriv_eq_zero hlt hcont (by rw [hx0, hx0])
    choose y hy_mem hy0 using hstep
    have hy_mono : StrictMono y := fun i j hij ↦ by
      have hle : x i.succ ≤ x j.castSucc := hx_mono.monotone (Nat.succ_le_of_lt hij)
      exact lt_trans (hy_mem i).2 (lt_of_le_of_lt hle (hy_mem j).1)
    have hy_Ioo : ∀ i, y i ∈ Set.Ioo u v := fun i ↦
      ⟨lt_trans (hx_mem i.castSucc).1 (hy_mem i).1, lt_trans (hy_mem i).2 (hx_mem i.succ).2⟩
    have hdiff' : ∀ k < m, ∀ z ∈ Set.Ioo u v, DifferentiableAt ℝ (deriv^[k] (deriv h)) z := by
      intro k hk z hz
      simpa [Function.iterate_succ_apply] using hdiff (k + 1) (Nat.succ_lt_succ hk) z hz
    obtain ⟨η, hη_mem, hη0⟩ := ih (deriv h) hdiff' y hy_mono hy_Ioo hy0
    exact ⟨η, hη_mem, by simpa [Function.iterate_succ_apply] using hη0⟩

private lemma equioscillating_rpow_zeros {b n : ℕ} {z₁ z₂ E σ : ℝ} (hz₁ : 0 < z₁)
    (hE : 0 < E) (p : ℝ[X]) {x : Fin (n + 2) → ℝ} (hx_mem : ∀ k, x k ∈ Set.Icc z₁ z₂)
    (hx_mono : StrictMono x) (hσ : σ = 1 ∨ σ = -1)
    (hx_alt : ∀ k : Fin (n + 2),
      posRootWeight b hz₁ ⟨x k, hx_mem k⟩ * (invRootMap b hz₁ ⟨x k, hx_mem k⟩ - p.eval (x k)) =
        σ * (-1 : ℝ) ^ (k : ℕ) * E) :
    ∃ ξ : Fin (n + 1) → ℝ, StrictMono ξ ∧ (∀ i, ξ i ∈ Set.Ioo z₁ z₂) ∧
      ∀ i, (ξ i) ^ (-(1 / (b : ℝ))) - p.eval (ξ i) = 0 := by
  let g : ℝ → ℝ := fun z ↦ z ^ (-(1 / (b : ℝ))) - p.eval z
  have hg_zero : ∀ i : Fin (n + 1), ∃ ξ ∈ Set.Ioo (x i.castSucc) (x i.succ), g ξ = 0 := by
    intro i
    have hlt : x i.castSucc < x i.succ := hx_mono Fin.castSucc_lt_succ
    have hcont : ContinuousOn g (Set.Icc (x i.castSucc) (x i.succ)) := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hz₁ (hx_mem i.castSucc).1) ht.1
      exact ((ContinuousAt.rpow_const continuousAt_id (Or.inl ht_pos.ne')).sub
        p.continuous.continuousAt).continuousWithinAt
    have hw0 : 0 < posRootWeight b hz₁ ⟨x i.castSucc, hx_mem i.castSucc⟩ :=
      posRootWeight_pos b hz₁ _
    have hw1 : 0 < posRootWeight b hz₁ ⟨x i.succ, hx_mem i.succ⟩ := posRootWeight_pos b hz₁ _
    have he0 : posRootWeight b hz₁ ⟨x i.castSucc, hx_mem i.castSucc⟩ * g (x i.castSucc) =
        σ * (-1 : ℝ) ^ (i : ℕ) * E := by
      simpa [g, invRootMap_apply, Fin.val_castSucc] using hx_alt i.castSucc
    have he1 : posRootWeight b hz₁ ⟨x i.succ, hx_mem i.succ⟩ * g (x i.succ) =
        -(σ * (-1 : ℝ) ^ (i : ℕ) * E) := by
      have h := hx_alt i.succ
      simp only [Fin.val_succ, pow_succ] at h
      change posRootWeight b hz₁ ⟨x i.succ, hx_mem i.succ⟩ * g (x i.succ) =
        σ * ((-1 : ℝ) ^ (i : ℕ) * -1) * E at h
      linarith
    have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hsq_neg1 : ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hprod_neg :
        (posRootWeight b hz₁ ⟨x i.castSucc, hx_mem i.castSucc⟩ * g (x i.castSucc)) *
          (posRootWeight b hz₁ ⟨x i.succ, hx_mem i.succ⟩ * g (x i.succ)) < 0 := by
      rw [he0, he1]
      have hval : (σ * (-1 : ℝ) ^ (i : ℕ) * E) * -(σ * (-1 : ℝ) ^ (i : ℕ) * E) =
          -(σ ^ 2 * ((-1 : ℝ) ^ (i : ℕ)) ^ 2 * E ^ 2) := by ring
      rw [hval, hσ_sq, hsq_neg1]
      nlinarith [sq_pos_of_pos hE]
    have hsign_mul : g (x i.castSucc) * g (x i.succ) < 0 := by nlinarith [mul_pos hw0 hw1]
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign_mul.ne) with hneg | hpos
    · exact intermediate_value_Ioo hlt.le hcont ⟨hneg, pos_of_mul_neg_right hsign_mul hneg.le⟩
    · exact intermediate_value_Ioo' hlt.le hcont ⟨neg_of_mul_neg_right hsign_mul hpos.le, hpos⟩
  choose ξ hξ_mem hξ0 using hg_zero
  refine ⟨ξ, fun i j hij ↦ lt_trans (hξ_mem i).2
      (lt_of_le_of_lt (hx_mono.monotone (Nat.succ_le_of_lt hij)) (hξ_mem j).1),
    fun i ↦ ⟨lt_of_le_of_lt (hx_mem i.castSucc).1 (hξ_mem i).1,
      lt_of_lt_of_le (hξ_mem i).2 (hx_mem i.succ).2⟩, hξ0⟩

/-- **Exact degree and leading-coefficient sign of the general minimax polynomial**: for $b > 0$,
$n \in \mathbb{N}$, and $0 < z_1 < z_2$, the unique degree-$n$ relative-error minimax polynomial
for $z^{-1/b}$ on $[z_1, z_2]$ has exact degree $n$ and leading coefficient of strict sign $(-1)^n$.
-/
theorem weightedBestUniformApproximant_posRootWeight_degree_and_sign {b : ℕ} (hb : 0 < b)
    (n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) :
    let p := Polynomial.weightedBestUniformApproximant z₁ z₂ n
      (posRootWeight b hz₁) (invRootMap b hz₁)
    p.degree = (n : WithBot ℕ) ∧ 0 < (-1 : ℝ) ^ n * p.leadingCoeff := by
  intro p
  have hp_deg : p ∈ Polynomial.degreeLE ℝ n :=
    Polynomial.weightedBestUniformApproximant_mem_degreeLE _ _ _ _ _
  have hp_norm :
      ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ =
        Polynomial.weightedBestUniformError z₁ z₂ n (posRootWeight b hz₁) (invRootMap b hz₁) :=
    Polynomial.weightedBestUniformApproximant_norm_eq _ _ _ _ _
  have hE_pos : 0 <
      ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ := by
    rw [hp_norm, weightedBestUniformError_posRootWeight_eq_unit b n hz₁]
    exact weightedBestUniformError_unit_pos hb ((one_lt_div hz₁).mpr hz₁₂) n
  have halt :=
    (Polynomial.weightedBestUniformError_eq_norm_iff_isWeightedUniformEquioscillatingOn hz₁₂ n
      (posRootWeight_pos b hz₁) (invRootMap b hz₁) hp_deg).mp hp_norm
  rcases Polynomial.isWeightedUniformEquioscillatingOn_iff.mp halt with
    ⟨_, x, hx_mem, σ, hx_mono, hσ, hx_alt⟩
  obtain ⟨ξ, hξ_mono, hξ_Ioo, hξ0⟩ :=
    equioscillating_rpow_zeros hz₁ hE_pos p hx_mem hx_mono hσ hx_alt
  let g : ℝ → ℝ := fun z ↦ z ^ (-(1 / (b : ℝ))) - p.eval z
  have hf_diff : ∀ k : ℕ, ∀ z ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (deriv^[k] (fun t : ℝ ↦ t ^ (-(1 / (b : ℝ))))) z := by
    intro k z hz
    have hev : (deriv^[k] (fun t : ℝ ↦ t ^ (-(1 / (b : ℝ))))) =ᶠ[nhds z]
        fun t : ℝ ↦ (-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, (1 / (b : ℝ) + (j : ℝ))) *
          t ^ (-(1 / (b : ℝ)) - (k : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with t ht
      exact iterate_deriv_rpow_neg_inv b k t ht
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / (b : ℝ)) - (k : ℝ)))
        ((-(1 / (b : ℝ)) - (k : ℝ)) * z ^ (-(1 / (b : ℝ)) - (k : ℝ) - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz.ne')
    exact ((hpow.const_mul _).congr_of_eventuallyEq hev).differentiableAt
  have hp_diff : ∀ k : ℕ, ∀ z ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (deriv^[k] (fun t : ℝ ↦ p.eval t)) z := by
    intro k z _
    have hev : (deriv^[k] (fun t : ℝ ↦ p.eval t)) =ᶠ[nhds z]
        fun t : ℝ ↦ (Polynomial.derivative^[k] p).eval t :=
      Filter.Eventually.of_forall (iterate_deriv_poly_eval p k)
    exact (((Polynomial.derivative^[k] p).hasDerivAt z).congr_of_eventuallyEq hev).differentiableAt
  have hg_diff : ∀ k < n, ∀ z ∈ Set.Ioo z₁ z₂, DifferentiableAt ℝ (deriv^[k] g) z := by
    intro k _ z hz
    have hz_pos : z ∈ Set.Ioi (0 : ℝ) := lt_trans hz₁ hz.1
    have hev : deriv^[k] g =ᶠ[nhds z]
        fun t ↦ (deriv^[k] (fun u : ℝ ↦ u ^ (-(1 / (b : ℝ))))) t -
          (deriv^[k] (fun u : ℝ ↦ p.eval u)) t := by
      filter_upwards [isOpen_Ioi.mem_nhds hz_pos] with t ht
      exact iterate_deriv_sub_Ioi hf_diff hp_diff k t ht
    exact ((hf_diff k z hz_pos).sub (hp_diff k z hz_pos)).congr_of_eventuallyEq hev
  obtain ⟨η, hη_mem, hη0⟩ := rolle_iterate g n hg_diff ξ hξ_mono hξ_Ioo hξ0
  have hη_pos : η ∈ Set.Ioi (0 : ℝ) := lt_trans hz₁ hη_mem.1
  rw [iterate_deriv_sub_Ioi hf_diff hp_diff n η hη_pos,
    iterate_deriv_rpow_neg_inv b n η hη_pos,
    iterate_deriv_poly_eval p n η] at hη0
  have hp_iter :
      Polynomial.derivative^[n] p = Polynomial.C ((Nat.factorial n : ℝ) * p.coeff n) := by
    ext m
    rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
    split_ifs with hm
    · subst hm; simp [Nat.descFactorial_self, nsmul_eq_mul]
    · have hm_gt : n < m + n := Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero hm)
      have hc0 : p.coeff (m + n) = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLE.mp hp_deg).trans_lt (WithBot.coe_lt_coe.mpr hm_gt))
      simp [hc0]
  rw [hp_iter, Polynomial.eval_C] at hη0
  have hcoeff_eq : (Nat.factorial n : ℝ) * p.coeff n =
      (-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, (1 / (b : ℝ) + (j : ℝ))) *
        η ^ (-(1 / (b : ℝ)) - (n : ℝ)) := by linarith
  have hprod_pos : 0 < ∏ j ∈ Finset.range n, (1 / (b : ℝ) + (j : ℝ)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hrhs_pos : 0 < (∏ j ∈ Finset.range n, (1 / (b : ℝ) + (j : ℝ))) *
      η ^ (-(1 / (b : ℝ)) - (n : ℝ)) :=
    mul_pos hprod_pos (Real.rpow_pos_of_pos hη_pos _)
  have hsign_coeff : 0 < (-1 : ℝ) ^ n * p.coeff n := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hsq_neg1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hmul : (Nat.factorial n : ℝ) * ((-1 : ℝ) ^ n * p.coeff n) =
        (∏ j ∈ Finset.range n, (1 / (b : ℝ) + (j : ℝ))) *
          η ^ (-(1 / (b : ℝ)) - (n : ℝ)) := by
      calc (Nat.factorial n : ℝ) * ((-1 : ℝ) ^ n * p.coeff n)
          = (-1 : ℝ) ^ n * ((Nat.factorial n : ℝ) * p.coeff n) := by ring
        _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, (1 / (b : ℝ) + (j : ℝ))) *
              η ^ (-(1 / (b : ℝ)) - (n : ℝ))) := by rw [hcoeff_eq]
        _ = ((-1 : ℝ) ^ n) ^ 2 * (∏ j ∈ Finset.range n, (1 / (b : ℝ) + (j : ℝ))) *
              η ^ (-(1 / (b : ℝ)) - (n : ℝ)) := by ring
        _ = _ := by rw [hsq_neg1, one_mul]
    exact pos_of_mul_pos_right (hmul ▸ hrhs_pos) hfac_pos.le
  have hcoeff_ne : p.coeff n ≠ 0 := fun hc0 ↦ by
    rw [hc0, mul_zero] at hsign_coeff; exact lt_irrefl 0 hsign_coeff
  have hdeg_eq : p.degree = (n : WithBot ℕ) :=
    le_antisymm (Polynomial.mem_degreeLE.mp hp_deg) (Polynomial.le_degree_of_ne_zero hcoeff_ne)
  refine ⟨hdeg_eq, ?_⟩
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq]
  exact hsign_coeff

end

end Papers.arxiv_2307_15600
