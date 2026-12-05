module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.ChebyshevPSD
public import Papers.arxiv_2307_15822.EquivalenceOfNotions
public import Papers.arxiv_2307_15822.PolyLPFramework
public import Papers.arxiv_2307_15822.ThetaFunction

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Universal Optimality of the Integer Lattice via Periodic Polynomial Interpolation

Formalizes Section 2.6 of Hardin and Tenpas, *Universally Optimal Periodic Configurations in the
Plane* (`arXiv:2307.15822v4`), establishing `ℤ`-universal optimality of the `2m`-point equally
spaced configuration `zEvenConfig m` via Chebyshev--Hermite magic interpolation of `thetaTilde` and
deducing universal optimality of the integer lattice `intLattice` in both the periodic
coset-representative sense (`IsUniversallyOptimalLattice intLattice`) and the unrestricted
infinite-configuration sense (`IsInfiniteUniversallyOptimal 1 (latticeConfig intLattice)`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.intLattice`, `Papers.arxiv_2307_15822.dual_intLattice`,
  `Papers.arxiv_2307_15822.covolume_intLattice`, `Papers.arxiv_2307_15822.fundDomZ`,
  `Papers.arxiv_2307_15822.exists_fundDomZ_sym_add`,
  `Papers.arxiv_2307_15822.image_cosTransform_fundDomZ`: the 1D integer lattice `ℤ ⊆ ℝ¹`, its
  self-duality, unit covolume, and reflection-translation fundamental domain `[0, 1 / 2]`.
* `Papers.arxiv_2307_15822.zEvenConfig`, `Papers.arxiv_2307_15822.isCosetReps_zEvenConfig`,
  `Papers.arxiv_2307_15822.symPoly_intLattice`,
  `Papers.arxiv_2307_15822.mem_momentIndex_zEvenConfig_iff`,
  `Papers.arxiv_2307_15822.cosTransform_tau_intLattice`,
  `Papers.arxiv_2307_15822.gaussianPeriodicPotential_intLattice_invCosTransform`: structural
  identities for the `2m`-point equally spaced configuration in `ℝ¹`, its Chebyshev basis
  polynomials, moment index `ℤ \ 2mℤ`, Chebyshev cosine nodes, and Gaussian theta potential.
* `Papers.arxiv_2307_15822.isLatticeUniversallyOptimal_zEvenConfig`,
  `Papers.arxiv_2307_15822.isUniversallyOptimalLattice_intLattice`,
  `Papers.arxiv_2307_15822.isInfiniteUniversallyOptimal_intLattice`: universal optimality of
  `zEvenConfig m` (`m > 0`) and of `intLattice` in both the periodic and infinite-configuration
  senses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 2.6: `intLattice`, `zEvenConfig`, `isCosetReps_zEvenConfig`,
  `symPoly_intLattice`, `mem_momentIndex_zEvenConfig_iff`, `cosTransform_tau_intLattice`,
  `gaussianPeriodicPotential_intLattice_invCosTransform`,
  `isLatticeUniversallyOptimal_zEvenConfig`, `isUniversallyOptimalLattice_intLattice`,
  `isInfiniteUniversallyOptimal_intLattice`.

## Formalization Notes

None beyond the minor typographical notes already recorded in `ThetaFunction.lean` and
`ChebyshevPSD.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

noncomputable section

open MeasureTheory Module Polynomial Submodule
open scoped InnerProductSpace Pointwise Polynomial

/-! ### 1. The 1D Integer Lattice, Self-Duality, Covolume, and Fundamental Domain -/

section IntLattice

/-- The 1D integer lattice `ℤ ⊆ EuclideanSpace ℝ (Fin 1)`, defined as the unit rectangular
lattice `rectLattice (fun _ : Fin 1 ↦ 1)`. -/
def intLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) :=
  rectLattice (fun _ : Fin 1 ↦ 1)

/-- Definitional unfolding of `intLattice`. -/
theorem intLattice_def : intLattice = rectLattice (fun _ : Fin 1 ↦ 1) := rfl

/-- Coordinate characterization of membership in `intLattice`. -/
@[simp]
theorem mem_intLattice_iff (v : EuclideanSpace ℝ (Fin 1)) :
    v ∈ intLattice ↔ ∃ k : ℤ, v 0 = k := by
  rw [intLattice_def, mem_rectLattice_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k 0, by rw [hk 0, mul_one]⟩,
    fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ k, fun i ↦ by rw [Subsingleton.elim i 0, hk, mul_one]⟩⟩

/-- Discrete topology on `intLattice`. -/
instance instDiscreteTopologyIntLattice : DiscreteTopology intLattice :=
  instDiscreteTopologyRectLattice (fun _ : Fin 1 ↦ 1)

/-- `intLattice` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin 1)`. -/
instance instIsZLatticeIntLattice : IsZLattice ℝ intLattice :=
  isZLattice_rectLattice (fun _ : Fin 1 ↦ one_ne_zero)

/-- Self-duality of `intLattice`. -/
@[simp]
theorem dual_intLattice : ZLattice.dual intLattice = intLattice := by
  rw [intLattice_def, dual_rectLattice (fun _ ↦ one_ne_zero)]; simp only [inv_one]

/-- `intLattice` has unit covolume. -/
@[simp]
theorem covolume_intLattice : ZLattice.covolume intLattice volume = 1 := by
  have h := ZLattice.covolume_dual intLattice; rw [dual_intLattice] at h
  have hpos := ZLattice.covolume_pos intLattice volume
  have hmul : ZLattice.covolume intLattice volume * ZLattice.covolume intLattice volume = 1 := by
    nth_rw 2 [h]; exact mul_inv_cancel₀ hpos.ne'
  nlinarith

/-- Coordinate reflections `coordReflGroup 1` preserve `intLattice`. -/
theorem coordReflGroup_le_pointSymGroup_intLattice :
    coordReflGroup 1 ≤ pointSymGroup intLattice := by
  rw [intLattice_def]; exact coordReflGroup_le_pointSymGroup_rectLattice _

private lemma mem_dual_intLattice_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ ZLattice.dual intLattice ↔ ∃ k : ℤ, x 0 = k := by
  rw [dual_intLattice, mem_intLattice_iff]

private lemma mem_smul_dual_intLattice_iff (r : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ r • ZLattice.dual intLattice ↔ x ∈ r • intLattice := by
  rw [dual_intLattice]

private lemma single_intCast_mem_intLattice (k : ℤ) :
    EuclideanSpace.single (0 : Fin 1) (k : ℝ) ∈ intLattice := by
  rw [mem_intLattice_iff]; exact ⟨k, by simp⟩

private def equivIntDualIntLattice : ℤ ≃ ZLattice.dual intLattice where
  toFun k := ⟨EuclideanSpace.single 0 (k : ℝ), (mem_dual_intLattice_iff _).mpr ⟨k, by simp⟩⟩
  invFun v := round ((v : EuclideanSpace ℝ (Fin 1)) 0)
  left_inv k := by simp [round_intCast]
  right_inv v := by
    obtain ⟨k, hk⟩ := (mem_dual_intLattice_iff v.1).mp v.2
    ext i; rw [Subsingleton.elim i 0]
    change ((round (v.1 0) : ℤ) : ℝ) = v.1 0; rw [hk, round_intCast]

/-- Fundamental domain `[0, 1 / 2]` for `ℝ¹` modulo `pointSymGroup intLattice` and `intLattice`. -/
def fundDomZ : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc 0 (1 / 2)}

/-- Definitional unfolding of `fundDomZ`. -/
theorem fundDomZ_def :
    fundDomZ = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 (1 / 2)} := rfl

/-- Membership in `fundDomZ` reduces to `x 0 ∈ [0, 1 / 2]`. -/
@[simp]
theorem mem_fundDomZ_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ fundDomZ ↔ x 0 ∈ Set.Icc 0 (1 / 2) := Iff.rfl

/-- Every vector in `ℝ¹` is obtained from `fundDomZ` via `pointSymGroup intLattice` and a
translation in `intLattice`. -/
theorem exists_fundDomZ_sym_add (x : EuclideanSpace ℝ (Fin 1)) :
    ∃ y ∈ fundDomZ, ∃ σ ∈ pointSymGroup intLattice, ∃ v ∈ intLattice, x = σ y + v := by
  let k : ℤ := ⌊x 0⌋; let r : ℝ := Int.fract (x 0)
  have hr0 : 0 ≤ r := Int.fract_nonneg (x 0); have hr1 : r < 1 := Int.fract_lt_one (x 0)
  have hxk : r + (k : ℝ) = x 0 := Int.fract_add_floor (x 0)
  by_cases hhalf : r ≤ 1 / 2
  · refine ⟨EuclideanSpace.single 0 r, ?_, 1, (pointSymGroup intLattice).one_mem,
      EuclideanSpace.single 0 (k : ℝ), single_intCast_mem_intLattice k, ?_⟩
    · rw [mem_fundDomZ_iff]; simp only [PiLp.single_apply, ↓reduceIte]; exact ⟨hr0, hhalf⟩
    · ext i; rw [Subsingleton.elim i 0]; simp [hxk.symm]
  · push Not at hhalf
    refine ⟨EuclideanSpace.single 0 (1 - r), ?_, coordRefl 0,
      coordReflGroup_le_pointSymGroup_intLattice (coordRefl_mem_coordReflGroup 0),
      EuclideanSpace.single 0 ((k + 1 : ℤ) : ℝ), single_intCast_mem_intLattice (k + 1), ?_⟩
    · rw [mem_fundDomZ_iff]; simp only [PiLp.single_apply, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · ext i; rw [Subsingleton.elim i 0]; simp; linarith

/-- Under `cosTransform (fun _ ↦ 1)`, `fundDomZ` maps onto `{t | t 0 ∈ [-1, 1]}`. -/
theorem image_cosTransform_fundDomZ :
    cosTransform (fun _ : Fin 1 ↦ 1) '' fundDomZ = {t : Fin 1 → ℝ | t 0 ∈ Set.Icc (-1) 1} := by
  ext t; constructor
  · rintro ⟨y, -, rfl⟩; rw [Set.mem_ofPred_eq, cosTransform_def]; exact Real.cos_mem_Icc _
  · intro ht
    refine ⟨invCosTransform (fun _ ↦ 1) t, ?_, cosTransform_invCosTransform (fun _ ↦ one_ne_zero)
      fun i ↦ by rw [Subsingleton.elim i 0]; exact ht⟩
    rw [mem_fundDomZ_iff, invCosTransform_def]
    change 1 * Real.arccos (t 0) / (2 * Real.pi) ∈ Set.Icc 0 (1 / 2)
    have harc := Real.arccos_nonneg (t 0)
    refine ⟨by positivity, ?_⟩
    rw [one_mul, div_le_div_iff₀ (by positivity) two_pos]; linarith [Real.arccos_le_pi (t 0)]

end IntLattice

/-! ### 2. Equally Spaced `2m`-Point Configuration, Chebyshev Polynomials, and Moments -/

section ZEvenConfig

/-- The `2m`-point equally spaced configuration `j ↦ j / (2m)` in `EuclideanSpace ℝ (Fin 1)`. -/
def zEvenConfig (m : ℕ) (j : Fin (2 * m)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((j.1 : ℝ) / (2 * m : ℝ))

/-- Unapplied definitional unfolding of `zEvenConfig`. -/
theorem zEvenConfig_def (m : ℕ) :
    zEvenConfig m = fun j : Fin (2 * m) ↦ EuclideanSpace.single 0 ((j.1 : ℝ) / (2 * m : ℝ)) := rfl

/-- Evaluation of `zEvenConfig m` at `j : Fin (2 * m)`. -/
@[simp]
theorem zEvenConfig_apply (m : ℕ) (j : Fin (2 * m)) :
    zEvenConfig m j = EuclideanSpace.single 0 ((j.1 : ℝ) / (2 * m : ℝ)) := rfl

/-- For `m > 0`, `zEvenConfig m` is a complete system of coset representatives for
`((2 * m)⁻¹ • intLattice) ⧸ intLattice`. -/
theorem isCosetReps_zEvenConfig {m : ℕ} (hm : 0 < m) :
    IsCosetReps intLattice (((2 * m : ℕ) : ℝ)⁻¹ • intLattice) (zEvenConfig m) := by
  have hm2_pos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
  rw [isCosetReps_iff]; refine ⟨fun j ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨EuclideanSpace.single 0 ((j.1 : ℤ) : ℝ), single_intCast_mem_intLattice j.1, ?_⟩
    ext i; rw [Subsingleton.elim i 0]; simp [div_eq_inv_mul]
  · obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨k, hk⟩ := (mem_intLattice_iff w).mp hw
    let N : ℤ := (2 * m : ℕ); have hN : 0 < N := Int.natCast_pos.mpr (by omega)
    let r : ℤ := k % N
    have hr0 : 0 ≤ r := Int.emod_nonneg k hN.ne'; have hrN : r < N := Int.emod_lt_of_pos k hN
    let j₀ : Fin (2 * m) := ⟨r.toNat, by omega⟩
    have hj₀_val : (j₀.1 : ℤ) = r := Int.toNat_of_nonneg hr0
    have hmem₀ : ((2 * m : ℕ) : ℝ)⁻¹ • w - zEvenConfig m j₀ ∈ intLattice := by
      rw [mem_intLattice_iff]; refine ⟨k / N, ?_⟩
      have hdiv : (k : ℝ) - (j₀.1 : ℝ) = ((2 * m : ℕ) : ℝ) * ((k / N : ℤ) : ℝ) := by
        exact_mod_cast (show k - (j₀.1 : ℤ) = N * (k / N) by
          rw [hj₀_val]; linarith [Int.mul_ediv_add_emod k N])
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hk, zEvenConfig_apply,
        PiLp.single_apply, ↓reduceIte]
      have h2m : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
      rw [h2m, inv_mul_eq_div, ← sub_div, hdiv, mul_div_cancel_left₀ _ hm2_pos.ne']
    refine ⟨j₀, hmem₀, fun j hj ↦ Fin.ext ?_⟩
    have hdiff : zEvenConfig m j₀ - zEvenConfig m j ∈ intLattice := by
      simpa only [sub_sub_sub_cancel_left] using sub_mem hj hmem₀
    obtain ⟨q, hq⟩ := (mem_intLattice_iff _).mp hdiff
    simp only [PiLp.sub_apply, zEvenConfig_apply, PiLp.single_apply, ↓reduceIte] at hq
    have h2m : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
    rw [h2m, ← sub_div, div_eq_iff hm2_pos.ne'] at hq
    have hz : (j₀.1 : ℤ) - (j.1 : ℤ) = q * (2 * m : ℤ) := by exact_mod_cast hq
    have h0 : (0 : ℤ) ≤ j₀.1 := Int.natCast_nonneg _
    have h1 : (j₀.1 : ℤ) < 2 * m := by exact_mod_cast j₀.2
    have h2 : (0 : ℤ) ≤ j.1 := Int.natCast_nonneg _
    have h3 : (j.1 : ℤ) < 2 * m := by exact_mod_cast j.2
    have hq0 : q = 0 := by nlinarith
    rw [hq0, zero_mul, sub_eq_zero] at hz
    exact_mod_cast hz.symm

/-- Evaluation of `symPoly intLattice` at any `t : Fin 1 → ℝ` equals the univariate Chebyshev
polynomial `T ℝ |k|` evaluated at `t 0`. -/
theorem symPoly_intLattice (v : ZLattice.dual intLattice) {k : ℤ}
    (hk : (v : EuclideanSpace ℝ (Fin 1)) 0 = k) (t : Fin 1 → ℝ) :
    MvPolynomial.eval t (symPoly intLattice (fun _ ↦ zero_lt_one) intLattice_def.ge v) =
      (Polynomial.Chebyshev.T ℝ k.natAbs).eval (t 0) := by
  let P := symPoly intLattice (fun _ ↦ zero_lt_one) intLattice_def.ge v
  have hIcc : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      MvPolynomial.eval (fun _ : Fin 1 ↦ s) P = (Polynomial.Chebyshev.T ℝ k.natAbs).eval s := by
    intro s hs
    let x := invCosTransform (fun _ : Fin 1 ↦ 1) (fun _ ↦ s)
    have hcos : cosTransform (fun _ : Fin 1 ↦ 1) x = fun _ ↦ s :=
      cosTransform_invCosTransform (fun _ ↦ one_ne_zero) (fun _ ↦ hs)
    have hev := eval_symPoly intLattice coordReflGroup_le_pointSymGroup_intLattice
      (fun _ ↦ zero_lt_one) intLattice_def.ge v x
    rw [hcos, symBasis_subgroup_avg coordReflGroup_le_pointSymGroup_intLattice] at hev
    have hterm : ∀ σ : pointSymGroup intLattice,
        symBasis (coordReflGroup 1) (σ.1 v.1) x =
          (((Polynomial.Chebyshev.T ℝ k.natAbs).eval s : ℝ) : ℂ) := fun σ ↦ by
      obtain ⟨m, hm⟩ := (mem_dual_intLattice_iff (σ.1 v.1)).mp
        ((pointSymGroup_le_pointSymGroup_dual intLattice σ.2 v.1).mpr v.2)
      have hnorm : |(m : ℝ)| = |(k : ℝ)| := by
        simpa only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs, hm, hk] using σ.1.norm_map v.1
      have hnat : m.natAbs = k.natAbs := by
        have habs : |m| = |k| := by exact_mod_cast hnorm
        rcases abs_eq_abs.mp habs with heq | heq <;> simp [heq]
      have hx0 : Real.cos (2 * Real.pi * x 0 / 1) = s := by
        simpa only [cosTransform_def] using congrFun hcos 0
      rw [symBasis_coordReflGroup_eq_prod_chebyshev (fun _ ↦ 1) (fun _ ↦ m)
        (fun i ↦ by rw [Subsingleton.elim i 0]; simp [hm]) x, Fin.prod_univ_one, hnat, hx0]
    simp_rw [hterm] at hev
    have hcard : (Fintype.card (pointSymGroup intLattice) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard] at hev
    exact Complex.ofReal_injective hev
  let q : Polynomial ℝ := MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)) P
  have hq_eval : ∀ s : ℝ, q.eval s = MvPolynomial.eval (fun _ : Fin 1 ↦ s) P := fun s ↦ by
    change Polynomial.aeval s (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) P) =
      MvPolynomial.aeval (fun _ : Fin 1 ↦ s) P
    exact AlgHom.congr_fun (by ext i; simp : (Polynomial.aeval s).comp
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ))) =
      MvPolynomial.aeval (fun _ : Fin 1 ↦ s)) P
  let diff : Polynomial ℝ := q - Polynomial.Chebyshev.T ℝ k.natAbs
  let K : ℕ := diff.natDegree + 1
  have hdiff0 : diff = 0 := by
    let r : Fin K → ℝ := fun i ↦ (i.1 : ℝ) / (K : ℝ)
    have hr_inj : Function.Injective r := fun i j hij ↦ Fin.ext <| by
      exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).mp hij
    have hr_zero : ∀ i : Fin K, diff.eval (r i) = 0 := fun i ↦ by
      have hmem : r i ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨le_trans (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
          div_le_one_of_le₀ (Nat.cast_le.mpr i.2.le) (Nat.cast_nonneg K)⟩
      simp [diff, hq_eval, hIcc (r i) hmem]
    exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero diff hr_inj hr_zero (by simp [K])
  rw [show t = fun _ : Fin 1 ↦ t 0 from funext fun i ↦ by rw [Subsingleton.elim i 0],
    ← hq_eval (t 0), sub_eq_zero.mp hdiff0]

/-- For `m > 0`, a dual vector `v ∈ ZLattice.dual intLattice` with coordinate `k : ℤ` lies in
`momentIndex intLattice (zEvenConfig m)` iff `2 * m` does not divide `k`. -/
theorem mem_momentIndex_zEvenConfig_iff {m : ℕ} (hm : 0 < m)
    (v : ZLattice.dual intLattice) {k : ℤ}
    (hk : (v : EuclideanSpace ℝ (Fin 1)) 0 = k) :
    v ∈ momentIndex intLattice (zEvenConfig m) ↔ ¬ ((2 * m : ℤ) ∣ k) := by
  rw [momentIndex_smul_inv le_rfl (by omega) (by omega) (isCosetReps_zEvenConfig hm),
    Set.mem_ofPred_eq, mem_smul_dual_intLattice_iff]
  refine not_congr ⟨fun hv ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · obtain ⟨w, hw, hw_eq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    obtain ⟨q, hq⟩ := (mem_intLattice_iff w).mp hw
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hw_eq
    simp only [PiLp.smul_apply, smul_eq_mul, hq, hk] at h0
    exact ⟨q, by exact_mod_cast h0.symm⟩
  · rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨EuclideanSpace.single 0 (q : ℝ), single_intCast_mem_intLattice q, ?_⟩
    ext i; rw [Subsingleton.elim i 0]; simp [hk, hq]

/-- Cosine-node identification `\tilde{\tau}_m = \{t_{l, m} \mid 0 \le l \le m\}` for
`((2 * m)⁻¹ • intLattice) ∩ fundDomZ` when `m > 0`. -/
theorem cosTransform_tau_intLattice {m : ℕ} (hm : 0 < m) :
    cosTransform (fun _ : Fin 1 ↦ 1) ''
      (((((2 * m : ℕ) : ℝ)⁻¹ • intLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) :
        Set (EuclideanSpace ℝ (Fin 1))) ∩ fundDomZ) =
      {t : Fin 1 → ℝ | ∃ l ≤ m, t 0 = chebyshevNode m l} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  ext t; constructor
  · rintro ⟨y, ⟨hy_lat, hy_fd⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy_lat
    obtain ⟨j, hj⟩ := (mem_intLattice_iff w).mp hw
    rw [mem_fundDomZ_iff] at hy_fd; simp only [PiLp.smul_apply, smul_eq_mul, hj] at hy_fd
    have hj0 : 0 ≤ j := by
      have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := by positivity
      exact_mod_cast (by nlinarith [hy_fd.1, inv_pos.mpr h2m_pos] : (0 : ℝ) ≤ j)
    have hjm : j ≤ m := by
      have h1 := mul_le_mul_of_nonneg_left hy_fd.2 (by positivity : (0 : ℝ) ≤ (2 * m : ℕ))
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h1
      exact_mod_cast (by push_cast at h1; linarith : (j : ℝ) ≤ m)
    let n : ℕ := j.toNat; have hn_le : n ≤ m := by omega
    refine ⟨m - n, Nat.sub_le m n, ?_⟩
    rw [cosTransform_def, chebyshevNode_def]; simp only [PiLp.smul_apply, smul_eq_mul, hj]
    have hnj : (n : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
    rw [Nat.cast_sub hn_le, sub_sub_cancel, hnj]; congr 1; push_cast; field_simp [hm_pos.ne']
  · rintro ⟨l, hl, htl⟩
    let j : ℕ := m - l
    refine ⟨((2 * m : ℕ) : ℝ)⁻¹ • EuclideanSpace.single 0 ((j : ℤ) : ℝ), ⟨?_, ?_⟩, ?_⟩
    · exact Submodule.smul_mem_pointwise_smul _ _ _ (single_intCast_mem_intLattice j)
    · rw [mem_fundDomZ_iff]; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte]
      have hj_le : (j : ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le m l)
      refine ⟨by positivity, ?_⟩
      rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 * m : ℕ))]; push_cast; linarith
    · ext i; rw [Subsingleton.elim i 0, htl, cosTransform_def, chebyshevNode_def]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte]
      rw [Int.cast_natCast, (Nat.cast_sub hl : (j : ℝ) = (m : ℝ) - (l : ℝ))]
      congr 1; push_cast; field_simp [hm_pos.ne']

/-- Punctured cosine-node set `\tilde{\tau}_m \setminus \{1\} = \{t_{l, m} \mid l < m\}` for
`m > 0`. -/
theorem cosTransform_tau_intLattice_sdiff_one {m : ℕ} (hm : 0 < m) :
    (cosTransform (fun _ : Fin 1 ↦ 1) ''
      (((((2 * m : ℕ) : ℝ)⁻¹ • intLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) :
        Set (EuclideanSpace ℝ (Fin 1))) ∩ fundDomZ)) \ {fun _ ↦ 1} =
      {t : Fin 1 → ℝ | ∃ l < m, t 0 = chebyshevNode m l} := by
  rw [cosTransform_tau_intLattice hm]
  ext t; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨l, hl, htl⟩, hne⟩ ↦ ?_, fun ⟨l, hlt, htl⟩ ↦ ⟨⟨l, hlt.le, htl⟩, fun heq ↦ ?_⟩⟩
  · rcases lt_or_eq_of_le hl with hlt | rfl
    · exact ⟨l, hlt, htl⟩
    · exact (hne (funext fun i ↦ by rw [Subsingleton.elim i 0, htl, chebyshevNode_self])).elim
  · have hlt1 : chebyshevNode m l < 1 :=
      chebyshevNode_self m ▸ chebyshevNode_strictMono hm hlt.le (le_refl m) hlt
    linarith [congrFun heq 0]

/-- On `[-1, 1]`, the Gaussian `intLattice`-periodic potential in cosine coordinates equals
`√(π / a) * thetaTilde (π / a) (t 0)` for `a > 0`. -/
theorem gaussianPeriodicPotential_intLattice_invCosTransform {a : ℝ} (ha : 0 < a)
    {t : Fin 1 → ℝ} (ht : t 0 ∈ Set.Icc (-1) 1) :
    gaussianPeriodicPotential a intLattice (invCosTransform (fun _ : Fin 1 ↦ 1) t) =
      Real.sqrt (Real.pi / a) * thetaTilde (Real.pi / a) (t 0) := by
  rw [intLattice_def, gaussianPeriodicPotential_rectLattice ha (fun _ ↦ one_ne_zero),
    Fin.prod_univ_one]
  simp only [mul_one]
  rw [tsum_exp_neg_mul_sq_eq_jacobiTheta3 ha, invCosTransform_def]
  change Real.sqrt (Real.pi / a) *
      jacobiTheta3 (Real.pi / a) (1 * Real.arccos (t 0) / (2 * Real.pi)) = _
  rw [one_mul, ← thetaTilde_eq_jacobiTheta3_arccos (div_pos Real.pi_pos ha) ht]

end ZEvenConfig

/-! ### 3. Magic Chebyshev--Hermite Interpolant and Universal Optimality of `ℤ` -/

section MagicInterpolantAndZOpt

private lemma coeff_zero_of_chebyshevPSD_sum_of_natDegree_lt {N D : ℕ} {d : Fin (N + 1) → ℝ}
    (hd : ∀ k, 0 ≤ d k) {p : Polynomial ℝ}
    (hp : p = ∑ k : Fin (N + 1), Polynomial.C (d k) * Polynomial.Chebyshev.T ℝ k)
    (hdeg : p.natDegree < D) :
    ∀ k : Fin (N + 1), D ≤ k.1 → d k = 0 := by
  classical
  intro k₀ hk₀; by_contra hne
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun k ↦ d k ≠ 0
  have hk₀_mem : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hne⟩
  let m₀ : Fin (N + 1) := S.max' ⟨k₀, hk₀_mem⟩
  have hm₀_mem : m₀ ∈ S := Finset.max'_mem S ⟨k₀, hk₀_mem⟩
  have hm₀_pos : 0 < d m₀ := lt_of_le_of_ne (hd m₀) (Finset.mem_filter.mp hm₀_mem).2.symm
  have hm₀_ge : D ≤ m₀.1 := hk₀.trans (Fin.le_def.mp (Finset.le_max' S k₀ hk₀_mem))
  have hp_coeff0 : p.coeff m₀.1 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_le hm₀_ge)
  have hp_coeff_pos : 0 < p.coeff m₀.1 := by
    rw [hp, Polynomial.finsetSum_coeff, Finset.sum_eq_single m₀]
    · rw [Polynomial.coeff_C_mul]
      have hdeg_T : (Polynomial.Chebyshev.T ℝ (m₀.1 : ℤ)).natDegree = m₀.1 := by simp
      have hlc_pos : 0 < (Polynomial.Chebyshev.T ℝ (m₀.1 : ℤ)).leadingCoeff := by
        rw [Polynomial.Chebyshev.leadingCoeff_T]; positivity
      have hcoeff_T : (Polynomial.Chebyshev.T ℝ (m₀.1 : ℤ)).coeff m₀.1 =
          (Polynomial.Chebyshev.T ℝ (m₀.1 : ℤ)).leadingCoeff := by
        rw [← Polynomial.coeff_natDegree, hdeg_T]
      rw [hcoeff_T]; exact mul_pos hm₀_pos hlc_pos
    · intro k _ hkm; rw [Polynomial.coeff_C_mul]
      by_cases hdk : d k = 0
      · rw [hdk, zero_mul]
      · have hlt : k.1 < m₀.1 := lt_of_le_of_ne
          (Fin.le_def.mp (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdk⟩)))
          (Fin.val_ne_of_ne hkm)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hlt), mul_zero]
    · intro h; exact (h (Finset.mem_univ m₀)).elim
  linarith

private lemma chebyshev_sum_eq_finset_Icc_fourier (b : ℕ → ℝ) (K : ℕ) (y : ℝ) :
    (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ((if n = 0 then b 0 else b n.natAbs / 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * y))) =
      ∑ k ∈ Finset.range (K + 1),
        (b k : ℂ) * (((Polynomial.Chebyshev.T ℝ k).eval (Real.cos (2 * Real.pi * y)) : ℝ) : ℂ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ)
          (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hne1 : (-((K + 1 : ℕ) : ℤ)) ∉
        insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hne2 : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hne1, Finset.sum_insert hne2, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [← add_assoc, add_comm _ (∑ k ∈ Finset.range (K + 1), _)]
    congr 1
    have h1 : (-((K + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    have h2 : ((K + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    have hexp_neg :
        Complex.exp (2 * Real.pi * Complex.I * (((-((K + 1 : ℕ) : ℤ) : ℝ) : ℂ) * (y : ℂ))) +
          Complex.exp (2 * Real.pi * Complex.I * (((((K + 1 : ℕ) : ℤ) : ℝ) : ℂ) * (y : ℂ))) =
          2 * (Real.cos (2 * Real.pi * ((K + 1 : ℕ) : ℝ) * y) : ℂ) := by
      let θ : ℝ := 2 * Real.pi * ((K + 1 : ℕ) : ℝ) * y
      rw [show 2 * Real.pi * Complex.I * (((-((K + 1 : ℕ) : ℤ) : ℝ) : ℂ) * (y : ℂ)) =
          ((-θ : ℝ) : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
        show 2 * Real.pi * Complex.I * (((((K + 1 : ℕ) : ℤ) : ℝ) : ℂ) * (y : ℂ)) =
          (θ : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
      ring
    rw [← mul_add, Int.cast_neg, hexp_neg]
    have hT : (Polynomial.Chebyshev.T ℝ ((K + 1 : ℕ) : ℤ)).eval (Real.cos (2 * Real.pi * y)) =
        Real.cos (2 * Real.pi * ((K + 1 : ℕ) : ℝ) * y) := by
      rw [Polynomial.Chebyshev.T_real_cos]; congr 1; push_cast; ring
    rw [hT, Complex.ofReal_div, Complex.ofReal_ofNat]; ring

/-- **Universal optimality of equally spaced periodic configurations in `ℝ¹`**: for every `m > 0`,
`zEvenConfig m` (`2m` equally spaced points in `[0, 1)`) is `intLattice`-universally optimal. -/
theorem isLatticeUniversallyOptimal_zEvenConfig {m : ℕ} (hm : 0 < m) :
    IsLatticeUniversallyOptimal intLattice (zEvenConfig m) := by
  rw [isLatticeUniversallyOptimal_iff]; intro a ha
  let c_th : ℝ := Real.pi / a; have hc_th : 0 < c_th := div_pos Real.pi_pos ha
  let s : ℝ := Real.sqrt c_th; have hs_pos : 0 < s := Real.sqrt_pos.mpr hc_th
  have hf_cd : ContDiff ℝ ⊤ (thetaTilde c_th) := contDiff_thetaTilde hc_th
  have hf_am : ∀ n : ℕ, ∀ t ∈ Set.Icc (-1) 1, 0 ≤ iteratedDeriv n (thetaTilde c_th) t :=
    fun n _ ht ↦ (iteratedDeriv_thetaTilde_pos hc_th n ht).le
  let H : Polynomial ℝ := hermiteInterp (thetaTilde c_th) (chebyshevDoubledNodes m)
  let p : Polynomial ℝ := s • H
  have hp_psd : IsChebyshevPSD p := isChebyshevPSD_smul hs_pos.le
    (isChebyshevPSD_hermiteInterp_chebyshevDoubledNodes hm hf_cd hf_am)
  have hp_deg : p.natDegree < 2 * m :=
    lt_of_le_of_lt ((Polynomial.natDegree_smul_le s H).trans
      (natDegree_hermiteInterp_chebyshevDoubledNodes_le m (thetaTilde c_th))) (by omega)
  obtain ⟨N, d, hd_nn, hp_sum⟩ := (isChebyshevPSD_def p).mp hp_psd
  have hd_zero := coeff_zero_of_chebyshevPSD_sum_of_natDegree_lt hd_nn hp_sum hp_deg
  let b : ℕ → ℝ := fun k ↦ if hk : k ≤ N then d ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by dsimp [b]; split_ifs with hk; exacts [hd_nn _, le_rfl]
  have hb_vanish : ∀ k, 2 * m ≤ k → b k = 0 := fun k hk ↦ by
    dsimp [b]; split_ifs with hN
    · exact hd_zero ⟨k, Nat.lt_succ_of_le hN⟩ hk
    · rfl
  let K : ℕ := max N (2 * m)
  have hp_range : p = ∑ k ∈ Finset.range (K + 1),
      Polynomial.C (b k) * Polynomial.Chebyshev.T ℝ k := by
    have h1 : p = ∑ k ∈ Finset.range (N + 1),
        Polynomial.C (b k) * Polynomial.Chebyshev.T ℝ k := by
      rw [hp_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [b, Nat.le_of_lt_succ k.2]
    rw [h1]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) fun k _ hkn ↦
      by simp [b, show ¬ (k ≤ N) from fun h ↦ hkn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
  let cZ : ℤ → ℝ := fun n ↦ if n = 0 then b 0 else b n.natAbs / 2
  let c : ZLattice.dual intLattice → ℝ := fun v ↦ cZ (equivIntDualIntLattice.symm v)
  have hcZ_zero : ∀ n : ℤ, n ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) → cZ n = 0 := fun n hn ↦ by
    have hn0 : n ≠ 0 := fun h0 ↦ hn (by simp [h0])
    have hgt : 2 * m ≤ n.natAbs := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn; omega
    simp [cZ, hn0, hb_vanish n.natAbs hgt]
  have hc_nn : ∀ v : ZLattice.dual intLattice, v ≠ 0 → 0 ≤ c v := fun v _ ↦ by
    dsimp only [c, cZ]; split_ifs
    · exact hb_nn 0
    · exact div_nonneg (hb_nn _) zero_le_two
  have hc_sum : Summable fun v : ZLattice.dual intLattice ↦ |c v| :=
    equivIntDualIntLattice.summable_iff.mp <|
      summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) (K : ℤ)) fun n hn ↦ by
        simp [c, hcZ_zero n hn]
  have hv0_eq : ∀ w : ZLattice.dual intLattice,
      ((equivIntDualIntLattice.symm w : ℤ) : ℝ) = (w : EuclideanSpace ℝ (Fin 1)) 0 := fun w ↦ by
    simpa [equivIntDualIntLattice] using congrArg
      (fun u : ZLattice.dual intLattice ↦ (u : EuclideanSpace ℝ (Fin 1)) 0)
      (equivIntDualIntLattice.apply_symm_apply w)
  have hc_sym : ∀ (σ : pointSymGroup intLattice) (v : ZLattice.dual intLattice),
      c (σ • v) = c v := fun σ v ↦ by
    have hnorm : |((equivIntDualIntLattice.symm (σ • v) : ℤ) : ℝ)| =
        |((equivIntDualIntLattice.symm v : ℤ) : ℝ)| := by
      rw [hv0_eq, hv0_eq, coe_pointSym_smul_dual]
      simpa only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs] using σ.1.norm_map v.1
    have hnat : (equivIntDualIntLattice.symm (σ • v)).natAbs =
        (equivIntDualIntLattice.symm v).natAbs := by
      have habs : |equivIntDualIntLattice.symm (σ • v)| =
          |equivIntDualIntLattice.symm v| := by exact_mod_cast hnorm
      rcases abs_eq_abs.mp habs with heq | heq <;> simp [heq]
    have hz_iff : equivIntDualIntLattice.symm (σ • v) = 0 ↔
        equivIntDualIntLattice.symm v = 0 := by
      rw [← Int.natAbs_eq_zero, ← Int.natAbs_eq_zero, hnat]
    dsimp only [c, cZ]; rw [hnat]; by_cases hz : equivIntDualIntLattice.symm v = 0
    · simp [hz, hz_iff.mpr hz]
    · simp [hz, mt hz_iff.mp hz]
  let g_tilde : (Fin 1 → ℝ) → ℝ := fun t ↦ p.eval (t 0)
  have hg : ∀ x : EuclideanSpace ℝ (Fin 1),
      (g_tilde (cosTransform (fun _ ↦ 1) x) : ℂ) = ∑' v : ZLattice.dual intLattice,
        (c v : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ) := by
    intro x; rw [← equivIntDualIntLattice.tsum_eq]
    have hterm : ∀ n : ℤ,
        (c (equivIntDualIntLattice n) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ⟪((equivIntDualIntLattice n : ZLattice.dual intLattice) :
              EuclideanSpace ℝ (Fin 1)), x⟫_ℝ) =
        (cZ n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * x 0)) := fun n ↦ by
      have hin : ⟪((equivIntDualIntLattice n : ZLattice.dual intLattice) :
          EuclideanSpace ℝ (Fin 1)), x⟫_ℝ = (n : ℝ) * x 0 := by
        simp [equivIntDualIntLattice, EuclideanSpace.inner_single_left]
      simp [c, hin]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.Icc (-(K : ℤ)) (K : ℤ)) fun n hn ↦ by simp [hcZ_zero n hn]]
    dsimp only [cZ, g_tilde]
    rw [chebyshev_sum_eq_finset_Icc_fourier b K (x 0), hp_range, Polynomial.eval_finsetSum,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul, cosTransform_def]
    dsimp only; rw [div_one]
  have hle : ∀ t ∈ cosTransform (fun _ : Fin 1 ↦ 1) '' fundDomZ,
      g_tilde t ≤ gaussianPeriodicPotential a intLattice (invCosTransform (fun _ ↦ 1) t) := by
    rw [image_cosTransform_fundDomZ]; intro t ht
    rw [gaussianPeriodicPotential_intLattice_invCosTransform ha ht]
    dsimp only [g_tilde, p, c_th, s]; rw [Polynomial.eval_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (eval_hermiteInterp_chebyshevDoubledNodes_le hm hf_cd hf_am ht) hs_pos.le
  have hc_vanish : ∀ v : ZLattice.dual intLattice, v ≠ 0 →
      (v : EuclideanSpace ℝ (Fin 1)) ∈ ((2 * m : ℕ) : ℝ) • ZLattice.dual intLattice →
      c v = 0 := fun v hv0 hv_mem ↦ by
    rw [mem_smul_dual_intLattice_iff, Submodule.mem_smul_pointwise_iff_exists] at hv_mem
    obtain ⟨w, hw, hw_eq⟩ := hv_mem; obtain ⟨q, hq⟩ := (mem_intLattice_iff w).mp hw
    let n : ℤ := equivIntDualIntLattice.symm v
    have hn_eq : (n : ℝ) = ((2 * m : ℕ) : ℝ) * (q : ℝ) := by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hw_eq
      simp only [PiLp.smul_apply, smul_eq_mul, hq] at h0
      exact (hv0_eq v).trans h0.symm
    have hnq : n = ((2 * m : ℕ) : ℤ) * q := by exact_mod_cast hn_eq
    have hn0 : n ≠ 0 := fun h0 ↦ hv0 <| Subtype.ext <| by
      ext i; rw [Subsingleton.elim i 0, ← hv0_eq v]; change (n : ℝ) = _; simp [h0]
    have hq0 : q ≠ 0 := fun hq0 ↦ hn0 (by simp [hnq, hq0])
    have hge : 2 * m ≤ n.natAbs := by
      rw [hnq, Int.natAbs_mul, Int.natAbs_natCast]
      nlinarith [Int.natAbs_pos.mpr hq0]
    change cZ n = 0; simp [cZ, hn0, hb_vanish n.natAbs hge]
  have heq : ∀ t ∈ (cosTransform (fun _ : Fin 1 ↦ 1) ''
      (((((2 * m : ℕ) : ℝ)⁻¹ • intLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) :
        Set (EuclideanSpace ℝ (Fin 1))) ∩ fundDomZ)) \ {fun _ ↦ 1},
      g_tilde t = gaussianPeriodicPotential a intLattice (invCosTransform (fun _ ↦ 1) t) := by
    rw [cosTransform_tau_intLattice_sdiff_one hm]; rintro t ⟨l, hl, htl⟩
    rw [gaussianPeriodicPotential_intLattice_invCosTransform ha
      (htl ▸ chebyshevNode_mem_Icc m l)]
    dsimp only [g_tilde, p, H, c_th, s]
    rw [Polynomial.eval_smul, smul_eq_mul, htl,
      eval_hermiteInterp_chebyshevDoubledNodes_eq hm hf_cd hl]
  exact isOptimalConfig_of_magic_interpolant intLattice intLattice le_rfl
    coordReflGroup_le_pointSymGroup_intLattice le_rfl (by omega : 0 < 2 * m)
    (fun _ ↦ zero_lt_one) intLattice_def.ge
    (fun σ hσ v hv x ↦ gaussianPeriodicPotential_sym_add a intLattice hσ hv x)
    fundDomZ exists_fundDomZ_sym_add c hc_nn hc_sum hc_sym g_tilde hg hle
    (isCosetReps_zEvenConfig hm) hc_vanish heq

/-- Any two complete systems of coset representatives for `Λ ⧸ Φ` have equal `F`-energy and hence
equivalent `F`-optimality for any `Φ`-periodic potential `F`. -/
theorem isOptimalConfig_of_isCosetReps {d κ₁ κ₂ : ℕ}
    {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hper : ∀ v ∈ Φ, ∀ x, F (x + v) = F x)
    {ω₁ : Fin κ₁ → EuclideanSpace ℝ (Fin d)} (hω₁ : IsCosetReps Φ Λ ω₁)
    {ω₂ : Fin κ₂ → EuclideanSpace ℝ (Fin d)} (hω₂ : IsCosetReps Φ Λ ω₂)
    (hopt : IsOptimalConfig F ω₁) : IsOptimalConfig F ω₂ := by
  classical
  rw [isCosetReps_iff] at hω₁ hω₂
  let f : Fin κ₁ → Fin κ₂ := fun i ↦ (hω₂.2 (ω₁ i) (hω₁.1 i)).choose
  let g : Fin κ₂ → Fin κ₁ := fun j ↦ (hω₁.2 (ω₂ j) (hω₂.1 j)).choose
  have hf_spec : ∀ i, ω₁ i - ω₂ (f i) ∈ Φ := fun i ↦ (hω₂.2 (ω₁ i) (hω₁.1 i)).choose_spec.1
  have hg_spec : ∀ j, ω₂ j - ω₁ (g j) ∈ Φ := fun j ↦ (hω₁.2 (ω₂ j) (hω₂.1 j)).choose_spec.1
  let e : Fin κ₁ ≃ Fin κ₂ :=
    { toFun := f, invFun := g
      left_inv := fun i ↦ (hω₁.2 (ω₁ i) (hω₁.1 i)).unique
        (by simpa only [sub_add_sub_cancel] using add_mem (hf_spec i) (hg_spec (f i)))
        (by simp [zero_mem])
      right_inv := fun j ↦ (hω₂.2 (ω₂ j) (hω₂.1 j)).unique
        (by simpa only [sub_add_sub_cancel] using add_mem (hg_spec j) (hf_spec (g j)))
        (by simp [zero_mem]) }
  have he_spec : ∀ i, ω₁ i - ω₂ (e i) ∈ Φ := hf_spec
  have hκ : κ₁ = κ₂ := by simpa using Fintype.card_congr e
  subst hκ
  have hE : periodicEnergy F ω₁ = periodicEnergy F ω₂ := by
    rw [periodicEnergy_def, periodicEnergy_def]; simp_rw [sum_erase_eq_sum_ite]
    rw [← e.sum_comp (fun i ↦ ∑ j : Fin κ₁, if j = i then 0 else F (ω₂ i - ω₂ j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e.sum_comp (fun j ↦ if j = e i then 0 else F (ω₂ (e i) - ω₂ j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [e.injective.eq_iff]; split_ifs with hij
    · rfl
    · rw [show ω₁ i - ω₁ j = (ω₂ (e i) - ω₂ (e j)) +
          ((ω₁ i - ω₂ (e i)) - (ω₁ j - ω₂ (e j))) by abel,
        hper _ (sub_mem (he_spec i) (he_spec j))]
  rw [isOptimalConfig_iff] at hopt ⊢; intro ω'; rw [← hE]; exact hopt ω'

/-- **Periodic universal optimality of `ℤ`**: `intLattice` is a universally optimal lattice in
`ℝ¹` in the periodic coset-representative sense. -/
theorem isUniversallyOptimalLattice_intLattice :
    IsUniversallyOptimalLattice intLattice := by
  refine isUniversallyOptimalLattice_of_infinite_scalings le_rfl (le_rfl : intLattice ≤ intLattice)
    (Set.Infinite.mono ?_ ((Set.Ici_infinite 1).image (f := fun m : ℕ ↦ 2 * m)
      fun a _ b _ h ↦ by dsimp only at h; omega))
  rintro _ ⟨m, hm, rfl⟩
  have hm_pos : 0 < m := hm
  dsimp only
  refine ⟨by omega, fun κ ω hω ↦ (isLatticeUniversallyOptimal_iff intLattice ω).mpr fun a ha ↦ ?_⟩
  exact isOptimalConfig_of_isCosetReps
    (fun v hv x ↦ by
      simpa using gaussianPeriodicPotential_sym_add a intLattice
        (pointSymGroup intLattice).one_mem hv x)
    (isCosetReps_zEvenConfig hm_pos) hω
    ((isLatticeUniversallyOptimal_iff intLattice (zEvenConfig m)).mp
      (isLatticeUniversallyOptimal_zEvenConfig hm_pos) a ha)

/-- **Infinite-configuration universal optimality of `ℤ`**: `latticeConfig intLattice` is
universally optimal at density `1` among all locally finite infinite configurations in `ℝ¹`. -/
theorem isInfiniteUniversallyOptimal_intLattice :
    IsInfiniteUniversallyOptimal 1 (latticeConfig intLattice) := by
  simpa [covolume_intLattice] using
    (isUniversallyOptimalLattice_iff_isInfiniteUniversallyOptimal le_rfl intLattice).mp
      isUniversallyOptimalLattice_intLattice

end MagicInterpolantAndZOpt

end

end Papers.arxiv_2307_15822
