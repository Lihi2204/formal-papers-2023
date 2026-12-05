module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, "Elementary Proofs of
   Congruences for POND and PEND Partitions", arXiv:2308.09999,
   https://arxiv.org/abs/2308.09999. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2308_09999.Defs

open scoped PowerSeries.WithPiTopology

/-!
# Cube-Root-of-Unity Norms and 3-Dissection Inversion for $f_r$

Constructs the cubic cyclotomic ring $\mathbb{Z}[\omega] = \mathbb{Z}[X]/(X^2 + X + 1)$ via
`AdjoinRoot`, defines the cube-root-of-unity norm $F(q) F(\omega q) F(\omega^2 q)$ on formal power
series, proves the norm laws
$$f_r(q) f_r(\omega q) f_r(\omega^2 q) = \begin{cases} f_r(q)^3 & 3 \mid r, \\
f_{3r}(q)^4 / f_{9r}(q) & 3 \nmid r, \end{cases}$$
and packages the general 3-dissection cubic norm and inversion identities used to derive the
preliminary 3-dissections in `Dissections.lean`.

## Main declarations

* `Papers.arxiv_2308_09999.CubeRootRing`, `Papers.arxiv_2308_09999.cubeRootOmega`:
  $\mathbb{Z}[\omega] = \mathrm{AdjoinRoot}(X^2 + X + 1)$ and its primitive cube root $\omega$.
* `Papers.arxiv_2308_09999.cubeRootNorm`:
  the norm $F(X) F(\omega X) F(\omega^2 X)$ in $\mathbb{Z}[\omega]\llbracket X \rrbracket$.
* `Papers.arxiv_2308_09999.cubeRootNorm_fSeries_three_mul`,
  `Papers.arxiv_2308_09999.cubeRootNorm_fSeries_not_dvd`:
  the norm identities for $f_r$ according as $3 \mid r$ or $3 \nmid r$.
* `Papers.arxiv_2308_09999.dissect3_cube_norm_eq`,
  `Papers.arxiv_2308_09999.dissect3_inv_mul_eq`:
  exact 3-dissection norm and reciprocal formulas in $\mathbb{Z}\llbracket X \rrbracket$.

## Source correspondence

Internal helper infrastructure for the 3-dissection proofs of Section 2 (Lemmas 7–12,
`\label{f2_over_f1f4}` through `\label{f4_over_f1}`) in `main.tex` (`arXiv:2308.09999`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09999

open PowerSeries
open scoped Polynomial

/-! ### The Cubic Cyclotomic Ring $\mathbb{Z}[\omega]$ -/

section CubeRootAlgebra

/-- The defining polynomial $X^2 + X + 1 \in \mathbb{Z}[X]$ for $\mathbb{Z}[\omega]$. -/
noncomputable def cubeRootPoly : ℤ[X] :=
  Polynomial.X ^ 2 + Polynomial.X + 1

/-- The ring $\mathbb{Z}[\omega] = \mathbb{Z}[X]/(X^2 + X + 1)$. -/
abbrev CubeRootRing : Type :=
  AdjoinRoot cubeRootPoly

/-- The canonical ring homomorphism $\mathbb{Z} \to \mathbb{Z}[\omega]$. -/
noncomputable def cubeRootHom : ℤ →+* CubeRootRing :=
  AdjoinRoot.of cubeRootPoly

/-- The primitive cube root of unity $\omega \in \mathbb{Z}[\omega]$. -/
noncomputable def cubeRootOmega : CubeRootRing :=
  AdjoinRoot.root cubeRootPoly

lemma cubeRootOmega_sq_add_add_one :
    cubeRootOmega ^ 2 + cubeRootOmega + 1 = 0 := by
  have h : AdjoinRoot.mk cubeRootPoly (Polynomial.X ^ 2 + Polynomial.X + 1 : ℤ[X]) = 0 :=
    AdjoinRoot.mk_self
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact h

lemma cubeRootOmega_pow_three : cubeRootOmega ^ 3 = 1 := by
  calc cubeRootOmega ^ 3
      = (cubeRootOmega - 1) * (cubeRootOmega ^ 2 + cubeRootOmega + 1) + 1 := by ring
    _ = 1 := by rw [cubeRootOmega_sq_add_add_one, mul_zero, zero_add]

lemma cubeRootHom_injective : Function.Injective cubeRootHom := by
  intro x y hxy
  dsimp only [cubeRootHom] at hxy
  change AdjoinRoot.mk cubeRootPoly (Polynomial.C x) =
    AdjoinRoot.mk cubeRootPoly (Polynomial.C y) at hxy
  have hzero : AdjoinRoot.mk cubeRootPoly (Polynomial.C (x - y)) = 0 := by
    rw [Polynomial.C_sub, map_sub, sub_eq_zero]
    exact hxy
  rw [AdjoinRoot.mk_eq_zero] at hzero
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hdeg := Polynomial.natDegree_le_of_dvd hzero (Polynomial.C_ne_zero.mpr hsub)
  have h2 : 2 ≤ cubeRootPoly.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    dsimp only [cubeRootPoly]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  rw [Polynomial.natDegree_C] at hdeg
  omega

lemma map_cubeRootHom_injective :
    Function.Injective (PowerSeries.map cubeRootHom) := by
  intro f g hfg
  ext n
  exact cubeRootHom_injective (by
    have h := congrArg (coeff n) hfg
    simpa [coeff_map] using h)

private lemma one_sub_cubeRoot_triple (t : CubeRootRing⟦X⟧) :
    (1 - t) * (1 - C cubeRootOmega * t) * (1 - C (cubeRootOmega ^ 2) * t) = 1 - t ^ 3 := by
  have hcw_sum : C cubeRootOmega ^ 2 + C cubeRootOmega + 1 = 0 := by
    rw [← map_pow, ← map_one C, ← map_add, ← map_add, cubeRootOmega_sq_add_add_one, map_zero]
  rw [map_pow C cubeRootOmega 2]
  linear_combination (-t + C cubeRootOmega * t ^ 2 - (C cubeRootOmega - 1) * t ^ 3) * hcw_sum

private lemma cubeRootOmega_pow_pair_of_not_dvd {m : ℕ} (hm : ¬ 3 ∣ m) :
    (cubeRootOmega ^ m = cubeRootOmega ∧ cubeRootOmega ^ (2 * m) = cubeRootOmega ^ 2) ∨
      (cubeRootOmega ^ m = cubeRootOmega ^ 2 ∧ cubeRootOmega ^ (2 * m) = cubeRootOmega) := by
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have h3k : ∀ k : ℕ, cubeRootOmega ^ (3 * k) = 1 := fun k ↦ by
    rw [pow_mul, cubeRootOmega_pow_three, one_pow]
  rcases hmod with h1 | h2
  · left
    have hm_eq : m = 3 * (m / 3) + 1 := by omega
    constructor
    · rw [hm_eq, pow_add, pow_one, h3k, one_mul]
    · rw [show 2 * m = 3 * (2 * (m / 3)) + 2 by omega, pow_add, h3k, one_mul]
  · right
    have hm_eq : m = 3 * (m / 3) + 2 := by omega
    constructor
    · rw [hm_eq, pow_add, h3k, one_mul]
    · rw [show 2 * m = 3 * (2 * (m / 3) + 1) + 1 by omega, pow_add, pow_one, h3k, one_mul]

end CubeRootAlgebra

/-! ### The Cube-Root Norm on $\mathbb{Z}\llbracket X \rrbracket$ -/

section CubeRootNormDefs

/-- Cube-root-of-unity norm $f(X) f(\omega X) f(\omega^2 X)$ in
$\mathbb{Z}[\omega]\llbracket X \rrbracket$. -/
noncomputable def cubeRootNorm (f : ℤ⟦X⟧) : CubeRootRing⟦X⟧ :=
  PowerSeries.map cubeRootHom f *
    rescale cubeRootOmega (PowerSeries.map cubeRootHom f) *
    rescale (cubeRootOmega ^ 2) (PowerSeries.map cubeRootHom f)

private lemma cubeRootNorm_def (f : ℤ⟦X⟧) :
    cubeRootNorm f =
      PowerSeries.map cubeRootHom f *
        rescale cubeRootOmega (PowerSeries.map cubeRootHom f) *
        rescale (cubeRootOmega ^ 2) (PowerSeries.map cubeRootHom f) :=
  rfl

@[simp]
lemma cubeRootNorm_one : cubeRootNorm 1 = 1 := by
  simp [cubeRootNorm]

@[simp]
lemma cubeRootNorm_mul (f g : ℤ⟦X⟧) :
    cubeRootNorm (f * g) = cubeRootNorm f * cubeRootNorm g := by
  simp only [cubeRootNorm, map_mul]
  ring

@[simp]
lemma cubeRootNorm_pow (f : ℤ⟦X⟧) (k : ℕ) :
    cubeRootNorm (f ^ k) = cubeRootNorm f ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ f k, cubeRootNorm_mul, ih, pow_succ (cubeRootNorm f) k]

lemma rescale_cubeRootOmega_expand_three (g : CubeRootRing⟦X⟧) :
    rescale cubeRootOmega (expand 3 (NeZero.ne 3) g) = expand 3 (NeZero.ne 3) g := by
  rw [← expand_rescale CubeRootRing (NeZero.ne 3) cubeRootOmega g,
    cubeRootOmega_pow_three, rescale_one, RingHom.id_apply]

lemma rescale_cubeRootOmega_sq_expand_three (g : CubeRootRing⟦X⟧) :
    rescale (cubeRootOmega ^ 2) (expand 3 (NeZero.ne 3) g) = expand 3 (NeZero.ne 3) g := by
  have hpow : (cubeRootOmega ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul, cubeRootOmega_pow_three, one_pow]
  rw [← expand_rescale CubeRootRing (NeZero.ne 3) (cubeRootOmega ^ 2) g, hpow, rescale_one,
    RingHom.id_apply]

lemma cubeRootNorm_expand_three (g : ℤ⟦X⟧) :
    cubeRootNorm (expand 3 (NeZero.ne 3) g) =
      PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) g) ^ 3 := by
  have hmap : PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) g) =
      expand 3 (NeZero.ne 3) (PowerSeries.map cubeRootHom g) := by
    ext n
    by_cases hn : 3 ∣ n
    · obtain ⟨k, rfl⟩ := hn
      rw [coeff_map, coeff_expand_mul 3 (NeZero.ne 3), coeff_expand_mul 3 (NeZero.ne 3),
        coeff_map]
    · rw [coeff_map, coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hn,
        coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hn, map_zero]
  rw [cubeRootNorm_def, hmap, rescale_cubeRootOmega_expand_three,
    rescale_cubeRootOmega_sq_expand_three]
  ring

private lemma rescale_one_sub_X_pow {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    rescale a (1 - (X : R⟦X⟧) ^ k) = 1 - C (a ^ k) * (X : R⟦X⟧) ^ k := by
  rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow]

private noncomputable def cubeRootFactor (k : ℕ) : CubeRootRing⟦X⟧ :=
  (1 - (X : CubeRootRing⟦X⟧) ^ k) *
    (1 - C (cubeRootOmega ^ k) * (X : CubeRootRing⟦X⟧) ^ k) *
    (1 - C (cubeRootOmega ^ (2 * k)) * (X : CubeRootRing⟦X⟧) ^ k)

private lemma cubeRootFactor_not_dvd {k : ℕ} (hk : ¬ 3 ∣ k) :
    cubeRootFactor k = 1 - (X : CubeRootRing⟦X⟧) ^ (3 * k) := by
  dsimp only [cubeRootFactor]
  have hmul : k * 3 = 3 * k := mul_comm k 3
  rcases cubeRootOmega_pow_pair_of_not_dvd hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, one_sub_cubeRoot_triple, ← pow_mul, hmul]
  · rw [h1, h2]
    calc (1 - (X : CubeRootRing⟦X⟧) ^ k) *
          (1 - C (cubeRootOmega ^ 2) * (X : CubeRootRing⟦X⟧) ^ k) *
          (1 - C cubeRootOmega * (X : CubeRootRing⟦X⟧) ^ k)
        = (1 - (X : CubeRootRing⟦X⟧) ^ k) *
            (1 - C cubeRootOmega * (X : CubeRootRing⟦X⟧) ^ k) *
            (1 - C (cubeRootOmega ^ 2) * (X : CubeRootRing⟦X⟧) ^ k) := by ring
      _ = 1 - ((X : CubeRootRing⟦X⟧) ^ k) ^ 3 := one_sub_cubeRoot_triple _
      _ = 1 - (X : CubeRootRing⟦X⟧) ^ (3 * k) := by rw [← pow_mul, hmul]

private lemma cubeRootFactor_three_mul (k : ℕ) :
    cubeRootFactor (3 * k) = (1 - (X : CubeRootRing⟦X⟧) ^ (3 * k)) ^ 3 := by
  dsimp only [cubeRootFactor]
  have h1 : cubeRootOmega ^ (3 * k) = 1 := by
    rw [pow_mul, cubeRootOmega_pow_three, one_pow]
  have h2 : cubeRootOmega ^ (2 * (3 * k)) = 1 := by
    rw [show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul, cubeRootOmega_pow_three, one_pow]
  rw [h1, h2, map_one, one_mul]
  ring

private lemma dvd_cubeRootFactor_sub_one {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (X : CubeRootRing⟦X⟧) ^ (d + 1) ∣ cubeRootFactor (r * (i + 1)) - 1 := by
  refine ⟨d + 1, fun i hi ↦ ?_⟩
  have hpow : (X : CubeRootRing⟦X⟧) ^ (d + 1) ∣
      (X : CubeRootRing⟦X⟧) ^ (r * (i + 1)) :=
    pow_dvd_pow _ (by nlinarith)
  dsimp only [cubeRootFactor]
  set t := (X : CubeRootRing⟦X⟧) ^ (r * (i + 1))
  set u := C (cubeRootOmega ^ (r * (i + 1)))
  set v := C (cubeRootOmega ^ (2 * (r * (i + 1))))
  have hfact : (1 - t) * (1 - u * t) * (1 - v * t) - 1 =
      t * (-(1 + u + v) + (u + v + u * v) * t - u * v * t ^ 2) := by ring
  rw [hfact]
  exact dvd_mul_of_dvd_left hpow _

private lemma dvd_one_sub_C_X_pow_lin (c : ℕ → CubeRootRing) (a b : ℕ) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (d : ℕ) :
    ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (X : CubeRootRing⟦X⟧) ^ (d + 1) ∣
        (1 - C (c i) * (X : CubeRootRing⟦X⟧) ^ (a * i + b)) - 1 :=
  ⟨d + 1, fun i hi ↦ by
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : CubeRootRing⟦X⟧) (by nlinarith)) _)⟩

private instance instTopologicalSpaceCubeRootRing : TopologicalSpace CubeRootRing := ⊥

private instance instDiscreteTopologyCubeRootRing : DiscreteTopology CubeRootRing := ⟨rfl⟩

private lemma fSeries_cubeRoot_mul_eq (r : ℕ) (hr : r ≠ 0) :
    cubeRootNorm (fSeries ℤ r hr) = ∏' n : ℕ, cubeRootFactor (r * (n + 1)) := by
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
  have hm0 : Multipliable fun n : ℕ ↦ (1 - (X : CubeRootRing⟦X⟧) ^ (r * (n + 1))) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ by
      rw [sub_sub_cancel_left]
      have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      exact dvd_neg.mpr (pow_dvd_pow (X : CubeRootRing⟦X⟧) (by nlinarith))).multipliable
  have hf : PowerSeries.map cubeRootHom (fSeries ℤ r hr) =
      ∏' n : ℕ, (1 - (X : CubeRootRing⟦X⟧) ^ (r * (n + 1))) := by
    rw [map_fSeries, fSeries_eq_tprod CubeRootRing r hr]
  have hω1 : rescale cubeRootOmega (PowerSeries.map cubeRootHom (fSeries ℤ r hr)) =
      ∏' n : ℕ,
        (1 - C (cubeRootOmega ^ (r * (n + 1))) * (X : CubeRootRing⟦X⟧) ^ (r * (n + 1))) := by
    rw [hf, rescale_tprod hm0]
    congr 1; funext n; exact rescale_one_sub_X_pow cubeRootOmega (r * (n + 1))
  have hω2 : rescale (cubeRootOmega ^ 2) (PowerSeries.map cubeRootHom (fSeries ℤ r hr)) =
      ∏' n : ℕ,
        (1 - C (cubeRootOmega ^ (2 * (r * (n + 1)))) * (X : CubeRootRing⟦X⟧) ^ (r * (n + 1))) := by
    rw [hf, rescale_tprod hm0]
    congr 1; funext n
    rw [rescale_one_sub_X_pow (cubeRootOmega ^ 2) (r * (n + 1)), ← pow_mul]
  rw [cubeRootNorm_def, hω1, hω2, hf]
  have hd1 := dvd_one_sub_C_X_pow_lin (fun n ↦ cubeRootOmega ^ (r * (n + 1))) r r hr1 hr1
  have hd2 := dvd_one_sub_C_X_pow_lin (fun n ↦ cubeRootOmega ^ (2 * (r * (n + 1)))) r r hr1 hr1
  have hd01 : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (X : CubeRootRing⟦X⟧) ^ (d + 1) ∣
        ((1 - (X : CubeRootRing⟦X⟧) ^ (r * (i + 1))) *
          (1 - C (cubeRootOmega ^ (r * (i + 1))) * (X : CubeRootRing⟦X⟧) ^ (r * (i + 1)))) - 1 := by
    refine fun d ↦ ⟨d + 1, fun i hi ↦ ?_⟩
    have hpow : (X : CubeRootRing⟦X⟧) ^ (d + 1) ∣ (X : CubeRootRing⟦X⟧) ^ (r * (i + 1)) :=
      pow_dvd_pow _ (by nlinarith)
    have hmul_sub : ((1 - (X : CubeRootRing⟦X⟧) ^ (r * (i + 1))) *
          (1 - C (cubeRootOmega ^ (r * (i + 1))) * (X : CubeRootRing⟦X⟧) ^ (r * (i + 1)))) - 1 =
        (X : CubeRootRing⟦X⟧) ^ (r * (i + 1)) *
          (-1 - C (cubeRootOmega ^ (r * (i + 1))) +
            C (cubeRootOmega ^ (r * (i + 1))) * (X : CubeRootRing⟦X⟧) ^ (r * (i + 1))) := by ring
    rw [hmul_sub]
    exact dvd_mul_of_dvd_left hpow _
  rw [tprod_mul_tprod
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow (X : CubeRootRing⟦X⟧) (by nlinarith))⟩)
      (fun d ↦ by simpa only [mul_add, mul_one] using hd1 d),
    tprod_mul_tprod hd01 (fun d ↦ by simpa only [mul_add, mul_one] using hd2 d)]
  rfl

/-- When $3 \mid r$, `cubeRootNorm (fSeries ℤ r hr) = (map cubeRootHom (fSeries ℤ r hr)) ^ 3`. -/
theorem cubeRootNorm_fSeries_three_mul {k : ℕ} (hk : k ≠ 0) :
    cubeRootNorm (fSeries ℤ (3 * k) (mul_ne_zero (by decide) hk)) =
      PowerSeries.map cubeRootHom (fSeries ℤ (3 * k) (mul_ne_zero (by decide) hk)) ^ 3 := by
  rw [← expand_fSeries ℤ (by decide) hk]
  exact cubeRootNorm_expand_three (fSeries ℤ k hk)

/-- When $3 \nmid r$,
`cubeRootNorm (fSeries ℤ r hr) * map cubeRootHom f_{9r} = map cubeRootHom f_{3r}^4`. -/
theorem cubeRootNorm_fSeries_not_dvd {r : ℕ} (hr : r ≠ 0) (hr3 : ¬ 3 ∣ r) :
    cubeRootNorm (fSeries ℤ r hr) *
        PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) =
      PowerSeries.map cubeRootHom (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) ^ 4 := by
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
  have hg := tprod_eq_prod_range_tprod_mul_add (R := CubeRootRing) (NeZero.ne 3)
    (g := fun n : ℕ ↦ cubeRootFactor (r * (n + 1))) (dvd_cubeRootFactor_sub_one hr1)
  rw [← fSeries_cubeRoot_mul_eq r hr] at hg
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hg
  have hnot_dvd_01 : ∀ (j : ℕ), j = 0 ∨ j = 1 → ∀ n : ℕ, ¬ 3 ∣ r * (3 * n + j + 1) := by
    intro j hj n hd
    rcases Nat.prime_three.dvd_mul.mp hd with hdr | hdn
    · exact hr3 hdr
    · omega
  have hterm_0 :
      (∏' n : ℕ, cubeRootFactor (r * (3 * n + 0 + 1))) =
      ∏' n : ℕ, (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (3 * n + 0 + 1))) := by
    congr 1; funext n
    rw [cubeRootFactor_not_dvd (hnot_dvd_01 0 (Or.inl rfl) n),
      show 3 * (r * (3 * n + 0 + 1)) = 3 * r * (3 * n + 0 + 1) by ring]
  have hterm_1 :
      (∏' n : ℕ, cubeRootFactor (r * (3 * n + 1 + 1))) =
      ∏' n : ℕ, (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (3 * n + 1 + 1))) := by
    congr 1; funext n
    rw [cubeRootFactor_not_dvd (hnot_dvd_01 1 (Or.inr rfl) n),
      show 3 * (r * (3 * n + 1 + 1)) = 3 * r * (3 * n + 1 + 1) by ring]
  have hterm_2 :
      (∏' n : ℕ, cubeRootFactor (r * (3 * n + 2 + 1))) =
      PowerSeries.map cubeRootHom (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) ^ 3 := by
    have hfac : ∀ n : ℕ, cubeRootFactor (r * (3 * n + 2 + 1)) =
        (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (n + 1))) ^ 3 := fun n ↦ by
      rw [show r * (3 * n + 2 + 1) = 3 * (r * (n + 1)) by ring, cubeRootFactor_three_mul,
        show 3 * (r * (n + 1)) = 3 * r * (n + 1) by ring]
    have hf3 : PowerSeries.map cubeRootHom (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) =
        ∏' n : ℕ, (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (n + 1))) := by
      rw [map_fSeries, fSeries_eq_tprod CubeRootRing (3 * r) (mul_ne_zero (by decide) hr)]
    have hsq : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
        (X : CubeRootRing⟦X⟧) ^ (d + 1) ∣
          (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (i + 1))) - 1 := fun d ↦
      ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow _ (by nlinarith))⟩
    have hsq2 : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
        (X : CubeRootRing⟦X⟧) ^ (d + 1) ∣
          (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (i + 1))) ^ 2 - 1 := fun d ↦ by
      refine ⟨d + 1, fun i hi ↦ ?_⟩
      have hsub : (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (i + 1))) ^ 2 - 1 =
          (X : CubeRootRing⟦X⟧) ^ (3 * r * (i + 1)) *
            (-2 + (X : CubeRootRing⟦X⟧) ^ (3 * r * (i + 1))) := by ring
      rw [hsub]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _
    simp_rw [hfac]
    rw [hf3, pow_succ, pow_two, tprod_mul_tprod hsq hsq]
    simp_rw [← sq]
    rw [tprod_mul_tprod hsq2 hsq]
    exact tprod_congr fun n ↦ by ring
  have hf3_split := tprod_eq_prod_range_tprod_mul_add (R := CubeRootRing) (NeZero.ne 3)
    (g := fun n : ℕ ↦ 1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (n + 1)))
    (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow _ (by nlinarith))⟩)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hf3_split
  have hf3_eq : (∏' n : ℕ, (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (n + 1)))) =
      PowerSeries.map cubeRootHom (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) := by
    rw [map_fSeries, fSeries_eq_tprod CubeRootRing (3 * r) (mul_ne_zero (by decide) hr)]
  have hf9_eq : (∏' n : ℕ, (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (3 * n + 2 + 1)))) =
      PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) := by
    rw [map_fSeries, fSeries_eq_tprod CubeRootRing (9 * r) (mul_ne_zero (by decide) hr)]
    congr 1; funext n; rw [show 3 * r * (3 * n + 2 + 1) = 9 * r * (n + 1) by ring]
  rw [hf3_eq, hf9_eq] at hf3_split
  rw [hterm_0, hterm_1, hterm_2] at hg
  calc cubeRootNorm (fSeries ℤ r hr) *
        PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr))
      = ((∏' n : ℕ, (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (3 * n + 0 + 1)))) *
          (∏' n : ℕ, (1 - (X : CubeRootRing⟦X⟧) ^ (3 * r * (3 * n + 1 + 1)))) *
          PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr))) *
          PowerSeries.map cubeRootHom (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) ^ 3 := by
        rw [hg]; ring
    _ = PowerSeries.map cubeRootHom (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) ^ 4 := by
        rw [← hf3_split]; ring

end CubeRootNormDefs

/-! ### General 3-Dissection Cubic Norm and Inversion Identities -/

section ThreeDissectionNorm

private lemma dissect3_mul_norm_aux {R : Type*} [CommRing R] (x₀ x₁ x₂ : R⟦X⟧) :
    (x₀ + X * x₁ + X ^ 2 * x₂) *
        ((x₀ ^ 2 - X ^ 3 * x₁ * x₂) + X * (X ^ 3 * x₂ ^ 2 - x₀ * x₁) + X ^ 2 * (x₁ ^ 2 - x₀ * x₂)) =
      x₀ ^ 3 + X ^ 3 * x₁ ^ 3 + X ^ 6 * x₂ ^ 3 - 3 * X ^ 3 * x₀ * x₁ * x₂ := by
  ring

/-- `cubeRootNorm` of a 3-dissected series `expand 3 _ a₀ + X * expand 3 _ a₁ + X^2 * expand 3 _ a₂`
equals `map cubeRootHom (x₀^3 + X^3 * x₁^3 + X^6 * x₂^3 - 3 * X^3 * x₀ * x₁ * x₂)`. -/
theorem cubeRootNorm_dissect3 (a₀ a₁ a₂ : ℤ⟦X⟧) :
    cubeRootNorm (expand 3 (NeZero.ne 3) a₀ + X * expand 3 (NeZero.ne 3) a₁ +
        X ^ 2 * expand 3 (NeZero.ne 3) a₂) =
      PowerSeries.map cubeRootHom
        (expand 3 (NeZero.ne 3) a₀ ^ 3 + X ^ 3 * expand 3 (NeZero.ne 3) a₁ ^ 3 +
          X ^ 6 * expand 3 (NeZero.ne 3) a₂ ^ 3 -
          3 * X ^ 3 * expand 3 (NeZero.ne 3) a₀ * expand 3 (NeZero.ne 3) a₁ *
            expand 3 (NeZero.ne 3) a₂) := by
  set x₀ : CubeRootRing⟦X⟧ := PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) a₀)
  set x₁ : CubeRootRing⟦X⟧ := PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) a₁)
  set x₂ : CubeRootRing⟦X⟧ := PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) a₂)
  have he : ∀ a : ℤ⟦X⟧,
      PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) a) =
        expand 3 (NeZero.ne 3) (PowerSeries.map cubeRootHom a) := by
    intro a; ext n
    by_cases hn : 3 ∣ n
    · obtain ⟨k, rfl⟩ := hn
      rw [coeff_map, coeff_expand_mul 3 (NeZero.ne 3), coeff_expand_mul 3 (NeZero.ne 3),
        coeff_map]
    · rw [coeff_map, coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hn,
        coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hn, map_zero]
  have hω1_0 : rescale cubeRootOmega x₀ = x₀ := by
    dsimp only [x₀]; rw [he, rescale_cubeRootOmega_expand_three]
  have hω1_1 : rescale cubeRootOmega x₁ = x₁ := by
    dsimp only [x₁]; rw [he, rescale_cubeRootOmega_expand_three]
  have hω1_2 : rescale cubeRootOmega x₂ = x₂ := by
    dsimp only [x₂]; rw [he, rescale_cubeRootOmega_expand_three]
  have hω2_0 : rescale (cubeRootOmega ^ 2) x₀ = x₀ := by
    dsimp only [x₀]; rw [he, rescale_cubeRootOmega_sq_expand_three]
  have hω2_1 : rescale (cubeRootOmega ^ 2) x₁ = x₁ := by
    dsimp only [x₁]; rw [he, rescale_cubeRootOmega_sq_expand_three]
  have hω2_2 : rescale (cubeRootOmega ^ 2) x₂ = x₂ := by
    dsimp only [x₂]; rw [he, rescale_cubeRootOmega_sq_expand_three]
  have hpow3 : cubeRootOmega ^ 3 = 1 := cubeRootOmega_pow_three
  have hpow4 : cubeRootOmega ^ 4 = cubeRootOmega := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, pow_one, hpow3, one_mul]
  have hmap_lhs : PowerSeries.map cubeRootHom
      (expand 3 (NeZero.ne 3) a₀ + X * expand 3 (NeZero.ne 3) a₁ +
        X ^ 2 * expand 3 (NeZero.ne 3) a₂) = x₀ + X * x₁ + X ^ 2 * x₂ := by
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, x₀, x₁, x₂]
  have hres1 : rescale cubeRootOmega (x₀ + X * x₁ + X ^ 2 * x₂) =
      x₀ + C cubeRootOmega * (X * x₁) + C (cubeRootOmega ^ 2) * (X ^ 2 * x₂) := by
    simp only [map_add, map_mul, map_pow, rescale_X, hω1_0, hω1_1, hω1_2]
    ring
  have hres2 : rescale (cubeRootOmega ^ 2) (x₀ + X * x₁ + X ^ 2 * x₂) =
      x₀ + C (cubeRootOmega ^ 2) * (X * x₁) + C cubeRootOmega * (X ^ 2 * x₂) := by
    simp only [map_add, map_mul, map_pow, rescale_X, hω2_0, hω2_1, hω2_2]
    rw [mul_pow, ← pow_mul, ← map_pow C cubeRootOmega (2 * 2),
      show (2 * 2 : ℕ) = 4 by decide, hpow4]
    ring
  rw [cubeRootNorm_def, hmap_lhs, hres1, hres2]
  have hprod_poly : ∀ y₀ y₁ y₂ : CubeRootRing⟦X⟧,
      (y₀ + y₁ + y₂) * (y₀ + C cubeRootOmega * y₁ + C (cubeRootOmega ^ 2) * y₂) *
          (y₀ + C (cubeRootOmega ^ 2) * y₁ + C cubeRootOmega * y₂) =
        y₀ ^ 3 + y₁ ^ 3 + y₂ ^ 3 - 3 * y₀ * y₁ * y₂ := by
    intro y₀ y₁ y₂
    have hquad : (y₀ + C cubeRootOmega * y₁ + C (cubeRootOmega ^ 2) * y₂) *
          (y₀ + C (cubeRootOmega ^ 2) * y₁ + C cubeRootOmega * y₂) =
        y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 - y₀ * y₁ - y₀ * y₂ - y₁ * y₂ := by
      have hcw_sum : C cubeRootOmega ^ 2 + C cubeRootOmega + 1 = 0 := by
        rw [← map_pow, ← map_one C, ← map_add, ← map_add, cubeRootOmega_sq_add_add_one, map_zero]
      rw [map_pow C cubeRootOmega 2]
      linear_combination (y₀ * y₁ + y₀ * y₂) * hcw_sum +
        (C cubeRootOmega - 1) * (y₁ ^ 2 + y₂ ^ 2) * hcw_sum +
        (C cubeRootOmega ^ 2 - C cubeRootOmega + 1) * y₁ * y₂ * hcw_sum
    rw [mul_assoc, hquad]
    ring
  rw [hprod_poly x₀ (X * x₁) (X ^ 2 * x₂)]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, x₀, x₁, x₂]
  ring

/-- Explicit formula for `cubeRootNorm (fSeries ℤ r hr)` when `3 ∤ r`. -/
theorem cubeRootNorm_fSeries_not_dvd_eq {r : ℕ} (hr : r ≠ 0) (hr3 : ¬ 3 ∣ r) :
    cubeRootNorm (fSeries ℤ r hr) =
      PowerSeries.map cubeRootHom
        (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr) ^ 4 *
          invFSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) := by
  have h := cubeRootNorm_fSeries_not_dvd hr hr3
  have hi : PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) *
      PowerSeries.map cubeRootHom (invFSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) = 1 := by
    rw [← map_mul, fSeries_mul_invFSeries, map_one]
  calc cubeRootNorm (fSeries ℤ r hr)
      = cubeRootNorm (fSeries ℤ r hr) *
          (PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) *
            PowerSeries.map cubeRootHom (invFSeries ℤ (9 * r) (mul_ne_zero (by decide) hr))) := by
        rw [hi, mul_one]
    _ = (cubeRootNorm (fSeries ℤ r hr) *
          PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr))) *
          PowerSeries.map cubeRootHom (invFSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) := by
        ring
    _ = PowerSeries.map cubeRootHom
          (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr) ^ 4 *
            invFSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) := by
        rw [h, map_mul, map_pow]

/-- Explicit formula for `cubeRootNorm (invFSeries ℤ r hr)` when `3 ∤ r`. -/
theorem cubeRootNorm_invFSeries_not_dvd_eq {r : ℕ} (hr : r ≠ 0) (hr3 : ¬ 3 ∣ r) :
    cubeRootNorm (invFSeries ℤ r hr) =
      PowerSeries.map cubeRootHom
        (invFSeries ℤ (3 * r) (mul_ne_zero (by decide) hr) ^ 4 *
          fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) := by
  have h1 : cubeRootNorm (fSeries ℤ r hr) * cubeRootNorm (invFSeries ℤ r hr) = 1 := by
    rw [← cubeRootNorm_mul, fSeries_mul_invFSeries, cubeRootNorm_one]
  have hnorm := cubeRootNorm_fSeries_not_dvd_eq hr hr3
  have hi3 : PowerSeries.map cubeRootHom (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) ^ 4 *
      PowerSeries.map cubeRootHom (invFSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) ^ 4 = 1 := by
    rw [← mul_pow, ← map_mul, fSeries_mul_invFSeries, map_one, one_pow]
  have hi9 : PowerSeries.map cubeRootHom (invFSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) *
      PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) = 1 := by
    rw [← map_mul, invFSeries_mul_fSeries, map_one]
  calc cubeRootNorm (invFSeries ℤ r hr)
      = cubeRootNorm (invFSeries ℤ r hr) *
          (PowerSeries.map cubeRootHom
              (fSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) ^ 4 *
            PowerSeries.map cubeRootHom
              (invFSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) ^ 4) *
          (PowerSeries.map cubeRootHom (invFSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) *
            PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr))) := by
        rw [hi3, hi9, mul_one, mul_one]
    _ = (cubeRootNorm (fSeries ℤ r hr) * cubeRootNorm (invFSeries ℤ r hr)) *
          (PowerSeries.map cubeRootHom
              (invFSeries ℤ (3 * r) (mul_ne_zero (by decide) hr)) ^ 4 *
            PowerSeries.map cubeRootHom (fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr))) := by
        rw [hnorm, map_mul, map_pow]; ring
    _ = PowerSeries.map cubeRootHom
          (invFSeries ℤ (3 * r) (mul_ne_zero (by decide) hr) ^ 4 *
            fSeries ℤ (9 * r) (mul_ne_zero (by decide) hr)) := by
        rw [h1, one_mul, map_mul, map_pow]

/-- When `3 ∣ r`, `cubeRootNorm (invFSeries ℤ (3 * k) _)` is its cube. -/
theorem cubeRootNorm_invFSeries_three_mul {k : ℕ} (hk : k ≠ 0) :
    cubeRootNorm (invFSeries ℤ (3 * k) (mul_ne_zero (by decide) hk)) =
      PowerSeries.map cubeRootHom
        (invFSeries ℤ (3 * k) (mul_ne_zero (by decide) hk)) ^ 3 := by
  rw [← expand_invFSeries ℤ (by decide) hk]
  exact cubeRootNorm_expand_three (invFSeries ℤ k hk)

/-- Exact 3-dissection norm relation in `ℤ⟦X⟧`. -/
theorem dissect3_cube_norm_eq {a₀ a₁ a₂ M : ℤ⟦X⟧}
    (hnorm : cubeRootNorm (expand 3 (NeZero.ne 3) a₀ + X * expand 3 (NeZero.ne 3) a₁ +
        X ^ 2 * expand 3 (NeZero.ne 3) a₂) =
      PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) M)) :
    a₀ ^ 3 + X * a₁ ^ 3 + X ^ 2 * a₂ ^ 3 - 3 * X * a₀ * a₁ * a₂ = M := by
  have h1 := (cubeRootNorm_dissect3 a₀ a₁ a₂).symm.trans hnorm
  have hZ := map_cubeRootHom_injective h1
  have hlhs : expand 3 (NeZero.ne 3) a₀ ^ 3 + X ^ 3 * expand 3 (NeZero.ne 3) a₁ ^ 3 +
        X ^ 6 * expand 3 (NeZero.ne 3) a₂ ^ 3 -
        3 * X ^ 3 * expand 3 (NeZero.ne 3) a₀ * expand 3 (NeZero.ne 3) a₁ *
          expand 3 (NeZero.ne 3) a₂ =
      expand 3 (NeZero.ne 3) (a₀ ^ 3 + X * a₁ ^ 3 + X ^ 2 * a₂ ^ 3 - 3 * X * a₀ * a₁ * a₂) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, expand_X]
    ring
  rw [hlhs] at hZ
  have hdis := congrArg (dissect 3 0) hZ
  rwa [dissect_expand_zero, dissect_expand_zero] at hdis

/-- Exact 3-dissection inversion formula in `ℤ⟦X⟧` (and via `map`, over any `CommRing R`). -/
theorem dissect3_inv_mul_eq {F I a₀ a₁ a₂ M : ℤ⟦X⟧}
    (hF : F = expand 3 (NeZero.ne 3) a₀ + X * expand 3 (NeZero.ne 3) a₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) a₂)
    (hFI : I * F = 1)
    (hnorm : cubeRootNorm F = PowerSeries.map cubeRootHom (expand 3 (NeZero.ne 3) M)) :
    I * expand 3 (NeZero.ne 3) M =
      expand 3 (NeZero.ne 3) (a₀ ^ 2 - X * a₁ * a₂) +
        X * expand 3 (NeZero.ne 3) (X * a₂ ^ 2 - a₀ * a₁) +
        X ^ 2 * expand 3 (NeZero.ne 3) (a₁ ^ 2 - a₀ * a₂) := by
  rw [hF] at hnorm
  have h1 := (cubeRootNorm_dissect3 a₀ a₁ a₂).symm.trans hnorm
  have hZ := map_cubeRootHom_injective h1
  have hmul := dissect3_mul_norm_aux (expand 3 (NeZero.ne 3) a₀)
    (expand 3 (NeZero.ne 3) a₁) (expand 3 (NeZero.ne 3) a₂)
  rw [← hF, hZ] at hmul
  have hinv := congrArg (I * ·) hmul
  calc I * expand 3 (NeZero.ne 3) M
      = (I * F) *
          ((expand 3 (NeZero.ne 3) a₀ ^ 2 -
              X ^ 3 * expand 3 (NeZero.ne 3) a₁ * expand 3 (NeZero.ne 3) a₂) +
            X * (X ^ 3 * expand 3 (NeZero.ne 3) a₂ ^ 2 -
              expand 3 (NeZero.ne 3) a₀ * expand 3 (NeZero.ne 3) a₁) +
            X ^ 2 * (expand 3 (NeZero.ne 3) a₁ ^ 2 -
              expand 3 (NeZero.ne 3) a₀ * expand 3 (NeZero.ne 3) a₂)) := by
        rw [← hinv]; ring
    _ = expand 3 (NeZero.ne 3) (a₀ ^ 2 - X * a₁ * a₂) +
          X * expand 3 (NeZero.ne 3) (X * a₂ ^ 2 - a₀ * a₁) +
          X ^ 2 * expand 3 (NeZero.ne 3) (a₁ ^ 2 - a₀ * a₂) := by
        rw [hFI, one_mul]
        simp only [map_sub, map_mul, map_pow, expand_X]

end ThreeDissectionNorm

end Papers.arxiv_2308_09999
