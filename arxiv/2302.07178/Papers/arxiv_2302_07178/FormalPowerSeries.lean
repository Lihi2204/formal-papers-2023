module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanshan Liu, Liangyun Chen, "Deformations
   and abelian extensions of compatible pre-Lie algebras", arXiv:2302.07178,
   https://arxiv.org/abs/2302.07178v1, DOI: https://doi.org/10.1016/j.geomphys.2024.105335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2302_07178.CompatiblePreLie
public import Papers.arxiv_2302_07178.Nijenhuis

/-!
# Formal Power Series Multiplications and $1$-Parameter Formal Deformations

This module formalizes formal power series modules `g[[t]]`, formal bilinear products `π^t`,
$1$-parameter formal deformations of compatible pre-Lie algebras, and the lower-order $2$-cocycle
obstruction equations over an arbitrary commutative ring `R`, proving every result under standard
Lean axioms:

1. **Formal power series bilinear products and `g[[t]]`**: `seriesCoeff`, `constSeries`, the
   Cauchy-product `PowerSeries R`-module structure on `PowerSeries g`, `formalBilinMul`, and the
   coefficient-wise compatibility characterization `isCompatiblePreLie_formalBilinMul_iff`.
2. **Formal deformations and $2$-cocycle obstructions**: `FormalDeformation`,
   `constFormalDeformation`, the lower-order deformation equations
   `FormalDeformation.cocycle_eq_one`, `FormalDeformation.cocycle_eq_two`, and
   `FormalDeformation.cocycle_eq_compat`, and the minimal-nonvanishing $2$-cocycle theorem
   `FormalDeformation.isCompatiblePreLieTwoCocycle_of_min`.

## Main declarations

- `Papers.arxiv_2302_07178.seriesCoeff`,
  `Papers.arxiv_2302_07178.constSeries`,
  `Papers.arxiv_2302_07178.formalBilinMul`,
  `Papers.arxiv_2302_07178.isCompatiblePreLie_formalBilinMul_iff`.
- `Papers.arxiv_2302_07178.FormalDeformation`,
  `Papers.arxiv_2302_07178.constFormalDeformation`,
  `Papers.arxiv_2302_07178.FormalDeformation.cocycle_eq_one`,
  `Papers.arxiv_2302_07178.FormalDeformation.cocycle_eq_two`,
  `Papers.arxiv_2302_07178.FormalDeformation.cocycle_eq_compat`,
  `Papers.arxiv_2302_07178.FormalDeformation.isCompatiblePreLieTwoCocycle_of_min`.

## Source correspondence

- `main.tex`, Section 3.3 (`Formal deformations of compatible
  pre-Lie algebras`):
  - $1$-parameter formal deformation: `formalBilinMul`,
    `isCompatiblePreLie_formalBilinMul_iff`, `FormalDeformation`, `constFormalDeformation`.
  - Deformation cocycle equations (`\eqref{n-sum-cocycle-1}`, `\eqref{n-sum-cocycle-2}`,
    `\eqref{n-sum-cocycle-3}`): `FormalDeformation.cocycle_eq_one`,
    `FormalDeformation.cocycle_eq_two`, `FormalDeformation.cocycle_eq_compat`,
    `FormalDeformation.isCompatiblePreLieTwoCocycle_of_min`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07178

/-! ### 1. Formal Power Series `g[[t]]` and Bilinear Series Multiplications -/

section PowerSeriesModule
variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

/-- The `n`-th coefficient of a formal power series in `PowerSeries g` as an `R`-linear map. -/
@[expose] def seriesCoeff (n : ℕ) : PowerSeries g →ₗ[R] g where
  toFun f := f (Finsupp.single () n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `seriesCoeff`. -/
theorem seriesCoeff_def (n : ℕ) (f : PowerSeries g) :
    seriesCoeff (R := R) n f = f (Finsupp.single () n) :=
  rfl

@[grind =]
theorem seriesCoeff_apply (n : ℕ) (f : PowerSeries g) :
    seriesCoeff (R := R) n f = f (Finsupp.single () n) :=
  rfl

@[simp]
theorem seriesCoeff_mk (n : ℕ) (f : ℕ → g) :
    seriesCoeff (R := R) n (PowerSeries.mk f) = f n :=
  congrArg f Finsupp.single_eq_same

@[simp] theorem seriesCoeff_zero (n : ℕ) : seriesCoeff (R := R) n (0 : PowerSeries g) = 0 := rfl

@[simp] theorem seriesCoeff_add (n : ℕ) (f h : PowerSeries g) :
    seriesCoeff (R := R) n (f + h) = seriesCoeff (R := R) n f + seriesCoeff (R := R) n h := rfl

@[simp] theorem seriesCoeff_sub (n : ℕ) (f h : PowerSeries g) :
    seriesCoeff (R := R) n (f - h) = seriesCoeff (R := R) n f - seriesCoeff (R := R) n h := rfl

@[simp] theorem seriesCoeff_neg (n : ℕ) (f : PowerSeries g) :
    seriesCoeff (R := R) n (-f) = -seriesCoeff (R := R) n f := rfl

/-- Extensionality for `PowerSeries g` in terms of `seriesCoeff`. -/
theorem powerSeries_ext {f h : PowerSeries g}
    (H : ∀ n : ℕ, seriesCoeff (R := R) n f = seriesCoeff (R := R) n h) : f = h := by
  refine funext fun s ↦ ?_
  have hs : Finsupp.single () (s ()) = s := (Finsupp.unique_single s).symm
  rw [← hs]
  exact H (s ())

/-- Characterization of equality in `PowerSeries g` via coefficients. -/
theorem powerSeries_ext_iff {f h : PowerSeries g} :
    f = h ↔ ∀ n : ℕ, seriesCoeff (R := R) n f = seriesCoeff (R := R) n h :=
  ⟨fun h0 _ ↦ h0 ▸ rfl, powerSeries_ext⟩

/-- Constant formal power series embedding `g →ₗ[R] PowerSeries g`. -/
@[expose] def constSeries : g →ₗ[R] PowerSeries g where
  toFun x := PowerSeries.mk fun n ↦ if n = 0 then x else 0
  map_add' x y := by
    apply powerSeries_ext (R := R); intro n
    rw [seriesCoeff_add, seriesCoeff_mk, seriesCoeff_mk, seriesCoeff_mk]
    split_ifs <;> simp
  map_smul' r x := by
    apply powerSeries_ext (R := R); intro n
    rw [RingHom.id_apply, map_smul, seriesCoeff_mk, seriesCoeff_mk]
    split_ifs <;> simp

/-- Definitional unfolding of `constSeries`. -/
theorem constSeries_def (x : g) :
    constSeries (R := R) x = PowerSeries.mk fun n ↦ if n = 0 then x else 0 :=
  rfl

@[simp, grind =]
theorem seriesCoeff_constSeries (n : ℕ) (x : g) :
    seriesCoeff (R := R) n (constSeries (R := R) x) = if n = 0 then x else 0 := by
  rw [constSeries_def, seriesCoeff_mk]

private lemma sum_antidiagonal_eq_single_zero_left {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (n : ℕ) (hf : ∀ i j : ℕ, i ≠ 0 → i + j = n → f i j = 0) :
    (∑ p ∈ Finset.antidiagonal n, f p.1 p.2) = f 0 n := by
  rw [Finset.sum_eq_single (0, n)]
  · intro p hp hp0
    rw [Finset.mem_antidiagonal] at hp
    exact hf p.1 p.2 (fun h1 ↦ hp0 (Prod.ext h1 (by omega))) hp
  · simp

private lemma sum_antidiagonal_eq_single_zero_right {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (n : ℕ) (hf : ∀ i j : ℕ, j ≠ 0 → i + j = n → f i j = 0) :
    (∑ p ∈ Finset.antidiagonal n, f p.1 p.2) = f n 0 := by
  rw [Finset.sum_eq_single (n, 0)]
  · intro p hp hp0
    rw [Finset.mem_antidiagonal] at hp
    exact hf p.1 p.2 (fun h2 ↦ hp0 (Prod.ext (by omega) h2)) hp
  · simp

private lemma sum_antidiagonal_swap' {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n, f p.2 p.1) = ∑ p ∈ Finset.antidiagonal n, f p.1 p.2 :=
  Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ ↦ f p.1 p.2)

private lemma sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2) =
      ∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2, F r.1 s.1 s.2 := by
  have h1 :
      (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2) =
        ∑ x ∈ (Finset.antidiagonal n).sigma (fun p ↦ Finset.antidiagonal p.1),
          F x.2.1 x.2.2 x.1.2 :=
    Finset.sum_sigma' (Finset.antidiagonal n) (fun p ↦ Finset.antidiagonal p.1)
      (fun p q ↦ F q.1 q.2 p.2)
  have h2 :
      (∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2, F r.1 s.1 s.2) =
        ∑ y ∈ (Finset.antidiagonal n).sigma (fun r ↦ Finset.antidiagonal r.2),
          F y.1.1 y.2.1 y.2.2 :=
    Finset.sum_sigma' (Finset.antidiagonal n) (fun r ↦ Finset.antidiagonal r.2)
      (fun r s ↦ F r.1 s.1 s.2)
  rw [h1, h2]
  refine Finset.sum_nbij (fun x ↦ ⟨⟨x.2.1, x.2.2 + x.1.2⟩, ⟨x.2.2, x.1.2⟩⟩)
    (fun x hx ↦ ?_) (fun x hx y hy h ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · rcases x with ⟨⟨a, k⟩, ⟨b, c⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, trivial⟩
  · rcases x with ⟨⟨a1, k1⟩, ⟨b1, c1⟩⟩
    rcases y with ⟨⟨a2, k2⟩, ⟨b2, c2⟩⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨⟨rfl, _⟩, ⟨rfl, rfl⟩⟩
    obtain rfl : a1 = a2 := by omega
    rfl
  · rcases y with ⟨⟨a, k⟩, ⟨b, c⟩⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    refine ⟨⟨⟨a + b, c⟩, ⟨a, b⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · obtain ⟨_, h2⟩ := hy
      subst h2
      rfl

private lemma sum_antidiagonal_pull_middle {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2) =
      ∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2, F s.1 r.1 s.2 := by
  have hswap (p : ℕ × ℕ) :
      (∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2) =
        ∑ q ∈ Finset.antidiagonal p.1, F q.2 q.1 p.2 :=
    (sum_antidiagonal_swap' (fun i j ↦ F i j p.2) p.1).symm
  simp_rw [hswap]
  exact sum_antidiagonal_assoc (fun b a c ↦ F a b c) n

private lemma sum_antidiagonal_pull_right {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2) =
      ∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2, F s.1 s.2 r.1 :=
  sum_antidiagonal_swap' (fun a b ↦ ∑ q ∈ Finset.antidiagonal b, F q.1 q.2 a) n

private lemma sum_antidiagonal_swap_outer {M : Type*} [AddCommMonoid M]
    (G : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2, G r.1 s.1 s.2) =
      ∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2, G s.1 r.1 s.2 := by
  rw [← sum_antidiagonal_assoc (fun a b c ↦ G a b c) n]
  exact sum_antidiagonal_pull_middle (fun a b c ↦ G a b c) n

/-- Cauchy-product scalar action of `PowerSeries R` on `PowerSeries g`. -/
scoped instance instSMulPowerSeries : SMul (PowerSeries R) (PowerSeries g) where
  smul a f := PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 a • seriesCoeff (R := R) p.2 f

@[simp, grind =]
theorem seriesCoeff_smul_powerSeries (a : PowerSeries R) (f : PowerSeries g) (n : ℕ) :
    seriesCoeff (R := R) n (a • f) =
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 a • seriesCoeff (R := R) p.2 f :=
  seriesCoeff_mk n _

/-- Cauchy-product `PowerSeries R`-module structure on `PowerSeries g`. -/
scoped instance instModulePowerSeries : Module (PowerSeries R) (PowerSeries g) where
  one_smul f := by
    apply powerSeries_ext (R := R); intro n
    rw [seriesCoeff_smul_powerSeries]
    simp only [PowerSeries.coeff_one, ite_smul, one_smul, zero_smul]
    rw [sum_antidiagonal_eq_single_zero_left
      (fun i j ↦ if i = 0 then seriesCoeff (R := R) j f else 0) n
      (fun _ _ hi _ ↦ by simp [hi])]
    simp
  mul_smul a b f := by
    apply powerSeries_ext (R := R); intro n
    rw [seriesCoeff_smul_powerSeries]
    simp only [seriesCoeff_smul_powerSeries, PowerSeries.coeff_mul, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    exact sum_antidiagonal_assoc
      (fun i j k ↦ (PowerSeries.coeff i a * PowerSeries.coeff j b) • seriesCoeff (R := R) k f) n
  smul_zero a := by
    apply powerSeries_ext (R := R); intro n
    rw [seriesCoeff_smul_powerSeries, seriesCoeff_zero]
    simp only [seriesCoeff_zero, smul_zero, Finset.sum_const_zero]
  smul_add a f h := by
    apply powerSeries_ext (R := R); intro n
    rw [seriesCoeff_add, seriesCoeff_smul_powerSeries, seriesCoeff_smul_powerSeries,
      seriesCoeff_smul_powerSeries]
    simp only [seriesCoeff_add, smul_add, Finset.sum_add_distrib]
  add_smul a b f := by
    apply powerSeries_ext (R := R); intro n
    rw [seriesCoeff_add, seriesCoeff_smul_powerSeries, seriesCoeff_smul_powerSeries,
      seriesCoeff_smul_powerSeries]
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  zero_smul f := by
    apply powerSeries_ext (R := R); intro n
    rw [seriesCoeff_smul_powerSeries, seriesCoeff_zero]
    simp only [map_zero, zero_smul, Finset.sum_const_zero]

/-- Formal power series bilinear multiplication `π^t = ∑_{i ≥ 0} π_i t^i` on `PowerSeries g`,
defined by `(π^t(f, h))_n = ∑_{i + j + k = n} π_i(f_j, h_k)`. -/
@[expose] def formalBilinMul (π : ℕ → g →ₗ[R] g →ₗ[R] g) :
    PowerSeries g →ₗ[PowerSeries R] PowerSeries g →ₗ[PowerSeries R] PowerSeries g where
  toFun f :=
    { toFun := fun h ↦ PowerSeries.mk fun n ↦
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
          π q.1 (seriesCoeff (R := R) q.2 f) (seriesCoeff (R := R) p.2 h)
      map_add' := fun h₁ h₂ ↦ by
        apply powerSeries_ext (R := R); intro n
        rw [seriesCoeff_add, seriesCoeff_mk, seriesCoeff_mk, seriesCoeff_mk]
        simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun a h ↦ by
        apply powerSeries_ext (R := R); intro n
        rw [RingHom.id_apply, seriesCoeff_mk, seriesCoeff_smul_powerSeries]
        simp only [seriesCoeff_mk, seriesCoeff_smul_powerSeries, map_sum, map_smul, Finset.smul_sum]
        refine (sum_antidiagonal_pull_right
          (fun q1 q2 p2 ↦ ∑ r ∈ Finset.antidiagonal p2,
            PowerSeries.coeff r.1 a •
              π q1 (seriesCoeff (R := R) q2 f) (seriesCoeff (R := R) r.2 h)) n).trans ?_
        have hswap1 :
            (∑ x ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal x.2,
              ∑ r ∈ Finset.antidiagonal x.1, PowerSeries.coeff r.1 a •
                π s.1 (seriesCoeff (R := R) s.2 f) (seriesCoeff (R := R) r.2 h)) =
            ∑ x ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal x.1,
              ∑ s ∈ Finset.antidiagonal x.2, PowerSeries.coeff r.1 a •
                π s.1 (seriesCoeff (R := R) s.2 f) (seriesCoeff (R := R) r.2 h) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        refine hswap1.trans ?_
        refine (sum_antidiagonal_assoc
          (fun r1 r2 x2 ↦ ∑ s ∈ Finset.antidiagonal x2,
            PowerSeries.coeff r1 a •
              π s.1 (seriesCoeff (R := R) s.2 f) (seriesCoeff (R := R) r2 h)) n).trans ?_
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact (sum_antidiagonal_pull_right
          (fun s1 s2 v2 ↦ PowerSeries.coeff u.1 a •
            π s1 (seriesCoeff (R := R) s2 f) (seriesCoeff (R := R) v2 h)) u.2).symm }
  map_add' f₁ f₂ := by
    apply LinearMap.ext; intro h
    apply powerSeries_ext (R := R); intro n
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      seriesCoeff_mk, map_add, Finset.sum_add_distrib]
  map_smul' a f := by
    apply LinearMap.ext; intro h
    apply powerSeries_ext (R := R); intro n
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      seriesCoeff_mk, seriesCoeff_smul_powerSeries, map_sum, map_smul, LinearMap.sum_apply,
      Finset.smul_sum]
    have h1 : ∀ p ∈ Finset.antidiagonal n,
        (∑ q ∈ Finset.antidiagonal p.1, ∑ r ∈ Finset.antidiagonal q.2,
          PowerSeries.coeff r.1 a •
            π q.1 (seriesCoeff (R := R) r.2 f) (seriesCoeff (R := R) p.2 h)) =
        ∑ r ∈ Finset.antidiagonal p.1, ∑ q ∈ Finset.antidiagonal r.2,
          PowerSeries.coeff r.1 a •
            π q.1 (seriesCoeff (R := R) q.2 f) (seriesCoeff (R := R) p.2 h) :=
      fun p _ ↦ sum_antidiagonal_swap_outer
        (fun q1 r1 r2 ↦ PowerSeries.coeff r1 a •
          π q1 (seriesCoeff (R := R) r2 f) (seriesCoeff (R := R) p.2 h)) p.1
    rw [Finset.sum_congr rfl h1]
    exact sum_antidiagonal_assoc
      (fun r1 r2 p2 ↦ ∑ q ∈ Finset.antidiagonal r2,
        PowerSeries.coeff r1 a •
          π q.1 (seriesCoeff (R := R) q.2 f) (seriesCoeff (R := R) p2 h)) n

/-- Definitional unfolding of `formalBilinMul`. -/
theorem formalBilinMul_def (π : ℕ → g →ₗ[R] g →ₗ[R] g) (f h : PowerSeries g) :
    formalBilinMul π f h = PowerSeries.mk fun n ↦
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
        π q.1 (seriesCoeff (R := R) q.2 f) (seriesCoeff (R := R) p.2 h) :=
  rfl

@[simp, grind =]
theorem seriesCoeff_formalBilinMul (π : ℕ → g →ₗ[R] g →ₗ[R] g)
    (f h : PowerSeries g) (n : ℕ) :
    seriesCoeff (R := R) n (formalBilinMul π f h) =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
        π q.1 (seriesCoeff (R := R) q.2 f) (seriesCoeff (R := R) p.2 h) := by
  rw [formalBilinMul_def, seriesCoeff_mk]

theorem seriesCoeff_formalBilinMul_constSeries (π : ℕ → g →ₗ[R] g →ₗ[R] g)
    (x y : g) (n : ℕ) :
    seriesCoeff (R := R) n (formalBilinMul π (constSeries (R := R) x) (constSeries (R := R) y)) =
      π n x y := by
  simp only [seriesCoeff_formalBilinMul, seriesCoeff_constSeries]
  rw [sum_antidiagonal_eq_single_zero_right
      (fun i j ↦ ∑ q ∈ Finset.antidiagonal i,
        π q.1 (if q.2 = 0 then x else 0) (if j = 0 then y else 0)) n
      (fun _ _ hj _ ↦ by simp [hj]),
    sum_antidiagonal_eq_single_zero_right
      (fun i j ↦ π i (if j = 0 then x else 0) (if (0 : ℕ) = 0 then y else 0)) n
      (fun _ _ hj _ ↦ by simp [hj])]
  simp

private lemma seriesCoeff_formalBilinMul_left_nested (π α : ℕ → g →ₗ[R] g →ₗ[R] g)
    (f h k : PowerSeries g) (n : ℕ) :
    seriesCoeff (R := R) n (formalBilinMul π (formalBilinMul α f h) k) =
      ∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2,
        ∑ t ∈ Finset.antidiagonal s.2, ∑ u ∈ Finset.antidiagonal t.2,
          π u.1 (α u.2 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) s.1 h))
            (seriesCoeff (R := R) t.1 k) := by
  simp only [seriesCoeff_formalBilinMul, map_sum, LinearMap.sum_apply]
  have h1 : ∀ p ∈ Finset.antidiagonal n, ∀ q ∈ Finset.antidiagonal p.1,
      (∑ a ∈ Finset.antidiagonal q.2, ∑ b ∈ Finset.antidiagonal a.1,
        π q.1 (α b.1 (seriesCoeff (R := R) b.2 f) (seriesCoeff (R := R) a.2 h))
          (seriesCoeff (R := R) p.2 k)) =
      ∑ c ∈ Finset.antidiagonal q.2, ∑ d ∈ Finset.antidiagonal c.2,
        π q.1 (α d.1 (seriesCoeff (R := R) c.1 f) (seriesCoeff (R := R) d.2 h))
          (seriesCoeff (R := R) p.2 k) :=
    fun p _ q _ ↦ sum_antidiagonal_pull_middle
      (fun b1 b2 a2 ↦ π q.1 (α b1 (seriesCoeff (R := R) b2 f) (seriesCoeff (R := R) a2 h))
        (seriesCoeff (R := R) p.2 k)) q.2
  simp_rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl (h1 p hp)]
  have h2 : ∀ p ∈ Finset.antidiagonal n,
      (∑ q ∈ Finset.antidiagonal p.1, ∑ c ∈ Finset.antidiagonal q.2,
        ∑ d ∈ Finset.antidiagonal c.2,
          π q.1 (α d.1 (seriesCoeff (R := R) c.1 f) (seriesCoeff (R := R) d.2 h))
            (seriesCoeff (R := R) p.2 k)) =
      ∑ c ∈ Finset.antidiagonal p.1, ∑ q ∈ Finset.antidiagonal c.2,
        ∑ d ∈ Finset.antidiagonal q.2,
          π q.1 (α d.1 (seriesCoeff (R := R) c.1 f) (seriesCoeff (R := R) d.2 h))
            (seriesCoeff (R := R) p.2 k) :=
    fun p _ ↦ sum_antidiagonal_swap_outer
      (fun q1 c1 c2 ↦ ∑ d ∈ Finset.antidiagonal c2,
        π q1 (α d.1 (seriesCoeff (R := R) c1 f) (seriesCoeff (R := R) d.2 h))
          (seriesCoeff (R := R) p.2 k)) p.1
  simp_rw [Finset.sum_congr rfl h2]
  refine (sum_antidiagonal_assoc
    (fun c1 c2 p2 ↦ ∑ q ∈ Finset.antidiagonal c2, ∑ d ∈ Finset.antidiagonal q.2,
      π q.1 (α d.1 (seriesCoeff (R := R) c1 f) (seriesCoeff (R := R) d.2 h))
        (seriesCoeff (R := R) p2 k)) n).trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h3 : ∀ s ∈ Finset.antidiagonal r.2,
      (∑ q ∈ Finset.antidiagonal s.1, ∑ d ∈ Finset.antidiagonal q.2,
        π q.1 (α d.1 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) d.2 h))
          (seriesCoeff (R := R) s.2 k)) =
      ∑ e ∈ Finset.antidiagonal s.1, ∑ q ∈ Finset.antidiagonal e.2,
        π q.1 (α q.2 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) e.1 h))
          (seriesCoeff (R := R) s.2 k) := by
    intro s _
    have hswap : ∀ q ∈ Finset.antidiagonal s.1,
        (∑ d ∈ Finset.antidiagonal q.2,
          π q.1 (α d.1 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) d.2 h))
            (seriesCoeff (R := R) s.2 k)) =
        ∑ d ∈ Finset.antidiagonal q.2,
          π q.1 (α d.2 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) d.1 h))
            (seriesCoeff (R := R) s.2 k) :=
      fun q _ ↦ (sum_antidiagonal_swap'
        (fun i j ↦ π q.1 (α i (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) j h))
          (seriesCoeff (R := R) s.2 k)) q.2).symm
    rw [Finset.sum_congr rfl hswap]
    exact sum_antidiagonal_swap_outer
      (fun q1 d1 d2 ↦ π q1 (α d2 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) d1 h))
        (seriesCoeff (R := R) s.2 k)) s.1
  rw [Finset.sum_congr rfl h3]
  refine (sum_antidiagonal_assoc
    (fun e1 e2 s2 ↦ ∑ q ∈ Finset.antidiagonal e2,
      π q.1 (α q.2 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) e1 h))
        (seriesCoeff (R := R) s2 k)) r.2).trans ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact sum_antidiagonal_pull_right
    (fun q1 q2 t2 ↦ π q1 (α q2 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) s.1 h))
      (seriesCoeff (R := R) t2 k)) s.2

private lemma seriesCoeff_formalBilinMul_right_nested (π α : ℕ → g →ₗ[R] g →ₗ[R] g)
    (f h k : PowerSeries g) (n : ℕ) :
    seriesCoeff (R := R) n (formalBilinMul π f (formalBilinMul α h k)) =
      ∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2,
        ∑ t ∈ Finset.antidiagonal s.2, ∑ u ∈ Finset.antidiagonal t.2,
          π u.1 (seriesCoeff (R := R) r.1 f)
            (α u.2 (seriesCoeff (R := R) s.1 h) (seriesCoeff (R := R) t.1 k)) := by
  simp only [seriesCoeff_formalBilinMul, map_sum]
  refine (sum_antidiagonal_pull_middle
    (fun q1 q2 p2 ↦ ∑ a ∈ Finset.antidiagonal p2, ∑ b ∈ Finset.antidiagonal a.1,
      π q1 (seriesCoeff (R := R) q2 f)
        (α b.1 (seriesCoeff (R := R) b.2 h) (seriesCoeff (R := R) a.2 k))) n).trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : ∀ s ∈ Finset.antidiagonal r.2,
      (∑ a ∈ Finset.antidiagonal s.2, ∑ b ∈ Finset.antidiagonal a.1,
        π s.1 (seriesCoeff (R := R) r.1 f)
          (α b.1 (seriesCoeff (R := R) b.2 h) (seriesCoeff (R := R) a.2 k))) =
      ∑ a' ∈ Finset.antidiagonal s.2, ∑ b' ∈ Finset.antidiagonal a'.2,
        π s.1 (seriesCoeff (R := R) r.1 f)
          (α b'.1 (seriesCoeff (R := R) a'.1 h) (seriesCoeff (R := R) b'.2 k)) :=
    fun s _ ↦ sum_antidiagonal_pull_middle
      (fun b1 b2 a2 ↦ π s.1 (seriesCoeff (R := R) r.1 f)
        (α b1 (seriesCoeff (R := R) b2 h) (seriesCoeff (R := R) a2 k))) s.2
  rw [Finset.sum_congr rfl h1]
  refine (sum_antidiagonal_swap_outer
    (fun s1 a1 a2 ↦ ∑ b' ∈ Finset.antidiagonal a2,
      π s1 (seriesCoeff (R := R) r.1 f)
        (α b'.1 (seriesCoeff (R := R) a1 h) (seriesCoeff (R := R) b'.2 k))) r.2).trans ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h2 : ∀ a' ∈ Finset.antidiagonal s.2,
      (∑ b' ∈ Finset.antidiagonal a'.2,
        π a'.1 (seriesCoeff (R := R) r.1 f)
          (α b'.1 (seriesCoeff (R := R) s.1 h) (seriesCoeff (R := R) b'.2 k))) =
      ∑ b' ∈ Finset.antidiagonal a'.2,
        π a'.1 (seriesCoeff (R := R) r.1 f)
          (α b'.2 (seriesCoeff (R := R) s.1 h) (seriesCoeff (R := R) b'.1 k)) :=
    fun a' _ ↦ (sum_antidiagonal_swap'
      (fun i j ↦ π a'.1 (seriesCoeff (R := R) r.1 f)
        (α i (seriesCoeff (R := R) s.1 h) (seriesCoeff (R := R) j k))) a'.2).symm
  rw [Finset.sum_congr rfl h2]
  exact sum_antidiagonal_swap_outer
    (fun a1 b1 b2 ↦ π a1 (seriesCoeff (R := R) r.1 f)
      (α b2 (seriesCoeff (R := R) s.1 h) (seriesCoeff (R := R) b1 k))) s.2

private lemma collapse_triple_const {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → ℕ → M)
    (hF₁ : ∀ a b c n, a ≠ 0 → F a b c n = 0)
    (hF₂ : ∀ a b c n, b ≠ 0 → F a b c n = 0)
    (hF₃ : ∀ a b c n, c ≠ 0 → F a b c n = 0) (n : ℕ) :
    (∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2,
      ∑ t ∈ Finset.antidiagonal s.2, F r.1 s.1 t.1 t.2) = F 0 0 0 n := by
  rw [sum_antidiagonal_eq_single_zero_left
      (fun a r2 ↦ ∑ s ∈ Finset.antidiagonal r2, ∑ t ∈ Finset.antidiagonal s.2, F a s.1 t.1 t.2) n
      (fun a _ ha _ ↦ Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ hF₁ _ _ _ _ ha),
    sum_antidiagonal_eq_single_zero_left
      (fun b s2 ↦ ∑ t ∈ Finset.antidiagonal s2, F 0 b t.1 t.2) n
      (fun b _ hb _ ↦ Finset.sum_eq_zero fun t _ ↦ hF₂ _ _ _ _ hb),
    sum_antidiagonal_eq_single_zero_left
      (fun c t2 ↦ F 0 0 c t2) n
      (fun c _ hc _ ↦ hF₃ _ _ _ _ hc)]

private lemma seriesCoeff_formalBilinMul_left_const (π α : ℕ → g →ₗ[R] g →ₗ[R] g)
    (x y z : g) (n : ℕ) :
    seriesCoeff (R := R) n
      (formalBilinMul π (formalBilinMul α (constSeries (R := R) x) (constSeries (R := R) y))
        (constSeries (R := R) z)) =
      ∑ u ∈ Finset.antidiagonal n, π u.1 (α u.2 x y) z := by
  rw [seriesCoeff_formalBilinMul_left_nested]
  simp only [seriesCoeff_constSeries]
  rw [collapse_triple_const
    (fun a b c m ↦ ∑ u ∈ Finset.antidiagonal m,
      π u.1 (α u.2 (if a = 0 then x else 0) (if b = 0 then y else 0)) (if c = 0 then z else 0))
    (fun a _ _ _ ha ↦ by simp [ha])
    (fun _ b _ _ hb ↦ by simp [hb])
    (fun _ _ c _ hc ↦ by simp [hc])]
  simp

private lemma seriesCoeff_formalBilinMul_right_const (π α : ℕ → g →ₗ[R] g →ₗ[R] g)
    (x y z : g) (n : ℕ) :
    seriesCoeff (R := R) n
      (formalBilinMul π (constSeries (R := R) x)
        (formalBilinMul α (constSeries (R := R) y) (constSeries (R := R) z))) =
      ∑ u ∈ Finset.antidiagonal n, π u.1 x (α u.2 y z) := by
  rw [seriesCoeff_formalBilinMul_right_nested]
  simp only [seriesCoeff_constSeries]
  rw [collapse_triple_const
    (fun a b c m ↦ ∑ u ∈ Finset.antidiagonal m,
      π u.1 (if a = 0 then x else 0) (α u.2 (if b = 0 then y else 0) (if c = 0 then z else 0)))
    (fun a _ _ _ ha ↦ by simp [ha])
    (fun _ b _ _ hb ↦ by simp [hb])
    (fun _ _ c _ hc ↦ by simp [hc])]
  simp

/-- **Coefficient characterization of formal compatible pre-Lie structures**:
`(formalBilinMul π₁, formalBilinMul π₂)` is a compatible pre-Lie structure on `PowerSeries g`
over `PowerSeries R` if and only if for every order `n : ℕ`, the `n`-th order pre-Lie and
compatibility identities hold on `g`. -/
theorem isCompatiblePreLie_formalBilinMul_iff {π₁ π₂ : ℕ → g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLie (formalBilinMul π₁) (formalBilinMul π₂) ↔
      ∀ n : ℕ, ∀ x y z : g,
        (∑ p ∈ Finset.antidiagonal n,
          (π₁ p.1 (π₁ p.2 x y) z - π₁ p.1 x (π₁ p.2 y z) -
            π₁ p.1 (π₁ p.2 y x) z + π₁ p.1 y (π₁ p.2 x z)) = 0) ∧
        (∑ p ∈ Finset.antidiagonal n,
          (π₂ p.1 (π₂ p.2 x y) z - π₂ p.1 x (π₂ p.2 y z) -
            π₂ p.1 (π₂ p.2 y x) z + π₂ p.1 y (π₂ p.2 x z)) = 0) ∧
        (∑ p ∈ Finset.antidiagonal n,
          (π₁ p.1 (π₂ p.2 x y) z + π₂ p.2 (π₁ p.1 x y) z -
            π₁ p.1 x (π₂ p.2 y z) - π₂ p.2 x (π₁ p.1 y z) -
            π₁ p.1 (π₂ p.2 y x) z - π₂ p.2 (π₁ p.1 y x) z +
            π₁ p.1 y (π₂ p.2 x z) + π₂ p.2 y (π₁ p.1 x z)) = 0) := by
  refine ⟨fun h n x y z ↦ ⟨?_, ?_, ?_⟩,
    fun h ↦ isCompatiblePreLie_iff.mpr ⟨fun f h' k ↦ ?_, fun f h' k ↦ ?_, fun f h' k ↦ ?_⟩⟩
  · have h1 := congrArg (seriesCoeff (R := R) n)
      (sub_eq_zero.mpr (h.isLeftSymmetric_left
        (constSeries (R := R) x) (constSeries (R := R) y) (constSeries (R := R) z)))
    simp only [LinearMap.mulAssociator_apply, seriesCoeff_zero, seriesCoeff_sub,
      seriesCoeff_formalBilinMul_left_const, seriesCoeff_formalBilinMul_right_const,
      ← Finset.sum_sub_distrib] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    abel
  · have h2 := congrArg (seriesCoeff (R := R) n)
      (sub_eq_zero.mpr (h.isLeftSymmetric_right
        (constSeries (R := R) x) (constSeries (R := R) y) (constSeries (R := R) z)))
    simp only [LinearMap.mulAssociator_apply, seriesCoeff_zero, seriesCoeff_sub,
      seriesCoeff_formalBilinMul_left_const, seriesCoeff_formalBilinMul_right_const,
      ← Finset.sum_sub_distrib] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    abel
  · have h12 := congrArg (seriesCoeff (R := R) n)
      (h.compat_apply (constSeries (R := R) x) (constSeries (R := R) y) (constSeries (R := R) z))
    simp only [seriesCoeff_zero, seriesCoeff_add, seriesCoeff_sub,
      seriesCoeff_formalBilinMul_left_const, seriesCoeff_formalBilinMul_right_const] at h12
    rw [sum_antidiagonal_swap' (fun a b ↦ π₂ b (π₁ a x y) z) n,
      sum_antidiagonal_swap' (fun a b ↦ π₂ b x (π₁ a y z)) n,
      sum_antidiagonal_swap' (fun a b ↦ π₂ b (π₁ a y x) z) n,
      sum_antidiagonal_swap' (fun a b ↦ π₂ b y (π₁ a x z)) n,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib] at h12
    exact h12
  · apply sub_eq_zero.mp
    apply powerSeries_ext (R := R); intro n
    simp only [LinearMap.mulAssociator_apply, seriesCoeff_zero, seriesCoeff_sub,
      seriesCoeff_formalBilinMul_left_nested, seriesCoeff_formalBilinMul_right_nested]
    rw [sum_antidiagonal_swap_outer (fun a b c ↦
      ∑ t ∈ Finset.antidiagonal c, ∑ u ∈ Finset.antidiagonal t.2,
        π₁ u.1 (π₁ u.2 (seriesCoeff (R := R) a h') (seriesCoeff (R := R) b f))
          (seriesCoeff (R := R) t.1 k)) n,
      sum_antidiagonal_swap_outer (fun a b c ↦
      ∑ t ∈ Finset.antidiagonal c, ∑ u ∈ Finset.antidiagonal t.2,
        π₁ u.1 (seriesCoeff (R := R) a h')
          (π₁ u.2 (seriesCoeff (R := R) b f) (seriesCoeff (R := R) t.1 k))) n]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
      Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← (h t.2 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) s.1 h')
      (seriesCoeff (R := R) t.1 k)).1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    abel
  · apply sub_eq_zero.mp
    apply powerSeries_ext (R := R); intro n
    simp only [LinearMap.mulAssociator_apply, seriesCoeff_zero, seriesCoeff_sub,
      seriesCoeff_formalBilinMul_left_nested, seriesCoeff_formalBilinMul_right_nested]
    rw [sum_antidiagonal_swap_outer (fun a b c ↦
      ∑ t ∈ Finset.antidiagonal c, ∑ u ∈ Finset.antidiagonal t.2,
        π₂ u.1 (π₂ u.2 (seriesCoeff (R := R) a h') (seriesCoeff (R := R) b f))
          (seriesCoeff (R := R) t.1 k)) n,
      sum_antidiagonal_swap_outer (fun a b c ↦
      ∑ t ∈ Finset.antidiagonal c, ∑ u ∈ Finset.antidiagonal t.2,
        π₂ u.1 (seriesCoeff (R := R) a h')
          (π₂ u.2 (seriesCoeff (R := R) b f) (seriesCoeff (R := R) t.1 k))) n]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
      Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← (h t.2 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) s.1 h')
      (seriesCoeff (R := R) t.1 k)).2.1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    abel
  · apply powerSeries_ext (R := R); intro n
    simp only [seriesCoeff_zero, seriesCoeff_add, seriesCoeff_sub,
      seriesCoeff_formalBilinMul_left_nested, seriesCoeff_formalBilinMul_right_nested]
    rw [sum_antidiagonal_swap_outer (fun a b c ↦
      ∑ t ∈ Finset.antidiagonal c, ∑ u ∈ Finset.antidiagonal t.2,
        π₁ u.1 (π₂ u.2 (seriesCoeff (R := R) a h') (seriesCoeff (R := R) b f))
          (seriesCoeff (R := R) t.1 k)) n,
      sum_antidiagonal_swap_outer (fun a b c ↦
      ∑ t ∈ Finset.antidiagonal c, ∑ u ∈ Finset.antidiagonal t.2,
        π₂ u.1 (π₁ u.2 (seriesCoeff (R := R) a h') (seriesCoeff (R := R) b f))
          (seriesCoeff (R := R) t.1 k)) n,
      sum_antidiagonal_swap_outer (fun a b c ↦
      ∑ t ∈ Finset.antidiagonal c, ∑ u ∈ Finset.antidiagonal t.2,
        π₁ u.1 (seriesCoeff (R := R) a h')
          (π₂ u.2 (seriesCoeff (R := R) b f) (seriesCoeff (R := R) t.1 k))) n,
      sum_antidiagonal_swap_outer (fun a b c ↦
      ∑ t ∈ Finset.antidiagonal c, ∑ u ∈ Finset.antidiagonal t.2,
        π₂ u.1 (seriesCoeff (R := R) a h')
          (π₁ u.2 (seriesCoeff (R := R) b f) (seriesCoeff (R := R) t.1 k))) n]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
      Finset.sum_eq_zero fun t _ ↦ ?_
    have hord := (h t.2 (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) s.1 h')
      (seriesCoeff (R := R) t.1 k)).2.2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hord
    rw [sum_antidiagonal_swap'
      (fun a b ↦ π₂ a (π₁ b (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) s.1 h'))
        (seriesCoeff (R := R) t.1 k)) t.2,
      sum_antidiagonal_swap'
      (fun a b ↦ π₂ a (seriesCoeff (R := R) r.1 f)
        (π₁ b (seriesCoeff (R := R) s.1 h') (seriesCoeff (R := R) t.1 k))) t.2,
      sum_antidiagonal_swap'
      (fun a b ↦ π₂ a (π₁ b (seriesCoeff (R := R) s.1 h') (seriesCoeff (R := R) r.1 f))
        (seriesCoeff (R := R) t.1 k)) t.2,
      sum_antidiagonal_swap'
      (fun a b ↦ π₂ a (seriesCoeff (R := R) s.1 h')
        (π₁ b (seriesCoeff (R := R) r.1 f) (seriesCoeff (R := R) t.1 k))) t.2,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib] at hord
    rw [← hord]

/-! ### 2. Formal Deformations and Lower-Order $2$-Cocycle Equations -/

/-- A $1$-parameter formal deformation `(π₁^t, π₂^t)` of a compatible pre-Lie pair `(mul₁, mul₂)`
over `R`. -/
@[ext]
structure FormalDeformation (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) where
  /-- Coefficients `π₁^i` (`i ≥ 0`) of the first formal product. -/
  π₁ : ℕ → g →ₗ[R] g →ₗ[R] g
  /-- Coefficients `π₂^i` (`i ≥ 0`) of the second formal product. -/
  π₂ : ℕ → g →ₗ[R] g →ₗ[R] g
  /-- Constant term `π₁^0 = mul₁`. -/
  π₁_zero : π₁ 0 = mul₁
  /-- Constant term `π₂^0 = mul₂`. -/
  π₂_zero : π₂ 0 = mul₂
  /-- Formal compatible pre-Lie condition on `PowerSeries g`. -/
  isCompatiblePreLie : IsCompatiblePreLie (formalBilinMul π₁) (formalBilinMul π₂)

/-- The base pair `(mul₁, mul₂)` of any formal deformation is a compatible pre-Lie structure. -/
theorem FormalDeformation.isCompatiblePreLie_base {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) : IsCompatiblePreLie mul₁ mul₂ := by
  have h0 := isCompatiblePreLie_formalBilinMul_iff.mp D.isCompatiblePreLie 0
  refine isCompatiblePreLie_iff.mpr
    ⟨fun x y z ↦ sub_eq_zero.mp ?_, fun x y z ↦ sub_eq_zero.mp ?_, fun x y z ↦ ?_⟩
  · have h := (h0 x y z).1
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, D.π₁_zero,
      LinearMap.mulAssociator_apply] at h ⊢
    rw [← h]; abel
  · have h := (h0 x y z).2.1
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, D.π₂_zero,
      LinearMap.mulAssociator_apply] at h ⊢
    rw [← h]; abel
  · have h := (h0 x y z).2.2
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, D.π₁_zero, D.π₂_zero] at h
    exact h

/-- Constant (undeformed) $1$-parameter formal deformation of a compatible pre-Lie pair
`(mul₁, mul₂)` with vanishing higher-order terms `π₁^n = 0`, `π₂^n = 0` for `n ≥ 1`. -/
@[expose] def constFormalDeformation (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g)
    (h : IsCompatiblePreLie mul₁ mul₂) : FormalDeformation mul₁ mul₂ where
  π₁ n := if n = 0 then mul₁ else 0
  π₂ n := if n = 0 then mul₂ else 0
  π₁_zero := rfl
  π₂_zero := rfl
  isCompatiblePreLie := by
    rw [isCompatiblePreLie_formalBilinMul_iff]
    intro n x y z
    by_cases hn : n = 0
    · subst hn
      refine ⟨?_, ?_, ?_⟩
      · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ↓reduceIte]
        have ha := sub_eq_zero.mpr (h.isLeftSymmetric_left x y z)
        simp only [LinearMap.mulAssociator_apply] at ha
        rw [← ha]; abel
      · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ↓reduceIte]
        have ha := sub_eq_zero.mpr (h.isLeftSymmetric_right x y z)
        simp only [LinearMap.mulAssociator_apply] at ha
        rw [← ha]; abel
      · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ↓reduceIte]
        exact h.compat_apply x y z
    · refine ⟨Finset.sum_eq_zero fun p hp ↦ ?_, Finset.sum_eq_zero fun p hp ↦ ?_,
        Finset.sum_eq_zero fun p hp ↦ ?_⟩
      · rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · simp [hp1, show p.2 ≠ 0 by omega]
        · simp [hp1]
      · rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · simp [hp1, show p.2 ≠ 0 by omega]
        · simp [hp1]
      · rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · simp [hp1, show p.2 ≠ 0 by omega]
        · simp [hp1]

@[simp]
theorem constFormalDeformation_π₁ {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) (n : ℕ) :
    (constFormalDeformation mul₁ mul₂ h).π₁ n = if n = 0 then mul₁ else 0 :=
  rfl

@[simp]
theorem constFormalDeformation_π₂ {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) (n : ℕ) :
    (constFormalDeformation mul₁ mul₂ h).π₂ n = if n = 0 then mul₂ else 0 :=
  rfl

private lemma sum_antidiagonal_split_ends {M : Type*} [AddCommGroup M] (f : ℕ → ℕ → M)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Finset.antidiagonal n, f p.1 p.2) =
      f 0 n + f n 0 + ∑ i ∈ Finset.Ico 1 n, f i (n - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f (m + 1), Finset.sum_range_succ,
    Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.add_sub_add_right, Nat.add_comm 1]
  abel

/-- First lower-order deformation cocycle equation (`\eqref{n-sum-cocycle-1}`): for `n ≥ 1`, the
sum over `0 < i, n - i ≤ n - 1` of the `π₁` associator terms equals `-[π₁, π₁^n]^{MN}`. -/
theorem FormalDeformation.cocycle_eq_one {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) {n : ℕ} (hn : 1 ≤ n) (x y z : g) :
    (∑ i ∈ Finset.Ico 1 n,
      (D.π₁ i (D.π₁ (n - i) x y) z - D.π₁ i x (D.π₁ (n - i) y z) -
        D.π₁ i (D.π₁ (n - i) y x) z + D.π₁ i y (D.π₁ (n - i) x z))) =
      -(mul₁ (D.π₁ n x y) z + D.π₁ n (mul₁ x y) z - mul₁ x (D.π₁ n y z) -
        D.π₁ n x (mul₁ y z) - mul₁ (D.π₁ n y x) z - D.π₁ n (mul₁ y x) z +
        mul₁ y (D.π₁ n x z) + D.π₁ n y (mul₁ x z)) := by
  have hall := (isCompatiblePreLie_formalBilinMul_iff.mp D.isCompatiblePreLie n x y z).1
  rw [sum_antidiagonal_split_ends (fun i j ↦
    D.π₁ i (D.π₁ j x y) z - D.π₁ i x (D.π₁ j y z) -
      D.π₁ i (D.π₁ j y x) z + D.π₁ i y (D.π₁ j x z)) hn] at hall
  simp only [D.π₁_zero] at hall
  apply eq_of_sub_eq_zero
  rw [← hall]
  abel

/-- Second lower-order deformation cocycle equation (`\eqref{n-sum-cocycle-2}`): for `n ≥ 1`, the
sum over `0 < i, n - i ≤ n - 1` of the `π₂` associator terms equals `-[π₂, π₂^n]^{MN}`. -/
theorem FormalDeformation.cocycle_eq_two {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) {n : ℕ} (hn : 1 ≤ n) (x y z : g) :
    (∑ i ∈ Finset.Ico 1 n,
      (D.π₂ i (D.π₂ (n - i) x y) z - D.π₂ i x (D.π₂ (n - i) y z) -
        D.π₂ i (D.π₂ (n - i) y x) z + D.π₂ i y (D.π₂ (n - i) x z))) =
      -(mul₂ (D.π₂ n x y) z + D.π₂ n (mul₂ x y) z - mul₂ x (D.π₂ n y z) -
        D.π₂ n x (mul₂ y z) - mul₂ (D.π₂ n y x) z - D.π₂ n (mul₂ y x) z +
        mul₂ y (D.π₂ n x z) + D.π₂ n y (mul₂ x z)) := by
  have hall := (isCompatiblePreLie_formalBilinMul_iff.mp D.isCompatiblePreLie n x y z).2.1
  rw [sum_antidiagonal_split_ends (fun i j ↦
    D.π₂ i (D.π₂ j x y) z - D.π₂ i x (D.π₂ j y z) -
      D.π₂ i (D.π₂ j y x) z + D.π₂ i y (D.π₂ j x z)) hn] at hall
  simp only [D.π₂_zero] at hall
  apply eq_of_sub_eq_zero
  rw [← hall]
  abel

/-- Mixed lower-order deformation cocycle equation (`\eqref{n-sum-cocycle-3}`): for `n ≥ 1`, the
sum over `0 < i, n - i ≤ n - 1` of the mixed `(π₁, π₂)` terms equals
`-([π₁, π₂^n]^{MN} + [π₂, π₁^n]^{MN})`. -/
theorem FormalDeformation.cocycle_eq_compat {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) {n : ℕ} (hn : 1 ≤ n) (x y z : g) :
    (∑ i ∈ Finset.Ico 1 n,
      (D.π₁ i (D.π₂ (n - i) x y) z + D.π₂ (n - i) (D.π₁ i x y) z -
        D.π₁ i x (D.π₂ (n - i) y z) - D.π₂ (n - i) x (D.π₁ i y z) -
        D.π₁ i (D.π₂ (n - i) y x) z - D.π₂ (n - i) (D.π₁ i y x) z +
        D.π₁ i y (D.π₂ (n - i) x z) + D.π₂ (n - i) y (D.π₁ i x z))) =
      -((mul₁ (D.π₂ n x y) z + D.π₂ n (mul₁ x y) z - mul₁ x (D.π₂ n y z) -
          D.π₂ n x (mul₁ y z) - mul₁ (D.π₂ n y x) z - D.π₂ n (mul₁ y x) z +
          mul₁ y (D.π₂ n x z) + D.π₂ n y (mul₁ x z)) +
        (mul₂ (D.π₁ n x y) z + D.π₁ n (mul₂ x y) z - mul₂ x (D.π₁ n y z) -
          D.π₁ n x (mul₂ y z) - mul₂ (D.π₁ n y x) z - D.π₁ n (mul₂ y x) z +
          mul₂ y (D.π₁ n x z) + D.π₁ n y (mul₂ x z))) := by
  have hall := (isCompatiblePreLie_formalBilinMul_iff.mp D.isCompatiblePreLie n x y z).2.2
  rw [sum_antidiagonal_split_ends (fun i j ↦
    D.π₁ i (D.π₂ j x y) z + D.π₂ j (D.π₁ i x y) z -
      D.π₁ i x (D.π₂ j y z) - D.π₂ j x (D.π₁ i y z) -
      D.π₁ i (D.π₂ j y x) z - D.π₂ j (D.π₁ i y x) z +
      D.π₁ i y (D.π₂ j x z) + D.π₂ j y (D.π₁ i x z)) hn] at hall
  simp only [D.π₁_zero, D.π₂_zero] at hall
  apply eq_of_sub_eq_zero
  rw [← hall]
  abel

/-- If all deformation terms below order `n ≥ 1` vanish, then `(π₁^n, π₂^n)` is a $2$-cocycle of
`(mul₁, mul₂)`. -/
theorem FormalDeformation.isCompatiblePreLieTwoCocycle_of_min {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) {n : ℕ} (hn : 1 ≤ n)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < n → D.π₁ k = 0 ∧ D.π₂ k = 0) :
    IsCompatiblePreLieTwoCocycle mul₁ mul₂ (D.π₁ n) (D.π₂ n) := by
  refine isCompatiblePreLieTwoCocycle_iff.mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have hc := D.cocycle_eq_one hn x y z
    have hsum :
        (∑ i ∈ Finset.Ico 1 n,
          (D.π₁ i (D.π₁ (n - i) x y) z - D.π₁ i x (D.π₁ (n - i) y z) -
            D.π₁ i (D.π₁ (n - i) y x) z + D.π₁ i y (D.π₁ (n - i) x z))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [(hmin i hi.1 hi.2).1]; simp
    rw [hsum] at hc
    exact neg_eq_zero.mp hc.symm
  · have hc := D.cocycle_eq_two hn x y z
    have hsum :
        (∑ i ∈ Finset.Ico 1 n,
          (D.π₂ i (D.π₂ (n - i) x y) z - D.π₂ i x (D.π₂ (n - i) y z) -
            D.π₂ i (D.π₂ (n - i) y x) z + D.π₂ i y (D.π₂ (n - i) x z))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [(hmin i hi.1 hi.2).2]; simp
    rw [hsum] at hc
    exact neg_eq_zero.mp hc.symm
  · have hc := D.cocycle_eq_compat hn x y z
    have hsum :
        (∑ i ∈ Finset.Ico 1 n,
          (D.π₁ i (D.π₂ (n - i) x y) z + D.π₂ (n - i) (D.π₁ i x y) z -
            D.π₁ i x (D.π₂ (n - i) y z) - D.π₂ (n - i) x (D.π₁ i y z) -
            D.π₁ i (D.π₂ (n - i) y x) z - D.π₂ (n - i) (D.π₁ i y x) z +
            D.π₁ i y (D.π₂ (n - i) x z) + D.π₂ (n - i) y (D.π₁ i x z))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [(hmin i hi.1 hi.2).1]; simp
    rw [hsum] at hc
    exact neg_eq_zero.mp hc.symm

end PowerSeriesModule

end Papers.arxiv_2302_07178
