module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitheou, Sylvain Attan, Kinvi
   Kangni, "Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras",
   arXiv:2308.04203, https://arxiv.org/abs/2308.04203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04203.RotaBaxterLinearDef
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Formal Deformations of Hom-Jacobi-Jordan Algebras

Formalization of formal one-parameter deformations of Hom-Jacobi-Jordan algebras and formal
equivalences from Section 5.3 of Jules Anithéou, Sylvain Attan, and Kinvi Kangni,
*Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras* (`arXiv:2308.04203`).

## Main declarations

- `extendLinearPowerSeries`, `extendBilinearPowerSeries`: `K[[t]]`-linear and bilinear extensions.
- `FormalAlgDeformation`, `FormalAlgDeformation.toHomAlgebra`,
  `FormalAlgDeformation.isCommutative_toHomAlgebra`,
  `FormalAlgDeformation.homJacobian_toHomAlgebra_eq_zero`, `FormalAlgDeformation.trivial`,
  `FormalAlgDeformation.constant`, `FormalAlgDeformation.first_mem_cocycleTwo`: formal algebra
  deformations and their `K[[t]]`-Hom-algebra structure.
- `FormalAlgDeformationEquiv`, `AreEquivalentFormalAlgDeformations`,
  `IsTrivialFormalAlgDeformation`, `FormalAlgDeformationEquiv.first_sub_mem_coboundary`: formal
  equivalence and cohomologous linear terms in `H^2_{ad_{-1}}(A, A)`.

All proofs in this file are complete under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_04203

section PowerSeriesExtensions

variable {K : Type*} [Field K]

/-- Extract the `n`-th coefficient of a formal power series with values in `A`. -/
noncomputable def seriesCoeff {A : Type*} (n : ℕ) (x : PowerSeries A) : A := x (Finsupp.single () n)

@[simp, grind =] theorem seriesCoeff_mk {A : Type*} (n : ℕ) (f : ℕ → A) :
    seriesCoeff n (PowerSeries.mk f) = f n := congrArg f Finsupp.single_eq_same

theorem powerSeries_ext {A : Type*} {x y : PowerSeries A}
    (h : ∀ n : ℕ, seriesCoeff n x = seriesCoeff n y) : x = y := by
  funext s
  rw [Finsupp.unique_single s]; exact h (s default)

variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

@[simp] theorem seriesCoeff_zero (n : ℕ) : seriesCoeff n (0 : PowerSeries A) = 0 := rfl
@[simp] theorem seriesCoeff_add (n : ℕ) (x y : PowerSeries A) :
    seriesCoeff n (x + y) = seriesCoeff n x + seriesCoeff n y := rfl
@[simp] theorem seriesCoeff_neg (n : ℕ) (x : PowerSeries A) :
    seriesCoeff n (-x) = -seriesCoeff n x := rfl
@[simp] theorem seriesCoeff_sub (n : ℕ) (x y : PowerSeries A) :
    seriesCoeff n (x - y) = seriesCoeff n x - seriesCoeff n y := rfl

private def sumRange2 {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → M) : M :=
  ∑ i ∈ Finset.range (s + 1), f i (s - i)
private def sumRange3 {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → ℕ → M) : M :=
  sumRange2 s (fun i r ↦ sumRange2 r (fun b c ↦ f i b c))
private def sumRange4 {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) : M :=
  sumRange2 s (fun a r ↦ sumRange3 r (fun b c d ↦ f a b c d))

private theorem sumRange2_congr {M : Type*} [AddCommMonoid M] (s : ℕ) {f g : ℕ → ℕ → M}
    (h : ∀ i ∈ Finset.range (s + 1), f i (s - i) = g i (s - i)) :
    sumRange2 s f = sumRange2 s g :=
  Finset.sum_congr rfl h

private theorem sumRange3_congr {M : Type*} [AddCommMonoid M] (s : ℕ) {f g : ℕ → ℕ → ℕ → M}
    (h : ∀ i ∈ Finset.range (s + 1), ∀ j ∈ Finset.range (s - i + 1),
      f i j (s - i - j) = g i j (s - i - j)) :
    sumRange3 s f = sumRange3 s g :=
  sumRange2_congr s fun i hi ↦ sumRange2_congr (s - i) fun j hj ↦ h i hi j hj

private theorem sumRange3_eq {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ → ℕ → ℕ → M) :
    sumRange3 s g =
      ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (s + 1 - i), g i j (s - i - j) := by
  dsimp only [sumRange3, sumRange2]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [show s - i + 1 = s + 1 - i by omega]

private theorem sum_antidiagonal_eq_sumRange2 {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → M) : (∑ ij ∈ Finset.antidiagonal n, f ij.1 ij.2) = sumRange2 n f := by
  simp only [sumRange2]
  refine Finset.sum_bij (fun ij _ ↦ ij.1)
    (fun ij hij ↦ Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hij; omega))
    (fun ij₁ hij₁ ij₂ hij₂ h ↦ by
      have h1 := Finset.mem_antidiagonal.mp hij₁; have h2 := Finset.mem_antidiagonal.mp hij₂
      ext <;> [exact h; omega])
    (fun i hi ↦ ⟨(i, n - i), Finset.mem_antidiagonal.mpr (by rw [Finset.mem_range] at hi; omega),
      rfl⟩)
    (fun ij hij ↦ by have h1 := Finset.mem_antidiagonal.mp hij; rw [show ij.2 = n - ij.1 by omega])

private theorem sumRange2_assoc_left {M : Type*} [AddCommMonoid M] (s : ℕ)
    (g : ℕ → ℕ → ℕ → M) :
    sumRange2 s (fun u k ↦ sumRange2 u (fun i b ↦ g i b k)) = sumRange3 s g := by
  rw [sumRange3_eq]; simp only [sumRange2, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; exact ⟨by omega, by omega⟩)
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      rcases p₁ with ⟨u₁, i₁⟩; rcases p₂ with ⟨u₂, i₂⟩
      have hi : i₁ = i₂ := congrArg Sigma.fst h
      have hb : u₁ - i₁ = u₂ - i₂ := congrArg Sigma.snd h
      simp only at hp₁ hp₂
      have hu : u₁ = u₂ := by omega
      subst hu hi; rfl)
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact ⟨⟨q.1 + q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
        by ext <;> simp⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rw [show s - p.1 = s - p.2 - (p.1 - p.2) by omega])

private theorem sumRange2_swap {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → ℕ → M) :
    sumRange2 s (fun i j ↦ f i j) = sumRange2 s (fun j i ↦ f i j) := by
  simp only [sumRange2]
  refine Finset.sum_bij (fun i _ ↦ s - i)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨s - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
      by rw [Finset.mem_range] at hj; omega⟩)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Nat.sub_sub_self (by omega)])

private theorem sumRange3_swap_12 {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ → ℕ → ℕ → M) :
    sumRange3 s (fun i j k ↦ g i j k) = sumRange3 s (fun j i k ↦ g i j k) := by
  rw [← sumRange2_assoc_left s (fun i j k ↦ g i j k),
    ← sumRange2_assoc_left s (fun j i k ↦ g i j k)]
  exact Finset.sum_congr rfl fun u _ ↦ sumRange2_swap u (fun i j ↦ g i j (s - u))

private theorem sumRange3_swap_23 {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ → ℕ → ℕ → M) :
    sumRange3 s (fun i j k ↦ g i j k) = sumRange3 s (fun i k j ↦ g i j k) := by
  dsimp only [sumRange3, sumRange2]
  exact Finset.sum_congr rfl fun i _ ↦ sumRange2_swap (s - i) (fun j k ↦ g i j k)

private theorem sumRange3_assoc_left {M : Type*} [AddCommMonoid M] (s : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → M) :
    sumRange2 s (fun i k ↦ sumRange3 i (fun a b c ↦ g a b c k)) = sumRange4 s g := by
  dsimp only [sumRange4, sumRange3]
  exact (sumRange2_assoc_left (M := M) s
    (fun i r k ↦ sumRange2 r fun b c ↦ g i b c k)).trans
      (sumRange2_congr s fun a _ ↦ sumRange2_assoc_left (M := M) (s - a) (fun b c d ↦ g a b c d))

private theorem antidiagonal_assoc_sum {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : ℕ → ℕ → ℕ → M) :
    (∑ ij ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal ij.1, g ab.1 ab.2 ij.2) =
      ∑ ac ∈ Finset.antidiagonal n, ∑ bd ∈ Finset.antidiagonal ac.2, g ac.1 bd.1 bd.2 := by
  have hL : (∑ ij ∈ Finset.antidiagonal n, ∑ ab ∈ Finset.antidiagonal ij.1, g ab.1 ab.2 ij.2) =
      sumRange2 n fun u k ↦ sumRange2 u fun i b ↦ g i b k :=
    (sum_antidiagonal_eq_sumRange2 (M := M) n
      (fun u k ↦ ∑ ab ∈ Finset.antidiagonal u, g ab.1 ab.2 k)).trans
      (sumRange2_congr n fun u _ ↦
        sum_antidiagonal_eq_sumRange2 (M := M) u (fun i b ↦ g i b (n - u)))
  have hR : (∑ ac ∈ Finset.antidiagonal n, ∑ bd ∈ Finset.antidiagonal ac.2, g ac.1 bd.1 bd.2) =
      sumRange3 n g :=
    (sum_antidiagonal_eq_sumRange2 (M := M) n
      (fun a r ↦ ∑ bd ∈ Finset.antidiagonal r, g a bd.1 bd.2)).trans
      (sumRange2_congr n fun a _ ↦ sum_antidiagonal_eq_sumRange2 (M := M) (n - a) (g a))
  rw [hL, hR]
  exact sumRange2_assoc_left (M := M) n g

private theorem sum_range_split_ends {M : Type*} [AddCommMonoid M] (r : ℕ) (hr : 1 ≤ r)
    (f : ℕ → M) (hmid : ∀ k : ℕ, 1 ≤ k → k < r → f k = 0) :
    (∑ i ∈ Finset.range (r + 1), f i) = f 0 + f r := by
  have hrange : Finset.range (r + 1) = Finset.range ((r - 1) + 1 + 1) := by congr 1; omega
  rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ']
  have hm : (∑ k ∈ Finset.range (r - 1), f (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; exact hmid (k + 1) (by omega) (by omega)
  rw [hm, zero_add, Nat.sub_add_cancel hr, add_comm]

end PowerSeriesExtensions

section PSModule

/-- Scalar multiplication of a formal power series in `A[[t]]` by a series in `K[[t]]`. -/
noncomputable def psSmul (K A : Type*) [Field K] [AddCommGroup A] [Module K A]
    (r : PowerSeries K) (x : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n ↦
    ∑ ij ∈ Finset.antidiagonal n, PowerSeries.coeff ij.1 r • seriesCoeff ij.2 x

/-- The `K[[t]]`-module structure on formal power series `A[[t]]` induced by `psSmul`. -/
@[instance_reducible]
noncomputable def psModule (K A : Type*) [Field K] [AddCommGroup A] [Module K A] :
    Module (PowerSeries K) (PowerSeries A) where
  smul := psSmul K A
  one_smul x := powerSeries_ext fun n ↦ by
    change seriesCoeff n (psSmul K A 1 x) = seriesCoeff n x
    simp only [psSmul, seriesCoeff_mk]
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro ij hij hne
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr, zero_smul]
      intro h0; exfalso; apply hne
      rcases ij with ⟨a, b⟩; simp only [Finset.mem_antidiagonal] at hij; simp only at h0
      subst h0; simp only [zero_add] at hij; subst hij; rfl
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hmem
  mul_smul r₁ r₂ x := powerSeries_ext fun n ↦ by
    change seriesCoeff n (psSmul K A (r₁ * r₂) x) = seriesCoeff n (psSmul K A r₁ (psSmul K A r₂ x))
    simp only [psSmul, seriesCoeff_mk, PowerSeries.coeff_mul, Finset.sum_smul, Finset.smul_sum,
      mul_smul]
    exact antidiagonal_assoc_sum (M := A) n
      (fun a b c ↦ PowerSeries.coeff a r₁ • PowerSeries.coeff b r₂ • seriesCoeff c x)
  smul_zero r := powerSeries_ext fun n ↦ by
    change seriesCoeff n (psSmul K A r 0) = seriesCoeff n 0; simp [psSmul]
  smul_add r x y := powerSeries_ext fun n ↦ by
    change seriesCoeff n (psSmul K A r (x + y)) = seriesCoeff n (psSmul K A r x + psSmul K A r y)
    simp [psSmul, smul_add, Finset.sum_add_distrib]
  add_smul r₁ r₂ x := powerSeries_ext fun n ↦ by
    change seriesCoeff n (psSmul K A (r₁ + r₂) x) =
      seriesCoeff n (psSmul K A r₁ x + psSmul K A r₂ x)
    simp [psSmul, add_smul, Finset.sum_add_distrib]
  zero_smul x := powerSeries_ext fun n ↦ by
    change seriesCoeff n (psSmul K A 0 x) = seriesCoeff n 0; simp [psSmul]

private theorem seriesCoeff_smul_ps {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (n : ℕ) (r : PowerSeries K) (x : PowerSeries A) :
    seriesCoeff n (@HSMul.hSMul _ _ _ (@instHSMul _ _ (psModule K A).toSMul) r x) =
      ∑ ij ∈ Finset.antidiagonal n, PowerSeries.coeff ij.1 r • seriesCoeff ij.2 x := by
  change seriesCoeff n (psSmul K A r x) = _
  exact seriesCoeff_mk n _

end PSModule

section PowerSeriesLinear

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The `K[[t]]`-linear extension of a `K`-linear map `f : A →ₗ[K] V` to formal power series. -/
noncomputable def extendLinearPowerSeries (f : A →ₗ[K] V) (x : PowerSeries A) : PowerSeries V :=
  PowerSeries.mk fun n ↦ f (seriesCoeff n x)

@[simp, grind =] theorem extendLinearPowerSeries_apply_coeff (f : A →ₗ[K] V) (x : PowerSeries A)
    (n : ℕ) : seriesCoeff n (extendLinearPowerSeries f x) = f (seriesCoeff n x) :=
  seriesCoeff_mk n _

/-- The `K[[t]]`-bilinear extension of a `K`-bilinear map `B : A →ₗ[K] A →ₗ[K] V` to formal
power series. -/
noncomputable def extendBilinearPowerSeries (B : A →ₗ[K] A →ₗ[K] V)
    (x y : PowerSeries A) : PowerSeries V :=
  PowerSeries.mk fun s ↦
    ∑ ij ∈ Finset.antidiagonal s, B (seriesCoeff ij.1 x) (seriesCoeff ij.2 y)

@[simp, grind =] theorem extendBilinearPowerSeries_apply_coeff (B : A →ₗ[K] A →ₗ[K] V)
    (x y : PowerSeries A) (s : ℕ) :
    seriesCoeff s (extendBilinearPowerSeries B x y) =
      ∑ ij ∈ Finset.antidiagonal s, B (seriesCoeff ij.1 x) (seriesCoeff ij.2 y) :=
  seriesCoeff_mk s _

end PowerSeriesLinear

/-! ### Formal Deformations of Hom-Jacobi-Jordan Algebras -/

section FormalAlgDeformation

attribute [local instance] psModule

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]

/-- A **one-parameter formal deformation** `μ_t = ∑_{i ≥ 0} μ_i t^i` of a multiplicative
Hom-algebra `H = (A, *, α)` over `K`. -/
structure FormalAlgDeformation (H : HomAlgebra K A) where
  /-- The degree-`i` bilinear coefficient map `μ_i : A × A → A`. -/
  mul : ℕ → A →ₗ[K] A →ₗ[K] A
  mul_zero : mul 0 = H.mul
  map_twist' : ∀ (i : ℕ) (x y : A), mul i (H.twist x) (H.twist y) = H.twist (mul i x y)
  mul_comm' : ∀ (i : ℕ) (x y : A), mul i x y = mul i y x
  deform_eq' : ∀ (s : ℕ) (x y z : A),
    ∑ i ∈ Finset.range (s + 1),
      (mul i (mul (s - i) x y) (H.twist z) +
        mul i (mul (s - i) y z) (H.twist x) +
        mul i (mul (s - i) z x) (H.twist y)) = 0

/-- A formal deformation `μ_t` has order `k` if `μ_i = 0` for all `i > k` (Definition 5.17). -/
def FormalAlgDeformation.isOrder {H : HomAlgebra K A} (μ : FormalAlgDeformation H) (k : ℕ) : Prop :=
  ∀ i > k, μ.mul i = 0

/-- An infinitesimal deformation is a formal deformation of order `1`. -/
def FormalAlgDeformation.isInfinitesimal {H : HomAlgebra K A} (μ : FormalAlgDeformation H) : Prop :=
  μ.isOrder 1

/-- The multiplicative Hom-algebra `(A[[t]], μ_t, α)` over `K[[t]]` associated to a formal
deformation `μ` of `H`. -/
noncomputable def FormalAlgDeformation.toHomAlgebra {H : HomAlgebra K A}
    (μ : FormalAlgDeformation H) : HomAlgebra (PowerSeries K) (PowerSeries A) where
  twist :=
    { toFun := extendLinearPowerSeries H.twist
      map_add' := fun _ _ ↦ powerSeries_ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ powerSeries_ext fun _ ↦ by
        simp only [extendLinearPowerSeries_apply_coeff, seriesCoeff_smul_ps,
          RingHom.id_apply, map_sum, map_smul] }
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ PowerSeries.mk fun s ↦
            ∑ i ∈ Finset.range (s + 1),
              seriesCoeff (s - i) (extendBilinearPowerSeries (μ.mul i) x y)
          map_add' := fun _ _ ↦ powerSeries_ext fun _ ↦ by simp [map_add, Finset.sum_add_distrib]
          map_smul' := fun c y ↦ powerSeries_ext fun s ↦ by
            simp only [seriesCoeff_mk, extendBilinearPowerSeries_apply_coeff, map_sum, map_smul,
              seriesCoeff_smul_ps, RingHom.id_apply, Finset.smul_sum]
            have hL : (∑ i ∈ Finset.range (s + 1),
                  ∑ ab ∈ Finset.antidiagonal (s - i),
                    ∑ pq ∈ Finset.antidiagonal ab.2,
                      PowerSeries.coeff pq.1 c •
                        μ.mul i (seriesCoeff ab.1 x) (seriesCoeff pq.2 y)) =
                sumRange3 s fun i a q ↦ sumRange2 q fun u v ↦
                  PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y) := by
              have h1 : ∀ i : ℕ, (∑ ab ∈ Finset.antidiagonal (s - i),
                    ∑ pq ∈ Finset.antidiagonal ab.2,
                      PowerSeries.coeff pq.1 c •
                        μ.mul i (seriesCoeff ab.1 x) (seriesCoeff pq.2 y)) =
                  sumRange2 (s - i) fun a q ↦ sumRange2 q fun u v ↦
                    PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y) := fun i ↦
                ((sum_antidiagonal_eq_sumRange2 (M := A) (s - i)
                  (fun u r ↦ ∑ pq ∈ Finset.antidiagonal r,
                    PowerSeries.coeff pq.1 c •
                      μ.mul i (seriesCoeff u x) (seriesCoeff pq.2 y))).trans
                  (sumRange2_congr (s - i) fun u _ ↦
                    sum_antidiagonal_eq_sumRange2 (M := A) (s - i - u)
                      (fun a v ↦ PowerSeries.coeff a c •
                        μ.mul i (seriesCoeff u x) (seriesCoeff v y)))).trans
                  (sumRange3_swap_12 (M := A) (s - i) (fun u a v ↦
                    PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y)))
              rw [Finset.sum_congr rfl fun i _ ↦ h1 i]; rfl
            have hR : (∑ ac ∈ Finset.antidiagonal s,
                  ∑ i ∈ Finset.range (ac.2 + 1),
                    ∑ ab ∈ Finset.antidiagonal (ac.2 - i),
                      PowerSeries.coeff ac.1 c •
                        μ.mul i (seriesCoeff ab.1 x) (seriesCoeff ab.2 y)) =
                sumRange3 s fun a i q ↦ sumRange2 q fun u v ↦
                  PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y) := by
              rw [sum_antidiagonal_eq_sumRange2 (M := A) s
                (fun a m ↦ ∑ i ∈ Finset.range (m + 1),
                  ∑ ab ∈ Finset.antidiagonal (m - i),
                    PowerSeries.coeff a c •
                      μ.mul i (seriesCoeff ab.1 x) (seriesCoeff ab.2 y))]
              refine sumRange2_congr s fun a _ ↦ ?_
              dsimp only
              change sumRange2 (s - a) (fun i r ↦ ∑ ab ∈ Finset.antidiagonal r,
                PowerSeries.coeff a c • μ.mul i (seriesCoeff ab.1 x) (seriesCoeff ab.2 y)) =
                sumRange2 (s - a) (fun i q ↦ sumRange2 q fun u v ↦
                  PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y))
              exact sumRange2_congr (s - a) fun i _ ↦
                sum_antidiagonal_eq_sumRange2 (M := A) (s - a - i)
                  (fun u v ↦ PowerSeries.coeff a c •
                    μ.mul i (seriesCoeff u x) (seriesCoeff v y))
            rw [hL, hR]
            exact sumRange3_swap_12 (M := A) s
              (fun i a q ↦ sumRange2 q fun u v ↦
                PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y)) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ powerSeries_ext fun _ ↦ by
        simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ powerSeries_ext fun s ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.sum_apply,
          RingHom.id_apply, seriesCoeff_mk, extendBilinearPowerSeries_apply_coeff, map_sum,
          map_smul, seriesCoeff_smul_ps, Finset.smul_sum]
        have hL : (∑ i ∈ Finset.range (s + 1),
              ∑ ab ∈ Finset.antidiagonal (s - i),
                ∑ pq ∈ Finset.antidiagonal ab.1,
                  PowerSeries.coeff pq.1 c • μ.mul i (seriesCoeff pq.2 x) (seriesCoeff ab.2 y)) =
            sumRange3 s fun i a q ↦ sumRange2 q fun u v ↦
              PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y) := by
          have h1 : ∀ i : ℕ, (∑ ab ∈ Finset.antidiagonal (s - i),
                ∑ pq ∈ Finset.antidiagonal ab.1,
                  PowerSeries.coeff pq.1 c • μ.mul i (seriesCoeff pq.2 x) (seriesCoeff ab.2 y)) =
              sumRange2 (s - i) fun a q ↦ sumRange2 q fun u v ↦
                PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y) := fun i ↦
            (antidiagonal_assoc_sum (M := A) (s - i) (fun a u v ↦
              PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y))).trans
              ((sum_antidiagonal_eq_sumRange2 (M := A) (s - i)
                (fun a q ↦ ∑ bd ∈ Finset.antidiagonal q,
                  PowerSeries.coeff a c • μ.mul i (seriesCoeff bd.1 x) (seriesCoeff bd.2 y))).trans
                (sumRange2_congr (s - i) fun a _ ↦
                  sum_antidiagonal_eq_sumRange2 (M := A) (s - i - a) (fun u v ↦
                    PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y))))
          rw [Finset.sum_congr rfl fun i _ ↦ h1 i]; rfl
        have hR : (∑ ac ∈ Finset.antidiagonal s,
              ∑ i ∈ Finset.range (ac.2 + 1),
                ∑ ab ∈ Finset.antidiagonal (ac.2 - i),
                  PowerSeries.coeff ac.1 c • μ.mul i (seriesCoeff ab.1 x) (seriesCoeff ab.2 y)) =
            sumRange3 s fun a i q ↦ sumRange2 q fun u v ↦
              PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y) := by
          rw [sum_antidiagonal_eq_sumRange2 (M := A) s
            (fun a m ↦ ∑ i ∈ Finset.range (m + 1),
              ∑ ab ∈ Finset.antidiagonal (m - i),
                PowerSeries.coeff a c • μ.mul i (seriesCoeff ab.1 x) (seriesCoeff ab.2 y))]
          refine sumRange2_congr s fun a _ ↦ ?_
          dsimp only
          change sumRange2 (s - a) (fun i r ↦ ∑ ab ∈ Finset.antidiagonal r,
            PowerSeries.coeff a c • μ.mul i (seriesCoeff ab.1 x) (seriesCoeff ab.2 y)) =
            sumRange2 (s - a) (fun i q ↦ sumRange2 q fun u v ↦
              PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y))
          exact sumRange2_congr (s - a) fun i _ ↦
            sum_antidiagonal_eq_sumRange2 (M := A) (s - a - i)
              (fun u v ↦ PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y))
        rw [hL, hR]
        exact sumRange3_swap_12 (M := A) s
          (fun i a q ↦ sumRange2 q fun u v ↦
            PowerSeries.coeff a c • μ.mul i (seriesCoeff u x) (seriesCoeff v y)) }
  map_mul' := fun x y ↦ by
    apply powerSeries_ext; intro s
    simp only [LinearMap.coe_mk, AddHom.coe_mk, extendLinearPowerSeries_apply_coeff, seriesCoeff_mk,
      extendBilinearPowerSeries_apply_coeff, map_sum, μ.map_twist']

@[simp, grind =] theorem FormalAlgDeformation.toHomAlgebra_mul_coeff {H : HomAlgebra K A}
    (μ : FormalAlgDeformation H) (x y : PowerSeries A) (s : ℕ) :
    seriesCoeff s (μ.toHomAlgebra.mul x y) =
      ∑ i ∈ Finset.range (s + 1),
        ∑ ab ∈ Finset.antidiagonal (s - i),
          μ.mul i (seriesCoeff ab.1 x) (seriesCoeff ab.2 y) := by
  simp only [FormalAlgDeformation.toHomAlgebra, LinearMap.coe_mk, AddHom.coe_mk, seriesCoeff_mk,
    extendBilinearPowerSeries_apply_coeff]

@[simp, grind =] theorem FormalAlgDeformation.toHomAlgebra_twist_coeff {H : HomAlgebra K A}
    (μ : FormalAlgDeformation H) (x : PowerSeries A) (s : ℕ) :
    seriesCoeff s (μ.toHomAlgebra.twist x) = H.twist (seriesCoeff s x) := by
  simp only [FormalAlgDeformation.toHomAlgebra, LinearMap.coe_mk, AddHom.coe_mk,
    extendLinearPowerSeries_apply_coeff]

theorem FormalAlgDeformation.isCommutative_toHomAlgebra {H : HomAlgebra K A}
    (μ : FormalAlgDeformation H) : μ.toHomAlgebra.IsCommutative where
  mul_comm x y := powerSeries_ext fun s ↦ by
    simp only [FormalAlgDeformation.toHomAlgebra_mul_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_antidiagonal_eq_sumRange2 (M := A) (s - i)
        (fun a b ↦ μ.mul i (seriesCoeff a x) (seriesCoeff b y)),
      sum_antidiagonal_eq_sumRange2 (M := A) (s - i)
        (fun a b ↦ μ.mul i (seriesCoeff a y) (seriesCoeff b x)),
      sumRange2_swap]
    exact Finset.sum_congr rfl fun b _ ↦ μ.mul_comm' i _ _

private noncomputable def tripleSeriesTerm {H : HomAlgebra K A} (μ : FormalAlgDeformation H)
    (x y z : PowerSeries A) (s : ℕ) : A :=
  sumRange2 s fun i k ↦ sumRange4 k fun j a b c ↦
    μ.mul i (μ.mul j (seriesCoeff a x) (seriesCoeff b y)) (H.twist (seriesCoeff c z))

private theorem coeff_mul_mul_twist_eq_tripleSeriesTerm {H : HomAlgebra K A}
    (μ : FormalAlgDeformation H) (x y z : PowerSeries A) (s : ℕ) :
    seriesCoeff s (μ.toHomAlgebra.mul (μ.toHomAlgebra.mul x y) (μ.toHomAlgebra.twist z)) =
      tripleSeriesTerm μ x y z s := by
  let T := fun i j a b d ↦
    μ.mul i (μ.mul j (seriesCoeff a x) (seriesCoeff b y)) (H.twist (seriesCoeff d z))
  simp only [FormalAlgDeformation.toHomAlgebra_mul_coeff,
    FormalAlgDeformation.toHomAlgebra_twist_coeff, tripleSeriesTerm]
  have h1 : ∀ i : ℕ,
      (∑ ab ∈ Finset.antidiagonal (s - i),
        μ.mul i (∑ j ∈ Finset.range (ab.1 + 1),
          ∑ pq ∈ Finset.antidiagonal (ab.1 - j),
            μ.mul j (seriesCoeff pq.1 x) (seriesCoeff pq.2 y))
          (H.twist (seriesCoeff ab.2 z))) =
      sumRange2 (s - i) fun u d ↦ sumRange3 u fun j a b ↦ T i j a b d := fun i ↦ by
    rw [sum_antidiagonal_eq_sumRange2 (M := A) (s - i)
      (fun u d ↦ μ.mul i (∑ j ∈ Finset.range (u + 1),
        ∑ pq ∈ Finset.antidiagonal (u - j),
          μ.mul j (seriesCoeff pq.1 x) (seriesCoeff pq.2 y))
        (H.twist (seriesCoeff d z)))]
    refine sumRange2_congr (s - i) fun u _ ↦ ?_
    simp only [sumRange3, sumRange2, map_sum, LinearMap.sum_apply, T]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_antidiagonal_eq_sumRange2 (M := A) (u - j)
      (fun a b ↦ μ.mul i (μ.mul j (seriesCoeff a x) (seriesCoeff b y))
        (H.twist (seriesCoeff (s - i - u) z)))]; rfl
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
  change sumRange2 s (fun i r ↦ sumRange2 r fun u d ↦ sumRange3 u fun j a b ↦ T i j a b d) = _
  refine sumRange2_congr (M := A) s fun i _ ↦ ?_
  exact sumRange3_assoc_left (M := A) (s - i) (fun j a b d ↦ T i j a b d)

private theorem sumRange4_rotate_left {M : Type*} [AddCommMonoid M] (k : ℕ)
    (G : ℕ → ℕ → ℕ → ℕ → M) :
    sumRange4 k (fun j a b c ↦ G j a b c) = sumRange4 k (fun a b c j ↦ G j a b c) := by
  change sumRange2 k (fun j m ↦ sumRange2 m fun a r ↦ sumRange2 r fun b c ↦ G j a b c) = _
  rw [sumRange2_swap k (fun j m ↦ sumRange2 m fun a r ↦ sumRange2 r fun b c ↦ G j a b c),
    sumRange2_assoc_left (M := M) k (fun a r j ↦ sumRange2 r fun b c ↦ G j a b c)]
  refine sumRange2_congr k fun a _ ↦ ?_
  exact sumRange2_assoc_left (M := M) (k - a) (fun b c j ↦ G j a b c)

private theorem sumRange_pull_three_out {M : Type*} [AddCommMonoid M] (s : ℕ)
    (H : ℕ → ℕ → ℕ → ℕ → ℕ → M) :
    sumRange2 s (fun i k ↦ sumRange4 k (fun a b c j ↦ H i j a b c)) =
      sumRange4 s (fun a b c d ↦ sumRange2 d (fun i j ↦ H i j a b c)) := by
  rw [sumRange2_swap s (fun i k ↦ sumRange4 k (fun a b c j ↦ H i j a b c))]
  change sumRange2 s (fun k i ↦ sumRange2 k fun a r ↦ sumRange3 r fun b c j ↦ H i j a b c) = _
  rw [sumRange2_assoc_left (M := M) s (fun a r i ↦ sumRange3 r fun b c j ↦ H i j a b c)]
  refine sumRange2_congr s fun a _ ↦ ?_
  change sumRange2 (s - a) (fun r i ↦ sumRange2 r fun b q ↦ sumRange2 q fun c j ↦ H i j a b c) = _
  rw [sumRange2_assoc_left (M := M) (s - a) (fun b q i ↦ sumRange2 q fun c j ↦ H i j a b c)]
  refine sumRange2_congr (s - a) fun b _ ↦ ?_
  rw [sumRange2_assoc_left (M := M) (s - a - b) (fun c j i ↦ H i j a b c)]
  refine sumRange2_congr (s - a - b) fun c _ ↦ ?_
  exact sumRange2_swap (s - a - b - c) (fun j i ↦ H i j a b c)

private theorem sumRange4_cycle_123 {M : Type*} [AddCommMonoid M] (s : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → M) :
    sumRange4 s (fun a b c d ↦ F a b c d) = sumRange4 s (fun b c a d ↦ F a b c d) := by
  change sumRange3 s (fun a b r ↦ sumRange2 r (fun c d ↦ F a b c d)) = _
  rw [sumRange3_swap_12 (M := M) s (fun a b r ↦ sumRange2 r (fun c d ↦ F a b c d))]
  change sumRange2 s (fun b m ↦ sumRange2 m (fun a r ↦ sumRange2 r (fun c d ↦ F a b c d))) = _
  refine sumRange2_congr s fun b _ ↦ ?_
  rw [sumRange2_swap (s - b) (fun a r ↦ sumRange2 r (fun c d ↦ F a b c d)),
    sumRange2_assoc_left (M := M) (s - b) (fun c d a ↦ F a b c d),
    sumRange3_swap_23 (M := M) (s - b) (fun c d a ↦ F a b c d)]

/-- The Hom-Jacobian of `μ.toHomAlgebra` vanishes identically over `K[[t]]`. -/
theorem FormalAlgDeformation.homJacobian_toHomAlgebra_eq_zero {H : HomAlgebra K A}
    (μ : FormalAlgDeformation H) (x y z : PowerSeries A) :
    μ.toHomAlgebra.mul (μ.toHomAlgebra.mul x y) (μ.toHomAlgebra.twist z) +
      μ.toHomAlgebra.mul (μ.toHomAlgebra.mul y z) (μ.toHomAlgebra.twist x) +
      μ.toHomAlgebra.mul (μ.toHomAlgebra.mul z x) (μ.toHomAlgebra.twist y) = 0 := by
  apply powerSeries_ext; intro s
  simp only [seriesCoeff_add, seriesCoeff_zero, coeff_mul_mul_twist_eq_tripleSeriesTerm]
  have hreord : ∀ (u v w : PowerSeries A), tripleSeriesTerm μ u v w s =
      sumRange4 s (fun a b c d ↦ sumRange2 d fun i j ↦
        μ.mul i (μ.mul j (seriesCoeff a u) (seriesCoeff b v))
          (H.twist (seriesCoeff c w))) := fun u v w ↦
    (sumRange2_congr s fun i _ ↦ sumRange4_rotate_left (s - i)
      (fun j a b c ↦ μ.mul i (μ.mul j (seriesCoeff a u) (seriesCoeff b v))
        (H.twist (seriesCoeff c w)))).trans
      (sumRange_pull_three_out s (fun i j a b c ↦
        μ.mul i (μ.mul j (seriesCoeff a u) (seriesCoeff b v))
          (H.twist (seriesCoeff c w))))
  have h2 : tripleSeriesTerm μ y z x s =
      sumRange4 s (fun c a b d ↦ sumRange2 d fun i j ↦
        μ.mul i (μ.mul j (seriesCoeff a y) (seriesCoeff b z))
          (H.twist (seriesCoeff c x))) :=
    (hreord y z x).trans
      ((sumRange4_cycle_123 s (fun a b c d ↦ sumRange2 d fun i j ↦
        μ.mul i (μ.mul j (seriesCoeff a y) (seriesCoeff b z))
          (H.twist (seriesCoeff c x)))).trans
        (sumRange4_cycle_123 s (fun a b c d ↦ sumRange2 d fun i j ↦
          μ.mul i (μ.mul j (seriesCoeff c y) (seriesCoeff a z))
            (H.twist (seriesCoeff b x)))))
  have h3 : tripleSeriesTerm μ z x y s =
      sumRange4 s (fun b c a d ↦ sumRange2 d fun i j ↦
        μ.mul i (μ.mul j (seriesCoeff a z) (seriesCoeff b x))
          (H.twist (seriesCoeff c y))) :=
    (hreord z x y).trans (sumRange4_cycle_123 s (fun a b c d ↦ sumRange2 d fun i j ↦
      μ.mul i (μ.mul j (seriesCoeff a z) (seriesCoeff b x))
        (H.twist (seriesCoeff c y))))
  rw [hreord x y z, h2, h3]
  simp only [sumRange4, sumRange3_eq, sumRange2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
    Finset.sum_eq_zero fun c _ ↦ ?_
  exact μ.deform_eq' (s - a - b - c) (seriesCoeff a x) (seriesCoeff b y) (seriesCoeff c z)

/-- The **trivial formal deformation** `μ_0 = H.mul`, `μ_{i+1} = 0` of a Hom-Jacobi-Jordan
algebra `H`. -/
def FormalAlgDeformation.trivial (H : HomAlgebra K A) [IsHomJacobiJordan H] :
    FormalAlgDeformation H where
  mul | 0 => H.mul | _ + 1 => 0
  mul_zero := rfl
  map_twist' | 0, x, y => (H.map_mul x y).symm | _ + 1, _, _ => by simp
  mul_comm' | 0, x, y => HomAlgebra.IsCommutative.mul_comm x y | _ + 1, _, _ => rfl
  deform_eq' s x y z := by
    cases s with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero]
      exact IsHomJacobiJordan.homJacobian_eq_zero x y z
    | succ s' =>
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      cases i with | zero => rw [show s' + 1 - 0 = s' + 1 by omega]; simp | succ _ => simp

theorem FormalAlgDeformation.trivial_isOrder_zero (H : HomAlgebra K A) [IsHomJacobiJordan H] :
    (FormalAlgDeformation.trivial H).isOrder 0 := by
  intro i hi; cases i with | zero => omega | succ _ => rfl

/-- The **constant formal deformation** `μ_i = H.mul` for all `i ≥ 0` of a Hom-Jacobi-Jordan
algebra `H`. -/
def FormalAlgDeformation.constant (H : HomAlgebra K A) [IsHomJacobiJordan H] :
    FormalAlgDeformation H where
  mul _ := H.mul; mul_zero := rfl
  map_twist' _ x y := (H.map_mul x y).symm
  mul_comm' _ x y := HomAlgebra.IsCommutative.mul_comm x y
  deform_eq' _ x y z := Finset.sum_eq_zero fun _ _ ↦ IsHomJacobiJordan.homJacobian_eq_zero x y z

private theorem twistZPow_negOne_twist_twice {H : HomAlgebra K A} [IsRegular H] (w : A) :
    IsRegular.twistZPow H (-1) (H.twist (H.twist w)) = H.twist w := by
  rw [← IsRegular.twistZPow_one H w, ← IsRegular.twistZPow_one H (IsRegular.twistZPow H 1 w),
    ← IsRegular.twistZPow_add, ← IsRegular.twistZPow_add]; norm_num

private theorem dCoboundary_adNegOne_two_apply {H : HomAlgebra K A} [IsRegular H]
    (ψ : A →ₗ[K] A →ₗ[K] A) (hψ : ∀ x y : A, ψ (H.twist x) (H.twist y) = H.twist (ψ x y))
    (x y z : A) :
    (dCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2
      (cochainOfBilinear H H.toHomModule ψ hψ)).1 ![x, y, z] =
    H.mul (H.twist x) (ψ y z) + H.mul (H.twist y) (ψ x z) + H.mul (H.twist z) (ψ x y) +
      ψ (H.mul x y) (H.twist z) + ψ (H.mul x z) (H.twist y) + ψ (H.mul y z) (H.twist x) := by
  rw [dCoboundary_apply, Fin.sum_univ_three]
  have huniv : (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [
    show Fin.removeNth (0 : Fin 3) ![x, y, z] = ![y, z] by ext i; fin_cases i <;> rfl,
    show Fin.removeNth (1 : Fin 3) ![x, y, z] = ![x, z] by ext i; fin_cases i <;> rfl,
    show Fin.removeNth (2 : Fin 3) ![x, y, z] = ![x, y] by ext i; fin_cases i <;> rfl,
    show insertMulTwist H ![x, y, z] 0 1 (by decide) = ![H.mul x y, H.twist z] by
      ext i; fin_cases i <;> rfl,
    show insertMulTwist H ![x, y, z] 0 2 (by decide) = ![H.mul x z, H.twist y] by
      ext i; fin_cases i <;> rfl,
    show insertMulTwist H ![x, y, z] 1 2 (by decide) = ![H.mul y z, H.twist x] by
      ext i; fin_cases i <;> rfl,
    HomModule.twistPow_succ_apply, HomModule.twistPow_one, alphaPowAdjointRep_apply,
    cochainOfBilinear_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, twistZPow_negOne_twist_twice]
  abel

/-- If `μ_k = 0` for all `1 ≤ k < r` (`r ≥ 1`), then the leading component `μ_r` is a
`2`-cocycle with respect to the `α^{-1}`-adjoint representation `ad_{-1}`. -/
theorem FormalAlgDeformation.lead_mem_cocycleTwo {H : HomAlgebra K A} [H.IsCommutative]
    [IsRegular H] (μ : FormalAlgDeformation H) (r : ℕ) (hr : 1 ≤ r)
    (hvan : ∀ k : ℕ, 1 ≤ k → k < r → μ.mul k = 0) :
    cochainOfBilinear H H.toHomModule (μ.mul r) (μ.map_twist' r) ∈
      HomCocycle H H.toHomModule (alphaPowAdjointRep H (-1)) 2 := by
  rw [mem_homCocycle_iff, Subtype.ext_iff, MultilinearMap.ext_iff]; intro v
  rw [show v = ![v 0, v 1, v 2] by ext i; fin_cases i <;> rfl, dCoboundary_adNegOne_two_apply]
  have hdef := μ.deform_eq' r (v 0) (v 1) (v 2)
  rw [sum_range_split_ends r hr _ fun k hk1 hkr ↦ by simp [hvan k hk1 hkr]] at hdef
  simp only [Nat.sub_zero, Nat.sub_self, μ.mul_zero] at hdef
  rw [HomAlgebra.IsCommutative.mul_comm (H.twist (v 0)) (μ.mul r (v 1) (v 2)),
    HomAlgebra.IsCommutative.mul_comm (H.twist (v 1)) (μ.mul r (v 0) (v 2)),
    HomAlgebra.IsCommutative.mul_comm (H.twist (v 2)) (μ.mul r (v 0) (v 1)),
    HomAlgebra.IsCommutative.mul_comm (v 0) (v 2),
    HomAlgebra.IsCommutative.mul_comm (v 1) (v 2)]
  calc H.mul (μ.mul r (v 1) (v 2)) (H.twist (v 0)) +
        H.mul (μ.mul r (v 0) (v 2)) (H.twist (v 1)) +
        H.mul (μ.mul r (v 0) (v 1)) (H.twist (v 2)) +
        μ.mul r (H.mul (v 0) (v 1)) (H.twist (v 2)) +
        μ.mul r (H.mul (v 2) (v 0)) (H.twist (v 1)) +
        μ.mul r (H.mul (v 2) (v 1)) (H.twist (v 0))
      = (H.mul (μ.mul r (v 0) (v 1)) (H.twist (v 2)) +
          H.mul (μ.mul r (v 1) (v 2)) (H.twist (v 0)) +
          H.mul (μ.mul r (v 2) (v 0)) (H.twist (v 1))) +
        (μ.mul r (H.mul (v 0) (v 1)) (H.twist (v 2)) +
          μ.mul r (H.mul (v 1) (v 2)) (H.twist (v 0)) +
          μ.mul r (H.mul (v 2) (v 0)) (H.twist (v 1))) := by
        rw [μ.mul_comm' r (v 0) (v 2), HomAlgebra.IsCommutative.mul_comm (v 2) (v 1)]; abel
    _ = 0 := hdef

/-- In particular, the linear term `μ_1` of any formal deformation of `H` is a `2`-cocycle with
respect to `ad_{-1}` (Section 5.3). -/
theorem FormalAlgDeformation.first_mem_cocycleTwo {H : HomAlgebra K A} [H.IsCommutative]
    [IsRegular H] (μ : FormalAlgDeformation H) :
    cochainOfBilinear H H.toHomModule (μ.mul 1) (μ.map_twist' 1) ∈
      HomCocycle H H.toHomModule (alphaPowAdjointRep H (-1)) 2 :=
  μ.lead_mem_cocycleTwo 1 le_rfl (fun _ h1 h2 ↦ by omega)

end FormalAlgDeformation

/-! ### Equivalence of Formal Deformations -/

section FormalEquivalenceAndRigidity

variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]

/-- A **formal equivalence** `Φ_t = ∑_{i ≥ 0} Φ_i t^i` between two formal deformations `μ` and
`μ'` of `H`, with `Φ_0 = id_A`, `Φ_i ∘ α = α ∘ Φ_i`, and `Φ_t(μ_t(x, y)) = μ'_t(Φ_t(x), Φ_t(y))`
(Definition 5.21). -/
structure FormalAlgDeformationEquiv (H : HomAlgebra K A)
    (μ μ' : FormalAlgDeformation H) where
  /-- The degree-`i` linear coefficient map `Φ_i : A → A` (with `Φ_0 = id_A`). -/
  toLinearMap : ℕ → A →ₗ[K] A
  toLinearMap_zero : toLinearMap 0 = LinearMap.id
  comm_twist' : ∀ i : ℕ, (toLinearMap i).comp H.twist = H.twist.comp (toLinearMap i)
  equiv_eq' : ∀ (s : ℕ) (x y : A),
    ∑ i ∈ Finset.range (s + 1), toLinearMap i (μ.mul (s - i) x y) =
      ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (s + 1 - i),
        μ'.mul j (toLinearMap i x) (toLinearMap (s - i - j) y)

/-- Reflexivity (`id_A`) of `FormalAlgDeformationEquiv`. -/
def FormalAlgDeformationEquiv.refl {H : HomAlgebra K A} (μ : FormalAlgDeformation H) :
    FormalAlgDeformationEquiv H μ μ where
  toLinearMap k := if k = 0 then LinearMap.id else 0; toLinearMap_zero := rfl
  comm_twist' k := by split_ifs <;> simp
  equiv_eq' s x y := by
    rw [Finset.sum_eq_single 0 (fun i _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h)]
    simp only [↓reduceIte, Nat.sub_zero, LinearMap.id_coe, id_eq]
    rw [Finset.sum_eq_single 0 (fun i _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h)]
    simp only [↓reduceIte, Nat.sub_zero, LinearMap.id_coe, id_eq]
    rw [Finset.sum_eq_single s (fun j hj h ↦ by
      rw [Finset.mem_range] at hj; simp [show s - j ≠ 0 by omega])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp

/-- Transitivity (composition `Ψ_t ∘ Φ_t`) of `FormalAlgDeformationEquiv`. -/
def FormalAlgDeformationEquiv.trans {H : HomAlgebra K A}
    {μ₁ μ₂ μ₃ : FormalAlgDeformation H}
    (Ψ : FormalAlgDeformationEquiv H μ₂ μ₃) (Φ : FormalAlgDeformationEquiv H μ₁ μ₂) :
    FormalAlgDeformationEquiv H μ₁ μ₃ where
  toLinearMap s := ∑ i ∈ Finset.range (s + 1), (Ψ.toLinearMap i).comp (Φ.toLinearMap (s - i))
  toLinearMap_zero := by simp [Ψ.toLinearMap_zero, Φ.toLinearMap_zero]
  comm_twist' s := by
    ext x; simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hΦ := DFunLike.congr_fun (Φ.comm_twist' (s - i)) x
    have hΨ := DFunLike.congr_fun (Ψ.comm_twist' i) (Φ.toLinearMap (s - i) x)
    simp only [LinearMap.comp_apply] at hΦ hΨ; rw [hΦ, hΨ]
  equiv_eq' s x y := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    let F := fun b c d e ↦ Ψ.toLinearMap b (μ₂.mul d (Φ.toLinearMap c x) (Φ.toLinearMap e y))
    change sumRange2 s (fun i k ↦
      sumRange2 i (fun b c ↦ Ψ.toLinearMap b (Φ.toLinearMap c (μ₁.mul k x y)))) =
      ∑ i ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (s + 1 - i),
        μ₃.mul j (sumRange2 i fun b c ↦ Ψ.toLinearMap b (Φ.toLinearMap c x))
          (sumRange2 (s - i - j) fun d e ↦ Ψ.toLinearMap d (Φ.toLinearMap e y))
    rw [← sumRange3_eq s (fun i j k ↦
      μ₃.mul j (sumRange2 i fun b c ↦ Ψ.toLinearMap b (Φ.toLinearMap c x))
        (sumRange2 k fun d e ↦ Ψ.toLinearMap d (Φ.toLinearMap e y)))]
    rw [sumRange2_assoc_left (M := A) s
      (fun b c k ↦ Ψ.toLinearMap b (Φ.toLinearMap c (μ₁.mul k x y)))]
    have h1 : (sumRange3 s fun b c k ↦ Ψ.toLinearMap b (Φ.toLinearMap c (μ₁.mul k x y))) =
        sumRange4 s F := by
      refine sumRange2_congr s fun b _ ↦ ?_
      change sumRange2 (s - b) (fun c k ↦ Ψ.toLinearMap b (Φ.toLinearMap c (μ₁.mul k x y))) =
        sumRange3 (s - b) (fun c d e ↦ F b c d e)
      simp only [sumRange2, ← map_sum]; rw [Φ.equiv_eq' (s - b) x y]
      simp only [sumRange3_eq, map_sum, F]
    have hperm : sumRange4 s F = sumRange3 s (fun c e t ↦ sumRange2 t fun b d ↦ F b c d e) := by
      have hs1 : sumRange4 s F = sumRange4 s (fun b c e d ↦ F b c d e) :=
        sumRange2_congr s fun b _ ↦ sumRange3_swap_23 (s - b) (fun c d e ↦ F b c d e)
      rw [hs1, ← sumRange3_assoc_left (M := A) s (fun b c e d ↦ F b c d e)]
      have hs2 : (sumRange2 s fun u d ↦ sumRange3 u (fun b c e ↦ F b c d e)) =
          sumRange2 s fun u d ↦ sumRange3 u (fun c e b ↦ F b c d e) :=
        sumRange2_congr s fun u _ ↦ by
          rw [sumRange3_swap_12 u (fun b c e ↦ F b c (s - u) e),
            sumRange3_swap_23 u (fun c b e ↦ F b c (s - u) e)]
      rw [hs2, sumRange3_assoc_left (M := A) s (fun c e b d ↦ F b c d e)]; rfl
    have h2 : (sumRange3 s fun c e t ↦ sumRange2 t fun b d ↦
          Ψ.toLinearMap b (μ₂.mul d (Φ.toLinearMap c x) (Φ.toLinearMap e y))) =
        sumRange3 s fun c e t ↦ sumRange3 t fun b j d ↦
          μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x)) (Ψ.toLinearMap d (Φ.toLinearMap e y)) := by
      change (sumRange2 s fun c r ↦ sumRange2 r fun e t ↦ sumRange2 t fun b d ↦
          Ψ.toLinearMap b (μ₂.mul d (Φ.toLinearMap c x) (Φ.toLinearMap e y))) =
        sumRange2 s fun c r ↦ sumRange2 r fun e t ↦ sumRange3 t fun b j d ↦
          μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x)) (Ψ.toLinearMap d (Φ.toLinearMap e y))
      refine sumRange2_congr s fun c _ ↦ sumRange2_congr (s - c) fun e _ ↦ ?_
      rw [sumRange3_eq]
      exact Ψ.equiv_eq' (s - c - e) (Φ.toLinearMap c x) (Φ.toLinearMap e y)
    rw [h1, hperm, h2]
    symm
    have hL_push : (sumRange3 s fun i j k ↦
          μ₃.mul j (sumRange2 i fun b c ↦ Ψ.toLinearMap b (Φ.toLinearMap c x))
            (sumRange2 k fun d e ↦ Ψ.toLinearMap d (Φ.toLinearMap e y))) =
        sumRange3 s fun i j k ↦ sumRange2 i fun b c ↦ sumRange2 k fun d e ↦
          μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x)) (Ψ.toLinearMap d (Φ.toLinearMap e y)) := by
      change (sumRange2 s fun i r ↦ sumRange2 r fun j k ↦
          μ₃.mul j (sumRange2 i fun b c ↦ Ψ.toLinearMap b (Φ.toLinearMap c x))
            (sumRange2 k fun d e ↦ Ψ.toLinearMap d (Φ.toLinearMap e y))) =
        sumRange2 s fun i r ↦ sumRange2 r fun j k ↦ sumRange2 i fun b c ↦ sumRange2 k fun d e ↦
          μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x)) (Ψ.toLinearMap d (Φ.toLinearMap e y))
      refine sumRange2_congr s fun i _ ↦ sumRange2_congr (s - i) fun j _ ↦ ?_
      dsimp only [sumRange2]; simp only [map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm]
    rw [hL_push]
    have hassoc2 := sumRange2_assoc_left (M := A) s
      (fun i j k ↦ sumRange2 i fun b c ↦ sumRange2 k fun d e ↦
        μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x)) (Ψ.toLinearMap d (Φ.toLinearMap e y)))
    have hstep_u : (sumRange2 s fun u k ↦ sumRange2 u fun i b ↦ sumRange2 i fun b_1 c ↦
          sumRange2 k fun d e ↦
            μ₃.mul b (Ψ.toLinearMap b_1 (Φ.toLinearMap c x))
              (Ψ.toLinearMap d (Φ.toLinearMap e y))) =
        sumRange2 s fun u k ↦ sumRange2 u fun c r ↦ sumRange2 r fun b_1 b ↦
          sumRange2 k fun d e ↦
            μ₃.mul b (Ψ.toLinearMap b_1 (Φ.toLinearMap c x))
              (Ψ.toLinearMap d (Φ.toLinearMap e y)) :=
      sumRange2_congr s fun u _ ↦
        (sumRange2_assoc_left (M := A) u (fun b_1 c b ↦
          sumRange2 (s - u) fun d e ↦
            μ₃.mul b (Ψ.toLinearMap b_1 (Φ.toLinearMap c x))
              (Ψ.toLinearMap d (Φ.toLinearMap e y)))).trans
          (sumRange3_swap_12 (M := A) u (fun b_1 c b ↦
            sumRange2 (s - u) fun d e ↦
              μ₃.mul b (Ψ.toLinearMap b_1 (Φ.toLinearMap c x))
                (Ψ.toLinearMap d (Φ.toLinearMap e y))))
    rw [← hassoc2, hstep_u]
    rw [sumRange2_assoc_left (M := A) s (fun c r k ↦ sumRange2 r fun b j ↦ sumRange2 k fun d e ↦
        μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x)) (Ψ.toLinearMap d (Φ.toLinearMap e y)))]
    refine sumRange2_congr s fun c _ ↦ ?_; dsimp only
    rw [sumRange2_swap (s - c) (fun r k ↦ sumRange2 r fun b j ↦ sumRange2 k fun d e ↦
          μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x)) (Ψ.toLinearMap d (Φ.toLinearMap e y))),
      show (sumRange2 (s - c) fun k r ↦ sumRange2 r fun b j ↦ sumRange2 k fun d e ↦
            μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x))
              (Ψ.toLinearMap d (Φ.toLinearMap e y))) =
          sumRange2 (s - c) fun k r ↦ sumRange2 k fun d e ↦ sumRange2 r fun b j ↦
            μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x))
              (Ψ.toLinearMap d (Φ.toLinearMap e y)) from
        Finset.sum_congr rfl fun k _ ↦ by simp only [sumRange2]; rw [Finset.sum_comm],
      sumRange2_assoc_left (M := A) (s - c) (fun d e r ↦ sumRange2 r fun b j ↦
        μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x)) (Ψ.toLinearMap d (Φ.toLinearMap e y))),
      sumRange3_swap_12, sumRange3_swap_23]
    refine sumRange2_congr (s - c) fun e _ ↦ ?_; dsimp only
    exact sumRange2_assoc_left (M := A) (s - c - e) (fun b j d ↦
      μ₃.mul j (Ψ.toLinearMap b (Φ.toLinearMap c x)) (Ψ.toLinearMap d (Φ.toLinearMap e y)))

@[simp, grind =] theorem FormalAlgDeformationEquiv.trans_toLinearMap {H : HomAlgebra K A}
    {μ₁ μ₂ μ₃ : FormalAlgDeformation H}
    (Ψ : FormalAlgDeformationEquiv H μ₂ μ₃) (Φ : FormalAlgDeformationEquiv H μ₁ μ₂) (s : ℕ) :
    (Ψ.trans Φ).toLinearMap s =
      ∑ i ∈ Finset.range (s + 1), (Ψ.toLinearMap i).comp (Φ.toLinearMap (s - i)) := rfl

/-- Two formal deformations `μ` and `μ'` of `H` are **equivalent** if there exists a formal
equivalence `Φ_t` between them. -/
def AreEquivalentFormalAlgDeformations (H : HomAlgebra K A)
    (μ μ' : FormalAlgDeformation H) : Prop :=
  Nonempty (FormalAlgDeformationEquiv H μ μ')

/-- A formal deformation `μ` of a Hom-Jacobi-Jordan algebra `H` is **trivial** if it is
equivalent to `FormalAlgDeformation.trivial H`. -/
def IsTrivialFormalAlgDeformation (H : HomAlgebra K A) [IsHomJacobiJordan H]
    (μ : FormalAlgDeformation H) : Prop :=
  AreEquivalentFormalAlgDeformations H μ (FormalAlgDeformation.trivial H)

private theorem deltaCoboundary_adNegOne_one_apply' {H : HomAlgebra K A} [H.IsCommutative]
    [IsRegular H] (N : A →ₗ[K] A) (hN : ∀ x : A, N (H.twist x) = H.twist (N x)) (x y : A) :
    (deltaCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 1
      (cochainOfLinearMap H H.toHomModule N hN)).1 ![x, y] =
    H.mul (N x) y + H.mul x (N y) - N (H.mul x y) := by
  rw [deltaCoboundary_apply, Fin.sum_univ_two]
  have huniv : (Finset.univ : Finset {p : Fin 2 × Fin 2 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩} := by decide
  rw [huniv, Finset.sum_singleton,
    show Fin.removeNth (0 : Fin 2) ![x, y] = ![y] by ext i; fin_cases i; rfl,
    show Fin.removeNth (1 : Fin 2) ![x, y] = ![x] by ext i; fin_cases i; rfl,
    show insertMulTwist H ![x, y] 0 1 (by decide) = ![H.mul x y] by ext i; fin_cases i; rfl]
  have hstep : ∀ w : A, IsRegular.twistZPow H (-1) (H.twist w) = w := fun w ↦ by
    rw [← IsRegular.twistZPow_one H w, ← IsRegular.twistZPow_add]; norm_num
  simp only [HomModule.twistPow_one, alphaPowAdjointRep_apply, cochainOfLinearMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hstep]
  rw [HomAlgebra.IsCommutative.mul_comm y (N x), add_comm (H.mul x (N y))]

/-- If `Φ` is a formal equivalence from `μ` to `μ'`, then `μ'_1 - μ_1 = δ^1_{-1}(-Φ_1)` lies in
the `2`-coboundary space `B^2_{ad_{-1}}(A, A)`. -/
theorem FormalAlgDeformationEquiv.first_sub_mem_coboundary {H : HomAlgebra K A}
    [H.IsCommutative] [IsRegular H] {μ μ' : FormalAlgDeformation H}
    (Φ : FormalAlgDeformationEquiv H μ μ') :
    cochainOfBilinear H H.toHomModule (μ'.mul 1) (μ'.map_twist' 1) -
      cochainOfBilinear H H.toHomModule (μ.mul 1) (μ.map_twist' 1) ∈
      HomCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 2 := by
  have htwistN : ∀ x : A, (-Φ.toLinearMap 1) (H.twist x) = H.twist ((-Φ.toLinearMap 1) x) :=
    fun x ↦ by
      simp only [LinearMap.neg_apply, map_neg]
      exact congrArg Neg.neg (DFunLike.congr_fun (Φ.comm_twist' 1) x)
  refine ⟨⟨cochainOfLinearMap H H.toHomModule (-Φ.toLinearMap 1) htwistN,
    fun i j hij ↦ absurd (Subsingleton.elim (α := Fin 1) i j) hij⟩, ?_⟩
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
  change (deltaCoboundary H H.toHomModule (alphaPowAdjointRep H (-1)) 1
    (cochainOfLinearMap H H.toHomModule (-Φ.toLinearMap 1) htwistN)).1 ![v 0, v 1] =
    μ'.mul 1 (v 0) (v 1) - μ.mul 1 (v 0) (v 1)
  rw [deltaCoboundary_adNegOne_one_apply']
  have heq1 := Φ.equiv_eq' 1 (v 0) (v 1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Φ.toLinearMap_zero, LinearMap.id_coe, id_eq, μ.mul_zero, μ'.mul_zero] at heq1
  simp only [LinearMap.neg_apply, map_neg]
  calc -(H.mul (Φ.toLinearMap 1 (v 0)) (v 1)) + -(H.mul (v 0) (Φ.toLinearMap 1 (v 1))) -
          -(Φ.toLinearMap 1 (H.mul (v 0) (v 1)))
      = ((μ.mul 1 (v 0) (v 1) + Φ.toLinearMap 1 (H.mul (v 0) (v 1))) -
          (H.mul (v 0) (Φ.toLinearMap 1 (v 1)) + μ'.mul 1 (v 0) (v 1) +
            H.mul (Φ.toLinearMap 1 (v 0)) (v 1))) +
        (μ'.mul 1 (v 0) (v 1) - μ.mul 1 (v 0) (v 1)) := by abel
    _ = μ'.mul 1 (v 0) (v 1) - μ.mul 1 (v 0) (v 1) := by rw [heq1, sub_self, zero_add]

end FormalEquivalenceAndRigidity

end Papers.arxiv_2308_04203
