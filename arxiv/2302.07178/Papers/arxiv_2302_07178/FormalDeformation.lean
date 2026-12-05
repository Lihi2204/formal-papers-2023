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

public import Papers.arxiv_2302_07178.FormalPowerSeries

/-!
# Formal Isomorphisms, Equivalence, Triviality, and Rigidity

This module formalizes formal power series endomorphisms `Φ_t = ∑_{i ≥ 0} φ_i t^i` with `φ_0 = Id`,
their recursive inverses, formal isomorphisms, equivalence, triviality, and cohomological rigidity
for $1$-parameter formal deformations of compatible pre-Lie algebras over an arbitrary
commutative ring `R`, proving every result under standard Lean axioms:

1. **Formal endomorphism series and recursive inverses**: `formalEndId`, `formalEndComp`,
   `formalEndMap`, `formalEndInv`, and `formalEndEquiv`.
2. **Formal isomorphisms, equivalence, triviality, and rigidity**: `FormalIsomorphism`,
   `IsEquivFormalDeformation`, `IsTrivialFormalDeformation`, `IsRigid`, and the rigidity theorem
   `isRigid_of_trivial_second_cohomology`.

## Main declarations

- `Papers.arxiv_2302_07178.formalEndId`,
  `Papers.arxiv_2302_07178.formalEndComp`,
  `Papers.arxiv_2302_07178.formalEndMap`,
  `Papers.arxiv_2302_07178.formalEndInv`,
  `Papers.arxiv_2302_07178.formalEndEquiv`.
- `Papers.arxiv_2302_07178.FormalIsomorphism`,
  `Papers.arxiv_2302_07178.IsEquivFormalDeformation`,
  `Papers.arxiv_2302_07178.IsTrivialFormalDeformation`,
  `Papers.arxiv_2302_07178.IsRigid`,
  `Papers.arxiv_2302_07178.isRigid_of_trivial_second_cohomology`.

## Source correspondence

- `main.tex`, Section 3.3 (`Formal deformations of compatible
  pre-Lie algebras`):
  - Formal isomorphism and equivalence: `formalEndId`, `formalEndComp`,
    `formalEndMap`, `formalEndInv`, `formalEndEquiv`, `FormalIsomorphism`,
    `IsEquivFormalDeformation`.
  - Trivial formal deformation and rigidity: `IsTrivialFormalDeformation`, `IsRigid`.
  - Rigidity theorem: `isRigid_of_trivial_second_cohomology`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07178

section FormalIsomorphismAndRigidity
variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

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

private lemma sum_antidiagonal_pull_right {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2) =
      ∑ r ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal r.2, F s.1 s.2 r.1 :=
  sum_antidiagonal_swap' (fun a b ↦ ∑ q ∈ Finset.antidiagonal b, F q.1 q.2 a) n

private lemma sum_antidiagonal_split_ends {M : Type*} [AddCommGroup M] (f : ℕ → ℕ → M)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Finset.antidiagonal n, f p.1 p.2) =
      f 0 n + f n 0 + ∑ i ∈ Finset.Ico 1 n, f i (n - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f (m + 1), Finset.sum_range_succ,
    Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.add_sub_add_right, Nat.add_comm 1]
  abel

/-! ### 1. Formal Endomorphisms and Recursive Inverses -/

/-- Coefficient sequence of the identity formal power series endomorphism `Id`. -/
@[expose] def formalEndId : ℕ → Module.End R g :=
  fun n ↦ if n = 0 then LinearMap.id else 0

@[simp] theorem formalEndId_apply (n : ℕ) :
    formalEndId (R := R) (g := g) n = if n = 0 then LinearMap.id else 0 := rfl

/-- Cauchy-product composition `(φ ∘ ψ)_n = ∑_{i + j = n} φ_i ∘ₗ ψ_j` of formal endomorphism
series. -/
@[expose] def formalEndComp (φ ψ : ℕ → Module.End R g) : ℕ → Module.End R g :=
  fun n ↦ ∑ p ∈ Finset.antidiagonal n, φ p.1 ∘ₗ ψ p.2

@[simp] theorem formalEndComp_apply (φ ψ : ℕ → Module.End R g) (n : ℕ) :
    formalEndComp φ ψ n = ∑ p ∈ Finset.antidiagonal n, φ p.1 ∘ₗ ψ p.2 := rfl

theorem formalEndComp_zero (φ ψ : ℕ → Module.End R g) :
    formalEndComp φ ψ 0 = φ 0 ∘ₗ ψ 0 := by simp

theorem formalEndComp_id_left (φ : ℕ → Module.End R g) :
    formalEndComp (formalEndId (R := R) (g := g)) φ = φ := by
  funext n
  simp only [formalEndComp_apply, formalEndId_apply]
  rw [sum_antidiagonal_eq_single_zero_left
    (fun i j ↦ (if i = 0 then LinearMap.id else 0) ∘ₗ φ j) n
    (fun _ _ hi _ ↦ by simp [hi])]
  simp

theorem formalEndComp_id_right (φ : ℕ → Module.End R g) :
    formalEndComp φ (formalEndId (R := R) (g := g)) = φ := by
  funext n
  simp only [formalEndComp_apply, formalEndId_apply]
  rw [sum_antidiagonal_eq_single_zero_right
    (fun i j ↦ φ i ∘ₗ if j = 0 then LinearMap.id else 0) n
    (fun _ _ hj _ ↦ by simp [hj])]
  simp

theorem formalEndComp_assoc (φ ψ χ : ℕ → Module.End R g) :
    formalEndComp (formalEndComp φ ψ) χ = formalEndComp φ (formalEndComp ψ χ) := by
  funext n; ext x
  simp only [formalEndComp_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact sum_antidiagonal_assoc (fun i j k ↦ φ i (ψ j (χ k x))) n

/-- Action of a formal endomorphism series `Φ_t = ∑_{i ≥ 0} φ_i t^i` as a `PowerSeries R`-linear
endomorphism of `PowerSeries g`. -/
@[expose] def formalEndMap (φ : ℕ → Module.End R g) :
    PowerSeries g →ₗ[PowerSeries R] PowerSeries g where
  toFun f := PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.antidiagonal n, φ p.1 (seriesCoeff (R := R) p.2 f)
  map_add' f₁ f₂ := by
    apply powerSeries_ext (R := R); intro n
    rw [seriesCoeff_add, seriesCoeff_mk, seriesCoeff_mk, seriesCoeff_mk]
    simp [map_add, Finset.sum_add_distrib]
  map_smul' a f := by
    apply powerSeries_ext (R := R); intro n
    rw [RingHom.id_apply, seriesCoeff_mk, seriesCoeff_smul_powerSeries]
    simp only [seriesCoeff_mk, seriesCoeff_smul_powerSeries, map_sum, map_smul, Finset.smul_sum]
    have hswap (p : ℕ × ℕ) :
        (∑ q ∈ Finset.antidiagonal p.2,
          PowerSeries.coeff q.1 a • φ p.1 (seriesCoeff (R := R) q.2 f)) =
        ∑ q ∈ Finset.antidiagonal p.2,
          PowerSeries.coeff q.2 a • φ p.1 (seriesCoeff (R := R) q.1 f) :=
      (sum_antidiagonal_swap'
        (fun i j ↦ PowerSeries.coeff i a • φ p.1 (seriesCoeff (R := R) j f)) p.2).symm
    simp_rw [hswap]
    let F : ℕ → ℕ → ℕ → g := fun i j k ↦ PowerSeries.coeff k a • φ i (seriesCoeff (R := R) j f)
    exact (sum_antidiagonal_assoc F n).symm.trans (sum_antidiagonal_pull_right F n)

/-- Definitional unfolding of `formalEndMap`. -/
theorem formalEndMap_def (φ : ℕ → Module.End R g) (f : PowerSeries g) :
    formalEndMap φ f = PowerSeries.mk fun n ↦
      ∑ p ∈ Finset.antidiagonal n, φ p.1 (seriesCoeff (R := R) p.2 f) :=
  rfl

@[simp, grind =]
theorem seriesCoeff_formalEndMap (φ : ℕ → Module.End R g) (f : PowerSeries g) (n : ℕ) :
    seriesCoeff (R := R) n (formalEndMap φ f) =
      ∑ p ∈ Finset.antidiagonal n, φ p.1 (seriesCoeff (R := R) p.2 f) := by
  rw [formalEndMap_def, seriesCoeff_mk]

@[simp]
theorem formalEndMap_id :
    formalEndMap (formalEndId (R := R) (g := g)) = LinearMap.id := by
  ext f : 1
  apply powerSeries_ext (R := R); intro n
  simp only [seriesCoeff_formalEndMap, formalEndId_apply, LinearMap.id_coe, id_eq]
  rw [sum_antidiagonal_eq_single_zero_left
    (fun i j ↦ (if i = 0 then LinearMap.id else 0) (seriesCoeff (R := R) j f)) n
    (fun _ _ hi _ ↦ by simp [hi])]
  simp

theorem formalEndMap_comp (φ ψ : ℕ → Module.End R g) :
    formalEndMap φ ∘ₗ formalEndMap ψ = formalEndMap (formalEndComp φ ψ) := by
  ext f : 1
  apply powerSeries_ext (R := R); intro n
  simp only [LinearMap.comp_apply, seriesCoeff_formalEndMap, formalEndComp_apply,
    LinearMap.sum_apply, map_sum]
  exact (sum_antidiagonal_assoc (fun i j k ↦ φ i (ψ j (seriesCoeff (R := R) k f))) n).symm

/-- Recursive formal power series inverse `Φ_t⁻¹` of a series `Φ_t = ∑_{i ≥ 0} φ_i t^i` with
`φ_0 = Id`. -/
@[expose] def formalEndInv (φ : ℕ → Module.End R g) : ℕ → Module.End R g
  | 0 => LinearMap.id
  | n + 1 => -∑ k ∈ Finset.range (n + 1), φ (k + 1) ∘ₗ formalEndInv φ (n - k)

@[simp]
theorem formalEndInv_zero (φ : ℕ → Module.End R g) :
    formalEndInv φ 0 = LinearMap.id :=
  formalEndInv.eq_1 φ

theorem formalEndInv_succ (φ : ℕ → Module.End R g) (n : ℕ) :
    formalEndInv φ (n + 1) =
      -∑ k ∈ Finset.range (n + 1), φ (k + 1) ∘ₗ formalEndInv φ (n - k) :=
  formalEndInv.eq_2 φ n

theorem formalEndComp_inv_right {φ : ℕ → Module.End R g} (hφ : φ 0 = LinearMap.id) :
    formalEndComp φ (formalEndInv φ) = formalEndId := by
  funext n
  cases n with
  | zero => simp [hφ]
  | succ m =>
    rw [formalEndComp_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ φ i ∘ₗ formalEndInv φ j) (m + 1), Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.add_sub_add_right, hφ, LinearMap.id_comp, formalEndInv_succ,
      formalEndId_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact add_neg_cancel _

theorem formalEndComp_inv_left {φ : ℕ → Module.End R g} (hφ : φ 0 = LinearMap.id) :
    formalEndComp (formalEndInv φ) φ = formalEndId := by
  set ψ := formalEndInv φ
  have hψ : ψ 0 = LinearMap.id := formalEndInv_zero φ
  have h1 : formalEndComp φ ψ = formalEndId := formalEndComp_inv_right hφ
  have h2 : formalEndComp ψ (formalEndInv ψ) = formalEndId := formalEndComp_inv_right hψ
  calc
    formalEndComp ψ φ = formalEndComp (formalEndComp ψ φ) formalEndId :=
      (formalEndComp_id_right _).symm
    _ = formalEndComp (formalEndComp ψ φ) (formalEndComp ψ (formalEndInv ψ)) := by rw [h2]
    _ = formalEndComp ψ (formalEndComp (formalEndComp φ ψ) (formalEndInv ψ)) := by
      rw [formalEndComp_assoc, formalEndComp_assoc]
    _ = formalEndComp ψ (formalEndComp formalEndId (formalEndInv ψ)) := by rw [h1]
    _ = formalEndComp ψ (formalEndInv ψ) := by rw [formalEndComp_id_left]
    _ = formalEndId := h2

/-- Bundled `PowerSeries R`-linear automorphism of `PowerSeries g` induced by a formal power
series endomorphism `Φ_t = ∑_{i ≥ 0} φ_i t^i` with `φ_0 = Id`. -/
@[expose] def formalEndEquiv (φ : ℕ → Module.End R g) (hφ : φ 0 = LinearMap.id) :
    PowerSeries g ≃ₗ[PowerSeries R] PowerSeries g :=
  LinearEquiv.ofLinearMap (formalEndMap φ) (formalEndMap (formalEndInv φ))
    (by rw [formalEndMap_comp, formalEndComp_inv_right hφ, formalEndMap_id])
    (by rw [formalEndMap_comp, formalEndComp_inv_left hφ, formalEndMap_id])

@[simp]
theorem formalEndEquiv_toLinearMap (φ : ℕ → Module.End R g) (hφ : φ 0 = LinearMap.id) :
    (formalEndEquiv φ hφ : PowerSeries g →ₗ[PowerSeries R] PowerSeries g) = formalEndMap φ :=
  rfl

@[simp]
theorem formalEndEquiv_symm_toLinearMap (φ : ℕ → Module.End R g) (hφ : φ 0 = LinearMap.id) :
    ((formalEndEquiv φ hφ).symm : PowerSeries g →ₗ[PowerSeries R] PowerSeries g) =
      formalEndMap (formalEndInv φ) := by
  ext f : 1
  rfl

/-! ### 2. Formal Isomorphisms, Equivalence, Triviality, and Rigidity -/

/-- A **formal isomorphism** from `D'` to `D` is a power series `Φ_t = ∑_{i ≥ 0} φ_i t^i` with
`φ_0 = Id` intertwining the deformed formal multiplications `(D'.π₁^t, D'.π₂^t)` with
`(D.π₁^t, D.π₂^t)`. -/
@[ext]
structure FormalIsomorphism {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D' D : FormalDeformation mul₁ mul₂) where
  /-- Coefficients `φ_i` (`i ≥ 0`) of the formal isomorphism. -/
  φ : ℕ → Module.End R g
  /-- Leading-term normalization `φ_0 = Id`. -/
  φ_zero : φ 0 = LinearMap.id
  /-- Intertwining property for the first formal multiplication. -/
  map_mul₁ : ∀ f h : PowerSeries g,
    formalEndMap φ (formalBilinMul D'.π₁ f h) =
      formalBilinMul D.π₁ (formalEndMap φ f) (formalEndMap φ h)
  /-- Intertwining property for the second formal multiplication. -/
  map_mul₂ : ∀ f h : PowerSeries g,
    formalEndMap φ (formalBilinMul D'.π₂ f h) =
      formalBilinMul D.π₂ (formalEndMap φ f) (formalEndMap φ h)

/-- Identity formal isomorphism `D → D`. -/
def FormalIsomorphism.refl {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) : FormalIsomorphism D D where
  φ := formalEndId
  φ_zero := rfl
  map_mul₁ f h := by simp
  map_mul₂ f h := by simp

/-- Composition of formal isomorphisms `D'' → D'` and `D' → D`. -/
def FormalIsomorphism.trans {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {D'' D' D : FormalDeformation mul₁ mul₂}
    (Φ : FormalIsomorphism D'' D') (Ψ : FormalIsomorphism D' D) :
    FormalIsomorphism D'' D where
  φ := formalEndComp Ψ.φ Φ.φ
  φ_zero := by simp [Ψ.φ_zero, Φ.φ_zero]
  map_mul₁ f h := by
    have hcomp := DFunLike.congr_fun (formalEndMap_comp Ψ.φ Φ.φ)
    simp only [LinearMap.comp_apply] at hcomp
    rw [← hcomp, ← hcomp, ← hcomp, Φ.map_mul₁, Ψ.map_mul₁]
  map_mul₂ f h := by
    have hcomp := DFunLike.congr_fun (formalEndMap_comp Ψ.φ Φ.φ)
    simp only [LinearMap.comp_apply] at hcomp
    rw [← hcomp, ← hcomp, ← hcomp, Φ.map_mul₂, Ψ.map_mul₂]

/-- Inverse of a formal isomorphism `D' → D` via `formalEndInv`. -/
def FormalIsomorphism.symm {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {D' D : FormalDeformation mul₁ mul₂} (Φ : FormalIsomorphism D' D) :
    FormalIsomorphism D D' where
  φ := formalEndInv Φ.φ
  φ_zero := formalEndInv_zero Φ.φ
  map_mul₁ f h := by
    apply (formalEndEquiv Φ.φ Φ.φ_zero).injective
    have he1 := (formalEndEquiv Φ.φ Φ.φ_zero).apply_symm_apply (formalBilinMul D.π₁ f h)
    have he2 := (formalEndEquiv Φ.φ Φ.φ_zero).apply_symm_apply f
    have he3 := (formalEndEquiv Φ.φ Φ.φ_zero).apply_symm_apply h
    change formalEndMap Φ.φ (formalEndMap (formalEndInv Φ.φ) (formalBilinMul D.π₁ f h)) =
      formalBilinMul D.π₁ f h at he1
    change formalEndMap Φ.φ (formalEndMap (formalEndInv Φ.φ) f) = f at he2
    change formalEndMap Φ.φ (formalEndMap (formalEndInv Φ.φ) h) = h at he3
    change formalEndMap Φ.φ (formalEndMap (formalEndInv Φ.φ) (formalBilinMul D.π₁ f h)) =
      formalEndMap Φ.φ (formalBilinMul D'.π₁
        (formalEndMap (formalEndInv Φ.φ) f) (formalEndMap (formalEndInv Φ.φ) h))
    rw [he1, Φ.map_mul₁, he2, he3]
  map_mul₂ f h := by
    apply (formalEndEquiv Φ.φ Φ.φ_zero).injective
    have he1 := (formalEndEquiv Φ.φ Φ.φ_zero).apply_symm_apply (formalBilinMul D.π₂ f h)
    have he2 := (formalEndEquiv Φ.φ Φ.φ_zero).apply_symm_apply f
    have he3 := (formalEndEquiv Φ.φ Φ.φ_zero).apply_symm_apply h
    change formalEndMap Φ.φ (formalEndMap (formalEndInv Φ.φ) (formalBilinMul D.π₂ f h)) =
      formalBilinMul D.π₂ f h at he1
    change formalEndMap Φ.φ (formalEndMap (formalEndInv Φ.φ) f) = f at he2
    change formalEndMap Φ.φ (formalEndMap (formalEndInv Φ.φ) h) = h at he3
    change formalEndMap Φ.φ (formalEndMap (formalEndInv Φ.φ) (formalBilinMul D.π₂ f h)) =
      formalEndMap Φ.φ (formalBilinMul D'.π₂
        (formalEndMap (formalEndInv Φ.φ) f) (formalEndMap (formalEndInv Φ.φ) h))
    rw [he1, Φ.map_mul₂, he2, he3]

/-- Two $1$-parameter formal deformations `D'` and `D` of `(mul₁, mul₂)` are **equivalent** if
there exists a formal isomorphism from `D'` to `D`. -/
def IsEquivFormalDeformation {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D' D : FormalDeformation mul₁ mul₂) : Prop :=
  Nonempty (FormalIsomorphism D' D)

/-- Definitional unfolding of `IsEquivFormalDeformation`. -/
theorem isEquivFormalDeformation_def {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D' D : FormalDeformation mul₁ mul₂) :
    IsEquivFormalDeformation D' D ↔ Nonempty (FormalIsomorphism D' D) :=
  Iff.rfl

@[simp, grind =]
theorem isEquivFormalDeformation_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {D' D : FormalDeformation mul₁ mul₂} :
    IsEquivFormalDeformation D' D ↔ Nonempty (FormalIsomorphism D' D) :=
  Iff.rfl

/-- A $1$-parameter formal deformation `D` of `(mul₁, mul₂)` is **trivial** if it is equivalent to
the constant formal deformation `constFormalDeformation mul₁ mul₂ D.isCompatiblePreLie_base`. -/
def IsTrivialFormalDeformation {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) : Prop :=
  IsEquivFormalDeformation D (constFormalDeformation mul₁ mul₂ D.isCompatiblePreLie_base)

/-- Definitional unfolding of `IsTrivialFormalDeformation`. -/
theorem isTrivialFormalDeformation_def {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) :
    IsTrivialFormalDeformation D ↔
      IsEquivFormalDeformation D (constFormalDeformation mul₁ mul₂ D.isCompatiblePreLie_base) :=
  Iff.rfl

@[simp, grind =]
theorem isTrivialFormalDeformation_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    {D : FormalDeformation mul₁ mul₂} :
    IsTrivialFormalDeformation D ↔
      IsEquivFormalDeformation D (constFormalDeformation mul₁ mul₂ D.isCompatiblePreLie_base) :=
  Iff.rfl

/-- A compatible pre-Lie pair `(mul₁, mul₂)` is **rigid** if every $1$-parameter formal
deformation of `(mul₁, mul₂)` is trivial. -/
def IsRigid (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) : Prop :=
  ∀ D : FormalDeformation mul₁ mul₂, IsTrivialFormalDeformation D

/-- Definitional unfolding of `IsRigid`. -/
theorem isRigid_def (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) :
    IsRigid mul₁ mul₂ ↔ ∀ D : FormalDeformation mul₁ mul₂, IsTrivialFormalDeformation D :=
  Iff.rfl

@[simp, grind =]
theorem isRigid_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} :
    IsRigid mul₁ mul₂ ↔ ∀ D : FormalDeformation mul₁ mul₂, IsTrivialFormalDeformation D :=
  Iff.rfl

/-! ### 3. Cohomological Rigidity Theorem -/

private def conjBilin (φ : ℕ → Module.End R g) (π : ℕ → g →ₗ[R] g →ₗ[R] g) (n : ℕ) :
    g →ₗ[R] g →ₗ[R] g :=
  LinearMap.mk₂ R
    (fun x y ↦ ∑ p ∈ Finset.antidiagonal n,
      formalEndInv φ p.1
        (∑ q ∈ Finset.antidiagonal p.2, ∑ r ∈ Finset.antidiagonal q.1,
          π r.1 (φ r.2 x) (φ q.2 y)))
    (fun x₁ x₂ y ↦ by simp [map_add, Finset.sum_add_distrib])
    (fun r x y ↦ by simp [map_smul, Finset.smul_sum])
    (fun x y₁ y₂ ↦ by simp [map_add, Finset.sum_add_distrib])
    (fun r x y ↦ by simp [map_smul, Finset.smul_sum])

private lemma conjBilin_apply (φ : ℕ → Module.End R g) (π : ℕ → g →ₗ[R] g →ₗ[R] g)
    (n : ℕ) (x y : g) :
    conjBilin φ π n x y =
      ∑ p ∈ Finset.antidiagonal n,
        formalEndInv φ p.1
          (∑ q ∈ Finset.antidiagonal p.2, ∑ r ∈ Finset.antidiagonal q.1,
            π r.1 (φ r.2 x) (φ q.2 y)) :=
  rfl

private lemma conjBilin_zero {φ : ℕ → Module.End R g} (hφ : φ 0 = LinearMap.id)
    (π : ℕ → g →ₗ[R] g →ₗ[R] g) :
    conjBilin φ π 0 = π 0 := by
  ext x y
  simp [conjBilin_apply, hφ]

private lemma seriesCoeff_formalBilinMul_conjBilin (φ : ℕ → Module.End R g)
    (π : ℕ → g →ₗ[R] g →ₗ[R] g) (f h : PowerSeries g) (n : ℕ) :
    seriesCoeff (R := R) n (formalBilinMul (conjBilin φ π) f h) =
      seriesCoeff (R := R) n
        (formalEndMap (formalEndInv φ)
          (formalBilinMul π (formalEndMap φ f) (formalEndMap φ h))) := by
  simp only [seriesCoeff_formalBilinMul, conjBilin_apply, seriesCoeff_formalEndMap]
  let H : ℕ → ℕ → ℕ → g := fun a2 q2 p2 ↦
    ∑ q_1 ∈ Finset.antidiagonal a2, ∑ r ∈ Finset.antidiagonal q_1.1,
      π r.1 (φ r.2 (seriesCoeff (R := R) q2 f)) (φ q_1.2 (seriesCoeff (R := R) p2 h))
  have hinner_p (p : ℕ × ℕ) :
      (∑ q ∈ Finset.antidiagonal p.1, ∑ a ∈ Finset.antidiagonal q.1,
        formalEndInv φ a.1 (H a.2 q.2 p.2)) =
      ∑ r ∈ Finset.antidiagonal p.1, formalEndInv φ r.1
        (∑ s ∈ Finset.antidiagonal r.2, H s.1 s.2 p.2) := by
    rw [sum_antidiagonal_assoc (fun a1 a2 q2 ↦ formalEndInv φ a1 (H a2 q2 p.2)) p.1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← map_sum]
  rw [Finset.sum_congr rfl fun p _ ↦ hinner_p p]
  rw [sum_antidiagonal_assoc
    (fun r1 r2 p2 ↦ formalEndInv φ r1 (∑ s ∈ Finset.antidiagonal r2, H s.1 s.2 p2)) n]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← map_sum]
  refine congrArg (formalEndInv φ x.1) ?_
  let G₁ : ℕ → ℕ → ℕ → ℕ → g := fun s2 b1 b2 c2 ↦
    ∑ r ∈ Finset.antidiagonal b1,
      π r.1 (φ r.2 (seriesCoeff (R := R) c2 f)) (φ b2 (seriesCoeff (R := R) s2 h))
  have hs1 (s : ℕ × ℕ) :
      (∑ c ∈ Finset.antidiagonal s.1, H c.1 c.2 s.2) =
      ∑ y ∈ Finset.antidiagonal s.1, ∑ w ∈ Finset.antidiagonal y.1, G₁ s.2 w.1 y.2 w.2 := by
    have hsw1 (c : ℕ × ℕ) :
        H c.1 c.2 s.2 = ∑ b ∈ Finset.antidiagonal c.1, G₁ s.2 b.2 b.1 c.2 :=
      (sum_antidiagonal_swap' (fun i j ↦ G₁ s.2 i j c.2) c.1).symm
    rw [Finset.sum_congr rfl fun c _ ↦ hsw1 c]
    rw [sum_antidiagonal_assoc (fun i j k ↦ G₁ s.2 j i k) s.1]
    exact (sum_antidiagonal_swap'
      (fun i j ↦ ∑ w ∈ Finset.antidiagonal j, G₁ s.2 w.1 i w.2) s.1).symm
  rw [Finset.sum_congr rfl fun s _ ↦ hs1 s]
  rw [sum_antidiagonal_assoc
    (fun y1 y2 s2 ↦ ∑ w ∈ Finset.antidiagonal y1, G₁ s2 w.1 y2 w.2) x.2]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  have hrw (w : ℕ × ℕ) :
      (∑ d ∈ Finset.antidiagonal u.2, G₁ d.2 w.1 d.1 w.2) =
      ∑ r ∈ Finset.antidiagonal w.1, ∑ d ∈ Finset.antidiagonal u.2,
        π r.1 (φ r.2 (seriesCoeff (R := R) w.2 f)) (φ d.1 (seriesCoeff (R := R) d.2 h)) := by
    dsimp only [G₁]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun w _ ↦ hrw w]
  rw [sum_antidiagonal_assoc
    (fun r1 r2 w2 ↦ ∑ d ∈ Finset.antidiagonal u.2,
      π r1 (φ r2 (seriesCoeff (R := R) w2 f)) (φ d.1 (seriesCoeff (R := R) d.2 h))) u.1]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

private def conjFormalDeformation {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) (φ : ℕ → Module.End R g) (hφ : φ 0 = LinearMap.id) :
    FormalDeformation mul₁ mul₂ where
  π₁ := conjBilin φ D.π₁
  π₂ := conjBilin φ D.π₂
  π₁_zero := by rw [conjBilin_zero hφ, D.π₁_zero]
  π₂_zero := by rw [conjBilin_zero hφ, D.π₂_zero]
  isCompatiblePreLie := by
    let e := formalEndEquiv φ hφ
    have hmul₁ (f h : PowerSeries g) :
        formalBilinMul (conjBilin φ D.π₁) f h =
          e.symm (formalBilinMul D.π₁ (e f) (e h)) :=
      powerSeries_ext (R := R) fun n ↦ seriesCoeff_formalBilinMul_conjBilin φ D.π₁ f h n
    have hmul₂ (f h : PowerSeries g) :
        formalBilinMul (conjBilin φ D.π₂) f h =
          e.symm (formalBilinMul D.π₂ (e f) (e h)) :=
      powerSeries_ext (R := R) fun n ↦ seriesCoeff_formalBilinMul_conjBilin φ D.π₂ f h n
    refine isCompatiblePreLie_iff.mpr ⟨fun f h k ↦ ?_, fun f h k ↦ ?_, fun f h k ↦ ?_⟩
    · apply e.injective
      have ha := D.isCompatiblePreLie.isLeftSymmetric_left (e f) (e h) (e k)
      simp only [LinearMap.mulAssociator_apply, hmul₁, map_sub, e.apply_symm_apply] at ha ⊢
      exact ha
    · apply e.injective
      have ha := D.isCompatiblePreLie.isLeftSymmetric_right (e f) (e h) (e k)
      simp only [LinearMap.mulAssociator_apply, hmul₂, map_sub, e.apply_symm_apply] at ha ⊢
      exact ha
    · apply e.injective
      have hc := D.isCompatiblePreLie.compat_apply (e f) (e h) (e k)
      simp only [hmul₁, hmul₂, map_add, map_sub, map_zero, e.apply_symm_apply] at hc ⊢
      exact hc

private def conjFormalIso {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) (φ : ℕ → Module.End R g) (hφ : φ 0 = LinearMap.id) :
    FormalIsomorphism (conjFormalDeformation D φ hφ) D where
  φ := φ
  φ_zero := hφ
  map_mul₁ f h := by
    apply powerSeries_ext (R := R); intro n
    have hc := congrArg (formalEndMap φ)
      (powerSeries_ext (R := R) fun m ↦ seriesCoeff_formalBilinMul_conjBilin φ D.π₁ f h m)
    have hid := DFunLike.congr_fun
      (by rw [formalEndMap_comp, formalEndComp_inv_right hφ, formalEndMap_id] :
        formalEndMap φ ∘ₗ formalEndMap (formalEndInv φ) = LinearMap.id)
      (formalBilinMul D.π₁ (formalEndMap φ f) (formalEndMap φ h))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
    exact congrArg (seriesCoeff (R := R) n) (hc.trans hid)
  map_mul₂ f h := by
    apply powerSeries_ext (R := R); intro n
    have hc := congrArg (formalEndMap φ)
      (powerSeries_ext (R := R) fun m ↦ seriesCoeff_formalBilinMul_conjBilin φ D.π₂ f h m)
    have hid := DFunLike.congr_fun
      (by rw [formalEndMap_comp, formalEndComp_inv_right hφ, formalEndMap_id] :
        formalEndMap φ ∘ₗ formalEndMap (formalEndInv φ) = LinearMap.id)
      (formalBilinMul D.π₂ (formalEndMap φ f) (formalEndMap φ h))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hid
    exact congrArg (seriesCoeff (R := R) n) (hc.trans hid)

private def elemFormalEnd (m : ℕ) (ψ : Module.End R g) : ℕ → Module.End R g :=
  fun n ↦ if n = 0 then LinearMap.id else if n = m then ψ else 0

private lemma elemFormalEnd_zero (m : ℕ) (ψ : Module.End R g) :
    elemFormalEnd m ψ 0 = LinearMap.id := by
  simp [elemFormalEnd]

private lemma elemFormalEnd_eq_zero_of_lt {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (ψ : Module.End R g) :
    elemFormalEnd m ψ k = 0 := by
  simp [elemFormalEnd, show k ≠ 0 by omega, show k ≠ m by omega]

private lemma elemFormalEnd_self {m : ℕ} (hm : 1 ≤ m) (ψ : Module.End R g) :
    elemFormalEnd m ψ m = ψ := by
  simp [elemFormalEnd, show m ≠ 0 by omega]

private lemma formalEndInv_elemFormalEnd_eq_zero_of_lt {m : ℕ} (ψ : Module.End R g) :
    ∀ k : ℕ, 1 ≤ k → k < m → formalEndInv (elemFormalEnd m ψ) k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k _ =>
    intro hk1 hkm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [formalEndInv_succ, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [elemFormalEnd_eq_zero_of_lt (by omega) (by omega) ψ, LinearMap.zero_comp]

private lemma formalEndInv_elemFormalEnd_self {m : ℕ} (hm : 1 ≤ m) (ψ : Module.End R g) :
    formalEndInv (elemFormalEnd m ψ) m = -ψ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [formalEndInv_succ]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [elemFormalEnd_self hm]
  · intro i hi hij
    rw [Finset.mem_range] at hi
    rw [elemFormalEnd_eq_zero_of_lt (by omega) (by omega) ψ, LinearMap.zero_comp]
  · simp

private lemma conjBilin_elemFormalEnd_lt {m k : ℕ} (hkm : k < m)
    (ψ : Module.End R g) {π : ℕ → g →ₗ[R] g →ₗ[R] g} (hπ : π k = 0) :
    conjBilin (elemFormalEnd m ψ) π k = 0 := by
  ext x y
  rw [conjBilin_apply, LinearMap.zero_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases hp1 : p.1 = 0
  · have hp2 : p.2 = k := by omega
    rw [hp1, hp2, formalEndInv_zero, LinearMap.id_apply]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [Finset.mem_antidiagonal] at hq
    by_cases hq2 : q.2 = 0
    · have hq1 : q.1 = k := by omega
      rw [hq1, hq2, elemFormalEnd_zero, LinearMap.id_apply]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_antidiagonal] at hr
      by_cases hr2 : r.2 = 0
      · have hr1 : r.1 = k := by omega
        rw [hr1, hr2, hπ]; simp
      · rw [elemFormalEnd_eq_zero_of_lt (by omega) (by omega) ψ]; simp
    · rw [elemFormalEnd_eq_zero_of_lt (by omega) (by omega) ψ]; simp
  · rw [formalEndInv_elemFormalEnd_eq_zero_of_lt ψ p.1 (by omega) (by omega)]; simp

private lemma conjBilin_elemFormalEnd_self {m : ℕ} (hm : 1 ≤ m) (ψ : Module.End R g)
    {π : ℕ → g →ₗ[R] g →ₗ[R] g} (hπ : ∀ k : ℕ, 1 ≤ k → k < m → π k = 0) :
    conjBilin (elemFormalEnd m ψ) π m = π m + LinearMap.nijenhuisBilin (π 0) ψ := by
  ext x y
  rw [conjBilin_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.nijenhuisBilin_apply]
  rw [sum_antidiagonal_split_ends (fun i j ↦ formalEndInv (elemFormalEnd m ψ) i
    (∑ q ∈ Finset.antidiagonal j, ∑ r ∈ Finset.antidiagonal q.1,
      π r.1 (elemFormalEnd m ψ r.2 x) (elemFormalEnd m ψ q.2 y))) hm]
  have hmid :
      (∑ i ∈ Finset.Ico 1 m, formalEndInv (elemFormalEnd m ψ) i
        (∑ q ∈ Finset.antidiagonal (m - i), ∑ r ∈ Finset.antidiagonal q.1,
          π r.1 (elemFormalEnd m ψ r.2 x) (elemFormalEnd m ψ q.2 y))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [formalEndInv_elemFormalEnd_eq_zero_of_lt ψ i hi.1 hi.2]; simp
  rw [hmid, add_zero, formalEndInv_zero, formalEndInv_elemFormalEnd_self hm, LinearMap.id_apply,
    LinearMap.neg_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  dsimp only
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, elemFormalEnd_zero, LinearMap.id_apply]
  dsimp only
  rw [sum_antidiagonal_split_ends (fun i j ↦ ∑ r ∈ Finset.antidiagonal i,
    π r.1 (elemFormalEnd m ψ r.2 x) (elemFormalEnd m ψ j y)) hm]
  have hqmid :
      (∑ i ∈ Finset.Ico 1 m, ∑ r ∈ Finset.antidiagonal i,
        π r.1 (elemFormalEnd m ψ r.2 x) (elemFormalEnd m ψ (m - i) y)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [elemFormalEnd_eq_zero_of_lt (by omega) (by omega) ψ]; simp
  rw [hqmid, add_zero, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  dsimp only
  simp only [elemFormalEnd_zero, elemFormalEnd_self hm, LinearMap.id_apply]
  rw [sum_antidiagonal_split_ends (fun i j ↦ π i (elemFormalEnd m ψ j x) y) hm]
  have hrmid : (∑ i ∈ Finset.Ico 1 m, π i (elemFormalEnd m ψ (m - i) x) y) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [hπ i hi.1 hi.2]; simp
  rw [hrmid, add_zero, elemFormalEnd_self hm, elemFormalEnd_zero, LinearMap.id_apply]
  abel

private lemma formalEndComp_elemFormalEnd_lt (φ : ℕ → Module.End R g) {m k : ℕ} (hkm : k < m)
    (ψ : Module.End R g) :
    formalEndComp φ (elemFormalEnd m ψ) k = φ k := by
  rw [formalEndComp_apply, sum_antidiagonal_eq_single_zero_right
    (fun i j ↦ φ i ∘ₗ elemFormalEnd m ψ j) k
    (fun _ j hj _ ↦ by rw [elemFormalEnd_eq_zero_of_lt (by omega) (by omega) ψ,
      LinearMap.comp_zero])]
  simp [elemFormalEnd_zero]

private structure StepState {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (D : FormalDeformation mul₁ mul₂) (m : ℕ) where
  defm : FormalDeformation mul₁ mul₂
  iso : FormalIsomorphism defm D
  vanish : ∀ k : ℕ, 1 ≤ k → k ≤ m → defm.π₁ k = 0 ∧ defm.π₂ k = 0

private def buildStepState {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (hcohom : ∀ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g,
      IsCompatiblePreLieTwoCocycle mul₁ mul₂ ω₁ ω₂ →
        IsCompatiblePreLieTwoCoboundary mul₁ mul₂ ω₁ ω₂)
    (D : FormalDeformation mul₁ mul₂) : (m : ℕ) → StepState D m
  | 0 =>
    { defm := D
      iso := FormalIsomorphism.refl D
      vanish := fun k hk1 hk0 ↦ by omega }
  | m + 1 =>
    let prev := buildStepState hcohom D m
    have hcoc : IsCompatiblePreLieTwoCocycle mul₁ mul₂
        (prev.defm.π₁ (m + 1)) (prev.defm.π₂ (m + 1)) :=
      prev.defm.isCompatiblePreLieTwoCocycle_of_min (by omega)
        (fun k hk1 hkm ↦ prev.vanish k hk1 (by omega))
    have hcob : ∃ N : Module.End R g,
        prev.defm.π₁ (m + 1) = LinearMap.nijenhuisBilin mul₁ N ∧
        prev.defm.π₂ (m + 1) = LinearMap.nijenhuisBilin mul₂ N :=
      isCompatiblePreLieTwoCoboundary_iff.mp (hcohom _ _ hcoc)
    let N : Module.End R g := Classical.choose hcob
    have hN : prev.defm.π₁ (m + 1) = LinearMap.nijenhuisBilin mul₁ N ∧
        prev.defm.π₂ (m + 1) = LinearMap.nijenhuisBilin mul₂ N :=
      Classical.choose_spec hcob
    let Ψ := elemFormalEnd (m + 1) (-N)
    have hΨ0 : Ψ 0 = LinearMap.id := elemFormalEnd_zero (m + 1) (-N)
    { defm := conjFormalDeformation prev.defm Ψ hΨ0
      iso := (conjFormalIso prev.defm Ψ hΨ0).trans prev.iso
      vanish := fun k hk1 hkm ↦ by
        by_cases hkeq : k = m + 1
        · subst hkeq
          refine ⟨?_, ?_⟩
          · change conjBilin Ψ prev.defm.π₁ (m + 1) = 0
            rw [conjBilin_elemFormalEnd_self (by omega) (-N)
              (fun j hj1 hjm ↦ (prev.vanish j hj1 (by omega)).1),
              prev.defm.π₁_zero, hN.1]
            ext x y
            simp only [LinearMap.add_apply, LinearMap.nijenhuisBilin_apply, LinearMap.neg_apply,
              LinearMap.zero_apply, map_neg]
            abel
          · change conjBilin Ψ prev.defm.π₂ (m + 1) = 0
            rw [conjBilin_elemFormalEnd_self (by omega) (-N)
              (fun j hj1 hjm ↦ (prev.vanish j hj1 (by omega)).2),
              prev.defm.π₂_zero, hN.2]
            ext x y
            simp only [LinearMap.add_apply, LinearMap.nijenhuisBilin_apply, LinearMap.neg_apply,
              LinearMap.zero_apply, map_neg]
            abel
        · exact ⟨conjBilin_elemFormalEnd_lt (by omega) (-N)
              (prev.vanish k hk1 (by omega)).1,
            conjBilin_elemFormalEnd_lt (by omega) (-N)
              (prev.vanish k hk1 (by omega)).2⟩ }

private lemma buildStepState_iso_φ_stable {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (hcohom : ∀ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g,
      IsCompatiblePreLieTwoCocycle mul₁ mul₂ ω₁ ω₂ →
        IsCompatiblePreLieTwoCoboundary mul₁ mul₂ ω₁ ω₂)
    (D : FormalDeformation mul₁ mul₂) {k m : ℕ} (hkm : k ≤ m) :
    (buildStepState hcohom D m).iso.φ k = (buildStepState hcohom D k).iso.φ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep :
        (buildStepState hcohom D (k + d + 1)).iso.φ k =
          (buildStepState hcohom D (k + d)).iso.φ k := by
      dsimp only [buildStepState, FormalIsomorphism.trans, conjFormalIso]
      exact formalEndComp_elemFormalEnd_lt
        (buildStepState hcohom D (k + d)).iso.φ (by omega) _
    exact hstep.trans (ih (Nat.le_add_right k d))

private lemma seriesCoeff_formalEndMap_congr {φ₁ φ₂ : ℕ → Module.End R g} {n : ℕ}
    (hφ : ∀ k : ℕ, k ≤ n → φ₁ k = φ₂ k) (f : PowerSeries g) :
    seriesCoeff (R := R) n (formalEndMap φ₁ f) =
      seriesCoeff (R := R) n (formalEndMap φ₂ f) := by
  simp only [seriesCoeff_formalEndMap]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [hφ p.1 (by omega)]

private lemma seriesCoeff_formalBilinMul_congr {π₁ π₂ : ℕ → g →ₗ[R] g →ₗ[R] g}
    {f₁ f₂ h₁ h₂ : PowerSeries g} {n : ℕ}
    (hπ : ∀ k : ℕ, k ≤ n → π₁ k = π₂ k)
    (hf : ∀ k : ℕ, k ≤ n → seriesCoeff (R := R) k f₁ = seriesCoeff (R := R) k f₂)
    (hh : ∀ k : ℕ, k ≤ n → seriesCoeff (R := R) k h₁ = seriesCoeff (R := R) k h₂) :
    seriesCoeff (R := R) n (formalBilinMul π₁ f₁ h₁) =
      seriesCoeff (R := R) n (formalBilinMul π₂ f₂ h₂) := by
  simp only [seriesCoeff_formalBilinMul]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_antidiagonal] at hp hq
  rw [hπ q.1 (by omega), hf q.2 (by omega), hh p.2 (by omega)]

private lemma seriesCoeff_formalEndMap_formalBilinMul_congr (φ : ℕ → Module.End R g)
    {π₁ π₂ : ℕ → g →ₗ[R] g →ₗ[R] g} {n : ℕ}
    (hπ : ∀ k : ℕ, k ≤ n → π₁ k = π₂ k) (f h : PowerSeries g) :
    seriesCoeff (R := R) n (formalEndMap φ (formalBilinMul π₁ f h)) =
      seriesCoeff (R := R) n (formalEndMap φ (formalBilinMul π₂ f h)) := by
  simp only [seriesCoeff_formalEndMap]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  congr 1
  exact seriesCoeff_formalBilinMul_congr (fun k hkp ↦ hπ k (by omega))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **Cohomological rigidity theorem**: if the second cohomology of a compatible pre-Lie pair
`(mul₁, mul₂)` vanishes (every $2$-cocycle is a $2$-coboundary), then `(mul₁, mul₂)` is rigid. -/
theorem isRigid_of_trivial_second_cohomology {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (hcohom : ∀ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g,
      IsCompatiblePreLieTwoCocycle mul₁ mul₂ ω₁ ω₂ →
        IsCompatiblePreLieTwoCoboundary mul₁ mul₂ ω₁ ω₂) :
    IsRigid mul₁ mul₂ := by
  intro D
  let st := buildStepState hcohom D
  let Φ : ℕ → Module.End R g := fun n ↦ (st n).iso.φ n
  have hagree (n k : ℕ) (hkn : k ≤ n) : Φ k = (st n).iso.φ k :=
    (buildStepState_iso_φ_stable hcohom D hkn).symm
  have hconst₁ (n k : ℕ) (hkn : k ≤ n) :
      (constFormalDeformation mul₁ mul₂ D.isCompatiblePreLie_base).π₁ k = (st n).defm.π₁ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp [(st n).defm.π₁_zero]
    · simp [hk0, ((st n).vanish k (by omega) hkn).1]
  have hconst₂ (n k : ℕ) (hkn : k ≤ n) :
      (constFormalDeformation mul₁ mul₂ D.isCompatiblePreLie_base).π₂ k = (st n).defm.π₂ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp [(st n).defm.π₂_zero]
    · simp [hk0, ((st n).vanish k (by omega) hkn).2]
  have hIsoConst :
      FormalIsomorphism (constFormalDeformation mul₁ mul₂ D.isCompatiblePreLie_base) D :=
    { φ := Φ
      φ_zero := (st 0).iso.φ_zero
      map_mul₁ := fun f h ↦ powerSeries_ext (R := R) fun n ↦ by
        rw [seriesCoeff_formalEndMap_congr (hagree n),
          seriesCoeff_formalEndMap_formalBilinMul_congr (st n).iso.φ (hconst₁ n) f h]
        conv_rhs =>
          rw [seriesCoeff_formalBilinMul_congr (fun _ _ ↦ rfl)
            (fun k hkn ↦ seriesCoeff_formalEndMap_congr (fun j hjk ↦ hagree n j (by omega)) f)
            (fun k hkn ↦ seriesCoeff_formalEndMap_congr (fun j hjk ↦ hagree n j (by omega)) h)]
        exact congrArg (seriesCoeff (R := R) n) ((st n).iso.map_mul₁ f h)
      map_mul₂ := fun f h ↦ powerSeries_ext (R := R) fun n ↦ by
        rw [seriesCoeff_formalEndMap_congr (hagree n),
          seriesCoeff_formalEndMap_formalBilinMul_congr (st n).iso.φ (hconst₂ n) f h]
        conv_rhs =>
          rw [seriesCoeff_formalBilinMul_congr (fun _ _ ↦ rfl)
            (fun k hkn ↦ seriesCoeff_formalEndMap_congr (fun j hjk ↦ hagree n j (by omega)) f)
            (fun k hkn ↦ seriesCoeff_formalEndMap_congr (fun j hjk ↦ hagree n j (by omega)) h)]
        exact congrArg (seriesCoeff (R := R) n) ((st n).iso.map_mul₂ f h) }
  exact ⟨hIsoConst.symm⟩

end FormalIsomorphismAndRigidity

end Papers.arxiv_2302_07178
