module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. N. Arzikulov, I. A. Karimjanov, S. M.
   Umrzaqov, "Local and 2-local automorphisms of finite-dimensional nilpotent associative
   algebras", arXiv:2305.13720, https://arxiv.org/abs/2305.13720. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13720.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Automorphisms of Null-Filiform and Filiform Associative Algebras (`arXiv:2305.13720v1`, Section 2)

This module formalizes Section 2 of `arXiv:2305.13720v1` (`main.tex`, lines 152–295), characterizing
the automorphism groups of the null-filiform associative algebra $\mu_0$ (Theorem 2.1) and the four
filiform associative algebras $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$ for $n > 3$
(Theorems 2.2–2.5) via a master characterization for `FiliformModel F n α γ`.
-/

public section

namespace Papers.arxiv_2305_13720

/-! ### 1. Convolution laws for `homPolyCoeff` and endomorphisms of $\mu_0$ -/

section HomPolyCoeffConvolution
variable {R : Type*} [CommRing R] {n : ℕ}

/-- One-step convolution recurrence for `homPolyCoeff` when $i \ge 1$. -/
theorem homPolyCoeff_succ (a : Fin n → R) {i : ℕ} (hi : 1 ≤ i) (k : Fin n) :
    homPolyCoeff a (i + 1) k = ∑ p ∈ Finset.univ.filter
      (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1), a p.1 * homPolyCoeff a i p.2 := by
  simp only [homPolyCoeff_def, Finset.mul_sum]
  rw [← Finset.sum_sigma (s := Finset.univ.filter _) (t := fun p : Fin n × Fin n ↦
    Finset.univ.filter fun κ : Fin i → Fin n ↦ ∑ r : Fin i, ((κ r).1 + 1) = p.2.1 + 1)
    (f := fun x ↦ a x.1.1 * ∏ r : Fin i, a (x.2 r))]
  have hge (κ : Fin (i + 1) → Fin n) : 1 ≤ ∑ r : Fin i, ((κ r.succ).1 + 1) := by
    have : i ≤ ∑ r : Fin i, ((κ r.succ).1 + 1) := by
      simpa using Finset.sum_le_sum fun (r : Fin i) (_ : r ∈ Finset.univ) ↦
        Nat.le_add_left 1 (κ r.succ).1
    omega
  refine Finset.sum_bij
    (fun κ hκ ↦
      have hsum : ((κ 0).1 + 1) + ∑ r : Fin i, ((κ r.succ).1 + 1) = k.1 + 1 := by
        have h := (Finset.mem_filter.mp hκ).2; rwa [Fin.sum_univ_succ] at h
      have := hge κ; ⟨(κ 0, ⟨(∑ r : Fin i, ((κ r.succ).1 + 1)) - 1, by omega⟩), fun r ↦ κ r.succ⟩)
    (fun κ hκ ↦ by
      have hsum : ((κ 0).1 + 1) + ∑ r : Fin i, ((κ r.succ).1 + 1) = k.1 + 1 := by
        have h := (Finset.mem_filter.mp hκ).2; rwa [Fin.sum_univ_succ] at h
      have := hge κ; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega⟩)
    (fun κ₁ _ κ₂ _ h ↦ by
      have h0 : κ₁ 0 = κ₂ 0 := congrArg (fun x ↦ x.1.1) h
      have hs : (fun r : Fin i ↦ κ₁ r.succ) = (fun r : Fin i ↦ κ₂ r.succ) := congrArg Sigma.snd h
      funext r; exact Fin.cases h0 (fun r' ↦ congrFun hs r') r)
    (fun x hx ↦ by
      rcases x with ⟨⟨p₁, p₂⟩, κ'⟩; rcases Finset.mem_sigma.mp hx with ⟨hp, hκ'⟩
      rw [Finset.mem_filter] at hp hκ'; rcases hp with ⟨_, hp⟩; rcases hκ' with ⟨_, hκ'⟩
      dsimp at hp hκ'; refine ⟨Fin.cons p₁ κ', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ]; omega
      · ext <;> first | rfl | (simp only [Fin.cons_succ]; omega))
    (fun κ _ ↦ by rw [Fin.prod_univ_succ])
private def mu0PowVec (a : Fin n → R) (i : ℕ) : Mu0 R n := ⟨fun k ↦ homPolyCoeff a i k⟩
private lemma mu0PowVec_one (a : Fin n → R) : mu0PowVec a 1 = ⟨a⟩ := by
  ext k; exact homPolyCoeff_one a k
private lemma mu0PowVec_succ (a : Fin n → R) {i : ℕ} (hi : 1 ≤ i) :
    mu0PowVec a (i + 1) = ⟨a⟩ * mu0PowVec a i := by ext k; exact homPolyCoeff_succ a hi k
private lemma mu0PowVec_add (a : Fin n → R) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    mu0PowVec a (i + j) = mu0PowVec a i * mu0PowVec a j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi; induction m with
  | zero => rw [add_zero, add_comm 1 j, mu0PowVec_succ a hj, mu0PowVec_one]
  | succ m ih =>
      have hm1 : 1 ≤ 1 + m := by omega
      rw [show 1 + (m + 1) + j = (1 + m + j) + 1 by omega, mu0PowVec_succ a (by omega), ih hm1,
        ← mul_assoc, ← mu0PowVec_succ a hm1, show (1 + m) + 1 = 1 + (m + 1) by omega]
/-- General two-factor convolution identity for `homPolyCoeff` when $i, j \ge 1$. -/
theorem homPolyCoeff_add (a : Fin n → R) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (k : Fin n) :
    homPolyCoeff a (i + j) k = ∑ p ∈ Finset.univ.filter
      (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
      homPolyCoeff a i p.1 * homPolyCoeff a j p.2 :=
  congrArg (fun u : Mu0 R n ↦ u.coords k) (mu0PowVec_add a hi hj)
/-- Canonical linear endomorphism of $\mu_0$ determined by first-column coefficients `a`. -/
def mu0EndOfCoeffs (a : Fin n → R) : Mu0 R n →ₗ[R] Mu0 R n where
  toFun x := ⟨fun j ↦ ∑ i : Fin n, x.coords i * homPolyCoeff a (i.1 + 1) j⟩
  map_add' x y := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext j; simp [mul_assoc, Finset.mul_sum]
@[simp] theorem mu0EndOfCoeffs_coords (a : Fin n → R) (x : Mu0 R n) (j : Fin n) :
    (mu0EndOfCoeffs a x).coords j = ∑ i : Fin n, x.coords i * homPolyCoeff a (i.1 + 1) j := by rfl
theorem mu0EndOfCoeffs_e_coords (a : Fin n → R) (i j : Fin n) :
    (mu0EndOfCoeffs a (Mu0.e R n i)).coords j = homPolyCoeff a (i.1 + 1) j := by
  simp [mu0EndOfCoeffs_coords, Mu0.e_coords]
theorem mu0EndOfCoeffs_e (a : Fin n → R) (i : Fin n) :
    mu0EndOfCoeffs a (Mu0.e R n i) = ⟨fun j ↦ homPolyCoeff a (i.1 + 1) j⟩ := by
  ext j; exact mu0EndOfCoeffs_e_coords a i j
theorem mu0EndOfCoeffs_e_zero_coords [NeZero n] (a : Fin n → R) (j : Fin n) :
    (mu0EndOfCoeffs a (Mu0.e R n 0)).coords j = a j := by
  rw [mu0EndOfCoeffs_e_coords, Fin.val_zero, zero_add, homPolyCoeff_one]
private lemma mu0_map_mul_of_basis (φ : Mu0 R n →ₗ[R] Mu0 R n)
    (h : ∀ i j : Fin n, φ (Mu0.e R n i * Mu0.e R n j) = φ (Mu0.e R n i) * φ (Mu0.e R n j))
    (x y : Mu0 R n) : φ (x * y) = φ x * φ y := by
  conv_lhs => rw [Mu0.eq_sum_coords_smul_e x, Mu0.eq_sum_coords_smul_e y]
  conv_rhs => rw [Mu0.eq_sum_coords_smul_e x, Mu0.eq_sum_coords_smul_e y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, h]
/-- For every `a : Fin n → R`, `mu0EndOfCoeffs a` is a multiplicative endomorphism of $\mu_0$. -/
theorem mu0EndOfCoeffs_map_mul (a : Fin n → R) (x y : Mu0 R n) :
    mu0EndOfCoeffs a (x * y) = mu0EndOfCoeffs a x * mu0EndOfCoeffs a y := by
  refine mu0_map_mul_of_basis (mu0EndOfCoeffs a) (fun i j ↦ ?_) x y
  ext k; rw [Mu0.mul_coords]; simp only [mu0EndOfCoeffs_e_coords]
  rw [← homPolyCoeff_add a (Nat.le_add_left 1 i.1) (Nat.le_add_left 1 j.1) k]
  by_cases hij : i.1 + j.1 + 1 < n
  · rw [Mu0.e_mul_e_of_lt hij, mu0EndOfCoeffs_e_coords]
    exact congrArg (fun m ↦ homPolyCoeff a m k) (by dsimp; omega)
  · rw [Mu0.e_mul_e_of_ge (by omega), map_zero, Mu0.zero_coords, Pi.zero_apply,
      homPolyCoeff_eq_zero_of_lt _ (by omega)]
end HomPolyCoeffConvolution

/-! ### 2. Theorem 2.1: Description of automorphisms of $\mu_0$ -/

section Mu0Automorphisms
variable {R F : Type*} [CommRing R] [Field F] {n : ℕ}
instance : FiniteDimensional F (Mu0 F n) := Module.Finite.of_basis (Mu0.basis F n)
/-- Predicate stating that $\varphi : \mu_0 \to \mu_0$ has the basis expansion form of Theorem 2.1
(`main.tex`, display (1), lines 160–166) with parameters `a : Fin n → R`. -/
def IsMu0AutomorphismForm [NeZero n] (φ : Mu0 R n →ₗ[R] Mu0 R n) (a : Fin n → R) : Prop :=
  IsUnit (a 0) ∧ φ (Mu0.e R n 0) = ∑ i : Fin n, a i • Mu0.e R n i ∧
    ∀ i : Fin n, 1 ≤ i.1 → φ (Mu0.e R n i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), homPolyCoeff a (i.1 + 1) j • Mu0.e R n j
theorem mu0EndOfCoeffs_injective [NeZero n] (a : Fin n → F) (ha : a 0 ≠ 0) :
    Function.Injective (mu0EndOfCoeffs a) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
  have hcoord : ∀ m : ℕ, (hm : m < n) → x.coords ⟨m, hm⟩ = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hxm : (mu0EndOfCoeffs a x).coords ⟨m, hm⟩ = 0 := by
        rw [hx, Mu0.zero_coords, Pi.zero_apply]
      rw [mu0EndOfCoeffs_coords, Finset.sum_eq_single (⟨m, hm⟩ : Fin n) (fun i _ hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim), homPolyCoeff_diag a ⟨m, hm⟩] at hxm
      · exact (mul_eq_zero.mp hxm).resolve_right (pow_ne_zero (m + 1) ha)
      · rcases Nat.lt_trichotomy i.1 m with hlt | heq | hgt
        · rw [ih i.1 hlt i.2, zero_mul]
        · exact (hne (Fin.ext heq)).elim
        · rw [homPolyCoeff_eq_zero_of_lt a (by dsimp; omega), mul_zero]
  ext i; exact hcoord i.1 i.2
theorem mu0EndOfCoeffs_bijective [NeZero n] (a : Fin n → F) (ha : a 0 ≠ 0) :
    Function.Bijective (mu0EndOfCoeffs a) :=
  ⟨mu0EndOfCoeffs_injective a ha,
    LinearMap.injective_iff_surjective.mp (mu0EndOfCoeffs_injective a ha)⟩
/-- Constructive automorphism of $\mu_0$ associated to `a : Fin n → F` with `a 0 ≠ 0`. -/
noncomputable def mu0AutomorphismOfCoeffs [NeZero n] (a : Fin n → F) (ha : a 0 ≠ 0) :
    Mu0 F n ≃ₙₐ[F] Mu0 F n :=
  let e := LinearEquiv.ofBijective (mu0EndOfCoeffs a) (mu0EndOfCoeffs_bijective a ha)
  nonUnitalAlgEquivOfLinearEquiv e
    (show ∀ x y : Mu0 F n, e (x * y) = e x * e y from mu0EndOfCoeffs_map_mul a)
@[simp] theorem mu0AutomorphismOfCoeffs_apply [NeZero n] (a : Fin n → F) (ha : a 0 ≠ 0)
    (x : Mu0 F n) : mu0AutomorphismOfCoeffs a ha x = mu0EndOfCoeffs a x := by
  simp [mu0AutomorphismOfCoeffs]
@[simp] theorem mu0AutomorphismOfCoeffs_toLinearMap [NeZero n] (a : Fin n → F) (ha : a 0 ≠ 0) :
    (nonUnitalAlgEquivToLinearEquiv (mu0AutomorphismOfCoeffs a ha)).toLinearMap =
      mu0EndOfCoeffs a := by ext x j; simp
/-- **Theorem 2.1** (`\label{3.1}`, `main.tex`, lines 156–167): $\varphi : \mu_0 \to \mu_0$ is an
automorphism iff $\varphi$ is given by `homPolyCoeff` of $a = \varphi(e_1)$ with $a_1 \ne 0$. -/
theorem mu0_automorphism_iff [NeZero n] (φ : Mu0 F n →ₗ[F] Mu0 F n) :
    (∃ ψ : Mu0 F n ≃ₙₐ[F] Mu0 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ) ↔
      ∃ a : Fin n → F, a 0 ≠ 0 ∧ (∀ j : Fin n, (φ (Mu0.e F n 0)).coords j = a j) ∧
        ∀ i j : Fin n, (φ (Mu0.e F n i)).coords j = homPolyCoeff a (i.1 + 1) j := by
  constructor
  · rintro ⟨ψ, rfl⟩
    let φ' := (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap
    let a : Fin n → F := (φ' (Mu0.e F n 0)).coords
    have hmul (x y : Mu0 F n) : φ' (x * y) = φ' x * φ' y := by simp [φ', map_mul]
    have he0 : φ' (Mu0.e F n 0) = mu0EndOfCoeffs a (Mu0.e F n 0) := by
      ext j; rw [mu0EndOfCoeffs_e_zero_coords]
    have he : ∀ m : ℕ, (hm : m < n) →
        φ' (Mu0.e F n ⟨m, hm⟩) = mu0EndOfCoeffs a (Mu0.e F n ⟨m, hm⟩) := by
      intro m; induction m with
      | zero => intro hm; rw [show (⟨0, hm⟩ : Fin n) = 0 from Fin.ext rfl, he0]
      | succ m ih =>
        intro hm; have h0 : (⟨0, NeZero.pos n⟩ : Fin n) = 0 := Fin.ext rfl
        have hprod : Mu0.e F n 0 * Mu0.e F n ⟨m, by omega⟩ = Mu0.e F n ⟨m + 1, hm⟩ := by
          rw [← h0]; simpa [zero_add] using Mu0.e_mul_e_of_lt (R := F)
            (i := ⟨0, NeZero.pos n⟩) (j := ⟨m, by omega⟩) (by dsimp; omega)
        rw [← hprod, hmul, he0, ih (by omega), ← mu0EndOfCoeffs_map_mul]
    have hφ_eq : φ' = mu0EndOfCoeffs a :=
      (Mu0.basis F n).ext fun i ↦ by simpa [Mu0.basis_eq_e] using he i.1 i.2
    have ha0 : a 0 ≠ 0 := fun hzero ↦ by
      let ilast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      have hlast : φ' (Mu0.e F n ilast) = 0 := by
        rw [hφ_eq]; ext j; rw [mu0EndOfCoeffs_e_coords, Mu0.zero_coords, Pi.zero_apply]
        by_cases hj : j.1 < n - 1
        · exact homPolyCoeff_eq_zero_of_lt a (by dsimp [ilast]; omega)
        · rw [show j = ilast from Fin.ext (by dsimp [ilast]; omega), homPolyCoeff_diag, hzero,
            zero_pow (by omega)]
      have he_zero := (nonUnitalAlgEquivToLinearEquiv ψ).injective (hlast.trans (map_zero φ').symm)
      have h10 : (1 : F) = 0 := by
        simpa [Mu0.e_coords] using congrArg (fun u : Mu0 F n ↦ u.coords ilast) he_zero
      exact one_ne_zero h10
    refine ⟨a, ha0, fun _ ↦ rfl, fun i j ↦ ?_⟩
    change (φ' (Mu0.e F n i)).coords j = _; rw [hφ_eq, mu0EndOfCoeffs_e_coords]
  · rintro ⟨a, ha0, _, hcoords⟩
    refine ⟨mu0AutomorphismOfCoeffs a ha0, ?_⟩; rw [mu0AutomorphismOfCoeffs_toLinearMap]
    refine (Mu0.basis F n).ext fun i ↦ ?_; ext j; simp [Mu0.basis_eq_e, hcoords i j]
/-- Basis-expansion version of **Theorem 2.1** (`\label{3.1}`, `main.tex`, display (1)). -/
theorem mu0_automorphism_iff_form [NeZero n] (φ : Mu0 F n →ₗ[F] Mu0 F n) :
    (∃ ψ : Mu0 F n ≃ₙₐ[F] Mu0 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ) ↔
      ∃ a : Fin n → F, IsMu0AutomorphismForm φ a := by
  rw [mu0_automorphism_iff]
  refine ⟨fun ⟨a, ha0, he0, hei⟩ ↦ ⟨a, isUnit_iff_ne_zero.mpr ha0,
      by ext j; simp [he0 j, Mu0.e_coords], ?_⟩,
    fun ⟨a, ha0, he0, hei⟩ ↦ ⟨a, isUnit_iff_ne_zero.mp ha0,
      fun j ↦ by simpa [Mu0.e_coords] using congrArg (fun u : Mu0 F n ↦ u.coords j) he0, ?_⟩⟩
  · intro i _; ext j; rw [hei i j, Mu0.sum_coords]
    simp only [Mu0.smul_coords, Pi.smul_apply, smul_eq_mul, Mu0.e_coords, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hle <;> first | rfl |
      exact homPolyCoeff_eq_zero_of_lt a (by rw [Fin.le_iff_val_le_val] at hle; omega)
  · intro i j; by_cases hi : i.1 = 0
    · rw [show i = 0 from Fin.ext hi, Fin.val_zero, zero_add, homPolyCoeff_one]
      simpa [Mu0.e_coords] using congrArg (fun u : Mu0 F n ↦ u.coords j) he0
    · have h := congrArg (fun u : Mu0 F n ↦ u.coords j) (hei i (by omega))
      rw [Mu0.sum_coords] at h
      simp only [Mu0.smul_coords, Pi.smul_apply, smul_eq_mul, Mu0.e_coords, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [h]; split_ifs with hle <;> first | rfl |
        (symm; exact homPolyCoeff_eq_zero_of_lt a (by rw [Fin.le_iff_val_le_val] at hle; omega))
end Mu0Automorphisms

/-! ### 3. Master automorphism characterization for `FiliformModel F n α γ` ($n > 3$) -/

section FiliformModelAutomorphisms
variable {R F : Type*} [CommRing R] [Field F] {n : ℕ} {α γ : R}
instance {α' γ' : F} : FiniteDimensional F (FiliformModel F n α' γ') :=
  Module.Finite.of_basis (FiliformModel.basis F n α' γ')
/-- Matrix entry `(φ (e_i)).coords j` of the candidate filiform algebra endomorphism determined by
parameters `a : Fin n → R` and `b_n2, b_n1, b_n : R` (`main.tex`, Theorems 2.2–2.5). -/
def filiformParamEntry (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) (i j : Fin n) : R :=
  if i.1 = 0 then a j
  else if i.1 = 1 then
    (if j.1 + 1 < n then homPolyCoeff a 2 j else 0) +
      (if h : 3 ≤ n ∧ j.1 + 2 = n then
        α * a ⟨0, by omega⟩ * a ⟨n - 1, by omega⟩ + γ * a ⟨n - 1, by omega⟩ * a ⟨n - 1, by omega⟩
      else 0)
  else if i.1 + 1 < n then if j.1 + 1 < n then homPolyCoeff a (i.1 + 1) j else 0
  else if j.1 + 3 = n then b_n2 else if j.1 + 2 = n then b_n1
  else if j.1 + 1 = n then b_n else 0
/-- Parameterized linear endomorphism of `FiliformModel R n α γ` (`main.tex`, Theorems 2.2–2.5). -/
def filiformEndOfParams (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) :
    FiliformModel R n α γ →ₗ[R] FiliformModel R n α γ where
  toFun x := ⟨fun j ↦ ∑ i : Fin n, x.coords i * filiformParamEntry a b_n2 b_n1 b_n α γ i j⟩
  map_add' x y := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext j; simp [mul_assoc, Finset.mul_sum]
@[simp] theorem filiformEndOfParams_coords (a : Fin n → R) (b_n2 b_n1 b_n α γ : R)
    (x : FiliformModel R n α γ) (j : Fin n) : (filiformEndOfParams a b_n2 b_n1 b_n α γ x).coords j =
      ∑ i : Fin n, x.coords i * filiformParamEntry a b_n2 b_n1 b_n α γ i j := by rfl
theorem filiformEndOfParams_e_coords (a : Fin n → R) (b_n2 b_n1 b_n α γ : R)
    (i j : Fin n) : (filiformEndOfParams a b_n2 b_n1 b_n α γ (FiliformModel.e R n α γ i)).coords j =
      filiformParamEntry a b_n2 b_n1 b_n α γ i j := by
  simp [filiformEndOfParams_coords, FiliformModel.e_coords]
theorem filiformEndOfParams_e_zero (hn : 0 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) :
    filiformEndOfParams a b_n2 b_n1 b_n α γ (FiliformModel.e R n α γ ⟨0, hn⟩) = ⟨a⟩ := by
  ext j; rw [filiformEndOfParams_e_coords]; simp [filiformParamEntry]
theorem filiformEndOfParams_e_one (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) :
    filiformEndOfParams a b_n2 b_n1 b_n α γ (FiliformModel.e R n α γ ⟨1, by omega⟩) =
      (⟨a⟩ : FiliformModel R n α γ) * ⟨a⟩ := by
  ext j; rw [filiformEndOfParams_e_coords, FiliformModel.mul_coords]; dsimp [filiformParamEntry]
  congr 1; split_ifs with hj <;> [skip; rfl]
  rw [homPolyCoeff_succ a le_rfl j]; refine Finset.sum_congr rfl fun p _ ↦ by rw [homPolyCoeff_one]
private lemma filiformParamEntry_last (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R)
    (j : Fin n) : filiformParamEntry a b_n2 b_n1 b_n α γ ⟨n - 1, by omega⟩ j =
      if j.1 + 3 = n then b_n2 else if j.1 + 2 = n then b_n1
      else if j.1 + 1 = n then b_n else 0 := by
  dsimp [filiformParamEntry]; split_ifs <;> (first | rfl | omega)
private lemma filiformParamEntry_last_lt (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R)
    {j : Fin n} (hj : j.1 < n - 3) :
    filiformParamEntry a b_n2 b_n1 b_n α γ ⟨n - 1, by omega⟩ j = 0 := by
  rw [filiformParamEntry_last hn]; split_ifs <;> (first | rfl | omega)
private lemma filiformParamEntry_last_n3 (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) :
    filiformParamEntry a b_n2 b_n1 b_n α γ ⟨n - 1, by omega⟩ ⟨n - 3, by omega⟩ = b_n2 := by
  rw [filiformParamEntry_last hn]; dsimp; split_ifs <;> (first | rfl | omega)
private lemma filiformParamEntry_last_n1 (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) :
    filiformParamEntry a b_n2 b_n1 b_n α γ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = b_n := by
  rw [filiformParamEntry_last hn]; dsimp; split_ifs <;> (first | rfl | omega)
theorem filiformEndOfParams_e_last (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R) :
    filiformEndOfParams a b_n2 b_n1 b_n α γ (FiliformModel.e R n α γ ⟨n - 1, by omega⟩) =
      b_n2 • FiliformModel.e R n α γ ⟨n - 3, by omega⟩ +
        b_n1 • FiliformModel.e R n α γ ⟨n - 2, by omega⟩ +
        b_n • FiliformModel.e R n α γ ⟨n - 1, by omega⟩ := by
  ext j; rw [filiformEndOfParams_e_coords, filiformParamEntry_last hn]
  simp only [FiliformModel.add_coords, FiliformModel.smul_coords, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, FiliformModel.e_coords, Fin.ext_iff]
  split_ifs <;> (first | (exfalso; omega) | ring)
private lemma filiformParamEntry_eq_homPolyCoeff_of_lt (a : Fin n → R) (b_n2 b_n1 b_n α γ : R)
    {i j : Fin n} (hi : i.1 + 1 < n) (hj : j.1 + 2 < n) :
    filiformParamEntry a b_n2 b_n1 b_n α γ i j = homPolyCoeff a (i.1 + 1) j := by
  unfold filiformParamEntry; by_cases hi0 : i.1 = 0
  · simp [hi0, homPolyCoeff_one]
  · by_cases hi1 : i.1 = 1 <;>
      simp [hi0, hi1, hi, show j.1 + 1 < n by omega, show ¬ (3 ≤ n ∧ j.1 + 2 = n) by omega]
private lemma filiformParamEntry_mid (a : Fin n → R) (b_n2 b_n1 b_n α γ : R)
    {i : Fin n} (hi2 : 2 ≤ i.1) (hin : i.1 + 1 < n) (j : Fin n) :
    filiformParamEntry a b_n2 b_n1 b_n α γ i j =
      if j.1 + 1 < n then homPolyCoeff a (i.1 + 1) j else 0 := by
  unfold filiformParamEntry; simp [show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, hin]
private lemma filiformParamEntry_zero_of_pos_of_lt (hn : 3 < n) (a : Fin n → R)
    (b_n2 b_n1 b_n α γ : R) {i : Fin n} (hi0 : 0 < i.1) (hin : i.1 + 1 < n) :
    filiformParamEntry a b_n2 b_n1 b_n α γ i ⟨0, by omega⟩ = 0 ∧
      filiformParamEntry a b_n2 b_n1 b_n α γ i ⟨n - 1, by omega⟩ = 0 := by
  refine ⟨?_, by
    unfold filiformParamEntry; by_cases hi1 : i.1 = 1 <;>
      simp [show i.1 ≠ 0 by omega, hi1, hin, show ¬ ((n - 1) + 1 < n) by omega,
        show ¬ (3 ≤ n ∧ (n - 1) + 2 = n) by omega]⟩
  rw [filiformParamEntry_eq_homPolyCoeff_of_lt a b_n2 b_n1 b_n α γ hin (by dsimp; omega)]
  exact homPolyCoeff_eq_zero_of_lt a (by dsimp; omega)
private lemma filiformEndOfParams_e_second_last (hn : 3 < n) (a : Fin n → R)
    (b_n2 b_n1 b_n α γ : R) :
    filiformEndOfParams a b_n2 b_n1 b_n α γ (FiliformModel.e R n α γ ⟨n - 2, by omega⟩) =
      (a ⟨0, by omega⟩ ^ (n - 1)) • FiliformModel.e R n α γ ⟨n - 2, by omega⟩ := by
  ext j; rw [filiformEndOfParams_e_coords, FiliformModel.smul_coords, Pi.smul_apply, smul_eq_mul,
    FiliformModel.e_coords, filiformParamEntry_mid a b_n2 b_n1 b_n α γ (by dsimp; omega)
      (by dsimp; omega)]
  by_cases hj : j = ⟨n - 2, by omega⟩
  · subst hj; have : NeZero n := ⟨by omega⟩
    simp only [show (n - 2) + 1 < n by omega, ↓reduceIte, mul_one,
      homPolyCoeff_diag (n := n) a ⟨n - 2, by omega⟩]
    exact congrArg (fun m ↦ a ⟨0, by omega⟩ ^ m) (by omega)
  · simp only [hj, ↓reduceIte, mul_zero]; split_ifs with hjlt <;> first | rfl |
      exact homPolyCoeff_eq_zero_of_lt a (by have : j.1 ≠ n - 2 := fun h ↦ hj (Fin.ext h); omega)
private lemma mul_filiformEndOfParams_e_last (hn : 3 < n) (a : Fin n → R)
    (b_n2 b_n1 b_n α γ : R) (x : FiliformModel R n α γ) :
    x * filiformEndOfParams a b_n2 b_n1 b_n α γ (FiliformModel.e R n α γ ⟨n - 1, by omega⟩) =
      (x.coords ⟨0, by omega⟩ * b_n2 +
        (α * x.coords ⟨0, by omega⟩ * b_n + γ * x.coords ⟨n - 1, by omega⟩ * b_n)) •
        FiliformModel.e R n α γ ⟨n - 2, by omega⟩ := by
  ext k; rw [FiliformModel.mul_coords, FiliformModel.smul_coords, Pi.smul_apply, smul_eq_mul,
    FiliformModel.e_coords]; by_cases hk : k = ⟨n - 2, by omega⟩
  · subst hk; simp only [show (n - 2) + 1 < n by omega, ↓reduceIte,
      show 3 ≤ n ∧ (n - 2) + 2 = n from ⟨by omega, by omega⟩, mul_one,
      filiformEndOfParams_e_coords, filiformParamEntry_last_n1 hn]; congr 1
    let p₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨n - 3, by omega⟩)
    have hp₀ : p₀ ∈ Finset.univ.filter
        (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = (⟨n - 2, by omega⟩ : Fin n).1) := by
      simp only [p₀, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [Finset.sum_eq_single p₀ (fun p hp hne ↦ ?_) (fun h ↦ (h hp₀).elim)]
    · dsimp [p₀]; rw [filiformParamEntry_last_n3 hn]
    · rw [Finset.mem_filter] at hp; have hp_sum : p.1.1 + p.2.1 + 1 = n - 2 := hp.2
      have : ¬ (p.1.1 = 0 ∧ p.2.1 = n - 3) := fun ⟨h1, h2⟩ ↦
        hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
      rw [filiformParamEntry_last_lt hn a b_n2 b_n1 b_n α γ (by omega), mul_zero]
  · simp only [hk, ↓reduceIte, mul_zero,
      show ¬ (3 ≤ n ∧ k.1 + 2 = n) from fun ⟨_, h⟩ ↦ hk (Fin.ext (by dsimp; omega)),
      ↓reduceDIte, add_zero]
    split_ifs with hk1 <;> first | rfl | refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp; have : k.1 ≠ n - 2 := fun h ↦ hk (Fin.ext h)
    rw [filiformEndOfParams_e_coords, filiformParamEntry_last_lt hn a b_n2 b_n1 b_n α γ (by omega),
      mul_zero]
private lemma filiformEndOfParams_e_last_mul (hn : 3 < n) (a : Fin n → R)
    (b_n2 b_n1 b_n α γ : R) (y : FiliformModel R n α γ) :
    filiformEndOfParams a b_n2 b_n1 b_n α γ (FiliformModel.e R n α γ ⟨n - 1, by omega⟩) * y =
      (b_n2 * y.coords ⟨0, by omega⟩ + γ * b_n * y.coords ⟨n - 1, by omega⟩) •
        FiliformModel.e R n α γ ⟨n - 2, by omega⟩ := by
  ext k; rw [FiliformModel.mul_coords, FiliformModel.smul_coords, Pi.smul_apply, smul_eq_mul,
    FiliformModel.e_coords]; by_cases hk : k = ⟨n - 2, by omega⟩
  · subst hk; simp only [show (n - 2) + 1 < n by omega, ↓reduceIte,
      show 3 ≤ n ∧ (n - 2) + 2 = n from ⟨by omega, by omega⟩, mul_one,
      filiformEndOfParams_e_coords,
      filiformParamEntry_last_lt hn a b_n2 b_n1 b_n α γ (j := ⟨0, by omega⟩) (by dsimp; omega),
      filiformParamEntry_last_n1 hn, mul_zero, zero_mul, zero_add]; congr 1
    let p₀ : Fin n × Fin n := (⟨n - 3, by omega⟩, ⟨0, by omega⟩)
    have hp₀ : p₀ ∈ Finset.univ.filter
        (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = (⟨n - 2, by omega⟩ : Fin n).1) := by
      simp only [p₀, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [Finset.sum_eq_single p₀ (fun p hp hne ↦ ?_) (fun h ↦ (h hp₀).elim)]
    · dsimp [p₀]; rw [filiformParamEntry_last_n3 hn]
    · rw [Finset.mem_filter] at hp; have hp_sum : p.1.1 + p.2.1 + 1 = n - 2 := hp.2
      have : ¬ (p.1.1 = n - 3 ∧ p.2.1 = 0) := fun ⟨h1, h2⟩ ↦
        hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
      rw [filiformParamEntry_last_lt hn a b_n2 b_n1 b_n α γ (by omega), zero_mul]
  · simp only [hk, ↓reduceIte, mul_zero,
      show ¬ (3 ≤ n ∧ k.1 + 2 = n) from fun ⟨_, h⟩ ↦ hk (Fin.ext (by dsimp; omega)),
      ↓reduceDIte, add_zero]
    split_ifs with hk1 <;> first | rfl | refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp; have : k.1 ≠ n - 2 := fun h ↦ hk (Fin.ext h)
    rw [filiformEndOfParams_e_coords, filiformParamEntry_last_lt hn a b_n2 b_n1 b_n α γ (by omega),
      zero_mul]
private lemma filiformEndOfParams_map_mul_of_lt (hn : 3 < n) (a : Fin n → R)
    (b_n2 b_n1 b_n α γ : R) {i j : Fin n} (hi : i.1 + 1 < n) (hj : j.1 + 1 < n) :
    filiformEndOfParams a b_n2 b_n1 b_n α γ
        (FiliformModel.e R n α γ i * FiliformModel.e R n α γ j) =
      filiformEndOfParams a b_n2 b_n1 b_n α γ (FiliformModel.e R n α γ i) *
        filiformEndOfParams a b_n2 b_n1 b_n α γ (FiliformModel.e R n α γ j) := by
  by_cases hij0 : i.1 = 0 ∧ j.1 = 0
  · rw [show i = ⟨0, Nat.zero_lt_of_lt hn⟩ from Fin.ext hij0.1,
      show j = ⟨0, Nat.zero_lt_of_lt hn⟩ from Fin.ext hij0.2]
    have hprod : FiliformModel.e R n α γ ⟨0, Nat.zero_lt_of_lt hn⟩ *
          FiliformModel.e R n α γ ⟨0, Nat.zero_lt_of_lt hn⟩ =
        FiliformModel.e R n α γ ⟨1, by omega⟩ := by
      simpa using FiliformModel.e_mul_e_of_lt (R := R) (α := α) (γ := γ)
        (i := ⟨0, Nat.zero_lt_of_lt hn⟩) (j := ⟨0, Nat.zero_lt_of_lt hn⟩) (by dsimp; omega)
    rw [hprod, filiformEndOfParams_e_one hn, filiformEndOfParams_e_zero (Nat.zero_lt_of_lt hn)]
  · ext k; rw [FiliformModel.mul_coords, dite_eq_right_iff.mpr fun _ ↦ by
      simp only [filiformEndOfParams_e_coords]; by_cases hj0 : j.1 = 0
      · obtain ⟨h1, h2⟩ := filiformParamEntry_zero_of_pos_of_lt hn a b_n2 b_n1 b_n α γ (by omega) hi
        simp [h1, h2]
      · obtain ⟨_, h2⟩ := filiformParamEntry_zero_of_pos_of_lt hn a b_n2 b_n1 b_n α γ (by omega) hj
        simp [h2], add_zero]
    have hsum (hk : k.1 + 1 < n) :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
          filiformParamEntry a b_n2 b_n1 b_n α γ i p.1 *
            filiformParamEntry a b_n2 b_n1 b_n α γ j p.2) = homPolyCoeff a (i.1 + j.1 + 2) k := by
      rw [show i.1 + j.1 + 2 = (i.1 + 1) + (j.1 + 1) by omega,
        homPolyCoeff_add a (Nat.le_add_left 1 i.1) (Nat.le_add_left 1 j.1) k]
      refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_filter] at hp
      rw [filiformParamEntry_eq_homPolyCoeff_of_lt a b_n2 b_n1 b_n α γ hi (by omega),
        filiformParamEntry_eq_homPolyCoeff_of_lt a b_n2 b_n1 b_n α γ hj (by omega)]
    simp only [filiformEndOfParams_e_coords]; by_cases hij : i.1 + j.1 + 2 < n
    · rw [FiliformModel.e_mul_e_of_lt hij, filiformEndOfParams_e_coords,
        filiformParamEntry_mid a b_n2 b_n1 b_n α γ (by dsimp; omega) (by dsimp; omega)]
      split_ifs with hk <;> first | exact (hsum hk).symm | rfl
    · rw [FiliformModel.e_mul_e_of_ge hj (by omega), map_zero, FiliformModel.zero_coords,
        Pi.zero_apply]
      split_ifs with hk <;>
        first | exact ((hsum hk).trans (homPolyCoeff_eq_zero_of_lt a (by omega))).symm | rfl
private lemma filiform_map_mul_of_basis (φ : FiliformModel R n α γ →ₗ[R] FiliformModel R n α γ)
    (h : ∀ i j : Fin n, φ (FiliformModel.e R n α γ i * FiliformModel.e R n α γ j) =
      φ (FiliformModel.e R n α γ i) * φ (FiliformModel.e R n α γ j))
    (x y : FiliformModel R n α γ) : φ (x * y) = φ x * φ y := by
  conv_lhs => rw [FiliformModel.eq_sum_coords_smul_e x, FiliformModel.eq_sum_coords_smul_e y]
  conv_rhs => rw [FiliformModel.eq_sum_coords_smul_e x, FiliformModel.eq_sum_coords_smul_e y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, h]
/-- For $n > 3$, `filiformEndOfParams` preserves multiplication under compatibility equations. -/
theorem filiformEndOfParams_map_mul (hn : 3 < n) (a : Fin n → R) (b_n2 b_n1 b_n α γ : R)
    (h1 : a ⟨0, by omega⟩ * b_n2 + γ * a ⟨n - 1, by omega⟩ * b_n = 0)
    (h2 : α * a ⟨0, by omega⟩ * b_n = α * a ⟨0, by omega⟩ ^ (n - 1))
    (h3 : γ * b_n ^ 2 = γ * a ⟨0, by omega⟩ ^ (n - 1)) (x y : FiliformModel R n α γ) :
    filiformEndOfParams a b_n2 b_n1 b_n α γ (x * y) =
      filiformEndOfParams a b_n2 b_n1 b_n α γ x * filiformEndOfParams a b_n2 b_n1 b_n α γ y := by
  refine filiform_map_mul_of_basis (filiformEndOfParams a b_n2 b_n1 b_n α γ) (fun i j ↦ ?_) x y
  by_cases hi : i.1 + 1 < n
  · by_cases hj : j.1 + 1 < n
    · exact filiformEndOfParams_map_mul_of_lt hn a b_n2 b_n1 b_n α γ hi hj
    · rw [show j = ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩ from
        Fin.ext (by dsimp; omega), mul_filiformEndOfParams_e_last hn]
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, Nat.zero_lt_of_lt hn⟩ from Fin.ext hi0,
          FiliformModel.e_zero_mul_e_last (by omega), map_smul,
          filiformEndOfParams_e_second_last hn, smul_smul,
          filiformEndOfParams_e_zero (Nat.zero_lt_of_lt hn)]
        congr 1; linear_combination -h1 - h2
      · obtain ⟨hz0, hzn⟩ :=
          filiformParamEntry_zero_of_pos_of_lt hn a b_n2 b_n1 b_n α γ (by omega) hi
        rw [FiliformModel.e_mul_e_last_of_pos (by omega) hi, map_zero]; simp [hz0, hzn]
  · rw [show i = ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩ from
      Fin.ext (by dsimp; omega), filiformEndOfParams_e_last_mul hn]
    by_cases hj : j.1 + 1 < n
    · rw [FiliformModel.e_last_mul_e_of_lt hj, map_zero]; by_cases hj0 : j.1 = 0
      · rw [show j = ⟨0, Nat.zero_lt_of_lt hn⟩ from Fin.ext hj0,
          filiformEndOfParams_e_zero (Nat.zero_lt_of_lt hn),
          show b_n2 * a ⟨0, by omega⟩ + γ * b_n * a ⟨n - 1, by omega⟩ = 0 by linear_combination h1,
          zero_smul]
      · obtain ⟨hz0, hzn⟩ :=
          filiformParamEntry_zero_of_pos_of_lt hn a b_n2 b_n1 b_n α γ (by omega) hj
        simp [hz0, hzn]
    · rw [show j = ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) zero_lt_one⟩ from
        Fin.ext (by dsimp; omega), FiliformModel.e_last_mul_e_last (by omega), map_smul,
        filiformEndOfParams_e_second_last hn, smul_smul, filiformEndOfParams_e_coords,
        filiformEndOfParams_e_coords,
        filiformParamEntry_last_lt hn a b_n2 b_n1 b_n α γ (j := ⟨0, by omega⟩) (by dsimp; omega),
        filiformParamEntry_last_n1 hn, mul_zero, zero_add]
      congr 1; linear_combination -h3
private lemma filiformEndOfParams_coords_zero (hn : 3 < n) (a : Fin n → R)
    (b_n2 b_n1 b_n α γ : R) (x : FiliformModel R n α γ) :
    (filiformEndOfParams a b_n2 b_n1 b_n α γ x).coords ⟨0, by omega⟩ =
      x.coords ⟨0, by omega⟩ * a ⟨0, by omega⟩ := by
  rw [filiformEndOfParams_coords]
  refine (Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun i _ hne ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by dsimp [filiformParamEntry])
  have hi0 : 0 < i.1 := by have : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega
  by_cases hin : i.1 + 1 < n
  · rw [(filiformParamEntry_zero_of_pos_of_lt hn a b_n2 b_n1 b_n α γ hi0 hin).1, mul_zero]
  · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
      filiformParamEntry_last_lt hn a b_n2 b_n1 b_n α γ (by dsimp; omega), mul_zero]
private lemma filiformEndOfParams_coords_last (hn : 3 < n) (a : Fin n → R)
    (b_n2 b_n1 b_n α γ : R) (x : FiliformModel R n α γ) (hx0 : x.coords ⟨0, by omega⟩ = 0) :
    (filiformEndOfParams a b_n2 b_n1 b_n α γ x).coords ⟨n - 1, by omega⟩ =
      x.coords ⟨n - 1, by omega⟩ * b_n := by
  rw [filiformEndOfParams_coords]
  refine (Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n) (fun i _ hne ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by rw [filiformParamEntry_last_n1 hn])
  by_cases hi0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hx0, zero_mul]
  · have hin : i.1 + 1 < n := by have : i.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
    rw [(filiformParamEntry_zero_of_pos_of_lt hn a b_n2 b_n1 b_n α γ (by omega) hin).2, mul_zero]
theorem filiformEndOfParams_injective (hn : 3 < n) (a : Fin n → F) (b_n2 b_n1 b_n α γ : F)
    (ha : a ⟨0, by omega⟩ ≠ 0) (hbn : b_n ≠ 0) :
    Function.Injective (filiformEndOfParams a b_n2 b_n1 b_n α γ) := by
  have : NeZero n := ⟨by omega⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
  have hx0 : x.coords ⟨0, by omega⟩ = 0 := by
    have h0 := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨0, by omega⟩) hx
    rw [filiformEndOfParams_coords_zero hn, FiliformModel.zero_coords, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right ha
  have hxn : x.coords ⟨n - 1, by omega⟩ = 0 := by
    have hn1 := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨n - 1, by omega⟩) hx
    rw [filiformEndOfParams_coords_last hn _ _ _ _ _ _ _ hx0, FiliformModel.zero_coords,
      Pi.zero_apply] at hn1
    exact (mul_eq_zero.mp hn1).resolve_right hbn
  have hmid : ∀ m : ℕ, (hm : m + 1 < n) → x.coords ⟨m, by omega⟩ = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; by_cases hm0 : m = 0
      · subst hm0; exact hx0
      · have hxm := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨m, by omega⟩) hx
        rw [filiformEndOfParams_coords, FiliformModel.zero_coords, Pi.zero_apply,
          Finset.sum_eq_single (⟨m, by omega⟩ : Fin n) (fun i _ hne ↦ ?_)
            (fun h ↦ (h (Finset.mem_univ _)).elim)] at hxm
        · have hdiag : filiformParamEntry a b_n2 b_n1 b_n α γ ⟨m, by omega⟩ ⟨m, by omega⟩ =
              a ⟨0, by omega⟩ ^ (m + 1) := by
            by_cases hm2 : m + 2 < n
            · rw [filiformParamEntry_eq_homPolyCoeff_of_lt a b_n2 b_n1 b_n α γ hm
                (by dsimp; omega), homPolyCoeff_diag a ⟨m, by omega⟩]; rfl
            · have hmeq : m = n - 2 := by omega
              subst hmeq; rw [filiformParamEntry_mid a b_n2 b_n1 b_n α γ (by dsimp; omega) hm]
              dsimp; simp only [hm, ↓reduceIte]; rw [homPolyCoeff_diag a ⟨n - 2, by omega⟩]
          rw [hdiag] at hxm; exact (mul_eq_zero.mp hxm).resolve_right (pow_ne_zero (m + 1) ha)
        · by_cases hin : i.1 + 1 < n
          · rcases Nat.lt_trichotomy i.1 m with hlt | heq | hgt
            · rw [ih i.1 hlt (by omega), zero_mul]
            · exact (hne (Fin.ext heq)).elim
            · rw [filiformParamEntry_mid a b_n2 b_n1 b_n α γ (by omega) hin]; dsimp
              simp only [hm, ↓reduceIte]
              rw [homPolyCoeff_eq_zero_of_lt a (by dsimp; omega), mul_zero]
          · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), hxn, zero_mul]
  ext i; by_cases hi : i.1 + 1 < n
  · exact hmid i.1 hi
  · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), hxn]; rfl
theorem filiformEndOfParams_bijective (hn : 3 < n) (a : Fin n → F) (b_n2 b_n1 b_n α γ : F)
    (ha : a ⟨0, by omega⟩ ≠ 0) (hbn : b_n ≠ 0) :
    Function.Bijective (filiformEndOfParams a b_n2 b_n1 b_n α γ) :=
  ⟨filiformEndOfParams_injective hn a b_n2 b_n1 b_n α γ ha hbn,
    LinearMap.injective_iff_surjective.mp
      (filiformEndOfParams_injective hn a b_n2 b_n1 b_n α γ ha hbn)⟩
/-- Constructive automorphism of `FiliformModel F n α γ` ($n > 3$) from valid parameters. -/
noncomputable def filiformAutomorphismOfParams (hn : 3 < n) (a : Fin n → F)
    (b_n2 b_n1 b_n α γ : F) (ha : a ⟨0, by omega⟩ ≠ 0) (hbn : b_n ≠ 0)
    (h1 : a ⟨0, by omega⟩ * b_n2 + γ * a ⟨n - 1, by omega⟩ * b_n = 0)
    (h2 : α * a ⟨0, by omega⟩ * b_n = α * a ⟨0, by omega⟩ ^ (n - 1))
    (h3 : γ * b_n ^ 2 = γ * a ⟨0, by omega⟩ ^ (n - 1)) :
    FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ :=
  let e := LinearEquiv.ofBijective (filiformEndOfParams a b_n2 b_n1 b_n α γ)
    (filiformEndOfParams_bijective hn a b_n2 b_n1 b_n α γ ha hbn)
  nonUnitalAlgEquivOfLinearEquiv e (show ∀ x y : FiliformModel F n α γ, e (x * y) = e x * e y from
    filiformEndOfParams_map_mul hn a b_n2 b_n1 b_n α γ h1 h2 h3)
@[simp] theorem filiformAutomorphismOfParams_apply (hn : 3 < n) (a : Fin n → F)
    (b_n2 b_n1 b_n α γ : F) (ha : a ⟨0, by omega⟩ ≠ 0) (hbn : b_n ≠ 0)
    (h1 : a ⟨0, by omega⟩ * b_n2 + γ * a ⟨n - 1, by omega⟩ * b_n = 0)
    (h2 : α * a ⟨0, by omega⟩ * b_n = α * a ⟨0, by omega⟩ ^ (n - 1))
    (h3 : γ * b_n ^ 2 = γ * a ⟨0, by omega⟩ ^ (n - 1)) (x : FiliformModel F n α γ) :
    filiformAutomorphismOfParams hn a b_n2 b_n1 b_n α γ ha hbn h1 h2 h3 x =
      filiformEndOfParams a b_n2 b_n1 b_n α γ x := by simp [filiformAutomorphismOfParams]
@[simp] theorem filiformAutomorphismOfParams_toLinearMap (hn : 3 < n) (a : Fin n → F)
    (b_n2 b_n1 b_n α γ : F) (ha : a ⟨0, by omega⟩ ≠ 0) (hbn : b_n ≠ 0)
    (h1 : a ⟨0, by omega⟩ * b_n2 + γ * a ⟨n - 1, by omega⟩ * b_n = 0)
    (h2 : α * a ⟨0, by omega⟩ * b_n = α * a ⟨0, by omega⟩ ^ (n - 1))
    (h3 : γ * b_n ^ 2 = γ * a ⟨0, by omega⟩ ^ (n - 1)) :
    (nonUnitalAlgEquivToLinearEquiv
      (filiformAutomorphismOfParams hn a b_n2 b_n1 b_n α γ ha hbn h1 h2 h3)).toLinearMap =
      filiformEndOfParams a b_n2 b_n1 b_n α γ := by ext x j; simp
/-- **Master Automorphism Theorem for `FiliformModel F n α γ` ($n > 3$)**: $\varphi$ is an
automorphism iff $\varphi = \mathrm{filiformEndOfParams}(a, b_{n-2}, b_{n-1}, b_n, \alpha, \gamma)$
with $a_1 \ne 0$, $b_n \ne 0$, and the three compatibility equations holding. -/
theorem filiformModel_automorphism_iff (hn : 3 < n) {α γ : F}
    (φ : FiliformModel F n α γ →ₗ[F] FiliformModel F n α γ) :
    (∃ ψ : FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ,
      (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ) ↔
      ∃ (a : Fin n → F) (b_n2 b_n1 b_n : F),
        φ = filiformEndOfParams a b_n2 b_n1 b_n α γ ∧ a ⟨0, by omega⟩ ≠ 0 ∧ b_n ≠ 0 ∧
        a ⟨0, by omega⟩ * b_n2 + γ * a ⟨n - 1, by omega⟩ * b_n = 0 ∧
        α * a ⟨0, by omega⟩ * b_n = α * a ⟨0, by omega⟩ ^ (n - 1) ∧
        γ * b_n ^ 2 = γ * a ⟨0, by omega⟩ ^ (n - 1) := by
  constructor
  · rintro ⟨ψ, rfl⟩
    let φ' := (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap
    let e₀ := FiliformModel.e F n α γ ⟨0, by omega⟩
    let eₙ := FiliformModel.e F n α γ ⟨n - 1, by omega⟩
    let a : Fin n → F := (φ' e₀).coords; let b : Fin n → F := (φ' eₙ).coords
    let b_n2 : F := b ⟨n - 3, by omega⟩; let b_n1 : F := b ⟨n - 2, by omega⟩
    let b_n : F := b ⟨n - 1, by omega⟩; let φ₀ := filiformEndOfParams a b_n2 b_n1 b_n α γ
    have hmul (x y : FiliformModel F n α γ) : φ' (x * y) = φ' x * φ' y := by simp [φ', map_mul]
    have he0 : φ' e₀ = φ₀ e₀ := by rw [filiformEndOfParams_e_zero (by omega)]
    have he_lt : ∀ m : ℕ, (hm : m + 1 < n) → φ' (FiliformModel.e F n α γ ⟨m, by omega⟩) =
        φ₀ (FiliformModel.e F n α γ ⟨m, by omega⟩) := by
      intro m; induction m with
      | zero => intro _; exact he0
      | succ m ih =>
        intro hm
        have hprod : e₀ * FiliformModel.e F n α γ ⟨m, by omega⟩ =
            FiliformModel.e F n α γ ⟨m + 1, by omega⟩ := by
          simpa [e₀, zero_add] using FiliformModel.e_mul_e_of_lt (R := F) (α := α) (γ := γ)
            (i := ⟨0, by omega⟩) (j := ⟨m, by omega⟩) (by dsimp; omega)
        rw [← hprod, hmul, he0, ih (by omega), ← filiformEndOfParams_map_mul_of_lt hn a b_n2 b_n1
          b_n α γ (by dsimp; omega) (by dsimp; omega)]
    have ha0 : a ⟨0, by omega⟩ ≠ 0 := fun hzero ↦ by
      have hsec : φ' (FiliformModel.e F n α γ ⟨n - 2, by omega⟩) = 0 := by
        rw [he_lt (n - 2) (by omega), filiformEndOfParams_e_second_last hn, hzero,
          zero_pow (by omega), zero_smul]
      have he_zero := (nonUnitalAlgEquivToLinearEquiv ψ).injective (hsec.trans (map_zero φ').symm)
      have h10 : (1 : F) = 0 := by
        simpa [FiliformModel.e_coords] using
          congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨n - 2, by omega⟩) he_zero
      exact one_ne_zero h10
    have hb_lt : ∀ m : ℕ, (hm : m + 3 < n) → b ⟨m, by omega⟩ = 0 := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have hba : (⟨b⟩ : FiliformModel F n α γ) * ⟨a⟩ = 0 := by
          change φ' eₙ * φ' e₀ = 0
          rw [← hmul, FiliformModel.e_last_mul_e_of_lt (by dsimp; omega), map_zero]
        have hcoord := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨m + 1, by omega⟩) hba
        rw [FiliformModel.mul_coords, FiliformModel.zero_coords, Pi.zero_apply] at hcoord
        dsimp at hcoord; simp only [show m + 1 + 1 < n by omega, ↓reduceIte,
          show ¬ (3 ≤ n ∧ m + 1 + 2 = n) by omega, ↓reduceDIte, add_zero] at hcoord
        let p₀ : Fin n × Fin n := (⟨m, by omega⟩, ⟨0, by omega⟩)
        have hp₀ : p₀ ∈ Finset.univ.filter
            (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = m + 1) := by simp [p₀, Finset.mem_filter]
        rw [Finset.sum_eq_single p₀ (fun p hp hne ↦ ?_) (fun h ↦ (h hp₀).elim)] at hcoord
        · dsimp [p₀] at hcoord; exact (mul_eq_zero.mp hcoord).resolve_right ha0
        · rw [Finset.mem_filter] at hp
          have : ¬ (p.1.1 = m ∧ p.2.1 = 0) := fun ⟨h1, h2⟩ ↦
            hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
          rw [ih p.1.1 (by omega) (by omega), zero_mul]
    have he_last : φ' eₙ = φ₀ eₙ := by
      ext j; rw [filiformEndOfParams_e_coords, filiformParamEntry_last hn]; change b j = _
      split_ifs with h3 h2 h1 <;> first | (congr 1; ext; dsimp; omega) | exact hb_lt j.1 (by omega)
    have hφ_eq : φ' = φ₀ := (FiliformModel.basis F n α γ).ext fun i ↦ by
      rw [FiliformModel.basis_eq_e]; by_cases hi : i.1 + 1 < n
      · exact he_lt i.1 hi
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), he_last]
    have hbn : b_n ≠ 0 := fun hbn0 ↦ by
      let x := ψ.symm eₙ; have hφx : φ₀ x = eₙ := by rw [← hφ_eq]; simp [φ', x]
      have hx0 : x.coords ⟨0, by omega⟩ = 0 := by
        have h0 := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨0, by omega⟩) hφx
        rw [filiformEndOfParams_coords_zero hn, FiliformModel.e_coords] at h0
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne, ↓reduceIte] at h0; exact (mul_eq_zero.mp h0).resolve_right ha0
      have hxn := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨n - 1, by omega⟩) hφx
      rw [filiformEndOfParams_coords_last hn _ _ _ _ _ _ _ hx0, hbn0, mul_zero,
        FiliformModel.e_coords] at hxn; simp only [↓reduceIte] at hxn; exact zero_ne_one hxn
    have h1 : a ⟨0, by omega⟩ * b_n2 + γ * a ⟨n - 1, by omega⟩ * b_n = 0 := by
      have hrel := hmul eₙ e₀; rw [FiliformModel.e_last_mul_e_of_lt (by dsimp; omega), map_zero,
        hφ_eq, filiformEndOfParams_e_last_mul hn, filiformEndOfParams_e_zero (by omega)] at hrel
      have hc := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨n - 2, by omega⟩) hrel
      simp only [FiliformModel.zero_coords, Pi.zero_apply, FiliformModel.smul_coords,
        Pi.smul_apply, smul_eq_mul, FiliformModel.e_coords, ↓reduceIte, mul_one] at hc
      linear_combination -hc
    have h2 : α * a ⟨0, by omega⟩ * b_n = α * a ⟨0, by omega⟩ ^ (n - 1) := by
      have hrel := hmul e₀ eₙ; rw [FiliformModel.e_zero_mul_e_last (by omega), map_smul, hφ_eq,
        filiformEndOfParams_e_second_last hn, smul_smul,
        mul_filiformEndOfParams_e_last hn, filiformEndOfParams_e_zero (by omega)] at hrel
      have hc := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨n - 2, by omega⟩) hrel
      simp only [FiliformModel.smul_coords, Pi.smul_apply, smul_eq_mul,
        FiliformModel.e_coords, ↓reduceIte, mul_one] at hc
      linear_combination -hc - h1
    have h3 : γ * b_n ^ 2 = γ * a ⟨0, by omega⟩ ^ (n - 1) := by
      have hrel := hmul eₙ eₙ; rw [FiliformModel.e_last_mul_e_last (by omega), map_smul, hφ_eq,
        filiformEndOfParams_e_second_last hn, smul_smul, filiformEndOfParams_e_last_mul hn] at hrel
      have hc := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨n - 2, by omega⟩) hrel
      simp only [φ₀, eₙ, FiliformModel.smul_coords, Pi.smul_apply, smul_eq_mul,
        FiliformModel.e_coords, ↓reduceIte, mul_one, filiformEndOfParams_e_coords,
        filiformParamEntry_last_lt hn a b_n2 b_n1 b_n α γ (j := ⟨0, by omega⟩) (by dsimp; omega),
        filiformParamEntry_last_n1 hn] at hc
      linear_combination -hc
    exact ⟨a, b_n2, b_n1, b_n, hφ_eq, ha0, hbn, h1, h2, h3⟩
  · rintro ⟨a, b_n2, b_n1, b_n, rfl, ha0, hbn, h1, h2, h3⟩
    exact ⟨filiformAutomorphismOfParams hn a b_n2 b_n1 b_n α γ ha0 hbn h1 h2 h3,
      filiformAutomorphismOfParams_toLinearMap hn a b_n2 b_n1 b_n α γ ha0 hbn h1 h2 h3⟩
end FiliformModelAutomorphisms
/-! ### 4. Theorems 2.2–2.5: Automorphisms of $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$ ($n > 3$)
and Errata Counterexamples -/
section FiliformSpecializations
variable {F : Type*} [Field F] {n : ℕ}
/-- **Theorem 2.2** (`\label{3.2}`, `main.tex`, lines 202–209): description of automorphisms of
$\mu_{1,1}$ for $n > 3$, including the necessary condition $b_n \ne 0$ from `main.tex:254`. -/
theorem mu11_automorphism_iff (hn : 3 < n) (φ : Mu11 F n →ₗ[F] Mu11 F n) :
    (∃ ψ : Mu11 F n ≃ₙₐ[F] Mu11 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ) ↔
      ∃ (a : Fin n → F) (b_n1 b_n : F),
        φ = filiformEndOfParams a 0 b_n1 b_n 0 0 ∧ a ⟨0, by omega⟩ ≠ 0 ∧ b_n ≠ 0 := by
  rw [filiformModel_automorphism_iff hn]; constructor
  · rintro ⟨a, b_n2, b_n1, b_n, rfl, ha0, hbn, h1, _, _⟩
    simp only [zero_mul, add_zero, mul_eq_zero] at h1
    rcases h1 with h | rfl <;> [exact (ha0 h).elim; exact ⟨a, b_n1, b_n, rfl, ha0, hbn⟩]
  · rintro ⟨a, b_n1, b_n, rfl, ha0, hbn⟩
    refine ⟨a, 0, b_n1, b_n, rfl, ha0, hbn, ?_, ?_, ?_⟩ <;> ring
/-- **Errata Counterexample to Theorem 2.2 when $b_n = 0$**: for $n > 3$, $a_1 = 1$, $a_{k>1} = 0$,
$b_{n-1} = b_n = 0$ satisfies `main.tex:205-208` with $a_1 \ne 0$, yet sends $e_n \mapsto 0$. -/
theorem mu11_not_automorphism_of_bn_eq_zero (hn : 3 < n) :
    let a : Fin n → F := fun i ↦ if i.1 = 0 then 1 else 0
    let φ : Mu11 F n →ₗ[F] Mu11 F n := filiformEndOfParams a 0 0 0 0 0
    a ⟨0, by omega⟩ ≠ 0 ∧ φ (FiliformModel.e F n 0 0 ⟨n - 1, by omega⟩) = 0 ∧
      ¬ ∃ ψ : Mu11 F n ≃ₙₐ[F] Mu11 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ := by
  refine ⟨by simp, by rw [filiformEndOfParams_e_last hn]; simp, ?_⟩
  rw [mu11_automorphism_iff hn]; rintro ⟨a', b_n1, b_n, heq, _, hbn⟩
  have hc := congrArg (fun f : Mu11 F n →ₗ[F] Mu11 F n ↦
    (f (FiliformModel.e F n 0 0 ⟨n - 1, by omega⟩)).coords ⟨n - 1, by omega⟩) heq
  simp only [filiformEndOfParams_e_coords, filiformParamEntry_last_n1 hn] at hc; exact hbn hc.symm
/-- **Theorem 2.3** (`\label{3.3}`, `main.tex`, lines 265–273): description of automorphisms of
$\mu_{1,2}$ for $n > 3$, where $b_n^2 = a_1^{n-1}$ and $b_{n-2} = -a_n (b_n / a_1)$. -/
theorem mu12_automorphism_iff (hn : 3 < n) (φ : Mu12 F n →ₗ[F] Mu12 F n) :
    (∃ ψ : Mu12 F n ≃ₙₐ[F] Mu12 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ) ↔
      ∃ (a : Fin n → F) (b_n1 b_n : F),
        φ = filiformEndOfParams a (-a ⟨n - 1, by omega⟩ * (b_n / a ⟨0, by omega⟩)) b_n1 b_n 0 1 ∧
        a ⟨0, by omega⟩ ≠ 0 ∧ b_n ^ 2 = a ⟨0, by omega⟩ ^ (n - 1) := by
  rw [filiformModel_automorphism_iff hn]; constructor
  · rintro ⟨a, b_n2, b_n1, b_n, rfl, ha0, _, h1, _, h3⟩
    have hb2 : b_n2 = -a ⟨n - 1, by omega⟩ * (b_n / a ⟨0, by omega⟩) := by
      apply mul_left_cancel₀ ha0
      have hdiv : a ⟨0, by omega⟩ * (-a ⟨n - 1, by omega⟩ * (b_n / a ⟨0, by omega⟩)) =
          -(1 * a ⟨n - 1, by omega⟩ * b_n) := by field_simp [ha0]
      linear_combination h1 - hdiv
    subst hb2; exact ⟨a, b_n1, b_n, rfl, ha0, by simpa using h3⟩
  · rintro ⟨a, b_n1, b_n, rfl, ha0, hbn_sq⟩
    have hbn : b_n ≠ 0 := fun h0 ↦
      pow_ne_zero (n - 1) ha0 (by rw [h0, zero_pow (by decide)] at hbn_sq; exact hbn_sq.symm)
    refine ⟨a, -a ⟨n - 1, by omega⟩ * (b_n / a ⟨0, by omega⟩), b_n1, b_n, rfl, ha0, hbn,
      by field_simp [ha0]; ring, by ring, by simpa using hbn_sq⟩
/-- **Theorem 2.4** (`\label{3.4}`, `main.tex`, lines 275–283): description of automorphisms of
$\mu_{1,3}$ for $n > 3$, where $b_{n-2} = 0$ and $b_n = a_1^{n-2}$ with $a_1 \ne 0$. -/
theorem mu13_automorphism_iff (hn : 3 < n) (φ : Mu13 F n →ₗ[F] Mu13 F n) :
    (∃ ψ : Mu13 F n ≃ₙₐ[F] Mu13 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ) ↔
      ∃ (a : Fin n → F) (b_n1 : F),
        φ = filiformEndOfParams a 0 b_n1 (a ⟨0, by omega⟩ ^ (n - 2)) 1 0 ∧
        a ⟨0, by omega⟩ ≠ 0 := by
  rw [filiformModel_automorphism_iff hn]
  have hpow (a0 : F) : a0 ^ (n - 1) = a0 * a0 ^ (n - 2) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  constructor
  · rintro ⟨a, b_n2, b_n1, b_n, rfl, ha0, _, h1, h2, _⟩
    have hb2 : b_n2 = 0 := mul_left_cancel₀ ha0 (by linear_combination h1)
    have hbn_eq : b_n = a ⟨0, by omega⟩ ^ (n - 2) :=
      mul_left_cancel₀ ha0 (by rw [← hpow]; linear_combination h2)
    subst hb2 hbn_eq; exact ⟨a, b_n1, rfl, ha0⟩
  · rintro ⟨a, b_n1, rfl, ha0⟩
    refine ⟨a, 0, b_n1, a ⟨0, by omega⟩ ^ (n - 2), rfl, ha0, pow_ne_zero (n - 2) ha0,
      by ring, by rw [hpow]; ring, by ring⟩
/-- **Theorem 2.5** (`\label{3.5}`, `main.tex`, lines 286–294): $\varphi : \mu_{1,4} \to \mu_{1,4}$
is an automorphism for $n > 3$ iff $a_1^{n-3} = 1$, $b_{n-2} = -a_n$, and $b_n = a_1$. -/
theorem mu14_automorphism_iff (hn : 3 < n) (φ : Mu14 F n →ₗ[F] Mu14 F n) :
    (∃ ψ : Mu14 F n ≃ₙₐ[F] Mu14 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ) ↔
      ∃ (a : Fin n → F) (b_n1 : F),
        φ = filiformEndOfParams a (-a ⟨n - 1, by omega⟩) b_n1 (a ⟨0, by omega⟩) 1 1 ∧
        a ⟨0, by omega⟩ ^ (n - 3) = 1 := by
  rw [filiformModel_automorphism_iff hn]
  have hpow (a0 : F) : a0 ^ (n - 1) = a0 ^ (n - 3) * a0 ^ 2 := by
    rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
  constructor
  · rintro ⟨a, b_n2, b_n1, b_n, rfl, ha0, hbn, h1, h2, h3⟩
    have hbn_eq : b_n = a ⟨0, by omega⟩ := mul_left_cancel₀ hbn (by linear_combination h3 - h2)
    subst hbn_eq
    have hb2 : b_n2 = -a ⟨n - 1, by omega⟩ := mul_left_cancel₀ ha0 (by linear_combination h1)
    subst hb2
    have ha_pow : a ⟨0, by omega⟩ ^ (n - 3) = 1 :=
      mul_right_cancel₀ (pow_ne_zero 2 ha0) (by rw [one_mul, ← hpow]; linear_combination -h3)
    exact ⟨a, b_n1, rfl, ha_pow⟩
  · rintro ⟨a, b_n1, rfl, ha_pow⟩
    have ha0 : a ⟨0, by omega⟩ ≠ 0 := fun h0 ↦
      zero_ne_one (by rw [h0, zero_pow (by omega)] at ha_pow; exact ha_pow)
    refine ⟨a, -a ⟨n - 1, by omega⟩, b_n1, a ⟨0, by omega⟩, rfl, ha0, ha0,
      by ring, ?_, ?_⟩ <;> (rw [hpow, ha_pow]; ring)
/-- **Theorem 2.5 for $n = 4$** (`\label{3.5}`, `main.tex`, lines 286–294): when $n = 4$,
$a_1^{4-3} = 1 \iff a_1 = 1$, matching `main.tex:292-293` verbatim. -/
theorem mu14_automorphism_dim_four_iff (φ : Mu14 F 4 →ₗ[F] Mu14 F 4) :
    (∃ ψ : Mu14 F 4 ≃ₙₐ[F] Mu14 F 4, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ) ↔
      ∃ (a : Fin 4 → F) (b_3 : F), φ = filiformEndOfParams a (-a 3) b_3 1 1 1 ∧ a 0 = 1 := by
  rw [mu14_automorphism_iff (by decide : 3 < 4)]; constructor
  · rintro ⟨a, b_3, rfl, ha⟩; have ha1 : a 0 = 1 := by simpa using ha
    exact ⟨a, b_3, by congr 1, ha1⟩
  · rintro ⟨a, b_3, rfl, ha1⟩; exact ⟨a, b_3, by congr 1; exact ha1.symm, by simpa using ha1⟩
/-- **Errata Counterexample to Theorem 2.5 for $n = 5$**: over a characteristic-zero field $F$,
$a_1 = -1$ satisfies $a_1^{5-3} = 1$, so $\varphi(e_k) = (-1)^k e_k$ is an automorphism of
$\mu_{1,4}$ with $a_1 = -1 \ne 1$ and $\varphi(e_5) = -e_5$. -/
theorem mu14_automorphism_neg_one_dim_five [CharZero F] :
    let a : Fin 5 → F := fun i ↦ if i.1 = 0 then -1 else 0
    let φ : Mu14 F 5 →ₗ[F] Mu14 F 5 := filiformEndOfParams a 0 0 (-1) 1 1
    (∃ ψ : Mu14 F 5 ≃ₙₐ[F] Mu14 F 5, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = φ) ∧
      a 0 = -1 ∧ a 0 ≠ 1 ∧ φ (FiliformModel.e F 5 1 1 4) = -FiliformModel.e F 5 1 1 4 := by
  dsimp; refine ⟨?_, rfl, by norm_num, ?_⟩
  · rw [mu14_automorphism_iff (by decide : 3 < 5)]
    refine ⟨fun i ↦ if i.1 = 0 then -1 else 0, 0, ?_, by norm_num⟩; congr 1; norm_num
  · simpa using filiformEndOfParams_e_last (R := F) (by decide : 3 < 5)
      (fun i : Fin 5 ↦ if i.1 = 0 then -1 else 0) 0 0 (-1) 1 1
end FiliformSpecializations
end Papers.arxiv_2305_13720
