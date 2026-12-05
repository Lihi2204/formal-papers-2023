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

public import Papers.arxiv_2305_13720.Automorphisms

/-!
# Section 4: Description of 2-Local Automorphisms (`arXiv:2305.13720v1`)

This module formalizes Section 4 ("Description of 2-local automorphisms of finite-dimensional
null-filiform and filiform associative algebras", `main.tex`,
lines 680–793), characterizing $2$-local automorphisms of the null-filiform model algebra $\mu_0$
and the filiform model algebras $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$.

## Main declarations

- `Papers.arxiv_2305_13720.mu0_automorphism_eq_of_apply_e_zero_eq`: an automorphism of $\mu_0$
  is uniquely determined by its image on $e_1$.
- `Papers.arxiv_2305_13720.mu0_exists_automorphism_of_isTwoLocalAutomorphism`,
  `Papers.arxiv_2305_13720.mu0_isTwoLocalAutomorphism_iff`: **Theorem 4.1**,
  every $2$-local automorphism of $\mu_0$ (without assuming linearity a priori) is an automorphism.
- `Papers.arxiv_2305_13720.filiformModel_automorphism_eq_of_apply_e_zero_and_e_last_eq`: an
  automorphism of `FiliformModel F n α γ` ($n > 3$) is uniquely determined by its images on $e_1$
  and $e_n$.
- `Papers.arxiv_2305_13720.filiformModel_twoLocalAutomorphism_basis_agreement`: any $2$-local
  automorphism of `FiliformModel F n α γ` ($n > 3$) agrees with a single automorphism $\psi_0$ on
  $\{x \mid x_n = 0\}$, on $F \cdot e_n$, and on every basis vector $e_1, \dots, e_n$.
- `Papers.arxiv_2305_13720.filiformModel_exists_automorphism_of_linear_isTwoLocalAutomorphism`:
  every linear $2$-local automorphism of `FiliformModel F n α γ` ($n > 3$) is an automorphism.
- `Papers.arxiv_2305_13720.mu11_twoLocalAutomorphism_basis_agreement`,
  `Papers.arxiv_2305_13720.mu11_exists_automorphism_of_linear_isTwoLocalAutomorphism`,
  `Papers.arxiv_2305_13720.mu11_linear_isTwoLocalAutomorphism_iff`: **Theorem 4.2**.
- `Papers.arxiv_2305_13720.mu12_exists_automorphism_of_linear_isTwoLocalAutomorphism`,
  `Papers.arxiv_2305_13720.mu12_linear_isTwoLocalAutomorphism_iff`,
  `Papers.arxiv_2305_13720.mu13_exists_automorphism_of_linear_isTwoLocalAutomorphism`,
  `Papers.arxiv_2305_13720.mu13_linear_isTwoLocalAutomorphism_iff`,
  `Papers.arxiv_2305_13720.mu14_exists_automorphism_of_linear_isTwoLocalAutomorphism`,
  `Papers.arxiv_2305_13720.mu14_linear_isTwoLocalAutomorphism_iff`: **Theorem 4.3**.
- `Papers.arxiv_2305_13720.filiformShearAut`,
  `Papers.arxiv_2305_13720.filiformNonlinearTwoLocal`,
  `Papers.arxiv_2305_13720.isTwoLocalAutomorphism_filiformNonlinearTwoLocal`,
  `Papers.arxiv_2305_13720.not_exists_automorphism_filiformNonlinearTwoLocal`,
  `Papers.arxiv_2305_13720.mu11_exists_nonlinear_twoLocalAutomorphism`,
  `Papers.arxiv_2305_13720.mu12_exists_nonlinear_twoLocalAutomorphism`,
  `Papers.arxiv_2305_13720.mu13_exists_nonlinear_twoLocalAutomorphism`,
  `Papers.arxiv_2305_13720.mu14_exists_nonlinear_twoLocalAutomorphism`: errata counterexamples
  exhibiting non-linear $2$-local automorphisms of $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$.

## Source correspondence

- Theorem 4.1 (`\label{5.1}`, `main.tex`, lines 682–734): `mu0_automorphism_eq_of_apply_e_zero_eq`,
  `mu0_exists_automorphism_of_isTwoLocalAutomorphism`, `mu0_isTwoLocalAutomorphism_iff`.
- Theorem 4.2 (`\label{5.2}`, `main.tex`, lines 736–785):
  `mu11_twoLocalAutomorphism_basis_agreement`,
  `mu11_exists_automorphism_of_linear_isTwoLocalAutomorphism`,
  `mu11_linear_isTwoLocalAutomorphism_iff`, `mu11_exists_nonlinear_twoLocalAutomorphism`.
- Theorem 4.3 (`\label{5.3}`, `main.tex`, lines 788–792):
  `mu12_exists_automorphism_of_linear_isTwoLocalAutomorphism`,
  `mu13_exists_automorphism_of_linear_isTwoLocalAutomorphism`,
  `mu14_exists_automorphism_of_linear_isTwoLocalAutomorphism`, and their non-linear counterexamples.
-/

public section

namespace Papers.arxiv_2305_13720

/-! ### 1. Theorem 4.1: 2-Local Automorphisms of $\mu_0$ -/

section Mu0TwoLocal

variable {F : Type*} [Field F] {n : ℕ} [NeZero n]

/-- Every automorphism $\psi$ of $\mu_0$ equals `mu0EndOfCoeffs (ψ e_1).coords` (`main.tex`,
lines 689–718). -/
theorem mu0_automorphism_apply_eq_mu0EndOfCoeffs (ψ : Mu0 F n ≃ₙₐ[F] Mu0 F n) (x : Mu0 F n) :
    ψ x = mu0EndOfCoeffs (ψ (Mu0.e F n 0)).coords x := by
  obtain ⟨a, _, ha0, hai⟩ :=
    (mu0_automorphism_iff (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap).mp ⟨ψ, rfl⟩
  have ha_eq : (ψ (Mu0.e F n 0)).coords = a := funext fun j ↦ by
    simpa [nonUnitalAlgEquivToLinearEquiv_apply] using ha0 j
  rw [ha_eq]
  ext j
  conv_lhs => rw [Mu0.eq_sum_coords_smul_e x, map_sum]
  rw [Mu0.sum_coords, mu0EndOfCoeffs_coords]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (ψ (Mu0.e F n i)).coords j = homPolyCoeff a (i.1 + 1) j := by
    simpa [nonUnitalAlgEquivToLinearEquiv_apply] using hai i j
  rw [map_smul, Mu0.smul_coords, Pi.smul_apply, smul_eq_mul, hi]

/-- An automorphism of $\mu_0$ is uniquely determined by its value on
$e_1 = \mathrm{Mu0.e}\ F\ n\ 0$ (`main.tex`, lines 720–731). -/
theorem mu0_automorphism_eq_of_apply_e_zero_eq {ψ₁ ψ₂ : Mu0 F n ≃ₙₐ[F] Mu0 F n}
    (h : ψ₁ (Mu0.e F n 0) = ψ₂ (Mu0.e F n 0)) : ψ₁ = ψ₂ := by
  ext x : 1
  rw [mu0_automorphism_apply_eq_mu0EndOfCoeffs ψ₁,
    mu0_automorphism_apply_eq_mu0EndOfCoeffs ψ₂, h]

/-- **Theorem 4.1** (`\label{5.1}`, `main.tex`, lines 682–734): every $2$-local automorphism of
$\mu_0$ (without assuming linearity a priori) is an automorphism. -/
theorem mu0_exists_automorphism_of_isTwoLocalAutomorphism {ϕ : Mu0 F n → Mu0 F n}
    (hϕ : IsTwoLocalAutomorphism F (Mu0 F n) ϕ) :
    ∃ ψ : Mu0 F n ≃ₙₐ[F] Mu0 F n, ∀ x : Mu0 F n, ϕ x = ψ x := by
  rw [isTwoLocalAutomorphism_iff] at hϕ
  obtain ⟨ψ₀, h₀, _⟩ := hϕ (Mu0.e F n 0) (Mu0.e F n 0)
  refine ⟨ψ₀, fun x ↦ ?_⟩
  obtain ⟨ψₓ, hx, he⟩ := hϕ x (Mu0.e F n 0)
  have hψ : ψₓ = ψ₀ := mu0_automorphism_eq_of_apply_e_zero_eq (he.symm.trans h₀)
  rw [hx, hψ]

/-- Equivalence form of **Theorem 4.1** (`\label{5.1}`, `main.tex`, lines 682–684): a map
$\phi : \mu_0 \to \mu_0$ is a $2$-local automorphism if and only if it is an automorphism. -/
theorem mu0_isTwoLocalAutomorphism_iff (ϕ : Mu0 F n → Mu0 F n) :
    IsTwoLocalAutomorphism F (Mu0 F n) ϕ ↔
      ∃ ψ : Mu0 F n ≃ₙₐ[F] Mu0 F n, ∀ x : Mu0 F n, ϕ x = ψ x := by
  refine ⟨mu0_exists_automorphism_of_isTwoLocalAutomorphism, ?_⟩
  rintro ⟨ψ, hψ⟩
  rw [isTwoLocalAutomorphism_iff]
  intro x y
  exact ⟨ψ, hψ x, hψ y⟩

end Mu0TwoLocal

/-! ### 2. Master 2-Local Automorphism Analysis for `FiliformModel F n α γ` ($n > 3$) -/

section FiliformTwoLocalMaster

variable {F : Type*} [Field F] {n : ℕ} {α γ : F}

/-- If two automorphisms $\psi_1, \psi_2$ of `FiliformModel F n α γ` ($n > 3$) agree on $e_1$,
then they agree on $e_i$ for every $i$ with $i.1 + 1 < n$ ($e_1, \dots, e_{n-1}$), since
$e_{k+1} = e_1 e_k$ for $k + 2 < n$. -/
theorem filiformModel_automorphism_apply_e_eq_of_lt (hn : 3 < n)
    {ψ₁ ψ₂ : FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ}
    (h0 : ψ₁ (FiliformModel.e F n α γ ⟨0, by omega⟩) =
      ψ₂ (FiliformModel.e F n α γ ⟨0, by omega⟩))
    {i : Fin n} (hi : i.1 + 1 < n) :
    ψ₁ (FiliformModel.e F n α γ i) = ψ₂ (FiliformModel.e F n α γ i) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, i.1 = m := ⟨i.1, rfl⟩
  induction m generalizing i with
  | zero =>
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext hm
      rw [hi0, h0]
  | succ k ih =>
      have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext hm
      have hmul : FiliformModel.e F n α γ ⟨0, by omega⟩ *
          FiliformModel.e F n α γ ⟨k, by omega⟩ = FiliformModel.e F n α γ ⟨k + 1, by omega⟩ := by
        simpa using FiliformModel.e_mul_e_of_lt (R := F) (α := α) (γ := γ)
          (i := ⟨0, by omega⟩) (j := ⟨k, by omega⟩) (by dsimp; omega)
      rw [hi_eq, ← hmul, map_mul, map_mul, h0, ih (i := ⟨k, by omega⟩) (by dsimp; omega) rfl]

/-- If two automorphisms $\psi_1, \psi_2$ of `FiliformModel F n α γ` ($n > 3$) agree on $e_1$,
then they agree on every element $x$ whose $e_n$-coordinate vanishes (`main.tex`, lines 764–772). -/
theorem filiformModel_automorphism_apply_eq_of_coords_last_eq_zero (hn : 3 < n)
    {ψ₁ ψ₂ : FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ}
    (h0 : ψ₁ (FiliformModel.e F n α γ ⟨0, by omega⟩) =
      ψ₂ (FiliformModel.e F n α γ ⟨0, by omega⟩))
    {x : FiliformModel F n α γ} (hx : x.coords ⟨n - 1, by omega⟩ = 0) :
    ψ₁ x = ψ₂ x := by
  rw [FiliformModel.eq_sum_coords_smul_e x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  by_cases hi : i.1 + 1 < n
  · congr 1
    exact filiformModel_automorphism_apply_e_eq_of_lt hn h0 hi
  · have hi_last : i = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [hi_last, hx, zero_smul, zero_smul]

/-- An automorphism of `FiliformModel F n α γ` ($n > 3$) is uniquely determined by its values on
$e_1 = \mathrm{FiliformModel.e}\ F\ n\ \alpha\ \gamma\ \langle 0, \dots \rangle$ and
$e_n = \mathrm{FiliformModel.e}\ F\ n\ \alpha\ \gamma\ \langle n - 1, \dots \rangle$
(`main.tex`, lines 764–777). -/
theorem filiformModel_automorphism_eq_of_apply_e_zero_and_e_last_eq (hn : 3 < n)
    {ψ₁ ψ₂ : FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ}
    (h0 : ψ₁ (FiliformModel.e F n α γ ⟨0, by omega⟩) =
      ψ₂ (FiliformModel.e F n α γ ⟨0, by omega⟩))
    (hn1 : ψ₁ (FiliformModel.e F n α γ ⟨n - 1, by omega⟩) =
      ψ₂ (FiliformModel.e F n α γ ⟨n - 1, by omega⟩)) :
    ψ₁ = ψ₂ := by
  ext x : 1
  rw [FiliformModel.eq_sum_coords_smul_e x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  by_cases hi : i.1 + 1 < n
  · exact filiformModel_automorphism_apply_e_eq_of_lt hn h0 hi
  · have hi_last : i = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [hi_last, hn1]

/-- For any $2$-local automorphism $\phi$ of `FiliformModel F n α γ` ($n > 3$), the local
automorphism $\psi_0 = \varphi_{e_1, e_n}$ agrees with $\phi$ on $\{x \mid x_n = 0\}$, on the line
$F \cdot e_n$, and on every canonical basis vector $e_1, \dots, e_n$ (`main.tex`, lines 741–777). -/
theorem filiformModel_twoLocalAutomorphism_basis_agreement (hn : 3 < n)
    {ϕ : FiliformModel F n α γ → FiliformModel F n α γ}
    (hϕ : IsTwoLocalAutomorphism F (FiliformModel F n α γ) ϕ) :
    ∃ ψ : FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ,
      (∀ x : FiliformModel F n α γ, x.coords ⟨n - 1, by omega⟩ = 0 → ϕ x = ψ x) ∧
      (∀ c : F, ϕ (c • FiliformModel.e F n α γ ⟨n - 1, by omega⟩) =
        ψ (c • FiliformModel.e F n α γ ⟨n - 1, by omega⟩)) ∧
      (∀ i : Fin n, ϕ (FiliformModel.e F n α γ i) = ψ (FiliformModel.e F n α γ i)) := by
  rw [isTwoLocalAutomorphism_iff] at hϕ
  let e₀ := FiliformModel.e F n α γ ⟨0, by omega⟩
  let eₙ := FiliformModel.e F n α γ ⟨n - 1, by omega⟩
  obtain ⟨ψ₀, h₀, hₙ⟩ := hϕ e₀ eₙ
  have hfirst : ∀ x : FiliformModel F n α γ, x.coords ⟨n - 1, by omega⟩ = 0 → ϕ x = ψ₀ x := by
    intro x hx
    obtain ⟨ψₓ, hx_eq, he₀_eq⟩ := hϕ x e₀
    rw [hx_eq]
    exact filiformModel_automorphism_apply_eq_of_coords_last_eq_zero hn (he₀_eq.symm.trans h₀) hx
  have hlast : ∀ c : F, ϕ (c • eₙ) = ψ₀ (c • eₙ) := by
    intro c
    obtain ⟨ψc, hc_eq, heₙ_eq⟩ := hϕ (c • eₙ) eₙ
    rw [hc_eq, map_smul, ← heₙ_eq, hₙ, ← map_smul]
  refine ⟨ψ₀, hfirst, hlast, fun i ↦ ?_⟩
  by_cases hi : i.1 + 1 < n
  · refine hfirst (FiliformModel.e F n α γ i) ?_
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ i := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    simp [FiliformModel.e_coords, hne]
  · have hi_last : i = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [hi_last]
    exact hₙ

/-- Every linear $2$-local automorphism $\Phi$ of `FiliformModel F n α γ` ($n > 3$) is an
automorphism (`main.tex`, Theorems 4.2 and 4.3, lines 736–792). -/
theorem filiformModel_exists_automorphism_of_linear_isTwoLocalAutomorphism (hn : 3 < n)
    {Φ : FiliformModel F n α γ →ₗ[F] FiliformModel F n α γ}
    (hΦ : IsTwoLocalAutomorphism F (FiliformModel F n α γ) Φ) :
    ∃ ψ : FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ,
      (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ := by
  obtain ⟨ψ, _, _, hbasis⟩ := filiformModel_twoLocalAutomorphism_basis_agreement hn hΦ
  refine ⟨ψ, ?_⟩
  ext x : 1
  simp only [LinearEquiv.coe_coe, nonUnitalAlgEquivToLinearEquiv_apply]
  conv_lhs => rw [FiliformModel.eq_sum_coords_smul_e x, map_sum]
  conv_rhs => rw [FiliformModel.eq_sum_coords_smul_e x, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Φ.map_smul, hbasis i]

/-- A linear map $\Phi$ on `FiliformModel F n α γ` ($n > 3$) is a $2$-local automorphism if and
only if it is an automorphism. -/
theorem filiformModel_linear_isTwoLocalAutomorphism_iff (hn : 3 < n)
    (Φ : FiliformModel F n α γ →ₗ[F] FiliformModel F n α γ) :
    IsTwoLocalAutomorphism F (FiliformModel F n α γ) Φ ↔
      ∃ ψ : FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ,
        (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ := by
  refine ⟨filiformModel_exists_automorphism_of_linear_isTwoLocalAutomorphism hn, ?_⟩
  rintro ⟨ψ, rfl⟩
  rw [isTwoLocalAutomorphism_iff]
  intro x y
  exact ⟨ψ, by simp, by simp⟩

end FiliformTwoLocalMaster

/-! ### 3. Theorems 4.2 and 4.3: Filiform Models -/

section FiliformTwoLocalTheorems

variable {F : Type*} [Field F] {n : ℕ}

/-- **Theorem 4.2 (basis agreement)** (`\label{5.2}`, `main.tex`, lines 736–785): every $2$-local
automorphism $\phi$ of $\mu_{1,1}$ ($n > 3$) agrees with a single automorphism $\psi$ on
$\{x \mid x_n = 0\}$, on $F \cdot e_n$, and on every basis vector $e_1, \dots, e_n$. -/
theorem mu11_twoLocalAutomorphism_basis_agreement (hn : 3 < n) {ϕ : Mu11 F n → Mu11 F n}
    (hϕ : IsTwoLocalAutomorphism F (Mu11 F n) ϕ) :
    ∃ ψ : Mu11 F n ≃ₙₐ[F] Mu11 F n,
      (∀ x : Mu11 F n, x.coords ⟨n - 1, by omega⟩ = 0 → ϕ x = ψ x) ∧
      (∀ c : F, ϕ (c • FiliformModel.e F n 0 0 ⟨n - 1, by omega⟩) =
        ψ (c • FiliformModel.e F n 0 0 ⟨n - 1, by omega⟩)) ∧
      (∀ i : Fin n, ϕ (FiliformModel.e F n 0 0 i) = ψ (FiliformModel.e F n 0 0 i)) :=
  filiformModel_twoLocalAutomorphism_basis_agreement hn hϕ

/-- **Theorem 4.2** (`\label{5.2}`, `main.tex`, lines 736–785): every linear $2$-local automorphism
of $\mu_{1,1}$ ($n > 3$) is an automorphism. -/
theorem mu11_exists_automorphism_of_linear_isTwoLocalAutomorphism (hn : 3 < n)
    {Φ : Mu11 F n →ₗ[F] Mu11 F n} (hΦ : IsTwoLocalAutomorphism F (Mu11 F n) Φ) :
    ∃ ψ : Mu11 F n ≃ₙₐ[F] Mu11 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ :=
  filiformModel_exists_automorphism_of_linear_isTwoLocalAutomorphism hn hΦ

/-- Equivalence form of **Theorem 4.2** (`\label{5.2}`, `main.tex`, lines 736–738): a linear map
$\Phi : \mu_{1,1} \to \mu_{1,1}$ ($n > 3$) is a $2$-local automorphism if and only if it is an
automorphism. -/
theorem mu11_linear_isTwoLocalAutomorphism_iff (hn : 3 < n) (Φ : Mu11 F n →ₗ[F] Mu11 F n) :
    IsTwoLocalAutomorphism F (Mu11 F n) Φ ↔
      ∃ ψ : Mu11 F n ≃ₙₐ[F] Mu11 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ :=
  filiformModel_linear_isTwoLocalAutomorphism_iff hn Φ

/-- **Theorem 4.3 for $\mu_{1,2}$** (`\label{5.3}`, `main.tex`, lines 790–792): every linear
$2$-local automorphism of $\mu_{1,2}$ ($n > 3$) is an automorphism. -/
theorem mu12_exists_automorphism_of_linear_isTwoLocalAutomorphism (hn : 3 < n)
    {Φ : Mu12 F n →ₗ[F] Mu12 F n} (hΦ : IsTwoLocalAutomorphism F (Mu12 F n) Φ) :
    ∃ ψ : Mu12 F n ≃ₙₐ[F] Mu12 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ :=
  filiformModel_exists_automorphism_of_linear_isTwoLocalAutomorphism hn hΦ

/-- Equivalence form of **Theorem 4.3 for $\mu_{1,2}$** (`\label{5.3}`, `main.tex:790-792`). -/
theorem mu12_linear_isTwoLocalAutomorphism_iff (hn : 3 < n) (Φ : Mu12 F n →ₗ[F] Mu12 F n) :
    IsTwoLocalAutomorphism F (Mu12 F n) Φ ↔
      ∃ ψ : Mu12 F n ≃ₙₐ[F] Mu12 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ :=
  filiformModel_linear_isTwoLocalAutomorphism_iff hn Φ

/-- **Theorem 4.3 for $\mu_{1,3}$** (`\label{5.3}`, `main.tex`, lines 790–792): every linear
$2$-local automorphism of $\mu_{1,3}$ ($n > 3$) is an automorphism. -/
theorem mu13_exists_automorphism_of_linear_isTwoLocalAutomorphism (hn : 3 < n)
    {Φ : Mu13 F n →ₗ[F] Mu13 F n} (hΦ : IsTwoLocalAutomorphism F (Mu13 F n) Φ) :
    ∃ ψ : Mu13 F n ≃ₙₐ[F] Mu13 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ :=
  filiformModel_exists_automorphism_of_linear_isTwoLocalAutomorphism hn hΦ

/-- Equivalence form of **Theorem 4.3 for $\mu_{1,3}$** (`\label{5.3}`, `main.tex:790-792`). -/
theorem mu13_linear_isTwoLocalAutomorphism_iff (hn : 3 < n) (Φ : Mu13 F n →ₗ[F] Mu13 F n) :
    IsTwoLocalAutomorphism F (Mu13 F n) Φ ↔
      ∃ ψ : Mu13 F n ≃ₙₐ[F] Mu13 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ :=
  filiformModel_linear_isTwoLocalAutomorphism_iff hn Φ

/-- **Theorem 4.3 for $\mu_{1,4}$** (`\label{5.3}`, `main.tex`, lines 790–792): every linear
$2$-local automorphism of $\mu_{1,4}$ ($n > 3$) is an automorphism. -/
theorem mu14_exists_automorphism_of_linear_isTwoLocalAutomorphism (hn : 3 < n)
    {Φ : Mu14 F n →ₗ[F] Mu14 F n} (hΦ : IsTwoLocalAutomorphism F (Mu14 F n) Φ) :
    ∃ ψ : Mu14 F n ≃ₙₐ[F] Mu14 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ :=
  filiformModel_exists_automorphism_of_linear_isTwoLocalAutomorphism hn hΦ

/-- Equivalence form of **Theorem 4.3 for $\mu_{1,4}$** (`\label{5.3}`, `main.tex:790-792`). -/
theorem mu14_linear_isTwoLocalAutomorphism_iff (hn : 3 < n) (Φ : Mu14 F n →ₗ[F] Mu14 F n) :
    IsTwoLocalAutomorphism F (Mu14 F n) Φ ↔
      ∃ ψ : Mu14 F n ≃ₙₐ[F] Mu14 F n, (nonUnitalAlgEquivToLinearEquiv ψ).toLinearMap = Φ :=
  filiformModel_linear_isTwoLocalAutomorphism_iff hn Φ

end FiliformTwoLocalTheorems

/-! ### 4. Errata Counterexamples: Non-Linear 2-Local Automorphisms of $\mu_{1,1}$–$\mu_{1,4}$ -/

section NonlinearTwoLocalCounterexamples

variable {F : Type*} [Field F] {n : ℕ} {α γ : F}

/-- First-column parameter vector $a$ with $a_1 = 1$, $a_{n-1} = p$, and $a_k = 0$ otherwise. -/
def filiformShearCoeff (hn : 3 < n) (p : F) : Fin n → F :=
  (FiliformModel.e F n (0 : F) (0 : F) ⟨0, by omega⟩ +
    p • FiliformModel.e F n (0 : F) (0 : F) ⟨n - 2, by omega⟩).coords

private lemma filiformShearCoeff_zero (hn : 3 < n) (p : F) :
    filiformShearCoeff hn p ⟨0, by omega⟩ = 1 := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [filiformShearCoeff, FiliformModel.e_coords, hne]

private lemma filiformShearCoeff_last (hn : 3 < n) (p : F) :
    filiformShearCoeff hn p ⟨n - 1, by omega⟩ = 0 := by
  have hne0 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne2 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [filiformShearCoeff, FiliformModel.e_coords, hne0, hne2]

private lemma mk_filiformShearCoeff (hn : 3 < n) (p : F) :
    (⟨filiformShearCoeff hn p⟩ : FiliformModel F n α γ) =
      FiliformModel.e F n α γ ⟨0, by omega⟩ +
        p • FiliformModel.e F n α γ ⟨n - 2, by omega⟩ := by
  ext j
  simp [filiformShearCoeff, FiliformModel.e_coords]

/-- Two-parameter shear automorphism of `FiliformModel F n α γ` ($n > 3$) sending
$e_1 \mapsto e_1 + p e_{n-1}$, $e_n \mapsto e_n + q e_{n-1}$, and fixing $e_2, \dots, e_{n-1}$. -/
noncomputable def filiformShearAut (hn : 3 < n) (p q : F) :
    FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ :=
  filiformAutomorphismOfParams hn (filiformShearCoeff hn p) 0 q 1 α γ
    (by rw [filiformShearCoeff_zero]; exact one_ne_zero)
    one_ne_zero
    (by rw [filiformShearCoeff_zero, filiformShearCoeff_last]; ring)
    (by rw [filiformShearCoeff_zero]; ring)
    (by rw [filiformShearCoeff_zero]; ring)

private lemma filiformShearAut_e_zero (hn : 3 < n) (p q : F) :
    filiformShearAut (α := α) (γ := γ) hn p q (FiliformModel.e F n α γ ⟨0, by omega⟩) =
      FiliformModel.e F n α γ ⟨0, by omega⟩ +
        p • FiliformModel.e F n α γ ⟨n - 2, by omega⟩ := by
  rw [filiformShearAut, filiformAutomorphismOfParams_apply,
    filiformEndOfParams_e_zero (by omega), mk_filiformShearCoeff]

private lemma filiformShearAut_e_last (hn : 3 < n) (p q : F) :
    filiformShearAut (α := α) (γ := γ) hn p q (FiliformModel.e F n α γ ⟨n - 1, by omega⟩) =
      FiliformModel.e F n α γ ⟨n - 1, by omega⟩ +
        q • FiliformModel.e F n α γ ⟨n - 2, by omega⟩ := by
  rw [filiformShearAut, filiformAutomorphismOfParams_apply, filiformEndOfParams_e_last hn,
    zero_smul, zero_add, one_smul, add_comm]

private lemma filiformShearAut_e_mid (hn : 3 < n) (p q : F) {i : Fin n}
    (hi0 : 0 < i.1) (hin : i.1 + 1 < n) :
    filiformShearAut (α := α) (γ := γ) hn p q (FiliformModel.e F n α γ i) =
      FiliformModel.e F n α γ i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, i.1 = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  induction m generalizing i with
  | zero =>
      have hi1 : i = ⟨1, by omega⟩ := Fin.ext hm
      have hmul : FiliformModel.e F n α γ ⟨0, by omega⟩ *
          FiliformModel.e F n α γ ⟨0, by omega⟩ = FiliformModel.e F n α γ ⟨1, by omega⟩ := by
        simpa using FiliformModel.e_mul_e_of_lt (R := F) (α := α) (γ := γ)
          (i := ⟨0, by omega⟩) (j := ⟨0, by omega⟩) (by dsimp; omega)
      have h02 : FiliformModel.e F n α γ ⟨0, by omega⟩ *
          FiliformModel.e F n α γ ⟨n - 2, by omega⟩ = 0 :=
        FiliformModel.e_mul_e_of_ge (by dsimp; omega) (by dsimp; omega)
      have h20 : FiliformModel.e F n α γ ⟨n - 2, by omega⟩ *
          FiliformModel.e F n α γ ⟨0, by omega⟩ = 0 :=
        FiliformModel.e_mul_e_of_ge (by dsimp; omega) (by dsimp; omega)
      have h22 : FiliformModel.e F n α γ ⟨n - 2, by omega⟩ *
          FiliformModel.e F n α γ ⟨n - 2, by omega⟩ = 0 :=
        FiliformModel.e_mul_e_of_ge (by dsimp; omega) (by dsimp; omega)
      rw [hi1, ← hmul, map_mul, filiformShearAut_e_zero]
      simp [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, h02, h20, h22]
  | succ k ih =>
      have hi_eq : i = ⟨k + 2, by omega⟩ := Fin.ext hm
      have hmul : FiliformModel.e F n α γ ⟨0, by omega⟩ *
          FiliformModel.e F n α γ ⟨k + 1, by omega⟩ =
            FiliformModel.e F n α γ ⟨k + 2, by omega⟩ := by
        simpa using FiliformModel.e_mul_e_of_lt (R := F) (α := α) (γ := γ)
          (i := ⟨0, by omega⟩) (j := ⟨k + 1, by omega⟩) (by dsimp; omega)
      have h2k : FiliformModel.e F n α γ ⟨n - 2, by omega⟩ *
          FiliformModel.e F n α γ ⟨k + 1, by omega⟩ = 0 :=
        FiliformModel.e_mul_e_of_ge (by dsimp; omega) (by dsimp; omega)
      rw [hi_eq, ← hmul, map_mul, filiformShearAut_e_zero,
        ih (i := ⟨k + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega) rfl,
        add_mul, smul_mul_assoc, h2k, smul_zero, add_zero]

/-- Explicit action of `filiformShearAut hn p q` on `FiliformModel F n α γ`. -/
theorem filiformShearAut_apply (hn : 3 < n) (p q : F) (x : FiliformModel F n α γ) :
    filiformShearAut hn p q x =
      x + (p * x.coords ⟨0, by omega⟩ + q * x.coords ⟨n - 1, by omega⟩) •
        FiliformModel.e F n α γ ⟨n - 2, by omega⟩ := by
  let ψ := filiformShearAut (α := α) (γ := γ) hn p q
  change ψ x = _
  have he (i : Fin n) :
      ψ (FiliformModel.e F n α γ i) =
        FiliformModel.e F n α γ i +
          (if i = ⟨0, by omega⟩ then p else if i = ⟨n - 1, by omega⟩ then q else 0) •
            FiliformModel.e F n α γ ⟨n - 2, by omega⟩ := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [ψ, filiformShearAut_e_zero]
    · by_cases hin : i = ⟨n - 1, by omega⟩
      · subst hin; simp [ψ, hi0, filiformShearAut_e_last]
      · have hpos : 0 < i.1 := by
          have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          omega
        have hlt : i.1 + 1 < n := by
          have : i.1 ≠ n - 1 := fun h ↦ hin (Fin.ext h)
          omega
        simp [ψ, hi0, hin, filiformShearAut_e_mid hn p q hpos hlt]
  conv_lhs => rw [FiliformModel.eq_sum_coords_smul_e x, map_sum]
  have hsum :
      ∑ i : Fin n, ψ (x.coords i • FiliformModel.e F n α γ i) =
        (∑ i : Fin n, x.coords i • FiliformModel.e F n α γ i) +
          (∑ i : Fin n,
            (x.coords i *
              (if i = ⟨0, by omega⟩ then p else if i = ⟨n - 1, by omega⟩ then q else 0)) •
              FiliformModel.e F n α γ ⟨n - 2, by omega⟩) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, he i, smul_add, smul_smul]
  rw [hsum, ← FiliformModel.eq_sum_coords_smul_e x]
  congr 1
  rw [← Finset.sum_smul]
  congr 1
  have h0_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsplit :
      ∑ i : Fin n, x.coords i *
          (if i = ⟨0, by omega⟩ then p else if i = ⟨n - 1, by omega⟩ then q else 0) =
        (∑ i : Fin n, if i = ⟨0, by omega⟩ then x.coords i * p else 0) +
          (∑ i : Fin n, if i = ⟨n - 1, by omega⟩ then x.coords i * q else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : i = ⟨0, by omega⟩
    · subst h1; simp [h0_ne.symm]
    · by_cases h2 : i = ⟨n - 1, by omega⟩
      · subst h2; simp only [h0_ne, ↓reduceIte, zero_add]
      · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
  rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [mul_comm]

/-- Non-linear $2$-local automorphism of `FiliformModel F n α γ` ($n > 3$), defined by
$\phi(x) = x + \delta(x) e_{n-1}$ where $\delta(x) = 0$ if $x_n = 0$ and $\delta(x) = x_1$ if
$x_n \ne 0$. -/
noncomputable def filiformNonlinearTwoLocal (hn : 3 < n) (x : FiliformModel F n α γ) :
    FiliformModel F n α γ :=
  x + (@ite F (x.coords ⟨n - 1, by omega⟩ = 0) (Classical.propDecidable _) 0
    (x.coords ⟨0, by omega⟩)) • FiliformModel.e F n α γ ⟨n - 2, by omega⟩

/-- `filiformNonlinearTwoLocal hn` is a $2$-local automorphism of `FiliformModel F n α γ` ($n > 3$):
for every pair $x, y$, it agrees with `filiformShearAut hn p q` for suitable $p, q \in F$. -/
theorem isTwoLocalAutomorphism_filiformNonlinearTwoLocal (hn : 3 < n) :
    IsTwoLocalAutomorphism F (FiliformModel F n α γ) (filiformNonlinearTwoLocal hn) := by
  classical
  rw [isTwoLocalAutomorphism_iff]
  intro x y
  let x₁ := x.coords ⟨0, by omega⟩
  let xₙ := x.coords ⟨n - 1, by omega⟩
  let y₁ := y.coords ⟨0, by omega⟩
  let yₙ := y.coords ⟨n - 1, by omega⟩
  by_cases hxn : xₙ = 0
  · by_cases hyn : yₙ = 0
    · refine ⟨filiformShearAut hn 0 0, ?_, ?_⟩ <;>
        simp [filiformNonlinearTwoLocal, filiformShearAut_apply, xₙ, yₙ, hxn, hyn]
    · refine ⟨filiformShearAut hn 0 (y₁ / yₙ), ?_, ?_⟩
      · simp [filiformNonlinearTwoLocal, filiformShearAut_apply, xₙ, hxn]
      · simp [filiformNonlinearTwoLocal, filiformShearAut_apply, y₁, yₙ, hyn,
          div_mul_cancel₀ _ hyn]
  · by_cases hyn : yₙ = 0
    · refine ⟨filiformShearAut hn 0 (x₁ / xₙ), ?_, ?_⟩
      · simp [filiformNonlinearTwoLocal, filiformShearAut_apply, x₁, xₙ, hxn,
          div_mul_cancel₀ _ hxn]
      · simp [filiformNonlinearTwoLocal, filiformShearAut_apply, yₙ, hyn]
    · refine ⟨filiformShearAut hn 1 0, ?_, ?_⟩
      · simp [filiformNonlinearTwoLocal, filiformShearAut_apply, xₙ, hxn]
      · simp [filiformNonlinearTwoLocal, filiformShearAut_apply, yₙ, hyn]

/-- `filiformNonlinearTwoLocal hn` is not additive on $e_1 + e_n$, hence cannot equal any
automorphism (or linear map) of `FiliformModel F n α γ` ($n > 3$). -/
theorem not_exists_automorphism_filiformNonlinearTwoLocal (hn : 3 < n) :
    ¬ ∃ ψ : FiliformModel F n α γ ≃ₙₐ[F] FiliformModel F n α γ,
      ∀ x : FiliformModel F n α γ, filiformNonlinearTwoLocal hn x = ψ x := by
  classical
  rintro ⟨ψ, hψ⟩
  let e₀ := FiliformModel.e F n α γ ⟨0, by omega⟩
  let eₙ := FiliformModel.e F n α γ ⟨n - 1, by omega⟩
  have hadd : filiformNonlinearTwoLocal hn (e₀ + eₙ) =
      filiformNonlinearTwoLocal hn e₀ + filiformNonlinearTwoLocal hn eₙ := by
    rw [hψ (e₀ + eₙ), hψ e₀, hψ eₙ, map_add]
  have hcoord := congrArg (fun u : FiliformModel F n α γ ↦ u.coords ⟨n - 2, by omega⟩) hadd
  have hne0n : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne02 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hnen2 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [filiformNonlinearTwoLocal, e₀, eₙ, FiliformModel.e_coords, hne0n, hne0n.symm, hne02,
    hnen2] at hcoord

/-- **Errata Counterexample to Theorem 4.2**: for $n > 3$, there exists a
non-linear $2$-local automorphism of $\mu_{1,1}$ that is not an automorphism. -/
theorem mu11_exists_nonlinear_twoLocalAutomorphism (hn : 3 < n) :
    ∃ ϕ : Mu11 F n → Mu11 F n,
      IsTwoLocalAutomorphism F (Mu11 F n) ϕ ∧
        ¬ ∃ ψ : Mu11 F n ≃ₙₐ[F] Mu11 F n, ∀ x : Mu11 F n, ϕ x = ψ x :=
  ⟨filiformNonlinearTwoLocal hn, isTwoLocalAutomorphism_filiformNonlinearTwoLocal hn,
    not_exists_automorphism_filiformNonlinearTwoLocal hn⟩

/-- **Errata Counterexample to Theorem 4.3 for $\mu_{1,2}$**: for $n > 3$, there
exists a non-linear $2$-local automorphism of $\mu_{1,2}$ that is not an automorphism. -/
theorem mu12_exists_nonlinear_twoLocalAutomorphism (hn : 3 < n) :
    ∃ ϕ : Mu12 F n → Mu12 F n,
      IsTwoLocalAutomorphism F (Mu12 F n) ϕ ∧
        ¬ ∃ ψ : Mu12 F n ≃ₙₐ[F] Mu12 F n, ∀ x : Mu12 F n, ϕ x = ψ x :=
  ⟨filiformNonlinearTwoLocal hn, isTwoLocalAutomorphism_filiformNonlinearTwoLocal hn,
    not_exists_automorphism_filiformNonlinearTwoLocal hn⟩

/-- **Errata Counterexample to Theorem 4.3 for $\mu_{1,3}$**: for $n > 3$, there
exists a non-linear $2$-local automorphism of $\mu_{1,3}$ that is not an automorphism. -/
theorem mu13_exists_nonlinear_twoLocalAutomorphism (hn : 3 < n) :
    ∃ ϕ : Mu13 F n → Mu13 F n,
      IsTwoLocalAutomorphism F (Mu13 F n) ϕ ∧
        ¬ ∃ ψ : Mu13 F n ≃ₙₐ[F] Mu13 F n, ∀ x : Mu13 F n, ϕ x = ψ x :=
  ⟨filiformNonlinearTwoLocal hn, isTwoLocalAutomorphism_filiformNonlinearTwoLocal hn,
    not_exists_automorphism_filiformNonlinearTwoLocal hn⟩

/-- **Errata Counterexample to Theorem 4.3 for $\mu_{1,4}$**: for $n > 3$, there
exists a non-linear $2$-local automorphism of $\mu_{1,4}$ that is not an automorphism. -/
theorem mu14_exists_nonlinear_twoLocalAutomorphism (hn : 3 < n) :
    ∃ ϕ : Mu14 F n → Mu14 F n,
      IsTwoLocalAutomorphism F (Mu14 F n) ϕ ∧
        ¬ ∃ ψ : Mu14 F n ≃ₙₐ[F] Mu14 F n, ∀ x : Mu14 F n, ϕ x = ψ x :=
  ⟨filiformNonlinearTwoLocal hn, isTwoLocalAutomorphism_filiformNonlinearTwoLocal hn,
    not_exists_automorphism_filiformNonlinearTwoLocal hn⟩

end NonlinearTwoLocalCounterexamples

end Papers.arxiv_2305_13720
