module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429 (v2), https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2302_04429.DoubleCosets
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.NumberTheory.HilbertSymbol.Henselian

/-!
# Parahoric Characters, Degenerate Principal Series, and Siegel Basis

This module formalizes the parahoric character $\omega^\Gamma$, the normalized Siegel degenerate
principal series $I_n(\omega, s)$, its $(\Gamma, \omega^\Gamma)$-equivariant subspace
$I_n(\omega, s)^{\Gamma, \omega}$, and its $(n + 1)$-dimensional double-coset basis
$\{f_i\}_{0 \le i \le n}$ for Masahiro Watanabe, *On the calculation of the ramified Siegel series*
(`arXiv:2302.04429v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.parahoricChar`: quadratic character
  $\omega^\Gamma : \Gamma \to \mathbb{C}^\times$ sending
  $\begin{pmatrix} A & B \\ C & D \end{pmatrix} \mapsto \omega(\det D)$.
- `Papers.arxiv_2302_04429.inducedSpace`: normalized parabolically induced representation
  $I_n(\omega, s)$.
- `Papers.arxiv_2302_04429.parahoricSubspace`: $(\Gamma, \omega^\Gamma)$-equivariant subspace
  $I_n(\omega, s)^{\Gamma, \omega}$.
- `Papers.arxiv_2302_04429.siegelBasisFun`, `linearIndependent_siegelBasisFun`,
  `span_range_siegelBasisFun`, `parahoricSubspaceLinearEquiv`, `finrank_parahoricSubspace`:
  canonical basis $\{f_i\}_{0 \le i \le n}$ of $I_n(\omega, s)^{\Gamma, \omega}$ and linear
  isomorphism $I_n(\omega, s)^{\Gamma, \omega} \simeq_{\mathbb{C}} \mathbb{C}^{n+1}$.

## Source correspondence

- `On_the_calculation_of_the_ramified_Siegel_series_250901.tex`
  lines 142–152, 290–310, and 329–336: $\omega^\Gamma$, $I_n(\omega, s)$,
  $I_n(\omega, s)^{\Gamma, \omega}$, double-coset basis $\{f_i\}_{0 \le i \le n}$, and
  Proposition 2.1 ($\dim_{\mathbb{C}} I_n(\omega, s)^{\Gamma, \omega} = n + 1$).
-/

public section

namespace Papers.arxiv_2302_04429

open Matrix IsLocalRing TauCeti
open scoped ValuativeRel Topology

/-! ### Parahoric Character -/

private lemma det_map_ringHom {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : R →+* S) (M : Matrix ι ι R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm

private lemma coe_inv_glSymplectic {R : Type*} [CommRing R] {n : ℕ}
    (g : GLSymplectic (Fin n) R) :
    (g⁻¹ : GLSymplectic (Fin n) R).1.val =
      fromBlocks (g.1.val.toBlocks₂₂)ᵀ (-(g.1.val.toBlocks₁₂)ᵀ)
        (-(g.1.val.toBlocks₂₁)ᵀ) (g.1.val.toBlocks₁₁)ᵀ := by
  have hM := (GLSymplectic.mem_iff_mem_symplecticGroup (M := g.1)).mp g.2
  rw [show (g⁻¹ : GLSymplectic (Fin n) R).1.val = (g.1.val)⁻¹ from Matrix.coe_units_inv g.1,
    SymplecticGroup.inv_eq_symplectic_inv g.1.val hM]
  conv_lhs => rw [← g.1.val.fromBlocks_toBlocks]
  simp [Matrix.J, fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply]

private def blockB {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  Matrix.of fun r c ↦ ⟨k.1.1.val (Sum.inl r) (Sum.inr c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

private def blockC {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  Matrix.of fun r c ↦ ⟨k.1.1.val (Sum.inr r) (Sum.inl c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

private def blockD {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  Matrix.of fun r c ↦ ⟨k.1.1.val (Sum.inr r) (Sum.inr c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

private lemma blockD_mul {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (k₁ k₂ : maxCompactSp F n) :
    blockD (k₁ * k₂) = blockC k₁ * blockB k₂ + blockD k₁ * blockD k₂ := by
  ext r c : 2; change (k₁.1.1.val * k₂.1.1.val) (Sum.inr r) (Sum.inr c) = _
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [blockB, blockC, blockD, Matrix.mul_apply]

private lemma blockC_map_residue_eq_zero {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {γ : GLSymplectic (Fin n) F} (hγ : γ ∈ siegelParahoric F n) :
    (blockC ⟨γ, (mem_siegelParahoric_iff.mp hγ).1⟩).map (residue 𝒪[F]) = 0 := by
  ext r c; simp only [Matrix.map_apply, Matrix.zero_apply, IsLocalRing.residue_eq_zero_iff]
  obtain ⟨m, hm, hm_eq⟩ := (mem_siegelParahoric_iff.mp hγ).2 r c
  rwa [show blockC ⟨γ, (mem_siegelParahoric_iff.mp hγ).1⟩ r c = m from Subtype.ext hm_eq.symm]

private lemma quadChar_eq_one_of_residue_eq_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (u : 𝒪[F]ˣ)
    (hu : residue 𝒪[F] (u : 𝒪[F]) = 1) :
    ω (Units.map (Subring.subtype 𝒪[F]).toMonoidHom u) = 1 := by
  obtain ⟨x, hx, -⟩ := HenselianLocalRing.exists_pow_eq_of_residue_pow_eq
    (n := 2) (x₀ := (1 : 𝒪[F])) (u := (u : 𝒪[F])) (by simpa using h2u) isUnit_one (by simp [hu])
  have hx_unit : IsUnit x := isUnit_of_mul_isUnit_left (y := x) (by rw [← sq, hx]; exact u.isUnit)
  have hu_sq : Units.map (Subring.subtype 𝒪[F]).toMonoidHom u =
      (Units.map (Subring.subtype 𝒪[F]).toMonoidHom hx_unit.unit) ^ 2 := by
    ext; simp [sq, ← hx]
  rw [hu_sq, map_pow]; exact hω _

/-- The parahoric character $\omega^\Gamma : \Gamma \to \mathbb{C}^\times$,
$\begin{pmatrix} A & B \\ C & D \end{pmatrix} \mapsto \omega(\det D)$, associated to a quadratic
character $\omega$ of $F^\times$ in residue characteristic $\ne 2$. -/
noncomputable def parahoricChar {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) {n : ℕ} : siegelParahoric F n →* ℂˣ where
  toFun γ := ω (Units.mk0
    ((Matrix.det (fun r c : Fin n ↦ (⟨γ.1.1.val (Sum.inr r) (Sum.inr c),
      (mem_maxCompactSp_iff.mp (mem_siegelParahoric_iff.mp γ.2).1)
        (Sum.inr r) (Sum.inr c)⟩ : 𝒪[F])) : 𝒪[F]) : F)
    (det_lowerRight_ne_zero_of_mem_siegelParahoric γ.2))
  map_one' := by
    have hmat : (fun r c : Fin n ↦ (⟨(1 : siegelParahoric F n).1.1.val (Sum.inr r) (Sum.inr c),
        (mem_maxCompactSp_iff.mp (mem_siegelParahoric_iff.mp (1 : siegelParahoric F n).2).1)
          (Sum.inr r) (Sum.inr c)⟩ : 𝒪[F])) = (1 : Matrix (Fin n) (Fin n) 𝒪[F]) := by
      ext r c
      change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (Sum.inr r) (Sum.inr c) =
        ((1 : Matrix (Fin n) (Fin n) 𝒪[F]) r c : F)
      by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
    have h1 : Units.mk0 ((Matrix.det (fun r c : Fin n ↦ (⟨(1 : siegelParahoric F n).1.1.val
        (Sum.inr r) (Sum.inr c),
        (mem_maxCompactSp_iff.mp (mem_siegelParahoric_iff.mp (1 : siegelParahoric F n).2).1)
          (Sum.inr r) (Sum.inr c)⟩ : 𝒪[F])) : 𝒪[F]) : F)
        (det_lowerRight_ne_zero_of_mem_siegelParahoric (1 : siegelParahoric F n).2) = 1 := by
      ext; simp only [Units.val_mk0, Units.val_one]; rw [hmat, det_one, OneMemClass.coe_one]
    rw [h1, map_one]
  map_mul' γ₁ γ₂ := by
    have hγ₁K := (mem_siegelParahoric_iff.mp γ₁.2).1
    have hγ₂K := (mem_siegelParahoric_iff.mp γ₂.2).1
    let u₁ : 𝒪[F]ˣ := (isUnit_det_lowerRight_of_mem_siegelParahoric γ₁.2).unit
    let u₂ : 𝒪[F]ˣ := (isUnit_det_lowerRight_of_mem_siegelParahoric γ₂.2).unit
    let u₁₂ : 𝒪[F]ˣ := (isUnit_det_lowerRight_of_mem_siegelParahoric (γ₁ * γ₂).2).unit
    have hD₁₂_res : (blockD (⟨γ₁.1, hγ₁K⟩ * ⟨γ₂.1, hγ₂K⟩)).map (residue 𝒪[F]) =
        (blockD ⟨γ₁.1, hγ₁K⟩ * blockD ⟨γ₂.1, hγ₂K⟩).map (residue 𝒪[F]) := by
      rw [blockD_mul, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
        blockC_map_residue_eq_zero γ₁.2, Matrix.zero_mul, zero_add, ← Matrix.map_mul]
    have hu_res : residue 𝒪[F] ((u₁₂ * (u₁ * u₂)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by
      have hdet_res : residue 𝒪[F] u₁₂.val = residue 𝒪[F] (u₁.val * u₂.val) := by
        change residue 𝒪[F] (blockD (⟨γ₁.1, hγ₁K⟩ * ⟨γ₂.1, hγ₂K⟩)).det =
          residue 𝒪[F] ((blockD ⟨γ₁.1, hγ₁K⟩).det * (blockD ⟨γ₂.1, hγ₂K⟩).det)
        rw [← det_mul, ← det_map_ringHom, ← det_map_ringHom, hD₁₂_res]
      have hinv_res :
          residue 𝒪[F] (((u₁ * u₂)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * residue 𝒪[F] (u₁.val * u₂.val) = 1 := by
        rw [← map_mul, ← Units.val_mul u₁ u₂, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, map_one]
      rw [Units.val_mul, map_mul, hdet_res, mul_comm, hinv_res]
    have hω_quot := quadChar_eq_one_of_residue_eq_one h2u ω hω (u₁₂ * (u₁ * u₂)⁻¹) hu_res
    rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at hω_quot
    have hu₁ : Units.map (Subring.subtype 𝒪[F]).toMonoidHom u₁ =
        Units.mk0 _ (det_lowerRight_ne_zero_of_mem_siegelParahoric γ₁.2) := by ext; rfl
    have hu₂ : Units.map (Subring.subtype 𝒪[F]).toMonoidHom u₂ =
        Units.mk0 _ (det_lowerRight_ne_zero_of_mem_siegelParahoric γ₂.2) := by ext; rfl
    have hu₁₂ : Units.map (Subring.subtype 𝒪[F]).toMonoidHom u₁₂ =
        Units.mk0 _ (det_lowerRight_ne_zero_of_mem_siegelParahoric (γ₁ * γ₂).2) := by ext; rfl
    rw [hu₁₂, hu₁, hu₂] at hω_quot; exact hω_quot

/-- Evaluation of `parahoricChar` on a parahoric element. -/
@[grind =]
theorem parahoricChar_apply {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) {n : ℕ} (γ : siegelParahoric F n) :
    parahoricChar h2u ω hω γ = ω (Units.mk0
      ((Matrix.det (fun r c : Fin n ↦ (⟨γ.1.1.val (Sum.inr r) (Sum.inr c),
        (mem_maxCompactSp_iff.mp (mem_siegelParahoric_iff.mp γ.2).1)
          (Sum.inr r) (Sum.inr c)⟩ : 𝒪[F])) : 𝒪[F]) : F)
      (det_lowerRight_ne_zero_of_mem_siegelParahoric γ.2)) := by rfl

/-! ### Degenerate Principal Series and Parahoric Basis -/

private noncomputable def siegelParabolicModChar {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ω : Fˣ →* ℂˣ) (n : ℕ) (s : ℂ)
    (p : siegelParabolic F n) : ℂ :=
  (ω (siegelUpperLeft p).det : ℂ) *
    ((normalizedAbsoluteValue F ((siegelUpperLeft p).det : F) : ℝ) : ℂ) ^
      (s + ((n : ℂ) + 1) / 2)

private lemma siegelParabolicModChar_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ω : Fˣ →* ℂˣ) (n : ℕ) (s : ℂ)
    (p q : siegelParabolic F n) :
    siegelParabolicModChar ω n s (p * q) =
      siegelParabolicModChar ω n s p * siegelParabolicModChar ω n s q := by
  simp only [siegelParabolicModChar, map_mul, Units.val_mul, NNRat.cast_mul, Complex.ofReal_mul]
  rw [Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]; ring

/-- The normalized parabolically induced representation
$I_n(\omega, s) = \mathrm{Ind}_P^G(\omega \circ |\det|^s)$ of locally constant functions
$f : \mathrm{Sp}_n(F) \to \mathbb{C}$ transforming on the left by
$\omega(\det A)|\det A|^{s + (n + 1)/2}$. -/
def inducedSpace (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (ω : Fˣ →* ℂˣ) (s : ℂ) :
    Submodule ℂ (GLSymplectic (Fin n) F → ℂ) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (p : siegelParabolic F n) (g : GLSymplectic (Fin n) F),
      f (p.1 * g) = (ω (siegelUpperLeft p).det : ℂ) *
        ((normalizedAbsoluteValue F ((siegelUpperLeft p).det : F) : ℝ) : ℂ) ^
          (s + ((n : ℂ) + 1) / 2) * f g}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ ↦ by simp⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rw [Set.mem_ofPred_eq] at hf₁ hf₂ ⊢
    exact ⟨hf₁.1.add hf₂.1, fun p g ↦ by simp only [Pi.add_apply, hf₁.2 p g, hf₂.2 p g]; ring⟩
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    exact ⟨hf.1.comp (c * ·), fun p g ↦ by simp only [Pi.smul_apply, smul_eq_mul, hf.2 p g]; ring⟩

/-- Explicit carrier of `inducedSpace`. -/
theorem inducedSpace_def (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (ω : Fˣ →* ℂˣ) (s : ℂ) :
    (inducedSpace F n ω s : Set (GLSymplectic (Fin n) F → ℂ)) =
      {f | IsLocallyConstant f ∧
        ∀ (p : siegelParabolic F n) (g : GLSymplectic (Fin n) F),
          f (p.1 * g) = (ω (siegelUpperLeft p).det : ℂ) *
            ((normalizedAbsoluteValue F ((siegelUpperLeft p).det : F) : ℝ) : ℂ) ^
              (s + ((n : ℂ) + 1) / 2) * f g} := by rfl

/-- Membership characterization for `inducedSpace`. -/
@[grind =]
theorem mem_inducedSpace_iff {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {ω : Fˣ →* ℂˣ} {s : ℂ}
    {f : GLSymplectic (Fin n) F → ℂ} :
    f ∈ inducedSpace F n ω s ↔ IsLocallyConstant f ∧
      ∀ (p : siegelParabolic F n) (g : GLSymplectic (Fin n) F),
        f (p.1 * g) = (ω (siegelUpperLeft p).det : ℂ) *
          ((normalizedAbsoluteValue F ((siegelUpperLeft p).det : F) : ℝ) : ℂ) ^
            (s + ((n : ℂ) + 1) / 2) * f g := by rfl

/-- The $(\Gamma, \omega^\Gamma)$-equivariant subspace
$I_n(\omega, s)^{\Gamma, \omega} =
  \{f \in I_n(\omega, s) \mid f(g\gamma) = \omega^\Gamma(\gamma) f(g)\}$. -/
def parahoricSubspace {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (n : ℕ) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) :
    Submodule ℂ (GLSymplectic (Fin n) F → ℂ) where
  carrier := {f | f ∈ inducedSpace F n ω s ∧
    ∀ (γ : siegelParahoric F n) (g : GLSymplectic (Fin n) F),
      f (g * γ.1) = (parahoricChar h2u ω hω γ : ℂ) * f g}
  zero_mem' := ⟨(inducedSpace F n ω s).zero_mem, fun _ _ ↦ by simp⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rw [Set.mem_ofPred_eq] at hf₁ hf₂ ⊢
    exact ⟨(inducedSpace F n ω s).add_mem hf₁.1 hf₂.1, fun γ g ↦ by
      simp only [Pi.add_apply, hf₁.2 γ g, hf₂.2 γ g]; ring⟩
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    exact ⟨(inducedSpace F n ω s).smul_mem c hf.1, fun γ g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hf.2 γ g]; ring⟩

/-- Explicit carrier of `parahoricSubspace`. -/
theorem parahoricSubspace_def {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (n : ℕ) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) :
    (parahoricSubspace h2u n ω hω s : Set (GLSymplectic (Fin n) F → ℂ)) =
      {f | f ∈ inducedSpace F n ω s ∧
        ∀ (γ : siegelParahoric F n) (g : GLSymplectic (Fin n) F),
          f (g * γ.1) = (parahoricChar h2u ω hω γ : ℂ) * f g} := by rfl

/-- Membership characterization for `parahoricSubspace`. -/
@[grind =]
theorem mem_parahoricSubspace_iff {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {h2u : IsUnit (2 : 𝒪[F])} {n : ℕ} {ω : Fˣ →* ℂˣ}
    {hω : ∀ x : Fˣ, ω x ^ 2 = 1} {s : ℂ} {f : GLSymplectic (Fin n) F → ℂ} :
    f ∈ parahoricSubspace h2u n ω hω s ↔ f ∈ inducedSpace F n ω s ∧
      ∀ (γ : siegelParahoric F n) (g : GLSymplectic (Fin n) F),
        f (g * γ.1) = (parahoricChar h2u ω hω γ : ℂ) * f g := by rfl

private lemma mackey_compat_weylRep {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) (i : Fin (n + 1))
    (p : siegelParabolic F n) (γ : siegelParahoric F n)
    (hpγ : p.1 * weylRep F n i * γ.1 = weylRep F n i) :
    siegelParabolicModChar ω n s p * (parahoricChar h2u ω hω γ : ℂ) = 1 := by
  have hi := i.isLt
  have hγK := mem_maxCompactSp_iff.mp (mem_siegelParahoric_iff.mp γ.2).1
  have hγC := (mem_siegelParahoric_iff.mp γ.2).2
  have hp_in_K : ∀ x y, p.1.1.val x y ∈ 𝒪[F] := mem_maxCompactSp_iff.mp (by
    have hp_eq : p.1 = weylRep F n i * γ.1⁻¹ * (weylRep F n i)⁻¹ := by
      calc p.1 = (p.1 * weylRep F n i * γ.1) * γ.1⁻¹ * (weylRep F n i)⁻¹ := by simp [mul_assoc]
        _ = weylRep F n i * γ.1⁻¹ * (weylRep F n i)⁻¹ := by rw [hpγ]
    rw [hp_eq]
    exact (maxCompactSp F n).mul_mem ((maxCompactSp F n).mul_mem (weylRep_mem_maxCompactSp F n i)
      ((maxCompactSp F n).inv_mem (mem_siegelParahoric_iff.mp γ.2).1))
      ((maxCompactSp F n).inv_mem (weylRep_mem_maxCompactSp F n i)))
  let A₀ : Matrix (Fin n) (Fin n) 𝒪[F] :=
    Matrix.of fun r c ↦ ⟨p.1.1.val (Sum.inl r) (Sum.inl c), hp_in_K (Sum.inl r) (Sum.inl c)⟩
  let Dp₀ : Matrix (Fin n) (Fin n) 𝒪[F] :=
    Matrix.of fun r c ↦ ⟨p.1.1.val (Sum.inr r) (Sum.inr c), hp_in_K (Sum.inr r) (Sum.inr c)⟩
  have hADp_mat : A₀ * Dp₀ᵀ = 1 := by
    ext r c : 2; rw [Matrix.mul_apply]
    have h2 := congr_fun (congr_fun (Units.mul_inv (siegelUpperLeft p)) r) c
    rw [Matrix.mul_apply, coe_siegelUpperLeft, coe_inv_siegelUpperLeft] at h2
    by_cases hrc : r = c <;>
      simpa [A₀, Dp₀, toBlocks₁₁, toBlocks₂₂, transpose_apply, Matrix.one_apply, hrc] using h2
  have hADp : A₀.det * Dp₀.det = 1 := by
    calc A₀.det * Dp₀.det = (A₀ * Dp₀ᵀ).det := by rw [← det_transpose Dp₀, ← det_mul]
      _ = 1 := by rw [hADp_mat, det_one]
  have hA₀_unit : IsUnit A₀.det := IsUnit.of_mul_eq_one Dp₀.det hADp
  have hA_det_val : (A₀.det : F) = ((siegelUpperLeft p).det : F) := by
    have hmat : A₀.map (Subring.subtype 𝒪[F]) = (siegelUpperLeft p).val := by
      rw [coe_siegelUpperLeft]; ext r c; rfl
    change (Subring.subtype 𝒪[F]) A₀.det = _
    rw [← det_map_ringHom, hmat]; rfl
  have habs_one : normalizedAbsoluteValue F ((siegelUpperLeft p).det : F) = 1 := by
    rw [← hA_det_val]; exact TauCeti.normalizedAbsoluteValue_coe_unit hA₀_unit.unit
  let Dγ₀ : Matrix (Fin n) (Fin n) 𝒪[F] :=
    Matrix.of fun r c ↦ ⟨γ.1.1.val (Sum.inr r) (Sum.inr c), hγK (Sum.inr r) (Sum.inr c)⟩
  let Abar := A₀.map (residue 𝒪[F]); let Dbar := Dγ₀.map (residue 𝒪[F])
  let Ubar := (Dp₀.map (residue 𝒪[F]))ᵀ
  have hAU : Abar * Ubar = 1 := by
    simpa [Abar, Ubar, Matrix.map_mul, Matrix.transpose_map] using
      congrArg (Matrix.map · (residue 𝒪[F])) hADp_mat
  have hw_conj : γ.1.1.val = (weylRep F n i)⁻¹.1.val * (p.1⁻¹).1.val * (weylRep F n i).1.val := by
    have h1 : γ.1 = (weylRep F n i)⁻¹ * p.1⁻¹ * weylRep F n i := by
      calc γ.1 = (weylRep F n i)⁻¹ * p.1⁻¹ * (p.1 * weylRep F n i * γ.1) := by simp [mul_assoc]
        _ = (weylRep F n i)⁻¹ * p.1⁻¹ * weylRep F n i := by rw [hpγ]
    exact congrArg (fun g : GLSymplectic (Fin n) F ↦ g.1.val) h1
  have hw_inv : ((weylRep F n i)⁻¹).1.val =
      fromBlocks (diagonal fun k : Fin n ↦ if k.val < n - i.val then (1 : F) else 0)
        (diagonal fun k : Fin n ↦ if k.val < n - i.val then (0 : F) else 1)
        (-(diagonal fun k : Fin n ↦ if k.val < n - i.val then (0 : F) else 1))
        (diagonal fun k : Fin n ↦ if k.val < n - i.val then (1 : F) else 0) := by
    rw [coe_inv_glSymplectic, coe_weylRep]; simp
  have hpinv_blocks (r c : Fin n) :
      (p.1.1.val)⁻¹ (Sum.inl r) (Sum.inl c) = p.1.1.val (Sum.inr c) (Sum.inr r) ∧
      (p.1.1.val)⁻¹ (Sum.inr r) (Sum.inl c) = 0 ∧
      (p.1.1.val)⁻¹ (Sum.inr r) (Sum.inr c) = p.1.1.val (Sum.inl c) (Sum.inl r) := by
    have hinv_eq : (p.1.1.val)⁻¹ =
        fromBlocks (p.1.1.val.toBlocks₂₂)ᵀ (-(p.1.1.val.toBlocks₁₂)ᵀ)
          (-(p.1.1.val.toBlocks₂₁)ᵀ) (p.1.1.val.toBlocks₁₁)ᵀ :=
      (Matrix.coe_units_inv (p.1.1 : GL (Fin n ⊕ Fin n) F)).symm.trans (coe_inv_glSymplectic p.1)
    rw [hinv_eq]
    simp [toBlocks₂₂, toBlocks₂₁, toBlocks₁₁, Function.swap,
      (mem_siegelParabolic_iff.mp p.2) c r]
  have hU_bl (r c : Fin n) (hr : n - i.val ≤ r.val) (hc : c.val < n - i.val) : Ubar r c = 0 := by
    have hγC0 : residue 𝒪[F] ⟨γ.1.1.val (Sum.inr r) (Sum.inl c), hγK _ _⟩ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff]; obtain ⟨m, hm, hm_eq⟩ := hγC r c
      rwa [show (⟨γ.1.1.val (Sum.inr r) (Sum.inl c), hγK _ _⟩ : 𝒪[F]) = m from
        Subtype.ext hm_eq.symm]
    have hentry : γ.1.1.val (Sum.inr r) (Sum.inl c) = -p.1.1.val (Sum.inr c) (Sum.inr r) := by
      rw [hw_conj, hw_inv, coe_weylRep, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal, Nat.not_lt.mpr hr, hc,
        (hpinv_blocks r c).1]
    have hsub : (⟨γ.1.1.val (Sum.inr r) (Sum.inl c), hγK _ _⟩ : 𝒪[F]) = -Dp₀ c r := by
      ext; simp [Dp₀, hentry]
    rw [hsub, map_neg, neg_eq_zero] at hγC0; exact hγC0
  have hD_tl (r c : Fin n) (hr : r.val < n - i.val) (hc : c.val < n - i.val) :
      Dbar r c = Abar c r := by
    have hentry : γ.1.1.val (Sum.inr r) (Sum.inr c) = p.1.1.val (Sum.inl c) (Sum.inl r) := by
      rw [hw_conj, hw_inv, coe_weylRep, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal, hr, hc, (hpinv_blocks r c).2.2]
    simp only [Dbar, Abar, Dγ₀, A₀, Matrix.map_apply, of_apply]
    exact congrArg (residue 𝒪[F]) (Subtype.ext hentry)
  have hD_tr (r c : Fin n) (hr : r.val < n - i.val) (hc : n - i.val ≤ c.val) : Dbar r c = 0 := by
    have hentry : γ.1.1.val (Sum.inr r) (Sum.inr c) = 0 := by
      rw [hw_conj, hw_inv, coe_weylRep, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal, hr, Nat.not_lt.mpr hc,
        (hpinv_blocks r c).2.1]
    simp only [Dbar, Dγ₀, Matrix.map_apply, of_apply]
    exact (congrArg (residue 𝒪[F]) (Subtype.ext hentry)).trans (map_zero _)
  have hD_br (r c : Fin n) (hr : n - i.val ≤ r.val) (hc : n - i.val ≤ c.val) :
      Dbar r c = Ubar r c := by
    have hentry : γ.1.1.val (Sum.inr r) (Sum.inr c) = p.1.1.val (Sum.inr c) (Sum.inr r) := by
      rw [hw_conj, hw_inv, coe_weylRep, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, diagonal, Nat.not_lt.mpr hr, Nat.not_lt.mpr hc,
        (hpinv_blocks r c).1]
    simp only [Dbar, Ubar, Dγ₀, Dp₀, Matrix.map_apply, transpose_apply, of_apply]
    exact congrArg (residue 𝒪[F]) (Subtype.ext hentry)
  let e : Fin n ≃ Fin (n - i.val) ⊕ Fin i.val :=
    { toFun := fun r ↦ if h : r.val < n - i.val then Sum.inl ⟨r.val, h⟩
        else Sum.inr ⟨r.val - (n - i.val), by have hr := r.isLt; omega⟩
      invFun := Sum.elim (fun a ↦ ⟨a.val, by have ha := a.isLt; omega⟩)
        (fun b ↦ ⟨(n - i.val) + b.val, by have hb := b.isLt; omega⟩)
      left_inv := fun r ↦ by
        have hr := r.isLt
        by_cases h : r.val < n - i.val <;> simp [h, Fin.ext_iff]; omega
      right_inv := fun x ↦ by
        cases x with
        | inl a => simp [a.isLt]
        | inr b => simp [show ¬ (n - i.val) + b.val < n - i.val by omega] }
  let AR := Matrix.reindexRingEquiv 𝓀[F] e Abar
  let UR := Matrix.reindexRingEquiv 𝓀[F] e Ubar
  let DR := Matrix.reindexRingEquiv 𝓀[F] e Dbar
  have hAUR : AR * UR = 1 := by rw [← map_mul, hAU, map_one]
  have hUR_21 : UR.toBlocks₂₁ = 0 := by
    ext r c; exact hU_bl (e.symm (Sum.inr r)) (e.symm (Sum.inl c)) (by simp [e]) (by simp [e])
  have hDR_12 : DR.toBlocks₁₂ = 0 := by
    ext r c; exact hD_tr (e.symm (Sum.inl r)) (e.symm (Sum.inr c)) (by simp [e]) (by simp [e])
  have hDR_11 : DR.toBlocks₁₁ = AR.toBlocks₁₁ᵀ := by
    ext r c; exact hD_tl (e.symm (Sum.inl r)) (e.symm (Sum.inl c)) (by simp [e]) (by simp [e])
  have hDR_22 : DR.toBlocks₂₂ = UR.toBlocks₂₂ := by
    ext r c; exact hD_br (e.symm (Sum.inr r)) (e.symm (Sum.inr c)) (by simp [e]) (by simp [e])
  have hDR_det : Dbar.det = AR.toBlocks₁₁.det * UR.toBlocks₂₂.det := by
    rw [← Matrix.det_reindex_self e Dbar, show reindex e e Dbar = DR from rfl,
      ← DR.fromBlocks_toBlocks, hDR_12, Matrix.det_fromBlocks_zero₁₂, hDR_11, det_transpose, hDR_22]
  have hUR_det : Ubar.det = UR.toBlocks₁₁.det * UR.toBlocks₂₂.det := by
    conv_lhs =>
      rw [← Matrix.det_reindex_self e Ubar, show reindex e e Ubar = UR from rfl,
        ← UR.fromBlocks_toBlocks, hUR_21, Matrix.det_fromBlocks_zero₂₁]
  have hAU_det : Abar.det * Ubar.det = 1 := by rw [← det_mul, hAU, det_one]
  have hUR_11_unit : IsUnit UR.toBlocks₁₁.det := by
    have hU_unit : IsUnit Ubar.det := IsUnit.of_mul_eq_one_right Abar.det hAU_det
    rw [hUR_det] at hU_unit; exact isUnit_of_mul_isUnit_left hU_unit
  have hAR_21 : AR.toBlocks₂₁ = 0 := by
    have hmul : AR.toBlocks₂₁ * UR.toBlocks₁₁ = 0 := by
      have hAUR' := hAUR
      conv_lhs at hAUR' => rw [← AR.fromBlocks_toBlocks, ← UR.fromBlocks_toBlocks, hUR_21,
        fromBlocks_multiply]
      ext r c; simpa using congr_fun (congr_fun hAUR' (Sum.inr r)) (Sum.inl c)
    let U₁₁u := Matrix.nonsingInvUnit UR.toBlocks₁₁ hUR_11_unit
    have hU₁₁_inv : UR.toBlocks₁₁ * (U₁₁u⁻¹).val = 1 := Units.mul_inv U₁₁u
    calc AR.toBlocks₂₁ = AR.toBlocks₂₁ * (UR.toBlocks₁₁ * (U₁₁u⁻¹).val) := by
          rw [hU₁₁_inv, Matrix.mul_one]
      _ = (AR.toBlocks₂₁ * UR.toBlocks₁₁) * (U₁₁u⁻¹).val := by rw [← Matrix.mul_assoc]
      _ = 0 := by rw [hmul, Matrix.zero_mul]
  have hAR_det : Abar.det = AR.toBlocks₁₁.det * AR.toBlocks₂₂.det := by
    conv_lhs =>
      rw [← Matrix.det_reindex_self e Abar, show reindex e e Abar = AR from rfl,
        ← AR.fromBlocks_toBlocks, hAR_21, Matrix.det_fromBlocks_zero₂₁]
  have h22_inv : AR.toBlocks₂₂ * UR.toBlocks₂₂ = 1 := by
    conv_lhs at hAUR => rw [← AR.fromBlocks_toBlocks, ← UR.fromBlocks_toBlocks, hAR_21, hUR_21,
      fromBlocks_multiply]
    ext r c; simpa [Matrix.one_apply] using congr_fun (congr_fun hAUR (Sum.inr r)) (Sum.inr c)
  have hdet_sq : Abar.det * Dbar.det = AR.toBlocks₁₁.det ^ 2 := by
    have h22_det : AR.toBlocks₂₂.det * UR.toBlocks₂₂.det = 1 := by
      rw [← det_mul, h22_inv, det_one]
    calc Abar.det * Dbar.det
        = AR.toBlocks₁₁.det ^ 2 * (AR.toBlocks₂₂.det * UR.toBlocks₂₂.det) := by
          rw [hAR_det, hDR_det]; ring
      _ = AR.toBlocks₁₁.det ^ 2 := by rw [h22_det, mul_one]
  let uA : 𝒪[F]ˣ := hA₀_unit.unit
  let uD : 𝒪[F]ˣ := (isUnit_det_lowerRight_of_mem_siegelParahoric γ.2).unit
  obtain ⟨b₀, hb₀⟩ := IsLocalRing.residue_surjective AR.toBlocks₁₁.det
  have hb₀_unit : IsUnit b₀ := by
    refine (IsLocalRing.residue_ne_zero_iff_isUnit b₀).mp ?_; rw [hb₀]; intro h0
    have h1 : residue 𝒪[F] (uA * uD : 𝒪[F]ˣ) = 0 := by
      have hres_eq : residue 𝒪[F] (uA.val * uD.val) = Abar.det * Dbar.det := by
        change residue 𝒪[F] (A₀.det * Dγ₀.det) = Abar.det * Dbar.det
        rw [map_mul, ← det_map_ringHom, ← det_map_ringHom]
      rw [Units.val_mul, hres_eq, hdet_sq, h0, sq, zero_mul]
    exact ((uA * uD).isUnit.map (residue 𝒪[F])).ne_zero h1
  let ub : 𝒪[F]ˣ := hb₀_unit.unit
  have hu_res : residue 𝒪[F] ((uA * uD * (ub ^ 2)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by
    have hnum : residue 𝒪[F] (uA.val * uD.val) = residue 𝒪[F] (ub.val ^ 2) := by
      have hres_eq : residue 𝒪[F] (uA.val * uD.val) = Abar.det * Dbar.det := by
        change residue 𝒪[F] (A₀.det * Dγ₀.det) = Abar.det * Dbar.det
        rw [map_mul, ← det_map_ringHom, ← det_map_ringHom]
      rw [hres_eq, hdet_sq, map_pow]; exact congrArg (· ^ 2) hb₀.symm
    have hinv : residue 𝒪[F] (((ub ^ 2)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * residue 𝒪[F] (ub.val ^ 2) = 1 := by
      rw [← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, map_one]
    rw [Units.val_mul, Units.val_mul, map_mul, hnum, mul_comm, hinv]
  have hω_quot := quadChar_eq_one_of_residue_eq_one h2u ω hω (uA * uD * (ub ^ 2)⁻¹) hu_res
  rw [map_mul, map_mul, map_inv, map_pow, map_mul, map_mul, map_inv, map_pow, hω, inv_one,
    mul_one] at hω_quot
  have hω_eq : (ω (siegelUpperLeft p).det : ℂ) * (parahoricChar h2u ω hω γ : ℂ) = 1 := by
    have huA_eq : Units.map (Subring.subtype 𝒪[F]).toMonoidHom uA = (siegelUpperLeft p).det := by
      ext; exact hA_det_val
    have huD_eq : Units.map (Subring.subtype 𝒪[F]).toMonoidHom uD =
        Units.mk0 ((Matrix.det (fun r c : Fin n ↦ (⟨γ.1.1.val (Sum.inr r) (Sum.inr c),
          (mem_maxCompactSp_iff.mp (mem_siegelParahoric_iff.mp γ.2).1)
            (Sum.inr r) (Sum.inr c)⟩ : 𝒪[F])) : 𝒪[F]) : F)
          (det_lowerRight_ne_zero_of_mem_siegelParahoric γ.2) := by ext; rfl
    rw [huA_eq, huD_eq] at hω_quot
    simpa [parahoricChar_apply] using congrArg Units.val hω_quot
  dsimp only [siegelParabolicModChar]; rw [habs_one]; simpa using hω_eq

private noncomputable def siegelBasisFunRaw {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    (n : ℕ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) (i : Fin (n + 1))
    (g : GLSymplectic (Fin n) F) : ℂ := by
  classical
  exact if h : ∃ p ∈ siegelParabolic F n, ∃ γ ∈ siegelParahoric F n,
      g = p * weylRep F n i * γ then
    let p : siegelParabolic F n := ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    let γ : siegelParahoric F n :=
      ⟨Classical.choose (Classical.choose_spec h).2,
        (Classical.choose_spec (Classical.choose_spec h).2).1⟩
    siegelParabolicModChar ω n s p * (parahoricChar h2u ω hω γ : ℂ)
  else 0

private lemma siegelBasisFunRaw_eq_of_decomp {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {n : ℕ} (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) (i : Fin (n + 1))
    (p : siegelParabolic F n) (γ : siegelParahoric F n) :
    siegelBasisFunRaw h2u n ω hω s i (p.1 * weylRep F n i * γ.1) =
      siegelParabolicModChar ω n s p * (parahoricChar h2u ω hω γ : ℂ) := by
  classical
  dsimp only [siegelBasisFunRaw]
  split_ifs with hex
  · let p' : siegelParabolic F n := ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
    let γ' : siegelParahoric F n :=
      ⟨Classical.choose (Classical.choose_spec hex).2,
        (Classical.choose_spec (Classical.choose_spec hex).2).1⟩
    have heq : p.1 * weylRep F n i * γ.1 = p'.1 * weylRep F n i * γ'.1 :=
      (Classical.choose_spec (Classical.choose_spec hex).2).2
    have hrel : (p'⁻¹ * p).1 * weylRep F n i * (γ * γ'⁻¹).1 = weylRep F n i := by
      change (p'.1⁻¹ * p.1) * weylRep F n i * (γ.1 * γ'.1⁻¹) = weylRep F n i
      calc (p'.1⁻¹ * p.1) * weylRep F n i * (γ.1 * γ'.1⁻¹)
          = p'.1⁻¹ * (p.1 * weylRep F n i * γ.1) * γ'.1⁻¹ := by simp [mul_assoc]
        _ = p'.1⁻¹ * (p'.1 * weylRep F n i * γ'.1) * γ'.1⁻¹ := by rw [heq]
        _ = weylRep F n i := by simp [mul_assoc]
    have hm := mackey_compat_weylRep h2u ω hω s i (p'⁻¹ * p) (γ * γ'⁻¹) hrel
    have h1 : siegelParabolicModChar ω n s p =
        siegelParabolicModChar ω n s p' * siegelParabolicModChar ω n s (p'⁻¹ * p) := by
      rw [← siegelParabolicModChar_mul]; simp
    have h2 : (parahoricChar h2u ω hω γ : ℂ) =
        (parahoricChar h2u ω hω γ' : ℂ) * (parahoricChar h2u ω hω (γ * γ'⁻¹) : ℂ) := by
      have hγ_eq : (γ * γ'⁻¹) * γ' = γ := by simp [mul_assoc]
      conv_lhs => rw [← hγ_eq]
      rw [map_mul, Units.val_mul, mul_comm]
    change siegelParabolicModChar ω n s p' * (parahoricChar h2u ω hω γ' : ℂ) = _
    rw [h1, h2]; symm
    calc siegelParabolicModChar ω n s p' * siegelParabolicModChar ω n s (p'⁻¹ * p) *
          ((parahoricChar h2u ω hω γ' : ℂ) * (parahoricChar h2u ω hω (γ * γ'⁻¹) : ℂ))
        = (siegelParabolicModChar ω n s p' * (parahoricChar h2u ω hω γ' : ℂ)) *
            (siegelParabolicModChar ω n s (p'⁻¹ * p) *
              (parahoricChar h2u ω hω (γ * γ'⁻¹) : ℂ)) := by ring
      _ = siegelParabolicModChar ω n s p' * (parahoricChar h2u ω hω γ' : ℂ) := by
          rw [hm, mul_one]
  · exact absurd ⟨p.1, p.2, γ.1, γ.2, rfl⟩ hex

private lemma mem_integer_of_mem_valuationBall_one {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {x : F} (hx : x ∈ valuationBall F 1) :
    x ∈ 𝒪[F] := by
  have hball := image_maximalIdeal_pow_eq_valuationBall (K := F) 1
  rw [pow_one, Nat.cast_one] at hball; rw [← hball] at hx
  rcases hx with ⟨m, _, rfl⟩; exact m.2

private lemma isOpen_valuationBall_local {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (m : ℤ) :
    IsOpen (valuationBall F m) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ m ▸ Valuation.isOpen_integer.smul₀ (ϖ ^ m).ne_zero

/-- The canonical basis element $f_i \in I_n(\omega, s)^{\Gamma, \omega}$ ($0 \le i \le n$),
supported on the double coset $P w_i \Gamma$ and normalized by $f_i(w_j) = \delta_{ij}$. -/
noncomputable def siegelBasisFun {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (n : ℕ) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) (i : Fin (n + 1)) :
    parahoricSubspace h2u n ω hω s :=
  ⟨siegelBasisFunRaw h2u n ω hω s i, by
    have hleft (p : siegelParabolic F n) (g : GLSymplectic (Fin n) F) :
        siegelBasisFunRaw h2u n ω hω s i (p.1 * g) =
          siegelParabolicModChar ω n s p * siegelBasisFunRaw h2u n ω hω s i g := by
      classical
      by_cases hg : ∃ p₀ ∈ siegelParabolic F n, ∃ γ₀ ∈ siegelParahoric F n,
          g = p₀ * weylRep F n i * γ₀
      · rcases hg with ⟨p₀, hp₀, γ₀, hγ₀, rfl⟩
        have h1 : p.1 * (p₀ * weylRep F n i * γ₀) =
            (p * ⟨p₀, hp₀⟩).1 * weylRep F n i * (⟨γ₀, hγ₀⟩ : siegelParahoric F n).1 := by
          simp [mul_assoc]
        rw [h1, siegelBasisFunRaw_eq_of_decomp h2u ω hω s i (p * ⟨p₀, hp₀⟩) ⟨γ₀, hγ₀⟩,
          siegelBasisFunRaw_eq_of_decomp h2u ω hω s i ⟨p₀, hp₀⟩ ⟨γ₀, hγ₀⟩,
          siegelParabolicModChar_mul, mul_assoc]
      · have hpg : ¬ ∃ p₀ ∈ siegelParabolic F n, ∃ γ₀ ∈ siegelParahoric F n,
            p.1 * g = p₀ * weylRep F n i * γ₀ := by
          rintro ⟨p₀, hp₀, γ₀, hγ₀, h_eq⟩
          refine hg ⟨p.1⁻¹ * p₀, (siegelParabolic F n).mul_mem ((siegelParabolic F n).inv_mem p.2)
            hp₀, γ₀, hγ₀, ?_⟩
          calc g = p.1⁻¹ * (p.1 * g) := by simp
            _ = (p.1⁻¹ * p₀) * weylRep F n i * γ₀ := by rw [h_eq]; simp [mul_assoc]
        dsimp only [siegelBasisFunRaw]; split_ifs; ring
    have hright (γ : siegelParahoric F n) (g : GLSymplectic (Fin n) F) :
        siegelBasisFunRaw h2u n ω hω s i (g * γ.1) =
          (parahoricChar h2u ω hω γ : ℂ) * siegelBasisFunRaw h2u n ω hω s i g := by
      classical
      by_cases hg : ∃ p₀ ∈ siegelParabolic F n, ∃ γ₀ ∈ siegelParahoric F n,
          g = p₀ * weylRep F n i * γ₀
      · rcases hg with ⟨p₀, hp₀, γ₀, hγ₀, rfl⟩
        have h1 : (p₀ * weylRep F n i * γ₀) * γ.1 =
            (⟨p₀, hp₀⟩ : siegelParabolic F n).1 * weylRep F n i * (⟨γ₀, hγ₀⟩ * γ).1 := by
          simp [mul_assoc]
        rw [h1, siegelBasisFunRaw_eq_of_decomp h2u ω hω s i ⟨p₀, hp₀⟩ (⟨γ₀, hγ₀⟩ * γ),
          siegelBasisFunRaw_eq_of_decomp h2u ω hω s i ⟨p₀, hp₀⟩ ⟨γ₀, hγ₀⟩,
          map_mul, Units.val_mul]; ring
      · have hgγ : ¬ ∃ p₀ ∈ siegelParabolic F n, ∃ γ₀ ∈ siegelParahoric F n,
            g * γ.1 = p₀ * weylRep F n i * γ₀ := by
          rintro ⟨p₀, hp₀, γ₀, hγ₀, h_eq⟩
          refine hg ⟨p₀, hp₀, γ₀ * γ.1⁻¹,
            (siegelParahoric F n).mul_mem hγ₀ ((siegelParahoric F n).inv_mem γ.2), ?_⟩
          calc g = (g * γ.1) * γ.1⁻¹ := by simp
            _ = p₀ * weylRep F n i * (γ₀ * γ.1⁻¹) := by rw [h_eq]; simp [mul_assoc]
        dsimp only [siegelBasisFunRaw]; split_ifs; ring
    have hloc : IsLocallyConstant (siegelBasisFunRaw h2u n ω hω s i) := by
      rw [IsLocallyConstant.iff_eventually_eq]; intro g
      let U : Set (GLSymplectic (Fin n) F) :=
        ⋂ q : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n),
          (fun k : GLSymplectic (Fin n) F ↦ k.1.val q.1 q.2 -
            (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) q.1 q.2) ⁻¹' valuationBall F 1
      have hU_open : IsOpen U := by
        refine isOpen_iInter_of_finite fun q ↦ (isOpen_valuationBall_local 1).preimage ?_
        have h1 : Continuous (fun k : GLSymplectic (Fin n) F ↦ k.1.val) :=
          Units.continuous_val.comp continuous_subtype_val
        exact ((continuous_apply q.2).comp ((continuous_apply q.1).comp h1)).sub continuous_const
      have hnhds : U ∈ 𝓝 (1 : GLSymplectic (Fin n) F) := hU_open.mem_nhds (by simp [U])
      have ht : Filter.Tendsto (fun x : GLSymplectic (Fin n) F ↦ g⁻¹ * x) (𝓝 g) (𝓝 (g⁻¹ * g)) :=
        (continuous_const.mul continuous_id).continuousAt
      rw [inv_mul_cancel] at ht
      refine Filter.mem_of_superset (ht hnhds) fun x hx ↦ ?_
      change siegelBasisFunRaw h2u n ω hω s i x = siegelBasisFunRaw h2u n ω hω s i g
      have hx_mem (a b : Fin n ⊕ Fin n) :
          (g⁻¹ * x).1.val a b - (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) a b ∈
            valuationBall F 1 := Set.mem_iInter.mp hx (a, b)
      have hγ : g⁻¹ * x ∈ siegelParahoric F n := by
        rw [mem_siegelParahoric_iff, mem_maxCompactSp_iff]
        refine ⟨fun a b ↦ ?_, fun r c ↦ ?_⟩
        · have h2 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) a b ∈ 𝒪[F] := by
            by_cases hab : a = b <;> simp [Matrix.one_apply, hab, zero_mem, one_mem]
          simpa using Subring.add_mem _ (mem_integer_of_mem_valuationBall_one (hx_mem a b)) h2
        · have h1 := hx_mem (Sum.inr r) (Sum.inl c)
          have hball := image_maximalIdeal_pow_eq_valuationBall (K := F) 1
          rw [pow_one, Nat.cast_one] at hball; rw [← hball] at h1
          simpa [Matrix.one_apply] using h1
      have hγK := mem_maxCompactSp_iff.mp (mem_siegelParahoric_iff.mp hγ).1
      rw [show x = g * (⟨g⁻¹ * x, hγ⟩ : siegelParahoric F n).1 by simp, hright ⟨g⁻¹ * x, hγ⟩ g]
      have hu_res :
          residue 𝒪[F] ((isUnit_det_lowerRight_of_mem_siegelParahoric hγ).unit : 𝒪[F]) = 1 := by
        let D₀ : Matrix (Fin n) (Fin n) 𝒪[F] :=
          Matrix.of fun r c ↦ ⟨(g⁻¹ * x).1.val (Sum.inr r) (Sum.inr c), hγK (Sum.inr r) (Sum.inr c)⟩
        have hD_res : D₀.map (residue 𝒪[F]) = 1 := by
          ext r c; have h1 := hx_mem (Sum.inr r) (Sum.inr c)
          have hball := image_maximalIdeal_pow_eq_valuationBall (K := F) 1
          rw [pow_one, Nat.cast_one] at hball; rw [← hball] at h1
          obtain ⟨m, hm, hm_eq⟩ := h1
          have hsub : D₀ r c - (1 : Matrix (Fin n) (Fin n) 𝒪[F]) r c = m := by
            ext; by_cases hrc : r = c <;> simp [D₀, Matrix.one_apply, hrc, hm_eq]
          have h0 := (IsLocalRing.residue_eq_zero_iff m).mpr hm
          rw [← hsub, map_sub, sub_eq_zero] at h0
          by_cases hrc : r = c <;> simpa [Matrix.one_apply, hrc] using h0
        change residue 𝒪[F] D₀.det = 1; rw [← det_map_ringHom, hD_res, det_one]
      have hchar_one : parahoricChar h2u ω hω ⟨g⁻¹ * x, hγ⟩ = 1 := by
        have h1 := quadChar_eq_one_of_residue_eq_one h2u ω hω
          (isUnit_det_lowerRight_of_mem_siegelParahoric hγ).unit hu_res
        have hu_eq : Units.map (Subring.subtype 𝒪[F]).toMonoidHom
            (isUnit_det_lowerRight_of_mem_siegelParahoric hγ).unit =
          Units.mk0 _ (det_lowerRight_ne_zero_of_mem_siegelParahoric hγ) := by ext; rfl
        rwa [hu_eq] at h1
      simp [hchar_one]
    exact mem_parahoricSubspace_iff.mpr ⟨mem_inducedSpace_iff.mpr ⟨hloc, hleft⟩, hright⟩⟩

/-- Explicit value of `siegelBasisFun` on $P w_i \Gamma$. -/
theorem siegelBasisFun_apply_mul_weylRep_mul {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    {n : ℕ} (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) (i : Fin (n + 1))
    (p : siegelParabolic F n) (γ : siegelParahoric F n) :
    (siegelBasisFun h2u n ω hω s i : GLSymplectic (Fin n) F → ℂ) (p.1 * weylRep F n i * γ.1) =
      (ω (siegelUpperLeft p).det : ℂ) *
        ((normalizedAbsoluteValue F ((siegelUpperLeft p).det : F) : ℝ) : ℂ) ^
          (s + ((n : ℂ) + 1) / 2) * (parahoricChar h2u ω hω γ : ℂ) :=
  siegelBasisFunRaw_eq_of_decomp h2u ω hω s i p γ

/-- Kronecker-delta normalization $f_i(w_j) = \delta_{ij}$ of `siegelBasisFun`. -/
@[simp, grind =]
theorem siegelBasisFun_weylRep {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ} (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) (i j : Fin (n + 1)) :
    (siegelBasisFun h2u n ω hω s i : GLSymplectic (Fin n) F → ℂ) (weylRep F n j) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have h1 : weylRep F n i = (1 : siegelParabolic F n).1 * weylRep F n i *
        (1 : siegelParahoric F n).1 := by simp
    have hpar1 : (parahoricChar h2u ω hω (1 : siegelParahoric F n) : ℂ) = 1 := by
      rw [map_one, Units.val_one]
    have hUL1 : siegelUpperLeft (1 : siegelParabolic F n) = 1 := by
      ext r c; rw [coe_siegelUpperLeft]
      change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (Sum.inl r) (Sum.inl c) = _
      by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
    rw [h1, siegelBasisFun_apply_mul_weylRep_mul, hpar1, hUL1, map_one, map_one]
    simp
  · classical
    have hnot : ¬ ∃ p ∈ siegelParabolic F n, ∃ γ ∈ siegelParahoric F n,
        weylRep F n j = p * weylRep F n i * γ := by
      rintro ⟨p, hp, γ, hγ, heq⟩
      exact hij ((existsUnique_doubleCoset_weylRep n (weylRep F n j)).unique
        ⟨p, hp, γ, hγ, heq⟩
        ⟨1, (siegelParabolic F n).one_mem, 1, (siegelParahoric F n).one_mem, by simp⟩)
    change siegelBasisFunRaw h2u n ω hω s i (weylRep F n j) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- Linear independence of $\{f_i\}_{0 \le i \le n}$ in $I_n(\omega, s)^{\Gamma, \omega}$. -/
theorem linearIndependent_siegelBasisFun {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    (n : ℕ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) :
    LinearIndependent ℂ (siegelBasisFun h2u n ω hω s) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have heval := congrArg (fun f : parahoricSubspace h2u n ω hω s ↦
    (f : GLSymplectic (Fin n) F → ℂ) (weylRep F n j)) hc
  simpa [Submodule.coe_sum, Submodule.coe_smul, siegelBasisFun_weylRep] using heval

/-- Spanning property: $I_n(\omega, s)^{\Gamma, \omega}$ is spanned by $\{f_i\}_{0 \le i \le n}$. -/
theorem span_range_siegelBasisFun {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    (n : ℕ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) :
    Submodule.span ℂ (Set.range (siegelBasisFun h2u n ω hω s)) = ⊤ := by
  rw [eq_top_iff]; intro f _
  let diff := f - ∑ i : Fin (n + 1),
    ((f : GLSymplectic (Fin n) F → ℂ) (weylRep F n i)) • siegelBasisFun h2u n ω hω s i
  have hdiff_zero : diff = 0 := by
    ext g; obtain ⟨j, ⟨p, hp, γ, hγ, rfl⟩, -⟩ := existsUnique_doubleCoset_weylRep n g
    have hj : (diff : GLSymplectic (Fin n) F → ℂ) (weylRep F n j) = 0 := by
      simp [diff, siegelBasisFun_weylRep]
    have hR := (mem_parahoricSubspace_iff.mp diff.2).2 ⟨γ, hγ⟩ (p * weylRep F n j)
    have hL := (mem_inducedSpace_iff.mp (mem_parahoricSubspace_iff.mp diff.2).1).2
      ⟨p, hp⟩ (weylRep F n j)
    rw [hR, hL, hj]; simp
  rw [sub_eq_zero.mp hdiff_zero]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Canonical $\mathbb{C}$-linear isomorphism
$I_n(\omega, s)^{\Gamma, \omega} \simeq_{\mathbb{C}} \mathbb{C}^{n+1}$ sending $f$ to
$(f(w_0), \dots, f(w_n))$. -/
noncomputable def parahoricSubspaceLinearEquiv {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    (n : ℕ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) :
    parahoricSubspace h2u n ω hω s ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  LinearEquiv.ofBijective
    { toFun := fun (f : parahoricSubspace h2u n ω hω s) i ↦ f.1 (weylRep F n i)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
    ⟨fun f₁ f₂ h ↦ by
      ext g; obtain ⟨j, ⟨p, hp, γ, hγ, rfl⟩, -⟩ := existsUnique_doubleCoset_weylRep n g
      have hj : (f₁ - f₂).1 (weylRep F n j) = 0 := sub_eq_zero.mpr (congrFun h j)
      have hR := (mem_parahoricSubspace_iff.mp (f₁ - f₂).2).2 ⟨γ, hγ⟩ (p * weylRep F n j)
      have hL := (mem_inducedSpace_iff.mp (mem_parahoricSubspace_iff.mp (f₁ - f₂).2).1).2
        ⟨p, hp⟩ (weylRep F n j)
      have h0 : (f₁ - f₂).1 (p * weylRep F n j * γ) = 0 := by rw [hR, hL, hj]; simp
      exact sub_eq_zero.mp h0,
    fun c ↦ ⟨∑ i : Fin (n + 1), c i • siegelBasisFun h2u n ω hω s i, by
      ext j; simp [siegelBasisFun_weylRep]⟩⟩

/-- Evaluation of `parahoricSubspaceLinearEquiv` at coordinate $i$. -/
@[simp, grind =]
theorem parahoricSubspaceLinearEquiv_apply {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F]))
    (n : ℕ) (ω : Fˣ →* ℂˣ) (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ)
    (f : parahoricSubspace h2u n ω hω s) (i : Fin (n + 1)) :
    parahoricSubspaceLinearEquiv h2u n ω hω s f i =
      (f : GLSymplectic (Fin n) F → ℂ) (weylRep F n i) := by rfl

/-- Dimension formula $\dim_{\mathbb{C}} I_n(\omega, s)^{\Gamma, \omega} = n + 1$. -/
theorem finrank_parahoricSubspace {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (h2u : IsUnit (2 : 𝒪[F])) (n : ℕ) (ω : Fˣ →* ℂˣ)
    (hω : ∀ x : Fˣ, ω x ^ 2 = 1) (s : ℂ) :
    Module.finrank ℂ (parahoricSubspace h2u n ω hω s) = n + 1 := by
  rw [LinearEquiv.finrank_eq (parahoricSubspaceLinearEquiv h2u n ω hω s), Module.finrank_fin_fun]

end Papers.arxiv_2302_04429
