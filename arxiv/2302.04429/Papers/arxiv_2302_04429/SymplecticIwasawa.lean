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

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import TauCeti.Topology.Algebra.SymplecticGroup
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Symplectic Subgroups, Weyl Representatives, and Iwasawa Decomposition

This module formalizes the symplectic group $\mathrm{Sp}_n(F)$, its maximal compact subgroup
$K = \mathrm{Sp}_n(\mathfrak{o}_F)$, the Siegel parabolic subgroup $P$, the Siegel parahoric
subgroup $\Gamma$, the Weyl double-coset representatives $w_i$ ($0 \le i \le n$), and the Iwasawa
decomposition $G = P K$ over a non-archimedean local field for Masahiro Watanabe, *On the
calculation of the ramified Siegel series* (`arXiv:2302.04429v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.maxCompactSp`: maximal compact subgroup
  $K = \mathrm{Sp}_n(\mathfrak{o}_F)$.
- `Papers.arxiv_2302_04429.siegelParabolic`, `siegelLevi`, `siegelUnipUpper`, `siegelUnipLower`,
  `siegelUpperLeft`: Siegel parabolic subgroup $P \le \mathrm{Sp}_n(F)$ and Levi-unipotent maps.
- `Papers.arxiv_2302_04429.siegelParahoric`,
  `isUnit_det_lowerRight_of_mem_siegelParahoric`: parahoric subgroup $\Gamma \le K$ and unit
  invertibility of $\det D_\gamma \in \mathfrak{o}_F^\times$.
- `Papers.arxiv_2302_04429.weylRep`: double-coset representatives $w_i$ ($0 \le i \le n$).
- `Papers.arxiv_2302_04429.iwasawa_decomp`: Iwasawa decomposition $G = P K$.

## Source correspondence

- `On_the_calculation_of_the_ramified_Siegel_series_250901.tex`
  lines 123–140, 265–288, 312–320 (and 144–148, 304–308, 341–345): $\mathrm{Sp}_n(F)$, $K$, $P$,
  $\Gamma$, Levi-unipotent elements, $w_i$, and $G = P K$.
-/

public section

namespace Papers.arxiv_2302_04429

open Matrix IsLocalRing TauCeti
open scoped ValuativeRel

/-! ### Symplectic Subgroups, Levi-Unipotent Builders, and Weyl Representatives -/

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

/-- Maximal compact subgroup $K = \mathrm{Sp}_n(\mathfrak{o}_F)$ inside $\mathrm{Sp}_n(F)$,
consisting of symplectic matrices with all entries in $\mathfrak{o}_F$. -/
def maxCompactSp (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    Subgroup (GLSymplectic (Fin n) F) where
  carrier := {g | ∀ x y, g.1.val x y ∈ 𝒪[F]}
  one_mem' x y := by
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) x y ∈ 𝒪[F]
    by_cases h : x = y <;> simp [Matrix.one_apply, h, zero_mem, one_mem]
  mul_mem' {g h} hg hh x y := by
    rw [Set.mem_ofPred_eq] at hg hh
    change (g.1.val * h.1.val) x y ∈ 𝒪[F]; rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun z _ ↦ Subring.mul_mem _ (hg x z) (hh z y)
  inv_mem' {g} hg x y := by
    rw [Set.mem_ofPred_eq] at hg; rw [coe_inv_glSymplectic]
    cases x <;> cases y <;>
      simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, neg_mem_iff, hg _ _]

/-- Explicit carrier of `maxCompactSp`. -/
theorem maxCompactSp_def (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    (maxCompactSp F n : Set (GLSymplectic (Fin n) F)) =
      {g | ∀ x y, g.1.val x y ∈ 𝒪[F]} := by rfl

/-- Membership in `maxCompactSp` is equivalent to all matrix entries lying in $\mathfrak{o}_F$. -/
@[grind =]
theorem mem_maxCompactSp_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {g : GLSymplectic (Fin n) F} :
    g ∈ maxCompactSp F n ↔ ∀ x y, g.1.val x y ∈ 𝒪[F] := by rfl

/-- $K = \mathrm{Sp}_n(\mathfrak{o}_F)$ coincides with the image of
`GLSymplectic (Fin n) 𝒪[F]` under the inclusion $\mathfrak{o}_F \hookrightarrow F$. -/
theorem maxCompactSp_eq_range_map (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    maxCompactSp F n = (GLSymplectic.map (Fin n) (Subring.subtype 𝒪[F])).range := by
  ext g; simp only [mem_maxCompactSp_iff, MonoidHom.mem_range]
  refine ⟨fun hg ↦ ?_, fun ⟨k₀, hk₀⟩ x y ↦ ?_⟩
  · let M₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) 𝒪[F] := fun x y ↦ ⟨g.1.val x y, hg x y⟩
    have hmapM : M₀.map (Subring.subtype 𝒪[F]) = g.1.val := by ext x y; rfl
    have hmapJ : (Matrix.J (Fin n) 𝒪[F]).map (Subring.subtype 𝒪[F]) = Matrix.J (Fin n) F := by
      ext x y; cases x <;> cases y <;>
        (rename_i r c; by_cases h : r = c <;> simp [Matrix.J, h])
    have hsymp₀ : M₀ ∈ Matrix.symplecticGroup (Fin n) 𝒪[F] := by
      rw [SymplecticGroup.mem_iff]; ext x y
      have hF := (GLSymplectic.mem_iff (M := g.1)).mp g.2
      have h1 : (M₀ * Matrix.J (Fin n) 𝒪[F] * M₀ᵀ).map (Subring.subtype 𝒪[F]) =
          (Matrix.J (Fin n) 𝒪[F]).map (Subring.subtype 𝒪[F]) := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hmapM, hmapJ, hF]
      exact congr_fun (congr_fun h1 x) y
    refine ⟨⟨GLSymplectic.ofSymplecticGroup (Fin n) 𝒪[F] ⟨M₀, hsymp₀⟩,
      GLSymplectic.ofSymplecticGroup_mem (Fin n) 𝒪[F] ⟨M₀, hsymp₀⟩⟩, ?_⟩
    ext x y; simp [GLSymplectic.coe_map, GLSymplectic.coe_ofSymplecticGroup, M₀]
  · have h1 := congr_fun (congr_fun (congrArg (fun u : GLSymplectic (Fin n) F ↦ u.1.val) hk₀) x) y
    rw [GLSymplectic.coe_map] at h1; exact h1 ▸ (k₀.1.val x y).2

/-- The Siegel parabolic subgroup $P \le \mathrm{Sp}_n(F)$ of matrices with zero lower-left
$n \times n$ block. -/
def siegelParabolic (F : Type*) [Field F] (n : ℕ) : Subgroup (GLSymplectic (Fin n) F) where
  carrier := {g | ∀ i j : Fin n, g.1.val (Sum.inr i) (Sum.inl j) = 0}
  one_mem' i j := by
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (Sum.inr i) (Sum.inl j) = 0; simp
  mul_mem' {g h} hg hh i j := by
    rw [Set.mem_ofPred_eq] at hg hh
    change (g.1.val * h.1.val) (Sum.inr i) (Sum.inl j) = 0
    rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [hg, hh]
  inv_mem' {g} hg i j := by
    rw [Set.mem_ofPred_eq] at hg; rw [coe_inv_glSymplectic]
    simp only [fromBlocks_apply₂₁, Matrix.neg_apply, transpose_apply, neg_eq_zero]
    exact hg j i

/-- Explicit carrier of `siegelParabolic`. -/
theorem siegelParabolic_def (F : Type*) [Field F] (n : ℕ) :
    (siegelParabolic F n : Set (GLSymplectic (Fin n) F)) =
      {g | ∀ i j : Fin n, g.1.val (Sum.inr i) (Sum.inl j) = 0} := by rfl

/-- Membership in `siegelParabolic` is equivalent to vanishing of the lower-left block. -/
@[grind =]
theorem mem_siegelParabolic_iff {F : Type*} [Field F] {n : ℕ} {g : GLSymplectic (Fin n) F} :
    g ∈ siegelParabolic F n ↔
      ∀ i j : Fin n, g.1.val (Sum.inr i) (Sum.inl j) = 0 := by rfl

/-- Siegel Levi embedding $A \mapsto \mathrm{diag}(A, (A^{\mathrm{T}})^{-1})$ into
$\mathrm{Sp}_n(F)$. -/
def siegelLevi {F : Type*} [Field F] {n : ℕ} (A : GL (Fin n) F) : GLSymplectic (Fin n) F :=
  have hsymp :
      fromBlocks A.val 0 0 ((A⁻¹).valᵀ) ∈ Matrix.symplecticGroup (Fin n) F :=
    SymplecticGroup.fromBlocks_diagonal_mem
      (by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one])
  ⟨GLSymplectic.ofSymplecticGroup (Fin n) F ⟨_, hsymp⟩,
    GLSymplectic.ofSymplecticGroup_mem (Fin n) F ⟨_, hsymp⟩⟩

/-- Block-diagonal matrix underlying `siegelLevi`. -/
theorem siegelLevi_def {F : Type*} [Field F] {n : ℕ} (A : GL (Fin n) F) :
    (siegelLevi A).1.val = fromBlocks A.val 0 0 ((A⁻¹).valᵀ) := by
  simp [siegelLevi, GLSymplectic.coe_ofSymplecticGroup]

/-- Coercion of `siegelLevi` to a $2n \times 2n$ block matrix. -/
@[simp, grind =]
theorem coe_siegelLevi {F : Type*} [Field F] {n : ℕ} (A : GL (Fin n) F) :
    (siegelLevi A).1.val = fromBlocks A.val 0 0 ((A⁻¹).valᵀ) :=
  siegelLevi_def A

/-- Every Siegel Levi element belongs to `siegelParabolic`. -/
theorem siegelLevi_mem_siegelParabolic {F : Type*} [Field F] {n : ℕ} (A : GL (Fin n) F) :
    siegelLevi A ∈ siegelParabolic F n := by
  rw [mem_siegelParabolic_iff]; intro i j; simp

/-- `siegelLevi` maps $1$ to $1$. -/
@[simp]
theorem siegelLevi_one {F : Type*} [Field F] {n : ℕ} :
    siegelLevi (1 : GL (Fin n) F) = 1 := by ext x y; simp [fromBlocks_one]

/-- `siegelLevi` is multiplicative. -/
@[simp]
theorem siegelLevi_mul {F : Type*} [Field F] {n : ℕ} (A B : GL (Fin n) F) :
    siegelLevi (A * B) = siegelLevi A * siegelLevi B := by
  ext x y
  simp [Subgroup.coe_mul, Units.val_mul, fromBlocks_multiply, _root_.mul_inv_rev, transpose_mul]

/-- Upper Siegel unipotent matrix $\begin{pmatrix} 1 & X \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{Sp}_n(F)$ associated to a symmetric matrix $X$. -/
def siegelUnipUpper {F : Type*} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    (hX : X.IsSymm) : GLSymplectic (Fin n) F :=
  ⟨GLSymplectic.ofSymplecticGroup (Fin n) F
      ⟨fromBlocks 1 X 0 1, SymplecticGroup.fromBlocks_upper_mem hX⟩,
    GLSymplectic.ofSymplecticGroup_mem (Fin n) F _⟩

/-- Underlying matrix of `siegelUnipUpper`. -/
theorem siegelUnipUpper_def {F : Type*} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    (hX : X.IsSymm) :
    (siegelUnipUpper X hX).1.val = fromBlocks 1 X 0 1 := by
  simp [siegelUnipUpper, GLSymplectic.coe_ofSymplecticGroup]

/-- Coercion of `siegelUnipUpper` to a $2n \times 2n$ block matrix. -/
@[simp, grind =]
theorem coe_siegelUnipUpper {F : Type*} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    (hX : X.IsSymm) :
    (siegelUnipUpper X hX).1.val = fromBlocks 1 X 0 1 :=
  siegelUnipUpper_def X hX

/-- Every upper Siegel unipotent element belongs to `siegelParabolic`. -/
theorem siegelUnipUpper_mem_siegelParabolic {F : Type*} [Field F] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) F) (hX : X.IsSymm) :
    siegelUnipUpper X hX ∈ siegelParabolic F n := by
  rw [mem_siegelParabolic_iff]; intro i j; simp

/-- Lower Siegel unipotent matrix $\begin{pmatrix} 1 & 0 \\ X & 1 \end{pmatrix}$ in
$\mathrm{Sp}_n(F)$ associated to a symmetric matrix $X$. -/
def siegelUnipLower {F : Type*} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    (hX : X.IsSymm) : GLSymplectic (Fin n) F :=
  ⟨GLSymplectic.ofSymplecticGroup (Fin n) F
      ⟨fromBlocks 1 0 X 1, SymplecticGroup.fromBlocks_lower_mem hX⟩,
    GLSymplectic.ofSymplecticGroup_mem (Fin n) F _⟩

/-- Underlying matrix of `siegelUnipLower`. -/
theorem siegelUnipLower_def {F : Type*} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    (hX : X.IsSymm) :
    (siegelUnipLower X hX).1.val = fromBlocks 1 0 X 1 := by
  simp [siegelUnipLower, GLSymplectic.coe_ofSymplecticGroup]

/-- Coercion of `siegelUnipLower` to a $2n \times 2n$ block matrix. -/
@[simp, grind =]
theorem coe_siegelUnipLower {F : Type*} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    (hX : X.IsSymm) :
    (siegelUnipLower X hX).1.val = fromBlocks 1 0 X 1 :=
  siegelUnipLower_def X hX

private lemma toBlocks₂₁_eq_zero_of_mem_siegelParabolic {F : Type*} [Field F] {n : ℕ}
    {p : GLSymplectic (Fin n) F} (hp : p ∈ siegelParabolic F n) :
    p.1.val.toBlocks₂₁ = 0 := by ext i j; exact (mem_siegelParabolic_iff.mp hp) i j

/-- Group homomorphism extracting the invertible upper-left $n \times n$ block
$A \in \mathrm{GL}_n(F)$ of an element $p \in P$. -/
def siegelUpperLeft {F : Type*} [Field F] {n : ℕ} : siegelParabolic F n →* GL (Fin n) F where
  toFun p :=
    let M := p.1.1.val
    have hC := toBlocks₂₁_eq_zero_of_mem_siegelParabolic p.2
    have hmul₁ : M * (p.1⁻¹ : GLSymplectic (Fin n) F).1.val = 1 := Units.mul_inv p.1.1
    have hmul₂ : (p.1⁻¹ : GLSymplectic (Fin n) F).1.val * M = 1 := Units.inv_mul p.1.1
    ⟨M.toBlocks₁₁, M.toBlocks₂₂ᵀ,
      by ext i j; rw [coe_inv_glSymplectic, hC] at hmul₁
         conv_lhs at hmul₁ => rw [← M.fromBlocks_toBlocks, hC]
         simpa [fromBlocks_multiply, Matrix.one_apply] using
           congr_fun (congr_fun hmul₁ (Sum.inl i)) (Sum.inl j),
      by ext i j; rw [coe_inv_glSymplectic, hC] at hmul₂
         conv_lhs at hmul₂ => rw [← M.fromBlocks_toBlocks, hC]
         simpa [fromBlocks_multiply, Matrix.one_apply] using
           congr_fun (congr_fun hmul₂ (Sum.inl i)) (Sum.inl j)⟩
  map_one' := by
    ext i j
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (Sum.inl i) (Sum.inl j) =
      (1 : Matrix (Fin n) (Fin n) F) i j
    simp [Matrix.one_apply]
  map_mul' p q := by
    ext i j
    change (p.1.1.val * q.1.1.val) (Sum.inl i) (Sum.inl j) =
      (p.1.1.val.toBlocks₁₁ * q.1.1.val.toBlocks₁₁) i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
    simp [toBlocks₁₁, (mem_siegelParabolic_iff.mp q.2) _ j]

/-- Underlying matrix of `siegelUpperLeft`. -/
theorem siegelUpperLeft_def {F : Type*} [Field F] {n : ℕ} (p : siegelParabolic F n) :
    (siegelUpperLeft p).val = p.1.1.val.toBlocks₁₁ := by rfl

/-- Coercion of `siegelUpperLeft` to an $n \times n$ matrix. -/
@[simp, grind =]
theorem coe_siegelUpperLeft {F : Type*} [Field F] {n : ℕ} (p : siegelParabolic F n) :
    (siegelUpperLeft p).val = p.1.1.val.toBlocks₁₁ := by rfl

/-- Inverse of `siegelUpperLeft` as the transpose of the lower-right block. -/
theorem coe_inv_siegelUpperLeft {F : Type*} [Field F] {n : ℕ} (p : siegelParabolic F n) :
    (siegelUpperLeft p)⁻¹.val = (p.1.1.val.toBlocks₂₂)ᵀ := by rfl

/-- Block form $\begin{pmatrix} A & B \\ 0 & (A^{-1})^{\mathrm{T}} \end{pmatrix}$ of any element of
the Siegel parabolic subgroup $P$. -/
theorem coe_siegelParabolic_eq_fromBlocks {F : Type*} [Field F] {n : ℕ}
    (p : siegelParabolic F n) :
    p.1.1.val =
      fromBlocks (siegelUpperLeft p).val p.1.1.val.toBlocks₁₂ 0
        (((siegelUpperLeft p)⁻¹).valᵀ) := by
  conv_lhs => rw [← p.1.1.val.fromBlocks_toBlocks]
  rw [toBlocks₂₁_eq_zero_of_mem_siegelParabolic p.2, coe_siegelUpperLeft, coe_inv_siegelUpperLeft,
    transpose_transpose]

/-- Levi-unipotent factorization
$p = \mathrm{diag}(A, (A^{\mathrm{T}})^{-1}) \begin{pmatrix} 1 & S \\ 0 & 1 \end{pmatrix}$ for
every $p \in P$. -/
theorem eq_siegelLevi_mul_siegelUnipUpper {F : Type*} [Field F] {n : ℕ}
    (p : siegelParabolic F n) :
    ∃ (S : Matrix (Fin n) (Fin n) F) (hS : S.IsSymm),
      p.1 = siegelLevi (siegelUpperLeft p) * siegelUnipUpper S hS := by
  let A := siegelUpperLeft p; let B := p.1.1.val.toBlocks₁₂; let S := (A⁻¹).val * B
  have hp_symp := SymplecticGroup.transpose_mem
    ((GLSymplectic.mem_iff_mem_symplecticGroup (M := p.1.1)).mp p.1.2)
  rw [coe_siegelParabolic_eq_fromBlocks p, fromBlocks_transpose,
    SymplecticGroup.fromBlocks_mem_iff] at hp_symp
  have hAB : A.val * Bᵀ = B * A.valᵀ := by simpa [A, B] using hp_symp.1
  have hinvA : (A⁻¹).val * A.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hS : S.IsSymm := by
    dsimp [Matrix.IsSymm, S]; rw [transpose_mul]
    calc Bᵀ * (A⁻¹).valᵀ = ((A⁻¹).val * A.val) * Bᵀ * (A⁻¹).valᵀ := by
          rw [hinvA, Matrix.one_mul]
      _ = (A⁻¹).val * (A.val * Bᵀ) * (A⁻¹).valᵀ := by rw [Matrix.mul_assoc ((A⁻¹).val)]
      _ = (A⁻¹).val * B * (A.valᵀ * (A⁻¹).valᵀ) := by
          rw [hAB]; simp only [Matrix.mul_assoc]
      _ = (A⁻¹).val * B := by
          rw [← transpose_mul, hinvA, transpose_one, Matrix.mul_one]
  refine ⟨S, hS, ?_⟩
  ext x y; rw [coe_siegelParabolic_eq_fromBlocks p]
  simp only [Subgroup.coe_mul, Units.val_mul, coe_siegelLevi, coe_siegelUnipUpper,
    fromBlocks_multiply, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have hAS : A.val * S = B := by
    dsimp [S]
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  rw [hAS]

/-- The Siegel parahoric subgroup $\Gamma = \{k \in K \mid C_k \equiv 0 \pmod{\mathfrak{p}_F}\}$. -/
def siegelParahoric (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    Subgroup (GLSymplectic (Fin n) F) where
  carrier := {g | g ∈ maxCompactSp F n ∧
    ∀ i j : Fin n, g.1.val (Sum.inr i) (Sum.inl j) ∈ ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F])}
  one_mem' := ⟨(maxCompactSp F n).one_mem, fun i j ↦ ⟨0, zero_mem _, by
    change (0 : F) = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (Sum.inr i) (Sum.inl j); simp⟩⟩
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq] at hg hh
    have hgK := mem_maxCompactSp_iff.mp hg.1; have hhK := mem_maxCompactSp_iff.mp hh.1
    refine ⟨(maxCompactSp F n).mul_mem hg.1 hh.1, fun i j ↦ ?_⟩
    change (g.1.val * h.1.val) (Sum.inr i) (Sum.inl j) ∈ ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F])
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    refine ⟨(∑ k : Fin n, (⟨_, hgK (Sum.inr i) (Sum.inl k)⟩ : 𝒪[F]) *
        ⟨_, hhK (Sum.inl k) (Sum.inl j)⟩) +
      (∑ k : Fin n, (⟨_, hgK (Sum.inr i) (Sum.inr k)⟩ : 𝒪[F]) *
        ⟨_, hhK (Sum.inr k) (Sum.inl j)⟩),
      Ideal.add_mem _ (Ideal.sum_mem _ fun k _ ↦ by
        obtain ⟨m, hm, hm_eq⟩ := hg.2 i k
        rw [show (⟨_, hgK (Sum.inr i) (Sum.inl k)⟩ : 𝒪[F]) = m from Subtype.ext hm_eq.symm]
        exact Ideal.mul_mem_right _ _ hm)
      (Ideal.sum_mem _ fun k _ ↦ by
        obtain ⟨m, hm, hm_eq⟩ := hh.2 k j
        rw [show (⟨_, hhK (Sum.inr k) (Sum.inl j)⟩ : 𝒪[F]) = m from Subtype.ext hm_eq.symm]
        exact Ideal.mul_mem_left _ _ hm), by simp⟩
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq] at hg
    refine ⟨(maxCompactSp F n).inv_mem hg.1, fun i j ↦ ?_⟩
    obtain ⟨m, hm, hm_eq⟩ := hg.2 j i
    exact ⟨-m, neg_mem hm, by rw [coe_inv_glSymplectic]; simp [toBlocks₂₁, hm_eq]⟩

/-- Explicit carrier of `siegelParahoric`. -/
theorem siegelParahoric_def (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    (siegelParahoric F n : Set (GLSymplectic (Fin n) F)) =
      {g | g ∈ maxCompactSp F n ∧
        ∀ i j : Fin n, g.1.val (Sum.inr i) (Sum.inl j) ∈
          ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F])} := by rfl

/-- Membership in `siegelParahoric` is equivalent to integrality and congruence of the lower-left
block modulo $\mathfrak{m}_F$. -/
@[grind =]
theorem mem_siegelParahoric_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {g : GLSymplectic (Fin n) F} :
    g ∈ siegelParahoric F n ↔
      g ∈ maxCompactSp F n ∧
        ∀ i j : Fin n, g.1.val (Sum.inr i) (Sum.inl j) ∈
          ((↑) : 𝒪[F] → F) '' (𝓂[F] : Set 𝒪[F]) := by rfl

/-- Inclusion $\Gamma \le K$. -/
theorem siegelParahoric_le_maxCompactSp (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    siegelParahoric F n ≤ maxCompactSp F n := fun _ hg ↦ (mem_siegelParahoric_iff.mp hg).1

/-- Inclusion $P \cap K \le \Gamma$. -/
theorem siegelParabolic_inf_maxCompactSp_le_siegelParahoric (F : Type*) [Field F] [ValuativeRel F]
    (n : ℕ) : siegelParabolic F n ⊓ maxCompactSp F n ≤ siegelParahoric F n := by
  intro g hg; rw [Subgroup.mem_inf, mem_siegelParabolic_iff] at hg
  exact mem_siegelParahoric_iff.mpr ⟨hg.2, fun i j ↦ ⟨0, zero_mem _, by simp [hg.1 i j]⟩⟩

/-- Double-coset representative $w_i \in \mathrm{Sp}_n(F)$ ($0 \le i \le n$), acting as the
identity on coordinates $< n - i$ and $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ on
coordinates $\ge n - i$. -/
def weylRep (F : Type*) [Field F] (n : ℕ) (i : Fin (n + 1)) : GLSymplectic (Fin n) F :=
  let A : Matrix (Fin n) (Fin n) F := diagonal fun k ↦ if k.val < n - i.val then 1 else 0
  let C : Matrix (Fin n) (Fin n) F := diagonal fun k ↦ if k.val < n - i.val then 0 else 1
  have hsymp : fromBlocks A (-C) C A ∈ Matrix.symplecticGroup (Fin n) F := by
    rw [SymplecticGroup.fromBlocks_mem_iff]; refine ⟨?_, ?_, ?_⟩ <;>
      (ext r c; by_cases h : r = c
       · subst h; by_cases hk : r.val < n - i.val <;> simp [A, C, hk]
       · simp [A, C, h])
  ⟨GLSymplectic.ofSymplecticGroup (Fin n) F ⟨fromBlocks A (-C) C A, hsymp⟩,
    GLSymplectic.ofSymplecticGroup_mem (Fin n) F _⟩

/-- Explicit block-diagonal matrix of `weylRep`. -/
theorem weylRep_def (F : Type*) [Field F] (n : ℕ) (i : Fin (n + 1)) :
    (weylRep F n i).1.val =
      fromBlocks (diagonal fun k : Fin n ↦ if k.val < n - i.val then (1 : F) else 0)
        (-(diagonal fun k : Fin n ↦ if k.val < n - i.val then (0 : F) else 1))
        (diagonal fun k : Fin n ↦ if k.val < n - i.val then (0 : F) else 1)
        (diagonal fun k : Fin n ↦ if k.val < n - i.val then (1 : F) else 0) := by
  simp [weylRep, GLSymplectic.coe_ofSymplecticGroup]

/-- Coercion of `weylRep` to a $2n \times 2n$ block matrix. -/
@[simp, grind =]
theorem coe_weylRep (F : Type*) [Field F] (n : ℕ) (i : Fin (n + 1)) :
    (weylRep F n i).1.val =
      fromBlocks (diagonal fun k : Fin n ↦ if k.val < n - i.val then (1 : F) else 0)
        (-(diagonal fun k : Fin n ↦ if k.val < n - i.val then (0 : F) else 1))
        (diagonal fun k : Fin n ↦ if k.val < n - i.val then (0 : F) else 1)
        (diagonal fun k : Fin n ↦ if k.val < n - i.val then (1 : F) else 0) :=
  weylRep_def F n i

/-- At index $0$, $w_0 = 1$. -/
@[simp, grind =]
theorem weylRep_zero (F : Type*) [Field F] (n : ℕ) : weylRep F n 0 = 1 := by
  ext x y; simp [coe_weylRep, Fin.is_lt, fromBlocks_one]

/-- At index $n$, $w_n = J_n = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
theorem coe_weylRep_last (F : Type*) [Field F] (n : ℕ) :
    (weylRep F n ⟨n, Nat.lt_succ_self n⟩).1.val = Matrix.J (Fin n) F := by
  simp [coe_weylRep, Matrix.J]

/-- Every Weyl representative $w_i$ lies in $K = \mathrm{Sp}_n(\mathfrak{o}_F)$. -/
theorem weylRep_mem_maxCompactSp (F : Type*) [Field F] [ValuativeRel F] (n : ℕ)
    (i : Fin (n + 1)) : weylRep F n i ∈ maxCompactSp F n := by
  rw [mem_maxCompactSp_iff]; intro x y; rw [coe_weylRep]
  cases x <;> cases y <;>
    (rename_i r c; by_cases hrc : r = c
     · subst hrc; by_cases hk : r.val < n - i.val <;>
         simp [diagonal, hk, zero_mem, one_mem, neg_mem_iff]
     · simp [diagonal, hrc, zero_mem])

/-! ### Parahoric Determinant Unit and Iwasawa Decomposition -/

private def blockB {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  fun r c ↦ ⟨k.1.1.val (Sum.inl r) (Sum.inr c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

private def blockC {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  fun r c ↦ ⟨k.1.1.val (Sum.inr r) (Sum.inl c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

private def blockD {F : Type*} [Field F] [ValuativeRel F] {n : ℕ} (k : maxCompactSp F n) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  fun r c ↦ ⟨k.1.1.val (Sum.inr r) (Sum.inr c), (mem_maxCompactSp_iff.mp k.2) _ _⟩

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

/-- Invertibility of the determinant of the lower-right block of any parahoric element. -/
theorem isUnit_det_lowerRight_of_mem_siegelParahoric {F : Type*} [Field F] [ValuativeRel F]
    {n : ℕ} {γ : GLSymplectic (Fin n) F} (hγ : γ ∈ siegelParahoric F n) :
    IsUnit (Matrix.det (fun r c : Fin n ↦ (⟨γ.1.val (Sum.inr r) (Sum.inr c),
      (mem_maxCompactSp_iff.mp (mem_siegelParahoric_iff.mp hγ).1)
        (Sum.inr r) (Sum.inr c)⟩ : 𝒪[F]))) := by
  have hγK := (mem_siegelParahoric_iff.mp hγ).1
  have hinv := (siegelParahoric F n).inv_mem hγ
  have hinvK := (mem_siegelParahoric_iff.mp hinv).1
  have h1 : (blockD (⟨γ, hγK⟩ * ⟨γ⁻¹, hinvK⟩)).map (residue 𝒪[F]) =
      (blockD ⟨γ, hγK⟩).map (residue 𝒪[F]) * (blockD ⟨γ⁻¹, hinvK⟩).map (residue 𝒪[F]) := by
    rw [blockD_mul, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      blockC_map_residue_eq_zero hγ, Matrix.zero_mul, zero_add]
  have hone : (blockD (⟨γ, hγK⟩ * ⟨γ⁻¹, hinvK⟩)).map (residue 𝒪[F]) = 1 := by
    ext r c
    have hsub : blockD (⟨γ, hγK⟩ * ⟨γ⁻¹, hinvK⟩) r c = (1 : Matrix (Fin n) (Fin n) 𝒪[F]) r c := by
      ext; by_cases hrc : r = c <;> simp [blockD, Matrix.one_apply, hrc]
    rw [Matrix.map_apply, hsub]; by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
  rw [hone] at h1
  have hres : IsUnit (residue 𝒪[F] (blockD ⟨γ, hγK⟩).det) := by
    rw [← det_map_ringHom, ← Matrix.isUnit_iff_isUnit_det]; exact IsUnit.of_mul_eq_one _ h1.symm
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres.ne_zero

/-- Non-vanishing in $F$ of the determinant of the lower-right block of any parahoric element. -/
theorem det_lowerRight_ne_zero_of_mem_siegelParahoric {F : Type*} [Field F] [ValuativeRel F]
    {n : ℕ} {γ : GLSymplectic (Fin n) F} (hγ : γ ∈ siegelParahoric F n) :
    ((Matrix.det (fun r c : Fin n ↦ (⟨γ.1.val (Sum.inr r) (Sum.inr c),
      (mem_maxCompactSp_iff.mp (mem_siegelParahoric_iff.mp hγ).1)
        (Sum.inr r) (Sum.inr c)⟩ : 𝒪[F])) : 𝒪[F]) : F) ≠ 0 :=
  ((isUnit_det_lowerRight_of_mem_siegelParahoric hγ).map (Subring.subtype 𝒪[F])).ne_zero

private noncomputable def siegelLeviOfIntegerUnit {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (U₀ : GL (Fin n) 𝒪[F]) : GLSymplectic (Fin n) F :=
  siegelLevi (Units.map (RingHom.mapMatrix (Subring.subtype 𝒪[F])).toMonoidHom U₀)

private lemma siegelLeviOfIntegerUnit_mem_parabolic_inf_compact {F : Type*} [Field F]
    [ValuativeRel F] {n : ℕ} (U₀ : GL (Fin n) 𝒪[F]) :
    siegelLeviOfIntegerUnit U₀ ∈ siegelParabolic F n ⊓ maxCompactSp F n := by
  unfold siegelLeviOfIntegerUnit; rw [Subgroup.mem_inf]
  refine ⟨siegelLevi_mem_siegelParabolic _, ?_⟩
  rw [mem_maxCompactSp_iff]; intro x y; rw [coe_siegelLevi]
  cases x <;> cases y <;> simp [zero_mem]

private def singleCoordSwapSp (F : Type*) [Field F] (n : ℕ) (j₀ : Fin n) :
    GLSymplectic (Fin n) F :=
  let A : Matrix (Fin n) (Fin n) F := diagonal fun k ↦ if k = j₀ then 0 else 1
  let C : Matrix (Fin n) (Fin n) F := diagonal fun k ↦ if k = j₀ then 1 else 0
  have hsymp : fromBlocks A (-C) C A ∈ Matrix.symplecticGroup (Fin n) F := by
    rw [SymplecticGroup.fromBlocks_mem_iff]; refine ⟨?_, ?_, ?_⟩ <;>
      (ext r c; by_cases h : r = c
       · subst h; by_cases hk : r = j₀ <;> simp [A, C, hk]
       · simp [A, C, h])
  ⟨GLSymplectic.ofSymplecticGroup (Fin n) F ⟨fromBlocks A (-C) C A, hsymp⟩,
    GLSymplectic.ofSymplecticGroup_mem (Fin n) F _⟩

private lemma singleCoordSwapSp_mem_maxCompactSp (F : Type*) [Field F] [ValuativeRel F] (n : ℕ)
    (j₀ : Fin n) : singleCoordSwapSp F n j₀ ∈ maxCompactSp F n := by
  rw [mem_maxCompactSp_iff]; intro x y
  simp only [singleCoordSwapSp, GLSymplectic.coe_ofSymplecticGroup]
  cases x <;> cases y <;>
    (rename_i r c; by_cases h : r = c
     · subst h; by_cases hk : r = j₀ <;> simp [diagonal, hk, zero_mem, one_mem, neg_mem_iff]
     · simp [diagonal, h, zero_mem])

private def embedSuccMat {F : Type*} [Ring F] {m : ℕ}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) F
  | Sum.inl r, Sum.inl c => Fin.cases (Fin.cases 1 (fun _ ↦ 0) c)
      (fun i ↦ Fin.cases 0 (fun j ↦ M (Sum.inl i) (Sum.inl j)) c) r
  | Sum.inl r, Sum.inr c =>
      Fin.cases 0 (fun i ↦ Fin.cases 0 (fun j ↦ M (Sum.inl i) (Sum.inr j)) c) r
  | Sum.inr r, Sum.inl c =>
      Fin.cases 0 (fun i ↦ Fin.cases 0 (fun j ↦ M (Sum.inr i) (Sum.inl j)) c) r
  | Sum.inr r, Sum.inr c => Fin.cases (Fin.cases 1 (fun _ ↦ 0) c)
      (fun i ↦ Fin.cases 0 (fun j ↦ M (Sum.inr i) (Sum.inr j)) c) r

private lemma embedSuccMat_mul {F : Type*} [Ring F] {m : ℕ}
    (M N : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) :
    embedSuccMat (M * N) = embedSuccMat M * embedSuccMat N := by
  ext x y; cases x <;> cases y <;>
    (rename_i r c; refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
      simp [embedSuccMat, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ])

private lemma embedSuccMat_mem_symplecticGroup {F : Type*} [CommRing F] {m : ℕ}
    {M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F} (hM : M ∈ Matrix.symplecticGroup (Fin m) F) :
    embedSuccMat M ∈ Matrix.symplecticGroup (Fin (m + 1)) F := by
  rw [SymplecticGroup.mem_iff] at hM ⊢; ext x y
  have hsub (a b : Fin m ⊕ Fin m) := congr_fun (congr_fun hM a) b
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, transpose_apply] at hsub ⊢
  cases x with
  | inl r =>
    cases y with
    | inl c =>
      refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
      · simp [embedSuccMat, Matrix.J]
      · simp [embedSuccMat, Matrix.J, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
      · simp [embedSuccMat, Matrix.J]
      · simpa [embedSuccMat, Matrix.J, Matrix.one_apply] using hsub (Sum.inl i) (Sum.inl j)
    | inr c =>
      refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
      · simp [embedSuccMat, Matrix.J, Matrix.one_apply]
      · simp [embedSuccMat, Matrix.J, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
      · simp [embedSuccMat, Matrix.J, Matrix.one_apply]
      · simpa [embedSuccMat, Matrix.J, Matrix.one_apply] using hsub (Sum.inl i) (Sum.inr j)
  | inr r =>
    cases y with
    | inl c =>
      refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
      · simp [embedSuccMat, Matrix.J, Matrix.one_apply]
      · simp [embedSuccMat, Matrix.J, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
      · simp [embedSuccMat, Matrix.J, Matrix.one_apply]
      · simpa [embedSuccMat, Matrix.J, Matrix.one_apply] using hsub (Sum.inr i) (Sum.inl j)
    | inr c =>
      refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c
      · simp [embedSuccMat, Matrix.J]
      · simp [embedSuccMat, Matrix.J, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
      · simp [embedSuccMat, Matrix.J]
      · simpa [embedSuccMat, Matrix.J, Matrix.one_apply] using hsub (Sum.inr i) (Sum.inr j)

private def embedSuccSp {F : Type*} [Field F] {m : ℕ}
    (g : GLSymplectic (Fin m) F) : GLSymplectic (Fin (m + 1)) F :=
  ⟨GLSymplectic.ofSymplecticGroup (Fin (m + 1)) F
    ⟨embedSuccMat g.1.val, embedSuccMat_mem_symplecticGroup
      ((GLSymplectic.mem_iff_mem_symplecticGroup (M := g.1)).mp g.2)⟩,
    GLSymplectic.ofSymplecticGroup_mem (Fin (m + 1)) F _⟩

private lemma coe_embedSuccSp {F : Type*} [Field F] {m : ℕ} (g : GLSymplectic (Fin m) F) :
    (embedSuccSp g).1.val = embedSuccMat g.1.val := by
  simp [embedSuccSp, GLSymplectic.coe_ofSymplecticGroup]

private lemma embedSuccSp_mem_siegelParabolic {F : Type*} [Field F] {m : ℕ}
    {p : GLSymplectic (Fin m) F} (hp : p ∈ siegelParabolic F m) :
    embedSuccSp p ∈ siegelParabolic F (m + 1) := by
  rw [mem_siegelParabolic_iff]; intro i j; rw [coe_embedSuccSp]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [embedSuccMat, (mem_siegelParabolic_iff.mp hp)]

private lemma embedSuccSp_mem_maxCompactSp {F : Type*} [Field F] [ValuativeRel F] {m : ℕ}
    {k : GLSymplectic (Fin m) F} (hk : k ∈ maxCompactSp F m) :
    embedSuccSp k ∈ maxCompactSp F (m + 1) := by
  rw [mem_maxCompactSp_iff]; intro x y; rw [coe_embedSuccSp]
  cases x <;> cases y <;>
    (rename_i r c; refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
      simp [embedSuccMat, zero_mem, one_mem, mem_maxCompactSp_iff.mp hk])

private lemma isUnit_permMatrix {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnit (σ.permMatrix R) :=
  ⟨⟨σ.permMatrix R, σ⁻¹.permMatrix R,
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩, rfl⟩

private lemma exists_normalized_row_inr_zero {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {m : ℕ}
    (g : GLSymplectic (Fin (m + 1)) F) :
    ∃ p ∈ siegelParabolic F (m + 1), ∃ k ∈ maxCompactSp F (m + 1),
      (∀ y, (p * g * k).1.val (Sum.inr 0) y ∈ 𝒪[F]) ∧
      ∀ y, (p * g * k).1.val (Sum.inr 0) y = if y = Sum.inr 0 then 1 else 0 := by
  classical
  let M := g.1.val
  have hrow_ne : ∃ y, M (Sum.inr 0) y ≠ 0 := by
    by_contra! h0
    have hmul := congr_fun (congr_fun (Units.mul_inv g.1) (Sum.inr 0)) (Sum.inr 0)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul; simp [M, h0] at hmul
  let S_ne := Finset.univ.filter fun y : Fin (m + 1) ⊕ Fin (m + 1) ↦ M (Sum.inr 0) y ≠ 0
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := Finset.exists_max_image S_ne
    (fun y ↦ normalizedAbsoluteValue F (M (Sum.inr 0) y))
    (let ⟨y, hy⟩ := hrow_ne; ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩)
  have hy₀_ne : M (Sum.inr 0) y₀ ≠ 0 := (Finset.mem_filter.mp hy₀_mem).2
  let c := M (Sum.inr 0) y₀
  let L₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := diagonal (Fin.cases c fun _ ↦ 1)
  have hL₀ : IsUnit L₀.det := by rw [det_diagonal, Fin.prod_univ_succ]; simp [hy₀_ne, c]
  let L : GL (Fin (m + 1)) F := Matrix.nonsingInvUnit L₀ hL₀
  let p₁ := siegelLevi L; let g₁ := p₁ * g
  have hg₁_row (y : Fin (m + 1) ⊕ Fin (m + 1)) :
      g₁.1.val (Sum.inr 0) y = c⁻¹ * M (Sum.inr 0) y := by
    change (p₁.1.val * M) (Sum.inr 0) y = c⁻¹ * M (Sum.inr 0) y
    have hinvL : (L⁻¹).val = diagonal (Fin.cases c⁻¹ fun _ ↦ 1) := by
      apply Matrix.inv_eq_right_inv
      change L₀ * diagonal (Fin.cases c⁻¹ fun _ ↦ 1) = 1
      rw [Matrix.diagonal_mul_diagonal]
      ext r c'; by_cases h : r = c'
      · subst h; refine Fin.cases ?_ (fun i ↦ ?_) r <;> simp [hy₀_ne, c]
      · simp [h]
    rw [coe_siegelLevi, hinvL, Matrix.mul_apply, Fintype.sum_sum_type]
    simp [diagonal]
  have hg₁_int (y : Fin (m + 1) ⊕ Fin (m + 1)) : g₁.1.val (Sum.inr 0) y ∈ 𝒪[F] := by
    rw [hg₁_row, mem_integer_iff_normalizedAbsoluteValue_le_one, map_mul, map_inv₀]
    by_cases hy : M (Sum.inr 0) y = 0
    · simp [hy]
    · have hle := hy₀_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
      rw [inv_mul_le_iff₀ ((normalizedAbsoluteValue F).pos hy₀_ne), mul_one]; exact hle
  have hg₁_y₀ : g₁.1.val (Sum.inr 0) y₀ = 1 := by rw [hg₁_row]; exact inv_mul_cancel₀ hy₀_ne
  obtain ⟨j₀, k_a, hk_a_mem, hk_a_int, hk_a_one⟩ :
      ∃ (j₀ : Fin (m + 1)) (k_a : GLSymplectic (Fin (m + 1)) F), k_a ∈ maxCompactSp F (m + 1) ∧
        (∀ y, (g₁ * k_a).1.val (Sum.inr 0) y ∈ 𝒪[F]) ∧
        (g₁ * k_a).1.val (Sum.inr 0) (Sum.inr j₀) = 1 := by
    cases y₀ with
    | inl j₀ =>
      let ka := (singleCoordSwapSp F (m + 1) j₀)⁻¹
      have hka_mem : ka ∈ maxCompactSp F (m + 1) :=
        (maxCompactSp F (m + 1)).inv_mem (singleCoordSwapSp_mem_maxCompactSp F (m + 1) j₀)
      refine ⟨j₀, ka, hka_mem, fun y ↦ ?_, ?_⟩
      · change (g₁.1.val * ka.1.val) (Sum.inr 0) y ∈ 𝒪[F]; rw [Matrix.mul_apply]
        exact Subring.sum_mem _ fun z _ ↦
          Subring.mul_mem _ (hg₁_int z) (mem_maxCompactSp_iff.mp hka_mem z y)
      · change (g₁.1.val * ka.1.val) (Sum.inr 0) (Sum.inr j₀) = 1
        rw [coe_inv_glSymplectic, Matrix.mul_apply, Fintype.sum_sum_type]
        simp [singleCoordSwapSp, GLSymplectic.coe_ofSymplecticGroup, diagonal, Function.swap,
          hg₁_y₀]
    | inr j₀ =>
      exact ⟨j₀, 1, (maxCompactSp F (m + 1)).one_mem, fun y ↦ by simpa using hg₁_int y,
        by simpa using hg₁_y₀⟩
  let g₂ := g₁ * k_a
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j₀
  let Pσ : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝒪[F] := σ.permMatrix 𝒪[F]
  have hPσ_det : IsUnit Pσ.det := (Matrix.isUnit_iff_isUnit_det Pσ).mp (isUnit_permMatrix σ)
  let kb := siegelLeviOfIntegerUnit (Matrix.nonsingInvUnit Pσ hPσ_det)
  have hkb_mem := (siegelLeviOfIntegerUnit_mem_parabolic_inf_compact
    (Matrix.nonsingInvUnit Pσ hPσ_det)).2
  have hkb_val : kb.1.val = fromBlocks (σ.permMatrix F) 0 0 (σ.permMatrix F) := by
    unfold kb siegelLeviOfIntegerUnit; rw [coe_siegelLevi]
    have hmap : Pσ.map (Subring.subtype 𝒪[F]) = σ.permMatrix F := PEquiv.map_toMatrix _ _
    have hinv : ((Matrix.nonsingInvUnit Pσ hPσ_det)⁻¹).val = σ⁻¹.permMatrix 𝒪[F] := by
      apply Matrix.inv_eq_right_inv
      change σ.permMatrix 𝒪[F] * σ⁻¹.permMatrix 𝒪[F] = 1
      rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    have h1 : (Units.map (RingHom.mapMatrix (Subring.subtype 𝒪[F])).toMonoidHom
        (Matrix.nonsingInvUnit Pσ hPσ_det)).val = σ.permMatrix F := hmap
    have h2 : ((Units.map (RingHom.mapMatrix (Subring.subtype 𝒪[F])).toMonoidHom
        (Matrix.nonsingInvUnit Pσ hPσ_det))⁻¹).valᵀ = σ.permMatrix F := by
      change (((Matrix.nonsingInvUnit Pσ hPσ_det)⁻¹).val.map (Subring.subtype 𝒪[F]))ᵀ = _
      rw [hinv, PEquiv.map_toMatrix, Matrix.transpose_permMatrix, inv_inv]
    rw [h1, h2]
  let g₃ := g₂ * kb
  have hg₃_int (y : Fin (m + 1) ⊕ Fin (m + 1)) : g₃.1.val (Sum.inr 0) y ∈ 𝒪[F] := by
    change (g₂.1.val * kb.1.val) (Sum.inr 0) y ∈ 𝒪[F]; rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun z _ ↦
      Subring.mul_mem _ (hk_a_int z) (mem_maxCompactSp_iff.mp hkb_mem z y)
  have hg₃_one : g₃.1.val (Sum.inr 0) (Sum.inr 0) = 1 := by
    change (g₂.1.val * kb.1.val) (Sum.inr 0) (Sum.inr 0) = 1
    rw [hkb_val, Matrix.mul_apply, Fintype.sum_sum_type]
    have hrow : ∑ j : Fin (m + 1), g₂.1.val (Sum.inr 0) (Sum.inr j) * σ.permMatrix F j 0 =
        g₂.1.val (Sum.inr 0) (Sum.inr (σ.symm 0)) := by
      simpa [vecMul, dotProduct] using congr_fun (Matrix.vecMul_permMatrix (R := F) (σ := σ)
        (v := fun j ↦ g₂.1.val (Sum.inr 0) (Sum.inr j))) 0
    simp only [fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, hrow, σ, Equiv.symm_swap, Equiv.swap_apply_left]
    exact hk_a_one
  let U₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝒪[F] := Matrix.of fun r c ↦
    if r = c then 1 else if c = 0 then ⟨g₃.1.val (Sum.inr 0) (Sum.inr r), hg₃_int _⟩ else 0
  let U₀' : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝒪[F] := Matrix.of fun r c ↦
    if r = c then 1 else if c = 0 then -⟨g₃.1.val (Sum.inr 0) (Sum.inr r), hg₃_int _⟩ else 0
  have hU₀_inv : U₀ * U₀' = 1 := by
    ext r c; rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
      simp [U₀, U₀', Fin.sum_univ_succ, Matrix.one_apply, Fin.succ_ne_zero,
        (Fin.succ_ne_zero _).symm]
  let uU := Matrix.nonsingInvUnit U₀
    ((Matrix.isUnit_iff_isUnit_det U₀).mp (IsUnit.of_mul_eq_one U₀' hU₀_inv))
  let kc := siegelLeviOfIntegerUnit uU
  have hkc_mem := (siegelLeviOfIntegerUnit_mem_parabolic_inf_compact uU).2
  have hkc_invT : ((Units.map (RingHom.mapMatrix (Subring.subtype 𝒪[F])).toMonoidHom uU)⁻¹).valᵀ =
      (U₀'.map (Subring.subtype 𝒪[F]))ᵀ := by
    have hinv : (uU⁻¹).val = U₀' := Matrix.inv_eq_right_inv hU₀_inv
    change ((uU⁻¹).val.map (Subring.subtype 𝒪[F]))ᵀ = _; rw [hinv]
  let g₄ := g₃ * kc
  have hg₄_int (y : Fin (m + 1) ⊕ Fin (m + 1)) : g₄.1.val (Sum.inr 0) y ∈ 𝒪[F] := by
    change (g₃.1.val * kc.1.val) (Sum.inr 0) y ∈ 𝒪[F]; rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun z _ ↦
      Subring.mul_mem _ (hg₃_int z) (mem_maxCompactSp_iff.mp hkc_mem z y)
  have hg₄_inr (j : Fin (m + 1)) : g₄.1.val (Sum.inr 0) (Sum.inr j) = if j = 0 then 1 else 0 := by
    change (g₃.1.val * kc.1.val) (Sum.inr 0) (Sum.inr j) = _
    unfold kc siegelLeviOfIntegerUnit
    rw [coe_siegelLevi, hkc_invT, Matrix.mul_apply, Fintype.sum_sum_type]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [U₀', Fin.sum_univ_succ, hg₃_one, (Fin.succ_ne_zero _).symm]
    · simp [U₀', Fin.sum_univ_succ, hg₃_one, Fin.succ_ne_zero, apply_ite ((↑) : 𝒪[F] → F)]
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun r c ↦
    if r = 0 then -g₄.1.val (Sum.inr 0) (Sum.inl c)
    else if c = 0 then -g₄.1.val (Sum.inr 0) (Sum.inl r) else 0
  have hS : S.IsSymm := by
    ext r c
    refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
      simp [S]
  let kd := siegelUnipLower S hS
  have hkd_mem : kd ∈ maxCompactSp F (m + 1) := by
    rw [mem_maxCompactSp_iff]; intro x y; rw [coe_siegelUnipLower]
    cases x with
    | inl r =>
      cases y with
      | inl c => by_cases h : r = c <;> simp [h, zero_mem, one_mem]
      | inr c => simp [zero_mem]
    | inr r =>
      cases y with
      | inl c =>
        simp only [fromBlocks_apply₂₁]
        refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
          simp [S, neg_mem_iff, hg₄_int, zero_mem]
      | inr c => by_cases h : r = c <;> simp [h, zero_mem, one_mem]
  let k_all := k_a * kb * kc * kd
  have hk_all_mem := (maxCompactSp F (m + 1)).mul_mem ((maxCompactSp F (m + 1)).mul_mem
    ((maxCompactSp F (m + 1)).mul_mem hk_a_mem hkb_mem) hkc_mem) hkd_mem
  have hprod : p₁ * g * k_all = g₄ * kd := by simp [k_all, g₄, g₃, g₂, g₁, p₁, mul_assoc]
  refine ⟨p₁, siegelLevi_mem_siegelParabolic L, k_all, hk_all_mem, ?_, ?_⟩
  · intro y; rw [hprod]; change (g₄.1.val * kd.1.val) (Sum.inr 0) y ∈ 𝒪[F]; rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun z _ ↦
      Subring.mul_mem _ (hg₄_int z) (mem_maxCompactSp_iff.mp hkd_mem z y)
  · intro y; rw [hprod]; change (g₄.1.val * (siegelUnipLower S hS).1.val) (Sum.inr 0) y = _
    rw [coe_siegelUnipLower, Matrix.mul_apply, Fintype.sum_sum_type]
    cases y with
    | inl j => simp [Fin.sum_univ_succ, Fin.succ_ne_zero, Matrix.one_apply, hg₄_inr, S]
    | inr j => simp [Matrix.one_apply, hg₄_inr]

/-- **Iwasawa decomposition** $G = P K$ for $\mathrm{Sp}_n(F)$ over a non-archimedean local
field. -/
theorem iwasawa_decomp {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (g : GLSymplectic (Fin n) F) :
    ∃ p ∈ siegelParabolic F n, ∃ k ∈ maxCompactSp F n, g = p * k := by
  induction n with
  | zero =>
    refine ⟨1, (siegelParabolic F 0).one_mem, 1, (maxCompactSp F 0).one_mem, ?_⟩
    ext x; exact Fin.elim0 (Sum.elim id id x)
  | succ m ih =>
    obtain ⟨p₁, hp₁, k₁, hk₁, _, hrow_inr⟩ := exists_normalized_row_inr_zero g
    let g₂ := p₁ * g * k₁
    have hrow₂ (y : Fin (m + 1) ⊕ Fin (m + 1)) :
        g₂.1.val (Sum.inr 0) y = if y = Sum.inr 0 then 1 else 0 := hrow_inr y
    have hsymp₂ : g₂.1.val * Matrix.J (Fin (m + 1)) F * g₂.1.valᵀ = Matrix.J (Fin (m + 1)) F :=
      (GLSymplectic.mem_iff (M := g₂.1)).mp g₂.2
    have hcol₂_inl (x : Fin (m + 1) ⊕ Fin (m + 1)) :
        g₂.1.val x (Sum.inl 0) = if x = Sum.inl 0 then 1 else 0 := by
      have hJ := congr_fun (congr_fun hsymp₂ (Sum.inr 0)) x
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at hJ
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, hrow₂, Matrix.J,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply] at hJ
      cases x <;> simpa [Matrix.one_apply, eq_comm] using hJ
    let A_u : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun r c ↦
      if r = 0 then (if c = 0 then 1 else g₂.1.val (Sum.inr c) (Sum.inr 0))
      else if r = c then 1 else 0
    let A_u' : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun r c ↦
      if r = 0 then (if c = 0 then 1 else -g₂.1.val (Sum.inr c) (Sum.inr 0))
      else if r = c then 1 else 0
    have hAu_inv : A_u * A_u' = 1 := by
      ext r c; rw [Matrix.mul_apply]
      refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
        simp [A_u, A_u', Fin.sum_univ_succ, Matrix.one_apply, Fin.succ_ne_zero,
          (Fin.succ_ne_zero _).symm]
    let uAu := Matrix.nonsingInvUnit A_u
      ((Matrix.isUnit_iff_isUnit_det A_u).mp (IsUnit.of_mul_eq_one A_u' hAu_inv))
    let p_A := siegelLevi uAu
    have hpA_invT : (uAu⁻¹).valᵀ = A_u'ᵀ :=
      congrArg Matrix.transpose (Matrix.inv_eq_right_inv hAu_inv)
    let g₂' := p_A * g₂
    have hg₂'_inr (y : Fin (m + 1) ⊕ Fin (m + 1)) :
        g₂'.1.val (Sum.inr 0) y = if y = Sum.inr 0 then 1 else 0 := by
      change (p_A.1.val * g₂.1.val) (Sum.inr 0) y = _
      rw [coe_siegelLevi, hpA_invT, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [A_u', Fin.sum_univ_succ, hrow₂]
    have hg₂'_col_inl (x : Fin (m + 1) ⊕ Fin (m + 1)) :
        g₂'.1.val x (Sum.inl 0) = if x = Sum.inl 0 then 1 else 0 := by
      change (p_A.1.val * g₂.1.val) x (Sum.inl 0) = _
      rw [coe_siegelLevi, show uAu.val = A_u from rfl, hpA_invT, Matrix.mul_apply,
        Fintype.sum_sum_type]
      cases x with
      | inl r =>
        refine Fin.cases ?_ (fun i ↦ ?_) r <;>
          simp [A_u, hcol₂_inl, Fin.succ_ne_zero]
      | inr r => simp [hcol₂_inl]
    have hg₂'_inr_col0 (r : Fin (m + 1)) :
        g₂'.1.val (Sum.inr r) (Sum.inr 0) = if r = 0 then 1 else 0 := by
      refine Fin.cases ?_ (fun i ↦ ?_) r
      · simpa using hg₂'_inr (Sum.inr 0)
      · change (p_A.1.val * g₂.1.val) (Sum.inr i.succ) (Sum.inr 0) = _
        rw [coe_siegelLevi, hpA_invT, Matrix.mul_apply, Fintype.sum_sum_type]
        simp [A_u', Fin.sum_univ_succ, hrow₂, Fin.succ_ne_zero]
    let S_u : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun r c ↦
      if r = 0 then -g₂'.1.val (Sum.inl c) (Sum.inr 0)
      else if c = 0 then -g₂'.1.val (Sum.inl r) (Sum.inr 0) else 0
    have hSu : S_u.IsSymm := by
      ext r c
      refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
        simp [S_u]
    let p_B := siegelUnipUpper S_u hSu
    let g₃ := p_B * g₂'
    have hrow₃_inr (y : Fin (m + 1) ⊕ Fin (m + 1)) :
        g₃.1.val (Sum.inr 0) y = if y = Sum.inr 0 then 1 else 0 := by
      change (p_B.1.val * g₂'.1.val) (Sum.inr 0) y = _
      rw [coe_siegelUnipUpper, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.one_apply, hg₂'_inr]
    have hcol₃_inl (x : Fin (m + 1) ⊕ Fin (m + 1)) :
        g₃.1.val x (Sum.inl 0) = if x = Sum.inl 0 then 1 else 0 := by
      change (p_B.1.val * g₂'.1.val) x (Sum.inl 0) = _
      rw [coe_siegelUnipUpper, Matrix.mul_apply, Fintype.sum_sum_type]
      cases x with
      | inl r => simp [Matrix.one_apply, hg₂'_col_inl, eq_comm]
      | inr r => simp [Matrix.one_apply, hg₂'_col_inl]
    have hcol₃_inr (x : Fin (m + 1) ⊕ Fin (m + 1)) :
        g₃.1.val x (Sum.inr 0) = if x = Sum.inr 0 then 1 else 0 := by
      change (p_B.1.val * g₂'.1.val) x (Sum.inr 0) = _
      rw [coe_siegelUnipUpper, Matrix.mul_apply, Fintype.sum_sum_type]
      cases x with
      | inl r =>
        simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.one_apply]
        refine Fin.cases ?_ (fun i ↦ ?_) r <;>
          simp [S_u, hg₂'_inr_col0, Fin.succ_ne_zero]
      | inr r => simp [Matrix.one_apply, hg₂'_inr_col0]
    have hsymp₃ : g₃.1.val * Matrix.J (Fin (m + 1)) F * g₃.1.valᵀ = Matrix.J (Fin (m + 1)) F :=
      (GLSymplectic.mem_iff (M := g₃.1)).mp g₃.2
    have hsymp₃' : g₃.1.valᵀ * Matrix.J (Fin (m + 1)) F * g₃.1.val = Matrix.J (Fin (m + 1)) F :=
      (GLSymplectic.mem_iff' (M := g₃.1)).mp g₃.2
    have hrow₃_inl (y : Fin (m + 1) ⊕ Fin (m + 1)) :
        g₃.1.val (Sum.inl 0) y = if y = Sum.inl 0 then 1 else 0 := by
      have hJ := congr_fun (congr_fun hsymp₃' (Sum.inr 0)) y
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at hJ
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, hcol₃_inr, Matrix.J,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply] at hJ
      cases y <;> simpa [Matrix.one_apply, eq_comm] using hJ
    let M_sub : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := Matrix.of fun x y ↦
      match x, y with
      | Sum.inl i, Sum.inl j => g₃.1.val (Sum.inl i.succ) (Sum.inl j.succ)
      | Sum.inl i, Sum.inr j => g₃.1.val (Sum.inl i.succ) (Sum.inr j.succ)
      | Sum.inr i, Sum.inl j => g₃.1.val (Sum.inr i.succ) (Sum.inl j.succ)
      | Sum.inr i, Sum.inr j => g₃.1.val (Sum.inr i.succ) (Sum.inr j.succ)
    have hM_sub_symp : M_sub ∈ Matrix.symplecticGroup (Fin m) F := by
      rw [SymplecticGroup.mem_iff]; ext a b
      cases a with
      | inl i => cases b with
        | inl j =>
          simpa [M_sub, Matrix.J, Matrix.mul_apply, transpose_apply, Matrix.one_apply,
            Fintype.sum_sum_type, Fin.sum_univ_succ, hcol₃_inl, hcol₃_inr] using
            congr_fun (congr_fun hsymp₃ (Sum.inl i.succ)) (Sum.inl j.succ)
        | inr j =>
          simpa [M_sub, Matrix.J, Matrix.mul_apply, transpose_apply, Matrix.one_apply,
            Fintype.sum_sum_type, Fin.sum_univ_succ, hcol₃_inl, hcol₃_inr] using
            congr_fun (congr_fun hsymp₃ (Sum.inl i.succ)) (Sum.inr j.succ)
      | inr i => cases b with
        | inl j =>
          simpa [M_sub, Matrix.J, Matrix.mul_apply, transpose_apply, Matrix.one_apply,
            Fintype.sum_sum_type, Fin.sum_univ_succ, hcol₃_inl, hcol₃_inr] using
            congr_fun (congr_fun hsymp₃ (Sum.inr i.succ)) (Sum.inl j.succ)
        | inr j =>
          simpa [M_sub, Matrix.J, Matrix.mul_apply, transpose_apply, Matrix.one_apply,
            Fintype.sum_sum_type, Fin.sum_univ_succ, hcol₃_inl, hcol₃_inr] using
            congr_fun (congr_fun hsymp₃ (Sum.inr i.succ)) (Sum.inr j.succ)
    let g_sub : GLSymplectic (Fin m) F :=
      ⟨GLSymplectic.ofSymplecticGroup (Fin m) F ⟨M_sub, hM_sub_symp⟩,
        GLSymplectic.ofSymplecticGroup_mem (Fin m) F _⟩
    obtain ⟨p_sub, hp_sub, k_sub, hk_sub, hg_sub⟩ := ih g_sub
    have h_embed_eq : embedSuccSp g_sub = g₃ := by
      ext x y
      rw [coe_embedSuccSp,
        show g_sub.1.val = M_sub from GLSymplectic.coe_ofSymplecticGroup (Fin m) F _]
      cases x <;> cases y <;>
        (rename_i r c; refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.cases ?_ (fun j ↦ ?_) c <;>
          simp [embedSuccMat, M_sub, hrow₃_inl, hcol₃_inl, hrow₃_inr, hcol₃_inr])
    have h_embed_mul : embedSuccSp g_sub = embedSuccSp p_sub * embedSuccSp k_sub := by
      ext x y
      simp only [hg_sub, Subgroup.coe_mul, Units.val_mul, coe_embedSuccSp, embedSuccMat_mul]
    let p_left := p₁⁻¹ * p_A⁻¹ * p_B⁻¹
    have hp_left_mem : p_left ∈ siegelParabolic F (m + 1) :=
      (siegelParabolic F (m + 1)).mul_mem ((siegelParabolic F (m + 1)).mul_mem
        ((siegelParabolic F (m + 1)).inv_mem hp₁)
        ((siegelParabolic F (m + 1)).inv_mem (siegelLevi_mem_siegelParabolic _)))
        ((siegelParabolic F (m + 1)).inv_mem (siegelUnipUpper_mem_siegelParabolic S_u hSu))
    refine ⟨p_left * embedSuccSp p_sub,
      (siegelParabolic F (m + 1)).mul_mem hp_left_mem (embedSuccSp_mem_siegelParabolic hp_sub),
      embedSuccSp k_sub * k₁⁻¹,
      (maxCompactSp F (m + 1)).mul_mem (embedSuccSp_mem_maxCompactSp hk_sub)
        ((maxCompactSp F (m + 1)).inv_mem hk₁), ?_⟩
    have hg_eq : g = p_left * g₃ * k₁⁻¹ := by simp [p_left, g₃, g₂', g₂, mul_assoc]
    rw [hg_eq, ← h_embed_eq, h_embed_mul]; simp [mul_assoc]

end Papers.arxiv_2302_04429
