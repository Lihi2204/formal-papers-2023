module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v1, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05156.Defs
public import Papers.arxiv_2302_05156.PencilGenericity

/-!
# Relative Genericity of Port-Hamiltonian and Unconstrained Block Matrices

Proposition 3.11 (`lem:main_result_1`, parts (a)–(j)) of `arXiv:2302.05156v1` (Ilchmann,
Kirchhoff, and Schaller, *Port-Hamiltonian descriptor systems are relative generically controllable
and stabilizable*), establishing relative genericity of full-rank block matrices and pencils in
`sigmaH`, `sigmaSDH`, and `sigmaDH`, together with the counterexample to the literal bound in
`S_{(g)}` and the unconstrained `DAETuple` rank-genericity counterparts.

## Main declarations

* `Papers.arxiv_2302_05156.prop311SetA` .. `prop311SetJ`, `prop311SetGLiteral`: subsets `S_{(a)}`
  through `S_{(j)}` of Proposition 3.11 (`lem:main_result_1`).
* `Papers.arxiv_2302_05156.isRelGenericVS_sigmaDH_in_sigmaSDH`,
  `isRelGenericVS_iff_sigmaSDH_sigmaDH`, `isRelGenericVS_sigmaH_of_symmConservativeRef`,
  `isRelGenericVS_sigmaSDH_of_symmDissipativeRef`: reference-set transfer and reduction lemmas.
* `Papers.arxiv_2302_05156.isRelGenericVS_prop311SetA` .. `isRelGenericVS_prop311SetH_sigmaDH`,
  `isRelGenericVS_prop311SetI_iff`, `isRelGenericVS_prop311SetJ_sigmaSDH_iff`,
  `isRelGenericVS_prop311SetJ_sigmaDH_iff`: Proposition 3.11 parts (a)–(j).
* `Papers.arxiv_2302_05156.prop311SetG_literal_empty`,
  `not_isRelGenericVS_prop311SetG_literal`: counterexample to the literal `min ℓ (2 n + m)` bound.
* `Papers.arxiv_2302_05156.isGenericVS_dae_rank_eb`, `isGenericVS_dae_rank_eab`,
  `isGenericVS_dae_rank_ratFunc`, `isGenericVS_dae_rank_kernel`,
  `isGenericVS_dae_pencil_iff`: unconstrained `DAETuple` rank-genericity theorems.

## Formalization Notes

* In Proposition 3.11(g) (`lem:main_result_1` (g) of `arXiv:2302.05156v1`), the display writes
  `min {ℓ, 2 n + m}` for the `ℓ × (n + m)` pencil `[x E - (J - R) Q, B]`. Whenever `0 < n` and
  `n + m < ℓ` (e.g. `(ℓ, n, m) = (3, 1, 1)`), every `ℓ × (n + m)` matrix has rank `≤ n + m <
  min ℓ (2 n + m)`, so `prop311SetGLiteral` is empty (`prop311SetG_literal_empty`) and not relative
  generic (`not_isRelGenericVS_prop311SetG_literal`). `prop311SetG` uses the sharp bound
  `min ℓ (n + m)` over `RatFunc 𝕜` matching `S_{(c)}`.
-/

public section
namespace Papers.arxiv_2302_05156
open Matrix Set Topology
open scoped ComplexOrder

/-! ### Named Block-Matrix and Pencil Subsets `S_{(a)}`–`S_{(j)}` (`lem:main_result_1`) -/

/-- Subset `S_{(a)} = {(E, J, Q, B) | rk [E, B] = min ℓ (n + m)}` (`lem:main_result_1` (a)). -/
def prop311SetA (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (ConservativePHTuple 𝕜 ℓ n m) :=
  { S | (blockCols2 S.1 S.2.2.2).rank = min ℓ (n + m) }
theorem prop311SetA_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    prop311SetA 𝕜 ℓ n m = { S | (blockCols2 S.1 S.2.2.2).rank = min ℓ (n + m) } := by rfl
@[simp] lemma mem_prop311SetA_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : ConservativePHTuple 𝕜 ℓ n m} :
    S ∈ prop311SetA 𝕜 ℓ n m ↔ (blockCols2 S.1 S.2.2.2).rank = min ℓ (n + m) := by rfl

/-- Subset `S_{(b)} = {(E, J, Q, B) | rk [E, J Q, B] = min ℓ (2 n + m)}` (`lem:main_result_1`). -/
def prop311SetB (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (ConservativePHTuple 𝕜 ℓ n m) :=
  { S | (blockCols3 S.1 (S.2.1 * S.2.2.1) S.2.2.2).rank = min ℓ (2 * n + m) }
theorem prop311SetB_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : prop311SetB 𝕜 ℓ n m =
    { S | (blockCols3 S.1 (S.2.1 * S.2.2.1) S.2.2.2).rank = min ℓ (2 * n + m) } := by rfl
@[simp] lemma mem_prop311SetB_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : ConservativePHTuple 𝕜 ℓ n m} : S ∈ prop311SetB 𝕜 ℓ n m ↔
      (blockCols3 S.1 (S.2.1 * S.2.2.1) S.2.2.2).rank = min ℓ (2 * n + m) := by rfl

/-- Subset `S_{(c)}` (`rk_{𝕜(x)} [x E - J Q, B] = min ℓ (n + m)`, `lem:main_result_1` (c)). -/
def prop311SetC (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (ConservativePHTuple 𝕜 ℓ n m) :=
  { S | (daePencilRatFunc S.1 (S.2.1 * S.2.2.1) S.2.2.2).rank = min ℓ (n + m) }
theorem prop311SetC_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : prop311SetC 𝕜 ℓ n m =
    { S | (daePencilRatFunc S.1 (S.2.1 * S.2.2.1) S.2.2.2).rank = min ℓ (n + m) } := by rfl
@[simp] lemma mem_prop311SetC_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : ConservativePHTuple 𝕜 ℓ n m} : S ∈ prop311SetC 𝕜 ℓ n m ↔
      (daePencilRatFunc S.1 (S.2.1 * S.2.2.1) S.2.2.2).rank = min ℓ (n + m) := by rfl

/-- Subset `S_{(d)}` (`rk [E, J Q Z, B] = min ℓ (n + m)` on kernel bases, `lem:main_result_1`). -/
def prop311SetD (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (ConservativePHTuple 𝕜 ℓ n m) :=
  { S | ∀ Z : Matrix (Fin n) (Fin (n - S.1.rank)) 𝕜, IsKernelBasisMatrix S.1 Z →
      (blockCols3 S.1 (S.2.1 * S.2.2.1 * Z) S.2.2.2).rank = min ℓ (n + m) }
theorem prop311SetD_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : prop311SetD 𝕜 ℓ n m =
    { S | ∀ Z : Matrix (Fin n) (Fin (n - S.1.rank)) 𝕜, IsKernelBasisMatrix S.1 Z →
        (blockCols3 S.1 (S.2.1 * S.2.2.1 * Z) S.2.2.2).rank = min ℓ (n + m) } := by rfl
@[simp] lemma mem_prop311SetD_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : ConservativePHTuple 𝕜 ℓ n m} : S ∈ prop311SetD 𝕜 ℓ n m ↔
      ∀ Z : Matrix (Fin n) (Fin (n - S.1.rank)) 𝕜, IsKernelBasisMatrix S.1 Z →
        (blockCols3 S.1 (S.2.1 * S.2.2.1 * Z) S.2.2.2).rank = min ℓ (n + m) := by rfl

/-- Subset `S_{(e)} = {(E, J, R, Q, B) | rk [E, B] = min ℓ (n + m)}` (`lem:main_result_1` (e)). -/
def prop311SetE (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S | (blockCols2 S.1 S.2.2.2.2).rank = min ℓ (n + m) }
theorem prop311SetE_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    prop311SetE 𝕜 ℓ n m = { S | (blockCols2 S.1 S.2.2.2.2).rank = min ℓ (n + m) } := by rfl
@[simp] lemma mem_prop311SetE_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : DissipativePHTuple 𝕜 ℓ n m} :
    S ∈ prop311SetE 𝕜 ℓ n m ↔ (blockCols2 S.1 S.2.2.2.2).rank = min ℓ (n + m) := by rfl

/-- Subset `S_{(f)}` (`rk [E, (J - R) Q, B] = min ℓ (2 n + m)`, `lem:main_result_1` (f)). -/
def prop311SetF (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S | (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank = min ℓ (2 * n + m) }
theorem prop311SetF_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : prop311SetF 𝕜 ℓ n m =
    { S | (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank = min ℓ (2 * n + m) } :=
  by rfl
@[simp] lemma mem_prop311SetF_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : DissipativePHTuple 𝕜 ℓ n m} : S ∈ prop311SetF 𝕜 ℓ n m ↔
      (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank = min ℓ (2 * n + m) := by rfl

/-- Repaired subset `S_{(g)}` (`rk_{𝕜(x)} [x E - (J - R) Q, B] = min ℓ (n + m)`). -/
def prop311SetG (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S | (daePencilRatFunc S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank = min ℓ (n + m) }
theorem prop311SetG_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : prop311SetG 𝕜 ℓ n m =
    { S | (daePencilRatFunc S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank = min ℓ (n + m) } :=
  by rfl
@[simp] lemma mem_prop311SetG_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : DissipativePHTuple 𝕜 ℓ n m} : S ∈ prop311SetG 𝕜 ℓ n m ↔
      (daePencilRatFunc S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank =
        min ℓ (n + m) := Iff.rfl

/-- Literal display set `S_{(g)}^{literal}` from `lem:main_result_1` (g) with `min ℓ (2 n + m)`. -/
def prop311SetGLiteral (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S | (daePencilRatFunc S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank = min ℓ (2 * n + m) }
theorem prop311SetGLiteral_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : prop311SetGLiteral 𝕜 ℓ n m =
    { S | (daePencilRatFunc S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank =
        min ℓ (2 * n + m) } := by rfl
@[simp] lemma mem_prop311SetGLiteral_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : DissipativePHTuple 𝕜 ℓ n m} : S ∈ prop311SetGLiteral 𝕜 ℓ n m ↔
      (daePencilRatFunc S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2).rank =
        min ℓ (2 * n + m) := by rfl

/-- Subset `S_{(h)}` (`rk [E, (J - R) Q Z, B] = min ℓ (n + m)` on kernel bases). -/
def prop311SetH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S | ∀ Z : Matrix (Fin n) (Fin (n - S.1.rank)) 𝕜, IsKernelBasisMatrix S.1 Z →
      (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1 * Z) S.2.2.2.2).rank = min ℓ (n + m) }
theorem prop311SetH_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : prop311SetH 𝕜 ℓ n m =
    { S | ∀ Z : Matrix (Fin n) (Fin (n - S.1.rank)) 𝕜, IsKernelBasisMatrix S.1 Z →
        (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1 * Z) S.2.2.2.2).rank = min ℓ (n + m) } := by
  rfl
@[simp] lemma mem_prop311SetH_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : DissipativePHTuple 𝕜 ℓ n m} : S ∈ prop311SetH 𝕜 ℓ n m ↔
      ∀ Z : Matrix (Fin n) (Fin (n - S.1.rank)) 𝕜, IsKernelBasisMatrix S.1 Z →
        (blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1 * Z) S.2.2.2.2).rank =
          min ℓ (n + m) := Iff.rfl

/-- Subset `S_{(i)}` (`∀ z ∈ ℂ, rk_ℂ [z E - J Q, B] = min ℓ (n + m)`, `lem:main_result_1` (i)). -/
def prop311SetI (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (ConservativePHTuple 𝕜 ℓ n m) :=
  { S | ∀ z : ℂ, (daePencilComplex S.1 (S.2.1 * S.2.2.1) S.2.2.2 z).rank = min ℓ (n + m) }
theorem prop311SetI_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : prop311SetI 𝕜 ℓ n m =
    { S | ∀ z : ℂ, (daePencilComplex S.1 (S.2.1 * S.2.2.1) S.2.2.2 z).rank = min ℓ (n + m) } := by
  rfl
@[simp] lemma mem_prop311SetI_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : ConservativePHTuple 𝕜 ℓ n m} : S ∈ prop311SetI 𝕜 ℓ n m ↔
      ∀ z : ℂ, (daePencilComplex S.1 (S.2.1 * S.2.2.1) S.2.2.2 z).rank = min ℓ (n + m) := by rfl

/-- Subset `S_{(j)}` (`∀ z ∈ ℂ, rk_ℂ [z E - (J - R) Q, B] = min ℓ (n + m)`). -/
def prop311SetJ (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S | ∀ z : ℂ,
      (daePencilComplex S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 z).rank = min ℓ (n + m) }
theorem prop311SetJ_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : prop311SetJ 𝕜 ℓ n m =
    { S | ∀ z : ℂ, (daePencilComplex S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 z).rank =
        min ℓ (n + m) } := by rfl
@[simp] lemma mem_prop311SetJ_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : DissipativePHTuple 𝕜 ℓ n m} : S ∈ prop311SetJ 𝕜 ℓ n m ↔ ∀ z : ℂ,
      (daePencilComplex S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2 z).rank = min ℓ (n + m) := by
  rfl

/-! ### Reference-Set Non-Emptiness, Reductions, and Fiberwise Convex-Slice Engine -/

/-- The conservative reference set `sigmaH 𝕜 ℓ n m` is non-empty (`0 ∈ sigmaH`). -/
theorem sigmaH_nonempty (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : (sigmaH 𝕜 ℓ n m).Nonempty :=
  ⟨(0, 0, 0, 0), by simp [Matrix.PosSemidef.zero]⟩

/-- The semi-dissipative reference set `sigmaSDH 𝕜 ℓ n m` is non-empty (`0 ∈ sigmaSDH`). -/
theorem sigmaSDH_nonempty (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : (sigmaSDH 𝕜 ℓ n m).Nonempty :=
  ⟨(0, 0, 0, 0, 0), by simp [Matrix.PosSemidef.zero]⟩

/-- The dissipative reference set `sigmaDH 𝕜 ℓ n m` is non-empty (`(0, 0, 1, 0, 0) ∈ sigmaDH`). -/
theorem sigmaDH_nonempty (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : (sigmaDH 𝕜 ℓ n m).Nonempty :=
  ⟨(0, 0, 1, 0, 0), by simp [Matrix.PosDef.one, Matrix.PosSemidef.zero]⟩

/-- Every strictly dissipative port-Hamiltonian tuple is semi-dissipative. -/
theorem sigmaDH_subset_sigmaSDH {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ} :
    sigmaDH 𝕜 ℓ n m ⊆ sigmaSDH 𝕜 ℓ n m := by
  rintro ⟨E, J, R, Q, B⟩ h; rw [mem_sigmaDH_iff] at h
  exact mem_sigmaSDH_iff.mpr ⟨h.1, h.2.1.posSemidef, h.2.2⟩

private lemma isRelGenericVS_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (V : Set E) : IsRelGenericVS V V := by
  let φ := (Module.finBasis ℝ E).equivFun
  rw [isRelGenericVS_iff_of_linearEquiv φ, isRelGeneric_iff]
  exact ⟨∅, IsAlgebraicSet.empty, by simp, by rw [compl_empty, univ_inter]; exact subset_closure⟩

private def dissipativeSplitEquiv (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    DissipativePHTuple 𝕜 ℓ n m ≃ₗ[ℝ] Matrix (Fin ℓ) (Fin ℓ) 𝕜 × ConservativePHTuple 𝕜 ℓ n m where
  toFun S := (S.2.2.1, (S.1, S.2.1, S.2.2.2.1, S.2.2.2.2))
  invFun P := (P.2.1, P.2.2.1, P.1, P.2.2.2.1, P.2.2.2.2)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma image_dissipativeSplitEquiv_sigmaSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    dissipativeSplitEquiv 𝕜 ℓ n m '' sigmaSDH 𝕜 ℓ n m =
      { R | R.PosSemidef } ×ˢ sigmaH 𝕜 ℓ n m := by
  ext ⟨R, E, J, Q, B⟩; constructor
  · rintro ⟨⟨_, _, _, _, _⟩, h, heq⟩; cases heq; rw [mem_sigmaSDH_iff] at h
    exact ⟨h.2.1, mem_sigmaH_iff.mpr ⟨h.1, h.2.2⟩⟩
  · rintro ⟨hR, hH⟩; rw [mem_sigmaH_iff] at hH
    exact ⟨(E, J, R, Q, B), mem_sigmaSDH_iff.mpr ⟨hH.1, hR, hH.2⟩, rfl⟩

/-- `sigmaDH 𝕜 ℓ n m` is relative generic in `sigmaSDH 𝕜 ℓ n m` (`lem:definite_is_generic` and
`prop:properties_rel_gen` (d)). -/
theorem isRelGenericVS_sigmaDH_in_sigmaSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (sigmaDH 𝕜 ℓ n m) (sigmaSDH 𝕜 ℓ n m) := by
  let L := dissipativeSplitEquiv 𝕜 ℓ n m
  have himgD : L '' sigmaDH 𝕜 ℓ n m = { R | R.PosDef } ×ˢ sigmaH 𝕜 ℓ n m := by
    ext ⟨R, E, J, Q, B⟩; constructor
    · rintro ⟨⟨_, _, _, _, _⟩, h, heq⟩; cases heq; rw [mem_sigmaDH_iff] at h
      exact ⟨h.2.1, mem_sigmaH_iff.mpr ⟨h.1, h.2.2⟩⟩
    · rintro ⟨hR, hH⟩; rw [mem_sigmaH_iff] at hH
      exact ⟨(E, J, R, Q, B), mem_sigmaDH_iff.mpr ⟨hH.1, hR, hH.2⟩, rfl⟩
  rw [← isRelGenericVS_image_linearEquiv_iff L, himgD, image_dissipativeSplitEquiv_sigmaSDH]
  exact (isRelGenericVS_posDef_in_posSemidef 𝕜 ℓ).prod (isRelGenericVS_self _)

/-- Relative genericity in `sigmaSDH` and in `sigmaDH` are equivalent (`prop:properties_rel_gen`).
-/
theorem isRelGenericVS_iff_sigmaSDH_sigmaDH {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : Set (DissipativePHTuple 𝕜 ℓ n m)} :
    IsRelGenericVS S (sigmaSDH 𝕜 ℓ n m) ↔ IsRelGenericVS S (sigmaDH 𝕜 ℓ n m) :=
  isRelGenericVS_iff_of_isRelGenericVS_subset sigmaDH_subset_sigmaSDH
    (isRelGenericVS_sigmaDH_in_sigmaSDH 𝕜 ℓ n m)

/-- If `V₁ ⊆ V ⊆ V'` with `V₁` relatively open in `V'` and dense in `V`, then relative genericity
transfers from `V'` to `V` (used in Proposition 3.11 for `V₁ ⊆ sigmaH ⊆ V₁'`). -/
theorem IsRelGenericVS.of_superset_of_relOpen_dense {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {S V₁ V V' : Set E} (hV₁V : V₁ ⊆ V) (hVV' : V ⊆ V')
    (hopen : ∃ U : Set E, IsOpen U ∧ V₁ = U ∩ V') (hdense : IsRelDense V₁ V)
    (hS : IsRelGenericVS S V') : IsRelGenericVS S V := by
  rcases hopen with ⟨U, hUo, rfl⟩; rcases isRelGenericVS_iff.mp hS with ⟨k, φ, hφ⟩
  have : FiniteDimensional ℝ E := φ.symm.finiteDimensional
  let e : E ≃ₜ (Fin k → ℝ) := φ.toContinuousLinearEquiv.toHomeomorph
  rcases isRelGeneric_iff.mp hφ with ⟨W, hW, hWsub, hWdense⟩
  rw [isRelGenericVS_iff_of_linearEquiv φ, isRelGeneric_iff]
  refine ⟨W, hW, fun y ⟨hyS, hyV⟩ ↦ ⟨(hWsub ⟨hyS, Set.image_mono hVV' hyV⟩).1, hyV⟩, ?_⟩
  have hV₁_cl : φ '' (U ∩ V') ⊆ closure (Wᶜ ∩ φ '' V) := by
    rintro _ ⟨x, ⟨hxU, hxV'⟩, rfl⟩
    refine closure_mono ?_ ((e.isOpenMap U hUo).inter_closure (t := Wᶜ ∩ φ '' V')
      ⟨⟨x, hxU, rfl⟩, hWdense ⟨x, hxV', rfl⟩⟩)
    rintro _ ⟨⟨u, huU, hux⟩, huW, ⟨v, hvV', hvx⟩⟩
    exact ⟨huW, ⟨u, hV₁V ⟨huU, φ.injective (hux.trans hvx.symm) ▸ hvV'⟩, hux⟩⟩
  have hd : V ⊆ closure (U ∩ V') := by
    simpa [Set.inter_eq_self_of_subset_left hV₁V] using isRelDense_iff_subset_closure.mp hdense
  have himg : φ '' V ⊆ closure (φ '' (U ∩ V')) :=
    (Set.image_mono (f := e) hd).trans (subset_of_eq (e.image_closure (U ∩ V')))
  exact himg.trans ((closure_mono hV₁_cl).trans (by rw [closure_closure]))

/-- Symmetric conservative reference superset `V₁' = {(E, J, Q, B) | J = -Jᴴ, Eᴴ Q = Qᴴ E}`. -/
def symmConservativeRef (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (ConservativePHTuple 𝕜 ℓ n m) :=
  { S | S.2.1 = -S.2.1ᴴ ∧ S.1ᴴ * S.2.2.1 = S.2.2.1ᴴ * S.1 }
theorem symmConservativeRef_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : symmConservativeRef 𝕜 ℓ n m =
    { S | S.2.1 = -S.2.1ᴴ ∧ S.1ᴴ * S.2.2.1 = S.2.2.1ᴴ * S.1 } := by rfl
@[simp] lemma mem_symmConservativeRef_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : ConservativePHTuple 𝕜 ℓ n m} : S ∈ symmConservativeRef 𝕜 ℓ n m ↔
      S.2.1 = -S.2.1ᴴ ∧ S.1ᴴ * S.2.2.1 = S.2.2.1ᴴ * S.1 := by rfl

/-- Symmetric dissipative reference superset `V₂'` (`J = -Jᴴ`, `R = Rᴴ`, `Eᴴ Q = Qᴴ E`). -/
def symmDissipativeRef (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : Set (DissipativePHTuple 𝕜 ℓ n m) :=
  { S | S.2.1 = -S.2.1ᴴ ∧ S.2.2.1 = S.2.2.1ᴴ ∧ S.1ᴴ * S.2.2.2.1 = S.2.2.2.1ᴴ * S.1 }
theorem symmDissipativeRef_def (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : symmDissipativeRef 𝕜 ℓ n m =
    { S | S.2.1 = -S.2.1ᴴ ∧ S.2.2.1 = S.2.2.1ᴴ ∧ S.1ᴴ * S.2.2.2.1 = S.2.2.2.1ᴴ * S.1 } := by rfl
@[simp] lemma mem_symmDissipativeRef_iff {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {S : DissipativePHTuple 𝕜 ℓ n m} : S ∈ symmDissipativeRef 𝕜 ℓ n m ↔
      S.2.1 = -S.2.1ᴴ ∧ S.2.2.1 = S.2.2.1ᴴ ∧ S.1ᴴ * S.2.2.2.1 = S.2.2.2.1ᴴ * S.1 := by rfl

/-- For `n ≤ ℓ`, `V₁ = {S ∈ sigmaH | (S.1ᴴ * S.2.2.1).PosDef}` is relative generic in `sigmaH`. -/
theorem isRelGenericVS_posDef_in_sigmaH (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ} (hnℓ : n ≤ ℓ) :
    IsRelGenericVS { S ∈ sigmaH 𝕜 ℓ n m | (S.1ᴴ * S.2.2.1).PosDef } (sigmaH 𝕜 ℓ n m) := by
  let L : ConservativePHTuple 𝕜 ℓ n m ≃ₗ[ℝ] (Matrix (Fin ℓ) (Fin n) 𝕜 × Matrix (Fin ℓ) (Fin n) 𝕜) ×
      (Matrix (Fin ℓ) (Fin ℓ) 𝕜 × Matrix (Fin ℓ) (Fin m) 𝕜) :=
    { toFun := fun S ↦ ((S.1, S.2.2.1), (S.2.1, S.2.2.2))
      invFun := fun P ↦ (P.1.1, P.2.1, P.1.2, P.2.2), left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let JB : Set (Matrix (Fin ℓ) (Fin ℓ) 𝕜 × Matrix (Fin ℓ) (Fin m) 𝕜) := { P | P.1 = -P.1ᴴ }
  have himg1 : L '' { S ∈ sigmaH 𝕜 ℓ n m | (S.1ᴴ * S.2.2.1).PosDef } =
      { EQ | (EQ.1ᴴ * EQ.2).PosDef } ×ˢ JB := by
    ext ⟨⟨E, Q⟩, ⟨J, B⟩⟩; constructor
    · rintro ⟨⟨_, _, _, _⟩, ⟨hH, hPD⟩, heq⟩; cases heq; rw [mem_sigmaH_iff] at hH; exact ⟨hPD, hH.1⟩
    · rintro ⟨hPD, hJ⟩; exact ⟨(E, J, Q, B), ⟨mem_sigmaH_iff.mpr ⟨hJ, hPD.posSemidef⟩, hPD⟩, rfl⟩
  have himg2 : L '' sigmaH 𝕜 ℓ n m = { EQ | (EQ.1ᴴ * EQ.2).PosSemidef } ×ˢ JB := by
    ext ⟨⟨E, Q⟩, ⟨J, B⟩⟩; constructor
    · rintro ⟨⟨_, _, _, _⟩, hH, heq⟩; cases heq; rw [mem_sigmaH_iff] at hH; exact ⟨hH.2, hH.1⟩
    · rintro ⟨hPSD, hJ⟩; exact ⟨(E, J, Q, B), mem_sigmaH_iff.mpr ⟨hJ, hPSD⟩, rfl⟩
  rw [← isRelGenericVS_image_linearEquiv_iff L, himg1, himg2]
  exact (isRelGenericVS_posDef_in_posSemidefPairs 𝕜 hnℓ).prod (isRelGenericVS_self JB)

/-- For `n ≤ ℓ`, relative genericity in `symmConservativeRef` transfers to `sigmaH`. -/
theorem isRelGenericVS_sigmaH_of_symmConservativeRef {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (hnℓ : n ≤ ℓ) {S : Set (ConservativePHTuple 𝕜 ℓ n m)}
    (hS : IsRelGenericVS S (symmConservativeRef 𝕜 ℓ n m)) : IsRelGenericVS S (sigmaH 𝕜 ℓ n m) := by
  let V₁ := { T ∈ sigmaH 𝕜 ℓ n m | (T.1ᴴ * T.2.2.1).PosDef }
  obtain ⟨U, hUo, hUeq⟩ := exists_isOpen_inter_isHermitian_eq_posDef 𝕜 n
  let g : ConservativePHTuple 𝕜 ℓ n m → Matrix (Fin n) (Fin n) 𝕜 := fun T ↦ T.1ᴴ * T.2.2.1
  have hg : Continuous g := by
    change Continuous fun T : ConservativePHTuple 𝕜 ℓ n m ↦ T.1ᴴ * T.2.2.1; fun_prop
  refine hS.of_superset_of_relOpen_dense (V₁ := V₁) (fun _ h ↦ h.1)
    (fun ⟨E, J, Q, B⟩ h ↦ by rw [mem_sigmaH_iff] at h; exact ⟨h.1,
      by simpa [Matrix.IsHermitian] using h.2.isHermitian.symm⟩)
    ⟨g ⁻¹' U, hUo.preimage hg, ?_⟩ (isRelGenericVS_posDef_in_sigmaH 𝕜 hnℓ).isRelDense
  ext ⟨E, J, Q, B⟩; simp only [V₁, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, g,
    mem_symmConservativeRef_iff, mem_sigmaH_iff]
  refine ⟨fun ⟨⟨hJ, _⟩, hPD⟩ ↦ ⟨((Set.ext_iff.mp hUeq _).mp hPD).1, hJ,
    by simpa [Matrix.IsHermitian] using hPD.isHermitian.symm⟩, fun ⟨hU, hJ, hsymm⟩ ↦ ?_⟩
  have hPD : (Eᴴ * Q).PosDef :=
    (Set.ext_iff.mp hUeq _).mpr ⟨hU, by simpa [Matrix.IsHermitian] using hsymm.symm⟩
  exact ⟨⟨hJ, hPD.posSemidef⟩, hPD⟩

/-- For `n ≤ ℓ`, relative genericity in `symmDissipativeRef` transfers to `sigmaSDH`. -/
theorem isRelGenericVS_sigmaSDH_of_symmDissipativeRef {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (hnℓ : n ≤ ℓ) {S : Set (DissipativePHTuple 𝕜 ℓ n m)}
    (hS : IsRelGenericVS S (symmDissipativeRef 𝕜 ℓ n m)) : IsRelGenericVS S (sigmaSDH 𝕜 ℓ n m) := by
  let V₂ := { T ∈ sigmaDH 𝕜 ℓ n m | (T.1ᴴ * T.2.2.2.1).PosDef }
  obtain ⟨U₁, hU₁o, hU₁eq⟩ := exists_isOpen_inter_isHermitian_eq_posDef 𝕜 n
  obtain ⟨U₂, hU₂o, hU₂eq⟩ := exists_isOpen_inter_isHermitian_eq_posDef 𝕜 ℓ
  have hg₁ : Continuous (fun T : DissipativePHTuple 𝕜 ℓ n m ↦ T.1ᴴ * T.2.2.2.1) := by fun_prop
  have hg₂ : Continuous (fun T : DissipativePHTuple 𝕜 ℓ n m ↦ T.2.2.1) := by fun_prop
  have hV₂_gen : IsRelGenericVS V₂ (sigmaSDH 𝕜 ℓ n m) := by
    let L := dissipativeSplitEquiv 𝕜 ℓ n m
    have himgV₂ : L '' V₂ =
        { R | R.PosDef } ×ˢ { T ∈ sigmaH 𝕜 ℓ n m | (T.1ᴴ * T.2.2.1).PosDef } := by
      ext ⟨R, E, J, Q, B⟩; constructor
      · rintro ⟨⟨_, _, _, _, _⟩, ⟨hDH, hPD⟩, heq⟩; cases heq; rw [mem_sigmaDH_iff] at hDH
        exact ⟨hDH.2.1, ⟨mem_sigmaH_iff.mpr ⟨hDH.1, hDH.2.2⟩, hPD⟩⟩
      · rintro ⟨hR, ⟨hH, hPD⟩⟩; rw [mem_sigmaH_iff] at hH
        exact ⟨(E, J, R, Q, B), ⟨mem_sigmaDH_iff.mpr ⟨hH.1, hR, hH.2⟩, hPD⟩, rfl⟩
    rw [← isRelGenericVS_image_linearEquiv_iff L, himgV₂, image_dissipativeSplitEquiv_sigmaSDH]
    exact (isRelGenericVS_posDef_in_posSemidef 𝕜 ℓ).prod (isRelGenericVS_posDef_in_sigmaH 𝕜 hnℓ)
  refine hS.of_superset_of_relOpen_dense (V₁ := V₂) (fun _ h ↦ sigmaDH_subset_sigmaSDH h.1)
    (fun ⟨E, J, R, Q, B⟩ h ↦ by
      rw [mem_sigmaSDH_iff] at h
      exact ⟨h.1, h.2.1.isHermitian.symm,
        by simpa [Matrix.IsHermitian] using h.2.2.isHermitian.symm⟩)
    ⟨(fun T ↦ T.1ᴴ * T.2.2.2.1) ⁻¹' U₁ ∩ (fun T ↦ T.2.2.1) ⁻¹' U₂,
      (hU₁o.preimage hg₁).inter (hU₂o.preimage hg₂), ?_⟩ hV₂_gen.isRelDense
  ext ⟨E, J, R, Q, B⟩; simp only [V₂, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    mem_symmDissipativeRef_iff, mem_sigmaDH_iff]
  refine ⟨fun ⟨⟨hJ, hR, _⟩, hPD⟩ ↦ ⟨⟨((Set.ext_iff.mp hU₁eq _).mp hPD).1,
    ((Set.ext_iff.mp hU₂eq _).mp hR).1⟩, hJ, hR.isHermitian.symm,
    by simpa [Matrix.IsHermitian] using hPD.isHermitian.symm⟩,
    fun ⟨⟨hU₁, hU₂⟩, hJ, hRsymm, hEQsymm⟩ ↦ ?_⟩
  have hPD : (Eᴴ * Q).PosDef :=
    (Set.ext_iff.mp hU₁eq _).mpr ⟨hU₁, by simpa [Matrix.IsHermitian] using hEQsymm.symm⟩
  exact ⟨⟨hJ, (Set.ext_iff.mp hU₂eq _).mpr ⟨hU₂, hRsymm.symm⟩, hPD.posSemidef⟩, hPD⟩

/-- `{S | S.1.rank = min ℓ n}` is relative generic in `sigmaH 𝕜 ℓ n m` for all `ℓ, n, m`. -/
theorem isRelGenericVS_rank_first_in_sigmaH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS { S : ConservativePHTuple 𝕜 ℓ n m | S.1.rank = min ℓ n } (sigmaH 𝕜 ℓ n m) := by
  refine (IsRealPolyMap.id (E := ConservativePHTuple 𝕜 ℓ n m)).fst.isZariskiOpenVS_rank_eq_min
    |>.isRelGenericVS_of_subset_closure inter_subset_left fun ⟨E, J, Q, B⟩ hH ↦ ?_
  rw [mem_sigmaH_iff] at hH
  have hcl := (isRelDense_iff_subset_closure.mp
    (isRelGenericVS_rank_eq_min_in_posSemidefSlice Q).isRelDense) hH.2
  have hcont : Continuous (fun E' : Matrix (Fin ℓ) (Fin n) 𝕜 ↦ (E', J, Q, B)) := by fun_prop
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨E, hcl, rfl⟩)
  rintro _ ⟨E', ⟨hEr, hPSD⟩, rfl⟩; exact ⟨hEr, mem_sigmaH_iff.mpr ⟨hH.1, hPSD⟩⟩

/-- `{S | S.1.rank = min ℓ n}` is relative generic in `sigmaSDH 𝕜 ℓ n m` for all `ℓ, n, m`. -/
theorem isRelGenericVS_rank_first_in_sigmaSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS { S : DissipativePHTuple 𝕜 ℓ n m | S.1.rank = min ℓ n } (sigmaSDH 𝕜 ℓ n m) := by
  refine (IsRealPolyMap.id (E := DissipativePHTuple 𝕜 ℓ n m)).fst.isZariskiOpenVS_rank_eq_min
    |>.isRelGenericVS_of_subset_closure inter_subset_left fun ⟨E, J, R, Q, B⟩ hSDH ↦ ?_
  rw [mem_sigmaSDH_iff] at hSDH
  have hcl := (isRelDense_iff_subset_closure.mp
    (isRelGenericVS_rank_eq_min_in_posSemidefSlice Q).isRelDense) hSDH.2.2
  have hcont : Continuous (fun E' : Matrix (Fin ℓ) (Fin n) 𝕜 ↦ (E', J, R, Q, B)) := by fun_prop
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨E, hcl, rfl⟩)
  rintro _ ⟨E', ⟨hEr, hPSD⟩, rfl⟩; exact ⟨hEr, mem_sigmaSDH_iff.mpr ⟨hSDH.1, hSDH.2.1, hPSD⟩⟩

private lemma skew_smul_add {𝕜 : Type*} [RCLike 𝕜] {ℓ : ℕ} {J₁ J₂ : Matrix (Fin ℓ) (Fin ℓ) 𝕜}
    (h₁ : J₁ = -J₁ᴴ) (h₂ : J₂ = -J₂ᴴ) (a b : ℝ) : a • J₁ + b • J₂ = -(a • J₁ + b • J₂)ᴴ := by
  have hs (c : ℝ) (M : Matrix (Fin ℓ) (Fin ℓ) 𝕜) : (c • M)ᴴ = c • Mᴴ := by ext; simp
  rw [Matrix.conjTranspose_add, hs, hs, neg_add, ← smul_neg, ← smul_neg, ← h₁, ← h₂]

private lemma isRelGenericVS_of_zariskiOpen_convex_fiber {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace E₁]
    [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁] [T2Space E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace E₂]
    [IsTopologicalAddGroup E₂] [ContinuousSMul ℝ E₂] [T2Space E₂]
    {R : Set E₁} {O S V : Set (E₁ × E₂)} (hR : IsRelGenericVS { x : E₁ × E₂ | x.1 ∈ R } V)
    (hO : IsZariskiOpenVS O) (hsub : O ∩ V ⊆ S) (hconv : ∀ a ∈ R, Convex ℝ (Prod.mk a ⁻¹' V))
    (hwit : ∀ a ∈ R, ∃ b, (a, b) ∈ O ∧ (a, b) ∈ V) : IsRelGenericVS S V := by
  have hfull := isRelGenericVS_inter_self_iff.mp hR
  rw [isRelGenericVS_iff_of_isRelGenericVS_subset inter_subset_right hfull]
  refine hO.isRelGenericVS_of_subset_closure
    (fun x ⟨hxO, _, hxV⟩ ↦ hsub ⟨hxO, hxV⟩) fun ⟨a, b⟩ ⟨haR, hV⟩ ↦ ?_
  let g : E₂ → E₁ × E₂ := Prod.mk a
  have hg_poly : IsRealPolyMap g := (IsRealPolyMap.const a).prodMk IsRealPolyMap.id
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨b₀, hO₀, hV₀⟩ := hwit a haR
  have hrel : IsRelGenericVS (g ⁻¹' O) (g ⁻¹' V) :=
    (isRelGenericVS_iff_exists_zariskiOpenVS_of_convex (hconv a haR) ⟨b₀, hV₀⟩).mpr
      ⟨g ⁻¹' O, hO.preimage_of_isRealPolyMap hg_poly, ⟨b₀, hO₀, hV₀⟩, inter_subset_left⟩
  have hcl := (isRelDense_iff_subset_closure.mp hrel.isRelDense) hV
  refine closure_mono ?_ (image_closure_subset_closure_image hg_cont ⟨b, hcl, rfl⟩)
  rintro _ ⟨b', ⟨hO', hV'⟩, rfl⟩; exact ⟨hO', haR, hV'⟩

private lemma isRelGenericVS_sigmaH_of_zariskiOpen_slice {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {O S : Set (ConservativePHTuple 𝕜 ℓ n m)} (hO : IsZariskiOpenVS O)
    (hsub : O ∩ sigmaH 𝕜 ℓ n m ⊆ S)
    (hwit : ∀ E : Matrix (Fin ℓ) (Fin n) 𝕜, E.rank = min ℓ n →
      ∃ J Q B, (E, J, Q, B) ∈ O ∧ (E, J, Q, B) ∈ sigmaH 𝕜 ℓ n m) :
    IsRelGenericVS S (sigmaH 𝕜 ℓ n m) :=
  isRelGenericVS_of_zariskiOpen_convex_fiber
    (R := { E : Matrix (Fin ℓ) (Fin n) 𝕜 | E.rank = min ℓ n })
    (isRelGenericVS_rank_first_in_sigmaH 𝕜 ℓ n m) hO hsub
    (fun E _ ⟨J₁, Q₁, B₁⟩ h₁ ⟨J₂, Q₂, B₂⟩ h₂ a b ha hb _ ↦ by
      rw [Set.mem_preimage, mem_sigmaH_iff] at h₁ h₂ ⊢
      refine ⟨skew_smul_add h₁.1 h₂.1 a b, ?_⟩; change (Eᴴ * (a • Q₁ + b • Q₂)).PosSemidef
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
      exact (h₁.2.smul ha).add (h₂.2.smul hb))
    fun E hE ↦ by obtain ⟨J, Q, B, hO₀, hH₀⟩ := hwit E hE; exact ⟨(J, Q, B), hO₀, hH₀⟩

private lemma isRelGenericVS_sigmaSDH_of_zariskiOpen_slice {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {O S : Set (DissipativePHTuple 𝕜 ℓ n m)} (hO : IsZariskiOpenVS O)
    (hsub : O ∩ sigmaSDH 𝕜 ℓ n m ⊆ S)
    (hwit : ∀ E : Matrix (Fin ℓ) (Fin n) 𝕜, E.rank = min ℓ n →
      ∃ J R Q B, (E, J, R, Q, B) ∈ O ∧ (E, J, R, Q, B) ∈ sigmaSDH 𝕜 ℓ n m) :
    IsRelGenericVS S (sigmaSDH 𝕜 ℓ n m) :=
  isRelGenericVS_of_zariskiOpen_convex_fiber
    (R := { E : Matrix (Fin ℓ) (Fin n) 𝕜 | E.rank = min ℓ n })
    (isRelGenericVS_rank_first_in_sigmaSDH 𝕜 ℓ n m) hO hsub
    (fun E _ ⟨J₁, R₁, Q₁, B₁⟩ h₁ ⟨J₂, R₂, Q₂, B₂⟩ h₂ a b ha hb _ ↦ by
      rw [Set.mem_preimage, mem_sigmaSDH_iff] at h₁ h₂ ⊢
      refine ⟨skew_smul_add h₁.1 h₂.1 a b, (h₁.2.1.smul ha).add (h₂.2.1.smul hb), ?_⟩
      change (Eᴴ * (a • Q₁ + b • Q₂)).PosSemidef
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
      exact (h₁.2.2.smul ha).add (h₂.2.2.smul hb))
    fun E hE ↦ by obtain ⟨J, R, Q, B, hO₀, hSD₀⟩ := hwit E hE; exact ⟨(J, R, Q, B), hO₀, hSD₀⟩

/-! ### Proposition 3.11 (`lem:main_result_1`, Parts (a)–(j)) and Errata Item 3 -/

private lemma rank_blockCols2_le_blockCols3 {𝕜 : Type*} [Field 𝕜] {ℓ n k m : ℕ}
    (E : Matrix (Fin ℓ) (Fin n) 𝕜) (M : Matrix (Fin ℓ) (Fin k) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    (blockCols2 E B).rank ≤ (blockCols3 E M B).rank := by
  let c : Fin (n + m) → Fin (n + k + m) := fun j ↦ match finSumFinEquiv.symm j with
    | Sum.inl j₁ => Fin.castAdd m (Fin.castAdd k j₁) | Sum.inr j₂ => Fin.natAdd (n + k) j₂
  have hsub : (blockCols3 E M B).submatrix id c = blockCols2 E B := by
    ext i j; obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;> simp [c, blockCols3_def]
  rw [← hsub]; exact Matrix.rank_submatrix_le (blockCols3 E M B) id c

private lemma rank_blockCols3_kernel_eq_min {𝕜 : Type*} [Field 𝕜] {ℓ n m : ℕ}
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} (A : Matrix (Fin ℓ) (Fin n) 𝕜) {B : Matrix (Fin ℓ) (Fin m) 𝕜}
    (hE : E.rank = min ℓ n) (hEB : (blockCols2 E B).rank = min ℓ (n + m))
    (Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜) :
    (blockCols3 E (A * Z) B).rank = min ℓ (n + m) := by
  refine le_antisymm ?_ (hEB ▸ rank_blockCols2_le_blockCols3 E (A * Z) B)
  have hh := Matrix.rank_le_card_height (blockCols3 E (A * Z) B)
  have hw := Matrix.rank_le_card_width (blockCols3 E (A * Z) B)
  simp only [Fintype.card_fin] at hh hw; omega

/-- **Proposition 3.11(a) (`lem:main_result_1` (a))**: `prop311SetA` is rel. generic in `sigmaH`. -/
theorem isRelGenericVS_prop311SetA (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetA 𝕜 ℓ n m) (sigmaH 𝕜 ℓ n m) := by
  let idC := IsRealPolyMap.id (E := ConservativePHTuple 𝕜 ℓ n m)
  refine isRelGenericVS_sigmaH_of_zariskiOpen_slice
    (idC.fst.blockCols2 idC.snd.snd.snd).isZariskiOpenVS_rank_eq_min inter_subset_left fun E hE ↦ ?_
  obtain ⟨B₀, hB₀⟩ := exists_blockCols2_rank_eq_min_of_rank_eq_min hE
  exact ⟨0, 0, B₀, hB₀, by simp [Matrix.PosSemidef.zero]⟩

/-- **Proposition 3.11(b) (`lem:main_result_1` (b))**: `prop311SetB` is rel. generic in `sigmaH`. -/
theorem isRelGenericVS_prop311SetB (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetB 𝕜 ℓ n m) (sigmaH 𝕜 ℓ n m) := by
  by_cases hcase : ℓ ≤ n + m ∨ n = 0
  · refine (isRelGenericVS_prop311SetA 𝕜 ℓ n m).mono fun S hS ↦ ?_
    rw [mem_prop311SetA_iff] at hS; rw [mem_prop311SetB_iff]
    have hlow := rank_blockCols2_le_blockCols3 S.1 (S.2.1 * S.2.2.1) S.2.2.2
    have hh := Matrix.rank_le_card_height (blockCols3 S.1 (S.2.1 * S.2.2.1) S.2.2.2)
    have hw := Matrix.rank_le_card_width (blockCols3 S.1 (S.2.1 * S.2.2.1) S.2.2.2)
    simp only [Fintype.card_fin] at hh hw; omega
  · push Not at hcase; let idC := IsRealPolyMap.id (E := ConservativePHTuple 𝕜 ℓ n m)
    have hO : IsZariskiOpenVS (prop311SetB 𝕜 ℓ n m) := by
      rw [prop311SetB_def, show 2 * n + m = n + n + m by omega]
      exact (idC.fst.blockCols3 (idC.snd.fst.matrixMul idC.snd.snd.fst)
        idC.snd.snd.snd).isZariskiOpenVS_rank_eq_min
    exact isRelGenericVS_sigmaH_of_zariskiOpen_slice hO inter_subset_left fun E hEr ↦ by
      obtain ⟨J₀, Q₀, B₀, hH, hB⟩ :=
        exists_sigmaH_blockCols3_rank_eq_min_of_gt_add (Nat.pos_of_ne_zero hcase.2) hcase.1 hEr
      exact ⟨J₀, Q₀, B₀, hB, hH⟩

/-- **Proposition 3.11(c) (`lem:main_result_1` (c))**: `prop311SetC` is rel. generic in `sigmaH`. -/
theorem isRelGenericVS_prop311SetC (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetC 𝕜 ℓ n m) (sigmaH 𝕜 ℓ n m) :=
  (isRelGenericVS_prop311SetA 𝕜 ℓ n m).mono fun S hS ↦
    rank_daePencilRatFunc_eq_min_of_rank_blockCols2 (S.2.1 * S.2.2.1) hS

/-- **Proposition 3.11(d) (`lem:main_result_1` (d))**: `prop311SetD` is rel. generic in `sigmaH`. -/
theorem isRelGenericVS_prop311SetD (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetD 𝕜 ℓ n m) (sigmaH 𝕜 ℓ n m) :=
  ((isRelGenericVS_prop311SetA 𝕜 ℓ n m).inter (isRelGenericVS_rank_first_in_sigmaH 𝕜 ℓ n m)).mono
    fun S ⟨hEB, hEr⟩ Z _ ↦ rank_blockCols3_kernel_eq_min (S.2.1 * S.2.2.1) hEr hEB Z

/-- **Proposition 3.11(e) (`lem:main_result_1` (e))**: `prop311SetE` in `sigmaSDH`. -/
theorem isRelGenericVS_prop311SetE_sigmaSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetE 𝕜 ℓ n m) (sigmaSDH 𝕜 ℓ n m) := by
  let idD := IsRealPolyMap.id (E := DissipativePHTuple 𝕜 ℓ n m)
  refine isRelGenericVS_sigmaSDH_of_zariskiOpen_slice
    (idD.fst.blockCols2 idD.snd.snd.snd.snd).isZariskiOpenVS_rank_eq_min inter_subset_left
    fun E hEr ↦ ?_
  obtain ⟨B₀, hB₀⟩ := exists_blockCols2_rank_eq_min_of_rank_eq_min hEr
  exact ⟨0, 0, 0, B₀, hB₀, by simp [Matrix.PosSemidef.zero]⟩

/-- **Proposition 3.11(e) (`lem:main_result_1` (e))**: `prop311SetE` in `sigmaDH`. -/
theorem isRelGenericVS_prop311SetE_sigmaDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetE 𝕜 ℓ n m) (sigmaDH 𝕜 ℓ n m) :=
  isRelGenericVS_iff_sigmaSDH_sigmaDH.mp (isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m)

/-- **Proposition 3.11(f) (`lem:main_result_1` (f))**: `prop311SetF` in `sigmaSDH`. -/
theorem isRelGenericVS_prop311SetF_sigmaSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetF 𝕜 ℓ n m) (sigmaSDH 𝕜 ℓ n m) := by
  by_cases hcase : ℓ ≤ n + m ∨ n = 0
  · refine (isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m).mono fun S hS ↦ ?_
    rw [mem_prop311SetE_iff] at hS; rw [mem_prop311SetF_iff]
    set M := blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2
    have hlow : (blockCols2 S.1 S.2.2.2.2).rank ≤ M.rank :=
      rank_blockCols2_le_blockCols3 S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2
    have hh := Matrix.rank_le_card_height M; have hw := Matrix.rank_le_card_width M
    simp only [Fintype.card_fin] at hh hw; omega
  · push Not at hcase; let idD := IsRealPolyMap.id (E := DissipativePHTuple 𝕜 ℓ n m)
    have hO : IsZariskiOpenVS (prop311SetF 𝕜 ℓ n m) := by
      rw [prop311SetF_def, show 2 * n + m = n + n + m by omega]
      exact (idD.fst.blockCols3 ((idD.snd.fst.sub idD.snd.snd.fst).matrixMul idD.snd.snd.snd.fst)
        idD.snd.snd.snd.snd).isZariskiOpenVS_rank_eq_min
    exact isRelGenericVS_sigmaSDH_of_zariskiOpen_slice hO inter_subset_left fun E hEr ↦ by
      obtain ⟨J₀, Q₀, B₀, hH, hB⟩ :=
        exists_sigmaH_blockCols3_rank_eq_min_of_gt_add (Nat.pos_of_ne_zero hcase.2) hcase.1 hEr
      rw [mem_sigmaH_iff] at hH
      exact ⟨J₀, 0, Q₀, B₀, by simpa using hB,
        mem_sigmaSDH_iff.mpr ⟨hH.1, Matrix.PosSemidef.zero, hH.2⟩⟩

/-- **Proposition 3.11(f) (`lem:main_result_1` (f))**: `prop311SetF` in `sigmaDH`. -/
theorem isRelGenericVS_prop311SetF_sigmaDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetF 𝕜 ℓ n m) (sigmaDH 𝕜 ℓ n m) :=
  isRelGenericVS_iff_sigmaSDH_sigmaDH.mp (isRelGenericVS_prop311SetF_sigmaSDH 𝕜 ℓ n m)

/-- **Proposition 3.11(g) (`lem:main_result_1` (g), repaired)**: `prop311SetG` in `sigmaSDH`. -/
theorem isRelGenericVS_prop311SetG_sigmaSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetG 𝕜 ℓ n m) (sigmaSDH 𝕜 ℓ n m) :=
  (isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m).mono fun S hS ↦
    rank_daePencilRatFunc_eq_min_of_rank_blockCols2 ((S.2.1 - S.2.2.1) * S.2.2.2.1) hS

/-- **Proposition 3.11(g) (`lem:main_result_1` (g), repaired)**: `prop311SetG` in `sigmaDH`. -/
theorem isRelGenericVS_prop311SetG_sigmaDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetG 𝕜 ℓ n m) (sigmaDH 𝕜 ℓ n m) :=
  isRelGenericVS_iff_sigmaSDH_sigmaDH.mp (isRelGenericVS_prop311SetG_sigmaSDH 𝕜 ℓ n m)

/-- **Source Discrepancy Counterexample (`lem:main_result_1` (g))**: whenever `0 < n` and
`n + m < ℓ`, the literal set `prop311SetGLiteral 𝕜 ℓ n m` with bound `min ℓ (2 n + m)` is empty. -/
theorem prop311SetG_literal_empty (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (hgt : n + m < ℓ) : prop311SetGLiteral 𝕜 ℓ n m = ∅ := by
  ext S; simp only [mem_prop311SetGLiteral_iff, Set.mem_empty_iff_false, iff_false]
  have hw := Matrix.rank_le_card_width
    (daePencilRatFunc S.1 ((S.2.1 - S.2.2.1) * S.2.2.2.1) S.2.2.2.2)
  simp only [Fintype.card_fin] at hw; omega

/-- **Source Discrepancy Counterexample (`lem:main_result_1` (g) at `(ℓ, n, m) = (3, 1, 1)`)**:
`prop311SetGLiteral 𝕜 3 1 1` is empty and not relative generic in `sigmaSDH` or `sigmaDH`. -/
theorem not_isRelGenericVS_prop311SetG_literal (𝕜 : Type*) [RCLike 𝕜] :
    (sigmaSDH 𝕜 3 1 1).Nonempty ∧ (sigmaDH 𝕜 3 1 1).Nonempty ∧ prop311SetGLiteral 𝕜 3 1 1 = ∅ ∧
      ¬ IsRelGenericVS (prop311SetGLiteral 𝕜 3 1 1) (sigmaSDH 𝕜 3 1 1) ∧
      ¬ IsRelGenericVS (prop311SetGLiteral 𝕜 3 1 1) (sigmaDH 𝕜 3 1 1) := by
  have hemp := prop311SetG_literal_empty 𝕜 (ℓ := 3) (n := 1) (m := 1) (by decide) (by decide)
  refine ⟨sigmaSDH_nonempty 𝕜 3 1 1, sigmaDH_nonempty 𝕜 3 1 1, hemp, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hne := h.nonempty_inter (sigmaSDH_nonempty 𝕜 3 1 1); simp [hemp] at hne
  · have hne := h.nonempty_inter (sigmaDH_nonempty 𝕜 3 1 1); simp [hemp] at hne

/-- **Proposition 3.11(h) (`lem:main_result_1` (h))**: `prop311SetH` in `sigmaSDH`. -/
theorem isRelGenericVS_prop311SetH_sigmaSDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetH 𝕜 ℓ n m) (sigmaSDH 𝕜 ℓ n m) :=
  ((isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m).inter
    (isRelGenericVS_rank_first_in_sigmaSDH 𝕜 ℓ n m)).mono fun S ⟨hEB, hEr⟩ Z _ ↦
      rank_blockCols3_kernel_eq_min ((S.2.1 - S.2.2.1) * S.2.2.2.1) hEr hEB Z

/-- **Proposition 3.11(h) (`lem:main_result_1` (h))**: `prop311SetH` in `sigmaDH`. -/
theorem isRelGenericVS_prop311SetH_sigmaDH (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRelGenericVS (prop311SetH 𝕜 ℓ n m) (sigmaDH 𝕜 ℓ n m) :=
  isRelGenericVS_iff_sigmaSDH_sigmaDH.mp (isRelGenericVS_prop311SetH_sigmaSDH 𝕜 ℓ n m)

private lemma not_isRelGenericVS_of_compl {E : Type*} [AddCommGroup E] [Module ℝ E] {S V : Set E}
    (hV : V.Nonempty) (hc : IsRelGenericVS Sᶜ V) : ¬ IsRelGenericVS S V := fun hS ↦ by
  have hinter := (hS.inter hc).nonempty_inter hV; simp at hinter
private lemma isRealPolyMap_conservativeToDAE (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRealPolyMap (conservativeToDAE : ConservativePHTuple 𝕜 ℓ n m → DAETuple 𝕜 ℓ n m) := by
  have heq : (conservativeToDAE : ConservativePHTuple 𝕜 ℓ n m → DAETuple 𝕜 ℓ n m) =
      fun x ↦ (x.1, x.2.1 * x.2.2.1, x.2.2.2) := funext conservativeToDAE_def
  let idC := IsRealPolyMap.id (E := ConservativePHTuple 𝕜 ℓ n m)
  rw [heq]; exact idC.fst.prodMk ((idC.snd.fst.matrixMul idC.snd.snd.fst).prodMk idC.snd.snd.snd)
private lemma isRealPolyMap_dissipativeToDAE (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsRealPolyMap (dissipativeToDAE : DissipativePHTuple 𝕜 ℓ n m → DAETuple 𝕜 ℓ n m) := by
  have heq : (dissipativeToDAE : DissipativePHTuple 𝕜 ℓ n m → DAETuple 𝕜 ℓ n m) =
      fun x ↦ (x.1, (x.2.1 - x.2.2.1) * x.2.2.2.1, x.2.2.2.2) := funext dissipativeToDAE_def
  let idD := IsRealPolyMap.id (E := DissipativePHTuple 𝕜 ℓ n m)
  rw [heq]; exact idD.fst.prodMk
    (((idD.snd.fst.sub idD.snd.snd.fst).matrixMul idD.snd.snd.snd.fst).prodMk idD.snd.snd.snd.snd)

/-- **Proposition 3.11(i), square case (`lem:main_result_1` (i))**: `S_{(i)}ᶜ` in `sigmaH`. -/
theorem isRelGenericVS_prop311SetI_compl_of_eq (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (heq : ℓ = n + m) : IsRelGenericVS (prop311SetI 𝕜 ℓ n m)ᶜ (sigmaH 𝕜 ℓ n m) :=
  (isRelGenericVS_prop311SetA 𝕜 ℓ n m).mono fun S hS hI ↦ by
    obtain ⟨z, hz⟩ := exists_complex_pencil_rank_lt_of_eq_add hn heq (A := S.2.1 * S.2.2.1) hS
    exact hz.ne (hI z)

/-- **Proposition 3.11(i), non-square case (`lem:main_result_1` (i))**: `S_{(i)}` in `sigmaH`. -/
theorem isRelGenericVS_prop311SetI_of_ne (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (hne : ℓ ≠ n + m) :
    IsRelGenericVS (prop311SetI 𝕜 ℓ n m) (sigmaH 𝕜 ℓ n m) := by
  have hO := (isZariskiOpenVS_pencilCoprimeOpenSet 𝕜 ℓ n m).preimage_of_isRealPolyMap
    (isRealPolyMap_conservativeToDAE 𝕜 ℓ n m)
  refine isRelGenericVS_sigmaH_of_zariskiOpen_slice hO
    (fun S ⟨hopen, _⟩ z ↦ by
      simpa [conservativeToDAE_def] using
        rank_daePencilComplex_eq_min_of_mem_pencilCoprimeOpenSet hopen z) fun E hEr ↦ ?_
  obtain ⟨J₀, Q₀, B₀, hH, hcop⟩ := exists_sigmaH_mem_pencilCoprimeOpenSet hℓ hn hm hne hEr
  exact ⟨J₀, Q₀, B₀, hcop, hH⟩

/-- **Proposition 3.11(i) (`lem:main_result_1` (i))**: `prop311SetI` in `sigmaH` iff `ℓ ≠ n + m`. -/
theorem isRelGenericVS_prop311SetI_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) :
    IsRelGenericVS (prop311SetI 𝕜 ℓ n m) (sigmaH 𝕜 ℓ n m) ↔ ℓ ≠ n + m :=
  ⟨fun h heq ↦ not_isRelGenericVS_of_compl (sigmaH_nonempty 𝕜 ℓ n m)
    (isRelGenericVS_prop311SetI_compl_of_eq 𝕜 hn heq) h,
   isRelGenericVS_prop311SetI_of_ne 𝕜 hℓ hn hm⟩

/-- **Proposition 3.11(j), square case (`lem:main_result_1` (j))**: `S_{(j)}ᶜ` in `sigmaSDH`. -/
theorem isRelGenericVS_prop311SetJ_compl_sigmaSDH_of_eq (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (heq : ℓ = n + m) : IsRelGenericVS (prop311SetJ 𝕜 ℓ n m)ᶜ (sigmaSDH 𝕜 ℓ n m) :=
  (isRelGenericVS_prop311SetE_sigmaSDH 𝕜 ℓ n m).mono fun S hS hJ ↦ by
    obtain ⟨z, hz⟩ :=
      exists_complex_pencil_rank_lt_of_eq_add hn heq (A := (S.2.1 - S.2.2.1) * S.2.2.2.1) hS
    exact hz.ne (hJ z)

/-- **Proposition 3.11(j), square case in `sigmaDH`**: `S_{(j)}ᶜ` in `sigmaDH`. -/
theorem isRelGenericVS_prop311SetJ_compl_sigmaDH_of_eq (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (heq : ℓ = n + m) : IsRelGenericVS (prop311SetJ 𝕜 ℓ n m)ᶜ (sigmaDH 𝕜 ℓ n m) :=
  isRelGenericVS_iff_sigmaSDH_sigmaDH.mp
    (isRelGenericVS_prop311SetJ_compl_sigmaSDH_of_eq 𝕜 hn heq)

/-- **Proposition 3.11(j), non-square case (`lem:main_result_1` (j))**: `S_{(j)}` in `sigmaSDH`. -/
theorem isRelGenericVS_prop311SetJ_sigmaSDH_of_ne (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (hne : ℓ ≠ n + m) :
    IsRelGenericVS (prop311SetJ 𝕜 ℓ n m) (sigmaSDH 𝕜 ℓ n m) := by
  have hO := (isZariskiOpenVS_pencilCoprimeOpenSet 𝕜 ℓ n m).preimage_of_isRealPolyMap
    (isRealPolyMap_dissipativeToDAE 𝕜 ℓ n m)
  refine isRelGenericVS_sigmaSDH_of_zariskiOpen_slice hO
    (fun S ⟨hopen, _⟩ z ↦ by
      simpa [dissipativeToDAE_def] using
        rank_daePencilComplex_eq_min_of_mem_pencilCoprimeOpenSet hopen z) fun E hEr ↦ ?_
  obtain ⟨J₀, Q₀, B₀, hH, hcop⟩ := exists_sigmaH_mem_pencilCoprimeOpenSet hℓ hn hm hne hEr
  rw [mem_sigmaH_iff] at hH
  exact ⟨J₀, 0, Q₀, B₀, by simpa using hcop,
    mem_sigmaSDH_iff.mpr ⟨hH.1, Matrix.PosSemidef.zero, hH.2⟩⟩

/-- **Proposition 3.11(j), non-square case in `sigmaDH`**: `S_{(j)}` in `sigmaDH`. -/
theorem isRelGenericVS_prop311SetJ_sigmaDH_of_ne (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (hne : ℓ ≠ n + m) :
    IsRelGenericVS (prop311SetJ 𝕜 ℓ n m) (sigmaDH 𝕜 ℓ n m) :=
  isRelGenericVS_iff_sigmaSDH_sigmaDH.mp (isRelGenericVS_prop311SetJ_sigmaSDH_of_ne 𝕜 hℓ hn hm hne)

/-- **Proposition 3.11(j) (`lem:main_result_1` (j))**: `prop311SetJ` in `sigmaSDH` iff `ℓ ≠ n + m`.
-/
theorem isRelGenericVS_prop311SetJ_sigmaSDH_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) :
    IsRelGenericVS (prop311SetJ 𝕜 ℓ n m) (sigmaSDH 𝕜 ℓ n m) ↔ ℓ ≠ n + m :=
  ⟨fun h heq ↦ not_isRelGenericVS_of_compl (sigmaSDH_nonempty 𝕜 ℓ n m)
    (isRelGenericVS_prop311SetJ_compl_sigmaSDH_of_eq 𝕜 hn heq) h,
   isRelGenericVS_prop311SetJ_sigmaSDH_of_ne 𝕜 hℓ hn hm⟩

/-- **Proposition 3.11(j) in `sigmaDH`**: `prop311SetJ` in `sigmaDH` iff `ℓ ≠ n + m`. -/
theorem isRelGenericVS_prop311SetJ_sigmaDH_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) :
    IsRelGenericVS (prop311SetJ 𝕜 ℓ n m) (sigmaDH 𝕜 ℓ n m) ↔ ℓ ≠ n + m :=
  isRelGenericVS_iff_sigmaSDH_sigmaDH.symm.trans
    (isRelGenericVS_prop311SetJ_sigmaSDH_iff 𝕜 hℓ hn hm)

/-! ### Unconstrained `DAETuple` Rank-Genericity Counterparts (`IlchKirc21`) -/

private lemma IsGenericVS.mono_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {S₁ S₂ : Set E} (h₁ : IsGenericVS S₁) (hsub : S₁ ⊆ S₂) :
    IsGenericVS S₂ :=
  isRelGenericVS_univ_iff_isGenericVS.mp ((isRelGenericVS_univ_iff_isGenericVS.mpr h₁).mono hsub)

private lemma IsGenericVS.inter_set {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {S₁ S₂ : Set E} (h₁ : IsGenericVS S₁) (h₂ : IsGenericVS S₂) :
    IsGenericVS (S₁ ∩ S₂) := isRelGenericVS_univ_iff_isGenericVS.mp
  ((isRelGenericVS_univ_iff_isGenericVS.mpr h₁).inter (isRelGenericVS_univ_iff_isGenericVS.mpr h₂))

/-- Unconstrained DAE tuples generically satisfy `rk [E, B] = min ℓ (n + m)`. -/
theorem isGenericVS_dae_rank_eb (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsGenericVS { S : DAETuple 𝕜 ℓ n m | (blockCols2 S.1 S.2.2).rank = min ℓ (n + m) } := by
  let idD := IsRealPolyMap.id (E := DAETuple 𝕜 ℓ n m)
  obtain ⟨S₀, hS₀, _⟩ :=
    (isRelGenericVS_prop311SetA 𝕜 ℓ n m).nonempty_inter (sigmaH_nonempty 𝕜 ℓ n m)
  exact isGenericVS_iff_exists_zariskiOpenVS_nonempty.mpr
    ⟨_, (idD.fst.blockCols2 idD.snd.snd).isZariskiOpenVS_rank_eq_min,
      ⟨conservativeToDAE S₀, by simpa [conservativeToDAE_def] using hS₀⟩, Subset.rfl⟩

/-- Unconstrained DAE tuples generically satisfy `rk [E, A, B] = min ℓ (2 n + m)`. -/
theorem isGenericVS_dae_rank_eab (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : IsGenericVS
    { S : DAETuple 𝕜 ℓ n m | (blockCols3 S.1 S.2.1 S.2.2).rank = min ℓ (2 * n + m) } := by
  let idD := IsRealPolyMap.id (E := DAETuple 𝕜 ℓ n m)
  obtain ⟨S₀, hS₀, _⟩ :=
    (isRelGenericVS_prop311SetB 𝕜 ℓ n m).nonempty_inter (sigmaH_nonempty 𝕜 ℓ n m)
  have hO : IsZariskiOpenVS
      { S : DAETuple 𝕜 ℓ n m | (blockCols3 S.1 S.2.1 S.2.2).rank = min ℓ (2 * n + m) } := by
    rw [show 2 * n + m = n + n + m by omega]
    exact (idD.fst.blockCols3 idD.snd.fst idD.snd.snd).isZariskiOpenVS_rank_eq_min
  exact isGenericVS_iff_exists_zariskiOpenVS_nonempty.mpr
    ⟨_, hO, ⟨conservativeToDAE S₀, by simpa [conservativeToDAE_def] using hS₀⟩, Subset.rfl⟩

/-- Unconstrained DAE tuples generically satisfy `rk_{𝕜(x)} [x E - A, B] = min ℓ (n + m)`. -/
theorem isGenericVS_dae_rank_ratFunc (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) : IsGenericVS
    { S : DAETuple 𝕜 ℓ n m | (daePencilRatFunc S.1 S.2.1 S.2.2).rank = min ℓ (n + m) } :=
  (isGenericVS_dae_rank_eb 𝕜 ℓ n m).mono_subset fun S hS ↦
    rank_daePencilRatFunc_eq_min_of_rank_blockCols2 S.2.1 hS

/-- Unconstrained DAE tuples generically satisfy `rk [E, A Z, B] = min ℓ (n + m)` on `ker E`. -/
theorem isGenericVS_dae_rank_kernel (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsGenericVS { S : DAETuple 𝕜 ℓ n m |
      ∀ Z : Matrix (Fin n) (Fin (n - S.1.rank)) 𝕜, IsKernelBasisMatrix S.1 Z →
        (blockCols3 S.1 (S.2.1 * Z) S.2.2).rank = min ℓ (n + m) } := by
  obtain ⟨S₀, hEr₀, _⟩ :=
    (isRelGenericVS_rank_first_in_sigmaH 𝕜 ℓ n m).nonempty_inter (sigmaH_nonempty 𝕜 ℓ n m)
  have hE_gen : IsGenericVS { S : DAETuple 𝕜 ℓ n m | S.1.rank = min ℓ n } :=
    isGenericVS_iff_exists_zariskiOpenVS_nonempty.mpr
      ⟨_, (IsRealPolyMap.id (E := DAETuple 𝕜 ℓ n m)).fst.isZariskiOpenVS_rank_eq_min,
        ⟨conservativeToDAE S₀, by simpa [conservativeToDAE_def] using hEr₀⟩, Subset.rfl⟩
  exact ((isGenericVS_dae_rank_eb 𝕜 ℓ n m).inter_set hE_gen).mono_subset
    fun S ⟨hEB, hEr⟩ Z _ ↦ rank_blockCols3_kernel_eq_min S.2.1 hEr hEB Z

/-- When `ℓ = n + m` and `0 < n`, the complement of the full-rank pencil set is Wonham-generic. -/
theorem isGenericVS_dae_pencil_compl_of_eq (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (heq : ℓ = n + m) :
    IsGenericVS { S : DAETuple 𝕜 ℓ n m |
      ∀ z : ℂ, (daePencilComplex S.1 S.2.1 S.2.2 z).rank = min ℓ (n + m) }ᶜ :=
  (isGenericVS_dae_rank_eb 𝕜 ℓ n m).mono_subset fun S hEB hfull ↦ by
    obtain ⟨z, hz⟩ := exists_complex_pencil_rank_lt_of_eq_add hn heq (A := S.2.1) hEB
    exact hz.ne (hfull z)

/-- When `ℓ ≠ n + m`, the full-rank complex pencil set is Wonham-generic. -/
theorem isGenericVS_dae_pencil_of_ne (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (hne : ℓ ≠ n + m) :
    IsGenericVS { S : DAETuple 𝕜 ℓ n m |
      ∀ z : ℂ, (daePencilComplex S.1 S.2.1 S.2.2 z).rank = min ℓ (n + m) } := by
  obtain ⟨S₀, hEr₀, _⟩ :=
    (isRelGenericVS_rank_first_in_sigmaH 𝕜 ℓ n m).nonempty_inter (sigmaH_nonempty 𝕜 ℓ n m)
  obtain ⟨J₀, Q₀, B₀, _, hcop⟩ :=
    exists_sigmaH_mem_pencilCoprimeOpenSet hℓ hn hm hne (E := S₀.1) hEr₀
  exact isGenericVS_iff_exists_zariskiOpenVS_nonempty.mpr
    ⟨pencilCoprimeOpenSet 𝕜 ℓ n m, isZariskiOpenVS_pencilCoprimeOpenSet 𝕜 ℓ n m,
      ⟨conservativeToDAE (S₀.1, J₀, Q₀, B₀), hcop⟩,
      fun _ hopen z ↦ rank_daePencilComplex_eq_min_of_mem_pencilCoprimeOpenSet hopen z⟩

/-- Unconstrained DAE tuples generically satisfy `∀ z ∈ ℂ, rk_ℂ [z E - A, B] = min ℓ (n + m)` iff
`ℓ ≠ n + m` (`IlchKirc21`, Proposition B.8). -/
theorem isGenericVS_dae_pencil_iff (𝕜 : Type*) [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) :
    IsGenericVS { S : DAETuple 𝕜 ℓ n m |
      ∀ z : ℂ, (daePencilComplex S.1 S.2.1 S.2.2 z).rank = min ℓ (n + m) } ↔ ℓ ≠ n + m := by
  refine ⟨fun h heq ↦ ?_, isGenericVS_dae_pencil_of_ne 𝕜 hℓ hn hm⟩
  have hrel := isRelGenericVS_univ_iff_isGenericVS.mpr h
  have hc := isRelGenericVS_univ_iff_isGenericVS.mpr (isGenericVS_dae_pencil_compl_of_eq 𝕜 hn heq)
  exact not_isRelGenericVS_of_compl ⟨(0, 0, 0), trivial⟩ hc hrel

end Papers.arxiv_2302_05156
