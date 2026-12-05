module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. R. Kschischang, F. Manganiello, A.
   Ravagnani, K. Savary, "External Codes for Multiple Unicast Networks via Interference
   Alignment", arXiv:2309.04431 (v1), https://arxiv.org/abs/2309.04431. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Papers.arxiv_2309_04431.ChannelModel

/-!
# Achievable Rate Regions, Fan-Out Sets, and Unambiguous External Codes

This module formalizes the core definitions and structural properties of Section 3 of F. R.
Kschischang, F. Manganiello, A. Ravagnani, and K. Savary,
*External Codes for Multiple Unicast Networks via Interference Alignment* (`arXiv:2309.04431v1`):

1. **`m`-external codes** (`LMUC.CodeOver`, `LMUC.ExternalCode`, Definition 9):
   Cartesian products `C = C₁ × ⋯ × Cₙ` with `C_i ⊆ 𝔽_{q^m}^{s_i}`.
2. **Fan-out sets and interference sets** (`LMUC.fanOutWord`, `LMUC.fanOut`,
   `LMUC.interferenceSet`, Definitions 10 and 11), together
   with Remark 12: `Fan_i(x, C) = x F_{i,i} + IS_i(C)` and
   `|Fan_i(x, C)| = |IS_i(C)|`.
3. **Unambiguous codes, decoders, and subcodes** (`LMUC.IsUnambiguous`, `LMUC.decoder`,
   `LMUC.IsUnambiguous.mono`, Definition 13 and Remark 14).
4. **Multi-shot and asymptotic achievable rate regions** (`logGrid`,
   `LMUC.achievableRateRegionShot`, `LMUC.achievableRateRegion`, Definition 15).
5. **Example 16** (`example16LMUC1`, `example16LMUC2`, `example16_rate_mem_L1`,
   `example16_rate_not_mem_L2`): two `3`-LMUCs on the network of Example 1 with distinct `1`-shot
   achievable rate regions (`(1, 2) ∈ ℛ₁(ℒ₁)` whereas `(1, 2) ∉ ℛ₁(ℒ₂)`).
6. **Monotonicity of `m`-shot achievable rates** (`LMUC.achievableRateRegionShot_mono`,
   Proposition 17).
-/

public section

namespace Papers.arxiv_2309_04431

open Matrix BigOperators
open scoped Papers.arxiv_2309_04431

namespace LMUC

variable {Fq : Type*} (L : LMUC Fq)

/-! ### 1. External Codes, Fan-Out Sets, and Interference Sets (Definitions 9–11, Remark 12) -/

/-- A code for `L` over an `Fq`-module `E` (specializing to `E = extField Fq m` for an
`m`-external code in Definition 9): a tuple of finite codebooks
`C_i ⊆ E^{s_i}` for `i ∈ {1, …, n}`, representing the Cartesian product `C = C₁ × ⋯ × Cₙ`. -/
abbrev CodeOver (E : Type*) :=
  ∀ i : Fin L.n, Finset (Fin (L.s i) → E)

/-- **Definition 9 (`\label{def:code}`, `FFAK.tex:545-552`)**: An **`m`-external code** (or
**`m`-code**) for a `q`-LMUC `ℒ = (n, s, t, F)` is a Cartesian product `C = C₁ × ⋯ × Cₙ` where
`C_i ⊆ 𝔽_{q^m}^{s_i}` for all `i ∈ {1, …, n}`. -/
abbrev ExternalCode [Field Fq] [Fintype Fq] (m : ℕ) :=
  L.CodeOver (extField Fq m)

/-- The Cartesian product `C₁ × ⋯ × Cₙ` as a `Finset` of full codeword tuples. -/
def codeCartesian {E : Type*} (C : L.CodeOver E) : Finset (∀ i : Fin L.n, Fin (L.s i) → E) :=
  Fintype.piFinset C

theorem codeCartesian_def {E : Type*} (C : L.CodeOver E) :
    L.codeCartesian C = Fintype.piFinset C := by
  rfl

@[simp]
theorem mem_codeCartesian_iff {E : Type*} (C : L.CodeOver E)
    (c : ∀ i : Fin L.n, Fin (L.s i) → E) :
    c ∈ L.codeCartesian C ↔ ∀ i, c i ∈ C i := by
  rw [codeCartesian_def]
  exact Fintype.mem_piFinset

section CodeOperations

variable [CommRing Fq] {E : Type*} [AddCommGroup E] [Module Fq E] [DecidableEq E]

/-- **Definition 10 (`\label{fan-out}`, `FFAK.tex:561-568`)**: The **`i`-th fan-out set**
`Fan_i(x, C)` of `x ∈ E^{s_i}` with respect to terminal `i` and code `C`:
`{π_i((x₁, …, x_{i-1}, x, x_{i+1}, …, xₙ) F) | x_j ∈ C_j for all j ≠ i}`. -/
def fanOutWord (C : L.CodeOver E) (i : Fin L.n) (x : Fin (L.s i) → E) :
    Finset (Fin (L.t i) → E) :=
  (Fintype.piFinset (Function.update C i {x})).image (fun z ↦ L.channelOutput z i)

theorem fanOutWord_def (C : L.CodeOver E) (i : Fin L.n) (x : Fin (L.s i) → E) :
    L.fanOutWord C i x =
      (Fintype.piFinset (Function.update C i {x})).image (fun z ↦ L.channelOutput z i) := by
  rfl

/-- **Definition 10 (`\label{fan-out}`, `FFAK.tex:567`)**: The **`i`-th fan-out set** of a code `C`
is `Fan_i(C) = ⋃_{x ∈ C_i} Fan_i(x, C) ⊆ E^{t_i}`. -/
def fanOut (C : L.CodeOver E) (i : Fin L.n) : Finset (Fin (L.t i) → E) :=
  (C i).biUnion (fun x ↦ L.fanOutWord C i x)

theorem fanOut_def (C : L.CodeOver E) (i : Fin L.n) :
    L.fanOut C i = (C i).biUnion (fun x ↦ L.fanOutWord C i x) := by
  rfl

@[simp]
theorem mem_fanOut_iff (C : L.CodeOver E) (i : Fin L.n) (y : Fin (L.t i) → E) :
    y ∈ L.fanOut C i ↔ ∃ x ∈ C i, y ∈ L.fanOutWord C i x := by
  rw [fanOut_def]
  exact Finset.mem_biUnion

/-- **Definition 11 (`\label{def:IS}`, `FFAK.tex:573-577`)**: The **interference set** of `C` at
terminal `T_i` is `IS_i(C) = Fan_i(0, C) = {∑_{j ≠ i} c_j F_{j,i} | c_j ∈ C_j}`. -/
def interferenceSet (C : L.CodeOver E) (i : Fin L.n) : Finset (Fin (L.t i) → E) :=
  L.fanOutWord C i 0

theorem interferenceSet_def (C : L.CodeOver E) (i : Fin L.n) :
    L.interferenceSet C i = L.fanOutWord C i 0 := by
  rfl

/-- Characterization of membership in `Fan_i(x, C)`. -/
theorem mem_fanOutWord_iff (C : L.CodeOver E) (i : Fin L.n)
    (x : Fin (L.s i) → E) (y : Fin (L.t i) → E) :
    y ∈ L.fanOutWord C i x ↔
      ∃ c : ∀ j : Fin L.n, Fin (L.s j) → E,
        c i = x ∧ (∀ j ≠ i, c j ∈ C j) ∧
          L.channelOutput c i = y := by
  simp only [fanOutWord, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, ?_, ?_, rfl⟩
    · simpa using hc i
    · intro j hj
      simpa [hj] using hc j
  · rintro ⟨c, hci, hcj, rfl⟩
    refine ⟨c, ?_, rfl⟩
    intro j
    by_cases hj : j = i
    · subst hj; simp [hci]
    · simp [hj, hcj j hj]

/-- Explicit sum characterization of `Fan_i(x, C)` via Equation (1). -/
theorem mem_fanOutWord_iff_sum (C : L.CodeOver E) (i : Fin L.n)
    (x : Fin (L.s i) → E) (y : Fin (L.t i) → E) :
    y ∈ L.fanOutWord C i x ↔
      ∃ c : ∀ j : Fin L.n, Fin (L.s j) → E,
        (∀ j ≠ i, c j ∈ C j) ∧
          actMatrix x (L.block i i) +
            ∑ j ∈ Finset.univ.erase i, actMatrix (c j) (L.block j i) = y := by
  rw [L.mem_fanOutWord_iff]
  constructor
  · rintro ⟨c, rfl, hcj, rfl⟩
    refine ⟨c, hcj, ?_⟩
    rw [← L.channelOutput_eq_self_add_sum_ne]
  · rintro ⟨c, hcj, rfl⟩
    refine ⟨Function.update c i x, by simp, ?_, ?_⟩
    · intro j hj
      simpa [hj] using hcj j hj
    · rw [L.channelOutput_eq_self_add_sum_ne]
      simp only [Function.update_self, add_right_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hne]

/-- **Definition 11 (`\label{def:IS}`, `FFAK.tex:576`)**:
`IS_i(C) = {∑_{j ≠ i} c_j F_{j,i} | c_j ∈ C_j}`. -/
theorem mem_interferenceSet_iff (C : L.CodeOver E) (i : Fin L.n) (y : Fin (L.t i) → E) :
    y ∈ L.interferenceSet C i ↔
      ∃ c : ∀ j : Fin L.n, Fin (L.s j) → E,
        (∀ j ≠ i, c j ∈ C j) ∧
          ∑ j ∈ Finset.univ.erase i, actMatrix (c j) (L.block j i) = y := by
  simp only [interferenceSet, L.mem_fanOutWord_iff_sum, actMatrix_zero, zero_add]

/-- **Remark 12, Equation (2) (`\label{e:fan_is}`, `FFAK.tex:581-583`)**:
`Fan_i(x, C) = x F_{i,i} + IS_i(C) = {x F_{i,i} + y | y ∈ IS_i(C)}`. -/
theorem fanOutWord_eq_translate_interferenceSet (C : L.CodeOver E) (i : Fin L.n)
    (x : Fin (L.s i) → E) :
    L.fanOutWord C i x =
      (L.interferenceSet C i).image (fun y ↦ actMatrix x (L.block i i) + y) := by
  ext z
  simp only [Finset.mem_image, L.mem_fanOutWord_iff_sum, L.mem_interferenceSet_iff]
  constructor
  · rintro ⟨c, hcj, rfl⟩
    exact ⟨_, ⟨c, hcj, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨c, hcj, rfl⟩, rfl⟩
    exact ⟨c, hcj, rfl⟩

/-- **Remark 12 (`FFAK.tex:585`)**: Since `Fan_i(x, C)` is a translate of `IS_i(C)`, they have the
same cardinality: `|Fan_i(x, C)| = |IS_i(C)|`. -/
theorem card_fanOutWord_eq_card_interferenceSet (C : L.CodeOver E) (i : Fin L.n)
    (x : Fin (L.s i) → E) :
    (L.fanOutWord C i x).card = (L.interferenceSet C i).card := by
  rw [L.fanOutWord_eq_translate_interferenceSet]
  exact Finset.card_image_of_injective _ (add_right_injective _)

/-- If `C' ⊆ C` componentwise, then `Fan_i(x, C') ⊆ Fan_i(x, C)`. -/
theorem fanOutWord_mono {C' C : L.CodeOver E} (h : ∀ j, C' j ⊆ C j)
    (i : Fin L.n) (x : Fin (L.s i) → E) :
    L.fanOutWord C' i x ⊆ L.fanOutWord C i x := by
  intro y hy
  rw [L.mem_fanOutWord_iff] at hy ⊢
  rcases hy with ⟨c, hci, hcj, rfl⟩
  exact ⟨c, hci, fun j hj ↦ h j (hcj j hj), rfl⟩

/-! ### 2. Unambiguous Codes, Decoders, and Subcodes (Definition 13, Remark 14) -/

/-- **Definition 13 (`\label{def:unamb}`, `FFAK.tex:592-597`)**: A code `C` is **unambiguous** for
`ℒ` if for all `i ∈ {1, …, n}` and all codewords `x₁, x₂ ∈ C_i` with `x₁ ≠ x₂`,
`Fan_i(x₁, C) ∩ Fan_i(x₂, C) = ∅`. -/
def IsUnambiguous (C : L.CodeOver E) : Prop :=
  ∀ i : Fin L.n, ∀ x₁ ∈ C i, ∀ x₂ ∈ C i,
    x₁ ≠ x₂ → Disjoint (L.fanOutWord C i x₁) (L.fanOutWord C i x₂)

/-- Decidability of `IsUnambiguous` for finite codes over a type with decidable equality. -/
instance instDecidableIsUnambiguous (C : L.CodeOver E) :
    Decidable (L.IsUnambiguous C) :=
  inferInstanceAs
    (Decidable (∀ i : Fin L.n, ∀ x₁ ∈ C i, ∀ x₂ ∈ C i,
      x₁ ≠ x₂ → Disjoint (L.fanOutWord C i x₁) (L.fanOutWord C i x₂)))

/-- Unfolding `IsUnambiguous` into pairwise disjointness of `Fan_i(x₁, C)` and `Fan_i(x₂, C)`. -/
theorem isUnambiguous_iff (C : L.CodeOver E) :
    L.IsUnambiguous C ↔
      ∀ (i : Fin L.n) ⦃x₁ x₂ : Fin (L.s i) → E⦄,
        x₁ ∈ C i → x₂ ∈ C i → x₁ ≠ x₂ →
          Disjoint (L.fanOutWord C i x₁) (L.fanOutWord C i x₂) :=
  ⟨fun h i x₁ x₂ hx₁ hx₂ hne ↦ h i x₁ hx₁ x₂ hx₂ hne,
   fun h i _ hx₁ _ hx₂ hne ↦ h i hx₁ hx₂ hne⟩

/-- For an unambiguous code `C`, `|Fan_i(C)| = ∑_{x ∈ C_i} |Fan_i(x, C)|`. -/
theorem IsUnambiguous.card_fanOut_eq_sum {C : L.CodeOver E} (hC : L.IsUnambiguous C)
    (i : Fin L.n) :
    (L.fanOut C i).card = ∑ x ∈ C i, (L.fanOutWord C i x).card :=
  Finset.card_biUnion (fun x₁ hx₁ x₂ hx₂ hne ↦ hC i x₁ hx₁ x₂ hx₂ hne)

/-- For an unambiguous code `C`, `|Fan_i(C)| = |C_i| · |IS_i(C)|`. -/
theorem IsUnambiguous.card_fanOut_eq_mul {C : L.CodeOver E} (hC : L.IsUnambiguous C)
    (i : Fin L.n) :
    (L.fanOut C i).card = (C i).card * (L.interferenceSet C i).card := by
  rw [hC.card_fanOut_eq_sum]
  simp [L.card_fanOutWord_eq_card_interferenceSet]

/-- **Decoder map (`FFAK.tex:600-605`)**: The `i`-th decoder `D_i : Fan_i(C) → E^{s_i}` sending
`v_i ∈ Fan_i(C)` to the unique codeword `x_i ∈ C_i` such that `v_i ∈ Fan_i(x_i, C)`. -/
noncomputable def decoder (C : L.CodeOver E) (i : Fin L.n)
    (v : {y // y ∈ L.fanOut C i}) : Fin (L.s i) → E :=
  (Finset.mem_biUnion.mp v.2).choose

/-- The decoded word `D_i(v_i)` belongs to `C_i` and satisfies `v_i ∈ Fan_i(D_i(v_i), C)`. -/
theorem decoder_spec (C : L.CodeOver E) (i : Fin L.n)
    (v : {y // y ∈ L.fanOut C i}) :
    L.decoder C i v ∈ C i ∧ v.1 ∈ L.fanOutWord C i (L.decoder C i v) :=
  (Finset.mem_biUnion.mp v.2).choose_spec

/-- **Unique decoding (`FFAK.tex:600-605`)**: When `C` is unambiguous, `D_i(v_i)` is the unique
element `x_i ∈ C_i` with `v_i ∈ Fan_i(x_i, C)`. -/
theorem IsUnambiguous.decoder_eq_of_mem {C : L.CodeOver E} (hC : L.IsUnambiguous C)
    (i : Fin L.n) (v : {y // y ∈ L.fanOut C i})
    {x : Fin (L.s i) → E} (hx : x ∈ C i) (hv : v.1 ∈ L.fanOutWord C i x) :
    L.decoder C i v = x := by
  have hspec := L.decoder_spec C i v
  by_contra hne
  have hdisj := hC i _ hspec.1 _ hx hne
  exact Finset.disjoint_left.mp hdisj hspec.2 hv

/-- If all other users transmit codewords `c j ∈ C j`, the received symbol `L.channelOutput c i`
belongs to `L.fanOutWord C i (c i)`. -/
theorem channelOutput_mem_fanOutWord (C : L.CodeOver E) (i : Fin L.n)
    {c : ∀ j : Fin L.n, Fin (L.s j) → E} (hc : ∀ j ≠ i, c j ∈ C j) :
    L.channelOutput c i ∈ L.fanOutWord C i (c i) :=
  (L.mem_fanOutWord_iff C i (c i) (L.channelOutput c i)).mpr ⟨c, rfl, hc, rfl⟩

/-- If every user transmits a codeword `c j ∈ C j`, the received symbol `L.channelOutput c i`
belongs to `L.fanOut C i`. -/
theorem channelOutput_mem_fanOut (C : L.CodeOver E) (i : Fin L.n)
    {c : ∀ j : Fin L.n, Fin (L.s j) → E} (hc : ∀ j, c j ∈ C j) :
    L.channelOutput c i ∈ L.fanOut C i :=
  (L.mem_fanOut_iff C i (L.channelOutput c i)).mpr
    ⟨c i, hc i, L.channelOutput_mem_fanOutWord C i fun j _ ↦ hc j⟩

/-- **Unique decoding on transmitted codeword tuples (`FFAK.tex:600-605`)**: When `C` is
unambiguous and every user transmits `c j ∈ C j`, `D_i(π_i(c F)) = c_i`. -/
theorem IsUnambiguous.decoder_channelOutput {C : L.CodeOver E} (hC : L.IsUnambiguous C)
    (i : Fin L.n) {c : ∀ j : Fin L.n, Fin (L.s j) → E} (hc : ∀ j, c j ∈ C j) :
    L.decoder C i ⟨L.channelOutput c i, L.channelOutput_mem_fanOut C i hc⟩ = c i :=
  hC.decoder_eq_of_mem L i _ (hc i) (L.channelOutput_mem_fanOutWord C i fun j _ ↦ hc j)

/-- **Remark 14 (`\label{rem:subcode}`, `FFAK.tex:607-613`)**: If `C` is an unambiguous code for
`ℒ` and `C' ⊆ C` componentwise, then `C'` is unambiguous as well. -/
theorem IsUnambiguous.mono {C' C : L.CodeOver E} (hC : L.IsUnambiguous C)
    (hsub : ∀ i, C' i ⊆ C i) : L.IsUnambiguous C' := by
  intro i x₁ hx₁ x₂ hx₂ hne
  exact (hC i x₁ (hsub i hx₁) x₂ (hsub i hx₂) hne).mono
    (L.fanOutWord_mono hsub i x₁) (L.fanOutWord_mono hsub i x₂)

end CodeOperations

/-! ### 3. Transport of Codes Across `𝔽_q`-Linear Equivalences -/

section MapEquiv

variable [CommRing Fq] {E E' : Type*} [AddCommGroup E] [Module Fq E]
  [AddCommGroup E'] [Module Fq E']

/-- Coordinatewise embedding `(α → E) ↪ (α → E')` induced by an `Fq`-linear equivalence
`φ : E ≃ₗ[Fq] E'`. -/
def compEmbedding {α : Type*} (φ : E ≃ₗ[Fq] E') : (α → E) ↪ (α → E') where
  toFun v := φ ∘ v
  inj' := fun _u _v h ↦ funext fun a ↦ φ.injective (congrFun h a)

@[simp]
theorem compEmbedding_apply {α : Type*} (φ : E ≃ₗ[Fq] E') (v : α → E) :
    compEmbedding φ v = φ ∘ v := by
  rfl

/-- Pushforward of a code `C : L.CodeOver E` along an `Fq`-linear equivalence `φ : E ≃ₗ[Fq] E'`. -/
def CodeOver.mapEquiv (φ : E ≃ₗ[Fq] E') (C : L.CodeOver E) : L.CodeOver E' :=
  fun i ↦ (C i).map (compEmbedding φ)

@[simp]
theorem CodeOver.card_mapEquiv (φ : E ≃ₗ[Fq] E') (C : L.CodeOver E) (i : Fin L.n) :
    (CodeOver.mapEquiv L φ C i).card = (C i).card :=
  Finset.card_map _

@[simp]
theorem CodeOver.nonempty_mapEquiv (φ : E ≃ₗ[Fq] E') (C : L.CodeOver E) (i : Fin L.n) :
    (CodeOver.mapEquiv L φ C i).Nonempty ↔ (C i).Nonempty :=
  Finset.map_nonempty

@[simp]
theorem CodeOver.mem_mapEquiv_iff (φ : E ≃ₗ[Fq] E') (C : L.CodeOver E) (i : Fin L.n)
    (v : Fin (L.s i) → E') :
    v ∈ CodeOver.mapEquiv L φ C i ↔ (φ.symm ∘ v) ∈ C i := by
  simp only [CodeOver.mapEquiv, Finset.mem_map, compEmbedding_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hcomp : (φ.symm ∘ (φ ∘ u)) = u := funext fun a ↦ φ.symm_apply_apply (u a)
    rwa [hcomp]
  · intro hv
    refine ⟨φ.symm ∘ v, hv, ?_⟩
    exact funext fun a ↦ φ.apply_symm_apply (v a)

/-- `L.channelOutput` commutes coordinatewise with any `Fq`-linear equivalence `φ : E ≃ₗ[Fq] E'`. -/
theorem comp_channelOutput_equiv (φ : E ≃ₗ[Fq] E')
    (c : ∀ j : Fin L.n, Fin (L.s j) → E) (i : Fin L.n) :
    φ ∘ L.channelOutput c i = L.channelOutput (fun j ↦ φ ∘ c j) i := by
  ext b
  simp [L.channelOutput_eq_sum, actMatrix_apply]

/-- Fan-out sets commute with `CodeOver.mapEquiv φ`. -/
theorem fanOutWord_mapEquiv [DecidableEq E] [DecidableEq E']
    (φ : E ≃ₗ[Fq] E') (C : L.CodeOver E)
    (i : Fin L.n) (x : Fin (L.s i) → E) :
    L.fanOutWord (CodeOver.mapEquiv L φ C) i (φ ∘ x) =
      (L.fanOutWord C i x).map (compEmbedding φ) := by
  ext y'
  simp only [L.mem_fanOutWord_iff, CodeOver.mem_mapEquiv_iff, Finset.mem_map, compEmbedding_apply]
  constructor
  · rintro ⟨c', hc'i, hc'j, rfl⟩
    refine ⟨L.channelOutput (fun j ↦ φ.symm ∘ c' j) i, ⟨fun j ↦ φ.symm ∘ c' j, ?_, hc'j, rfl⟩, ?_⟩
    · dsimp only
      rw [hc'i]
      exact funext fun a ↦ φ.symm_apply_apply (x a)
    · rw [L.comp_channelOutput_equiv φ]
      congr 1; ext j a; exact φ.apply_symm_apply (c' j a)
  · rintro ⟨y, ⟨c, rfl, hcj, rfl⟩, rfl⟩
    refine ⟨fun j ↦ φ ∘ c j, rfl, ?_, ?_⟩
    · intro j hj
      have hcomp : (φ.symm ∘ (φ ∘ c j)) = c j := funext fun a ↦ φ.symm_apply_apply (c j a)
      rw [hcomp]
      exact hcj j hj
    · exact (L.comp_channelOutput_equiv φ c i).symm

/-- `CodeOver.mapEquiv` preserves unambiguity. -/
theorem IsUnambiguous.mapEquiv [DecidableEq E] [DecidableEq E']
    (φ : E ≃ₗ[Fq] E') {C : L.CodeOver E}
    (hC : L.IsUnambiguous C) : L.IsUnambiguous (CodeOver.mapEquiv L φ C) := by
  intro i x₁' hx₁' x₂' hx₂' hne
  simp only [CodeOver.mapEquiv, Finset.mem_map, compEmbedding_apply] at hx₁' hx₂'
  rcases hx₁' with ⟨x₁, hx₁, rfl⟩
  rcases hx₂' with ⟨x₂, hx₂, rfl⟩
  have hne' : x₁ ≠ x₂ := fun h ↦ hne (congrArg (fun u ↦ φ ∘ u) h)
  rw [L.fanOutWord_mapEquiv φ C i x₁, L.fanOutWord_mapEquiv φ C i x₂]
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  simp only [Finset.mem_map] at hy₁ hy₂
  rcases hy₁ with ⟨z₁, hz₁, rfl⟩
  rcases hy₂ with ⟨z₂, hz₂, heq⟩
  have hz : z₁ = z₂ := (compEmbedding φ).injective heq.symm
  subst hz
  exact Finset.disjoint_left.mp (hC i x₁ hx₁ x₂ hx₂ hne') hz₁ hz₂

end MapEquiv

end LMUC

/-! ### 4. Achievable Rate Regions (Definition 15) and Monotonicity (Proposition 17) -/

/-- For any finite field `Fq`, `extField Fq 1` is `Fq`-linearly isomorphic to `Fq`. -/
noncomputable def extFieldOneEquiv (Fq : Type*) [Field Fq] [Fintype Fq] :
    Fq ≃ₗ[Fq] extField Fq 1 :=
  LinearEquiv.ofFinrankEq Fq (extField Fq 1) (by simp)

/-- The logarithmic grid `log_{q^m}(ℕ^n) = {(log_{q^m}(u₁), …, log_{q^m}(uₙ)) | (u₁, …, uₙ) ∈ ℕ^n}`
(`FFAK.tex:617`, where `ℕ = {1, 2, …}` denotes the set of positive integers as fixed on
`FFAK.tex:218`). -/
def logGrid (q n m : ℕ) : Set (Fin n → ℝ) :=
  {α | ∃ u : Fin n → ℕ, (∀ i, 1 ≤ u i) ∧
    ∀ i, α i = Real.logb ((q : ℝ) ^ m) (u i : ℝ)}

theorem logGrid_def (q n m : ℕ) :
    logGrid q n m = {α | ∃ u : Fin n → ℕ, (∀ i, 1 ≤ u i) ∧
      ∀ i, α i = Real.logb ((q : ℝ) ^ m) (u i : ℝ)} := by
  rfl

@[simp]
theorem mem_logGrid_iff (q n m : ℕ) (α : Fin n → ℝ) :
    α ∈ logGrid q n m ↔
      ∃ u : Fin n → ℕ, (∀ i, 1 ≤ u i) ∧
        ∀ i, α i = Real.logb ((q : ℝ) ^ m) (u i : ℝ) := by
  rfl

namespace LMUC

variable {Fq : Type*} [Field Fq] [Fintype Fq] (L : LMUC Fq)

/-- **Definition 15 (`\label{def:multi_achievability}`, `FFAK.tex:621-626`)**: The **`m`-shot
achievable rate region** `ℛ_m(ℒ)` of a `q`-LMUC `ℒ`:
`{α ∈ log_{q^m}(ℕ^n) | ∃ C = C₁ × ⋯ × Cₙ unambiguous m-code for ℒ with log_{q^m}(|C_i|) = α_i}`. -/
def achievableRateRegionShot (m : ℕ) : Set (Fin L.n → ℝ) :=
  {α | ∃ C : L.ExternalCode m, L.IsUnambiguous C ∧ (∀ i, (C i).Nonempty) ∧
    ∀ i, α i = Real.logb ((Fintype.card Fq : ℝ) ^ m) ((C i).card : ℝ)}

theorem achievableRateRegionShot_def (m : ℕ) :
    L.achievableRateRegionShot m =
      {α | ∃ C : L.ExternalCode m, L.IsUnambiguous C ∧ (∀ i, (C i).Nonempty) ∧
        ∀ i, α i = Real.logb ((Fintype.card Fq : ℝ) ^ m) ((C i).card : ℝ)} := by
  rfl

theorem mem_achievableRateRegionShot_iff (m : ℕ) (α : Fin L.n → ℝ) :
    α ∈ L.achievableRateRegionShot m ↔
      ∃ C : L.ExternalCode m, L.IsUnambiguous C ∧ (∀ i, (C i).Nonempty) ∧
        ∀ i, α i = Real.logb ((Fintype.card Fq : ℝ) ^ m) ((C i).card : ℝ) := by
  rfl

/-- **Definition 15 (`\label{def:multi_achievability}`, `FFAK.tex:627-630`)**: The **achievable
rate region** `ℛ(ℒ) = cl(⋃_{m ≥ 1} ℛ_m(ℒ))` of a `q`-LMUC `ℒ`, where the closure is taken in the
Euclidean topology on `ℝ^n`. -/
def achievableRateRegion : Set (Fin L.n → ℝ) :=
  closure (⋃ (m : ℕ) (_ : 1 ≤ m), L.achievableRateRegionShot m)

theorem achievableRateRegion_def :
    L.achievableRateRegion = closure (⋃ (m : ℕ) (_ : 1 ≤ m), L.achievableRateRegionShot m) := by
  rfl

/-- Every `m`-shot achievable rate belongs to `log_{q^m}(ℕ^n)`. -/
theorem achievableRateRegionShot_subset_logGrid (m : ℕ) :
    L.achievableRateRegionShot m ⊆ logGrid (Fintype.card Fq) L.n m := by
  rintro α ⟨C, _, hne, hα⟩
  exact ⟨fun i ↦ (C i).card, fun i ↦ Finset.Nonempty.card_pos (hne i), hα⟩

/-- For `m ≥ 1`, `(Fintype.card Fq : ℝ) ^ m > 1`. -/
theorem one_lt_card_pow {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) < (Fintype.card Fq : ℝ) ^ m := by
  have hq : (1 : ℝ) < (Fintype.card Fq : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  exact one_lt_pow₀ hq (Nat.ne_of_gt hm)

/-- Every `m`-shot achievable rate tuple is componentwise non-negative (`ℛ_m(ℒ) ⊆ ℝ_{≥ 0}^n`,
`FFAK.tex:625`). -/
theorem achievableRateRegionShot_nonneg {m : ℕ} (hm : 1 ≤ m)
    {α : Fin L.n → ℝ} (hα : α ∈ L.achievableRateRegionShot m) (i : Fin L.n) :
    0 ≤ α i := by
  rcases hα with ⟨C, _, hne, hα⟩
  rw [hα i]
  apply Real.logb_nonneg (one_lt_card_pow (Fq := Fq) hm)
  exact_mod_cast Finset.Nonempty.card_pos (hne i)

/-- Every `m`-shot achievable rate region (for `m ≥ 1`) is contained in `ℛ(ℒ)`. -/
theorem achievableRateRegionShot_subset_achievableRateRegion {m : ℕ} (hm : 1 ≤ m) :
    L.achievableRateRegionShot m ⊆ L.achievableRateRegion :=
  (Set.subset_iUnion₂ (s := fun m _ ↦ L.achievableRateRegionShot m) m hm).trans subset_closure

/-- The zero rate vector `0` belongs to `ℛ_m(ℒ)` for every `m : ℕ`
(via the trivial singleton code). -/
theorem zero_mem_achievableRateRegionShot (m : ℕ) :
    (0 : Fin L.n → ℝ) ∈ L.achievableRateRegionShot m := by
  refine ⟨fun _ ↦ {0}, ?_, fun _ ↦ Finset.singleton_nonempty 0, fun i ↦ ?_⟩
  · rw [L.isUnambiguous_iff]
    intro i x₁ x₂ hx₁ hx₂ hne
    rw [Finset.mem_singleton] at hx₁ hx₂
    exact False.elim (hne (hx₁.trans hx₂.symm))
  · simp

/-- The zero rate vector `0` belongs to the achievable rate region `ℛ(ℒ)`. -/
theorem zero_mem_achievableRateRegion : (0 : Fin L.n → ℝ) ∈ L.achievableRateRegion :=
  L.achievableRateRegionShot_subset_achievableRateRegion le_rfl
    (L.zero_mem_achievableRateRegionShot 1)

/-- Every asymptotic achievable rate tuple is componentwise non-negative (`ℛ(ℒ) ⊆ ℝ_{≥ 0}^n`). -/
theorem achievableRateRegion_nonneg {α : Fin L.n → ℝ}
    (hα : α ∈ L.achievableRateRegion) (i : Fin L.n) :
    0 ≤ α i := by
  have hclosed : IsClosed {β : Fin L.n → ℝ | 0 ≤ β i} :=
    isClosed_le continuous_const (continuous_apply i)
  refine closure_minimal (fun β hβ ↦ ?_) hclosed hα
  rcases Set.mem_iUnion₂.mp hβ with ⟨m, hm, hβm⟩
  exact L.achievableRateRegionShot_nonneg hm hβm i

/-- Characterization of `1`-shot achievable rates via codes directly over `Fq`. -/
theorem mem_achievableRateRegionShot_one_iff [DecidableEq Fq] (α : Fin L.n → ℝ) :
    α ∈ L.achievableRateRegionShot 1 ↔
      ∃ C : L.CodeOver Fq, L.IsUnambiguous C ∧ (∀ i, (C i).Nonempty) ∧
        ∀ i, α i = Real.logb (Fintype.card Fq : ℝ) ((C i).card : ℝ) := by
  simp only [achievableRateRegionShot, pow_one]
  constructor
  · rintro ⟨C, hC, hne, hα⟩
    refine ⟨CodeOver.mapEquiv L (extFieldOneEquiv Fq).symm C,
      hC.mapEquiv L (extFieldOneEquiv Fq).symm, ?_, ?_⟩
    · intro i; rw [CodeOver.nonempty_mapEquiv]; exact hne i
    · intro i; rw [CodeOver.card_mapEquiv]; exact hα i
  · rintro ⟨C, hC, hne, hα⟩
    refine ⟨CodeOver.mapEquiv L (extFieldOneEquiv Fq) C,
      hC.mapEquiv L (extFieldOneEquiv Fq), ?_, ?_⟩
    · intro i; rw [CodeOver.nonempty_mapEquiv]; exact hne i
    · intro i; rw [CodeOver.card_mapEquiv]; exact hα i

/-- **Proposition 17 (`FFAK.tex:652-665`)**: Let `ℒ` be a `q`-LMUC and `m ≥ 1`. If
`(α₁, …, αₙ) ∈ ℛ_m(ℒ)` and `(β₁, …, βₙ) ∈ log_{q^m}(ℕ^n)` satisfies `β_i ≤ α_i` for all
`i ∈ {1, …, n}`, then `(β₁, …, βₙ) ∈ ℛ_m(ℒ)`. -/
theorem achievableRateRegionShot_mono {m : ℕ} (hm : 1 ≤ m)
    {α β : Fin L.n → ℝ} (hα : α ∈ L.achievableRateRegionShot m)
    (hβ : β ∈ logGrid (Fintype.card Fq) L.n m) (hle : ∀ i, β i ≤ α i) :
    β ∈ L.achievableRateRegionShot m := by
  rcases hα with ⟨C, hC, hne, hα_eq⟩
  rcases hβ with ⟨u, hu_pos, hβ_eq⟩
  have hb : (1 : ℝ) < (Fintype.card Fq : ℝ) ^ m := one_lt_card_pow (Fq := Fq) hm
  have hu_le : ∀ i, u i ≤ (C i).card := by
    intro i
    have hlog_le : Real.logb ((Fintype.card Fq : ℝ) ^ m) (u i : ℝ) ≤
        Real.logb ((Fintype.card Fq : ℝ) ^ m) ((C i).card : ℝ) := by
      rw [← hβ_eq i, ← hα_eq i]
      exact hle i
    have hu_r : (0 : ℝ) < (u i : ℝ) := Nat.cast_pos.mpr (hu_pos i)
    have hcard_pos : (0 : ℝ) < ((C i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne i))
    by_contra hnot
    have hlt_n : (C i).card < u i := Nat.lt_of_not_ge hnot
    have hlt_r : ((C i).card : ℝ) < (u i : ℝ) := Nat.cast_lt.mpr hlt_n
    have hstrict := (Real.strictMonoOn_logb hb)
      (Set.mem_Ioi.mpr hcard_pos) (Set.mem_Ioi.mpr hu_r) hlt_r
    exact not_lt_of_ge hlog_le hstrict
  have hex : ∀ i, ∃ D : Finset (Fin (L.s i) → extField Fq m),
      D ⊆ C i ∧ D.card = u i :=
    fun i ↦ Finset.exists_subset_card_eq (hu_le i)
  choose D hD_sub hD_card using hex
  refine ⟨D, hC.mono L hD_sub, ?_, ?_⟩
  · intro i
    rw [← Finset.card_pos, hD_card i]
    exact hu_pos i
  · intro i
    rw [hD_card i, hβ_eq i]

end LMUC

/-! ### 5. Example 16: Distinct `1`-Shot Rate Regions on the Same Network (`FFAK.tex:636-646`) -/

/-- **Example 16 (`FFAK.tex:637-639`)**: First `3`-LMUC `ℒ₁ = (2, (2, 2), (2, 2), F₁)` induced by
Example 4 (`ℱ₁`). -/
abbrev example16LMUC1 : LMUC (ZMod 3) :=
  LMUC.ofBlocks 2 (by decide) (fun _ ↦ 2) (fun _ ↦ 2)
    (fun _ ↦ by decide)
    (fun _ ↦ by decide)
    (fun i j ↦
      match i, j with
      | 0, 0 => Matrix.of ![![1, 0], ![0, 1]]
      | 0, 1 => Matrix.of ![![0, 0], ![0, 0]]
      | 1, 0 => Matrix.of ![![1, 1], ![1, 1]]
      | 1, 1 => Matrix.of ![![1, 0], ![0, 1]])

/-- **Example 16 (`FFAK.tex:639-641`)**: Second `3`-LMUC `ℒ₂ = (2, (2, 2), (2, 2), F₂)` induced by
Example 4 (`ℱ₂`). -/
abbrev example16LMUC2 : LMUC (ZMod 3) :=
  LMUC.ofBlocks 2 (by decide) (fun _ ↦ 2) (fun _ ↦ 2)
    (fun _ ↦ by decide)
    (fun _ ↦ by decide)
    (fun i j ↦
      match i, j with
      | 0, 0 => Matrix.of ![![1, 0], ![0, 1]]
      | 0, 1 => Matrix.of ![![0, 0], ![0, 0]]
      | 1, 0 => Matrix.of ![![1, 1], ![1, 2]]
      | 1, 1 => Matrix.of ![![1, 0], ![0, 1]])

/-- **Example 16 (`FFAK.tex:642`)**: The `1`-code `⟨(1, 2)⟩_{𝔽_3} × 𝔽_3^2` for `ℒ₁`. -/
def example16Code1 : example16LMUC1.CodeOver (ZMod 3) :=
  fun i ↦
    if i = 0 then {![0, 0], ![1, 2], ![2, 1]} else Finset.univ

/-- Helper evaluating `example16LMUC1.channelOutput` on concrete 2-user inputs. -/
theorem example16LMUC1_channelOutput_eq
    (c : ∀ j : Fin example16LMUC1.n, Fin (example16LMUC1.s j) → ZMod 3) :
    example16LMUC1.channelOutput c 0 0 = c 0 0 + (c 1 0 + c 1 1) ∧
    example16LMUC1.channelOutput c 0 1 = c 0 1 + (c 1 0 + c 1 1) ∧
    example16LMUC1.channelOutput c 1 0 = c 1 0 ∧
    example16LMUC1.channelOutput c 1 1 = c 1 1 := by
  revert c
  decide

/-- The `1`-code `⟨(1, 2)⟩_{𝔽_3} × 𝔽_3^2` is unambiguous for `ℒ₁`. -/
theorem example16Code1_isUnambiguous : example16LMUC1.IsUnambiguous example16Code1 := by
  intro i x₁ hx₁ x₂ hx₂ hne
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [LMUC.mem_fanOutWord_iff] at hy₁ hy₂
  rcases hy₁ with ⟨c₁, rfl, _, rfl⟩
  rcases hy₂ with ⟨c₂, rfl, _, hy⟩
  apply hne
  have hc₁ := example16LMUC1_channelOutput_eq c₁
  have hc₂ := example16LMUC1_channelOutput_eq c₂
  fin_cases i
  · have h0 : example16LMUC1.channelOutput c₂ 0 0 =
        example16LMUC1.channelOutput c₁ 0 0 := congrFun hy 0
    have h1 : example16LMUC1.channelOutput c₂ 0 1 =
        example16LMUC1.channelOutput c₁ 0 1 := congrFun hy 1
    rw [hc₁.1, hc₂.1] at h0
    rw [hc₁.2.1, hc₂.2.1] at h1
    have hdiff : c₁ 0 0 - c₁ 0 1 = c₂ 0 0 - c₂ 0 1 := by
      linear_combination -h0 + h1
    let u₁ : Fin 2 → ZMod 3 := c₁ 0
    let u₂ : Fin 2 → ZMod 3 := c₂ 0
    have hu₁ : u₁ ∈ ({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ZMod 3)) := hx₁
    have hu₂ : u₂ ∈ ({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ZMod 3)) := hx₂
    have hdu : u₁ 0 - u₁ 1 = u₂ 0 - u₂ 1 := hdiff
    change u₁ = u₂
    revert hu₁ hu₂ hdu
    generalize u₁ = v₁
    generalize u₂ = v₂
    revert v₁ v₂
    decide
  · ext b
    have hb : example16LMUC1.channelOutput c₂ 1 b =
        example16LMUC1.channelOutput c₁ 1 b := congrFun hy b
    fin_cases b
    · change example16LMUC1.channelOutput c₂ 1 0 = example16LMUC1.channelOutput c₁ 1 0 at hb
      rw [hc₁.2.2.1, hc₂.2.2.1] at hb
      exact hb.symm
    · change example16LMUC1.channelOutput c₂ 1 1 = example16LMUC1.channelOutput c₁ 1 1 at hb
      rw [hc₁.2.2.2, hc₂.2.2.2] at hb
      exact hb.symm

/-- **Example 16 (`FFAK.tex:642`)**: `(1, 2) ∈ ℛ₁(ℒ₁)`. -/
theorem example16_rate_mem_L1 :
    (![(1 : ℝ), 2] : Fin example16LMUC1.n → ℝ) ∈ example16LMUC1.achievableRateRegionShot 1 := by
  refine (example16LMUC1.mem_achievableRateRegionShot_one_iff _).mpr
    ⟨example16Code1, example16Code1_isUnambiguous, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨![0, 0], by decide⟩
    · exact ⟨![0, 0], Finset.mem_univ _⟩
  · intro i
    have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
    fin_cases i
    · have hc0 : (example16Code1 0).card = 3 := by decide
      change (1 : ℝ) = Real.logb (Fintype.card (ZMod 3) : ℝ) ((example16Code1 0).card : ℝ)
      rw [hc0, hcard]
      simp
    · have hc1 : (example16Code1 1).card = 9 := by decide
      change (2 : ℝ) = Real.logb (Fintype.card (ZMod 3) : ℝ) ((example16Code1 1).card : ℝ)
      rw [hc1, hcard]
      have h9 : ((9 : ℕ) : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h9]
      simpa using (Real.logb_rpow (b := 3) (x := 2) (by norm_num) (by norm_num)).symm

/-- Explicit inverse witness for `F_{2,1} = ((1, 1), (1, 2))` in `example16LMUC2`. -/
def example16LMUC2InvInput (y : Fin 2 → ZMod 3) :
    ∀ j : Fin example16LMUC2.n, Fin (example16LMUC2.s j) → ZMod 3 :=
  fun _ ↦ ![2 * y 0 - y 1, y 1 - y 0]

/-- In `example16LMUC2`, `F_{2,1} = ((1, 1), (1, 2))` maps `example16LMUC2InvInput y` to `y`. -/
theorem example16LMUC2_surjective_F21 (y : Fin 2 → ZMod 3) :
    (∑ j ∈ Finset.univ.erase (0 : Fin example16LMUC2.n),
      LMUC.actMatrix (example16LMUC2InvInput y j) (example16LMUC2.block j 0)) = y := by
  revert y
  decide

/-- In `example16LMUC2`, when `C₂ = 𝔽_3^2`, the interference set `IS₁(C)` equals all of `𝔽_3^2`
(cardinality `9`), because `F_{2,1} = ((1, 1), (1, 2))` is invertible over `𝔽_3`. -/
theorem example16_card_interferenceSet_L2 (C : example16LMUC2.CodeOver (ZMod 3))
    (hC1 : C 1 = Finset.univ) :
    (example16LMUC2.interferenceSet C 0).card = 9 := by
  have huniv : example16LMUC2.interferenceSet C 0 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    rw [LMUC.mem_interferenceSet_iff]
    refine ⟨example16LMUC2InvInput y, ?_, example16LMUC2_surjective_F21 y⟩
    intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · change example16LMUC2InvInput y 1 ∈ C 1
      rw [hC1]
      exact Finset.mem_univ _
  rw [huniv]
  decide

/-- **Example 16 (`FFAK.tex:644`)**: For `example16LMUC2`, any unambiguous `1`-code `C` with
`C₂ = 𝔽_3^2` satisfies `|C₁| ≤ 1`. -/
theorem example16_card_zero_le_one_of_eq_univ (C : example16LMUC2.CodeOver (ZMod 3))
    (hC : example16LMUC2.IsUnambiguous C) (hC1 : C 1 = Finset.univ) :
    (C 0).card ≤ 1 := by
  have his : (example16LMUC2.interferenceSet C 0).card = 9 :=
    example16_card_interferenceSet_L2 C hC1
  have hfan : (example16LMUC2.fanOut C 0).card = (C 0).card * 9 := by
    rw [hC.card_fanOut_eq_mul, his]
  have hfan_le : (example16LMUC2.fanOut C 0).card ≤ 9 := by
    have : Fintype.card (Fin (example16LMUC2.t 0) → ZMod 3) = 9 := by decide
    calc (example16LMUC2.fanOut C 0).card
        ≤ Fintype.card (Fin (example16LMUC2.t 0) → ZMod 3) := Finset.card_le_univ _
      _ = 9 := this
  omega

/-- **Example 16 (`FFAK.tex:642-645`)**: `(1, 2) ∉ ℛ₁(ℒ₂)`. -/
theorem example16_rate_not_mem_L2 :
    (![(1 : ℝ), 2] : Fin example16LMUC2.n → ℝ) ∉ example16LMUC2.achievableRateRegionShot 1 := by
  intro hmem
  rcases (example16LMUC2.mem_achievableRateRegionShot_one_iff _).mp hmem with ⟨C, hC, hne, hα⟩
  have hcard3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have h0 : (1 : ℝ) = Real.logb 3 ((C 0).card : ℝ) := by
    simpa [hcard3] using hα 0
  have h1 : (2 : ℝ) = Real.logb 3 ((C 1).card : ℝ) := by
    simpa [hcard3] using hα 1
  have hc0 : (C 0).card = 3 := by
    have hpow := congrArg (fun x : ℝ ↦ (3 : ℝ) ^ x) h0.symm
    have hpos : (0 : ℝ) < ((C 0).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne 0))
    dsimp only at hpow
    rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) hpos,
      Real.rpow_one] at hpow
    exact_mod_cast hpow
  have hc1 : (C 1).card = 9 := by
    have hpow := congrArg (fun x : ℝ ↦ (3 : ℝ) ^ x) h1.symm
    have hpos : (0 : ℝ) < ((C 1).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne 1))
    dsimp only at hpow
    rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) hpos] at hpow
    have h32 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
    rw [h32] at hpow
    exact_mod_cast hpow
  have hC1_univ : C 1 = Finset.univ := by
    apply Finset.eq_univ_of_card
    have : Fintype.card (Fin (example16LMUC2.s 1) → ZMod 3) = 9 := by decide
    omega
  have hc0_le := example16_card_zero_le_one_of_eq_univ C hC hC1_univ
  omega

/-- **Example 16 (`FFAK.tex:636-646`)**: `example16LMUC1` and `example16LMUC2` have distinct
`1`-shot achievable rate regions (`ℛ₁(ℒ₁) ≠ ℛ₁(ℒ₂)`). -/
theorem example16_achievableRateRegionShot_ne :
    example16LMUC1.achievableRateRegionShot 1 ≠ example16LMUC2.achievableRateRegionShot 1 := by
  intro heq
  have h1 : (![(1 : ℝ), 2] : Fin example16LMUC1.n → ℝ) ∈
      example16LMUC1.achievableRateRegionShot 1 :=
    example16_rate_mem_L1
  rw [heq] at h1
  exact example16_rate_not_mem_L2 h1

end Papers.arxiv_2309_04431
