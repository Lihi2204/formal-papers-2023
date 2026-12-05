module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cibele Cristina Trinca, Reginaldo Palazzo
   Jr., Ricardo Augusto Watanabe, Clarice Dias de Albuquerque, José Carmelo Interlando, Antônio
   Aparecido de Andrade, "New Three and Four-Dimensional Toric and Burst-Error-Correcting
   Quantum Codes", arXiv:2307.06241 (v1), https://arxiv.org/abs/2307.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.ToricCode
public import Papers.arxiv_2307_06241.ThreeDimCode
public import Papers.arxiv_2307_06241.ThreeDimDistance
public import Papers.arxiv_2307_06241.FourDimCode
public import Papers.arxiv_2307_06241.FourDimDistance
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three and Four-Dimensional Quantum Burst-Error-Correcting Codes (Theorem 5)

This module formalizes Section 6 (`Theorem 5`) of Trinca, Palazzo, Watanabe, de Albuquerque,
Interlando, and de Andrade, *New Three and Four-Dimensional Toric and Burst-Error-Correcting
Quantum Codes* (`arXiv:2307.06241v1`), under standard Lean axioms (see
`Papers.arxiv_2307_06241.CodeComparisons` for CSS Hilbert-space dimensions and Tables 1–2):

1. **3D Quantum Interleaved Code `[[1029, 147, t_i = 7]]`**:
   `interleavedToricCode3D` (`49`-fold interleaving of `quotientToricCode3D`), its commutativity
   and logical dimension `147 = 3 * 7^2`, the interleaving bijection
   `interleaveEquiv3D : Fin 49 × (Fin 3 × QuotientTorus3) ≃ Fin 3 × (Fin 3 → ZMod 7)`, the
   block-isolation property `interleaveEquiv3D_block_injective_on_heptacube`, a concrete
   weight-`7` Lee-sphere burst `leeBurst3D` with nonzero `X`- and `Z`-syndromes
   (`leeBurst3D_xSyndrome_ne_zero`, `leeBurst3D_zSyndrome_ne_zero`), and decoupled CSS burst-error
   correction (`xBurst_correctable_interleavedToricCode3D`,
   `zBurst_correctable_interleavedToricCode3D`, `burst_correctable_interleavedToricCode3D`).
2. **4D Quantum Interleaved Code `[[39366, 4374, t_i = 9]]`**:
   `interleavedToricCode4D` (`729`-fold interleaving of `quotientToricCode4D`), its commutativity
   and logical dimension `4374 = 6 * 9^3`, the interleaving bijection `interleaveEquiv4D`,
   `interleaveEquiv4D_block_injective_on_leeSphere4`, a concrete weight-`9` Lee-sphere burst
   `leeBurst4D` with nonzero `X`- and `Z`-syndromes (`leeBurst4D_xSyndrome_ne_zero`,
   `leeBurst4D_zSyndrome_ne_zero`), and decoupled CSS burst-error correction
   (`xBurst_correctable_interleavedToricCode4D`, `zBurst_correctable_interleavedToricCode4D`,
   `burst_correctable_interleavedToricCode4D`).

## Main declarations

* `blockEquiv49`, `interleavedToricCode3D`, `interleavedToricCode3D_def`,
  `commutes_interleavedToricCode3D`, `card_interleavedToricCode3D_qubits`,
  `logicalDim_interleavedToricCode3D`, `interleaveEquiv3D`, `interleaveEquiv3D_apply`,
  `interleaveEquiv3D_block_injective_on_heptacube`, `leeBurst3D`, `hammingNorm_leeBurst3D`,
  `leeBurst3D_xSyndrome_ne_zero`, `leeBurst3D_zSyndrome_ne_zero`,
  `xBurst_correctable_interleavedToricCode3D`, `zBurst_correctable_interleavedToricCode3D`,
  `burst_correctable_interleavedToricCode3D`: 3D interleaved `[[1029, 147, t_i = 7]]` code.
* `blockEquiv729`, `interleavedToricCode4D`, `interleavedToricCode4D_def`,
  `commutes_interleavedToricCode4D`, `card_interleavedToricCode4D_qubits`,
  `logicalDim_interleavedToricCode4D`, `interleaveEquiv4D`, `interleaveEquiv4D_apply`,
  `interleaveEquiv4D_block_injective_on_leeSphere4`, `leeBurst4D`, `hammingNorm_leeBurst4D`,
  `leeBurst4D_xSyndrome_ne_zero`, `leeBurst4D_zSyndrome_ne_zero`,
  `xBurst_correctable_interleavedToricCode4D`, `zBurst_correctable_interleavedToricCode4D`,
  `burst_correctable_interleavedToricCode4D`: 4D interleaved `[[39366, 4374, t_i = 9]]` code.

## Source correspondence

* `Artigo_Quantum_Preprint.tex` (`arXiv:2307.06241v1`):
  * Section 6 (Theorem 5, lines 311–335): `interleavedToricCode3D`, `interleaveEquiv3D`,
    `leeBurst3D_xSyndrome_ne_zero`, `leeBurst3D_zSyndrome_ne_zero`,
    `xBurst_correctable_interleavedToricCode3D`, `zBurst_correctable_interleavedToricCode3D`,
    `burst_correctable_interleavedToricCode3D`, `interleavedToricCode4D`, `interleaveEquiv4D`,
    `leeBurst4D_xSyndrome_ne_zero`, `leeBurst4D_zSyndrome_ne_zero`,
    `xBurst_correctable_interleavedToricCode4D`, `zBurst_correctable_interleavedToricCode4D`,
    `burst_correctable_interleavedToricCode4D`.
-/

public section

open Finset Matrix
open scoped BigOperators Papers.arxiv_2307_06241

namespace Papers.arxiv_2307_06241

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.1 : ZMod n)
  invFun a := ⟨a.val, ZMod.val_lt a⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)
  right_inv a := ZMod.natCast_zmod_val a

private lemma interleave_xBurst_correctable {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (m : ℕ) {e₁ e₂ : Fin m × Q → ZMod 2}
    (hx : (C.interleave m).xSyndrome e₁ = (C.interleave m).xSyndrome e₂)
    (h1 : ∀ j : Fin m, 2 * (hammingNorm (fun q ↦ e₁ (j, q)) : ℕ∞) < C.xDistENat)
    (h2 : ∀ j : Fin m, 2 * (hammingNorm (fun q ↦ e₂ (j, q)) : ℕ∞) < C.xDistENat) :
    e₁ - e₂ ∈ (C.interleave m).xStabilizerCode := by
  refine (QuantumCoding.CSSCode.mem_xStabilizerCode_interleave_iff C m _).mpr fun j ↦ ?_
  have hxj : C.xSyndrome (fun q ↦ e₁ (j, q)) = C.xSyndrome (fun q ↦ e₂ (j, q)) := by
    ext cz
    have h := congrFun hx (j, cz)
    simpa only [QuantumCoding.CSSCode.xSyndrome_interleave] using h
  exact QuantumCoding.CSSCode.two_mul_hammingNorm_lt_xDistENat_implies_mem_xStabilizerCode
    hxj (h1 j) (h2 j)

private lemma interleave_zBurst_correctable {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (m : ℕ) {e₁ e₂ : Fin m × Q → ZMod 2}
    (hz : (C.interleave m).zSyndrome e₁ = (C.interleave m).zSyndrome e₂)
    (h1 : ∀ j : Fin m, 2 * (hammingNorm (fun q ↦ e₁ (j, q)) : ℕ∞) < C.zDistENat)
    (h2 : ∀ j : Fin m, 2 * (hammingNorm (fun q ↦ e₂ (j, q)) : ℕ∞) < C.zDistENat) :
    e₁ - e₂ ∈ (C.interleave m).zStabilizerCode := by
  refine (QuantumCoding.CSSCode.mem_zStabilizerCode_interleave_iff C m _).mpr fun j ↦ ?_
  have hzj : C.zSyndrome (fun q ↦ e₁ (j, q)) = C.zSyndrome (fun q ↦ e₂ (j, q)) := by
    ext cx
    have h := congrFun hz (j, cx)
    simpa only [QuantumCoding.CSSCode.zSyndrome_interleave] using h
  exact QuantumCoding.CSSCode.two_mul_hammingNorm_lt_zDistENat_implies_mem_zStabilizerCode
    hzj (h1 j) (h2 j)

private lemma sum_eq_zero_of_mem_xStabilizerCode {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hrow : ∀ cx : C_X, ∑ q : Q, C.hX cx q = 0)
    {v : Q → ZMod 2} (hv : v ∈ C.xStabilizerCode) :
    ∑ q : Q, v q = 0 := by
  rw [QuantumCoding.CSSCode.mem_xStabilizerCode_iff] at hv
  obtain ⟨a, rfl⟩ := hv
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun cx _ ↦ by
    rw [← Finset.mul_sum, hrow cx, mul_zero]

private lemma sum_eq_zero_of_mem_zStabilizerCode {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_Z]
    {C : QuantumCoding.CSSCode Q C_X C_Z} (hrow : ∀ cz : C_Z, ∑ q : Q, C.hZ cz q = 0)
    {v : Q → ZMod 2} (hv : v ∈ C.zStabilizerCode) :
    ∑ q : Q, v q = 0 := by
  rw [QuantumCoding.CSSCode.mem_zStabilizerCode_iff] at hv
  obtain ⟨a, rfl⟩ := hv
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun cz _ ↦ by
    rw [← Finset.mul_sum, hrow cz, mul_zero]

/-! ### 1. Three-Dimensional Interleaved Toric Code (`[[1029, 147, t_i = 7]]`) -/

section Interleaved3D

/-- Block index decomposition `Fin 49 ≃ QuotientTorus3 × ZMod 7` separating the `7` heptacube
cosets from the `7` component codes within each cross-section. -/
noncomputable def blockEquiv49 : Fin 49 ≃ QuotientTorus3 × ZMod 7 :=
  (finCongr (by norm_num : 49 = 7 * 7)).trans
    (finProdFinEquiv.symm.trans
      (Equiv.prodCongr quotientTorus3AddEquiv.symm.toEquiv (finEquivZMod 7)))

/-- **Section 6, Theorem 5 (3D)**: `49`-fold block-interleaved three-dimensional quotient toric CSS
code with parameters `[[1029, 147, t_i = 7]]`. -/
noncomputable def interleavedToricCode3D :
    QuantumCoding.CSSCode (Fin 49 × (Fin 3 × QuotientTorus3))
      (Fin 49 × (Fin 3 × QuotientTorus3)) (Fin 49 × QuotientTorus3) :=
  quotientToricCode3D.interleave 49

/-- Definitional expansion of `interleavedToricCode3D`. -/
theorem interleavedToricCode3D_def :
    interleavedToricCode3D = quotientToricCode3D.interleave 49 := by
  rfl

/-- `interleavedToricCode3D` satisfies CSS commutativity. -/
theorem commutes_interleavedToricCode3D : interleavedToricCode3D.Commutes :=
  commutes_quotientToricCode3D.interleave 49

/-- `interleavedToricCode3D` has `n = 3 * 7^3 = 1029` physical qubits. -/
theorem card_interleavedToricCode3D_qubits :
    Fintype.card (Fin 49 × (Fin 3 × QuotientTorus3)) = 1029 := by
  rw [Fintype.card_prod, Fintype.card_fin, card_quotientToricCode3D_qubits]

/-- `interleavedToricCode3D` encodes `k = 3 * 7^2 = 147` logical qubits. -/
theorem logicalDim_interleavedToricCode3D : interleavedToricCode3D.logicalDim = 147 := by
  rw [interleavedToricCode3D_def, QuantumCoding.CSSCode.logicalDim_interleave,
    logicalDim_quotientToricCode3D]

/-- Explicit 3D interleaving bijection spreading the `49` blocks across the `7` heptacube cosets
(`QuotientTorus3`) and `7` cross-section codeword lines, shifting the line coordinate by
orientation `dir : Fin 3` (`3 < 7`). -/
noncomputable def interleaveEquiv3D :
    (Fin 49 × (Fin 3 × QuotientTorus3)) ≃ (Fin 3 × (Fin 3 → ZMod 7)) where
  toFun p :=
    let b := blockEquiv49 p.1
    let dir := p.2.1
    let q := p.2.2
    (dir,
      (classicalCode3ParamEquiv (b.2 + (dir.1 : ZMod 7), quotientTorus3AddEquiv q)).1 +
        (heptacubeQuotientEquiv.symm b.1).1)
  invFun r :=
    let dir := r.1
    let ts := tiling3Equiv.symm r.2
    let params := classicalCode3ParamEquiv.symm ts.1
    (blockEquiv49.symm (heptacubeQuotientEquiv ts.2, params.1 - (dir.1 : ZMod 7)),
      (dir, quotientTorus3AddEquiv.symm params.2))
  left_inv p := by
    rcases p with ⟨i, ⟨dir, q⟩⟩
    dsimp only
    have ht : tiling3Equiv.symm
        ((classicalCode3ParamEquiv
          ((blockEquiv49 i).2 + (dir.1 : ZMod 7), quotientTorus3AddEquiv q)).1 +
            (heptacubeQuotientEquiv.symm (blockEquiv49 i).1).1) =
        (classicalCode3ParamEquiv
          ((blockEquiv49 i).2 + (dir.1 : ZMod 7), quotientTorus3AddEquiv q),
          heptacubeQuotientEquiv.symm (blockEquiv49 i).1) := by
      apply tiling3Equiv.injective
      rw [Equiv.apply_symm_apply, tiling3Equiv_apply]
    rw [ht]
    simp only [AddEquiv.symm_apply_apply, add_sub_cancel_right]
    ext <;> simp
  right_inv r := by
    rcases r with ⟨dir, x⟩
    dsimp only
    simp only [Equiv.apply_symm_apply, AddEquiv.apply_symm_apply, sub_add_cancel]
    have ht : ((tiling3Equiv.symm x).1 : Fin 3 → ZMod 7) + (tiling3Equiv.symm x).2.1 = x := by
      have h := tiling3Equiv.apply_symm_apply x
      rw [tiling3Equiv_apply] at h
      exact h
    simp only [AddEquiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply, ht]

/-- Forward evaluation of `interleaveEquiv3D`. -/
theorem interleaveEquiv3D_apply (i : Fin 49) (dir : Fin 3) (q : QuotientTorus3) :
    interleaveEquiv3D (i, (dir, q)) =
      (dir,
        (classicalCode3ParamEquiv
          ((blockEquiv49 i).2 + (dir.1 : ZMod 7), quotientTorus3AddEquiv q)).1 +
            (heptacubeQuotientEquiv.symm (blockEquiv49 i).1).1) := by
  rfl

/-- Any burst of errors contained in a single translated heptacube `b + heptacube` hits at most
one qubit in each block `i : Fin 49` under `interleaveEquiv3D`. -/
theorem interleaveEquiv3D_block_injective_on_heptacube (b : Fin 3 → ZMod 7)
    {i : Fin 49} {q₁ q₂ : Fin 3 × QuotientTorus3}
    (h₁ : (interleaveEquiv3D (i, q₁)).2 - b ∈ heptacube)
    (h₂ : (interleaveEquiv3D (i, q₂)).2 - b ∈ heptacube) :
    q₁ = q₂ := by
  rcases q₁ with ⟨dir₁, y₁⟩
  rcases q₂ with ⟨dir₂, y₂⟩
  set c₁ := classicalCode3ParamEquiv ((blockEquiv49 i).2 + (dir₁.1 : ZMod 7),
    quotientTorus3AddEquiv y₁)
  set c₂ := classicalCode3ParamEquiv ((blockEquiv49 i).2 + (dir₂.1 : ZMod 7),
    quotientTorus3AddEquiv y₂)
  set s₀ := heptacubeQuotientEquiv.symm (blockEquiv49 i).1
  have hx₁ : (interleaveEquiv3D (i, (dir₁, y₁))).2 = c₁.1 + s₀.1 := by rfl
  have hx₂ : (interleaveEquiv3D (i, (dir₂, y₂))).2 = c₂.1 + s₀.1 := by rfl
  set t₁ : heptacube := ⟨(interleaveEquiv3D (i, (dir₁, y₁))).2 - b, h₁⟩
  set t₂ : heptacube := ⟨(interleaveEquiv3D (i, (dir₂, y₂))).2 - b, h₂⟩
  have hqt₁ : quotientTorus3Map (b + t₁.1) = (blockEquiv49 i).1 := by
    have hadd : b + t₁.1 = c₁.1 + s₀.1 := by rw [← hx₁, add_sub_cancel]
    rw [hadd, map_add, (quotientTorus3Map_eq_zero_iff c₁.1).mpr c₁.2, zero_add,
      quotientTorus3Map_heptacubeQuotientEquiv_symm]
  have hqt₂ : quotientTorus3Map (b + t₂.1) = (blockEquiv49 i).1 := by
    have hadd : b + t₂.1 = c₂.1 + s₀.1 := by rw [← hx₂, add_sub_cancel]
    rw [hadd, map_add, (quotientTorus3Map_eq_zero_iff c₂.1).mpr c₂.2, zero_add,
      quotientTorus3Map_heptacubeQuotientEquiv_symm]
  have ht_eq : t₁ = t₂ := by
    apply heptacubeQuotientEquiv.injective
    have hmap : quotientTorus3Map t₁.1 = quotientTorus3Map t₂.1 := by
      have hsum : quotientTorus3Map b + quotientTorus3Map t₁.1 =
          quotientTorus3Map b + quotientTorus3Map t₂.1 := by
        rw [← map_add, ← map_add, hqt₁, hqt₂]
      exact add_left_cancel hsum
    simpa [heptacubeQuotientEquiv_apply] using hmap
  have hx_eq : (interleaveEquiv3D (i, (dir₁, y₁))).2 =
      (interleaveEquiv3D (i, (dir₂, y₂))).2 := by
    have hsub := congrArg Subtype.val ht_eq
    dsimp [t₁, t₂] at hsub
    exact sub_left_inj.mp hsub
  have hc_eq : c₁ = c₂ := by
    have htile := congrArg tiling3Equiv.symm hx_eq
    have ht1 : tiling3Equiv.symm (interleaveEquiv3D (i, (dir₁, y₁))).2 = (c₁, s₀) := by
      apply tiling3Equiv.injective; rw [Equiv.apply_symm_apply, tiling3Equiv_apply]; exact hx₁.symm
    have ht2 : tiling3Equiv.symm (interleaveEquiv3D (i, (dir₂, y₂))).2 = (c₂, s₀) := by
      apply tiling3Equiv.injective; rw [Equiv.apply_symm_apply, tiling3Equiv_apply]; exact hx₂.symm
    rw [ht1, ht2] at htile
    exact congrArg Prod.fst htile
  have hpar := congrArg classicalCode3ParamEquiv.symm hc_eq
  simp only [c₁, c₂, AddEquiv.symm_apply_apply] at hpar
  have hfst : (dir₁.1 : ZMod 7) = (dir₂.1 : ZMod 7) :=
    add_left_cancel (congrArg Prod.fst hpar)
  have hsnd : quotientTorus3AddEquiv y₁ = quotientTorus3AddEquiv y₂ := congrArg Prod.snd hpar
  have hdir : dir₁ = dir₂ := by
    fin_cases dir₁ <;> fin_cases dir₂ <;> first | rfl | exact absurd hfst (by decide)
  have hy : y₁ = y₂ := quotientTorus3AddEquiv.injective hsnd
  simp [hdir, hy]

/-- Explicit single-orientation `7`-qubit Lee-sphere burst centered at `b : Fin 3 → ZMod 7`
(having Hamming weight `t_i = 7`). -/
def leeBurst3D (b : Fin 3 → ZMod 7) : (Fin 3 × (Fin 3 → ZMod 7)) → ZMod 2 :=
  fun p ↦ if p.1 = 0 ∧ p.2 - b ∈ heptacube then 1 else 0

/-- `leeBurst3D b` has Hamming weight `7` (`t_i = 7`). -/
theorem hammingNorm_leeBurst3D (b : Fin 3 → ZMod 7) : hammingNorm (leeBurst3D b) = 7 := by
  rw [← QuantumCoding.CSSCode.card_support_eq_hammingNorm]
  have hsupp : QuantumCoding.CSSCode.support (leeBurst3D b) =
      heptacube.image (fun s ↦ ((0 : Fin 3), b + s)) := by
    ext ⟨dir, x⟩
    simp only [QuantumCoding.CSSCode.mem_support_iff, leeBurst3D, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · intro h
      have hcond : dir = 0 ∧ x - b ∈ heptacube := by
        by_contra hnot
        simp [hnot] at h
      exact ⟨x - b, hcond.2, hcond.1.symm, add_sub_cancel b x⟩
    · rintro ⟨s, hs, rfl, rfl⟩
      simp [hs]
  rw [hsupp, Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel (Prod.mk.inj h).2),
    card_heptacube]

private lemma block_hammingNorm_le_one_3D {b : Fin 3 → ZMod 7}
    {e : (Fin 3 × (Fin 3 → ZMod 7)) → ZMod 2}
    (he : ∀ p, e p ≠ 0 → p.2 - b ∈ heptacube) (i : Fin 49) :
    hammingNorm (fun q ↦ (e ∘ interleaveEquiv3D) (i, q)) ≤ 1 := by
  rw [← QuantumCoding.CSSCode.card_support_eq_hammingNorm, Finset.card_le_one]
  intro q₁ hq₁ q₂ hq₂
  rw [QuantumCoding.CSSCode.mem_support_iff, Function.comp_apply] at hq₁ hq₂
  exact interleaveEquiv3D_block_injective_on_heptacube b (he _ hq₁) (he _ hq₂)

private lemma block_two_mul_hammingNorm_lt_three_3D {b : Fin 3 → ZMod 7}
    {e : (Fin 3 × (Fin 3 → ZMod 7)) → ZMod 2}
    (he : ∀ p, e p ≠ 0 → p.2 - b ∈ heptacube) (i : Fin 49) :
    2 * (hammingNorm (fun q ↦ (e ∘ interleaveEquiv3D) (i, q)) : ℕ∞) < 3 := by
  have hle := block_hammingNorm_le_one_3D he i
  have hlt : 2 * hammingNorm (fun q ↦ (e ∘ interleaveEquiv3D) (i, q)) < 3 := by omega
  calc
    2 * (hammingNorm (fun q ↦ (e ∘ interleaveEquiv3D) (i, q)) : ℕ∞)
      = ((2 * hammingNorm (fun q ↦ (e ∘ interleaveEquiv3D) (i, q)) : ℕ) : ℕ∞) := by
        push_cast; rfl
    _ < ((3 : ℕ) : ℕ∞) := Nat.cast_lt.mpr hlt
    _ = 3 := by norm_num

/-- **Section 6, Theorem 5 (3D `X`-burst correction)**: any two `X`-error patterns `e₁, e₂`
supported on translated heptacube clusters with identical `X`-syndromes under
`interleavedToricCode3D` differ by an `X`-stabilizer. -/
theorem xBurst_correctable_interleavedToricCode3D {b₁ b₂ : Fin 3 → ZMod 7}
    {e₁ e₂ : (Fin 3 × (Fin 3 → ZMod 7)) → ZMod 2}
    (h₁ : ∀ p, e₁ p ≠ 0 → p.2 - b₁ ∈ heptacube)
    (h₂ : ∀ p, e₂ p ≠ 0 → p.2 - b₂ ∈ heptacube)
    (hx : interleavedToricCode3D.xSyndrome (e₁ ∘ interleaveEquiv3D) =
      interleavedToricCode3D.xSyndrome (e₂ ∘ interleaveEquiv3D)) :
    (e₁ - e₂) ∘ interleaveEquiv3D ∈ interleavedToricCode3D.xStabilizerCode := by
  refine interleave_xBurst_correctable 49 hx ?_ ?_ <;>
    intro i <;>
    rw [xDistENat_quotientToricCode3D]
  · exact block_two_mul_hammingNorm_lt_three_3D h₁ i
  · exact block_two_mul_hammingNorm_lt_three_3D h₂ i

/-- **Section 6, Theorem 5 (3D `Z`-burst correction)**: any two `Z`-error patterns `e₁, e₂`
supported on translated heptacube clusters with identical `Z`-syndromes under
`interleavedToricCode3D` differ by a `Z`-stabilizer. -/
theorem zBurst_correctable_interleavedToricCode3D {b₁ b₂ : Fin 3 → ZMod 7}
    {e₁ e₂ : (Fin 3 × (Fin 3 → ZMod 7)) → ZMod 2}
    (h₁ : ∀ p, e₁ p ≠ 0 → p.2 - b₁ ∈ heptacube)
    (h₂ : ∀ p, e₂ p ≠ 0 → p.2 - b₂ ∈ heptacube)
    (hz : interleavedToricCode3D.zSyndrome (e₁ ∘ interleaveEquiv3D) =
      interleavedToricCode3D.zSyndrome (e₂ ∘ interleaveEquiv3D)) :
    (e₁ - e₂) ∘ interleaveEquiv3D ∈ interleavedToricCode3D.zStabilizerCode := by
  refine interleave_zBurst_correctable 49 hz ?_ ?_ <;>
    intro i <;>
    refine lt_of_lt_of_le ?_ four_le_zDistENat_quotientToricCode3D <;>
    refine lt_trans ?_ (by decide : (3 : ℕ∞) < 4)
  · exact block_two_mul_hammingNorm_lt_three_3D h₁ i
  · exact block_two_mul_hammingNorm_lt_three_3D h₂ i

/-- **Section 6, Theorem 5 (3D burst-error correction)**: any independent `X`-error pair
`(eX₁, eX₂)` and `Z`-error pair `(eZ₁, eZ₂)` supported on translated heptacube clusters (`7` cubes
/ up to `t_i = 7` or `21` qubits in one Lee sphere) with matching syndromes under
`interleavedToricCode3D` differ by `X`- and `Z`-stabilizers respectively. -/
theorem burst_correctable_interleavedToricCode3D {bX₁ bX₂ bZ₁ bZ₂ : Fin 3 → ZMod 7}
    {eX₁ eX₂ eZ₁ eZ₂ : (Fin 3 × (Fin 3 → ZMod 7)) → ZMod 2}
    (hX₁ : ∀ p, eX₁ p ≠ 0 → p.2 - bX₁ ∈ heptacube)
    (hX₂ : ∀ p, eX₂ p ≠ 0 → p.2 - bX₂ ∈ heptacube)
    (hZ₁ : ∀ p, eZ₁ p ≠ 0 → p.2 - bZ₁ ∈ heptacube)
    (hZ₂ : ∀ p, eZ₂ p ≠ 0 → p.2 - bZ₂ ∈ heptacube)
    (hx : interleavedToricCode3D.xSyndrome (eX₁ ∘ interleaveEquiv3D) =
      interleavedToricCode3D.xSyndrome (eX₂ ∘ interleaveEquiv3D))
    (hz : interleavedToricCode3D.zSyndrome (eZ₁ ∘ interleaveEquiv3D) =
      interleavedToricCode3D.zSyndrome (eZ₂ ∘ interleaveEquiv3D)) :
    (eX₁ - eX₂) ∘ interleaveEquiv3D ∈ interleavedToricCode3D.xStabilizerCode ∧
      (eZ₁ - eZ₂) ∘ interleaveEquiv3D ∈ interleavedToricCode3D.zStabilizerCode :=
  ⟨xBurst_correctable_interleavedToricCode3D hX₁ hX₂ hx,
    zBurst_correctable_interleavedToricCode3D hZ₁ hZ₂ hz⟩

private lemma leeBurst3D_mem_heptacube {b : Fin 3 → ZMod 7}
    {p : Fin 3 × (Fin 3 → ZMod 7)} (hp : leeBurst3D b p ≠ 0) :
    p.2 - b ∈ heptacube := by
  by_contra hnot
  simp [leeBurst3D, hnot] at hp

private lemma sum_quotientToricCode3D_hX_row (cx : Fin 3 × QuotientTorus3) :
    ∑ q : Fin 3 × QuotientTorus3, quotientToricCode3D.hX cx q = 0 := by
  rcases cx with ⟨a, x⟩
  simp only [Fintype.sum_prod_type, quotientToricCode3D_hX_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hbi : i ≠ a ∧ b ≠ a ∧ b ≠ i
  · simp only [eq_true hbi, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ]
    decide
  · simp [hbi]

private lemma sum_quotientToricCode3D_hZ_row (z : QuotientTorus3) :
    ∑ q : Fin 3 × QuotientTorus3, quotientToricCode3D.hZ z q = 0 := by
  simp only [Fintype.sum_prod_type, quotientToricCode3D_hZ_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  decide

private lemma sum_block_leeBurst3D (b : Fin 3 → ZMod 7) :
    ∑ q : Fin 3 × QuotientTorus3,
      (leeBurst3D b ∘ interleaveEquiv3D) ((interleaveEquiv3D.symm (0, b)).1, q) = 1 := by
  set r₀ := interleaveEquiv3D.symm (0, b)
  have h0 : 0 ∈ heptacube := by
    rw [heptacube_def]
    exact PaperLib.InformationTheory.Coding.zero_mem_leeSphereOne (Fin 3) 7
  have hr₀ : interleaveEquiv3D (r₀.1, r₀.2) = (0, b) := by
    rw [Prod.mk.eta]
    exact Equiv.apply_symm_apply interleaveEquiv3D (0, b)
  rw [Finset.sum_eq_single r₀.2]
  · change leeBurst3D b (interleaveEquiv3D (r₀.1, r₀.2)) = 1
    rw [hr₀]
    dsimp only [leeBurst3D]
    exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, by rw [sub_self]; exact h0⟩ hn
  · intro q _ hq
    by_contra hne
    have hq_mem : (interleaveEquiv3D (r₀.1, q)).2 - b ∈ heptacube :=
      leeBurst3D_mem_heptacube hne
    have hr_mem : (interleaveEquiv3D (r₀.1, r₀.2)).2 - b ∈ heptacube := by
      rw [hr₀, sub_self]
      exact h0
    exact hq (interleaveEquiv3D_block_injective_on_heptacube b hq_mem hr_mem)
  · intro hm
    exact absurd (Finset.mem_univ r₀.2) hm

/-- The `7`-qubit burst `leeBurst3D b` has a nonzero `X`-syndrome under
`interleavedToricCode3D`. -/
theorem leeBurst3D_xSyndrome_ne_zero (b : Fin 3 → ZMod 7) :
    interleavedToricCode3D.xSyndrome (leeBurst3D b ∘ interleaveEquiv3D) ≠ 0 := by
  intro hx
  have hx0 : interleavedToricCode3D.xSyndrome (leeBurst3D b ∘ interleaveEquiv3D) =
      interleavedToricCode3D.xSyndrome
        ((0 : (Fin 3 × (Fin 3 → ZMod 7)) → ZMod 2) ∘ interleaveEquiv3D) := by
    rw [hx, QuantumCoding.CSSCode.xSyndrome_def]
    exact (Matrix.mulVec_zero _).symm
  have hstab := xBurst_correctable_interleavedToricCode3D (b₂ := b)
    (fun _ h ↦ leeBurst3D_mem_heptacube h) (fun _ h ↦ absurd rfl h) hx0
  rw [show (leeBurst3D b - fun _ ↦ (0 : ZMod 2)) = leeBurst3D b from sub_zero _,
    interleavedToricCode3D_def,
    QuantumCoding.CSSCode.mem_xStabilizerCode_interleave_iff] at hstab
  have hzero := sum_eq_zero_of_mem_xStabilizerCode sum_quotientToricCode3D_hX_row
    (hstab (interleaveEquiv3D.symm (0, b)).1)
  rw [sum_block_leeBurst3D] at hzero
  exact absurd hzero (by decide)

/-- The `7`-qubit burst `leeBurst3D b` has a nonzero `Z`-syndrome under
`interleavedToricCode3D`. -/
theorem leeBurst3D_zSyndrome_ne_zero (b : Fin 3 → ZMod 7) :
    interleavedToricCode3D.zSyndrome (leeBurst3D b ∘ interleaveEquiv3D) ≠ 0 := by
  intro hz
  have hz0 : interleavedToricCode3D.zSyndrome (leeBurst3D b ∘ interleaveEquiv3D) =
      interleavedToricCode3D.zSyndrome
        ((0 : (Fin 3 × (Fin 3 → ZMod 7)) → ZMod 2) ∘ interleaveEquiv3D) := by
    rw [hz, QuantumCoding.CSSCode.zSyndrome_def]
    exact (Matrix.mulVec_zero _).symm
  have hstab := zBurst_correctable_interleavedToricCode3D (b₂ := b)
    (fun _ h ↦ leeBurst3D_mem_heptacube h) (fun _ h ↦ absurd rfl h) hz0
  rw [show (leeBurst3D b - fun _ ↦ (0 : ZMod 2)) = leeBurst3D b from sub_zero _,
    interleavedToricCode3D_def,
    QuantumCoding.CSSCode.mem_zStabilizerCode_interleave_iff] at hstab
  have hzero := sum_eq_zero_of_mem_zStabilizerCode sum_quotientToricCode3D_hZ_row
    (hstab (interleaveEquiv3D.symm (0, b)).1)
  rw [sum_block_leeBurst3D] at hzero
  exact absurd hzero (by decide)

end Interleaved3D

/-! ### 2. Four-Dimensional Interleaved Toric Code (`[[39366, 4374, t_i = 9]]`) -/

section Interleaved4D

/-- Block index decomposition `Fin 729 ≃ QuotientTorus4 × (ZMod 9 × ZMod 9)` separating the `9`
Lee-sphere cosets from the `81` component codes within each cross-section. -/
noncomputable def blockEquiv729 : Fin 729 ≃ QuotientTorus4 × (ZMod 9 × ZMod 9) :=
  (finCongr (by norm_num : 729 = 9 * (9 * 9))).trans
    (finProdFinEquiv.symm.trans
      (Equiv.prodCongr quotientTorus4EquivZMod9.symm.toEquiv
        (finProdFinEquiv.symm.trans (Equiv.prodCongr (finEquivZMod 9) (finEquivZMod 9)))))

/-- **Section 6, Theorem 5 (4D)**: `729`-fold block-interleaved four-dimensional quotient toric CSS
code with parameters `[[39366, 4374, t_i = 9]]`. -/
noncomputable def interleavedToricCode4D :
    QuantumCoding.CSSCode (Fin 729 × (Plaquette4 × QuotientTorus4))
      (Fin 729 × (Fin 4 × QuotientTorus4)) (Fin 729 × (Fin 4 × QuotientTorus4)) :=
  quotientToricCode4D.interleave 729

/-- Definitional expansion of `interleavedToricCode4D`. -/
theorem interleavedToricCode4D_def :
    interleavedToricCode4D = quotientToricCode4D.interleave 729 := by
  rfl

/-- `interleavedToricCode4D` satisfies CSS commutativity. -/
theorem commutes_interleavedToricCode4D : interleavedToricCode4D.Commutes :=
  commutes_quotientToricCode4D.interleave 729

/-- `interleavedToricCode4D` has `n = 6 * 9^4 = 39366` physical qubits. -/
theorem card_interleavedToricCode4D_qubits :
    Fintype.card (Fin 729 × (Plaquette4 × QuotientTorus4)) = 39366 := by
  rw [Fintype.card_prod, Fintype.card_fin, card_quotientToricCode4D_qubits]

/-- `interleavedToricCode4D` encodes `k = 6 * 9^3 = 4374` logical qubits. -/
theorem logicalDim_interleavedToricCode4D : interleavedToricCode4D.logicalDim = 4374 := by
  rw [interleavedToricCode4D_def, QuantumCoding.CSSCode.logicalDim_interleave,
    logicalDim_quotientToricCode4D]

/-- Explicit 4D interleaving bijection spreading the `729` blocks across the `9` unit Lee-sphere
cosets (`QuotientTorus4`) and `81` cross-section codeword planes, shifting the first parameter
coordinate by `plaquette4EquivFin6 p : Fin 6` (`6 < 9`). -/
noncomputable def interleaveEquiv4D :
    (Fin 729 × (Plaquette4 × QuotientTorus4)) ≃ (Plaquette4 × (Fin 4 → ZMod 9)) where
  toFun p :=
    let b := blockEquiv729 p.1
    let pl := p.2.1
    let q := p.2.2
    (pl,
      (classicalCode4EquivPi.symm
        ![b.2.1 + ((plaquette4EquivFin6 pl).1 : ZMod 9),
          b.2.2, quotientTorus4EquivZMod9 q]).1 +
        (leeSphere4QuotientEquiv.symm b.1).1)
  invFun r :=
    let pl := r.1
    let ts := tiling4Equiv.symm r.2
    let params := classicalCode4EquivPi ts.1
    (blockEquiv729.symm
        (leeSphere4QuotientEquiv ts.2,
          (params 0 - ((plaquette4EquivFin6 pl).1 : ZMod 9), params 1)),
      (pl, quotientTorus4EquivZMod9.symm (params 2)))
  left_inv p := by
    rcases p with ⟨i, ⟨pl, q⟩⟩
    dsimp only
    let a : Fin 3 → ZMod 9 :=
      ![(blockEquiv729 i).2.1 + ((plaquette4EquivFin6 pl).1 : ZMod 9),
        (blockEquiv729 i).2.2, quotientTorus4EquivZMod9 q]
    have ht : tiling4Equiv.symm
        ((classicalCode4EquivPi.symm a).1 + (leeSphere4QuotientEquiv.symm (blockEquiv729 i).1).1) =
        (classicalCode4EquivPi.symm a, leeSphere4QuotientEquiv.symm (blockEquiv729 i).1) := by
      apply tiling4Equiv.injective
      rw [Equiv.apply_symm_apply, tiling4Equiv_apply]
    rw [ht]
    simp only [AddEquiv.apply_symm_apply]
    have ha0 : a 0 - ((plaquette4EquivFin6 pl).1 : ZMod 9) = (blockEquiv729 i).2.1 := by
      simp [a]
    have ha1 : a 1 = (blockEquiv729 i).2.2 := by simp [a]
    have ha2 : a 2 = quotientTorus4EquivZMod9 q := by simp [a]
    rw [ha0, ha1, ha2, AddEquiv.symm_apply_apply]
    ext <;> simp
  right_inv r := by
    rcases r with ⟨pl, x⟩
    dsimp only
    simp only [Equiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have ha :
        ![(classicalCode4EquivPi (tiling4Equiv.symm x).1) 0 -
            ((plaquette4EquivFin6 pl).1 : ZMod 9) + ((plaquette4EquivFin6 pl).1 : ZMod 9),
          (classicalCode4EquivPi (tiling4Equiv.symm x).1) 1,
          (classicalCode4EquivPi (tiling4Equiv.symm x).1) 2] =
          classicalCode4EquivPi (tiling4Equiv.symm x).1 := by
      ext k
      fin_cases k <;> simp
    rw [ha, AddEquiv.symm_apply_apply, Equiv.symm_apply_apply]
    have ht := tiling4Equiv.apply_symm_apply x
    rw [tiling4Equiv_apply] at ht
    simp only [ht]

/-- Forward evaluation of `interleaveEquiv4D`. -/
theorem interleaveEquiv4D_apply (i : Fin 729) (pl : Plaquette4) (q : QuotientTorus4) :
    interleaveEquiv4D (i, (pl, q)) =
      (pl,
        (classicalCode4EquivPi.symm
          ![(blockEquiv729 i).2.1 + ((plaquette4EquivFin6 pl).1 : ZMod 9),
            (blockEquiv729 i).2.2, quotientTorus4EquivZMod9 q]).1 +
          (leeSphere4QuotientEquiv.symm (blockEquiv729 i).1).1) := by
  rfl

/-- Any burst of errors contained in a single translated 4D unit Lee sphere `b + leeSphere4` hits
at most one qubit in each block `i : Fin 729` under `interleaveEquiv4D`. -/
theorem interleaveEquiv4D_block_injective_on_leeSphere4 (b : Fin 4 → ZMod 9)
    {i : Fin 729} {q₁ q₂ : Plaquette4 × QuotientTorus4}
    (h₁ : (interleaveEquiv4D (i, q₁)).2 - b ∈ leeSphere4)
    (h₂ : (interleaveEquiv4D (i, q₂)).2 - b ∈ leeSphere4) :
    q₁ = q₂ := by
  rcases q₁ with ⟨p₁, y₁⟩
  rcases q₂ with ⟨p₂, y₂⟩
  set c₁ := classicalCode4EquivPi.symm
    ![(blockEquiv729 i).2.1 + ((plaquette4EquivFin6 p₁).1 : ZMod 9),
      (blockEquiv729 i).2.2, quotientTorus4EquivZMod9 y₁]
  set c₂ := classicalCode4EquivPi.symm
    ![(blockEquiv729 i).2.1 + ((plaquette4EquivFin6 p₂).1 : ZMod 9),
      (blockEquiv729 i).2.2, quotientTorus4EquivZMod9 y₂]
  set s₀ := leeSphere4QuotientEquiv.symm (blockEquiv729 i).1
  have hx₁ : (interleaveEquiv4D (i, (p₁, y₁))).2 = c₁.1 + s₀.1 := by rfl
  have hx₂ : (interleaveEquiv4D (i, (p₂, y₂))).2 = c₂.1 + s₀.1 := by rfl
  set t₁ : leeSphere4 := ⟨(interleaveEquiv4D (i, (p₁, y₁))).2 - b, h₁⟩
  set t₂ : leeSphere4 := ⟨(interleaveEquiv4D (i, (p₂, y₂))).2 - b, h₂⟩
  have hqt₁ : quotientTorus4Map (b + t₁.1) = (blockEquiv729 i).1 := by
    have hadd : b + t₁.1 = c₁.1 + s₀.1 := by rw [← hx₁, add_sub_cancel]
    have hzero : quotientTorus4Map c₁.1 = 0 := by
      rw [quotientTorus4Map_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact c₁.2
    have hs : quotientTorus4Map s₀.1 = (blockEquiv729 i).1 := by
      rw [← leeSphere4QuotientEquiv_apply]
      exact leeSphere4QuotientEquiv.apply_symm_apply (blockEquiv729 i).1
    rw [hadd, map_add, hzero, zero_add, hs]
  have hqt₂ : quotientTorus4Map (b + t₂.1) = (blockEquiv729 i).1 := by
    have hadd : b + t₂.1 = c₂.1 + s₀.1 := by rw [← hx₂, add_sub_cancel]
    have hzero : quotientTorus4Map c₂.1 = 0 := by
      rw [quotientTorus4Map_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact c₂.2
    have hs : quotientTorus4Map s₀.1 = (blockEquiv729 i).1 := by
      rw [← leeSphere4QuotientEquiv_apply]
      exact leeSphere4QuotientEquiv.apply_symm_apply (blockEquiv729 i).1
    rw [hadd, map_add, hzero, zero_add, hs]
  have ht_eq : t₁ = t₂ := by
    apply leeSphere4QuotientEquiv.injective
    have hmap : quotientTorus4Map t₁.1 = quotientTorus4Map t₂.1 := by
      have hsum : quotientTorus4Map b + quotientTorus4Map t₁.1 =
          quotientTorus4Map b + quotientTorus4Map t₂.1 := by
        rw [← map_add, ← map_add, hqt₁, hqt₂]
      exact add_left_cancel hsum
    simpa [leeSphere4QuotientEquiv_apply] using hmap
  have hx_eq : (interleaveEquiv4D (i, (p₁, y₁))).2 =
      (interleaveEquiv4D (i, (p₂, y₂))).2 := by
    have hsub := congrArg Subtype.val ht_eq
    dsimp [t₁, t₂] at hsub
    exact sub_left_inj.mp hsub
  have hc_eq : c₁ = c₂ := by
    have htile := congrArg tiling4Equiv.symm hx_eq
    have ht1 : tiling4Equiv.symm (interleaveEquiv4D (i, (p₁, y₁))).2 = (c₁, s₀) := by
      apply tiling4Equiv.injective; rw [Equiv.apply_symm_apply, tiling4Equiv_apply]; exact hx₁.symm
    have ht2 : tiling4Equiv.symm (interleaveEquiv4D (i, (p₂, y₂))).2 = (c₂, s₀) := by
      apply tiling4Equiv.injective; rw [Equiv.apply_symm_apply, tiling4Equiv_apply]; exact hx₂.symm
    rw [ht1, ht2] at htile
    exact congrArg Prod.fst htile
  have hpar := congrArg classicalCode4EquivPi hc_eq
  simp only [c₁, c₂, AddEquiv.apply_symm_apply] at hpar
  have h0 : ((plaquette4EquivFin6 p₁).1 : ZMod 9) = ((plaquette4EquivFin6 p₂).1 : ZMod 9) :=
    add_left_cancel (congrFun hpar 0)
  have h2 : quotientTorus4EquivZMod9 y₁ = quotientTorus4EquivZMod9 y₂ := congrFun hpar 2
  have hp_fin : plaquette4EquivFin6 p₁ = plaquette4EquivFin6 p₂ := by
    apply Fin.ext
    have hv := congrArg ZMod.val h0
    rwa [ZMod.val_natCast_of_lt (lt_trans (plaquette4EquivFin6 p₁).2 (by decide)),
      ZMod.val_natCast_of_lt (lt_trans (plaquette4EquivFin6 p₂).2 (by decide))] at hv
  have hp : p₁ = p₂ := plaquette4EquivFin6.injective hp_fin
  have hy : y₁ = y₂ := quotientTorus4EquivZMod9.injective h2
  simp [hp, hy]

/-- Explicit single-plaquette `9`-qubit 4D Lee-sphere burst centered at `b : Fin 4 → ZMod 9`
(having Hamming weight `t_i = 9`). -/
def leeBurst4D (b : Fin 4 → ZMod 9) : (Plaquette4 × (Fin 4 → ZMod 9)) → ZMod 2 :=
  fun p ↦ if p.1 = p01 ∧ p.2 - b ∈ leeSphere4 then 1 else 0

/-- `leeBurst4D b` has Hamming weight `9` (`t_i = 9`). -/
theorem hammingNorm_leeBurst4D (b : Fin 4 → ZMod 9) : hammingNorm (leeBurst4D b) = 9 := by
  rw [← QuantumCoding.CSSCode.card_support_eq_hammingNorm]
  have hsupp : QuantumCoding.CSSCode.support (leeBurst4D b) =
      leeSphere4.image (fun s ↦ (p01, b + s)) := by
    ext ⟨pl, x⟩
    simp only [QuantumCoding.CSSCode.mem_support_iff, leeBurst4D, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · intro h
      have hcond : pl = p01 ∧ x - b ∈ leeSphere4 := by
        by_contra hnot
        simp [hnot] at h
      exact ⟨x - b, hcond.2, hcond.1.symm, add_sub_cancel b x⟩
    · rintro ⟨s, hs, rfl, rfl⟩
      simp [hs]
  rw [hsupp, Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel (Prod.mk.inj h).2),
    card_leeSphere4]

private lemma block_hammingNorm_le_one_4D {b : Fin 4 → ZMod 9}
    {e : (Plaquette4 × (Fin 4 → ZMod 9)) → ZMod 2}
    (he : ∀ p, e p ≠ 0 → p.2 - b ∈ leeSphere4) (i : Fin 729) :
    hammingNorm (fun q ↦ (e ∘ interleaveEquiv4D) (i, q)) ≤ 1 := by
  rw [← QuantumCoding.CSSCode.card_support_eq_hammingNorm, Finset.card_le_one]
  intro q₁ hq₁ q₂ hq₂
  rw [QuantumCoding.CSSCode.mem_support_iff, Function.comp_apply] at hq₁ hq₂
  exact interleaveEquiv4D_block_injective_on_leeSphere4 b (he _ hq₁) (he _ hq₂)

private lemma block_two_mul_hammingNorm_lt_six_4D {b : Fin 4 → ZMod 9}
    {e : (Plaquette4 × (Fin 4 → ZMod 9)) → ZMod 2}
    (he : ∀ p, e p ≠ 0 → p.2 - b ∈ leeSphere4) (i : Fin 729) :
    2 * (hammingNorm (fun q ↦ (e ∘ interleaveEquiv4D) (i, q)) : ℕ∞) < 6 := by
  have hle := block_hammingNorm_le_one_4D he i
  have hlt : 2 * hammingNorm (fun q ↦ (e ∘ interleaveEquiv4D) (i, q)) < 6 := by omega
  calc
    2 * (hammingNorm (fun q ↦ (e ∘ interleaveEquiv4D) (i, q)) : ℕ∞)
      = ((2 * hammingNorm (fun q ↦ (e ∘ interleaveEquiv4D) (i, q)) : ℕ) : ℕ∞) := by
        push_cast; rfl
    _ < ((6 : ℕ) : ℕ∞) := Nat.cast_lt.mpr hlt
    _ = 6 := by norm_num

/-- **Section 6, Theorem 5 (4D `X`-burst correction)**: any two `X`-error patterns `e₁, e₂`
supported on translated 4D unit Lee spheres with identical `X`-syndromes under
`interleavedToricCode4D` differ by an `X`-stabilizer. -/
theorem xBurst_correctable_interleavedToricCode4D {b₁ b₂ : Fin 4 → ZMod 9}
    {e₁ e₂ : (Plaquette4 × (Fin 4 → ZMod 9)) → ZMod 2}
    (h₁ : ∀ p, e₁ p ≠ 0 → p.2 - b₁ ∈ leeSphere4)
    (h₂ : ∀ p, e₂ p ≠ 0 → p.2 - b₂ ∈ leeSphere4)
    (hx : interleavedToricCode4D.xSyndrome (e₁ ∘ interleaveEquiv4D) =
      interleavedToricCode4D.xSyndrome (e₂ ∘ interleaveEquiv4D)) :
    (e₁ - e₂) ∘ interleaveEquiv4D ∈ interleavedToricCode4D.xStabilizerCode := by
  refine interleave_xBurst_correctable 729 hx ?_ ?_ <;>
    intro i <;>
    rw [xDistENat_quotientToricCode4D]
  · exact block_two_mul_hammingNorm_lt_six_4D h₁ i
  · exact block_two_mul_hammingNorm_lt_six_4D h₂ i

/-- **Section 6, Theorem 5 (4D `Z`-burst correction)**: any two `Z`-error patterns `e₁, e₂`
supported on translated 4D unit Lee spheres with identical `Z`-syndromes under
`interleavedToricCode4D` differ by a `Z`-stabilizer. -/
theorem zBurst_correctable_interleavedToricCode4D {b₁ b₂ : Fin 4 → ZMod 9}
    {e₁ e₂ : (Plaquette4 × (Fin 4 → ZMod 9)) → ZMod 2}
    (h₁ : ∀ p, e₁ p ≠ 0 → p.2 - b₁ ∈ leeSphere4)
    (h₂ : ∀ p, e₂ p ≠ 0 → p.2 - b₂ ∈ leeSphere4)
    (hz : interleavedToricCode4D.zSyndrome (e₁ ∘ interleaveEquiv4D) =
      interleavedToricCode4D.zSyndrome (e₂ ∘ interleaveEquiv4D)) :
    (e₁ - e₂) ∘ interleaveEquiv4D ∈ interleavedToricCode4D.zStabilizerCode := by
  refine interleave_zBurst_correctable 729 hz ?_ ?_ <;>
    intro i <;>
    rw [zDistENat_quotientToricCode4D]
  · exact block_two_mul_hammingNorm_lt_six_4D h₁ i
  · exact block_two_mul_hammingNorm_lt_six_4D h₂ i

/-- **Section 6, Theorem 5 (4D burst-error correction)**: any independent `X`-error pair
`(eX₁, eX₂)` and `Z`-error pair `(eZ₁, eZ₂)` supported on translated 4D unit Lee spheres (`9`
hypercubes / up to `t_i = 9` or `54` qubits) with matching syndromes under `interleavedToricCode4D`
differ by `X`- and `Z`-stabilizers respectively. -/
theorem burst_correctable_interleavedToricCode4D {bX₁ bX₂ bZ₁ bZ₂ : Fin 4 → ZMod 9}
    {eX₁ eX₂ eZ₁ eZ₂ : (Plaquette4 × (Fin 4 → ZMod 9)) → ZMod 2}
    (hX₁ : ∀ p, eX₁ p ≠ 0 → p.2 - bX₁ ∈ leeSphere4)
    (hX₂ : ∀ p, eX₂ p ≠ 0 → p.2 - bX₂ ∈ leeSphere4)
    (hZ₁ : ∀ p, eZ₁ p ≠ 0 → p.2 - bZ₁ ∈ leeSphere4)
    (hZ₂ : ∀ p, eZ₂ p ≠ 0 → p.2 - bZ₂ ∈ leeSphere4)
    (hx : interleavedToricCode4D.xSyndrome (eX₁ ∘ interleaveEquiv4D) =
      interleavedToricCode4D.xSyndrome (eX₂ ∘ interleaveEquiv4D))
    (hz : interleavedToricCode4D.zSyndrome (eZ₁ ∘ interleaveEquiv4D) =
      interleavedToricCode4D.zSyndrome (eZ₂ ∘ interleaveEquiv4D)) :
    (eX₁ - eX₂) ∘ interleaveEquiv4D ∈ interleavedToricCode4D.xStabilizerCode ∧
      (eZ₁ - eZ₂) ∘ interleaveEquiv4D ∈ interleavedToricCode4D.zStabilizerCode :=
  ⟨xBurst_correctable_interleavedToricCode4D hX₁ hX₂ hx,
    zBurst_correctable_interleavedToricCode4D hZ₁ hZ₂ hz⟩

private lemma leeBurst4D_mem_leeSphere4 {b : Fin 4 → ZMod 9}
    {p : Plaquette4 × (Fin 4 → ZMod 9)} (hp : leeBurst4D b p ≠ 0) :
    p.2 - b ∈ leeSphere4 := by
  by_contra hnot
  simp [leeBurst4D, hnot] at hp

private lemma sum_quotientToricCode4D_hX_row (cx : Fin 4 × QuotientTorus4) :
    ∑ q : Plaquette4 × QuotientTorus4, quotientToricCode4D.hX cx q = 0 := by
  rcases cx with ⟨ρ, v⟩
  simp only [Fintype.sum_prod_type, quotientToricCode4D_hX_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hρ : ρ = p.1.1 ∨ ρ = p.1.2
  · simp only [eq_true hρ, ↓reduceIte, eq_sub_iff_add_eq.symm, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]
    decide
  · simp [hρ]

private lemma sum_quotientToricCode4D_hZ_row (cz : Fin 4 × QuotientTorus4) :
    ∑ q : Plaquette4 × QuotientTorus4, quotientToricCode4D.hZ cz q = 0 := by
  rcases cz with ⟨lam, x⟩
  simp only [Fintype.sum_prod_type, quotientToricCode4D_hZ_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hlam : lam ≠ p.1.1 ∧ lam ≠ p.1.2
  · simp only [eq_true hlam, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ]
    decide
  · simp [hlam]

private lemma sum_block_leeBurst4D (b : Fin 4 → ZMod 9) :
    ∑ q : Plaquette4 × QuotientTorus4,
      (leeBurst4D b ∘ interleaveEquiv4D) ((interleaveEquiv4D.symm (p01, b)).1, q) = 1 := by
  set r₀ := interleaveEquiv4D.symm (p01, b)
  have h0 : 0 ∈ leeSphere4 := by
    rw [leeSphere4_def]
    exact PaperLib.InformationTheory.Coding.zero_mem_leeSphereOne (Fin 4) 9
  have hr₀ : interleaveEquiv4D (r₀.1, r₀.2) = (p01, b) := by
    rw [Prod.mk.eta]
    exact Equiv.apply_symm_apply interleaveEquiv4D (p01, b)
  rw [Finset.sum_eq_single r₀.2]
  · change leeBurst4D b (interleaveEquiv4D (r₀.1, r₀.2)) = 1
    rw [hr₀]
    dsimp only [leeBurst4D]
    exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, by rw [sub_self]; exact h0⟩ hn
  · intro q _ hq
    by_contra hne
    have hq_mem : (interleaveEquiv4D (r₀.1, q)).2 - b ∈ leeSphere4 :=
      leeBurst4D_mem_leeSphere4 hne
    have hr_mem : (interleaveEquiv4D (r₀.1, r₀.2)).2 - b ∈ leeSphere4 := by
      rw [hr₀, sub_self]
      exact h0
    exact hq (interleaveEquiv4D_block_injective_on_leeSphere4 b hq_mem hr_mem)
  · intro hm
    exact absurd (Finset.mem_univ r₀.2) hm

/-- The `9`-qubit burst `leeBurst4D b` has a nonzero `X`-syndrome under
`interleavedToricCode4D`. -/
theorem leeBurst4D_xSyndrome_ne_zero (b : Fin 4 → ZMod 9) :
    interleavedToricCode4D.xSyndrome (leeBurst4D b ∘ interleaveEquiv4D) ≠ 0 := by
  intro hx
  have hx0 : interleavedToricCode4D.xSyndrome (leeBurst4D b ∘ interleaveEquiv4D) =
      interleavedToricCode4D.xSyndrome
        ((0 : (Plaquette4 × (Fin 4 → ZMod 9)) → ZMod 2) ∘ interleaveEquiv4D) := by
    rw [hx, QuantumCoding.CSSCode.xSyndrome_def]
    exact (Matrix.mulVec_zero _).symm
  have hstab := xBurst_correctable_interleavedToricCode4D (b₂ := b)
    (fun _ h ↦ leeBurst4D_mem_leeSphere4 h) (fun _ h ↦ absurd rfl h) hx0
  rw [show (leeBurst4D b - fun _ ↦ (0 : ZMod 2)) = leeBurst4D b from sub_zero _,
    interleavedToricCode4D_def,
    QuantumCoding.CSSCode.mem_xStabilizerCode_interleave_iff] at hstab
  have hzero := sum_eq_zero_of_mem_xStabilizerCode sum_quotientToricCode4D_hX_row
    (hstab (interleaveEquiv4D.symm (p01, b)).1)
  rw [sum_block_leeBurst4D] at hzero
  exact absurd hzero (by decide)

/-- The `9`-qubit burst `leeBurst4D b` has a nonzero `Z`-syndrome under
`interleavedToricCode4D`. -/
theorem leeBurst4D_zSyndrome_ne_zero (b : Fin 4 → ZMod 9) :
    interleavedToricCode4D.zSyndrome (leeBurst4D b ∘ interleaveEquiv4D) ≠ 0 := by
  intro hz
  have hz0 : interleavedToricCode4D.zSyndrome (leeBurst4D b ∘ interleaveEquiv4D) =
      interleavedToricCode4D.zSyndrome
        ((0 : (Plaquette4 × (Fin 4 → ZMod 9)) → ZMod 2) ∘ interleaveEquiv4D) := by
    rw [hz, QuantumCoding.CSSCode.zSyndrome_def]
    exact (Matrix.mulVec_zero _).symm
  have hstab := zBurst_correctable_interleavedToricCode4D (b₂ := b)
    (fun _ h ↦ leeBurst4D_mem_leeSphere4 h) (fun _ h ↦ absurd rfl h) hz0
  rw [show (leeBurst4D b - fun _ ↦ (0 : ZMod 2)) = leeBurst4D b from sub_zero _,
    interleavedToricCode4D_def,
    QuantumCoding.CSSCode.mem_zStabilizerCode_interleave_iff] at hstab
  have hzero := sum_eq_zero_of_mem_zStabilizerCode sum_quotientToricCode4D_hZ_row
    (hstab (interleaveEquiv4D.symm (p01, b)).1)
  rw [sum_block_leeBurst4D] at hzero
  exact absurd hzero (by decide)

end Interleaved4D

end Papers.arxiv_2307_06241

end
