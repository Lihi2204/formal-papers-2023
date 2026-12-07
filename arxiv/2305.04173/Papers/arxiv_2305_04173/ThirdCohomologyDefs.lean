module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahico Saito, Emanuele Zappala,
   "Yang-Baxter Hochschild Cohomology", arXiv:2305.04173v5, https://arxiv.org/abs/2305.04173v5.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04173.BraidedAlgebra

/-!
# Degree-3 Yang–Baxter Hochschild Operators and Universal 4-Tensor Defect Identities

This module formalizes the degree-3 Yang–Baxter Hochschild (`YBH`) differential operators and
the universal 4-tensor defect algebra on `T4 k V` for arbitrary $k$-linear maps
$M : V^{\otimes 2} \to_k V$ and $B : V^{\otimes 2} \to_k V^{\otimes 2}$, under standard Lean
axioms.

## Main declarations

* **4-tensor leg functoriality and commutations**: linearity, functoriality, and disjoint-leg
  commutation lemmas for `end123_4`, `end234_4`, `map12_4`, `map23_4`, `eval123_4`, `eval234_4`,
  `mul12_4`, `mul34_4`, `leg12_4`, and `leg34_4`.
* **Defect operators**: `ybDefect`, `yiDefect`, `iyDefect`, and `assocDefect` measuring failure
  of the Yang–Baxter, $\mathrm{YI}$, $\mathrm{IY}$, and associativity equations, together with
  pure-tensor evaluation lemmas (`*_tmul`) and vanishing characterizations
  `ybDefect_eq_zero_iff`, `yiDefect_eq_zero_iff`, `iyDefect_eq_zero_iff`, and
  `assocDefect_eq_zero_iff`.
* **Degree-3 YBH differential operators**: `d3YB`, `d3YI1`, `d3IY1`, `d3YI2`, `d3IY2`, `d3YI3`,
  `d3IY3`, and `d3H`, linearity lemmas (`*_zero`, `*_add`, `*_smul`, `*_neg`, `*_sub`),
  pure-tensor evaluation `d3H_tmul`, and bundled $k$-linear maps `d3YBLinear`, `d3YI1Linear`,
  `d3IY1Linear`, `d3YI2Linear`, `d3IY2Linear`, `d3YI3Linear`, `d3IY3Linear`, and `d3HLinear`.
* **Universal 4-tensor defect identities**: unconditional identities `d3YB_ybDefect`,
  `d3YI1_defect`, `d3IY1_defect`, `d3YI2_defect`, `d3IY2_defect`, `d3YI3_defect`,
  `d3IY3_defect`, and `d3H_assocDefect` holding for all $(M, B)$ without structure assumptions.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 6.1, Section 6.3,
  and Appendices A–B:
  - Defect operators $\Theta_2$, $\Xi^{\mathrm{YI}}_2 - \Omega^{\mathrm{YI}}_2$,
    $\Xi^{\mathrm{IY}}_2 - \Omega^{\mathrm{IY}}_2$, and $\Lambda_2$ at degree 0:
    `ybDefect`, `yiDefect`, `iyDefect`, `assocDefect`
  - Third differential components $\delta^3_{\mathrm{YB}}$, $\delta^{3,i}_{\mathrm{YI}}$,
    $\delta^{3,i}_{\mathrm{IY}}$ ($i = 1, 2, 3$), and $\delta^3_{\mathrm{H}}$:
    `d3YB`, `d3YI1`, `d3IY1`, `d3YI2`, `d3IY2`, `d3YI3`, `d3IY3`, `d3H`
  - Universal 4-tensor cocycle identities underlying Lemma 6.6:
    `d3YB_ybDefect`, `d3YI1_defect`, `d3IY1_defect`, `d3YI2_defect`, `d3IY2_defect`,
    `d3YI3_defect`, `d3IY3_defect`, `d3H_assocDefect`

## Formalization Notes

In `YBHoch_arXiv_v3.tex` (`arXiv:2305.04173v5`), Section 6.1 (lines 1300–1354), the printed display
formulas for $\delta^{3,1}_{\mathrm{YI}}$, $\delta^{3,2}_{\mathrm{YI}}$, and
$\delta^{3,3}_{\mathrm{YI}}$ omit several identity tensor factors on cochain maps, write
$\mathrm{IY}$-type legs under $\delta^{3,1}_{\mathrm{YI}}$ with
$(\mathbb{1} \otimes R)(R \otimes \mathbb{1})$ instead of
$(R \otimes \mathbb{1})(\mathbb{1} \otimes R)$ in the penultimate term, and transpose several
signs and multiplication legs. The definitions `d3YI1`, `d3IY1`, `d3YI2`, `d3IY2`, `d3YI3`, and
`d3IY3` here use the corrected tensor factors and signs so that all universal 4-tensor defect
identities hold identically.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section TensorLegIdentities

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-! ### Linearity and functoriality of 4-tensor leg embeddings -/

@[elab_as_elim]
private lemma t3_ind {P : T3 k V → Prop}
    (ht : ∀ x y z : V, P ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
    (hadd : ∀ a b : T3 k V, P a → P b → P (a + b))
    (hadd2 : ∀ (a b : T2 k V) (z : V), P (a ⊗ₜ[k] z) → P (b ⊗ₜ[k] z) → P ((a + b) ⊗ₜ[k] z))
    (t : T3 k V) : P t := by
  induction t using TensorProduct.inductionOn with
  | tmul xy z =>
    induction xy using TensorProduct.inductionOn with
    | tmul x y => exact ht x y z
    | add a b ha hb => exact hadd2 a b z ha hb
  | add a b ha hb => exact hadd a b ha hb

@[elab_as_elim]
private lemma t2_ind {P : T2 k V → Prop}
    (ht : ∀ x y : V, P (x ⊗ₜ[k] y))
    (hadd : ∀ a b : T2 k V, P a → P b → P (a + b))
    (s : T2 k V) : P s := by
  induction s using TensorProduct.inductionOn with
  | tmul x y => exact ht x y
  | add a b ha hb => exact hadd a b ha hb

private lemma end123_4_tmul_left (β : T3 k V →ₗ[k] T3 k V) (t : T3 k V) (w : V) :
    end123_4 β (t ⊗ₜ[k] w) = β t ⊗ₜ[k] w := by
  induction t using t3_ind with
  | ht x y z => exact end123_4_tmul β x y z w
  | hadd a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | hadd2 a b z ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

private lemma end234_4_assoc_symm (β : T3 k V →ₗ[k] T3 k V) (x : V) (t : T3 k V) :
    end234_4 β ((assoc31 k V).symm (x ⊗ₜ[k] t)) = (assoc31 k V).symm (x ⊗ₜ[k] β t) := by
  induction t using t3_ind with
  | ht y z w => simp only [assoc31_symm_tmul, end234_4_tmul]
  | hadd a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | hadd2 a b w ha hb =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]

private lemma map12_4_tmul_left (α : T3 k V →ₗ[k] T2 k V) (t : T3 k V) (w : V) :
    map12_4 α (t ⊗ₜ[k] w) = α t ⊗ₜ[k] w := by
  induction t using t3_ind with
  | ht x y z => exact map12_4_tmul α x y z w
  | hadd a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | hadd2 a b z ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

private lemma map23_4_assoc_symm (α : T3 k V →ₗ[k] T2 k V) (x : V) (t : T3 k V) :
    map23_4 α ((assoc31 k V).symm (x ⊗ₜ[k] t)) =
      (TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] α t) := by
  induction t using t3_ind with
  | ht y z w => simp only [assoc31_symm_tmul, map23_4_tmul]
  | hadd a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | hadd2 a b w ha hb =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]

private lemma leg12_tmul_left (B : T2 k V →ₗ[k] T2 k V) (s : T2 k V) (w : V) :
    leg12 B (s ⊗ₜ[k] w) = B s ⊗ₜ[k] w := by
  induction s using t2_ind with
  | ht x y => exact leg12_tmul B x y w
  | hadd a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

private lemma leg23_assoc_symm (B : T2 k V →ₗ[k] T2 k V) (x : V) (s : T2 k V) :
    leg23 B ((TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] s)) =
      (TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] B s) := by
  induction s using t2_ind with
  | ht y z => simp only [TensorProduct.assoc_symm_tmul, leg23_tmul]
  | hadd a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

private lemma eval123_4_tmul_left (γ : T3 k V →ₗ[k] V) (t : T3 k V) (w : V) :
    eval123_4 γ (t ⊗ₜ[k] w) = γ t ⊗ₜ[k] w := by
  induction t using t3_ind with
  | ht x y z => exact eval123_4_tmul γ x y z w
  | hadd a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | hadd2 a b z ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

private lemma eval234_4_assoc_symm (γ : T3 k V →ₗ[k] V) (x : V) (t : T3 k V) :
    eval234_4 γ ((assoc31 k V).symm (x ⊗ₜ[k] t)) = x ⊗ₜ[k] γ t := by
  induction t using t3_ind with
  | ht y z w => simp only [assoc31_symm_tmul, eval234_4_tmul]
  | hadd a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | hadd2 a b w ha hb =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb]

private lemma mul12_tmul_left (M : T2 k V →ₗ[k] V) (s : T2 k V) (w : V) :
    mul12 M (s ⊗ₜ[k] w) = M s ⊗ₜ[k] w := by
  induction s using t2_ind with
  | ht x y => exact mul12_tmul M x y w
  | hadd a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

private lemma mul23_assoc_symm (M : T2 k V →ₗ[k] V) (x : V) (s : T2 k V) :
    mul23 M ((TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] s)) = x ⊗ₜ[k] M s := by
  induction s using t2_ind with
  | ht y z => simp only [TensorProduct.assoc_symm_tmul, mul23_tmul]
  | hadd a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

@[simp] theorem map12_4_neg (α : T3 k V →ₗ[k] T2 k V) : map12_4 (-α) = -map12_4 α := by
  apply ext4; intro x y z w; simp [TensorProduct.neg_tmul]

@[simp] theorem map12_4_sub (α₁ α₂ : T3 k V →ₗ[k] T2 k V) :
    map12_4 (α₁ - α₂) = map12_4 α₁ - map12_4 α₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.sub_tmul]

@[simp] theorem map23_4_neg (α : T3 k V →ₗ[k] T2 k V) : map23_4 (-α) = -map23_4 α := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_neg]

@[simp] theorem map23_4_sub (α₁ α₂ : T3 k V →ₗ[k] T2 k V) :
    map23_4 (α₁ - α₂) = map23_4 α₁ - map23_4 α₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_sub]

@[simp] theorem end123_4_zero : end123_4 (0 : T3 k V →ₗ[k] T3 k V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp] theorem end123_4_add (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    end123_4 (β₁ + β₂) = end123_4 β₁ + end123_4 β₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.add_tmul]

@[simp] theorem end123_4_smul (c : k) (β : T3 k V →ₗ[k] T3 k V) :
    end123_4 (c • β) = c • end123_4 β := by
  apply ext4; intro x y z w; simp [TensorProduct.smul_tmul]

@[simp] theorem end123_4_neg (β : T3 k V →ₗ[k] T3 k V) : end123_4 (-β) = -end123_4 β := by
  apply ext4; intro x y z w; simp [TensorProduct.neg_tmul]

@[simp] theorem end123_4_sub (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    end123_4 (β₁ - β₂) = end123_4 β₁ - end123_4 β₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.sub_tmul]

@[simp] theorem end123_4_comp (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    end123_4 (β₁ ∘ₗ β₂) = end123_4 β₁ ∘ₗ end123_4 β₂ := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, end123_4_tmul_left]

@[simp] theorem end234_4_zero : end234_4 (0 : T3 k V →ₗ[k] T3 k V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp] theorem end234_4_add (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    end234_4 (β₁ + β₂) = end234_4 β₁ + end234_4 β₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_add]

@[simp] theorem end234_4_smul (c : k) (β : T3 k V →ₗ[k] T3 k V) :
    end234_4 (c • β) = c • end234_4 β := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_smul]

@[simp] theorem end234_4_neg (β : T3 k V →ₗ[k] T3 k V) : end234_4 (-β) = -end234_4 β := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_neg]

@[simp] theorem end234_4_sub (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    end234_4 (β₁ - β₂) = end234_4 β₁ - end234_4 β₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_sub]

@[simp] theorem end234_4_comp (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    end234_4 (β₁ ∘ₗ β₂) = end234_4 β₁ ∘ₗ end234_4 β₂ := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, end234_4_tmul, end234_4_assoc_symm]

@[simp] theorem eval123_4_zero : eval123_4 (0 : T3 k V →ₗ[k] V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp] theorem eval123_4_add (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    eval123_4 (γ₁ + γ₂) = eval123_4 γ₁ + eval123_4 γ₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.add_tmul]

@[simp] theorem eval123_4_smul (c : k) (γ : T3 k V →ₗ[k] V) :
    eval123_4 (c • γ) = c • eval123_4 γ := by
  apply ext4; intro x y z w; simp [TensorProduct.smul_tmul]

@[simp] theorem eval123_4_neg (γ : T3 k V →ₗ[k] V) : eval123_4 (-γ) = -eval123_4 γ := by
  apply ext4; intro x y z w; simp [TensorProduct.neg_tmul]

@[simp] theorem eval123_4_sub (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    eval123_4 (γ₁ - γ₂) = eval123_4 γ₁ - eval123_4 γ₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.sub_tmul]

@[simp] theorem eval234_4_zero : eval234_4 (0 : T3 k V →ₗ[k] V) = 0 := by
  apply ext4; intro x y z w; simp

@[simp] theorem eval234_4_add (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    eval234_4 (γ₁ + γ₂) = eval234_4 γ₁ + eval234_4 γ₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_add]

@[simp] theorem eval234_4_smul (c : k) (γ : T3 k V →ₗ[k] V) :
    eval234_4 (c • γ) = c • eval234_4 γ := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_smul]

@[simp] theorem eval234_4_neg (γ : T3 k V →ₗ[k] V) : eval234_4 (-γ) = -eval234_4 γ := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_neg]

@[simp] theorem eval234_4_sub (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    eval234_4 (γ₁ - γ₂) = eval234_4 γ₁ - eval234_4 γ₂ := by
  apply ext4; intro x y z w; simp [TensorProduct.tmul_sub]

/-! ### Functoriality and disjoint-leg commutations on `T4 k V` -/

@[simp] theorem map12_4_comp_end123_4 (α : T3 k V →ₗ[k] T2 k V) (β : T3 k V →ₗ[k] T3 k V) :
    map12_4 (α ∘ₗ β) = map12_4 α ∘ₗ end123_4 β := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, end123_4_tmul, map12_4_tmul_left]

@[simp] theorem map23_4_comp_end234_4 (α : T3 k V →ₗ[k] T2 k V) (β : T3 k V →ₗ[k] T3 k V) :
    map23_4 (α ∘ₗ β) = map23_4 α ∘ₗ end234_4 β := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, map23_4_tmul, end234_4_tmul,
    map23_4_assoc_symm]

@[simp] theorem map12_4_comp_left (B : T2 k V →ₗ[k] T2 k V) (α : T3 k V →ₗ[k] T2 k V) :
    map12_4 (B ∘ₗ α) = leg12 B ∘ₗ map12_4 α := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, map12_4_tmul, leg12_tmul_left]

@[simp] theorem map23_4_comp_left (B : T2 k V →ₗ[k] T2 k V) (α : T3 k V →ₗ[k] T2 k V) :
    map23_4 (B ∘ₗ α) = leg23 B ∘ₗ map23_4 α := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, map23_4_tmul, leg23_assoc_symm]

@[simp] theorem eval123_4_comp_end123_4 (γ : T3 k V →ₗ[k] V) (β : T3 k V →ₗ[k] T3 k V) :
    eval123_4 (γ ∘ₗ β) = eval123_4 γ ∘ₗ end123_4 β := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, end123_4_tmul, eval123_4_tmul_left]

@[simp] theorem eval234_4_comp_end234_4 (γ : T3 k V →ₗ[k] V) (β : T3 k V →ₗ[k] T3 k V) :
    eval234_4 (γ ∘ₗ β) = eval234_4 γ ∘ₗ end234_4 β := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, eval234_4_tmul, end234_4_tmul,
    eval234_4_assoc_symm]

@[simp] theorem eval123_4_comp_left (M : T2 k V →ₗ[k] V) (α : T3 k V →ₗ[k] T2 k V) :
    eval123_4 (M ∘ₗ α) = mul12 M ∘ₗ map12_4 α := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, eval123_4_tmul, map12_4_tmul,
    mul12_tmul_left]

@[simp] theorem eval234_4_comp_left (M : T2 k V →ₗ[k] V) (α : T3 k V →ₗ[k] T2 k V) :
    eval234_4 (M ∘ₗ α) = mul23 M ∘ₗ map23_4 α := by
  apply ext4; intro x y z w
  simp only [LinearMap.coe_comp, Function.comp_apply, eval234_4_tmul, map23_4_tmul,
    mul23_assoc_symm]

/-- Canonical disjoint-leg commutation on `T4 k V`:
`leg34_4 S ∘ₗ leg12_4 R = leg12_4 R ∘ₗ leg34_4 S`. -/
theorem leg34_4_comp_leg12_4 (R S : T2 k V →ₗ[k] T2 k V) :
    leg34_4 S ∘ₗ leg12_4 R = leg12_4 R ∘ₗ leg34_4 S :=
  (leg12_4_comp_leg34_4 R S).symm

theorem leg34_4_comp_leg12_4_right (R S : T2 k V →ₗ[k] T2 k V) (f : W →ₗ[k] T4 k V) :
    leg34_4 S ∘ₗ leg12_4 R ∘ₗ f = leg12_4 R ∘ₗ leg34_4 S ∘ₗ f := by
  rw [← LinearMap.comp_assoc, leg34_4_comp_leg12_4, LinearMap.comp_assoc]

/-- Canonical disjoint-leg commutation between `mul12_4` and `leg34_4`. -/
theorem mul12_4_comp_leg34_4 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    mul12_4 μ ∘ₗ leg34_4 R = leg23 R ∘ₗ mul12_4 μ :=
  (leg23_3_comp_mul12_4 R μ).symm

theorem mul12_4_comp_leg34_4_right (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (f : W →ₗ[k] T4 k V) :
    mul12_4 μ ∘ₗ leg34_4 R ∘ₗ f = leg23 R ∘ₗ mul12_4 μ ∘ₗ f := by
  rw [← LinearMap.comp_assoc, mul12_4_comp_leg34_4, LinearMap.comp_assoc]

/-- Canonical disjoint-leg commutation between `mul34_4` and `leg12_4`. -/
theorem mul34_4_comp_leg12_4 (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    mul34_4 μ ∘ₗ leg12_4 R = leg12 R ∘ₗ mul34_4 μ :=
  (leg12_3_comp_mul34_4 R μ).symm

theorem mul34_4_comp_leg12_4_right (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (f : W →ₗ[k] T4 k V) :
    mul34_4 μ ∘ₗ leg12_4 R ∘ₗ f = leg12 R ∘ₗ mul34_4 μ ∘ₗ f := by
  rw [← LinearMap.comp_assoc, mul34_4_comp_leg12_4, LinearMap.comp_assoc]

/-- Canonical disjoint-leg commutation between `mul23` and `mul12_4`. -/
theorem mul23_comp_mul12_4 (μ ν : T2 k V →ₗ[k] V) :
    mul23 ν ∘ₗ mul12_4 μ = mul12 μ ∘ₗ mul34_4 ν :=
  (mul12_3_comp_mul34_4 μ ν).symm

theorem mul23_comp_mul12_4_right (μ ν : T2 k V →ₗ[k] V) (f : W →ₗ[k] T4 k V) :
    mul23 ν ∘ₗ mul12_4 μ ∘ₗ f = mul12 μ ∘ₗ mul34_4 ν ∘ₗ f := by
  rw [← LinearMap.comp_assoc, mul23_comp_mul12_4, LinearMap.comp_assoc]

end TensorLegIdentities

section DefectOperators

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The Yang–Baxter defect of a linear map $B : V^{\otimes 2} \to_k V^{\otimes 2}$:
$(B \otimes \mathbb{1})(\mathbb{1} \otimes B)(B \otimes \mathbb{1}) -
(\mathbb{1} \otimes B)(B \otimes \mathbb{1})(\mathbb{1} \otimes B)$. -/
def ybDefect (B : T2 k V →ₗ[k] T2 k V) : T3 k V →ₗ[k] T3 k V :=
  leg12 B ∘ₗ leg23 B ∘ₗ leg12 B - leg23 B ∘ₗ leg12 B ∘ₗ leg23 B

/-- The $\mathrm{YI}$ defect of a pair $(M, B)$ with $M : V^{\otimes 2} \to_k V$ and
$B : V^{\otimes 2} \to_k V^{\otimes 2}$:
$(M \otimes \mathbb{1})(\mathbb{1} \otimes B)(B \otimes \mathbb{1}) -
B \circ (\mathbb{1} \otimes M)$. -/
def yiDefect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) : T3 k V →ₗ[k] T2 k V :=
  mul12 M ∘ₗ leg23 B ∘ₗ leg12 B - B ∘ₗ mul23 M

/-- The $\mathrm{IY}$ defect of a pair $(M, B)$ with $M : V^{\otimes 2} \to_k V$ and
$B : V^{\otimes 2} \to_k V^{\otimes 2}$:
$(\mathbb{1} \otimes M)(B \otimes \mathbb{1})(\mathbb{1} \otimes B) -
B \circ (M \otimes \mathbb{1})$. -/
def iyDefect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) : T3 k V →ₗ[k] T2 k V :=
  mul23 M ∘ₗ leg12 B ∘ₗ leg23 B - B ∘ₗ mul12 M

/-- The associativity defect (associator) of a multiplication $M : V^{\otimes 2} \to_k V$:
$M \circ (M \otimes \mathbb{1}) - M \circ (\mathbb{1} \otimes M)$. -/
def assocDefect (M : T2 k V →ₗ[k] V) : T3 k V →ₗ[k] V :=
  M ∘ₗ mul12 M - M ∘ₗ mul23 M

theorem ybDefect_def (B : T2 k V →ₗ[k] T2 k V) :
    ybDefect B = leg12 B ∘ₗ leg23 B ∘ₗ leg12 B - leg23 B ∘ₗ leg12 B ∘ₗ leg23 B := rfl

theorem yiDefect_def (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    yiDefect M B = mul12 M ∘ₗ leg23 B ∘ₗ leg12 B - B ∘ₗ mul23 M := rfl

theorem iyDefect_def (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    iyDefect M B = mul23 M ∘ₗ leg12 B ∘ₗ leg23 B - B ∘ₗ mul12 M := rfl

theorem assocDefect_def (M : T2 k V →ₗ[k] V) :
    assocDefect M = M ∘ₗ mul12 M - M ∘ₗ mul23 M := rfl

@[simp] theorem ybDefect_tmul (B : T2 k V →ₗ[k] T2 k V) (x y z : V) :
    ybDefect B ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      leg12 B (leg23 B (B (x ⊗ₜ[k] y) ⊗ₜ[k] z)) -
        leg23 B (leg12 B ((TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] B (y ⊗ₜ[k] z)))) := rfl

@[simp] theorem yiDefect_tmul (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) (x y z : V) :
    yiDefect M B ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      mul12 M (leg23 B (B (x ⊗ₜ[k] y) ⊗ₜ[k] z)) - B (x ⊗ₜ[k] M (y ⊗ₜ[k] z)) := rfl

@[simp] theorem iyDefect_tmul (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) (x y z : V) :
    iyDefect M B ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      mul23 M (leg12 B ((TensorProduct.assoc k V V V).symm (x ⊗ₜ[k] B (y ⊗ₜ[k] z)))) -
        B (M (x ⊗ₜ[k] y) ⊗ₜ[k] z) := rfl

@[simp] theorem assocDefect_tmul (M : T2 k V →ₗ[k] V) (x y z : V) :
    assocDefect M ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      M (M (x ⊗ₜ[k] y) ⊗ₜ[k] z) - M (x ⊗ₜ[k] M (y ⊗ₜ[k] z)) := rfl

/-- `ybDefect B = 0` if and only if $B$ satisfies the Yang–Baxter equation. -/
@[grind =] theorem ybDefect_eq_zero_iff (B : T2 k V →ₗ[k] T2 k V) :
    ybDefect B = 0 ↔ IsYangBaxter B := sub_eq_zero

/-- `yiDefect M B = 0` if and only if $(M, B)$ satisfies the $\mathrm{YI}$ condition. -/
@[grind =] theorem yiDefect_eq_zero_iff (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    yiDefect M B = 0 ↔ IsYICond M B := sub_eq_zero

/-- `iyDefect M B = 0` if and only if $(M, B)$ satisfies the $\mathrm{IY}$ condition. -/
@[grind =] theorem iyDefect_eq_zero_iff (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    iyDefect M B = 0 ↔ IsIYCond M B := sub_eq_zero

/-- `assocDefect M = 0` if and only if $M$ is associative. -/
@[grind =] theorem assocDefect_eq_zero_iff (M : T2 k V →ₗ[k] V) :
    assocDefect M = 0 ↔ IsAssociativeMul M := sub_eq_zero

private lemma end123_4_ybDefect (B : T2 k V →ₗ[k] T2 k V) :
    end123_4 (ybDefect B) =
      leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg12_4 B - leg23_4 B ∘ₗ leg12_4 B ∘ₗ leg23_4 B := by
  simp [ybDefect]

private lemma end234_4_ybDefect (B : T2 k V →ₗ[k] T2 k V) :
    end234_4 (ybDefect B) =
      leg23_4 B ∘ₗ leg34_4 B ∘ₗ leg23_4 B - leg34_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B := by
  simp [ybDefect]

private lemma map12_4_yiDefect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    map12_4 (yiDefect M B) =
      mul12_4 M ∘ₗ leg23_4 B ∘ₗ leg12_4 B - leg12 B ∘ₗ mul23_4 M := by
  simp [yiDefect]

private lemma map23_4_yiDefect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    map23_4 (yiDefect M B) =
      mul23_4 M ∘ₗ leg34_4 B ∘ₗ leg23_4 B - leg23 B ∘ₗ mul34_4 M := by
  simp [yiDefect]

private lemma map12_4_iyDefect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    map12_4 (iyDefect M B) =
      mul23_4 M ∘ₗ leg12_4 B ∘ₗ leg23_4 B - leg12 B ∘ₗ mul12_4 M := by
  simp [iyDefect]

private lemma map23_4_iyDefect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    map23_4 (iyDefect M B) =
      mul34_4 M ∘ₗ leg23_4 B ∘ₗ leg34_4 B - leg23 B ∘ₗ mul23_4 M := by
  simp [iyDefect]

private lemma eval123_4_assocDefect (M : T2 k V →ₗ[k] V) :
    eval123_4 (assocDefect M) = mul12 M ∘ₗ mul12_4 M - mul12 M ∘ₗ mul23_4 M := by
  simp [assocDefect]

private lemma eval234_4_assocDefect (M : T2 k V →ₗ[k] V) :
    eval234_4 (assocDefect M) = mul23 M ∘ₗ mul23_4 M - mul23 M ∘ₗ mul34_4 M := by
  simp [assocDefect]

end DefectOperators

section ThirdDifferentials

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The degree-3 Yang–Baxter differential $\delta^3_{\mathrm{YB}}(B)(\beta) :
V^{\otimes 4} \to_k V^{\otimes 4}$ for $B : V^{\otimes 2} \to_k V^{\otimes 2}$ and
$\beta : V^{\otimes 3} \to_k V^{\otimes 3}$. -/
def d3YB (B : T2 k V →ₗ[k] T2 k V) (β : T3 k V →ₗ[k] T3 k V) : T4 k V →ₗ[k] T4 k V :=
  (leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B ∘ₗ end123_4 β +
   leg12_4 B ∘ₗ end234_4 β ∘ₗ leg12_4 B ∘ₗ leg23_4 B +
   leg34_4 B ∘ₗ end123_4 β ∘ₗ leg34_4 B ∘ₗ leg23_4 B +
   leg34_4 B ∘ₗ leg23_4 B ∘ₗ leg12_4 B ∘ₗ end234_4 β) -
  (end123_4 β ∘ₗ leg34_4 B ∘ₗ leg23_4 B ∘ₗ leg12_4 B +
   leg23_4 B ∘ₗ leg12_4 B ∘ₗ end234_4 β ∘ₗ leg12_4 B +
   leg23_4 B ∘ₗ leg34_4 B ∘ₗ end123_4 β ∘ₗ leg34_4 B +
   end234_4 β ∘ₗ leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B)

/-- The first mixed $\mathrm{YI}$ degree-3 differential
$\delta^{3,1}_{\mathrm{YI}}(\beta, \alpha) : V^{\otimes 4} \to_k V^{\otimes 3}$ for
$\beta : V^{\otimes 3} \to_k V^{\otimes 3}$ and $\alpha : V^{\otimes 3} \to_k V^{\otimes 2}$. -/
def d3YI1 (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β : T3 k V →ₗ[k] T3 k V) (α : T3 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T3 k V :=
  (leg12 B ∘ₗ map23_4 α ∘ₗ leg12_4 B +
   map12_4 α ∘ₗ leg34_4 B ∘ₗ leg23_4 B ∘ₗ leg12_4 B) -
  (mul12_4 M ∘ₗ leg23_4 B ∘ₗ leg34_4 B ∘ₗ end123_4 β +
   mul12_4 M ∘ₗ end234_4 β ∘ₗ leg12_4 B ∘ₗ leg23_4 B) +
  (β ∘ₗ mul34_4 M -
   (leg23 B ∘ₗ leg12 B ∘ₗ map23_4 α +
    leg23 B ∘ₗ map12_4 α ∘ₗ leg34_4 B ∘ₗ leg23_4 B))

/-- The first mixed $\mathrm{IY}$ degree-3 differential
$\delta^{3,1}_{\mathrm{IY}}(\beta, \alpha') : V^{\otimes 4} \to_k V^{\otimes 3}$ for
$\beta : V^{\otimes 3} \to_k V^{\otimes 3}$ and
$\alpha' : V^{\otimes 3} \to_k V^{\otimes 2}$. -/
def d3IY1 (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β : T3 k V →ₗ[k] T3 k V) (α' : T3 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T3 k V :=
  (leg23 B ∘ₗ map12_4 α' ∘ₗ leg34_4 B +
   map23_4 α' ∘ₗ leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B) +
  (mul34_4 M ∘ₗ leg23_4 B ∘ₗ leg12_4 B ∘ₗ end234_4 β +
   mul34_4 M ∘ₗ end123_4 β ∘ₗ leg34_4 B ∘ₗ leg23_4 B) +
  (- (β ∘ₗ mul12_4 M) -
   (leg12 B ∘ₗ leg23 B ∘ₗ map12_4 α' +
    leg12 B ∘ₗ map23_4 α' ∘ₗ leg12_4 B ∘ₗ leg23_4 B))

/-- The second mixed $\mathrm{YI}$ degree-3 differential
$\delta^{3,2}_{\mathrm{YI}}(\alpha, \alpha') : V^{\otimes 4} \to_k V^{\otimes 2}$ for
$\alpha, \alpha' : V^{\otimes 3} \to_k V^{\otimes 2}$. -/
def d3YI2 (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α α' : T3 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T2 k V :=
  (mul23 M ∘ₗ map12_4 α ∘ₗ leg34_4 B ∘ₗ leg23_4 B +
   mul23 M ∘ₗ leg12 B ∘ₗ map23_4 α +
   α' ∘ₗ mul34_4 M) -
  (mul12 M ∘ₗ map23_4 α' ∘ₗ leg12_4 B ∘ₗ leg23_4 B +
   mul12 M ∘ₗ leg23 B ∘ₗ map12_4 α' +
   α ∘ₗ mul12_4 M)

/-- The second mixed $\mathrm{IY}$ degree-3 differential
$\delta^{3,2}_{\mathrm{IY}}(\alpha, \alpha') : V^{\otimes 4} \to_k V^{\otimes 2}$, given by
$-\delta^{3,2}_{\mathrm{YI}}(\alpha, \alpha')$. -/
def d3IY2 (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α α' : T3 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T2 k V :=
  - d3YI2 M B α α'

/-- The third mixed $\mathrm{YI}$ degree-3 differential
$\delta^{3,3}_{\mathrm{YI}}(\alpha, \gamma) : V^{\otimes 4} \to_k V^{\otimes 2}$ for
$\alpha : V^{\otimes 3} \to_k V^{\otimes 2}$ and $\gamma : V^{\otimes 3} \to_k V$. -/
def d3YI3 (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) : T4 k V →ₗ[k] T2 k V :=
  (eval123_4 γ ∘ₗ leg34_4 B ∘ₗ leg23_4 B ∘ₗ leg12_4 B - B ∘ₗ eval234_4 γ) +
  ((mul12 M ∘ₗ map23_4 α ∘ₗ leg12_4 B + α ∘ₗ mul34_4 M) -
   (mul12 M ∘ₗ leg23 B ∘ₗ map12_4 α + α ∘ₗ mul23_4 M))

/-- The third mixed $\mathrm{IY}$ degree-3 differential
$\delta^{3,3}_{\mathrm{IY}}(\alpha', \gamma) : V^{\otimes 4} \to_k V^{\otimes 2}$ for
$\alpha' : V^{\otimes 3} \to_k V^{\otimes 2}$ and $\gamma : V^{\otimes 3} \to_k V$. -/
def d3IY3 (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α' : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) : T4 k V →ₗ[k] T2 k V :=
  (B ∘ₗ eval123_4 γ - eval234_4 γ ∘ₗ leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B) +
  ((mul23 M ∘ₗ map12_4 α' ∘ₗ leg34_4 B + α' ∘ₗ mul12_4 M) -
   (mul23 M ∘ₗ leg12 B ∘ₗ map23_4 α' + α' ∘ₗ mul23_4 M))

/-- The degree-3 Hochschild differential $\delta^3_{\mathrm{H}}(M)(\gamma) :
V^{\otimes 4} \to_k V$ for $M : V^{\otimes 2} \to_k V$ and $\gamma : V^{\otimes 3} \to_k V$. -/
def d3H (M : T2 k V →ₗ[k] V) (γ : T3 k V →ₗ[k] V) : T4 k V →ₗ[k] V :=
  M ∘ₗ eval123_4 γ + M ∘ₗ eval234_4 γ + γ ∘ₗ mul23_4 M - γ ∘ₗ mul12_4 M - γ ∘ₗ mul34_4 M

theorem d3YB_def (B : T2 k V →ₗ[k] T2 k V) (β : T3 k V →ₗ[k] T3 k V) :
    d3YB B β =
      (leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B ∘ₗ end123_4 β +
       leg12_4 B ∘ₗ end234_4 β ∘ₗ leg12_4 B ∘ₗ leg23_4 B +
       leg34_4 B ∘ₗ end123_4 β ∘ₗ leg34_4 B ∘ₗ leg23_4 B +
       leg34_4 B ∘ₗ leg23_4 B ∘ₗ leg12_4 B ∘ₗ end234_4 β) -
      (end123_4 β ∘ₗ leg34_4 B ∘ₗ leg23_4 B ∘ₗ leg12_4 B +
       leg23_4 B ∘ₗ leg12_4 B ∘ₗ end234_4 β ∘ₗ leg12_4 B +
       leg23_4 B ∘ₗ leg34_4 B ∘ₗ end123_4 β ∘ₗ leg34_4 B +
       end234_4 β ∘ₗ leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B) := rfl

theorem d3YI1_def (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β : T3 k V →ₗ[k] T3 k V) (α : T3 k V →ₗ[k] T2 k V) :
    d3YI1 M B β α =
      (leg12 B ∘ₗ map23_4 α ∘ₗ leg12_4 B + map12_4 α ∘ₗ leg34_4 B ∘ₗ leg23_4 B ∘ₗ leg12_4 B) -
      (mul12_4 M ∘ₗ leg23_4 B ∘ₗ leg34_4 B ∘ₗ end123_4 β +
        mul12_4 M ∘ₗ end234_4 β ∘ₗ leg12_4 B ∘ₗ leg23_4 B) +
      (β ∘ₗ mul34_4 M -
        (leg23 B ∘ₗ leg12 B ∘ₗ map23_4 α + leg23 B ∘ₗ map12_4 α ∘ₗ leg34_4 B ∘ₗ leg23_4 B)) := rfl

theorem d3IY1_def (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β : T3 k V →ₗ[k] T3 k V) (α' : T3 k V →ₗ[k] T2 k V) :
    d3IY1 M B β α' =
      (leg23 B ∘ₗ map12_4 α' ∘ₗ leg34_4 B + map23_4 α' ∘ₗ leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B) +
      (mul34_4 M ∘ₗ leg23_4 B ∘ₗ leg12_4 B ∘ₗ end234_4 β +
        mul34_4 M ∘ₗ end123_4 β ∘ₗ leg34_4 B ∘ₗ leg23_4 B) +
      (- (β ∘ₗ mul12_4 M) -
        (leg12 B ∘ₗ leg23 B ∘ₗ map12_4 α' + leg12 B ∘ₗ map23_4 α' ∘ₗ leg12_4 B ∘ₗ leg23_4 B)) := rfl

theorem d3YI2_def (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α α' : T3 k V →ₗ[k] T2 k V) :
    d3YI2 M B α α' =
      (mul23 M ∘ₗ map12_4 α ∘ₗ leg34_4 B ∘ₗ leg23_4 B +
        mul23 M ∘ₗ leg12 B ∘ₗ map23_4 α + α' ∘ₗ mul34_4 M) -
      (mul12 M ∘ₗ map23_4 α' ∘ₗ leg12_4 B ∘ₗ leg23_4 B +
        mul12 M ∘ₗ leg23 B ∘ₗ map12_4 α' + α ∘ₗ mul12_4 M) := rfl

theorem d3IY2_def (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α α' : T3 k V →ₗ[k] T2 k V) :
    d3IY2 M B α α' = - d3YI2 M B α α' := rfl

theorem d3YI3_def (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) :
    d3YI3 M B α γ =
      (eval123_4 γ ∘ₗ leg34_4 B ∘ₗ leg23_4 B ∘ₗ leg12_4 B - B ∘ₗ eval234_4 γ) +
      ((mul12 M ∘ₗ map23_4 α ∘ₗ leg12_4 B + α ∘ₗ mul34_4 M) -
       (mul12 M ∘ₗ leg23 B ∘ₗ map12_4 α + α ∘ₗ mul23_4 M)) := rfl

theorem d3IY3_def (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α' : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) :
    d3IY3 M B α' γ =
      (B ∘ₗ eval123_4 γ - eval234_4 γ ∘ₗ leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B) +
      ((mul23 M ∘ₗ map12_4 α' ∘ₗ leg34_4 B + α' ∘ₗ mul12_4 M) -
       (mul23 M ∘ₗ leg12 B ∘ₗ map23_4 α' + α' ∘ₗ mul23_4 M)) := rfl

theorem d3H_def (M : T2 k V →ₗ[k] V) (γ : T3 k V →ₗ[k] V) :
    d3H M γ =
      M ∘ₗ eval123_4 γ + M ∘ₗ eval234_4 γ + γ ∘ₗ mul23_4 M - γ ∘ₗ mul12_4 M - γ ∘ₗ mul34_4 M := rfl

@[simp] theorem d3H_tmul (M : T2 k V →ₗ[k] V) (γ : T3 k V →ₗ[k] V) (x y z w : V) :
    d3H M γ (((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) =
      M (γ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) + M (x ⊗ₜ[k] γ ((y ⊗ₜ[k] z) ⊗ₜ[k] w)) +
        γ ((x ⊗ₜ[k] M (y ⊗ₜ[k] z)) ⊗ₜ[k] w) - γ ((M (x ⊗ₜ[k] y) ⊗ₜ[k] z) ⊗ₜ[k] w) -
        γ ((x ⊗ₜ[k] y) ⊗ₜ[k] M (z ⊗ₜ[k] w)) := rfl

/-! ### Linearity of the degree-3 differentials in their 3-cochain arguments -/

@[simp] theorem d3YB_zero (B : T2 k V →ₗ[k] T2 k V) : d3YB B 0 = 0 := by simp [d3YB]

@[simp] theorem d3YB_add (B : T2 k V →ₗ[k] T2 k V) (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    d3YB B (β₁ + β₂) = d3YB B β₁ + d3YB B β₂ := by
  simp only [d3YB, end123_4_add, end234_4_add, LinearMap.comp_add, LinearMap.add_comp]
  abel

@[simp] theorem d3YB_smul (B : T2 k V →ₗ[k] T2 k V) (c : k) (β : T3 k V →ₗ[k] T3 k V) :
    d3YB B (c • β) = c • d3YB B β := by
  simp only [d3YB, end123_4_smul, end234_4_smul, LinearMap.comp_smul, LinearMap.smul_comp,
    smul_add, smul_sub]

@[simp] theorem d3YB_neg (B : T2 k V →ₗ[k] T2 k V) (β : T3 k V →ₗ[k] T3 k V) :
    d3YB B (-β) = -d3YB B β := by
  rw [← neg_one_smul k β, d3YB_smul]
  exact neg_one_smul k (d3YB B β)

@[simp] theorem d3YB_sub (B : T2 k V →ₗ[k] T2 k V) (β₁ β₂ : T3 k V →ₗ[k] T3 k V) :
    d3YB B (β₁ - β₂) = d3YB B β₁ - d3YB B β₂ := by
  rw [sub_eq_add_neg, d3YB_add, d3YB_neg, ← sub_eq_add_neg]

@[simp] theorem d3YI1_zero (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3YI1 M B 0 0 = 0 := by simp [d3YI1]

@[simp] theorem d3YI1_add (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β₁ β₂ : T3 k V →ₗ[k] T3 k V) (α₁ α₂ : T3 k V →ₗ[k] T2 k V) :
    d3YI1 M B (β₁ + β₂) (α₁ + α₂) = d3YI1 M B β₁ α₁ + d3YI1 M B β₂ α₂ := by
  simp only [d3YI1, end123_4_add, end234_4_add, map12_4_add, map23_4_add,
    LinearMap.comp_add, LinearMap.add_comp]
  abel

@[simp] theorem d3YI1_smul (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (c : k) (β : T3 k V →ₗ[k] T3 k V) (α : T3 k V →ₗ[k] T2 k V) :
    d3YI1 M B (c • β) (c • α) = c • d3YI1 M B β α := by
  simp only [d3YI1, end123_4_smul, end234_4_smul, map12_4_smul, map23_4_smul,
    LinearMap.comp_smul, LinearMap.smul_comp, smul_add, smul_sub]

@[simp] theorem d3YI1_neg (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β : T3 k V →ₗ[k] T3 k V) (α : T3 k V →ₗ[k] T2 k V) :
    d3YI1 M B (-β) (-α) = -d3YI1 M B β α := by
  rw [← neg_one_smul k β, ← neg_one_smul k α, d3YI1_smul]
  exact neg_one_smul k (d3YI1 M B β α)

@[simp] theorem d3YI1_sub (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β₁ β₂ : T3 k V →ₗ[k] T3 k V) (α₁ α₂ : T3 k V →ₗ[k] T2 k V) :
    d3YI1 M B (β₁ - β₂) (α₁ - α₂) = d3YI1 M B β₁ α₁ - d3YI1 M B β₂ α₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, d3YI1_add, d3YI1_neg, ← sub_eq_add_neg]

@[simp] theorem d3IY1_zero (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3IY1 M B 0 0 = 0 := by simp [d3IY1]

@[simp] theorem d3IY1_add (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β₁ β₂ : T3 k V →ₗ[k] T3 k V) (α'₁ α'₂ : T3 k V →ₗ[k] T2 k V) :
    d3IY1 M B (β₁ + β₂) (α'₁ + α'₂) = d3IY1 M B β₁ α'₁ + d3IY1 M B β₂ α'₂ := by
  simp only [d3IY1, end123_4_add, end234_4_add, map12_4_add, map23_4_add,
    LinearMap.comp_add, LinearMap.add_comp]
  abel

@[simp] theorem d3IY1_smul (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (c : k) (β : T3 k V →ₗ[k] T3 k V) (α' : T3 k V →ₗ[k] T2 k V) :
    d3IY1 M B (c • β) (c • α') = c • d3IY1 M B β α' := by
  simp only [d3IY1, end123_4_smul, end234_4_smul, map12_4_smul, map23_4_smul,
    LinearMap.comp_smul, LinearMap.smul_comp, smul_add, smul_sub, smul_neg]

@[simp] theorem d3IY1_neg (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β : T3 k V →ₗ[k] T3 k V) (α' : T3 k V →ₗ[k] T2 k V) :
    d3IY1 M B (-β) (-α') = -d3IY1 M B β α' := by
  rw [← neg_one_smul k β, ← neg_one_smul k α', d3IY1_smul]
  exact neg_one_smul k (d3IY1 M B β α')

@[simp] theorem d3IY1_sub (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β₁ β₂ : T3 k V →ₗ[k] T3 k V) (α'₁ α'₂ : T3 k V →ₗ[k] T2 k V) :
    d3IY1 M B (β₁ - β₂) (α'₁ - α'₂) = d3IY1 M B β₁ α'₁ - d3IY1 M B β₂ α'₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, d3IY1_add, d3IY1_neg, ← sub_eq_add_neg]

@[simp] theorem d3YI2_zero (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3YI2 M B 0 0 = 0 := by simp [d3YI2]

@[simp] theorem d3YI2_add (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α₁ α₂ α'₁ α'₂ : T3 k V →ₗ[k] T2 k V) :
    d3YI2 M B (α₁ + α₂) (α'₁ + α'₂) = d3YI2 M B α₁ α'₁ + d3YI2 M B α₂ α'₂ := by
  simp only [d3YI2, map12_4_add, map23_4_add, LinearMap.comp_add, LinearMap.add_comp]
  abel

@[simp] theorem d3YI2_smul (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (c : k) (α α' : T3 k V →ₗ[k] T2 k V) :
    d3YI2 M B (c • α) (c • α') = c • d3YI2 M B α α' := by
  simp only [d3YI2, map12_4_smul, map23_4_smul, LinearMap.comp_smul, LinearMap.smul_comp,
    smul_add, smul_sub]

@[simp] theorem d3YI2_neg (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α α' : T3 k V →ₗ[k] T2 k V) :
    d3YI2 M B (-α) (-α') = -d3YI2 M B α α' := by
  rw [← neg_one_smul k α, ← neg_one_smul k α', d3YI2_smul]
  exact neg_one_smul k (d3YI2 M B α α')

@[simp] theorem d3YI2_sub (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α₁ α₂ α'₁ α'₂ : T3 k V →ₗ[k] T2 k V) :
    d3YI2 M B (α₁ - α₂) (α'₁ - α'₂) = d3YI2 M B α₁ α'₁ - d3YI2 M B α₂ α'₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, d3YI2_add, d3YI2_neg, ← sub_eq_add_neg]

@[simp] theorem d3IY2_zero (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3IY2 M B 0 0 = 0 := by simp [d3IY2]

@[simp] theorem d3IY2_add (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α₁ α₂ α'₁ α'₂ : T3 k V →ₗ[k] T2 k V) :
    d3IY2 M B (α₁ + α₂) (α'₁ + α'₂) = d3IY2 M B α₁ α'₁ + d3IY2 M B α₂ α'₂ := by
  rw [d3IY2_def, d3IY2_def, d3IY2_def, d3YI2_add, neg_add]

@[simp] theorem d3IY2_smul (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (c : k) (α α' : T3 k V →ₗ[k] T2 k V) :
    d3IY2 M B (c • α) (c • α') = c • d3IY2 M B α α' := by
  rw [d3IY2_def, d3IY2_def, d3YI2_smul, smul_neg]

@[simp] theorem d3IY2_neg (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α α' : T3 k V →ₗ[k] T2 k V) :
    d3IY2 M B (-α) (-α') = -d3IY2 M B α α' := by
  rw [d3IY2_def, d3IY2_def, d3YI2_neg]

@[simp] theorem d3IY2_sub (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α₁ α₂ α'₁ α'₂ : T3 k V →ₗ[k] T2 k V) :
    d3IY2 M B (α₁ - α₂) (α'₁ - α'₂) = d3IY2 M B α₁ α'₁ - d3IY2 M B α₂ α'₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, d3IY2_add, d3IY2_neg, ← sub_eq_add_neg]

@[simp] theorem d3YI3_zero (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3YI3 M B 0 0 = 0 := by simp [d3YI3]

@[simp] theorem d3YI3_add (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α₁ α₂ : T3 k V →ₗ[k] T2 k V) (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    d3YI3 M B (α₁ + α₂) (γ₁ + γ₂) = d3YI3 M B α₁ γ₁ + d3YI3 M B α₂ γ₂ := by
  simp only [d3YI3, eval123_4_add, eval234_4_add, map12_4_add, map23_4_add,
    LinearMap.comp_add, LinearMap.add_comp]
  abel

@[simp] theorem d3YI3_smul (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (c : k) (α : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) :
    d3YI3 M B (c • α) (c • γ) = c • d3YI3 M B α γ := by
  simp only [d3YI3, eval123_4_smul, eval234_4_smul, map12_4_smul, map23_4_smul,
    LinearMap.comp_smul, LinearMap.smul_comp, smul_add, smul_sub]

@[simp] theorem d3YI3_neg (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) :
    d3YI3 M B (-α) (-γ) = -d3YI3 M B α γ := by
  rw [← neg_one_smul k α, ← neg_one_smul k γ, d3YI3_smul]
  exact neg_one_smul k (d3YI3 M B α γ)

@[simp] theorem d3YI3_sub (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α₁ α₂ : T3 k V →ₗ[k] T2 k V) (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    d3YI3 M B (α₁ - α₂) (γ₁ - γ₂) = d3YI3 M B α₁ γ₁ - d3YI3 M B α₂ γ₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, d3YI3_add, d3YI3_neg, ← sub_eq_add_neg]

@[simp] theorem d3IY3_zero (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3IY3 M B 0 0 = 0 := by simp [d3IY3]

@[simp] theorem d3IY3_add (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α'₁ α'₂ : T3 k V →ₗ[k] T2 k V) (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    d3IY3 M B (α'₁ + α'₂) (γ₁ + γ₂) = d3IY3 M B α'₁ γ₁ + d3IY3 M B α'₂ γ₂ := by
  simp only [d3IY3, eval123_4_add, eval234_4_add, map12_4_add, map23_4_add,
    LinearMap.comp_add, LinearMap.add_comp]
  abel

@[simp] theorem d3IY3_smul (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (c : k) (α' : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) :
    d3IY3 M B (c • α') (c • γ) = c • d3IY3 M B α' γ := by
  simp only [d3IY3, eval123_4_smul, eval234_4_smul, map12_4_smul, map23_4_smul,
    LinearMap.comp_smul, LinearMap.smul_comp, smul_add, smul_sub]

@[simp] theorem d3IY3_neg (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α' : T3 k V →ₗ[k] T2 k V) (γ : T3 k V →ₗ[k] V) :
    d3IY3 M B (-α') (-γ) = -d3IY3 M B α' γ := by
  rw [← neg_one_smul k α', ← neg_one_smul k γ, d3IY3_smul]
  exact neg_one_smul k (d3IY3 M B α' γ)

@[simp] theorem d3IY3_sub (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (α'₁ α'₂ : T3 k V →ₗ[k] T2 k V) (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    d3IY3 M B (α'₁ - α'₂) (γ₁ - γ₂) = d3IY3 M B α'₁ γ₁ - d3IY3 M B α'₂ γ₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, d3IY3_add, d3IY3_neg, ← sub_eq_add_neg]

@[simp] theorem d3H_zero (M : T2 k V →ₗ[k] V) : d3H M 0 = 0 := by simp [d3H]

@[simp] theorem d3H_add (M : T2 k V →ₗ[k] V) (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    d3H M (γ₁ + γ₂) = d3H M γ₁ + d3H M γ₂ := by
  simp only [d3H, eval123_4_add, eval234_4_add, LinearMap.comp_add, LinearMap.add_comp]
  abel

@[simp] theorem d3H_smul (M : T2 k V →ₗ[k] V) (c : k) (γ : T3 k V →ₗ[k] V) :
    d3H M (c • γ) = c • d3H M γ := by
  simp only [d3H, eval123_4_smul, eval234_4_smul, LinearMap.comp_smul, LinearMap.smul_comp,
    smul_add, smul_sub]

@[simp] theorem d3H_neg (M : T2 k V →ₗ[k] V) (γ : T3 k V →ₗ[k] V) :
    d3H M (-γ) = -d3H M γ := by
  rw [← neg_one_smul k γ, d3H_smul]
  exact neg_one_smul k (d3H M γ)

@[simp] theorem d3H_sub (M : T2 k V →ₗ[k] V) (γ₁ γ₂ : T3 k V →ₗ[k] V) :
    d3H M (γ₁ - γ₂) = d3H M γ₁ - d3H M γ₂ := by
  rw [sub_eq_add_neg, d3H_add, d3H_neg, ← sub_eq_add_neg]

/-- `d3YB B` bundled as a $k$-linear map in $\beta$. -/
def d3YBLinear (B : T2 k V →ₗ[k] T2 k V) :
    (T3 k V →ₗ[k] T3 k V) →ₗ[k] (T4 k V →ₗ[k] T4 k V) where
  toFun := d3YB B
  map_add' := d3YB_add B
  map_smul' c β := d3YB_smul B c β

@[simp] theorem d3YBLinear_apply (B : T2 k V →ₗ[k] T2 k V) (β : T3 k V →ₗ[k] T3 k V) :
    d3YBLinear B β = d3YB B β := rfl

/-- `d3YI1 M B` bundled as a $k$-linear map in $(\beta, \alpha)$. -/
def d3YI1Linear (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    (T3 k V →ₗ[k] T3 k V) × (T3 k V →ₗ[k] T2 k V) →ₗ[k] (T4 k V →ₗ[k] T3 k V) where
  toFun p := d3YI1 M B p.1 p.2
  map_add' p q := d3YI1_add M B p.1 q.1 p.2 q.2
  map_smul' c p := d3YI1_smul M B c p.1 p.2

@[simp] theorem d3YI1Linear_apply (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (p : (T3 k V →ₗ[k] T3 k V) × (T3 k V →ₗ[k] T2 k V)) :
    d3YI1Linear M B p = d3YI1 M B p.1 p.2 := rfl

/-- `d3IY1 M B` bundled as a $k$-linear map in $(\beta, \alpha')$. -/
def d3IY1Linear (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    (T3 k V →ₗ[k] T3 k V) × (T3 k V →ₗ[k] T2 k V) →ₗ[k] (T4 k V →ₗ[k] T3 k V) where
  toFun p := d3IY1 M B p.1 p.2
  map_add' p q := d3IY1_add M B p.1 q.1 p.2 q.2
  map_smul' c p := d3IY1_smul M B c p.1 p.2

@[simp] theorem d3IY1Linear_apply (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (p : (T3 k V →ₗ[k] T3 k V) × (T3 k V →ₗ[k] T2 k V)) :
    d3IY1Linear M B p = d3IY1 M B p.1 p.2 := rfl

/-- `d3YI2 M B` bundled as a $k$-linear map in $(\alpha, \alpha')$. -/
def d3YI2Linear (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    (T3 k V →ₗ[k] T2 k V) × (T3 k V →ₗ[k] T2 k V) →ₗ[k] (T4 k V →ₗ[k] T2 k V) where
  toFun p := d3YI2 M B p.1 p.2
  map_add' p q := d3YI2_add M B p.1 q.1 p.2 q.2
  map_smul' c p := d3YI2_smul M B c p.1 p.2

@[simp] theorem d3YI2Linear_apply (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (p : (T3 k V →ₗ[k] T2 k V) × (T3 k V →ₗ[k] T2 k V)) :
    d3YI2Linear M B p = d3YI2 M B p.1 p.2 := rfl

/-- `d3IY2 M B` bundled as a $k$-linear map in $(\alpha, \alpha')$. -/
def d3IY2Linear (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    (T3 k V →ₗ[k] T2 k V) × (T3 k V →ₗ[k] T2 k V) →ₗ[k] (T4 k V →ₗ[k] T2 k V) where
  toFun p := d3IY2 M B p.1 p.2
  map_add' p q := d3IY2_add M B p.1 q.1 p.2 q.2
  map_smul' c p := d3IY2_smul M B c p.1 p.2

@[simp] theorem d3IY2Linear_apply (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (p : (T3 k V →ₗ[k] T2 k V) × (T3 k V →ₗ[k] T2 k V)) :
    d3IY2Linear M B p = d3IY2 M B p.1 p.2 := rfl

/-- `d3YI3 M B` bundled as a $k$-linear map in $(\alpha, \gamma)$. -/
def d3YI3Linear (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    (T3 k V →ₗ[k] T2 k V) × (T3 k V →ₗ[k] V) →ₗ[k] (T4 k V →ₗ[k] T2 k V) where
  toFun p := d3YI3 M B p.1 p.2
  map_add' p q := d3YI3_add M B p.1 q.1 p.2 q.2
  map_smul' c p := d3YI3_smul M B c p.1 p.2

@[simp] theorem d3YI3Linear_apply (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (p : (T3 k V →ₗ[k] T2 k V) × (T3 k V →ₗ[k] V)) :
    d3YI3Linear M B p = d3YI3 M B p.1 p.2 := rfl

/-- `d3IY3 M B` bundled as a $k$-linear map in $(\alpha', \gamma)$. -/
def d3IY3Linear (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    (T3 k V →ₗ[k] T2 k V) × (T3 k V →ₗ[k] V) →ₗ[k] (T4 k V →ₗ[k] T2 k V) where
  toFun p := d3IY3 M B p.1 p.2
  map_add' p q := d3IY3_add M B p.1 q.1 p.2 q.2
  map_smul' c p := d3IY3_smul M B c p.1 p.2

@[simp] theorem d3IY3Linear_apply (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (p : (T3 k V →ₗ[k] T2 k V) × (T3 k V →ₗ[k] V)) :
    d3IY3Linear M B p = d3IY3 M B p.1 p.2 := rfl

/-- `d3H M` bundled as a $k$-linear map in $\gamma$. -/
def d3HLinear (M : T2 k V →ₗ[k] V) : (T3 k V →ₗ[k] V) →ₗ[k] (T4 k V →ₗ[k] V) where
  toFun := d3H M
  map_add' := d3H_add M
  map_smul' c γ := d3H_smul M c γ

@[simp] theorem d3HLinear_apply (M : T2 k V →ₗ[k] V) (γ : T3 k V →ₗ[k] V) :
    d3HLinear M γ = d3H M γ := rfl

end ThirdDifferentials

section UniversalDefectIdentities

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Universal 4-tensor Yang–Baxter defect identity: $\delta^3_{\mathrm{YB}}(B)(\Theta_2(B)) = 0$
for any $k$-linear operator $B : V^{\otimes 2} \to_k V^{\otimes 2}$. -/
theorem d3YB_ybDefect (B : T2 k V →ₗ[k] T2 k V) :
    d3YB B (ybDefect B) = 0 := by
  rw [d3YB_def, end123_4_ybDefect, end234_4_ybDefect]
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
    leg34_4_comp_leg12_4, leg34_4_comp_leg12_4_right]
  abel

/-- Universal 4-tensor first mixed $\mathrm{YI}$ defect identity:
$\delta^{3,1}_{\mathrm{YI}}(\Theta_2(B), \mathrm{yiDefect}(M, B)) = 0$ for arbitrary $(M, B)$. -/
theorem d3YI1_defect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3YI1 M B (ybDefect B) (yiDefect M B) = 0 := by
  rw [d3YI1_def, map12_4_yiDefect, map23_4_yiDefect, end123_4_ybDefect, end234_4_ybDefect,
    ybDefect_def]
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
    leg34_4_comp_leg12_4_right, mul12_4_comp_leg34_4_right, mul34_4_comp_leg12_4]
  abel

/-- Universal 4-tensor first mixed $\mathrm{IY}$ defect identity:
$\delta^{3,1}_{\mathrm{IY}}(\Theta_2(B), \mathrm{iyDefect}(M, B)) = 0$ for arbitrary $(M, B)$. -/
theorem d3IY1_defect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3IY1 M B (ybDefect B) (iyDefect M B) = 0 := by
  rw [d3IY1_def, map12_4_iyDefect, map23_4_iyDefect, end123_4_ybDefect, end234_4_ybDefect,
    ybDefect_def]
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
    leg34_4_comp_leg12_4_right, mul12_4_comp_leg34_4, mul34_4_comp_leg12_4_right]
  abel

/-- Universal 4-tensor second mixed $\mathrm{YI}$ defect identity:
$\delta^{3,2}_{\mathrm{YI}}(\mathrm{yiDefect}(M, B), \mathrm{iyDefect}(M, B)) = 0$
for arbitrary $(M, B)$. -/
theorem d3YI2_defect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3YI2 M B (yiDefect M B) (iyDefect M B) = 0 := by
  rw [d3YI2_def, map12_4_yiDefect, map23_4_yiDefect, map12_4_iyDefect, map23_4_iyDefect,
    yiDefect_def, iyDefect_def]
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
    leg34_4_comp_leg12_4_right, mul23_comp_mul12_4, mul23_comp_mul12_4_right]
  abel

/-- Universal 4-tensor second mixed $\mathrm{IY}$ defect identity:
$\delta^{3,2}_{\mathrm{IY}}(\mathrm{yiDefect}(M, B), \mathrm{iyDefect}(M, B)) = 0$
for arbitrary $(M, B)$. -/
theorem d3IY2_defect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3IY2 M B (yiDefect M B) (iyDefect M B) = 0 := by
  rw [d3IY2_def, d3YI2_defect, neg_zero]

/-- Universal 4-tensor third mixed $\mathrm{YI}$ defect identity:
$\delta^{3,3}_{\mathrm{YI}}(\mathrm{yiDefect}(M, B), \mathrm{assocDefect}(M)) = 0$
for arbitrary $(M, B)$. -/
theorem d3YI3_defect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3YI3 M B (yiDefect M B) (assocDefect M) = 0 := by
  rw [d3YI3_def, map12_4_yiDefect, map23_4_yiDefect, eval123_4_assocDefect, eval234_4_assocDefect,
    yiDefect_def]
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
    mul12_4_comp_leg34_4_right, mul34_4_comp_leg12_4]
  abel

/-- Universal 4-tensor third mixed $\mathrm{IY}$ defect identity:
$\delta^{3,3}_{\mathrm{IY}}(\mathrm{iyDefect}(M, B), \mathrm{assocDefect}(M)) = 0$
for arbitrary $(M, B)$. -/
theorem d3IY3_defect (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V) :
    d3IY3 M B (iyDefect M B) (assocDefect M) = 0 := by
  rw [d3IY3_def, map12_4_iyDefect, map23_4_iyDefect, eval123_4_assocDefect, eval234_4_assocDefect,
    iyDefect_def]
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
    mul12_4_comp_leg34_4, mul34_4_comp_leg12_4_right]
  abel

/-- Universal 4-tensor Hochschild associator defect identity:
$\delta^3_{\mathrm{H}}(M)(\mathrm{assocDefect}(M)) = 0$ for any $k$-linear multiplication
$M : V^{\otimes 2} \to_k V$. -/
theorem d3H_assocDefect (M : T2 k V →ₗ[k] V) :
    d3H M (assocDefect M) = 0 := by
  rw [d3H_def, eval123_4_assocDefect, eval234_4_assocDefect, assocDefect_def]
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc,
    mul23_comp_mul12_4]
  abel

end UniversalDefectIdentities

end Papers.arxiv_2305_04173
