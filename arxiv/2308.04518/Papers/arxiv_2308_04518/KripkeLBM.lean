module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Smith, "A Kripke Semantics for
   Hajek's BL", arXiv:2308.04518, https://arxiv.org/abs/2308.04518, DOI:
   https://doi.org/10.4204/EPTCS.381.4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04518.Syntax
public import PaperLib.Logic.Propositional.BasicLogic.PosetProduct
public import PaperLib.Logic.Propositional.BasicLogic.ChangEmbedding
public import PaperLib.Logic.Intuitionistic.Kripke

/-!
# Standard MV-Chain, LBM Kripke Semantics, and Linear Kripke Specialization

This module formalizes Sections 2.1, 4, 5, and 6 of Andrew Lewis-Smith's *"A Kripke Semantics
for Hajek's BL"* (`arXiv:2308.04518`).

We instantiate the standard MV-chain `[0, 1]_{MV}` (`StdMVChain`) via
`TAlgebra TNorm.lukasiewicz` and prove both closed-form real-valued representations of its
Łukasiewicz tensor and residuum, develop sloping functions (`BLAlgebra.IsSloping`) and the
Baaz-floor Kripke infimum `cinf` matching `BLAlgebra.slopingInf`, define Bova–Montagna
(`BMStructure`) and Linear Bova–Montagna (`LBMStructure`) structures together with their
$\mathcal{L}_\otimes$ Kripke semantics (`BMStructure.eval`, `LBMStructure.eval`), prove the
sloping property and world monotonicity of formula evaluation as well as the linear ordering of
sloping functions over linear frames, define sequent satisfaction (`ModelsSequent`,
`FailsSequent`) and LBM validity (`LBMValid`), and show both that LBM structures specialize
directly to linear intuitionistic Kripke models (`IntFormula.forces_iff_lbm_eval_eq_top`) and that
BM structures strictly generalize LBM structures via prelinearity separation on `Order.ForkPoset`.

## Main declarations

- `StdMVChain`: standard MV-chain `[0, 1]_{MV}` realized as `TAlgebra TNorm.lukasiewicz`, with
  closed-form real-valued identities `StdMVChain.coe_mul_eq_bar`, `StdMVChain.coe_mul`,
  `StdMVChain.coe_resid_eq_bar`, `StdMVChain.coe_resid`, `StdMVChain.isMVAlgebra`, and
  `StdMVChain.total_le`.
- `isSloping_inf`, `isSloping_min`, `isSloping_sup`, `isSloping_max`, `isSloping_mul`,
  `isSloping_lukasiewiczTensor`: closure of sloping functions under `min`, `max`, and the
  Łukasiewicz tensor.
- `cinf`, `cinf_eq_slopingInf`, `cinf_of_forall`, `cinf_of_exists`, `cinf_eq_ite`,
  `isSloping_cinf`, `isSloping_linearly_ordered`: Baaz-floor Kripke infimum, case equivalence,
  sloping preservation, and linear ordering of sloping functions on linear frames.
- `BMStructure`, `LBMStructure`, `LBMStructure.toBMStructure`, `BMStructure.eval`,
  `LBMStructure.eval`, `BMStructure.isSloping_eval`, `LBMStructure.isSloping_eval`,
  `BMStructure.eval_mono`, `LBMStructure.eval_mono`: Kripke structures, recursive semantics,
  sloping preservation, and monotonicity.
- `ModelsSequent`, `FailsSequent`, `not_modelsSequent_iff_failsSequent`, `LBMValid`,
  `LBMValid.mono_univ`: sequent satisfaction, countermodels, and universe-polymorphic LBM validity.
- `Formula.ofIntFormula`, `LBMStructure.ofLinearKripke`, `ofLinearKripke_eval_eq_top_or_bot`,
  `IntFormula.forces_iff_lbm_eval_eq_top`, `lbmValid_prelin`,
  `exists_bmStructure_forkPoset_not_modelsSequent_prelin`: linear Kripke embedding theorem and
  strict separation of BM structures from LBM structures on `Order.ForkPoset`.

## Source correspondence

- `example.tex`:
  - Section 2.1 ( and Note): `StdMVChain`, `StdMVChain.isMVAlgebra`,
    `StdMVChain.total_le`, `StdMVChain.coe_top`, `StdMVChain.coe_bot`, `StdMVChain.coe_inf`,
    `StdMVChain.coe_sup`, `StdMVChain.coe_mul_eq_bar`, `StdMVChain.coe_mul`,
    `StdMVChain.coe_resid_eq_bar`, `StdMVChain.coe_resid`.
  - Section 4:
    - Definition (Sloping functions): `BLAlgebra.IsSloping`, `isSloping_stdMVChain_iff`.
    - Lemma: `isSloping_inf`, `isSloping_min`, `isSloping_sup`,
      `isSloping_max`, `isSloping_mul`, `isSloping_lukasiewiczTensor`.
    - Definition and Lemma: `baazDelta_top`,
      `baazDelta_of_lt_top`, `baazDelta_eq_ite`, `cinf`, `cinf_eq_slopingInf`, `cinf_of_forall`,
      `cinf_of_exists`, `cinf_eq_ite`, `isSloping_cinf`.
    - Definition: `BMStructure`, `LBMStructure`.
    - Definition: `BMStructure.eval`, `LBMStructure.eval`.
    - Lemma: `BMStructure.isSloping_eval`,
      `LBMStructure.isSloping_eval`.
    - Lemma: `isSloping_linearly_ordered`.
    - Corollary (Monotonicity): `BMStructure.eval_mono`, `LBMStructure.eval_mono`.
  - Section 5: `BMStructure.ModelsSequent`, `BMStructure.FailsSequent`,
    `ModelsSequent`, `FailsSequent`, `not_modelsSequent_iff_failsSequent`, `LBMValid`,
    `LBMValid.mono_univ`.
  - Section 6:
    - Theorem: `Formula.ofIntFormula`, `LBMStructure.ofLinearKripke`,
      `ofLinearKripke_eval_eq_top_or_bot`, `IntFormula.forces_iff_lbm_eval_eq_top`.
    - Proposition: `LBMStructure.toBMStructure`,
      `LBMStructure.toBMStructure_eval`, `LBMStructure.modelsSequent_toBMStructure_iff`,
      `lbmValid_prelin`, `exists_bmStructure_forkPoset_not_modelsSequent_prelin`.
-/

public section

namespace Papers.arxiv_2308_04518

open PaperLib
open scoped PaperLib.TAlgebra

universe u v w

section StandardMVChain

/-- The standard MV-chain `[0, 1]_{MV}` realized canonically as `TAlgebra TNorm.lukasiewicz`. -/
abbrev StdMVChain : Type := TAlgebra TNorm.lukasiewicz

namespace StdMVChain

/-- The standard MV-chain `[0, 1]_{MV}` is an involutive BL-algebra (MV-algebra). -/
theorem isMVAlgebra : BLAlgebra.IsMVAlgebra StdMVChain :=
  BLAlgebra.isMVAlgebra_tAlgebra_lukasiewicz

/-- The order on `StdMVChain` is total. -/
theorem total_le : Std.Total (α := StdMVChain) (· ≤ ·) := inferInstance

/-- Extensionality for elements of `StdMVChain` via their underlying real values. -/
lemma ext_coe {x y : StdMVChain} (h : (x.val : ℝ) = (y.val : ℝ)) : x = y :=
  TAlgebra.ext (Subtype.ext h)

/-- Order comparison on `StdMVChain` agrees with real-number inequality. -/
lemma le_iff_coe_le {x y : StdMVChain} : x ≤ y ↔ (x.val : ℝ) ≤ (y.val : ℝ) := Iff.rfl

/-- Strict order comparison on `StdMVChain` agrees with strict real-number inequality. -/
lemma lt_iff_coe_lt {x y : StdMVChain} : x < y ↔ (x.val : ℝ) < (y.val : ℝ) := Iff.rfl

/-- Negation of `≤` in the totally ordered chain `StdMVChain` is strict inequality `<`. -/
lemma not_le_iff_lt {x y : StdMVChain} : ¬ x ≤ y ↔ y < x := by
  rw [← TAlgebra.val_le_val_iff, ← TAlgebra.val_lt_val_iff, not_le]

/-- In `StdMVChain`, `⊥` is strictly distinct from `⊤`. -/
theorem bot_ne_top : (⊥ : StdMVChain) ≠ ⊤ :=
  BLAlgebra.zero_ne_one_of_nontrivial

/-- In `StdMVChain`, `⊥` is strictly below `⊤`. -/
theorem bot_lt_top : (⊥ : StdMVChain) < ⊤ :=
  lt_of_le_of_ne bot_le bot_ne_top

/-- In the totally ordered chain `StdMVChain`, `x ⊔ y = ⊤` if and only if `x = ⊤` or `y = ⊤`. -/
@[grind =]
lemma sup_eq_top_iff {x y : StdMVChain} : x ⊔ y = ⊤ ↔ x = ⊤ ∨ y = ⊤ := by
  rcases total_of (· ≤ ·) x y with hxy | hyx
  · rw [sup_eq_right.mpr hxy]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hx ↦ le_antisymm le_top (hx ▸ hxy)) id⟩
  · rw [sup_eq_left.mpr hyx]
    exact ⟨Or.inl, fun h ↦ h.elim id (fun hy ↦ le_antisymm le_top (hy ▸ hyx))⟩

/-- Real-valued top element `⊤` of `StdMVChain` is `1`. -/
lemma coe_top : ((⊤ : StdMVChain).val : ℝ) = 1 := rfl

/-- Real-valued bottom element `⊥` of `StdMVChain` is `0`. -/
lemma coe_bot : ((⊥ : StdMVChain).val : ℝ) = 0 := rfl

/-- Real-valued lattice meet `x ⊓ y` in `StdMVChain` is `min x y`. -/
lemma coe_inf (x y : StdMVChain) : ((x ⊓ y).val : ℝ) = min (x.val : ℝ) (y.val : ℝ) := rfl

/-- Real-valued lattice join `x ⊔ y` in `StdMVChain` is `max x y`. -/
lemma coe_sup (x y : StdMVChain) : ((x ⊔ y).val : ℝ) = max (x.val : ℝ) (y.val : ℝ) := rfl

/-- Closed-form bar-complement formula for Łukasiewicz multiplication in `StdMVChain`:
`((x * y).val : ℝ) = max 0 (1 - ((1 - x) + (1 - y)))`. -/
lemma coe_mul_eq_bar (x y : StdMVChain) :
    ((x * y).val : ℝ) = max 0 (1 - ((1 - (x.val : ℝ)) + (1 - (y.val : ℝ)))) := by
  rw [TAlgebra.coe_val_mul_lukasiewicz,
    show (x.val : ℝ) + (y.val : ℝ) - 1 = 1 - ((1 - (x.val : ℝ)) + (1 - (y.val : ℝ))) by ring]

/-- Simplified real-valued formula for Łukasiewicz multiplication in `StdMVChain`:
`((x * y).val : ℝ) = max 0 (x + y - 1)`. -/
@[grind =]
lemma coe_mul (x y : StdMVChain) :
    ((x * y).val : ℝ) = max 0 ((x.val : ℝ) + (y.val : ℝ) - 1) :=
  TAlgebra.coe_val_mul_lukasiewicz x y

/-- Closed-form bar-complement formula for Łukasiewicz residuation in `StdMVChain`:
`((BLAlgebra.resid x y).val : ℝ) = min 1 (1 - ((1 - y) - (1 - x)))`. -/
lemma coe_resid_eq_bar (x y : StdMVChain) :
    ((BLAlgebra.resid x y).val : ℝ) = min 1 (1 - ((1 - (y.val : ℝ)) - (1 - (x.val : ℝ)))) := by
  rw [TAlgebra.coe_val_resid_lukasiewicz,
    show (y.val : ℝ) - (x.val : ℝ) + 1 = 1 - ((1 - (y.val : ℝ)) - (1 - (x.val : ℝ))) by ring]

/-- Simplified real-valued formula for Łukasiewicz residuation in `StdMVChain`:
`((BLAlgebra.resid x y).val : ℝ) = min 1 (y - x + 1)`. -/
@[grind =]
lemma coe_resid (x y : StdMVChain) :
    ((BLAlgebra.resid x y).val : ℝ) = min 1 ((y.val : ℝ) - (x.val : ℝ) + 1) :=
  TAlgebra.coe_val_resid_lukasiewicz x y

/-- Real-valued formula for residual negation in `StdMVChain`: `1 - x`. -/
@[grind =]
lemma coe_neg (x : StdMVChain) : ((BLAlgebra.neg x).val : ℝ) = 1 - (x.val : ℝ) := by
  rw [BLAlgebra.neg_tAlgebra_lukasiewicz, unitInterval.coe_symm_eq]

/-- Characterization of unit residuation `BLAlgebra.resid x y = ⊤` in `StdMVChain`. -/
@[grind =]
lemma resid_eq_top_iff {x y : StdMVChain} : BLAlgebra.resid x y = ⊤ ↔ x ≤ y := by
  rw [← BLAlgebra.one_eq_top, BLAlgebra.resid_eq_one_iff]

/-- The intermediate truth value `1 / 2` in `StdMVChain`. -/
noncomputable def half : StdMVChain := ⟨halfUnitInterval⟩

/-- Real-valued evaluation of `StdMVChain.half`. -/
@[simp, grind =]
lemma coe_half : ((half : StdMVChain).val : ℝ) = 1 / 2 :=
  coe_halfUnitInterval

/-- `half` lies strictly above `⊥`. -/
lemma bot_lt_half : (⊥ : StdMVChain) < half := by
  rw [lt_iff_coe_lt, coe_bot, coe_half]
  norm_num

/-- `half` lies strictly below `⊤`. -/
lemma half_lt_top : half < (⊤ : StdMVChain) := by
  rw [lt_iff_coe_lt, coe_half, coe_top]
  norm_num

/-- In `StdMVChain`, `(1 / 2) * (1 / 2) = ⊥`. -/
@[simp, grind =]
lemma half_mul_half : half * half = ⊥ := by
  apply ext_coe
  rw [coe_mul, coe_half, coe_bot]
  norm_num

/-- In `StdMVChain`, `BLAlgebra.resid (1 / 2) ⊥ = 1 / 2`. -/
@[simp, grind =]
lemma resid_half_bot : BLAlgebra.resid half ⊥ = half := by
  apply ext_coe
  rw [coe_resid, coe_bot, coe_half]
  norm_num

end StdMVChain

end StandardMVChain

section SlopingAndCInf

section SlopingClosure

variable {W : Type*} [Preorder W]

/-- Lattice-order characterization of `BLAlgebra.IsSloping` for `StdMVChain`-valued functions:
`w < v → ⊥ < f w → f v = ⊤`. -/
lemma isSloping_stdMVChain_iff {f : W → StdMVChain} :
    BLAlgebra.IsSloping f ↔ ∀ ⦃w v : W⦄, w < v → ⊥ < f w → f v = ⊤ :=
  BLAlgebra.isSloping_iff_bot_lt

/-- Pointwise meet `f w ⊓ g w` of two sloping functions into `StdMVChain` is sloping. -/
theorem isSloping_inf {f g : W → StdMVChain} (hf : BLAlgebra.IsSloping f)
    (hg : BLAlgebra.IsSloping g) : BLAlgebra.IsSloping (fun w ↦ f w ⊓ g w) :=
  hf.inf hg

/-- Pointwise minimum `⟨min (f w).val (g w).val⟩` of two sloping functions into `StdMVChain` is
sloping. -/
theorem isSloping_min {f g : W → StdMVChain} (hf : BLAlgebra.IsSloping f)
    (hg : BLAlgebra.IsSloping g) :
    BLAlgebra.IsSloping (fun w ↦ (⟨min (f w).val (g w).val⟩ : StdMVChain)) :=
  hf.inf hg

/-- Pointwise join `f w ⊔ g w` of two sloping functions into `StdMVChain` is sloping. -/
theorem isSloping_sup {f g : W → StdMVChain} (hf : BLAlgebra.IsSloping f)
    (hg : BLAlgebra.IsSloping g) : BLAlgebra.IsSloping (fun w ↦ f w ⊔ g w) :=
  hf.sup hg

/-- Pointwise maximum `⟨max (f w).val (g w).val⟩` of two sloping functions into `StdMVChain` is
sloping. -/
theorem isSloping_max {f g : W → StdMVChain} (hf : BLAlgebra.IsSloping f)
    (hg : BLAlgebra.IsSloping g) :
    BLAlgebra.IsSloping (fun w ↦ (⟨max (f w).val (g w).val⟩ : StdMVChain)) :=
  hf.sup hg

/-- Pointwise Łukasiewicz tensor product `f w * g w` of two sloping functions into `StdMVChain` is
sloping. -/
theorem isSloping_mul {f g : W → StdMVChain} (hf : BLAlgebra.IsSloping f)
    (hg : BLAlgebra.IsSloping g) : BLAlgebra.IsSloping (fun w ↦ f w * g w) :=
  hf.mul hg

/-- Closed-form bar-complement Łukasiewicz tensor product
`max 0 (1 - ((1 - x) + (1 - y)))` packaged in `StdMVChain`. -/
@[expose] def lukasiewiczTensor (x y : StdMVChain) : StdMVChain :=
  ⟨⟨max 0 (1 - ((1 - (x.val : ℝ)) + (1 - (y.val : ℝ)))), by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    linarith [x.val.2.2, y.val.2.2]⟩⟩

/-- `lukasiewiczTensor x y` coincides with multiplication `x * y` in `StdMVChain`. -/
@[simp, grind =]
lemma lukasiewiczTensor_eq_mul (x y : StdMVChain) : lukasiewiczTensor x y = x * y :=
  StdMVChain.ext_coe (StdMVChain.coe_mul_eq_bar x y).symm

/-- Real-valued closed form of `lukasiewiczTensor`:
`((lukasiewiczTensor x y).val : ℝ) = max 0 (1 - ((1 - x) + (1 - y)))`. -/
@[grind =]
lemma coe_lukasiewiczTensor (x y : StdMVChain) :
    ((lukasiewiczTensor x y).val : ℝ) =
      max 0 (1 - ((1 - (x.val : ℝ)) + (1 - (y.val : ℝ)))) := rfl

/-- Pointwise closed-form Łukasiewicz tensor `max 0 (1 - ((1 - f w) + (1 - g w)))` of two
sloping functions into `StdMVChain` is sloping. -/
theorem isSloping_lukasiewiczTensor {f g : W → StdMVChain} (hf : BLAlgebra.IsSloping f)
    (hg : BLAlgebra.IsSloping g) :
    BLAlgebra.IsSloping (fun w ↦ lukasiewiczTensor (f w) (g w)) := by
  simpa only [lukasiewiczTensor_eq_mul] using hf.mul hg

end SlopingClosure

section BaazFloorAndCInf

/-- Baaz floor on `StdMVChain` sends `⊤` to `⊤`. -/
lemma baazDelta_top : BLAlgebra.baazDelta (⊤ : StdMVChain) = ⊤ := by
  rw [← BLAlgebra.one_eq_top, BLAlgebra.baazDelta_one]

/-- Baaz floor on `StdMVChain` sends any `x < ⊤` to `⊥`. -/
lemma baazDelta_of_lt_top {x : StdMVChain} (hx : x < ⊤) : BLAlgebra.baazDelta x = ⊥ := by
  rw [← BLAlgebra.zero_eq_bot]
  refine BLAlgebra.baazDelta_of_ne_one ?_
  rw [BLAlgebra.one_eq_top]
  exact hx.ne

/-- Case-split characterization of Baaz floor on `StdMVChain`: `⊤` if `x = ⊤`, else `⊥`. -/
lemma baazDelta_eq_ite (x : StdMVChain) :
    BLAlgebra.baazDelta x = by classical exact if x = ⊤ then ⊤ else ⊥ := by
  classical
  split_ifs with hx
  · subst hx; exact baazDelta_top
  · exact baazDelta_of_lt_top (lt_of_le_of_ne le_top hx)

variable {W : Type*}

/-- Kripke infimum construction `cinf f w = min (f w) (sInf {baazDelta (f v) | w < v})` on
`StdMVChain` over any preorder `W`. -/
@[expose] noncomputable def cinf [Preorder W] (f : W → StdMVChain) (w : W) : StdMVChain :=
  ⟨min (f w).val (sInf ((fun v ↦ (BLAlgebra.baazDelta (f v)).val) '' {v : W | w < v}))⟩

/-- Definitional unfolding of `cinf`. -/
lemma cinf_def [Preorder W] (f : W → StdMVChain) (w : W) :
    cinf f w =
      ⟨min (f w).val (sInf ((fun v ↦ (BLAlgebra.baazDelta (f v)).val) '' {v : W | w < v}))⟩ :=
  rfl

/-- `cinf` agrees identically with `BLAlgebra.slopingInf` on `W → StdMVChain`. -/
theorem cinf_eq_slopingInf [Preorder W] (f : W → StdMVChain) (w : W) :
    cinf f w = BLAlgebra.slopingInf f w :=
  TAlgebra.ext (BLAlgebra.slopingInf_unitInterval_eq_min_sInf f w).symm

/-- When every strict successor `v > w` satisfies `f v = ⊤`, `cinf f w = f w`. -/
theorem cinf_of_forall [Preorder W] {f : W → StdMVChain} {w : W}
    (h : ∀ v : W, w < v → f v = ⊤) : cinf f w = f w := by
  rw [cinf_eq_slopingInf]
  exact BLAlgebra.slopingInf_of_forall fun v hwv ↦ (h v hwv).trans BLAlgebra.one_eq_top.symm

/-- When some strict successor `v > w` satisfies `f v < ⊤`, `cinf f w = ⊥`. -/
theorem cinf_of_exists [Preorder W] {f : W → StdMVChain} {w : W}
    (h : ∃ v : W, w < v ∧ f v < ⊤) : cinf f w = ⊥ := by
  rcases h with ⟨v, hwv, hv⟩
  rw [cinf_eq_slopingInf, ← BLAlgebra.zero_eq_bot]
  exact BLAlgebra.slopingInf_of_exists
    ⟨v, hwv, fun h1 ↦ hv.ne (h1.trans BLAlgebra.one_eq_top)⟩

/-- Case-split characterization of `cinf`: `f w` if `∀ v > w, f v = ⊤`, and `⊥` otherwise. -/
theorem cinf_eq_ite [Preorder W] (f : W → StdMVChain) (w : W) :
    cinf f w = by classical exact if ∀ v : W, w < v → f v = ⊤ then f w else ⊥ := by
  classical
  split_ifs with h
  · exact cinf_of_forall h
  · push Not at h
    rcases h with ⟨v, hwv, hv⟩
    exact cinf_of_exists ⟨v, hwv, lt_of_le_of_ne le_top hv⟩

/-- `cinf f w` is bounded above by `f w`. -/
lemma cinf_le [Preorder W] (f : W → StdMVChain) (w : W) : cinf f w ≤ f w := by
  rw [cinf_eq_slopingInf]
  exact BLAlgebra.slopingInf_le f w

/-- For every `f : W → StdMVChain` over a preorder `W`, `cinf f` is a sloping function. -/
theorem isSloping_cinf [Preorder W] (f : W → StdMVChain) : BLAlgebra.IsSloping (cinf f) := by
  have hfun : cinf f = BLAlgebra.slopingInf f := funext (cinf_eq_slopingInf f)
  rw [hfun]
  exact BLAlgebra.isSloping_slopingInf f

/-- Over a partial order `W`, `cinf f w = ⊤` if and only if `f v = ⊤` for all `v ≥ w`. -/
theorem cinf_eq_top_iff [PartialOrder W] (f : W → StdMVChain) (w : W) :
    cinf f w = ⊤ ↔ ∀ v : W, w ≤ v → f v = ⊤ := by
  classical
  rw [cinf_eq_ite]
  split_ifs with h
  · refine ⟨fun hfw v hwv ↦ ?_, fun hall ↦ hall w le_rfl⟩
    rcases eq_or_lt_of_le hwv with rfl | hwltv
    · exact hfw
    · exact h v hwltv
  · constructor
    · intro hbot
      exact (StdMVChain.bot_ne_top hbot).elim
    · intro hall
      exfalso
      exact h fun v hwv ↦ hall v hwv.le

end BaazFloorAndCInf

section LinearOrderSloping

/-- Over any linear order `W`, sloping functions into `StdMVChain` are linearly ordered upward
from every world `w : W`: `(∀ v ≥ w, g v ≤ f v) ∨ (∀ v ≥ w, f v ≤ g v)`. -/
theorem isSloping_linearly_ordered {W : Type*} [LinearOrder W] {f g : W → StdMVChain}
    (hf : BLAlgebra.IsSloping f) (hg : BLAlgebra.IsSloping g) :
    ∀ w : W, (∀ v : W, w ≤ v → g v ≤ f v) ∨ (∀ v : W, w ≤ v → f v ≤ g v) := by
  intro w
  by_cases h : ∀ v : W, w ≤ v → g v ≤ f v
  · exact Or.inl h
  · right
    push Not at h
    rcases h with ⟨v₀, hwv₀, hnot⟩
    have hv₀ : f v₀ < g v₀ := StdMVChain.not_le_iff_lt.mp hnot
    intro v hwv
    rcases lt_trichotomy v v₀ with hlt | rfl | hgt
    · have hfne : f v₀ ≠ 1 := fun h1 ↦
        hv₀.not_ge (le_trans le_top (by rw [← BLAlgebra.one_eq_top, h1]))
      rw [hf.eq_zero_of_lt_of_ne_one hlt hfne]
      exact BLAlgebra.zero_le (g v)
    · exact hv₀.le
    · have hgne : g v₀ ≠ 0 := fun h0 ↦
        (BLAlgebra.zero_le (f v₀)).not_gt (h0 ▸ hv₀)
      rw [hg.eq_one_of_lt hgt hgne]
      exact BLAlgebra.le_one (f v)

end LinearOrderSloping

end SlopingAndCInf

section KripkeSemantics

/-- A Bova–Montagna structure (`BMStructure`) over a partially ordered set of worlds `W` and
propositional variables `P`, assigning a sloping valuation `W → StdMVChain` to each variable. -/
@[ext]
structure BMStructure (P : Type u) (W : Type v) [PartialOrder W] where
  /-- Atomic world-valuation taking values in `StdMVChain`. -/
  val : W → P → StdMVChain
  /-- Every propositional variable induces a sloping function `w ↦ val w p`. -/
  isSloping : ∀ p : P, BLAlgebra.IsSloping (fun w ↦ val w p)

/-- A Linear Bova–Montagna structure (`LBMStructure`) over a linearly ordered set of worlds `W`
and propositional variables `P`, assigning a sloping valuation `W → StdMVChain` to each
variable. -/
@[ext]
structure LBMStructure (P : Type u) (W : Type v) [LinearOrder W] where
  /-- Atomic world-valuation taking values in `StdMVChain`. -/
  val : W → P → StdMVChain
  /-- Every propositional variable induces a sloping function `w ↦ val w p`. -/
  isSloping : ∀ p : P, BLAlgebra.IsSloping (fun w ↦ val w p)

namespace LBMStructure

/-- Every `LBMStructure` is in particular a `BMStructure`, since every linear order is a partial
order. -/
@[expose] def toBMStructure {P : Type u} {W : Type v} [LinearOrder W] (M : LBMStructure P W) :
    BMStructure P W where
  val := M.val
  isSloping := M.isSloping

/-- Atomic valuations of `M.toBMStructure` agree with those of `M`. -/
@[simp, grind =]
lemma toBMStructure_val {P : Type u} {W : Type v} [LinearOrder W] (M : LBMStructure P W) :
    M.toBMStructure.val = M.val := rfl

end LBMStructure

namespace BMStructure

variable {P : Type u} {W : Type v} [PartialOrder W] (M : BMStructure P W)

/-- Kripke evaluation `M.eval w φ` of $\mathcal{L}_\otimes$-formulas in a BM-structure `M` at
world `w : W`. -/
@[expose] noncomputable def eval : W → Formula P → StdMVChain
  | w, .atom p => M.val w p
  | _, .bot => ⊥
  | w, .and φ ψ => eval w φ ⊓ eval w ψ
  | w, .or φ ψ => eval w φ ⊔ eval w ψ
  | w, .conj φ ψ => eval w φ * eval w ψ
  | w, .impl φ ψ => cinf (fun v ↦ BLAlgebra.resid (eval v φ) (eval v ψ)) w

/-- Evaluation of an atomic formula `Formula.atom p` at world `w`. -/
@[simp, grind =]
lemma eval_atom (w : W) (p : P) : M.eval w (Formula.atom p) = M.val w p := rfl

/-- Evaluation of falsity `Formula.bot` at world `w`. -/
@[simp, grind =]
lemma eval_bot (w : W) : M.eval w Formula.bot = ⊥ := rfl

/-- Evaluation of lattice conjunction `Formula.and φ ψ` at world `w`. -/
@[simp, grind =]
lemma eval_and (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.and φ ψ) = M.eval w φ ⊓ M.eval w ψ := rfl

/-- Evaluation of lattice disjunction `Formula.or φ ψ` at world `w`. -/
@[simp, grind =]
lemma eval_or (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.or φ ψ) = M.eval w φ ⊔ M.eval w ψ := rfl

/-- Evaluation of strong conjunction `Formula.conj φ ψ` at world `w`. -/
@[simp, grind =]
lemma eval_conj (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.conj φ ψ) = M.eval w φ * M.eval w ψ := rfl

/-- Evaluation of implication `Formula.impl φ ψ` at world `w`. -/
@[simp, grind =]
lemma eval_impl (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.impl φ ψ) =
      cinf (fun v ↦ BLAlgebra.resid (M.eval v φ) (M.eval v ψ)) w := rfl

/-- Evaluation of derived truth `Formula.top` at every world `w` equals `⊤`. -/
@[simp, grind =]
theorem eval_top (w : W) : M.eval w Formula.top = ⊤ :=
  (cinf_eq_top_iff _ w).mpr fun _ _ ↦ (BLAlgebra.resid_self _).trans BLAlgebra.one_eq_top

/-- Evaluation of derived negation `Formula.neg φ` at world `w`. -/
@[simp, grind =]
theorem eval_neg (w : W) (φ : Formula P) :
    M.eval w (Formula.neg φ) = cinf (fun v ↦ BLAlgebra.neg (M.eval v φ)) w :=
  rfl

/-- Evaluation of `Formula.listConj []` at world `w` equals `⊤`. -/
@[grind =]
lemma eval_listConj_nil (w : W) : M.eval w (Formula.listConj []) = ⊤ := by
  rw [Formula.listConj_nil, eval_top]

/-- Evaluation of `Formula.listConj (ψ :: Γ)` at world `w`. -/
@[grind =]
lemma eval_listConj_cons (w : W) (ψ : Formula P) (Γ : List (Formula P)) :
    M.eval w (Formula.listConj (ψ :: Γ)) = M.eval w ψ * M.eval w (Formula.listConj Γ) := rfl

/-- Evaluation of `Formula.listConj` turns list concatenation into Łukasiewicz multiplication. -/
@[simp, grind =]
theorem eval_listConj_append (w : W) (Γ Δ : List (Formula P)) :
    M.eval w (Formula.listConj (Γ ++ Δ)) =
      M.eval w (Formula.listConj Γ) * M.eval w (Formula.listConj Δ) := by
  induction Γ with
  | nil =>
    rw [List.nil_append, eval_listConj_nil, ← BLAlgebra.one_eq_top, one_mul]
  | cons ψ Γ ih =>
    rw [List.cons_append, eval_listConj_cons, eval_listConj_cons, ih, mul_assoc]

/-- Characterization of `M.eval w (Formula.impl φ ψ) = ⊤` as `M.eval v φ ≤ M.eval v ψ` for all
`v ≥ w`. -/
theorem eval_impl_eq_top_iff (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.impl φ ψ) = ⊤ ↔ ∀ v : W, w ≤ v → M.eval v φ ≤ M.eval v ψ := by
  rw [eval_impl, cinf_eq_top_iff]
  simp only [StdMVChain.resid_eq_top_iff]

/-- For every $\mathcal{L}_\otimes$-formula `φ`, `w ↦ M.eval w φ` is a sloping function. -/
theorem isSloping_eval (φ : Formula P) : BLAlgebra.IsSloping (fun w ↦ M.eval w φ) := by
  induction φ with
  | atom p => exact M.isSloping p
  | bot => exact BLAlgebra.IsSloping.const_zero
  | and φ ψ ihφ ihψ => exact ihφ.inf ihψ
  | or φ ψ ihφ ihψ => exact ihφ.sup ihψ
  | conj φ ψ ihφ ihψ => exact ihφ.mul ihψ
  | impl φ ψ _ _ => exact isSloping_cinf _

/-- Generalized world monotonicity: if `w ≤ v`, then `M.eval w φ ≤ M.eval v φ`. -/
theorem eval_mono (φ : Formula P) {w v : W} (hwv : w ≤ v) : M.eval w φ ≤ M.eval v φ :=
  (M.isSloping_eval φ).monotone hwv

end BMStructure

namespace LBMStructure

variable {P : Type u} {W : Type v} [LinearOrder W] (M : LBMStructure P W)

/-- Kripke evaluation `M.eval w φ` of $\mathcal{L}_\otimes$-formulas in an LBM-structure `M` at
world `w : W`. -/
@[expose] noncomputable def eval (w : W) (φ : Formula P) : StdMVChain :=
  M.toBMStructure.eval w φ

/-- Evaluation in `M.toBMStructure` coincides identically with evaluation in `M`. -/
@[simp, grind =]
lemma toBMStructure_eval (w : W) (φ : Formula P) : M.toBMStructure.eval w φ = M.eval w φ := rfl

/-- Evaluation of an atomic formula `Formula.atom p` at world `w`. -/
@[simp, grind =]
lemma eval_atom (w : W) (p : P) : M.eval w (Formula.atom p) = M.val w p := rfl

/-- Evaluation of falsity `Formula.bot` at world `w`. -/
@[simp, grind =]
lemma eval_bot (w : W) : M.eval w Formula.bot = ⊥ := rfl

/-- Evaluation of lattice conjunction `Formula.and φ ψ` at world `w`. -/
@[simp, grind =]
lemma eval_and (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.and φ ψ) = M.eval w φ ⊓ M.eval w ψ := rfl

/-- Evaluation of lattice disjunction `Formula.or φ ψ` at world `w`. -/
@[simp, grind =]
lemma eval_or (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.or φ ψ) = M.eval w φ ⊔ M.eval w ψ := rfl

/-- Evaluation of strong conjunction `Formula.conj φ ψ` at world `w`. -/
@[simp, grind =]
lemma eval_conj (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.conj φ ψ) = M.eval w φ * M.eval w ψ := rfl

/-- Evaluation of implication `Formula.impl φ ψ` at world `w`. -/
@[simp, grind =]
lemma eval_impl (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.impl φ ψ) =
      cinf (fun v ↦ BLAlgebra.resid (M.eval v φ) (M.eval v ψ)) w := rfl

/-- Evaluation of derived truth `Formula.top` at every world `w` equals `⊤`. -/
@[simp, grind =]
theorem eval_top (w : W) : M.eval w Formula.top = ⊤ :=
  M.toBMStructure.eval_top w

/-- Evaluation of derived negation `Formula.neg φ` at world `w`. -/
@[simp, grind =]
theorem eval_neg (w : W) (φ : Formula P) :
    M.eval w (Formula.neg φ) = cinf (fun v ↦ BLAlgebra.neg (M.eval v φ)) w :=
  M.toBMStructure.eval_neg w φ

/-- Evaluation of `Formula.listConj []` at world `w` equals `⊤`. -/
@[grind =]
lemma eval_listConj_nil (w : W) : M.eval w (Formula.listConj []) = ⊤ :=
  M.toBMStructure.eval_listConj_nil w

/-- Evaluation of `Formula.listConj (ψ :: Γ)` at world `w`. -/
@[grind =]
lemma eval_listConj_cons (w : W) (ψ : Formula P) (Γ : List (Formula P)) :
    M.eval w (Formula.listConj (ψ :: Γ)) = M.eval w ψ * M.eval w (Formula.listConj Γ) := rfl

/-- Evaluation of `Formula.listConj` turns list concatenation into Łukasiewicz multiplication. -/
@[simp, grind =]
theorem eval_listConj_append (w : W) (Γ Δ : List (Formula P)) :
    M.eval w (Formula.listConj (Γ ++ Δ)) =
      M.eval w (Formula.listConj Γ) * M.eval w (Formula.listConj Δ) :=
  M.toBMStructure.eval_listConj_append w Γ Δ

/-- Characterization of `M.eval w (Formula.impl φ ψ) = ⊤` as `M.eval v φ ≤ M.eval v ψ` for all
`v ≥ w`. -/
theorem eval_impl_eq_top_iff (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.impl φ ψ) = ⊤ ↔ ∀ v : W, w ≤ v → M.eval v φ ≤ M.eval v ψ :=
  M.toBMStructure.eval_impl_eq_top_iff w φ ψ

/-- For every $\mathcal{L}_\otimes$-formula `φ`, `w ↦ M.eval w φ` is a sloping function. -/
theorem isSloping_eval (φ : Formula P) : BLAlgebra.IsSloping (fun w ↦ M.eval w φ) :=
  M.toBMStructure.isSloping_eval φ

/-- Generalized monotonicity for LBM structures: if `w ≤ v`, then `M.eval w φ ≤ M.eval v φ`. -/
theorem eval_mono (φ : Formula P) {w v : W} (hwv : w ≤ v) : M.eval w φ ≤ M.eval v φ :=
  M.toBMStructure.eval_mono φ hwv

/-- Pullback of an `LBMStructure P W` along an order isomorphism `e : W' ≃o W`. -/
def comapOrderIso {W' : Type w} [LinearOrder W'] (e : W' ≃o W) : LBMStructure P W' where
  val w' p := M.val (e w') p
  isSloping p _ _ hwv hne := M.isSloping p (e.lt_iff_lt.mpr hwv) hne

/-- Pullback evaluation along an order isomorphism `e : W' ≃o W` satisfies
`(M.comapOrderIso e).eval w' φ = M.eval (e w') φ`. -/
theorem comapOrderIso_eval {W' : Type w} [LinearOrder W'] (e : W' ≃o W) (w' : W')
    (φ : Formula P) : (M.comapOrderIso e).eval w' φ = M.eval (e w') φ := by
  induction φ generalizing w' with
  | atom p => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ => simp only [eval_and, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [eval_or, ihφ, ihψ]
  | conj φ ψ ihφ ihψ => simp only [eval_conj, ihφ, ihψ]
  | impl φ ψ ihφ ihψ =>
    simp only [eval_impl, cinf_eq_ite, ihφ, ihψ]
    have hiff :
        (∀ v' : W', w' < v' →
          BLAlgebra.resid (M.eval (e v') φ) (M.eval (e v') ψ) = ⊤) ↔
        (∀ v : W, e w' < v → BLAlgebra.resid (M.eval v φ) (M.eval v ψ) = ⊤) := by
      constructor
      · intro h v hv
        have h' := h (e.symm v) (e.lt_iff_lt.mp (by simpa only [e.apply_symm_apply] using hv))
        simpa only [e.apply_symm_apply] using h'
      · intro h v' hv'
        exact h (e v') (e.lt_iff_lt.mpr hv')
    classical
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h3)).elim
    · rfl

end LBMStructure

end KripkeSemantics

section Validity

namespace BMStructure

/-- A sequent `Γ ⊢ φ` holds in a BM-structure `M` if at every world `w`, the monoidal
conjunction of `Γ` is at most the value of `φ`. -/
@[expose] def ModelsSequent {P : Type u} {W : Type v} [PartialOrder W]
    (M : BMStructure P W) (Γ : List (Formula P)) (φ : Formula P) : Prop :=
  ∀ w : W, M.eval w (Formula.listConj Γ) ≤ M.eval w φ

/-- Definitional unfolding of `BMStructure.ModelsSequent`. -/
lemma modelsSequent_def {P : Type u} {W : Type v} [PartialOrder W]
    (M : BMStructure P W) (Γ : List (Formula P)) (φ : Formula P) :
    M.ModelsSequent Γ φ = ∀ w : W, M.eval w (Formula.listConj Γ) ≤ M.eval w φ := rfl

/-- A sequent `Γ ⊢ φ` fails in a BM-structure `M` if at some world `w`, `φ` evaluates strictly
below the monoidal conjunction of `Γ`. -/
@[expose] def FailsSequent {P : Type u} {W : Type v} [PartialOrder W]
    (M : BMStructure P W) (Γ : List (Formula P)) (φ : Formula P) : Prop :=
  ∃ w : W, M.eval w φ < M.eval w (Formula.listConj Γ)

/-- Definitional unfolding of `BMStructure.FailsSequent`. -/
lemma failsSequent_def {P : Type u} {W : Type v} [PartialOrder W]
    (M : BMStructure P W) (Γ : List (Formula P)) (φ : Formula P) :
    M.FailsSequent Γ φ = ∃ w : W, M.eval w φ < M.eval w (Formula.listConj Γ) := rfl

/-- Failure to model a sequent in `M : BMStructure P W` is equivalent to `M.FailsSequent Γ φ`. -/
theorem not_modelsSequent_iff_failsSequent {P : Type u} {W : Type v} [PartialOrder W]
    (M : BMStructure P W) (Γ : List (Formula P)) (φ : Formula P) :
    ¬ M.ModelsSequent Γ φ ↔ M.FailsSequent Γ φ := by
  simp only [ModelsSequent, FailsSequent, not_forall, StdMVChain.not_le_iff_lt]

end BMStructure

/-- A sequent `Γ ⊢ φ` holds in an LBM-structure `M` (`Γ ⊩_M φ`) if at every world `w : W`,
`M.eval w (Formula.listConj Γ) ≤ M.eval w φ`. -/
@[expose] def ModelsSequent {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (Γ : List (Formula P)) (φ : Formula P) : Prop :=
  ∀ w : W, M.eval w (Formula.listConj Γ) ≤ M.eval w φ

/-- Definitional unfolding of `ModelsSequent`. -/
lemma modelsSequent_def {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (Γ : List (Formula P)) (φ : Formula P) :
    ModelsSequent M Γ φ = ∀ w : W, M.eval w (Formula.listConj Γ) ≤ M.eval w φ := rfl

/-- Characterization of `ModelsSequent M Γ φ`. -/
@[grind =]
lemma modelsSequent_iff {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (Γ : List (Formula P)) (φ : Formula P) :
    ModelsSequent M Γ φ ↔ ∀ w : W, M.eval w (Formula.listConj Γ) ≤ M.eval w φ := Iff.rfl

/-- Empty-context sequent validity in `M` coincides with `M.eval w φ = ⊤` at every world `w`. -/
@[grind =]
lemma modelsSequent_nil_iff {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (φ : Formula P) :
    ModelsSequent M [] φ ↔ ∀ w : W, M.eval w φ = ⊤ := by
  refine forall_congr' fun w ↦ ?_
  rw [M.eval_listConj_nil]
  exact ⟨fun h ↦ le_antisymm le_top h, fun h ↦ h ▸ le_rfl⟩

/-- A sequent `Γ ⊢ φ` fails in an LBM-structure `M` if at some world `w : W`, `φ` evaluates
strictly below the monoidal conjunction of `Γ`. -/
@[expose] def FailsSequent {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (Γ : List (Formula P)) (φ : Formula P) : Prop :=
  ∃ w : W, M.eval w φ < M.eval w (Formula.listConj Γ)

/-- Definitional unfolding of `FailsSequent`. -/
lemma failsSequent_def {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (Γ : List (Formula P)) (φ : Formula P) :
    FailsSequent M Γ φ = ∃ w : W, M.eval w φ < M.eval w (Formula.listConj Γ) := rfl

/-- Characterization of `FailsSequent M Γ φ`. -/
@[grind =]
lemma failsSequent_iff {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (Γ : List (Formula P)) (φ : Formula P) :
    FailsSequent M Γ φ ↔ ∃ w : W, M.eval w φ < M.eval w (Formula.listConj Γ) := Iff.rfl

/-- A sequent fails to hold in an LBM-structure `M` if and only if `FailsSequent M Γ φ`. -/
theorem not_modelsSequent_iff_failsSequent {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (Γ : List (Formula P)) (φ : Formula P) :
    ¬ ModelsSequent M Γ φ ↔ FailsSequent M Γ φ := by
  simp only [ModelsSequent, FailsSequent, not_forall, StdMVChain.not_le_iff_lt]

/-- Sequent satisfaction is preserved when viewing an `LBMStructure` as a `BMStructure`. -/
@[simp, grind =]
lemma LBMStructure.modelsSequent_toBMStructure_iff {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (Γ : List (Formula P)) (φ : Formula P) :
    M.toBMStructure.ModelsSequent Γ φ ↔ ModelsSequent M Γ φ := Iff.rfl

/-- Pullback along an order isomorphism `e : W' ≃o W` preserves and reflects `ModelsSequent`. -/
lemma LBMStructure.modelsSequent_comapOrderIso_iff {P : Type u} {W : Type v} {W' : Type w}
    [LinearOrder W] [LinearOrder W'] (M : LBMStructure P W) (e : W' ≃o W)
    (Γ : List (Formula P)) (φ : Formula P) :
    ModelsSequent (M.comapOrderIso e) Γ φ ↔ ModelsSequent M Γ φ := by
  refine ⟨fun h w ↦ ?_, fun h w' ↦ ?_⟩
  · have hw := h (e.symm w)
    simpa only [M.comapOrderIso_eval, e.apply_symm_apply] using hw
  · simpa only [M.comapOrderIso_eval] using h (e w')

/-- LBM Kripke validity `Γ ⊩^{LBM} φ` across all linearly ordered frames `W : Type v` and
LBM-structures `M : LBMStructure P W`. -/
@[expose] def LBMValid.{u₁, v₁} {P : Type u₁} (Γ : List (Formula P)) (φ : Formula P) : Prop :=
  ∀ (W : Type v₁) [LinearOrder W] (M : LBMStructure P W), ModelsSequent M Γ φ

/-- Definitional unfolding of `LBMValid`. -/
lemma lbmValid_def.{u₁, v₁} {P : Type u₁} (Γ : List (Formula P)) (φ : Formula P) :
    LBMValid.{u₁, v₁} Γ φ =
      ∀ (W : Type v₁) [LinearOrder W] (M : LBMStructure P W), ModelsSequent M Γ φ :=
  rfl

/-- Characterization of `LBMValid`. -/
@[grind =]
lemma lbmValid_iff.{u₁, v₁} {P : Type u₁} (Γ : List (Formula P)) (φ : Formula P) :
    LBMValid.{u₁, v₁} Γ φ ↔
      ∀ (W : Type v₁) [LinearOrder W] (M : LBMStructure P W), ModelsSequent M Γ φ :=
  Iff.rfl

/-- Empty-context LBM validity holds iff `M.eval w φ = ⊤` at every world of every LBM-structure.
-/
lemma lbmValid_nil_iff.{u₁, v₁} {P : Type u₁} (φ : Formula P) :
    LBMValid.{u₁, v₁} [] φ ↔
      ∀ (W : Type v₁) [LinearOrder W] (M : LBMStructure P W) (w : W), M.eval w φ = ⊤ := by
  simp only [LBMValid, modelsSequent_nil_iff]

/-- Universe transfer for `LBMValid`: validity across all linear frames in a larger universe
`Type (max v₁ v₂)` implies validity across all linear frames in `Type v₁`. -/
theorem LBMValid.mono_univ.{u₁, v₁, v₂} {P : Type u₁} {Γ : List (Formula P)} {φ : Formula P}
    (h : LBMValid.{u₁, max v₁ v₂} Γ φ) : LBMValid.{u₁, v₁} Γ φ := by
  intro W _ M
  let _ : LinearOrder (ULift.{v₂, v₁} W) := LinearOrder.lift' Equiv.ulift Equiv.ulift.injective
  let e : ULift.{v₂, v₁} W ≃o W := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  exact (M.modelsSequent_comapOrderIso_iff e Γ φ).mp (h (ULift.{v₂, v₁} W) (M.comapOrderIso e))

/-- Specializing `LBMValid.{u, v}` down to `Type 0` linear frames (`LBMValid.{u, 0}`). -/
theorem LBMValid.to_typeZero.{u₁, v₁} {P : Type u₁} {Γ : List (Formula P)} {φ : Formula P}
    (h : LBMValid.{u₁, v₁} Γ φ) : LBMValid.{u₁, 0} Γ φ :=
  LBMValid.mono_univ.{u₁, 0, v₁} h

end Validity

section LinearKripkeAndGeneralization

namespace Formula

/-- Embedding of intuitionistic propositional formulas `IntFormula P` ($\mathcal{L}$) into
Basic Logic formulas `Formula P` ($\mathcal{L}_\otimes$). -/
@[expose] def ofIntFormula {P : Type u} : IntFormula P → Formula P
  | .var p => .atom p
  | .bot => .bot
  | .and φ ψ => .and (ofIntFormula φ) (ofIntFormula ψ)
  | .or φ ψ => .or (ofIntFormula φ) (ofIntFormula ψ)
  | .imp φ ψ => .impl (ofIntFormula φ) (ofIntFormula ψ)

/-- `Formula.ofIntFormula` maps `IntFormula.var p` to `Formula.atom p`. -/
@[simp, grind =]
lemma ofIntFormula_var {P : Type u} (p : P) :
    ofIntFormula (IntFormula.var p) = Formula.atom p := rfl

/-- `Formula.ofIntFormula` maps `IntFormula.bot` to `Formula.bot`. -/
@[simp, grind =]
lemma ofIntFormula_bot {P : Type u} :
    ofIntFormula (IntFormula.bot : IntFormula P) = Formula.bot := rfl

/-- `Formula.ofIntFormula` maps `IntFormula.and` to `Formula.and`. -/
@[simp, grind =]
lemma ofIntFormula_and {P : Type u} (φ ψ : IntFormula P) :
    ofIntFormula (φ.and ψ) = Formula.and (ofIntFormula φ) (ofIntFormula ψ) := rfl

/-- `Formula.ofIntFormula` maps `IntFormula.or` to `Formula.or`. -/
@[simp, grind =]
lemma ofIntFormula_or {P : Type u} (φ ψ : IntFormula P) :
    ofIntFormula (φ.or ψ) = Formula.or (ofIntFormula φ) (ofIntFormula ψ) := rfl

/-- `Formula.ofIntFormula` maps `IntFormula.imp` to `Formula.impl`. -/
@[simp, grind =]
lemma ofIntFormula_imp {P : Type u} (φ ψ : IntFormula P) :
    ofIntFormula (φ.imp ψ) = Formula.impl (ofIntFormula φ) (ofIntFormula ψ) := rfl

/-- `Formula.ofIntFormula` maps `IntFormula.top` to `Formula.top`. -/
@[simp, grind =]
lemma ofIntFormula_top {P : Type u} :
    ofIntFormula (IntFormula.top : IntFormula P) = Formula.top := rfl

/-- `Formula.ofIntFormula` maps `IntFormula.neg φ` to `Formula.neg (ofIntFormula φ)`. -/
@[simp, grind =]
lemma ofIntFormula_neg {P : Type u} (φ : IntFormula P) :
    ofIntFormula φ.neg = Formula.neg (ofIntFormula φ) := rfl

/-- `Formula.ofIntFormula` is injective. -/
theorem ofIntFormula_injective {P : Type u} : Function.Injective (ofIntFormula (P := P)) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p => cases ψ <;> simp_all
  | bot => cases ψ <;> simp_all
  | and φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | and ψ₁ ψ₂ =>
      simp only [ofIntFormula_and, Formula.and.injEq] at h
      exact congrArg₂ IntFormula.and (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | or φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | or ψ₁ ψ₂ =>
      simp only [ofIntFormula_or, Formula.or.injEq] at h
      exact congrArg₂ IntFormula.or (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | imp ψ₁ ψ₂ =>
      simp only [ofIntFormula_imp, Formula.impl.injEq] at h
      exact congrArg₂ IntFormula.imp (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h

end Formula

namespace BMStructure

/-- Induced BM-structure from a persistent intuitionistic Kripke valuation `V : P → UpperSet W`
over a partial order `W`, assigning `⊤` when `w ∈ V p` and `⊥` otherwise. -/
@[expose]
noncomputable def ofKripke {P : Type u} {W : Type v} [PartialOrder W] (V : P → UpperSet W) :
    BMStructure P W where
  val w p := by classical exact if w ∈ V p then ⊤ else ⊥
  isSloping p w v hwv hne := by
    classical
    change (if w ∈ V p then (⊤ : StdMVChain) else ⊥) ≠ 0 at hne
    change (if v ∈ V p then (⊤ : StdMVChain) else ⊥) = 1
    by_cases hw : w ∈ V p
    · have hv : v ∈ V p := (V p).upper hwv.le hw
      simp only [hv, ↓reduceIte, BLAlgebra.one_eq_top]
    · exfalso
      apply hne
      simp only [hw, ↓reduceIte, BLAlgebra.zero_eq_bot]

end BMStructure

namespace LBMStructure

/-- Induced LBM-structure from a linear intuitionistic Kripke valuation `V : P → UpperSet W`
over a linear order `W`, assigning `⊤` when `w ∈ V p` and `⊥` otherwise. -/
@[expose] noncomputable def ofLinearKripke {P : Type u} {W : Type v} [LinearOrder W]
    (V : P → UpperSet W) : LBMStructure P W where
  val := (BMStructure.ofKripke V).val
  isSloping := (BMStructure.ofKripke V).isSloping

/-- Atomic evaluation of `LBMStructure.ofLinearKripke V`. -/
@[grind =]
lemma ofLinearKripke_val {P : Type u} {W : Type v} [LinearOrder W] (V : P → UpperSet W)
    (w : W) (p : P) :
    (ofLinearKripke V).val w p = by classical exact if w ∈ V p then ⊤ else ⊥ := rfl

/-- In `ofLinearKripke V`, an atom evaluates to `⊤` at `w` if and only if `w ∈ V p`. -/
@[simp, grind =]
lemma ofLinearKripke_val_eq_top_iff {P : Type u} {W : Type v} [LinearOrder W]
    (V : P → UpperSet W) (w : W) (p : P) :
    (ofLinearKripke V).val w p = ⊤ ↔ w ∈ V p := by
  classical
  rw [ofLinearKripke_val]
  split_ifs with hw
  · exact ⟨fun _ ↦ hw, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (StdMVChain.bot_ne_top h).elim, fun h ↦ (hw h).elim⟩

/-- In `ofLinearKripke V`, an atom evaluates to `⊥` at `w` if and only if `w ∉ V p`. -/
@[simp, grind =]
lemma ofLinearKripke_val_eq_bot_iff {P : Type u} {W : Type v} [LinearOrder W]
    (V : P → UpperSet W) (w : W) (p : P) :
    (ofLinearKripke V).val w p = ⊥ ↔ w ∉ V p := by
  classical
  rw [ofLinearKripke_val]
  split_ifs with hw
  · exact ⟨fun h ↦ (StdMVChain.bot_ne_top h.symm).elim, fun h ↦ (h hw).elim⟩
  · exact ⟨fun _ ↦ hw, fun _ ↦ rfl⟩

end LBMStructure

/-- In `LBMStructure.ofLinearKripke V`, every intuitionistic formula `φ` evaluates at every world
`w` to either `⊤` or `⊥`. -/
theorem ofLinearKripke_eval_eq_top_or_bot {P : Type u} {W : Type v} [LinearOrder W]
    (V : P → UpperSet W) (w : W) (φ : IntFormula P) :
    (LBMStructure.ofLinearKripke V).eval w (Formula.ofIntFormula φ) = ⊤ ∨
      (LBMStructure.ofLinearKripke V).eval w (Formula.ofIntFormula φ) = ⊥ := by
  induction φ generalizing w with
  | var p =>
    classical
    simp only [Formula.ofIntFormula_var, LBMStructure.eval_atom, LBMStructure.ofLinearKripke_val]
    split_ifs <;> simp
  | bot =>
    simp only [Formula.ofIntFormula_bot, LBMStructure.eval_bot, or_true]
  | and φ ψ ihφ ihψ =>
    simp only [Formula.ofIntFormula_and, LBMStructure.eval_and]
    rcases ihφ w with hφ | hφ <;> rcases ihψ w with hψ | hψ
    · left; rw [hφ, hψ, inf_idem]
    · right; rw [hφ, hψ, top_inf_eq]
    · right; rw [hφ, hψ, bot_inf_eq]
    · right; rw [hφ, hψ, inf_idem]
  | or φ ψ ihφ ihψ =>
    simp only [Formula.ofIntFormula_or, LBMStructure.eval_or]
    rcases ihφ w with hφ | hφ <;> rcases ihψ w with hψ | hψ
    · left; rw [hφ, hψ, sup_idem]
    · left; rw [hφ, hψ, top_sup_eq]
    · left; rw [hφ, hψ, bot_sup_eq]
    · right; rw [hφ, hψ, sup_idem]
  | imp φ ψ ihφ ihψ =>
    simp only [Formula.ofIntFormula_imp, LBMStructure.eval_impl, cinf_eq_ite]
    classical
    split_ifs with hall
    · rcases ihφ w with hφ | hφ <;> rcases ihψ w with hψ | hψ
      · left; rw [hφ, hψ, BLAlgebra.resid_self, BLAlgebra.one_eq_top]
      · right; rw [hφ, hψ, ← BLAlgebra.one_eq_top, BLAlgebra.one_resid]
      · left; rw [hφ, ← BLAlgebra.zero_eq_bot, BLAlgebra.zero_resid, BLAlgebra.one_eq_top]
      · left; rw [hφ, ← BLAlgebra.zero_eq_bot, BLAlgebra.zero_resid, BLAlgebra.one_eq_top]
    · exact Or.inr rfl

private lemma boolean_resid_eq_top_iff {a b : StdMVChain} (ha : a = ⊤ ∨ a = ⊥)
    (hb : b = ⊤ ∨ b = ⊥) :
    BLAlgebra.resid a b = ⊤ ↔ (a = ⊤ → b = ⊤) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [StdMVChain.resid_eq_top_iff, BLAlgebra.one_eq_top]

/-- Linear Kripke specialization theorem: for any linear intuitionistic Kripke structure
`(W, V)` and intuitionistic formula `φ : IntFormula P`, `w` forces `φ` in `V` if and only if
`(LBMStructure.ofLinearKripke V).eval w (Formula.ofIntFormula φ) = ⊤`. -/
theorem IntFormula.forces_iff_lbm_eval_eq_top {P : Type u} {W : Type v} [LinearOrder W]
    (V : P → UpperSet W) (w : W) (φ : IntFormula P) :
    _root_.IntFormula.Forces V w φ ↔
      (LBMStructure.ofLinearKripke V).eval w (Formula.ofIntFormula φ) = ⊤ := by
  induction φ generalizing w with
  | var p =>
    simp only [_root_.IntFormula.forces_var, Formula.ofIntFormula_var, LBMStructure.eval_atom,
      LBMStructure.ofLinearKripke_val_eq_top_iff]
  | bot =>
    simp only [_root_.IntFormula.forces_bot, Formula.ofIntFormula_bot, LBMStructure.eval_bot]
    exact ⟨False.elim, fun h ↦ StdMVChain.bot_ne_top h⟩
  | and φ ψ ihφ ihψ =>
    simp only [_root_.IntFormula.forces_and, Formula.ofIntFormula_and, LBMStructure.eval_and,
      inf_eq_top_iff, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [_root_.IntFormula.forces_or, Formula.ofIntFormula_or, LBMStructure.eval_or,
      StdMVChain.sup_eq_top_iff, ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
    simp only [_root_.IntFormula.forces_imp, Formula.ofIntFormula_imp,
      (LBMStructure.ofLinearKripke V).eval_impl, cinf_eq_top_iff]
    refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
    have hcomp := (boolean_resid_eq_top_iff
      (ofLinearKripke_eval_eq_top_or_bot V v φ)
      (ofLinearKripke_eval_eq_top_or_bot V v ψ)).symm
    rw [ihφ v, ihψ v]
    exact hcomp

/-- Every LBM-structure evaluates Dummett prelinearity `(φ → ψ) ∨ (ψ → φ)` to `⊤` at every
world. -/
theorem LBMStructure.eval_prelin {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (w : W) (φ ψ : Formula P) :
    M.eval w (Formula.or (Formula.impl φ ψ) (Formula.impl ψ φ)) = ⊤ := by
  rw [M.eval_or, StdMVChain.sup_eq_top_iff, M.eval_impl_eq_top_iff, M.eval_impl_eq_top_iff]
  exact (isSloping_linearly_ordered (M.isSloping_eval φ) (M.isSloping_eval ψ) w).symm

/-- Every LBM-structure models every prelinearity sequent `Γ ⊢ (φ → ψ) ∨ (ψ → φ)`. -/
theorem LBMStructure.modelsSequent_prelin {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (Γ : List (Formula P)) (φ ψ : Formula P) :
    ModelsSequent M Γ (Formula.or (Formula.impl φ ψ) (Formula.impl ψ φ)) := fun w ↦ by
  rw [M.eval_prelin]
  exact le_top

/-- Prelinearity `Γ ⊢ (φ → ψ) ∨ (ψ → φ)` is LBM-valid across all linear orders. -/
theorem lbmValid_prelin.{u₁, v₁} {P : Type u₁} (Γ : List (Formula P)) (φ ψ : Formula P) :
    LBMValid.{u₁, v₁} Γ (Formula.or (Formula.impl φ ψ) (Formula.impl ψ φ)) :=
  fun _ _ M ↦ M.modelsSequent_prelin Γ φ ψ

/-- Concrete 3-world fork BM-structure on `Order.ForkPoset` separating general BM-structures from
LBM-structures via failure of prelinearity. -/
noncomputable def bmStructureForkPoset : BMStructure Bool Order.ForkPoset where
  val w b := by
    classical
    exact if (if b then Order.ForkPoset.right else Order.ForkPoset.left) ≤ w then ⊤ else ⊥
  isSloping b := by
    classical
    simpa only [BLAlgebra.one_eq_top, BLAlgebra.zero_eq_bot] using
      BLAlgebra.IsSloping.ici (L := StdMVChain)
        (if b then Order.ForkPoset.right else Order.ForkPoset.left)

/-- Strict separation of BM-structures from LBM-structures on `Order.ForkPoset`: there exists a
`BMStructure Bool Order.ForkPoset` failing prelinearity `(false → true) ∨ (true → false)` at
`Order.ForkPoset.root`, whereas every `LBMStructure` models prelinearity. -/
theorem exists_bmStructure_forkPoset_not_modelsSequent_prelin :
    ∃ M : BMStructure Bool Order.ForkPoset,
      ¬ M.ModelsSequent []
        (Formula.or (Formula.impl (Formula.atom false) (Formula.atom true))
          (Formula.impl (Formula.atom true) (Formula.atom false))) := by
  classical
  refine ⟨bmStructureForkPoset, fun hmod ↦ ?_⟩
  have hroot :
      bmStructureForkPoset.eval Order.ForkPoset.root
        (Formula.or (Formula.impl (Formula.atom false) (Formula.atom true))
          (Formula.impl (Formula.atom true) (Formula.atom false))) = ⊤ := by
    have hle := hmod Order.ForkPoset.root
    rw [bmStructureForkPoset.eval_listConj_nil] at hle
    exact le_antisymm le_top hle
  have hl_f : bmStructureForkPoset.eval Order.ForkPoset.left (Formula.atom false) = ⊤ := by
    change (if Order.ForkPoset.left ≤ Order.ForkPoset.left then (⊤ : StdMVChain) else ⊥) = ⊤
    simp
  have hl_t : bmStructureForkPoset.eval Order.ForkPoset.left (Formula.atom true) = ⊥ := by
    change (if Order.ForkPoset.right ≤ Order.ForkPoset.left then (⊤ : StdMVChain) else ⊥) = ⊥
    split_ifs with h
    · exact (Order.ForkPoset.not_right_le_left h).elim
    · rfl
  have hr_t : bmStructureForkPoset.eval Order.ForkPoset.right (Formula.atom true) = ⊤ := by
    change (if Order.ForkPoset.right ≤ Order.ForkPoset.right then (⊤ : StdMVChain) else ⊥) = ⊤
    simp
  have hr_f : bmStructureForkPoset.eval Order.ForkPoset.right (Formula.atom false) = ⊥ := by
    change (if Order.ForkPoset.left ≤ Order.ForkPoset.right then (⊤ : StdMVChain) else ⊥) = ⊥
    split_ifs with h
    · exact (Order.ForkPoset.not_left_le_right h).elim
    · rfl
  have himp₁ :
      bmStructureForkPoset.eval Order.ForkPoset.root
        (Formula.impl (Formula.atom false) (Formula.atom true)) = ⊥ := by
    rw [BMStructure.eval_impl]
    refine cinf_of_exists ⟨Order.ForkPoset.left, WithBot.bot_lt_coe _, ?_⟩
    rw [hl_f, hl_t, ← BLAlgebra.one_eq_top, BLAlgebra.one_resid, BLAlgebra.one_eq_top]
    exact StdMVChain.bot_lt_top
  have himp₂ :
      bmStructureForkPoset.eval Order.ForkPoset.root
        (Formula.impl (Formula.atom true) (Formula.atom false)) = ⊥ := by
    rw [BMStructure.eval_impl]
    refine cinf_of_exists ⟨Order.ForkPoset.right, WithBot.bot_lt_coe _, ?_⟩
    rw [hr_t, hr_f, ← BLAlgebra.one_eq_top, BLAlgebra.one_resid, BLAlgebra.one_eq_top]
    exact StdMVChain.bot_lt_top
  rw [BMStructure.eval_or, himp₁, himp₂, sup_idem] at hroot
  exact StdMVChain.bot_ne_top hroot

end LinearKripkeAndGeneralization

section NonVacuityAndConcreteChecks

/-- Non-Boolean 2-world sloping LBM-structure on `Fin 2`:
`false` takes `1 / 2` at `0` and `⊤` at `1`; `true` takes `⊥` at `0` and `1 / 2` at `1`. -/
@[expose] noncomputable def nonBooleanTwoWorldLBM : LBMStructure Bool (Fin 2) where
  val i b :=
    if b then (if i = 0 then ⊥ else StdMVChain.half)
    else (if i = 0 then StdMVChain.half else ⊤)
  isSloping b := by
    intro i j hij hne
    have hi0 : i = 0 := Fin.ext (by
      have hi : i.1 < 2 := i.isLt
      have hj : j.1 < 2 := j.isLt
      have hij' : i.1 < j.1 := hij
      omega)
    have hj1 : j = 1 := Fin.ext (by
      have hj : j.1 < 2 := j.isLt
      have hij' : i.1 < j.1 := hij
      omega)
    subst hi0; subst hj1
    cases b
    · simp [BLAlgebra.one_eq_top]
    · exfalso
      apply hne
      simp [BLAlgebra.zero_eq_bot]

/-- Both atomic variables in `nonBooleanTwoWorldLBM` take strictly intermediate values in
`(⊥, ⊤)`. -/
theorem nonBooleanTwoWorldLBM_intermediate :
    (⊥ : StdMVChain) < nonBooleanTwoWorldLBM.val 0 false ∧
      nonBooleanTwoWorldLBM.val 0 false < ⊤ ∧
      (⊥ : StdMVChain) < nonBooleanTwoWorldLBM.val 1 true ∧
      nonBooleanTwoWorldLBM.val 1 true < ⊤ := by
  have hf : nonBooleanTwoWorldLBM.val 0 false = StdMVChain.half := by
    simp [nonBooleanTwoWorldLBM]
  have ht : nonBooleanTwoWorldLBM.val 1 true = StdMVChain.half := by
    simp [nonBooleanTwoWorldLBM]
  rw [hf, ht]
  exact ⟨StdMVChain.bot_lt_half, StdMVChain.half_lt_top,
    StdMVChain.bot_lt_half, StdMVChain.half_lt_top⟩

/-- `nonBooleanTwoWorldLBM` refutes the contraction axiom `false → (false ⊗ false)` at world `0`.
-/
theorem nonBooleanTwoWorldLBM_fails_contraction :
    FailsSequent nonBooleanTwoWorldLBM []
      (Formula.impl (Formula.atom false)
        (Formula.conj (Formula.atom false) (Formula.atom false))) := by
  refine ⟨0, ?_⟩
  rw [nonBooleanTwoWorldLBM.eval_listConj_nil, nonBooleanTwoWorldLBM.eval_impl]
  have h1 :
      BLAlgebra.resid (nonBooleanTwoWorldLBM.eval 1 (Formula.atom false))
        (nonBooleanTwoWorldLBM.eval 1 (Formula.conj (Formula.atom false) (Formula.atom false))) =
        ⊤ := by
    have hv1 : nonBooleanTwoWorldLBM.val 1 false = ⊤ := by simp [nonBooleanTwoWorldLBM]
    simp only [LBMStructure.eval_atom, LBMStructure.eval_conj, hv1, ← BLAlgebra.one_eq_top,
      mul_one, BLAlgebra.resid_self]
  have hall :
      ∀ v : Fin 2, (0 : Fin 2) < v →
        BLAlgebra.resid (nonBooleanTwoWorldLBM.eval v (Formula.atom false))
          (nonBooleanTwoWorldLBM.eval v
            (Formula.conj (Formula.atom false) (Formula.atom false))) = ⊤ := by
    intro v hv
    have hv1 : v = 1 := Fin.ext (by have := v.isLt; have hv' : 0 < v.1 := hv; omega)
    subst hv1
    exact h1
  rw [cinf_of_forall hall]
  have hv0 : nonBooleanTwoWorldLBM.val 0 false = StdMVChain.half := by
    simp [nonBooleanTwoWorldLBM]
  simp only [LBMStructure.eval_atom, LBMStructure.eval_conj, hv0, StdMVChain.half_mul_half,
    StdMVChain.resid_half_bot]
  exact StdMVChain.half_lt_top

/-- The contraction axiom `false → (false ⊗ false)` is not `LBMValid`. -/
theorem not_lbmValid_contraction :
    ¬ LBMValid.{0, 0} ([] : List (Formula Bool))
      (Formula.impl (Formula.atom false)
        (Formula.conj (Formula.atom false) (Formula.atom false))) := by
  intro hvalid
  exact (not_modelsSequent_iff_failsSequent nonBooleanTwoWorldLBM [] _).mpr
    nonBooleanTwoWorldLBM_fails_contraction (hvalid (Fin 2) nonBooleanTwoWorldLBM)

/-- The excluded middle schema `false ∨ ¬false` is not `LBMValid`. -/
theorem not_lbmValid_excluded_middle :
    ¬ LBMValid.{0, 0} ([] : List (Formula Bool))
      (Formula.or (Formula.atom false) (Formula.neg (Formula.atom false))) := by
  intro hvalid
  have hmod := (modelsSequent_nil_iff nonBooleanTwoWorldLBM _).mp
    (hvalid (Fin 2) nonBooleanTwoWorldLBM) 0
  have hv0 : nonBooleanTwoWorldLBM.val 0 false = StdMVChain.half := by
    simp [nonBooleanTwoWorldLBM]
  have hv1 : nonBooleanTwoWorldLBM.val 1 false = ⊤ := by
    simp [nonBooleanTwoWorldLBM]
  have hneg : nonBooleanTwoWorldLBM.eval 0 (Formula.neg (Formula.atom false)) = ⊥ := by
    rw [LBMStructure.eval_neg]
    refine cinf_of_exists ⟨1, (by decide : (0 : Fin 2) < 1), ?_⟩
    simp only [LBMStructure.eval_atom, hv1, ← BLAlgebra.one_eq_top, BLAlgebra.neg_one,
      BLAlgebra.zero_eq_bot]
    exact StdMVChain.bot_lt_top
  rw [LBMStructure.eval_or, LBMStructure.eval_atom, hv0, hneg, sup_bot_eq] at hmod
  exact StdMVChain.half_lt_top.ne hmod

/-- Falsity `Formula.bot` is not `LBMValid` in any universe. -/
theorem not_lbmValid_bot.{v₁} :
    ¬ LBMValid.{0, v₁} ([] : List (Formula Bool)) Formula.bot := by
  intro hvalid
  have h0 := (modelsSequent_nil_iff _ _).mp
    (hvalid.to_typeZero (Fin 2) nonBooleanTwoWorldLBM) 0
  rw [LBMStructure.eval_bot] at h0
  exact StdMVChain.bot_ne_top h0

/-- Positive non-vacuity: `Formula.top` is `LBMValid` across every universe. -/
theorem lbmValid_top.{u₁, v₁} {P : Type u₁} :
    LBMValid.{u₁, v₁} ([] : List (Formula P)) Formula.top := fun _ _ M w ↦ by
  rw [M.eval_top]
  exact le_top

/-- Positive non-vacuity: the identity sequent `[Formula.atom p] ⊢ Formula.atom p` is `LBMValid`.
-/
theorem lbmValid_ax.{u₁, v₁} {P : Type u₁} (p : P) :
    LBMValid.{u₁, v₁} [Formula.atom p] (Formula.atom p) := fun _ _ M w ↦ by
  rw [M.eval_listConj_cons, M.eval_listConj_nil, ← BLAlgebra.one_eq_top, mul_one]

/-- Concrete linear Kripke specialization check on `Fin 2`: `V false = UpperSet.Ici 1` and
`V true = ⊤` (empty) yields an intuitionistic separation witnessing
`IntFormula.forces_iff_lbm_eval_eq_top`. -/
theorem exists_nontrivial_linearKripke_separation :
    ∃ (V : Bool → UpperSet (Fin 2)),
      ¬ _root_.IntFormula.Forces V 0 (.imp (.var false) (.var true)) ∧
      (LBMStructure.ofLinearKripke V).eval 0
        (Formula.ofIntFormula (.imp (.var false) (.var true))) = ⊥ ∧
      _root_.IntFormula.Forces V 0
        (.or (.imp (.var false) (.var true)) (.imp (.var true) (.var false))) ∧
      (LBMStructure.ofLinearKripke V).eval 0
        (Formula.ofIntFormula
          (.or (.imp (.var false) (.var true)) (.imp (.var true) (.var false)))) = ⊤ := by
  let V : Bool → UpperSet (Fin 2) := fun b ↦
    if b then (⊤ : UpperSet (Fin 2)) else UpperSet.Ici 1
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro h
    have hmem : (1 : Fin 2) ∈ V true := h (by decide : (0 : Fin 2) ≤ 1) (by simp [V])
    simp [V] at hmem
  · rw [Formula.ofIntFormula_imp, LBMStructure.eval_impl]
    refine cinf_of_exists ⟨1, (by decide : (0 : Fin 2) < 1), ?_⟩
    have h1f : (1 : Fin 2) ∈ V false := by simp [V]
    have h1t : (1 : Fin 2) ∉ V true := by simp [V]
    rw [Formula.ofIntFormula_var, Formula.ofIntFormula_var,
      LBMStructure.eval_atom, LBMStructure.eval_atom,
      (LBMStructure.ofLinearKripke_val_eq_top_iff V 1 false).mpr h1f,
      (LBMStructure.ofLinearKripke_val_eq_bot_iff V 1 true).mpr h1t,
      ← BLAlgebra.one_eq_top, BLAlgebra.one_resid, BLAlgebra.one_eq_top]
    exact StdMVChain.bot_lt_top
  · right
    intro u _ hu
    simp [V] at hu
  · rw [Formula.ofIntFormula_or, Formula.ofIntFormula_imp, Formula.ofIntFormula_imp]
    exact (LBMStructure.ofLinearKripke V).eval_prelin 0 (Formula.atom false) (Formula.atom true)

end NonVacuityAndConcreteChecks

end Papers.arxiv_2308_04518
