module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achintya Raya Polavarapu, Vladimir G.
   Troitsky, "A representation of sup-completion", arXiv:2306.06248v1,
   https://arxiv.org/abs/2306.06248v1, DOI: https://doi.org/10.1090/proc/16796. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06248.CInfty
public import Papers.arxiv_2306_06248.Defs

import Papers.arxiv_2306_06248.Uniqueness

/-!
# Functional Representation of the Sup-Completion

Construction and verification of the functional sup-completion of an order-complete (Dedekind
complete) vector lattice `X` represented as an order-dense Riesz subspace of $C^\infty(K)$ on an
extremally disconnected compact Hausdorff space `K`, following Polavarapu–Troitsky (*A
representation of sup-completion*, `arXiv:2306.06248`):

1. **Bundled order-dense Riesz representations (`OrderDenseRieszRep`)**: linear order-dense lattice
   embeddings `ρ : X →ₗ[ℝ] CInfty K`, including the canonical identity representation
   `OrderDenseRieszRep.id K` on `CInfty K`.
2. **Functional sup-completion cone (`FuncSupCompletion`)**: the cone
   $\{u \in C(K, \overline{\mathbb{R}}) \mid \exists f \in X,\, \rho(f) \le u\}$ equipped with open
   dense finiteness from below (`{t | ⊥ < u t}`), canonical embeddings (`ofX`, `ofCInftyGe`,
   `ofNonneg`), `AddCommMonoid` via `denseAdd`, `Module ℝ≥0`, pointwise `Lattice`, `OrderTop`,
   `IsOrderedAddMonoid`, and `PosSMulMono ℝ≥0`.
3. **Main representation theorem (`FuncSupCompletion.instIsSupCompletion`)**: when `X` is Dedekind
   complete (`ConditionallyCompleteLattice X`), the invertible part of `FuncSupCompletion ρ` is
   canonically Riesz-isomorphic to `X` (`FuncSupCompletion.invertiblePartEquiv`) and
   `FuncSupCompletion ρ` satisfies all of Donner's sup-completion axioms (`IsSupCompletion`), with
   nonempty suprema and bounded-below infima agreeing with `sSup`/`sInf` in `C(K, EReal)`.
4. **Distributivity of addition over suprema of subsets of `X`**: concrete `FuncSupCompletion ρ`
   forms (`isLUB_add_ofX`, `supC_add_ofX`, and `sSup_toContinuousMap_add_ofX`).

## Main declarations

- `Papers.«arxiv-2306.06248».OrderDenseRieszRep`,
  `Papers.«arxiv-2306.06248».OrderDenseRieszRep.id`
- `Papers.«arxiv-2306.06248».FuncSupCompletion`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.range_toContinuousMap`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.isOpen_gt_bot`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.dense_gt_bot`
- `Papers.«arxiv-2306.06248».FuncSupCompletion.ofX`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.ofCInftyGe`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.ofNonneg`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.add_apply_of_gt_bot`
- `Papers.«arxiv-2306.06248».FuncSupCompletion.isAddUnit_iff_mem_range_ofX`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.invertiblePartEquiv`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.instIsSupCompletion`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.toContinuousMap_supC`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.toContinuousMap_infC`
- `Papers.«arxiv-2306.06248».FuncSupCompletion.isLUB_add_ofX`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.supC_add_ofX`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.sSup_toContinuousMap_add_ofX`

## Source correspondence

- Section 1, `\label{main}` (`main.tex`, lines 149–156) and
  Section 2, `\label{C-def}` (lines 207–388): `FuncSupCompletion`,
  `FuncSupCompletion.isAddUnit_iff_mem_range_ofX`, `FuncSupCompletion.invertiblePartEquiv`, and
  `FuncSupCompletion.instIsSupCompletion`.
- Section 2, `\label{distr}` (`main.tex`, lines 391–412):
  `FuncSupCompletion.isLUB_add_ofX`, `FuncSupCompletion.supC_add_ofX`, and
  `FuncSupCompletion.sSup_toContinuousMap_add_ofX`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06248

open Set TopologicalSpace
open scoped NNReal Topology

/-! ### Bundled Order-Dense Riesz Representations (`OrderDenseRieszRep`) -/

/-- Bundled order-dense Riesz representation of a real vector lattice `X` into $C^\infty(K)$ on an
extremally disconnected compact Hausdorff space `K`. -/
@[ext]
structure OrderDenseRieszRep (K X : Type*)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
    [AddCommGroup X] [Lattice X] [Module ℝ X] extends X →ₗ[ℝ] CInfty K where
  /-- The underlying linear map is an injective order-dense Riesz homomorphism into `CInfty K`. -/
  isOrderDense : IsOrderDenseRieszRep toLinearMap

namespace OrderDenseRieszRep

section Basic

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [Lattice X] [Module ℝ X]

/-- `FunLike` instance on `OrderDenseRieszRep K X`. -/
instance instFunLike : FunLike (OrderDenseRieszRep K X) X (CInfty K) where
  coe ρ := ρ.toFun
  coe_injective ρ₁ ρ₂ h := by
    cases ρ₁; cases ρ₂; congr; exact DFunLike.coe_injective h

/-- `LinearMapClass` instance on `OrderDenseRieszRep K X`. -/
instance instLinearMapClass : LinearMapClass (OrderDenseRieszRep K X) ℝ X (CInfty K) where
  map_add ρ := ρ.map_add'
  map_smulₛₗ ρ := ρ.map_smul'

@[simp, grind =]
lemma toLinearMap_apply (ρ : OrderDenseRieszRep K X) (x : X) : ρ.toLinearMap x = ρ x := rfl

@[simp, grind =]
lemma mk_apply (ι : X →ₗ[ℝ] CInfty K) (h : IsOrderDenseRieszRep ι) (x : X) :
    (OrderDenseRieszRep.mk ι h) x = ι x := rfl

/-- Every `OrderDenseRieszRep` is injective. -/
theorem injective (ρ : OrderDenseRieszRep K X) : Function.Injective ρ :=
  ρ.isOrderDense.injective

/-- An `OrderDenseRieszRep` preserves binary suprema. -/
@[simp, grind =]
theorem map_sup (ρ : OrderDenseRieszRep K X) (x y : X) : ρ (x ⊔ y) = ρ x ⊔ ρ y :=
  ρ.isOrderDense.map_sup x y

/-- An `OrderDenseRieszRep` preserves binary infima. -/
@[simp, grind =]
theorem map_inf (ρ : OrderDenseRieszRep K X) (x y : X) : ρ (x ⊓ y) = ρ x ⊓ ρ y :=
  ρ.isOrderDense.map_inf x y

/-- An `OrderDenseRieszRep` preserves lattice moduli `|x| = x ⊔ -x`. -/
@[simp, grind =]
theorem map_abs (ρ : OrderDenseRieszRep K X) (x : X) : ρ |x| = |ρ x| :=
  ρ.isOrderDense.map_abs x

/-- An `OrderDenseRieszRep` preserves and reflects `≤`. -/
@[simp, grind =]
theorem le_iff (ρ : OrderDenseRieszRep K X) {x y : X} : ρ x ≤ ρ y ↔ x ≤ y :=
  ρ.isOrderDense.le_iff

/-- An `OrderDenseRieszRep` preserves and reflects `<`. -/
@[simp, grind =]
theorem lt_iff (ρ : OrderDenseRieszRep K X) {x y : X} : ρ x < ρ y ↔ x < y :=
  ρ.isOrderDense.lt_iff

/-- Order density of `ρ`: every strictly positive `g : CInfty K` dominates `ρ x` for some `x : X`
with `0 < ρ x`. -/
theorem exists_pos_le (ρ : OrderDenseRieszRep K X) {g : CInfty K} (hg : 0 < g) :
    ∃ x : X, 0 < ρ x ∧ ρ x ≤ g :=
  ρ.isOrderDense.exists_pos_le hg

/-- Regularity of `ρ`: existing least upper bounds in `X` are preserved in `CInfty K`. -/
theorem isLUB_image (ρ : OrderDenseRieszRep K X) {S : Set X} {x : X} (hx : IsLUB S x) :
    IsLUB (ρ '' S) (ρ x) :=
  ρ.isOrderDense.isLUB_image hx

/-- Dual regularity of `ρ`: existing greatest lower bounds in `X` are preserved in `CInfty K`. -/
theorem isGLB_image (ρ : OrderDenseRieszRep K X) {S : Set X} {x : X} (hx : IsGLB S x) :
    IsGLB (ρ '' S) (ρ x) :=
  ρ.isOrderDense.isGLB_image hx

end Basic

section Id

/-- The canonical identity `OrderDenseRieszRep` of `CInfty K` into itself. -/
noncomputable def id (K : Type*)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K] :
    OrderDenseRieszRep K (CInfty K) where
  toLinearMap := LinearMap.id
  isOrderDense := isOrderDenseRieszRep_id

@[simp, grind =]
lemma id_apply {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
    (f : CInfty K) : OrderDenseRieszRep.id K f = f := rfl

end Id

end OrderDenseRieszRep

/-! ### Functional Sup-Completion Cone (`FuncSupCompletion`) -/

/-- The functional sup-completion cone
$\{u \in C(K, \overline{\mathbb{R}}) \mid \exists f \in X,\, \rho(f) \le u\}$ associated with an
order-dense Riesz representation `ρ : OrderDenseRieszRep K X`. -/
@[ext]
structure FuncSupCompletion
    {K X : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
    [AddCommGroup X] [Lattice X] [Module ℝ X]
    (ρ : OrderDenseRieszRep K X) where
  /-- The underlying extended-real-valued continuous function on `K`. -/
  toContinuousMap : C(K, EReal)
  /-- Existence of an element `f : X` whose representation lies below `toContinuousMap`. -/
  exists_le : ∃ f : X, (ρ f).toContinuousMap ≤ toContinuousMap

namespace FuncSupCompletion

section ConeAndLattice

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [Lattice X] [Module ℝ X]
  {ρ : OrderDenseRieszRep K X}

/-- Pointwise evaluation `FunLike` instance on `FuncSupCompletion ρ`. -/
instance instFunLike : FunLike (FuncSupCompletion ρ) K EReal where
  coe u := u.toContinuousMap
  coe_injective _ _ h := FuncSupCompletion.ext (DFunLike.coe_injective h)

/-- Bundled continuous-map class instance on `FuncSupCompletion ρ`. -/
instance instContinuousMapClass : ContinuousMapClass (FuncSupCompletion ρ) K EReal where
  map_continuous u := u.toContinuousMap.continuous

@[simp]
lemma toContinuousMap_apply (u : FuncSupCompletion ρ) (t : K) : u.toContinuousMap t = u t := rfl

@[simp]
lemma coe_mk (u : C(K, EReal)) (hu : ∃ f : X, (ρ f).toContinuousMap ≤ u) (t : K) :
    (⟨u, hu⟩ : FuncSupCompletion ρ) t = u t := rfl

/-- `FuncSupCompletion.toContinuousMap` is injective. -/
lemma toContinuousMap_injective :
    Function.Injective (FuncSupCompletion.toContinuousMap (ρ := ρ)) :=
  fun _ _ ↦ FuncSupCompletion.ext

/-- Set characterization of `FuncSupCompletion ρ` inside `C(K, EReal)` as the set of continuous
extended-real functions dominating `(ρ f).toContinuousMap` for some `f : X`. -/
theorem range_toContinuousMap :
    Set.range (FuncSupCompletion.toContinuousMap (ρ := ρ)) =
      {u : C(K, EReal) | ∃ f : X, (ρ f).toContinuousMap ≤ u} := by
  ext u
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.exists_le, fun hu ↦ ⟨⟨u, hu⟩, rfl⟩⟩

/-- For every `u : FuncSupCompletion ρ`, the locus `{t : K | ⊥ < u t}` where `u` exceeds `-∞` is
open in `K`. -/
theorem isOpen_gt_bot (u : FuncSupCompletion ρ) : IsOpen {t : K | ⊥ < u t} :=
  isOpen_Ioi.preimage u.toContinuousMap.continuous

/-- For every `u : FuncSupCompletion ρ`, the locus `{t : K | ⊥ < u t}` where `u` exceeds `-∞` is
dense in `K`. -/
theorem dense_gt_bot (u : FuncSupCompletion ρ) : Dense {t : K | ⊥ < u t} := by
  obtain ⟨f, hf⟩ := u.exists_le
  refine Dense.mono (fun t ht ↦ ?_) (ρ f).dense_finiteLocus
  exact (bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp ht).1).trans_le (hf t)

private lemma dense_inter_gt_bot (u₁ u₂ : FuncSupCompletion ρ) :
    Dense ({t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t}) :=
  u₁.dense_gt_bot.inter_of_isOpen_left u₂.dense_gt_bot u₁.isOpen_gt_bot

private lemma dense_inter3_gt_bot (u₁ u₂ u₃ : FuncSupCompletion ρ) :
    Dense (({t : K | ⊥ < u₁ t} ∩ {t : K | ⊥ < u₂ t}) ∩ {t : K | ⊥ < u₃ t}) :=
  (dense_inter_gt_bot u₁ u₂).inter_of_isOpen_left u₃.dense_gt_bot
    (u₁.isOpen_gt_bot.inter u₂.isOpen_gt_bot)

private lemma eq_of_eqOn_dense {u v : FuncSupCompletion ρ} {U : Set K} (hU : Dense U)
    (huv : ∀ t ∈ U, u t = v t) : u = v :=
  FuncSupCompletion.ext <| DFunLike.coe_injective <|
    Continuous.ext_on hU u.toContinuousMap.continuous v.toContinuousMap.continuous huv

private lemma le_of_leOn_dense {u v : FuncSupCompletion ρ} {U : Set K} (hU : Dense U)
    (huv : ∀ t ∈ U, u t ≤ v t) :
    u.toContinuousMap ≤ v.toContinuousMap := fun t ↦
  closure_minimal (fun x hx ↦ huv x hx)
    (isClosed_le u.toContinuousMap.continuous v.toContinuousMap.continuous) (hU t)

/-- Canonical embedding of `X` into `FuncSupCompletion ρ` via `ρ`. -/
def ofX (ρ : OrderDenseRieszRep K X) (f : X) : FuncSupCompletion ρ :=
  ⟨(ρ f).toContinuousMap, ⟨f, le_rfl⟩⟩

lemma ofX_def (ρ : OrderDenseRieszRep K X) (f : X) :
    ofX ρ f = ⟨(ρ f).toContinuousMap, ⟨f, le_rfl⟩⟩ := rfl

@[simp, grind =]
lemma ofX_apply (ρ : OrderDenseRieszRep K X) (f : X) (t : K) : ofX ρ f t = ρ f t := rfl

@[simp, grind =]
lemma toContinuousMap_ofX (ρ : OrderDenseRieszRep K X) (f : X) :
    (ofX ρ f).toContinuousMap = (ρ f).toContinuousMap := rfl

/-- Embedding of an element `g : CInfty K` dominating some `ρ f` (`f : X`) into
`FuncSupCompletion ρ`. -/
def ofCInftyGe {g : CInfty K} (hg : ∃ f : X, ρ f ≤ g) : FuncSupCompletion ρ :=
  ⟨g.toContinuousMap, hg⟩

lemma ofCInftyGe_def {g : CInfty K} (hg : ∃ f : X, ρ f ≤ g) :
    ofCInftyGe hg = ⟨g.toContinuousMap, hg⟩ := rfl

@[simp, grind =]
lemma ofCInftyGe_apply {g : CInfty K} (hg : ∃ f : X, ρ f ≤ g) (t : K) :
    ofCInftyGe hg t = g t := rfl

@[simp, grind =]
lemma toContinuousMap_ofCInftyGe {g : CInfty K} (hg : ∃ f : X, ρ f ≤ g) :
    (ofCInftyGe hg).toContinuousMap = g.toContinuousMap := rfl

/-- Embedding of any nonnegative continuous function `u : C(K, EReal)` (`0 ≤ u`) into
`FuncSupCompletion ρ`, witnessed by `0 = ρ 0 ≤ u`. -/
def ofNonneg {u : C(K, EReal)} (hu : 0 ≤ u) : FuncSupCompletion ρ :=
  ⟨u, ⟨0, by simpa using hu⟩⟩

lemma ofNonneg_def {u : C(K, EReal)} (hu : 0 ≤ u) :
    (ofNonneg hu : FuncSupCompletion ρ) = ⟨u, ⟨0, by simpa using hu⟩⟩ := rfl

@[simp, grind =]
lemma ofNonneg_apply {u : C(K, EReal)} (hu : 0 ≤ u) (t : K) :
    (ofNonneg hu : FuncSupCompletion ρ) t = u t := rfl

@[simp, grind =]
lemma toContinuousMap_ofNonneg {u : C(K, EReal)} (hu : 0 ≤ u) :
    (ofNonneg hu : FuncSupCompletion ρ).toContinuousMap = u := rfl

/-- Zero element of `FuncSupCompletion ρ` (constant function `0`). -/
noncomputable instance instZero : Zero (FuncSupCompletion ρ) where
  zero := ⟨0, ⟨0, by simp⟩⟩

/-- Default inhabited instance on `FuncSupCompletion ρ`. -/
noncomputable instance instInhabited : Inhabited (FuncSupCompletion ρ) := ⟨0⟩

@[simp, grind =]
lemma zero_apply (t : K) : (0 : FuncSupCompletion ρ) t = 0 := rfl

@[simp]
lemma toContinuousMap_zero : (0 : FuncSupCompletion ρ).toContinuousMap = 0 := rfl

/-- Addition on `FuncSupCompletion ρ`, defined by unique continuous extension of `u₁ t + u₂ t` from
the open dense locus `{t | ⊥ < u₁ t} ∩ {t | ⊥ < u₂ t}` via `denseAdd`. -/
noncomputable instance instAdd : Add (FuncSupCompletion ρ) where
  add u₁ u₂ :=
    let hU : Dense ({t : K | ⊥ < u₁.toContinuousMap t} ∩ {t : K | ⊥ < u₂.toContinuousMap t}) := by
      exact dense_inter_gt_bot u₁ u₂
    let w := denseAdd hU
    { toContinuousMap := w
      exists_le := by
        obtain ⟨f₁, hf₁⟩ := u₁.exists_le
        obtain ⟨f₂, hf₂⟩ := u₂.exists_le
        have hV : Dense ((ρ f₁).finiteLocus ∩ (ρ f₂).finiteLocus) :=
          (ρ f₁).dense_finiteLocus.inter_of_isOpen_left
            (ρ f₂).dense_finiteLocus (ρ f₁).isOpen_finiteLocus
        refine ⟨f₁ + f₂, fun t ↦ closure_minimal (fun x hx ↦ ?_)
          (isClosed_le (ρ (f₁ + f₂)).toContinuousMap.continuous w.continuous) (hV t)⟩
        obtain ⟨hx₁, hx₂⟩ := hx
        have hbot₁ : ⊥ < u₁.toContinuousMap x :=
          (bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp hx₁).1).trans_le (hf₁ x)
        have hbot₂ : ⊥ < u₂.toContinuousMap x :=
          (bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp hx₂).1).trans_le (hf₂ x)
        change (ρ (f₁ + f₂)) x ≤ w x
        rw [map_add, CInfty.add_apply_of_mem ⟨hx₁, hx₂⟩,
          denseAdd_apply_of_mem hU ⟨hbot₁, hbot₂⟩]
        exact add_le_add (hf₁ x) (hf₂ x) }

/-- Whenever both `u₁ t` and `u₂ t` strictly exceed `⊥`, `(u₁ + u₂) t = u₁ t + u₂ t`. -/
@[simp, grind =]
theorem add_apply_of_gt_bot {u₁ u₂ : FuncSupCompletion ρ} {t : K}
    (hu₁ : ⊥ < u₁ t) (hu₂ : ⊥ < u₂ t) :
    (u₁ + u₂) t = u₁ t + u₂ t :=
  denseAdd_apply_of_mem (u₁ := u₁.toContinuousMap) (u₂ := u₂.toContinuousMap)
    (dense_inter_gt_bot u₁ u₂) ⟨hu₁, hu₂⟩

/-- Additive commutative monoid structure on `FuncSupCompletion ρ`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (FuncSupCompletion ρ) where
  add_assoc u₁ u₂ u₃ := by
    refine eq_of_eqOn_dense (dense_inter3_gt_bot u₁ u₂ u₃) fun t ⟨⟨hu₁, hu₂⟩, hu₃⟩ ↦ ?_
    have hu₁₂ : ⊥ < (u₁ + u₂) t := by
      rw [add_apply_of_gt_bot hu₁ hu₂]
      exact EReal.bot_lt_add_iff.mpr ⟨hu₁, hu₂⟩
    have hu₂₃ : ⊥ < (u₂ + u₃) t := by
      rw [add_apply_of_gt_bot hu₂ hu₃]
      exact EReal.bot_lt_add_iff.mpr ⟨hu₂, hu₃⟩
    rw [add_apply_of_gt_bot hu₁₂ hu₃, add_apply_of_gt_bot hu₁ hu₂,
      add_apply_of_gt_bot hu₁ hu₂₃, add_apply_of_gt_bot hu₂ hu₃, add_assoc]
  zero_add u := by
    refine eq_of_eqOn_dense u.dense_gt_bot fun t hu ↦ ?_
    have h0 : (⊥ : EReal) < (0 : FuncSupCompletion ρ) t := EReal.bot_lt_coe 0
    rw [add_apply_of_gt_bot h0 hu, zero_apply, zero_add]
  add_zero u := by
    refine eq_of_eqOn_dense u.dense_gt_bot fun t hu ↦ ?_
    have h0 : (⊥ : EReal) < (0 : FuncSupCompletion ρ) t := EReal.bot_lt_coe 0
    rw [add_apply_of_gt_bot hu h0, zero_apply, add_zero]
  nsmul := nsmulRec
  add_comm u₁ u₂ := by
    refine eq_of_eqOn_dense (dense_inter_gt_bot u₁ u₂) fun t ⟨hu₁, hu₂⟩ ↦ ?_
    rw [add_apply_of_gt_bot hu₁ hu₂, add_apply_of_gt_bot hu₂ hu₁, add_comm]

/-- Nonnegative real scalar multiplication on `FuncSupCompletion ρ`, defined pointwise with
`0 * ±∞ = 0`. -/
noncomputable instance instSMulNNReal : SMul ℝ≥0 (FuncSupCompletion ρ) where
  smul r u :=
    { toContinuousMap :=
        { toFun := fun t ↦ ((r : ℝ) : EReal) * u t
          continuous_toFun := continuous_iff_continuousAt.mpr fun t ↦
            EReal.Tendsto.const_mul u.toContinuousMap.continuous.continuousAt
              (.inl (EReal.coe_ne_bot (r : ℝ))) (.inl (EReal.coe_ne_top (r : ℝ))) }
      exists_le := by
        obtain ⟨f, hf⟩ := u.exists_le
        refine ⟨(r : ℝ) • f, fun t ↦ ?_⟩
        change (ρ ((r : ℝ) • f)) t ≤ ((r : ℝ) : EReal) * u t
        rw [map_smul, CInfty.smul_apply]
        exact mul_le_mul_of_nonneg_left (hf t) (EReal.coe_nonneg.mpr r.2) }

@[simp, grind =]
lemma smul_apply (r : ℝ≥0) (u : FuncSupCompletion ρ) (t : K) :
    (r • u) t = ((r : ℝ) : EReal) * u t := rfl

private lemma bot_lt_smul_of_gt_bot (r : ℝ≥0) {u : FuncSupCompletion ρ} {t : K}
    (hu : ⊥ < u t) : ⊥ < (r • u) t := by
  rw [smul_apply]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr0 : (0 : EReal) < ((r : ℝ) : EReal) :=
      EReal.coe_pos.mpr (NNReal.coe_pos.mpr hr.bot_lt)
    rcases eq_or_ne (u t) ⊤ with htop | hne_top
    · simp [htop, EReal.mul_top_of_pos hr0]
    · lift u t to ℝ using ⟨hne_top, hu.ne'⟩ with rx
      rw [← EReal.coe_mul]
      exact EReal.bot_lt_coe ((r : ℝ) * rx)

/-- `Module ℝ≥0 (FuncSupCompletion ρ)` cone structure. -/
noncomputable instance instModuleNNReal : Module ℝ≥0 (FuncSupCompletion ρ) where
  one_smul u := FuncSupCompletion.ext <| ContinuousMap.ext fun t ↦ by simp [smul_apply]
  mul_smul r s u := FuncSupCompletion.ext <| ContinuousMap.ext fun t ↦ by
    change (((r * s : ℝ≥0) : ℝ) : EReal) * u t = ((r : ℝ) : EReal) * (((s : ℝ) : EReal) * u t)
    rw [NNReal.coe_mul, EReal.coe_mul, mul_assoc]
  smul_zero r := FuncSupCompletion.ext <| ContinuousMap.ext fun t ↦ by simp [smul_apply]
  smul_add r u₁ u₂ := by
    refine eq_of_eqOn_dense (dense_inter_gt_bot u₁ u₂) fun t ⟨hu₁, hu₂⟩ ↦ ?_
    rw [smul_apply, add_apply_of_gt_bot hu₁ hu₂,
      add_apply_of_gt_bot (bot_lt_smul_of_gt_bot r hu₁) (bot_lt_smul_of_gt_bot r hu₂),
      smul_apply, smul_apply]
    exact EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr r.2)
      (EReal.coe_ne_top _) (u₁ t) (u₂ t)
  add_smul r s u := by
    refine eq_of_eqOn_dense u.dense_gt_bot fun t hu ↦ ?_
    rw [smul_apply, add_apply_of_gt_bot (bot_lt_smul_of_gt_bot r hu) (bot_lt_smul_of_gt_bot s hu),
      smul_apply, smul_apply]
    have hadd : (((r + s : ℝ≥0) : ℝ) : EReal) = ((r : ℝ) : EReal) + ((s : ℝ) : EReal) := by
      rw [NNReal.coe_add, EReal.coe_add]
    rw [hadd]
    exact EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr r.2) (EReal.coe_nonneg.mpr s.2)
  zero_smul u := FuncSupCompletion.ext <| ContinuousMap.ext fun t ↦ by simp [smul_apply]

/-- Pointwise partial order on `FuncSupCompletion ρ`. -/
noncomputable instance instPartialOrder : PartialOrder (FuncSupCompletion ρ) :=
  PartialOrder.lift FuncSupCompletion.toContinuousMap toContinuousMap_injective

lemma le_def {u v : FuncSupCompletion ρ} : u ≤ v ↔ ∀ t : K, u t ≤ v t := Iff.rfl

@[simp]
lemma toContinuousMap_le_toContinuousMap {u v : FuncSupCompletion ρ} :
    u.toContinuousMap ≤ v.toContinuousMap ↔ u ≤ v := Iff.rfl

/-- Pointwise binary supremum on `FuncSupCompletion ρ`. -/
noncomputable instance instMax : Max (FuncSupCompletion ρ) where
  max u₁ u₂ :=
    { toContinuousMap := u₁.toContinuousMap ⊔ u₂.toContinuousMap
      exists_le := by
        obtain ⟨f₁, hf₁⟩ := u₁.exists_le
        obtain ⟨f₂, hf₂⟩ := u₂.exists_le
        refine ⟨f₁ ⊔ f₂, ?_⟩
        rw [ρ.map_sup, CInfty.toContinuousMap_sup]
        exact sup_le_sup hf₁ hf₂ }

/-- Pointwise binary infimum on `FuncSupCompletion ρ`. -/
noncomputable instance instMin : Min (FuncSupCompletion ρ) where
  min u₁ u₂ :=
    { toContinuousMap := u₁.toContinuousMap ⊓ u₂.toContinuousMap
      exists_le := by
        obtain ⟨f₁, hf₁⟩ := u₁.exists_le
        obtain ⟨f₂, hf₂⟩ := u₂.exists_le
        refine ⟨f₁ ⊓ f₂, ?_⟩
        rw [ρ.map_inf, CInfty.toContinuousMap_inf]
        exact inf_le_inf hf₁ hf₂ }

/-- Pointwise lattice structure on `FuncSupCompletion ρ`. -/
noncomputable instance instLattice : Lattice (FuncSupCompletion ρ) :=
  toContinuousMap_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
lemma sup_apply (u v : FuncSupCompletion ρ) (t : K) : (u ⊔ v) t = u t ⊔ v t := rfl

@[simp]
lemma toContinuousMap_sup (u v : FuncSupCompletion ρ) :
    (u ⊔ v).toContinuousMap = u.toContinuousMap ⊔ v.toContinuousMap := rfl

@[simp, grind =]
lemma inf_apply (u v : FuncSupCompletion ρ) (t : K) : (u ⊓ v) t = u t ⊓ v t := rfl

@[simp]
lemma toContinuousMap_inf (u v : FuncSupCompletion ρ) :
    (u ⊓ v).toContinuousMap = u.toContinuousMap ⊓ v.toContinuousMap := rfl

/-- Greatest element `⊤` (constant `+∞`) on `FuncSupCompletion ρ`. -/
noncomputable instance instOrderTop : OrderTop (FuncSupCompletion ρ) where
  top := ⟨ContinuousMap.const K ⊤, ⟨0, fun _ ↦ le_top⟩⟩
  le_top _ _ := le_top

@[simp, grind =]
lemma top_apply (t : K) : (⊤ : FuncSupCompletion ρ) t = ⊤ := rfl

@[simp]
lemma toContinuousMap_top : (⊤ : FuncSupCompletion ρ).toContinuousMap = ⊤ := rfl

/-- Translation monotonicity of addition on `FuncSupCompletion ρ`. -/
noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (FuncSupCompletion ρ) where
  add_le_add_left u₁ u₂ hle w := by
    refine le_of_leOn_dense (dense_inter3_gt_bot u₁ u₂ w) fun t ⟨⟨hu₁, hu₂⟩, hw⟩ ↦ ?_
    change (u₁ + w) t ≤ (u₂ + w) t
    rw [add_apply_of_gt_bot hu₁ hw, add_apply_of_gt_bot hu₂ hw]
    exact add_le_add (hle t) le_rfl

/-- Nonnegative scalar multiplication is monotone on `FuncSupCompletion ρ`. -/
noncomputable instance instPosSMulMonoNNReal : PosSMulMono ℝ≥0 (FuncSupCompletion ρ) where
  smul_le_smul_of_nonneg_left r _ _ _ h t :=
    mul_le_mul_of_nonneg_left (h t) (EReal.coe_nonneg.mpr r.2)

/-! ### `ofX` Embedding API -/

@[simp, grind =]
lemma ofX_zero (ρ : OrderDenseRieszRep K X) : ofX ρ 0 = 0 := by
  ext t
  simp

@[simp, grind =]
lemma ofX_add (ρ : OrderDenseRieszRep K X) (f g : X) :
    ofX ρ (f + g) = ofX ρ f + ofX ρ g := by
  have hV : Dense ((ρ f).finiteLocus ∩ (ρ g).finiteLocus) :=
    (ρ f).dense_finiteLocus.inter_of_isOpen_left
      (ρ g).dense_finiteLocus (ρ f).isOpen_finiteLocus
  refine eq_of_eqOn_dense hV fun t ⟨hf, hg⟩ ↦ ?_
  have hbf : ⊥ < ofX ρ f t := bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp hf).1
  have hbg : ⊥ < ofX ρ g t := bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp hg).1
  rw [add_apply_of_gt_bot hbf hbg, ofX_apply, ofX_apply, ofX_apply, map_add,
    CInfty.add_apply_of_mem ⟨hf, hg⟩]

@[simp, grind =]
lemma ofX_smul_nnreal (ρ : OrderDenseRieszRep K X) (r : ℝ≥0) (f : X) :
    ofX ρ ((r : ℝ) • f) = r • ofX ρ f := by
  ext t
  simp [map_smul]

@[simp, grind =]
lemma ofX_sup (ρ : OrderDenseRieszRep K X) (f g : X) :
    ofX ρ (f ⊔ g) = ofX ρ f ⊔ ofX ρ g := by
  ext t
  simp

@[simp, grind =]
lemma ofX_inf (ρ : OrderDenseRieszRep K X) (f g : X) :
    ofX ρ (f ⊓ g) = ofX ρ f ⊓ ofX ρ g := by
  ext t
  simp

@[simp, grind =]
lemma ofX_le_ofX {ρ : OrderDenseRieszRep K X} {f g : X} :
    ofX ρ f ≤ ofX ρ g ↔ f ≤ g := by
  rw [← toContinuousMap_le_toContinuousMap, toContinuousMap_ofX, toContinuousMap_ofX,
    CInfty.toContinuousMap_le_toContinuousMap, ρ.le_iff]

/-- The canonical embedding `ofX ρ : X → FuncSupCompletion ρ` is injective. -/
theorem ofX_injective (ρ : OrderDenseRieszRep K X) : Function.Injective (ofX ρ) :=
  fun _ _ h ↦ ρ.injective (CInfty.toContinuousMap_injective (congrArg toContinuousMap h))

@[simp, grind =]
lemma ofX_inj {ρ : OrderDenseRieszRep K X} {f g : X} :
    ofX ρ f = ofX ρ g ↔ f = g :=
  (ofX_injective ρ).eq_iff

@[simp, grind =]
lemma ofX_lt_ofX {ρ : OrderDenseRieszRep K X} {f g : X} :
    ofX ρ f < ofX ρ g ↔ f < g := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ofX_le_ofX, ne_eq, ne_eq, ofX_inj]

end ConeAndLattice

/-! ### Main Representation Theorem (`IsSupCompletion (FuncSupCompletion ρ)`) -/

section SupCompletion

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [Module ℝ X]
  {ρ : OrderDenseRieszRep K X}

private lemma exists_clopen_mem_subset {U : Set K} (hUo : IsOpen U) {t : K} (ht : t ∈ U) :
    ∃ V : Clopens K, t ∈ V ∧ (V : Set K) ⊆ U := by
  obtain ⟨F, hF_nhds, hF_closed, hFU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds ht)
  refine ⟨⟨closure (interior F), isClosed_closure,
      ExtremallyDisconnected.open_closure _ isOpen_interior⟩,
    subset_closure (mem_interior_iff_mem_nhds.mpr hF_nhds),
    (closure_mono interior_subset).trans (hF_closed.closure_eq.subset.trans hFU)⟩

private lemma exists_ofX_eq_of_le {u : FuncSupCompletion ρ} {h : X} (huh : u ≤ ofX ρ h) :
    ∃ y : X, ofX ρ y = u := by
  obtain ⟨f, hf⟩ := u.exists_le
  have hV : Dense ((ρ f).finiteLocus ∩ (ρ h).finiteLocus) :=
    (ρ f).dense_finiteLocus.inter_of_isOpen_left
      (ρ h).dense_finiteLocus (ρ f).isOpen_finiteLocus
  have hfin : Dense {t : K | u.toContinuousMap t ≠ ⊥ ∧ u.toContinuousMap t ≠ ⊤} := by
    refine Dense.mono (fun t ht ↦ ?_) hV
    obtain ⟨htf, hth⟩ := ht
    exact ⟨((bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp htf).1).trans_le (hf t)).ne',
      ((huh t).trans_lt (lt_top_iff_ne_top.mpr (CInfty.mem_finiteLocus_iff.mp hth).2)).ne⟩
  let u₀ : CInfty K := ⟨u.toContinuousMap, hfin⟩
  have hfu₀ : ρ f ≤ u₀ := hf
  have hu₀h : u₀ ≤ ρ h := huh
  obtain ⟨y, hy⟩ := ρ.isOrderDense.exists_eq_of_le_of_le hfu₀ hu₀h
  exact ⟨y, FuncSupCompletion.ext (congrArg CInfty.toContinuousMap hy)⟩

/-- An element `u : FuncSupCompletion ρ` is additively invertible if and only if it lies in the
image of `X` under `FuncSupCompletion.ofX ρ`. -/
theorem isAddUnit_iff_mem_range_ofX (u : FuncSupCompletion ρ) :
    IsAddUnit u ↔ ∃ f : X, FuncSupCompletion.ofX ρ f = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · obtain ⟨v, huv, _⟩ := isAddUnit_iff_exists.mp hu
    obtain ⟨f, hf⟩ := u.exists_le
    obtain ⟨g, hg⟩ := v.exists_le
    have hV : Dense ((ρ f).finiteLocus ∩ (ρ g).finiteLocus) :=
      (ρ f).dense_finiteLocus.inter_of_isOpen_left
        (ρ g).dense_finiteLocus (ρ f).isOpen_finiteLocus
    have hu_le : u ≤ ofX ρ (-g) := by
      refine le_of_leOn_dense hV fun t ⟨htf, htg⟩ ↦ ?_
      have hbu : ⊥ < u t :=
        (bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp htf).1).trans_le (hf t)
      have hbv : ⊥ < v t :=
        (bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp htg).1).trans_le (hg t)
      have hsum : u t + v t = 0 := by
        rw [← add_apply_of_gt_bot hbu hbv, huv, zero_apply]
      have hu_ne_top : u t ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.top_add_of_ne_bot hbv.ne'] at hsum
        exact EReal.top_ne_zero hsum
      obtain ⟨hg_bot, hg_top⟩ := CInfty.mem_finiteLocus_iff.mp htg
      have hgt : ρ g t ≤ v t := hg t
      lift u t to ℝ using ⟨hu_ne_top, hbu.ne'⟩ with ru
      lift ρ g t to ℝ using ⟨hg_top, hg_bot⟩ with rg hrg
      have hle_zero : ((ru + rg : ℝ) : EReal) ≤ 0 := by
        rw [EReal.coe_add]
        exact (add_le_add_right hgt (ru : EReal)).trans_eq hsum
      have hru_le : ru ≤ -rg := by linarith [EReal.coe_le_coe_iff.mp hle_zero]
      rw [ofX_apply, map_neg, CInfty.neg_apply, ← hrg, ← EReal.coe_neg]
      exact EReal.coe_le_coe_iff.mpr hru_le
    exact exists_ofX_eq_of_le hu_le
  · subst hf
    refine isAddUnit_iff_exists.mpr ⟨ofX ρ (-f), ?_, ?_⟩
    · rw [← ofX_add, add_neg_cancel, ofX_zero]
    · rw [← ofX_add, neg_add_cancel, ofX_zero]

private lemma isAddUnit_of_le_aux {x a : FuncSupCompletion ρ} (hx : IsAddUnit x) (hax : a ≤ x) :
    IsAddUnit a := by
  obtain ⟨h, rfl⟩ := (isAddUnit_iff_mem_range_ofX x).mp hx
  exact (isAddUnit_iff_mem_range_ofX a).mpr (exists_ofX_eq_of_le hax)

private lemma exists_isLUB_nonempty_aux (A : Set (FuncSupCompletion ρ)) (hA : A.Nonempty) :
    ∃ s : FuncSupCompletion ρ,
      s.toContinuousMap = sSup (FuncSupCompletion.toContinuousMap '' A) ∧ IsLUB A s := by
  obtain ⟨w, hw⟩ := hA
  obtain ⟨f, hf⟩ := w.exists_le
  let s : FuncSupCompletion ρ :=
    ⟨sSup (FuncSupCompletion.toContinuousMap '' A),
      ⟨f, hf.trans (le_sSup ⟨w, hw, rfl⟩)⟩⟩
  exact ⟨s, rfl, IsLUB.of_image toContinuousMap_le_toContinuousMap (isLUB_sSup _)⟩

private lemma toContinuousMap_eq_sSup_of_isLUB {A : Set (FuncSupCompletion ρ)} (hA : A.Nonempty)
    {s : FuncSupCompletion ρ} (hs : IsLUB A s) :
    s.toContinuousMap = sSup (FuncSupCompletion.toContinuousMap '' A) := by
  obtain ⟨s₀, hs₀_eq, hs₀_lub⟩ := exists_isLUB_nonempty_aux A hA
  exact (congrArg toContinuousMap (hs.unique hs₀_lub)).trans hs₀_eq

private lemma exists_isGLB_bddBelow_aux (A : Set (FuncSupCompletion ρ)) (hA : BddBelow A) :
    ∃ i : FuncSupCompletion ρ,
      i.toContinuousMap = sInf (FuncSupCompletion.toContinuousMap '' A) ∧ IsGLB A i := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨f, hf⟩ := u.exists_le
  have hu_le : u.toContinuousMap ≤ sInf (FuncSupCompletion.toContinuousMap '' A) := by
    refine le_sInf ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hu hw
  let i : FuncSupCompletion ρ :=
    ⟨sInf (FuncSupCompletion.toContinuousMap '' A), ⟨f, hf.trans hu_le⟩⟩
  exact ⟨i, rfl, IsGLB.of_image toContinuousMap_le_toContinuousMap (isGLB_sInf _)⟩

private lemma add_inf_all (a x b : FuncSupCompletion ρ) :
    a + (x ⊓ b) = (a + x) ⊓ (a + b) := by
  refine eq_of_eqOn_dense (dense_inter3_gt_bot a x b) fun t ⟨⟨ha, hx⟩, hb⟩ ↦ ?_
  have hxb : ⊥ < (x ⊓ b) t := lt_inf_iff.mpr ⟨hx, hb⟩
  rw [add_apply_of_gt_bot ha hxb, inf_apply, inf_apply,
    add_apply_of_gt_bot ha hx, add_apply_of_gt_bot ha hb]
  rcases le_total (x t) (b t) with h | h
  · rw [inf_eq_left.mpr h, inf_eq_left.mpr (add_le_add le_rfl h)]
  · rw [inf_eq_right.mpr h, inf_eq_right.mpr (add_le_add le_rfl h)]

private lemma isLUB_inf_le_of_isLUB_eq {A B : Set (FuncSupCompletion ρ)}
    {s x tA tB : FuncSupCompletion ρ}
    (hB : B.Nonempty) (hsA : IsLUB A s) (hsB : IsLUB B s)
    (htA : IsLUB ((· ⊓ x) '' A) tA) (htB : IsLUB ((· ⊓ x) '' B) tB) :
    tA ≤ tB := by
  refine htA.2 ?_
  rintro _ ⟨u, huA, rfl⟩
  by_contra hnot
  have hex : ∃ t₀ : K, tB t₀ < (u ⊓ x) t₀ := by
    by_contra! hall
    exact hnot hall
  obtain ⟨t₀, ht₀⟩ := hex
  obtain ⟨r, htr, hrux⟩ := EReal.exists_between_coe_real ht₀
  have hopen : IsOpen {p : K | tB p < (r : EReal) ∧ (r : EReal) < (u ⊓ x) p} :=
    (isOpen_Iio.preimage tB.toContinuousMap.continuous).inter
      (isOpen_Ioi.preimage (u ⊓ x).toContinuousMap.continuous)
  obtain ⟨U, ht₀U, hU_sub⟩ := exists_clopen_mem_subset hopen ⟨htr, hrux⟩
  let w₀ : C(K, EReal) := piecewiseClopen U (ContinuousMap.const K (r : EReal)) ⊤
  have hw₀_ub : ∀ v ∈ B, v.toContinuousMap ≤ w₀ := by
    intro v hvB p
    change v p ≤ w₀ p
    by_cases hpU : p ∈ U
    · rw [piecewiseClopen_of_mem U _ _ hpU, ContinuousMap.const_apply]
      obtain ⟨htBp, hruxp⟩ := hU_sub hpU
      have hvxp : v p ⊓ x p < (r : EReal) :=
        (htB.1 ⟨v, hvB, rfl⟩ p).trans_lt htBp
      have hrxp : (r : EReal) < x p := hruxp.trans_le inf_le_right
      by_contra! hrv
      exact hvxp.not_ge (le_inf hrv.le hrxp.le)
    · rw [piecewiseClopen_of_notMem U _ _ hpU]
      exact le_top
  have hs_le_w₀ : s.toContinuousMap ≤ w₀ := by
    rw [toContinuousMap_eq_sSup_of_isLUB hB hsB]
    refine sSup_le ?_
    rintro _ ⟨v, hvB, rfl⟩
    exact hw₀_ub v hvB
  have hs_t₀ : s t₀ ≤ (r : EReal) := by
    simpa [w₀, piecewiseClopen_of_mem U _ _ ht₀U] using hs_le_w₀ t₀
  have hru_t₀ : (r : EReal) < u t₀ := hrux.trans_le inf_le_left
  exact (hru_t₀.trans_le ((hsA.1 huA t₀).trans hs_t₀)).false

/-- For any Dedekind complete vector lattice `X` represented order-densely in `CInfty K` via `ρ`,
the functional cone `FuncSupCompletion ρ` satisfies Donner's sup-completion axioms
(`IsSupCompletion`). -/
noncomputable instance instIsSupCompletion : IsSupCompletion (FuncSupCompletion ρ) where
  isAddUnit_of_le _ _ hx hax := isAddUnit_of_le_aux hx hax
  exists_isLUB_nonempty A hA :=
    let ⟨s, _, hs⟩ := exists_isLUB_nonempty_aux A hA
    ⟨s, hs⟩
  exists_isGLB_bddBelow A hA :=
    let ⟨i, _, hi⟩ := exists_isGLB_bddBelow_aux A hA
    ⟨i, hi⟩
  isLUB_invertible_le u := by
    refine ⟨fun x hx ↦ hx.2, fun v hv ↦ ?_⟩
    by_contra hnot
    have hex : ∃ t₀ : K, v t₀ < u t₀ := by
      by_contra! hall
      exact hnot hall
    obtain ⟨t₀, ht₀⟩ := hex
    have hopen : IsOpen {t : K | v t < u t} :=
      isOpen_lt v.toContinuousMap.continuous u.toContinuousMap.continuous
    obtain ⟨U, ht₀U, hU_sub⟩ := exists_clopen_mem_subset hopen ht₀
    have hcl_pos : 0 < CInfty.clopenIndicator U := by
      refine lt_of_le_of_ne (fun t ↦ ?_) ?_
      · by_cases ht : t ∈ U <;> simp [ht]
      · intro hzero
        have h1 : (0 : CInfty K) t₀ = CInfty.clopenIndicator U t₀ :=
          DFunLike.congr_fun hzero t₀
        simp [ht₀U] at h1
    obtain ⟨g, hg_pos, hg_le⟩ := ρ.exists_pos_le hcl_pos
    have hex_t₁ : ∃ t₁ : K, 0 < ρ g t₁ := by
      by_contra! hall
      exact hg_pos.not_ge hall
    obtain ⟨t₁, ht₁_pos⟩ := hex_t₁
    have ht₁U : t₁ ∈ U := by
      by_contra ht₁_not
      exact ht₁_pos.not_ge
        ((hg_le t₁).trans_eq (CInfty.clopenIndicator_of_notMem U ht₁_not))
    have ht₁_le1 : ρ g t₁ ≤ 1 :=
      (hg_le t₁).trans_eq (CInfty.clopenIndicator_of_mem U ht₁U)
    have ht₁_ne_bot : ρ g t₁ ≠ ⊥ := ((EReal.bot_lt_coe 0).trans ht₁_pos).ne'
    have ht₁_ne_top : ρ g t₁ ≠ ⊤ := (ht₁_le1.trans_lt (EReal.coe_lt_top (1 : ℝ))).ne
    lift ρ g t₁ to ℝ using ⟨ht₁_ne_top, ht₁_ne_bot⟩ with rg hrg
    have hrg_pos : 0 < rg := EReal.coe_pos.mp (hrg ▸ ht₁_pos)
    obtain ⟨r, hvr, hru⟩ := EReal.exists_between_coe_real (hU_sub ht₁U)
    let f : X := (r / rg) • g
    have hf_t₁ : ofX ρ f t₁ = (r : EReal) := by
      rw [ofX_apply, map_smul, CInfty.smul_apply, ← hrg, ← EReal.coe_mul,
        div_mul_cancel₀ r hrg_pos.ne']
    let w : FuncSupCompletion ρ := ofX ρ f ⊓ u
    have hw_unit : IsAddUnit w :=
      isAddUnit_of_le_aux ((isAddUnit_iff_mem_range_ofX _).mpr ⟨f, rfl⟩) inf_le_left
    have hw_le_v : w ≤ v := hv ⟨hw_unit, inf_le_right⟩
    have hw_t₁ : w t₁ = (r : EReal) := by
      change ofX ρ f t₁ ⊓ u t₁ = (r : EReal)
      rw [hf_t₁, inf_eq_left.mpr hru.le]
    exact hvr.not_ge (hw_t₁ ▸ hw_le_v t₁)
  add_inf_of_isAddUnit {a b x} _ := add_inf_all a x b
  isLUB_inf_of_isLUB_eq {A B s x} hA hB hsA hsB _ t htA := by
    obtain ⟨tB, _, htB⟩ := exists_isLUB_nonempty_aux ((· ⊓ x) '' B) (hB.image _)
    have h1 : t ≤ tB := isLUB_inf_le_of_isLUB_eq hB hsA hsB htA htB
    have h2 : tB ≤ t := isLUB_inf_le_of_isLUB_eq hA hsB hsA htB htA
    rwa [le_antisymm h1 h2]

/-- Canonical Riesz isomorphism between a Dedekind complete vector lattice `X` and the invertible
part `InvertiblePart (FuncSupCompletion ρ)` of its functional sup-completion. -/
noncomputable def invertiblePartEquiv (ρ : OrderDenseRieszRep K X) :
    RieszEquiv X (InvertiblePart (FuncSupCompletion ρ)) where
  toFun f := ⟨ofX ρ f, (isAddUnit_iff_mem_range_ofX _).mpr ⟨f, rfl⟩⟩
  invFun x := ((isAddUnit_iff_mem_range_ofX x.val).mp x.isAddUnit).choose
  left_inv f :=
    ofX_injective ρ (((isAddUnit_iff_mem_range_ofX (ofX ρ f)).mp
      ((isAddUnit_iff_mem_range_ofX _).mpr ⟨f, rfl⟩)).choose_spec)
  right_inv x :=
    InvertiblePart.ext (((isAddUnit_iff_mem_range_ofX x.val).mp x.isAddUnit).choose_spec)
  map_add' f g := InvertiblePart.ext (ofX_add ρ f g)
  map_smul' r f := by
    let emb : X → InvertiblePart (FuncSupCompletion ρ) := fun y ↦
      ⟨ofX ρ y, (isAddUnit_iff_mem_range_ofX _).mpr ⟨y, rfl⟩⟩
    change emb (r • f) = r • emb f
    have hsmul_nonneg : ∀ {s : ℝ}, 0 ≤ s → ∀ y : X, emb (s • y) = s • emb y := by
      intro s hs y
      apply InvertiblePart.ext
      rw [InvertiblePart.val_smul_of_nonneg hs]
      change ofX ρ (s • y) = NNReal.mk s hs • ofX ρ y
      exact ofX_smul_nnreal ρ (NNReal.mk s hs) y
    rcases le_total 0 r with hr | hr
    · exact hsmul_nonneg hr f
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      have hneg : ∀ y : X, emb (-y) = -emb y := fun y ↦
        eq_neg_of_add_eq_zero_left <| InvertiblePart.ext <| by
          change ofX ρ (-y) + ofX ρ y = 0
          rw [← ofX_add, neg_add_cancel, ofX_zero]
      calc
        emb (r • f) = emb (-((-r) • f)) := by rw [neg_smul, neg_neg]
        _ = -emb ((-r) • f) := hneg ((-r) • f)
        _ = -((-r) • emb f) := by rw [hsmul_nonneg hnr f]
        _ = r • emb f := by
          rw [← InvertiblePart.neg_smul_eq_neg_smul, neg_neg]
  map_rel_iff' := ofX_le_ofX

@[simp, grind =]
lemma invertiblePartEquiv_apply_val (f : X) :
    (FuncSupCompletion.invertiblePartEquiv ρ f : FuncSupCompletion ρ) =
      FuncSupCompletion.ofX ρ f := rfl

/-- On any nonempty subset `A` of `FuncSupCompletion ρ`, the underlying continuous map of
`IsSupCompletion.supC A` coincides with `sSup (FuncSupCompletion.toContinuousMap '' A)` in
`C(K, EReal)`. -/
theorem toContinuousMap_supC {A : Set (FuncSupCompletion ρ)} (hA : A.Nonempty) :
    (IsSupCompletion.supC A).toContinuousMap =
      sSup (FuncSupCompletion.toContinuousMap '' A) :=
  toContinuousMap_eq_sSup_of_isLUB hA (IsSupCompletion.isLUB_supC hA)

/-- On any bounded-below subset `A` of `FuncSupCompletion ρ`, the underlying continuous map of
`IsSupCompletion.infC A` coincides with `sInf (FuncSupCompletion.toContinuousMap '' A)` in
`C(K, EReal)`. -/
theorem toContinuousMap_infC {A : Set (FuncSupCompletion ρ)} (hA : BddBelow A) :
    (IsSupCompletion.infC A).toContinuousMap =
      sInf (FuncSupCompletion.toContinuousMap '' A) := by
  obtain ⟨i, hi_eq, hi_glb⟩ := exists_isGLB_bddBelow_aux A hA
  exact (congrArg toContinuousMap (IsSupCompletion.infC_eq_of_isGLB hA hi_glb)).trans hi_eq

/-! ### Distributive Law of Addition over Suprema of Subsets of `X` -/

/-- Left addition by `u : FuncSupCompletion ρ` preserves the least upper bound of every nonempty
subset `A` of `X` embedded via `FuncSupCompletion.ofX ρ`. -/
theorem isLUB_add_ofX (u : FuncSupCompletion ρ) {A : Set X} {s : FuncSupCompletion ρ}
    (hA : A.Nonempty) (hs : IsLUB (FuncSupCompletion.ofX ρ '' A) s) :
    IsLUB ((fun f : X ↦ u + FuncSupCompletion.ofX ρ f) '' A) (u + s) := by
  simpa using IsSupCompletion.isLUB_add_riesz (invertiblePartEquiv ρ) u hA (by simpa using hs)

/-- Left addition by `u : FuncSupCompletion ρ` distributes over `IsSupCompletion.supC` on every
subset `A` of `X`. -/
theorem supC_add_ofX (u : FuncSupCompletion ρ) (A : Set X) :
    IsSupCompletion.supC ((fun f : X ↦ u + FuncSupCompletion.ofX ρ f) '' A) =
      u + IsSupCompletion.supC (FuncSupCompletion.ofX ρ '' A) := by
  simpa using IsSupCompletion.supC_add_riesz (invertiblePartEquiv ρ) u A

/-- For any `u : FuncSupCompletion ρ` and nonempty `A : Set X`, the supremum in `C(K, EReal)` of
`(u + ofX ρ f).toContinuousMap` over `f ∈ A` equals the underlying continuous map of
`u + IsSupCompletion.supC (ofX ρ '' A)`. -/
theorem sSup_toContinuousMap_add_ofX (u : FuncSupCompletion ρ) {A : Set X} (hA : A.Nonempty) :
    sSup ((fun f : X ↦ (u + FuncSupCompletion.ofX ρ f).toContinuousMap) '' A) =
      (u + IsSupCompletion.supC (FuncSupCompletion.ofX ρ '' A)).toContinuousMap := by
  have himg : ((fun f : X ↦ (u + FuncSupCompletion.ofX ρ f).toContinuousMap) '' A) =
      FuncSupCompletion.toContinuousMap '' ((fun f : X ↦ u + FuncSupCompletion.ofX ρ f) '' A) := by
    rw [Set.image_image]
  rw [himg, ← toContinuousMap_supC (hA.image _), supC_add_ofX]

end SupCompletion

end FuncSupCompletion

end Papers.arxiv_2306_06248
