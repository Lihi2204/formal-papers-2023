module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Layer1Embed
public import Papers.arxiv_2309_13268.Layer2Prog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Layer 1 Exact Quantum Edge-Walk Search (`layer1Prog`) and Checker `C₁(α)`

This module instantiates Layer 1 (`main.tex:747-869`) of Guanzhong Li and Lvzhou Li,
*Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`) as a concrete
`QProg` quantum query program on the full 9-register workspace `L1FullWork n M r₁ r₂ m`:

* **Setup `l1SetupProg`** (`r₁ * r₂` queries): prepares the uniform superposition over Johnson
  edges `(R₁', R₁)` tensored with `|D(R₁)⟩` and clean ancillas (`s₁ = r₁ r₂`).
* **Edge-walk step `l1WalkStepProg`** (`2 * (r₁ + r₂)` queries): implements `S ∘ Data ∘ (2AA† - I)`
  using `layer1DataUpdate` (Lemma 5) and 0-query fibered diffusion on `L1EdgePos`, intertwined with
  `l1FullWalk n r₁`.
* **Layer-1 phase checker `layer1CheckProg α`** (`4 * (r₁ + r₂) + 4 * q(B̄₁)` queries): implements
  `C₁(α)` (`main.tex:780-787`) via exact uncomputation of `B̄₁(R₁') ∘ Data ∘ B̄₁(R₁)` around a
  diagonal phase gate on `b₁ && b₁'`, marking precisely `|R₁ ∩ Δ| = 1 ∧ |R₁' ∩ Δ| = 1` (class `3`).
* **Exact Layer-1 search `layer1Prog`**: boosts `(W₁^{l1T1Odd r₁} ∘ C₁(π))^{l1T2 n r₁} ∘ S₁` with
  `k₁ = 2` Long iterations (`longAlpha (l1ExactAmp n r₁) 2`, using repaired Lemma 6
  `layer1_success_amplitude_odd_t1`), landing with exact probability `1` on the marked class-3
  superposition on every unique-triangle graph while remaining in the clean edge-data subspace on
  every no-triangle graph.
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 1. Full 9-Register Workspace `L1FullWork` and Boxed Factorizations -/

/-- Complete 9-register workspace `(R₁', R₁, R₂, G₁₂, yIdx, yCol, l3, b₁, b₁')` used by the full
4-layer triangle-sum quantum algorithm (`main.tex:747-869`). -/
@[ext] structure L1FullWork (n M r₁ r₂ m : ℕ) where
  /-- Adjacent Layer-1 subset `R₁'`. -/
  R₁' : SubsetCard n r₁
  /-- Current Layer-1 subset `R₁`. -/
  R₁ : SubsetCard n r₁
  /-- Layer-2 subset `R₂` disjoint from `R₁`. -/
  R₂ : SubsetCard n r₂
  /-- Stored `r₁ × r₂` edge-weight matrix `G_{R₁, R₂}`. -/
  G₁₂ : L1DataMat M r₁ r₂
  /-- Layer-2 vertex index `yIdx` inside `[n] \ (R₁ ∪ R₂)`. -/
  yIdx : Fin (n - r₁ - r₂)
  /-- Temporary Layer-2 edge-weight column `yCol` (`0` outside Layer-2 walk steps). -/
  yCol : Fin r₁ → WeightBits M
  /-- Boxed Layer-3+4 workspace ancilla. -/
  l3 : L3WorkBox n M r₁ r₂ m
  /-- Bit-flip check flag `b₁` for `|R₁ ∩ Δ| = 1`. -/
  b₁ : Bool
  /-- Bit-flip check flag `b₁'` for `|R₁' ∩ Δ| = 1`. -/
  b₁' : Bool
  deriving DecidableEq

/-- Boxed `L1UpdateWork` for Lemma 5 lifting without deep `Prod` nesting. -/
@[ext] structure L1UpdateBox (n M r₁ r₂ : ℕ) where
  /-- Control triple `(R₁', R₁, R₂)`. -/
  ctrl : L1UpdateCtrl n r₁ r₂
  /-- Stored `r₁ × r₂` matrix `G₁₂`. -/
  mat : L1DataMat M r₁ r₂
  deriving DecidableEq

/-- Equivalence between `L1UpdateBox` and `L1UpdateWork`. -/
@[expose] def L1UpdateBox.equivWork (n M r₁ r₂ : ℕ) :
    L1UpdateBox n M r₁ r₂ ≃ L1UpdateWork n M r₁ r₂ where
  toFun b := (b.ctrl, b.mat)
  invFun w := ⟨w.1, w.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance (n M r₁ r₂ : ℕ) : Fintype (L1UpdateBox n M r₁ r₂) :=
  Fintype.ofEquiv _ (L1UpdateBox.equivWork n M r₁ r₂).symm

/-- Passive ancilla registers untouched by `layer1DataUpdate`. -/
@[ext] structure L1UpdateAnc (n M r₁ r₂ m : ℕ) where
  /-- Layer-2 vertex index `yIdx`. -/
  yIdx : Fin (n - r₁ - r₂)
  /-- Layer-2 column `yCol`. -/
  yCol : Fin r₁ → WeightBits M
  /-- Layer-3+4 ancilla `l3`. -/
  l3 : L3WorkBox n M r₁ r₂ m
  /-- Flag `b₁`. -/
  b₁ : Bool
  /-- Flag `b₁'`. -/
  b₁' : Bool
  deriving DecidableEq

/-- Equivalence between `L1UpdateAnc` and nested products (for `Fintype`). -/
def L1UpdateAnc.equivProd (n M r₁ r₂ m : ℕ) :
    L1UpdateAnc n M r₁ r₂ m ≃
      Fin (n - r₁ - r₂) × (Fin r₁ → WeightBits M) × L3WorkBox n M r₁ r₂ m × Bool × Bool where
  toFun a := (a.yIdx, a.yCol, a.l3, a.b₁, a.b₁')
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl

instance (n M r₁ r₂ m : ℕ) : Fintype (L1UpdateAnc n M r₁ r₂ m) :=
  Fintype.ofEquiv _ (L1UpdateAnc.equivProd n M r₁ r₂ m).symm

/-- Factorization `L1FullWork ≃ L1UpdateBox × L1UpdateAnc` for lifting `layer1DataUpdate`. -/
@[expose] def L1FullWork.equivUpdate (n M r₁ r₂ m : ℕ) :
    L1FullWork n M r₁ r₂ m ≃ L1UpdateBox n M r₁ r₂ × L1UpdateAnc n M r₁ r₂ m where
  toFun w := (⟨⟨w.R₁', w.R₁, w.R₂⟩, w.G₁₂⟩, ⟨w.yIdx, w.yCol, w.l3, w.b₁, w.b₁'⟩)
  invFun p := ⟨p.1.ctrl.R₁', p.1.ctrl.R₁, p.1.ctrl.R₂, p.1.mat,
    p.2.yIdx, p.2.yCol, p.2.l3, p.2.b₁, p.2.b₁'⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, ⟨_, _, _, _, _⟩⟩ ↦ rfl

instance (n M r₁ r₂ m : ℕ) : Fintype (L1FullWork n M r₁ r₂ m) :=
  Fintype.ofEquiv _ (L1FullWork.equivUpdate n M r₁ r₂ m).symm

/-- Boxed `L2FiberWork × Bool` for lifting `layer1BarCheckFiber`. -/
@[ext] structure L1BarBox (n M r₁ r₂ m : ℕ) where
  /-- Layer-2 fiber workspace. -/
  l2 : L2FiberWork n M r₁ r₂ m
  /-- Target bit-flip flag. -/
  b : Bool
  deriving DecidableEq

/-- Equivalence between `L1BarBox` and `L2FiberWork × Bool`. -/
@[expose] def L1BarBox.equivProd (n M r₁ r₂ m : ℕ) :
    L1BarBox n M r₁ r₂ m ≃ L2FiberWork n M r₁ r₂ m × Bool where
  toFun x := (x.l2, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance (n M r₁ r₂ m : ℕ) : Fintype (L1BarBox n M r₁ r₂ m) :=
  Fintype.ofEquiv _ (L1BarBox.equivProd n M r₁ r₂ m).symm

/-- Classical control registers `(R₁', R₁, b₁')` for lifting `layer1BarCheckFiber`. -/
@[ext] structure L1BarCtrl (n r₁ : ℕ) where
  /-- Adjacent subset `R₁'`. -/
  R₁' : SubsetCard n r₁
  /-- Active subset `R₁`. -/
  R₁ : SubsetCard n r₁
  /-- Passive check flag `b₁'`. -/
  b₁' : Bool
  deriving DecidableEq

/-- Equivalence between `L1BarCtrl` and nested products (for `Fintype`). -/
def L1BarCtrl.equivProd (n r₁ : ℕ) :
    L1BarCtrl n r₁ ≃ SubsetCard n r₁ × SubsetCard n r₁ × Bool where
  toFun c := (c.R₁', c.R₁, c.b₁')
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

instance (n r₁ : ℕ) : Fintype (L1BarCtrl n r₁) :=
  Fintype.ofEquiv _ (L1BarCtrl.equivProd n r₁).symm

/-- Factorization `L1FullWork ≃ L1BarBox × L1BarCtrl` for lifting `layer1BarCheckFiber`. -/
@[expose] def L1FullWork.equivBar (n M r₁ r₂ m : ℕ) :
    L1FullWork n M r₁ r₂ m ≃ L1BarBox n M r₁ r₂ m × L1BarCtrl n r₁ where
  toFun w := (⟨⟨w.R₂, w.yIdx, w.G₁₂, w.yCol, w.l3⟩, w.b₁⟩, ⟨w.R₁', w.R₁, w.b₁'⟩)
  invFun p := ⟨p.2.R₁', p.2.R₁, p.1.l2.R₂, p.1.l2.G₁₂, p.1.l2.yIdx, p.1.l2.yCol, p.1.l2.l3,
    p.1.b, p.2.b₁'⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨⟨_, _, _, _, _⟩, _⟩, ⟨_, _, _⟩⟩ ↦ rfl

/-- Passive registers untouched by the Layer-1 edge-walk diffusion `2 A A† - I`. -/
@[ext] structure L1EdgeRest (n M r₁ r₂ m : ℕ) where
  /-- Layer-2 subset `R₂`. -/
  R₂ : SubsetCard n r₂
  /-- Stored matrix `G₁₂`. -/
  G₁₂ : L1DataMat M r₁ r₂
  /-- Vertex index `yIdx`. -/
  yIdx : Fin (n - r₁ - r₂)
  /-- Column `yCol`. -/
  yCol : Fin r₁ → WeightBits M
  /-- Layer-3+4 ancilla `l3`. -/
  l3 : L3WorkBox n M r₁ r₂ m
  /-- Flag `b₁`. -/
  b₁ : Bool
  /-- Flag `b₁'`. -/
  b₁' : Bool
  deriving DecidableEq

/-- Equivalence between `L1EdgeRest` and nested products (for `Fintype`). -/
def L1EdgeRest.equivProd (n M r₁ r₂ m : ℕ) :
    L1EdgeRest n M r₁ r₂ m ≃
      SubsetCard n r₂ × L1DataMat M r₁ r₂ × Fin (n - r₁ - r₂) × (Fin r₁ → WeightBits M) ×
        L3WorkBox n M r₁ r₂ m × Bool × Bool where
  toFun r := (r.R₂, r.G₁₂, r.yIdx, r.yCol, r.l3, r.b₁, r.b₁')
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _, _, _, _⟩ ↦ rfl

instance (n M r₁ r₂ m : ℕ) : Fintype (L1EdgeRest n M r₁ r₂ m) :=
  Fintype.ofEquiv _ (L1EdgeRest.equivProd n M r₁ r₂ m).symm

/-- Factorization `L1FullWork ≃ L1EdgePos × L1EdgeRest` for 0-query diffusion on `L1EdgePos`. -/
@[expose, simps] def L1FullWork.equivEdge (n M r₁ r₂ m : ℕ) :
    L1FullWork n M r₁ r₂ m ≃ L1EdgePos n r₁ × L1EdgeRest n M r₁ r₂ m where
  toFun w := (⟨w.R₁', w.R₁⟩, ⟨w.R₂, w.G₁₂, w.yIdx, w.yCol, w.l3, w.b₁, w.b₁'⟩)
  invFun p := ⟨p.1.R₁', p.1.R₁, p.2.R₂, p.2.G₁₂, p.2.yIdx, p.2.yCol, p.2.l3, p.2.b₁, p.2.b₁'⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _, _, _, _⟩⟩ ↦ rfl

/-- Control registers for `l1SetupProg` loading `G₁₂` via `queryTableSeq (r₁ * r₂)`. -/
@[ext] structure L1SetupCtrl (n M r₁ r₂ m : ℕ) where
  /-- Adjacent subset `R₁'`. -/
  R₁' : SubsetCard n r₁
  /-- Current subset `R₁`. -/
  R₁ : SubsetCard n r₁
  /-- Disjoint subset `R₂`. -/
  R₂ : SubsetCard n r₂
  /-- Vertex index `yIdx`. -/
  yIdx : Fin (n - r₁ - r₂)
  /-- Column `yCol`. -/
  yCol : Fin r₁ → WeightBits M
  /-- Layer-3+4 ancilla `l3`. -/
  l3 : L3WorkBox n M r₁ r₂ m
  /-- Flag `b₁`. -/
  b₁ : Bool
  /-- Flag `b₁'`. -/
  b₁' : Bool
  deriving DecidableEq

/-- Equivalence between `L1SetupCtrl` and nested products (for `Fintype`). -/
def L1SetupCtrl.equivProd (n M r₁ r₂ m : ℕ) :
    L1SetupCtrl n M r₁ r₂ m ≃
      L1UpdateCtrl n r₁ r₂ × L1UpdateAnc n M r₁ r₂ m where
  toFun c := (⟨c.R₁', c.R₁, c.R₂⟩, ⟨c.yIdx, c.yCol, c.l3, c.b₁, c.b₁'⟩)
  invFun p := ⟨p.1.R₁', p.1.R₁, p.1.R₂, p.2.yIdx, p.2.yCol, p.2.l3, p.2.b₁, p.2.b₁'⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _, _, _⟩⟩ ↦ rfl

instance (n M r₁ r₂ m : ℕ) : Fintype (L1SetupCtrl n M r₁ r₂ m) :=
  Fintype.ofEquiv _ (L1SetupCtrl.equivProd n M r₁ r₂ m).symm

/-- Factorization `L1FullWork ≃ L1SetupCtrl × L1DataMat` for initial table loading. -/
@[expose, simps] def L1FullWork.equivSetup (n M r₁ r₂ m : ℕ) :
    L1FullWork n M r₁ r₂ m ≃ L1SetupCtrl n M r₁ r₂ m × L1DataMat M r₁ r₂ where
  toFun w := (⟨w.R₁', w.R₁, w.R₂, w.yIdx, w.yCol, w.l3, w.b₁, w.b₁'⟩, w.G₁₂)
  invFun p := ⟨p.1.R₁', p.1.R₁, p.1.R₂, p.2, p.1.yIdx, p.1.yCol, p.1.l3, p.1.b₁, p.1.b₁'⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩ ↦ rfl

/-- Control registers `(R₁', R₁, b₁, b₁')` for lifting `layer2FiberProg` onto `L1FullWork`. -/
@[ext] structure L1L2Ctrl (n r₁ : ℕ) where
  /-- Adjacent subset `R₁'`. -/
  R₁' : SubsetCard n r₁
  /-- Active subset `R₁`. -/
  R₁ : SubsetCard n r₁
  /-- Flag `b₁`. -/
  b₁ : Bool
  /-- Flag `b₁'`. -/
  b₁' : Bool
  deriving DecidableEq

/-- Equivalence between `L1L2Ctrl` and nested products (for `Fintype`). -/
def L1L2Ctrl.equivProd (n r₁ : ℕ) :
    L1L2Ctrl n r₁ ≃ L1EdgePos n r₁ × Bool × Bool where
  toFun c := (⟨c.R₁', c.R₁⟩, c.b₁, c.b₁')
  invFun t := ⟨t.1.R₁', t.1.R₁, t.2.1, t.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl

instance (n r₁ : ℕ) : Fintype (L1L2Ctrl n r₁) :=
  Fintype.ofEquiv _ (L1L2Ctrl.equivProd n r₁).symm

/-- Factorization `L1FullWork ≃ L2FiberWork × L1L2Ctrl` for post-Layer-1 execution of Layer 2. -/
@[expose] def L1FullWork.equivL2Ctrl (n M r₁ r₂ m : ℕ) :
    L1FullWork n M r₁ r₂ m ≃ L2FiberWork n M r₁ r₂ m × L1L2Ctrl n r₁ where
  toFun w := (⟨w.R₂, w.yIdx, w.G₁₂, w.yCol, w.l3⟩, ⟨w.R₁', w.R₁, w.b₁, w.b₁'⟩)
  invFun p := ⟨p.2.R₁', p.2.R₁, p.1.R₂, p.1.G₁₂, p.1.yIdx, p.1.yCol, p.1.l3, p.2.b₁, p.2.b₁'⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl

/-! ### 2. Edge-Data Basis States `l1EdgeStateB` and Isometric Embedding `l1FullEdgeEmbed` -/

/-- Exact count of `r₂`-subsets disjoint from any fixed `r₁`-subset `R₁`: `C(n - r₁, r₂)`. -/
theorem card_disjoint_subsets {n r₁ r₂ : ℕ} (R₁ : SubsetCard n r₁) :
    (Finset.univ.filter fun R₂ : SubsetCard n r₂ ↦ Disjoint R₂.val R₁.val).card =
      (n - r₁).choose r₂ := by
  set comp : Finset (Fin n) := Finset.univ \ R₁.val
  have hcomp : comp.card = n - r₁ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, R₁.prop]
  have hbij : (Finset.univ.filter fun R₂ : SubsetCard n r₂ ↦ Disjoint R₂.val R₁.val).card =
      (comp.powersetCard r₂).card := by
    refine Finset.card_bij (fun R₂ _ ↦ R₂.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro R₂ hR₂
      rw [Finset.mem_powersetCard]; refine ⟨?_, R₂.prop⟩
      intro x hx; rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, Finset.disjoint_left.mp (Finset.mem_filter.mp hR₂).2 hx⟩
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨⟨s, hs.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [Finset.disjoint_left]; intro x hx
      exact (Finset.mem_sdiff.mp (hs.1 hx)).2
  rw [hbij, Finset.card_powersetCard, hcomp]

/-- Clean edge-data state `|R₁', R₁⟩ |D(R₁)⟩ |0_{yIdx}, 0_{yCol}, l3₀, b₁, b₁'⟩` in `L1FullWork`. -/
@[expose] noncomputable def l1EdgeStateB {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (p : L1EdgePos n r₁) (b₁ b₁' : Bool) :
    ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val p.R₁.val
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
    ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
      (⟨p.R₁', p.R₁, R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, b₁, b₁'⟩ :
        L1FullWork n M r₁ r₂ m))

/-- Clean edge-data state with both check bits `false`: `|R₁', R₁⟩ |D(R₁)⟩ |0, 0, l3₀, 0, 0⟩`. -/
@[expose] noncomputable def l1EdgeState {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (p : L1EdgePos n r₁) :
    ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  l1EdgeStateB hn hr₁ hr₂ hN₂ hN₃ G p false false

theorem l1EdgeState_eq_l1EdgeStateB {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (p : L1EdgePos n r₁) :
    l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p = l1EdgeStateB hn hr₁ hr₂ hN₂ hN₃ G p false false := rfl

theorem l1EdgeStateB_eq_smul_sum {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (p : L1EdgePos n r₁) (b₁ b₁' : Bool) :
    let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val p.R₁.val
    l1EdgeStateB hn hr₁ hr₂ hN₂ hN₃ G p b₁ b₁' = ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
      ∑ R₂ ∈ valid, ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M),
        (⟨p.R₁', p.R₁, R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0,
          l3DefaultWorkBox hr₁ hr₂ hN₃, b₁, b₁'⟩ : L1FullWork n M r₁ r₂ m)) := by rfl

theorem l1EdgeState_eq_smul_sum {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (p : L1EdgePos n r₁) :
    let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val p.R₁.val
    l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p = ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
      ∑ R₂ ∈ valid, ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M),
        (⟨p.R₁', p.R₁, R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0,
          l3DefaultWorkBox hr₁ hr₂ hN₃, false, false⟩ : L1FullWork n M r₁ r₂ m)) := by rfl

/-- Orthonormality of `l1EdgeState` across distinct `L1EdgePos` positions. -/
theorem inner_l1EdgeState {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M)
    (p q : L1EdgePos n r₁) :
    ⟪l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p, l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G q⟫_ℂ =
      if p = q then 1 else 0 := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    unfold l1EdgeState l1EdgeStateB
    set valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val p.R₁.val
    have hpos : (0 : ℝ) < (valid.card : ℝ) := by
      rw [card_disjoint_subsets]; exact_mod_cast Nat.choose_pos (by omega : r₂ ≤ n - r₁)
    rw [inner_smul_left, inner_smul_right, sum_inner]
    have hsum : (∑ R₂ ∈ valid,
        ⟪ket (zeroIdx, (0 : WeightBits M),
            (⟨p.R₁', p.R₁, R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
              L1FullWork n M r₁ r₂ m)),
          ∑ R₂' ∈ valid, ket (zeroIdx, (0 : WeightBits M),
            (⟨p.R₁', p.R₁, R₂', dataMatrix G p.R₁ R₂', ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
              L1FullWork n M r₁ r₂ m))⟫_ℂ) = (valid.card : ℂ) := by
      have hterm : ∀ R₂ ∈ valid,
          ⟪ket (zeroIdx, (0 : WeightBits M),
              (⟨p.R₁', p.R₁, R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                L1FullWork n M r₁ r₂ m)),
            ∑ R₂' ∈ valid, ket (zeroIdx, (0 : WeightBits M),
              (⟨p.R₁', p.R₁, R₂', dataMatrix G p.R₁ R₂', ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                L1FullWork n M r₁ r₂ m))⟫_ℂ = 1 := fun R₂ hR₂ ↦ by
        rw [inner_sum, Finset.sum_eq_single R₂]
        · exact inner_ket_self _
        · intro R₂' _ hne
          refine inner_ket_ne fun hEq ↦ hne ?_
          exact (congrArg L1FullWork.R₂ (Prod.mk.inj (Prod.mk.inj hEq).2).2).symm
        · intro h; exact absurd hR₂ h
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos.le, ← Complex.ofReal_natCast,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  · simp only [hpq, ↓reduceIte]
    unfold l1EdgeState l1EdgeStateB
    rw [inner_smul_left, inner_smul_right, sum_inner]
    have hzero : (∑ R₂ ∈ Finset.univ.filter (fun R₂ : SubsetCard n r₂ ↦ Disjoint R₂.val p.R₁.val),
        ⟪ket (zeroIdx, (0 : WeightBits M),
            (⟨p.R₁', p.R₁, R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
              L1FullWork n M r₁ r₂ m)),
          ∑ R₂' ∈ Finset.univ.filter (fun R₂' : SubsetCard n r₂ ↦ Disjoint R₂'.val q.R₁.val),
            ket (zeroIdx, (0 : WeightBits M),
              (⟨q.R₁', q.R₁, R₂', dataMatrix G q.R₁ R₂', ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
                L1FullWork n M r₁ r₂ m))⟫_ℂ) = 0 := by
      refine Finset.sum_eq_zero fun R₂ _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_eq_zero fun R₂' _ ↦ ?_
      refine inner_ket_ne fun hEq ↦ hpq ?_
      have hw := (Prod.mk.inj (Prod.mk.inj hEq).2).2
      exact L1EdgePos.ext (congrArg L1FullWork.R₁' hw) (congrArg L1FullWork.R₁ hw)
    rw [hzero, mul_zero, mul_zero]

/-- Isometric embedding of `EuclideanSpace ℂ (L1EdgePos n r₁)` into the full 9-register workspace
`ValueState ... (L1FullWork n M r₁ r₂ m)` via `|p⟩ ↦ l1EdgeState ... p`. -/
noncomputable def l1FullEdgeEmbed {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) :
    EuclideanSpace ℂ (L1EdgePos n r₁) →ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) where
  toFun φ := ∑ p : L1EdgePos n r₁, φ p • l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]
  norm_map' φ := by
    have hsq : ‖∑ p : L1EdgePos n r₁, φ p • l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p‖ ^ 2 = ‖φ‖ ^ 2 := by
      have hC : ⟪∑ p : L1EdgePos n r₁, φ p • l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p,
          ∑ p : L1EdgePos n r₁, φ p • l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p⟫_ℂ = ⟪φ, φ⟫_ℂ := by
        rw [sum_inner, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single p]
        · rw [inner_smul_left, inner_smul_right, inner_l1EdgeState]; simp [Complex.conj_mul']
        · intro q _ hqp
          rw [inner_smul_left, inner_smul_right, inner_l1EdgeState]; simp [hqp.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hC
      exact_mod_cast hC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit formula for `l1FullEdgeEmbed`. -/
theorem l1FullEdgeEmbed_apply {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M)
    (φ : EuclideanSpace ℂ (L1EdgePos n r₁)) :
    l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G φ =
      ∑ p : L1EdgePos n r₁, φ p • l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p := by
  unfold l1FullEdgeEmbed; rfl

/-- Subspace of valid Johnson-edge states inside `EuclideanSpace ℂ (L1EdgePos n r₁)`. -/
@[expose] noncomputable def l1EdgePosSubspace (n r₁ : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (L1EdgePos n r₁)) :=
  Submodule.span ℂ ((fun p ↦ ket p) '' (l1EdgeFinset n r₁ : Set (L1EdgePos n r₁)))

theorem ket_mem_l1EdgePosSubspace {n r₁ : ℕ} {p : L1EdgePos n r₁} (hp : p ∈ l1EdgeFinset n r₁) :
    ket p ∈ l1EdgePosSubspace n r₁ :=
  Submodule.subset_span ⟨p, hp, rfl⟩

theorem l1EdgePosSubspace_induction {n r₁ : ℕ} {P : EuclideanSpace ℂ (L1EdgePos n r₁) → Prop}
    (hket : ∀ p ∈ l1EdgeFinset n r₁, P (ket p)) (hzero : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : ℂ) a, P a → P (c • a))
    {φ : EuclideanSpace ℂ (L1EdgePos n r₁)} (hφ : φ ∈ l1EdgePosSubspace n r₁) : P φ := by
  unfold l1EdgePosSubspace at hφ
  refine Submodule.span_induction ?_ hzero (fun a b _ _ ha hb ↦ hadd a b ha hb)
    (fun c a _ ha ↦ hsmul c a ha) hφ
  rintro _ ⟨p, hp, rfl⟩; exact hket p hp

theorem mem_l1EdgePosSubspace_iff {n r₁ : ℕ} {ψ : EuclideanSpace ℂ (L1EdgePos n r₁)} :
    ψ ∈ l1EdgePosSubspace n r₁ ↔ ∀ p, p ∉ l1EdgeFinset n r₁ → ψ p = 0 := by
  constructor
  · intro hψ
    refine l1EdgePosSubspace_induction (P := fun φ ↦ ∀ p, p ∉ l1EdgeFinset n r₁ → φ p = 0)
      (fun p₀ hp₀ p hp ↦ ?_) (fun _ _ ↦ rfl)
      (fun a b ha hb p hp ↦ by simp [ha p hp, hb p hp])
      (fun c a ha p hp ↦ by simp [ha p hp]) hψ
    have hne : p ≠ p₀ := fun h ↦ hp (h ▸ hp₀)
    simp [ket_apply, hne]
  · intro h0
    have hsum : ψ = ∑ p ∈ l1EdgeFinset n r₁, ψ p • ket p := by
      ext p; rw [eucl_sum_apply]
      by_cases hp : p ∈ l1EdgeFinset n r₁
      · rw [Finset.sum_eq_single p]
        · simp [ket_apply]
        · intro q _ hqp; simp [ket_apply, hqp.symm]
        · intro h; exact absurd hp h
      · rw [h0 p hp]; symm; refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hne : p ≠ q := fun h ↦ hp (h ▸ hq)
        simp [ket_apply, hne]
    rw [hsum]
    exact Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ (ket_mem_l1EdgePosSubspace hp)

/-- Clean edge-data subspace inside `ValueState ... (L1FullWork n M r₁ r₂ m)` supported on directed
edges of `J(n, r₁)`. -/
@[expose] noncomputable def l1ValidEdgeSubspace {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) :
    Submodule ℂ (ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m)) :=
  (l1EdgePosSubspace n r₁).map (l1FullEdgeEmbed hn hr₁ hr₂ hN₂ hN₃ G).toLinearMap

/-! ### 3. Lifted Data Update, Swap Unitaries, and Layer-1 Phase Checker `C₁(α)` -/

/-- Boxed `layer1DataUpdate` acting on `L1UpdateBox` (`2 * (r₁ + r₂)` queries). -/
noncomputable def layer1DataUpdateBox {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) : QProg (Fin n × Fin n) (WeightBits M) (L1UpdateBox n M r₁ r₂) :=
  (layer1DataUpdate (M := M) hn hr₁ hr₂).reindexWork (L1UpdateBox.equivWork n M r₁ r₂).symm

@[simp] theorem queries_layer1DataUpdateBox {n M r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) : (layer1DataUpdateBox (M := M) hn hr₁ hr₂).queries = 2 * (r₁ + r₂) := by
  simp [layer1DataUpdateBox]

/-- Layer-1 data update lifted to `L1FullWork` (`2 * (r₁ + r₂)` queries), leaving `(yIdx, yCol,
l3, b₁, b₁')` unchanged. -/
noncomputable def l1DataUpdateFull {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  (QProg.controlled (2 * (r₁ + r₂))
    (fun _ : L1UpdateAnc n M r₁ r₂ m ↦ layer1DataUpdateBox (M := M) hn hr₁ hr₂)
    (fun _ ↦ queries_layer1DataUpdateBox hn hr₁ hr₂)).reindexWork
      (L1FullWork.equivUpdate n M r₁ r₂ m).symm

@[simp] theorem queries_l1DataUpdateFull {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) :
    (l1DataUpdateFull (M := M) (m := m) hn hr₁ hr₂).queries = 2 * (r₁ + r₂) := by
  simp [l1DataUpdateFull]

/-- 0-query swap unitary on `L1FullWork` swapping `R₁' ↔ R₁` only. -/
noncomputable def l1SwapRUnitary (n M r₁ r₂ m : ℕ) :
    ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let sw : Equiv.Perm (L1FullWork n M r₁ r₂ m) :=
    { toFun := fun w ↦ ⟨w.R₁, w.R₁', w.R₂, w.G₁₂, w.yIdx, w.yCol, w.l3, w.b₁, w.b₁'⟩
      invFun := fun w ↦ ⟨w.R₁, w.R₁', w.R₂, w.G₁₂, w.yIdx, w.yCol, w.l3, w.b₁, w.b₁'⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl }
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) sw))

/-- 0-query swap unitary on `L1FullWork` swapping BOTH `R₁' ↔ R₁` AND `b₁ ↔ b₁'`. -/
noncomputable def l1SwapRBUnitary (n M r₁ r₂ m : ℕ) :
    ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let sw : Equiv.Perm (L1FullWork n M r₁ r₂ m) :=
    { toFun := fun w ↦ ⟨w.R₁, w.R₁', w.R₂, w.G₁₂, w.yIdx, w.yCol, w.l3, w.b₁', w.b₁⟩
      invFun := fun w ↦ ⟨w.R₁, w.R₁', w.R₂, w.G₁₂, w.yIdx, w.yCol, w.l3, w.b₁', w.b₁⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl }
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) sw))

/-- Boxed `layer1BarCheckFiber` acting on `L1BarBox`. -/
noncomputable def layer1BarCheckBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M)
    (R₁ : SubsetCard n r₁) :
    QProg (Fin n × Fin n) (WeightBits M) (L1BarBox n M r₁ r₂ m) :=
  (layer1BarCheckFiber (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁).reindexWork
    (L1BarBox.equivProd n M r₁ r₂ m).symm

@[simp] theorem queries_layer1BarCheckBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M)
    (R₁ : SubsetCard n r₁) :
    (layer1BarCheckBox (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁).queries =
      2 * (l2IterCount (n - r₁) r₂ *
        (4 * r₁ * vwEedpT r₂ +
          2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))))) +
        (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)) := by
  simp [layer1BarCheckBox]

/-- Layer-1 sub-checker `B̄₁` lifted to `L1FullWork` acting on `R₁` and flipping `b₁`. -/
noncomputable def l1BarCheckR1Prog {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let qB := 2 * (l2IterCount (n - r₁) r₂ *
      (4 * r₁ * vwEedpT r₂ +
        2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))))) +
      (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))
  (QProg.controlled qB
    (fun c : L1BarCtrl n r₁ ↦ layer1BarCheckBox (m := m) hn hr₁ hr₂ hN₂ hN₃ d c.R₁)
    (fun c ↦ by simp [qB])).reindexWork (L1FullWork.equivBar n M r₁ r₂ m).symm

@[simp] theorem queries_l1BarCheckR1Prog {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    (l1BarCheckR1Prog (m := m) hn hr₁ hr₂ hN₂ hN₃ d).queries =
      2 * (l2IterCount (n - r₁) r₂ *
        (4 * r₁ * vwEedpT r₂ +
          2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))))) +
        (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)) := by
  simp [l1BarCheckR1Prog]

/-- Forward check circuit `(SwapRB ∘ B̄₁ ∘ SwapRB) ∘ Data ∘ B̄₁` computing both `b₁ = (|R₁∩Δ| = 1)`
and `b₁' = (|R₁'∩Δ| = 1)` while shifting `|D(R₁)⟩ ↦ |D(R₁')⟩` (`2 * q(B̄₁) + 2 * (r₁ + r₂)`
queries). -/
noncomputable def l1CheckBothBitsProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let B := l1BarCheckR1Prog (m := m) hn hr₁ hr₂ hN₂ hN₃ d
  let Usw := QProg.ofUnitary (l1SwapRBUnitary n M r₁ r₂ m)
  let D := l1DataUpdateFull (M := M) (m := m) hn (by omega) (by omega)
  (Usw.comp (B.comp Usw)).comp (D.comp B)

/-- **Layer-1 Phase Checker `C₁(α)` (`main.tex:780-787`)**: exact uncomputation around the diagonal
phase `e^{iα}` on `b₁ && b₁'`, making `4 * (r₁ + r₂) + 4 * q(B̄₁)` queries (`2 u₁ + 4 c̄₁`). -/
noncomputable def layer1CheckProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (α : ℝ) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  QProg.conjExact (l1CheckBothBitsProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d)
    (QProg.ofUnitary (diagPhaseUnitary (fun w : L1FullWork n M r₁ r₂ m ↦ w.b₁ && w.b₁') α))

@[simp] theorem queries_layer1CheckProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (α : ℝ) :
    (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d α).queries =
      4 * (r₁ + r₂) + 4 * (2 * (l2IterCount (n - r₁) r₂ *
        (4 * r₁ * vwEedpT r₂ +
          2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))))) +
        (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))) := by
  simp only [layer1CheckProg, l1CheckBothBitsProg, QProg.queries_conjExact, QProg.queries_comp,
    QProg.queries_ofUnitary, queries_l1DataUpdateFull, queries_l1BarCheckR1Prog]
  ring

theorem eval_l1DataUpdateFull_edge {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) {p : L1EdgePos n r₁} (hadj : JohnsonAdj p.R₁ p.R₁') (b₁ b₁' : Bool) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let valid' : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂' ↦ Disjoint R₂'.val p.R₁'.val
    let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
    (l1DataUpdateFull (M := M) (m := m) hn (by omega) (by omega)).eval (weightOracleStep M) G.weight
        (l1EdgeStateB hn hr₁ hr₂ hN₂ hN₃ G p b₁ b₁') =
      ((Real.sqrt (valid'.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂' ∈ valid', ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₁', p.R₁, R₂', dataMatrix G p.R₁' R₂', ⟨0, hN₂⟩, 0, l3₀, b₁, b₁'⟩ :
            L1FullWork n M r₁ r₂ m)) := by
  intro zeroIdx valid' l3₀
  set anc : L1UpdateAnc n M r₁ r₂ m := ⟨⟨0, hN₂⟩, 0, l3₀, b₁, b₁'⟩
  let e := (L1FullWork.equivUpdate n M r₁ r₂ m).symm
  let iso : ValueState (Fin n × Fin n) (WeightBits M)
        (L1UpdateBox n M r₁ r₂ × L1UpdateAnc n M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) e))
  let isoB : ValueState (Fin n × Fin n) (WeightBits M) (L1UpdateWork n M r₁ r₂) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1UpdateBox n M r₁ r₂) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (L1UpdateBox.equivWork n M r₁ r₂).symm))
  have hiso_ket : ∀ (R₂ : SubsetCard n r₂) (mat : L1DataMat M r₁ r₂),
      iso (ket (zeroIdx, (0 : WeightBits M), ((⟨⟨p.R₁', p.R₁, R₂⟩, mat⟩ : L1UpdateBox n M r₁ r₂),
          anc))) =
        ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₁', p.R₁, R₂, mat, ⟨0, hN₂⟩, 0, l3₀, b₁, b₁'⟩ : L1FullWork n M r₁ r₂ m)) := by
    intro R₂ mat; ext ⟨i, v, w⟩
    change (ket (zeroIdx, (0 : WeightBits M),
      ((⟨⟨p.R₁', p.R₁, R₂⟩, mat⟩ : L1UpdateBox n M r₁ r₂), anc))).ofLp (i, v, e.symm w) = _
    rcases w with ⟨r1', r1, r2, g, y, yc, l3, b, b'⟩
    simp only [e, L1FullWork.equivUpdate, Equiv.symm_symm, Equiv.coe_fn_mk, ket_apply,
      Prod.mk.injEq, L1UpdateBox.mk.injEq, L1UpdateCtrl.mk.injEq, L1UpdateAnc.mk.injEq,
      L1FullWork.mk.injEq, anc]
    refine if_congr ?_ rfl rfl; tauto
  have hisoB_ket : ∀ (R₂ : SubsetCard n r₂) (mat : L1DataMat M r₁ r₂),
      isoB (ket (zeroIdx, (0 : WeightBits M), (⟨p.R₁', p.R₁, R₂⟩, mat))) =
        ket (zeroIdx, (0 : WeightBits M), (⟨⟨p.R₁', p.R₁, R₂⟩, mat⟩ : L1UpdateBox n M r₁ r₂)) := by
    intro R₂ mat; ext ⟨i, v, w⟩
    change (ket (zeroIdx, (0 : WeightBits M), (⟨p.R₁', p.R₁, R₂⟩, mat))).ofLp
      (i, v, L1UpdateBox.equivWork n M r₁ r₂ w) = _
    rcases w with ⟨c, m'⟩
    simp only [L1UpdateBox.equivWork, Equiv.coe_fn_mk, ket_apply, Prod.mk.injEq,
      L1UpdateBox.mk.injEq]
  set valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val p.R₁.val
  have hL : l1EdgeStateB hn hr₁ hr₂ hN₂ hN₃ G p b₁ b₁' =
      iso (((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
          ((⟨⟨p.R₁', p.R₁, R₂⟩, dataMatrix G p.R₁ R₂⟩ : L1UpdateBox n M r₁ r₂), anc))) := by
    unfold l1EdgeStateB; dsimp only
    rw [map_smul, map_sum]; congr 1; exact Finset.sum_congr rfl fun R₂ _ ↦ (hiso_ket R₂ _).symm
  have hR : ((Real.sqrt (valid'.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂' ∈ valid', ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₁', p.R₁, R₂', dataMatrix G p.R₁' R₂', ⟨0, hN₂⟩, 0, l3₀, b₁, b₁'⟩ :
            L1FullWork n M r₁ r₂ m)) =
      iso (((Real.sqrt (valid'.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂' ∈ valid', ket (zeroIdx, (0 : WeightBits M),
          ((⟨⟨p.R₁', p.R₁, R₂'⟩, dataMatrix G p.R₁' R₂'⟩ : L1UpdateBox n M r₁ r₂), anc))) := by
    rw [map_smul, map_sum]; congr 1; exact Finset.sum_congr rfl fun R₂' _ ↦ (hiso_ket R₂' _).symm
  have hbox_eval : (layer1DataUpdateBox (M := M) hn (by omega) (by omega)).eval
      (weightOracleStep M) G.weight
      (((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
          (⟨⟨p.R₁', p.R₁, R₂⟩, dataMatrix G p.R₁ R₂⟩ : L1UpdateBox n M r₁ r₂))) =
      ((Real.sqrt (valid'.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂' ∈ valid', ket (zeroIdx, (0 : WeightBits M),
          (⟨⟨p.R₁', p.R₁, R₂'⟩, dataMatrix G p.R₁' R₂'⟩ : L1UpdateBox n M r₁ r₂)) := by
    have hin : ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
          (⟨⟨p.R₁', p.R₁, R₂⟩, dataMatrix G p.R₁ R₂⟩ : L1UpdateBox n M r₁ r₂)) =
        isoB (layer1DataState hn G p.R₁' p.R₁) := by
      change _ = isoB.toLinearMap (layer1DataState hn G p.R₁' p.R₁)
      rw [map_layer1DataState]; congr 1
      exact Finset.sum_congr rfl fun R₂ _ ↦ (hisoB_ket R₂ _).symm
    rw [hin, layer1DataUpdateBox, QProg.eval_reindexWork]
    change isoB ((layer1DataUpdate (M := M) hn (by omega) (by omega)).eval (weightOracleStep M)
      G.weight (isoB.symm (isoB _))) = _
    rw [LinearIsometryEquiv.symm_apply_apply,
      (layer1_data_update hn (by omega) (by omega) G hadj).2]
    dsimp only; rw [map_smul, map_sum]; congr 1
    exact Finset.sum_congr rfl fun R₂' _ ↦ hisoB_ket R₂' _
  rw [hL, hR, l1DataUpdateFull, QProg.eval_reindexWork]
  change iso ((QProg.controlled _ _ _).eval (weightOracleStep M) G.weight (iso.symm (iso _))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, QProg.eval_controlled]
  congr 1
  ext ⟨i, v, bx, a⟩
  rw [fiberUnitary_apply]
  by_cases ha : a = anc
  · subst ha
    have hslice : (WithLp.toLp 2 fun q : (Fin n × Fin n) × WeightBits M × L1UpdateBox n M r₁ r₂ ↦
        (((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
          ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
            ((⟨⟨p.R₁', p.R₁, R₂⟩, dataMatrix G p.R₁ R₂⟩ : L1UpdateBox n M r₁ r₂), anc))).ofLp
          (q.1, q.2.1, q.2.2, anc)) =
        ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
          ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
            (⟨⟨p.R₁', p.R₁, R₂⟩, dataMatrix G p.R₁ R₂⟩ : L1UpdateBox n M r₁ r₂)) := by
      ext ⟨i', v', b'⟩
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
        Prod.mk.injEq, and_true]
    rw [hslice, hbox_eval]
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
      Prod.mk.injEq, and_true]
  · have hzero : (WithLp.toLp 2 fun q : (Fin n × Fin n) × WeightBits M × L1UpdateBox n M r₁ r₂ ↦
        (((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
          ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
            ((⟨⟨p.R₁', p.R₁, R₂⟩, dataMatrix G p.R₁ R₂⟩ : L1UpdateBox n M r₁ r₂), anc))).ofLp
          (q.1, q.2.1, q.2.2, a)) = 0 := by
      ext ⟨i', v', b'⟩
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
        Prod.mk.injEq, ha, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, PiLp.zero_apply]
    rw [hzero, map_zero]
    simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      ket_apply, Prod.mk.injEq, ha, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero]

private theorem eval_l1BarCheckR1Prog_edge {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (d : Fin M) (p : L1EdgePos n r₁) (b₁ b₁' b₁_out : Bool)
    (hfib : (layer1BarCheckFiber (m := m) hn hr₁ hr₂ hN₂ hN₃ d p.R₁).eval
        (weightOracleStep M) G.weight
        (tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G p.R₁) b₁) =
      tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G p.R₁) b₁_out) :
    (l1BarCheckR1Prog (m := m) hn hr₁ hr₂ hN₂ hN₃ d).eval (weightOracleStep M) G.weight
        (l1EdgeStateB hn hr₁ hr₂ hN₂ hN₃ G p b₁ b₁') =
      l1EdgeStateB hn hr₁ hr₂ hN₂ hN₃ G p b₁_out b₁' := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  set ctrl : L1BarCtrl n r₁ := ⟨p.R₁', p.R₁, b₁'⟩
  let e := (L1FullWork.equivBar n M r₁ r₂ m).symm
  let iso : ValueState (Fin n × Fin n) (WeightBits M)
        (L1BarBox n M r₁ r₂ m × L1BarCtrl n r₁) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) e))
  let isoB : ValueState (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m × Bool) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L1BarBox n M r₁ r₂ m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (L1BarBox.equivProd n M r₁ r₂ m).symm))
  have hiso_ket : ∀ (R₂ : SubsetCard n r₂) (b : Bool),
      iso (ket (zeroIdx, (0 : WeightBits M),
          ((⟨⟨R₂, ⟨0, hN₂⟩, dataMatrix G p.R₁ R₂, 0, l3₀⟩, b⟩ : L1BarBox n M r₁ r₂ m), ctrl))) =
        ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₁', p.R₁, R₂, dataMatrix G p.R₁ R₂, ⟨0, hN₂⟩, 0, l3₀, b, b₁'⟩ :
            L1FullWork n M r₁ r₂ m)) := by
    intro R₂ b; ext ⟨i, v, w⟩
    change (ket (zeroIdx, (0 : WeightBits M),
      ((⟨⟨R₂, ⟨0, hN₂⟩, dataMatrix G p.R₁ R₂, 0, l3₀⟩, b⟩ : L1BarBox n M r₁ r₂ m), ctrl))).ofLp
      (i, v, e.symm w) = _
    rcases w with ⟨r1', r1, r2, g, y, yc, l3, fb, fb'⟩
    simp only [e, L1FullWork.equivBar, Equiv.symm_symm, Equiv.coe_fn_mk, ket_apply, Prod.mk.injEq,
      L1BarBox.mk.injEq, L2FiberWork.mk.injEq, L1BarCtrl.mk.injEq, L1FullWork.mk.injEq, ctrl]
    refine if_congr ?_ rfl rfl; tauto
  have hisoB_state : ∀ b : Bool,
      isoB (tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G p.R₁) b) =
        let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val p.R₁.val
        ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
          ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
            (⟨⟨R₂, ⟨0, hN₂⟩, dataMatrix G p.R₁ R₂, 0, l3₀⟩, b⟩ : L1BarBox n M r₁ r₂ m)) := by
    intro b; ext ⟨i, v, bx⟩
    change (tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G p.R₁) b).ofLp
      (i, v, L1BarBox.equivProd n M r₁ r₂ m bx) = _
    rcases bx with ⟨l2, fb⟩
    rw [l2FiberInitState_eq_smul_sum]
    simp only [L1BarBox.equivProd, Equiv.coe_fn_mk, tensorBool_apply,
      PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply, Prod.mk.injEq,
      L1BarBox.mk.injEq]
    by_cases hfb : fb = b
    · subst hfb; simp [zeroIdx, l3₀]
    · simp [hfb]
  have hbox_eval : (layer1BarCheckBox (m := m) hn hr₁ hr₂ hN₂ hN₃ d p.R₁).eval
      (weightOracleStep M) G.weight
      (isoB (tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G p.R₁) b₁)) =
      isoB (tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G p.R₁) b₁_out) := by
    rw [layer1BarCheckBox, QProg.eval_reindexWork]
    change isoB ((layer1BarCheckFiber (m := m) hn hr₁ hr₂ hN₂ hN₃ d p.R₁).eval
      (weightOracleStep M) G.weight (isoB.symm (isoB _))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, hfib]
  set valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val p.R₁.val
  have hstate : ∀ b : Bool, l1EdgeStateB hn hr₁ hr₂ hN₂ hN₃ G p b b₁' =
      iso (((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
          ((⟨⟨R₂, ⟨0, hN₂⟩, dataMatrix G p.R₁ R₂, 0, l3₀⟩, b⟩ : L1BarBox n M r₁ r₂ m), ctrl))) :=
    fun b ↦ by
      unfold l1EdgeStateB; dsimp only; rw [map_smul, map_sum]; congr 1
      exact Finset.sum_congr rfl fun R₂ _ ↦ (hiso_ket R₂ b).symm
  rw [hstate b₁, hstate b₁_out, l1BarCheckR1Prog, QProg.eval_reindexWork]
  change iso ((QProg.controlled _ _ _).eval (weightOracleStep M) G.weight (iso.symm (iso _))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, QProg.eval_controlled]
  congr 1
  ext ⟨i, v, bx, c⟩
  rw [fiberUnitary_apply]
  by_cases hc : c = ctrl
  · subst hc
    have hslice : (WithLp.toLp 2 fun q : (Fin n × Fin n) × WeightBits M × L1BarBox n M r₁ r₂ m ↦
        (((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
          ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
            ((⟨⟨R₂, ⟨0, hN₂⟩, dataMatrix G p.R₁ R₂, 0, l3₀⟩, b₁⟩ : L1BarBox n M r₁ r₂ m),
              ctrl))).ofLp (q.1, q.2.1, q.2.2, ctrl)) =
        isoB (tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G p.R₁) b₁) := by
      rw [hisoB_state b₁]; ext ⟨i', v', bx'⟩
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
        Prod.mk.injEq, and_true]
    rw [hslice, hbox_eval, hisoB_state b₁_out]
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
      Prod.mk.injEq, and_true]
  · have hzero : (WithLp.toLp 2 fun q : (Fin n × Fin n) × WeightBits M × L1BarBox n M r₁ r₂ m ↦
        (((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
          ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
            ((⟨⟨R₂, ⟨0, hN₂⟩, dataMatrix G p.R₁ R₂, 0, l3₀⟩, b₁⟩ : L1BarBox n M r₁ r₂ m),
              ctrl))).ofLp (q.1, q.2.1, q.2.2, c)) = 0 := by
      ext ⟨i', v', bx'⟩
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
        Prod.mk.injEq, hc, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, PiLp.zero_apply]
    rw [hzero, map_zero]
    simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      ket_apply, Prod.mk.injEq, hc, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero]

private theorem l1SwapRBUnitary_ket {n M r₁ r₂ m : ℕ} (i : Fin n × Fin n) (v : WeightBits M)
    (w : L1FullWork n M r₁ r₂ m) :
    l1SwapRBUnitary n M r₁ r₂ m (ket (i, v, w)) =
      ket (i, v, ⟨w.R₁, w.R₁', w.R₂, w.G₁₂, w.yIdx, w.yCol, w.l3, w.b₁', w.b₁⟩) := by
  ext ⟨i', v', w'⟩
  change (ket (i, v, w)).ofLp
    (i', v', ⟨w'.R₁, w'.R₁', w'.R₂, w'.G₁₂, w'.yIdx, w'.yCol, w'.l3, w'.b₁', w'.b₁⟩) = _
  rcases w with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  rcases w' with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  simp only [ket_apply, Prod.mk.injEq, L1FullWork.mk.injEq]
  refine if_congr ?_ rfl rfl; tauto

theorem l1SwapRUnitary_ket {n M r₁ r₂ m : ℕ} (i : Fin n × Fin n) (v : WeightBits M)
    (w : L1FullWork n M r₁ r₂ m) :
    l1SwapRUnitary n M r₁ r₂ m (ket (i, v, w)) =
      ket (i, v, ⟨w.R₁, w.R₁', w.R₂, w.G₁₂, w.yIdx, w.yCol, w.l3, w.b₁, w.b₁'⟩) := by
  ext ⟨i', v', w'⟩
  change (ket (i, v, w)).ofLp
    (i', v', ⟨w'.R₁, w'.R₁', w'.R₂, w'.G₁₂, w'.yIdx, w'.yCol, w'.l3, w'.b₁, w'.b₁'⟩) = _
  rcases w with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  rcases w' with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
  simp only [ket_apply, Prod.mk.injEq, L1FullWork.mk.injEq]
  refine if_congr ?_ rfl rfl; tauto

/-- Exact action of `layer1CheckProg α` on a directed Johnson edge `p` in a unique-triangle graph:
eigenvalue `e^{iα}` when `p ∈ l1Class n r₁ Δ 3`, and eigenvalue `1` otherwise. -/
theorem eval_layer1CheckProg_edge_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hscale : 32 * r₂ ≤ n - r₁)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) (huniq : HasAtMostOneTargetTriangle G d)
    {Δ : Finset (Fin n)} (hΔ : IsTargetTriangle G d Δ)
    {p : L1EdgePos n r₁} (hadj : JohnsonAdj p.R₁ p.R₁') (α : ℝ) :
    let hN₂ : 0 < n - r₁ - r₂ := by omega
    let hN₃ : 0 < n - r₁ - r₂ - 1 := by omega
    (layer1CheckProg (m := m) hn (by omega) (by omega) hN₂ hN₃ d α).eval (weightOracleStep M)
        G.weight (l1EdgeState hn (by omega) (by omega) hN₂ hN₃ G p) =
      (if p ∈ l1Class n r₁ Δ 3 then Complex.exp (Complex.I * (α : ℂ)) else 1) •
        l1EdgeState hn (by omega) (by omega) hN₂ hN₃ G p := by
  intro hN₂ hN₃
  have hr₁' : m < r₁ := by omega
  have hr₂' : m < r₂ := by omega
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁' hr₂' hN₃
  set b₁_out : Bool := decide ((p.R₁.val ∩ Δ).card = 1)
  set b₁'_out : Bool := decide ((p.R₁'.val ∩ Δ).card = 1)
  have hfib_R₁ : ∀ (R : SubsetCard n r₁) (b : Bool),
      (layer1BarCheckFiber (m := m) hn hr₁' hr₂' hN₂ hN₃ d R).eval (weightOracleStep M) G.weight
          (tensorBool (l2FiberInitState hn hr₁' hr₂' hN₂ hN₃ G R) b) =
        tensorBool (l2FiberInitState hn hr₁' hr₂' hN₂ hN₃ G R)
          (if (R.val ∩ Δ).card = 1 then !b else b) := fun R b ↦ by
    by_cases hhit : (R.val ∩ Δ).card = 1
    · simp only [hhit, ↓reduceIte]
      exact eval_layer1BarCheckFiber_marked hn hm hr₁ hr₂ hscale hsmall G d huniq hΔ R hhit b
    · simp only [hhit, ↓reduceIte]
      exact eval_layer1BarCheckFiber_unmarked hn hr₁' hr₂' hN₂ hN₃ G d R
        (fun Δ' hΔ' ↦ by rw [huniq Δ' Δ hΔ' hΔ]; exact hhit) b
  have hfwd : (l1CheckBothBitsProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval (weightOracleStep M)
      G.weight (l1EdgeState hn hr₁' hr₂' hN₂ hN₃ G p) =
      let valid' : Finset (SubsetCard n r₂) :=
        Finset.univ.filter fun R₂' ↦ Disjoint R₂'.val p.R₁'.val
      ((Real.sqrt (valid'.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂' ∈ valid', ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₁', p.R₁, R₂', dataMatrix G p.R₁' R₂', ⟨0, hN₂⟩, 0, l3₀, b₁_out, b₁'_out⟩ :
            L1FullWork n M r₁ r₂ m)) := by
    simp only [l1CheckBothBitsProg, QProg.eval_comp, QProg.eval_ofUnitary,
      LinearIsometryEquiv.trans_apply]
    have hstep1 : (l1BarCheckR1Prog (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval (weightOracleStep M)
        G.weight (l1EdgeState hn hr₁' hr₂' hN₂ hN₃ G p) =
        l1EdgeStateB hn hr₁' hr₂' hN₂ hN₃ G p b₁_out false := by
      refine eval_l1BarCheckR1Prog_edge hn hr₁' hr₂' hN₂ hN₃ G d p false false b₁_out ?_
      have h1 := hfib_R₁ p.R₁ false
      convert h1 using 2; by_cases h : (p.R₁.val ∩ Δ).card = 1 <;> simp [b₁_out, h]
    rw [hstep1, eval_l1DataUpdateFull_edge hn hr₁' hr₂' hN₂ hN₃ G hadj b₁_out false]
    rw [map_smul, map_sum]
    have hsw1 : (∑ R₂' ∈ Finset.univ.filter
        (fun R₂' : SubsetCard n r₂ ↦ Disjoint R₂'.val p.R₁'.val),
        l1SwapRBUnitary n M r₁ r₂ m (ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₁', p.R₁, R₂', dataMatrix G p.R₁' R₂', ⟨0, hN₂⟩, 0, l3₀, b₁_out, false⟩ :
            L1FullWork n M r₁ r₂ m)))) =
        ∑ R₂' ∈ Finset.univ.filter (fun R₂' : SubsetCard n r₂ ↦ Disjoint R₂'.val p.R₁'.val),
          ket (zeroIdx, (0 : WeightBits M),
            (⟨p.R₁, p.R₁', R₂', dataMatrix G p.R₁' R₂', ⟨0, hN₂⟩, 0, l3₀, false, b₁_out⟩ :
              L1FullWork n M r₁ r₂ m)) :=
      Finset.sum_congr rfl fun R₂' _ ↦ l1SwapRBUnitary_ket _ _ _
    rw [hsw1]
    change l1SwapRBUnitary n M r₁ r₂ m
      ((l1BarCheckR1Prog (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval (weightOracleStep M) G.weight
        (l1EdgeStateB hn hr₁' hr₂' hN₂ hN₃ G ⟨p.R₁, p.R₁'⟩ false b₁_out)) = _
    have hstep2 : (l1BarCheckR1Prog (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval (weightOracleStep M)
        G.weight (l1EdgeStateB hn hr₁' hr₂' hN₂ hN₃ G ⟨p.R₁, p.R₁'⟩ false b₁_out) =
        l1EdgeStateB hn hr₁' hr₂' hN₂ hN₃ G ⟨p.R₁, p.R₁'⟩ b₁'_out b₁_out := by
      refine eval_l1BarCheckR1Prog_edge hn hr₁' hr₂' hN₂ hN₃ G d ⟨p.R₁, p.R₁'⟩
        false b₁_out b₁'_out ?_
      have h1 := hfib_R₁ p.R₁' false
      convert h1 using 2; by_cases h : (p.R₁'.val ∩ Δ).card = 1 <;> simp [b₁'_out, h]
    rw [hstep2]
    unfold l1EdgeStateB; dsimp only; rw [map_smul, map_sum]; congr 1
    exact Finset.sum_congr rfl fun R₂' _ ↦ l1SwapRBUnitary_ket _ _ _
  have hmem_iff : (b₁_out && b₁'_out) = true ↔ p ∈ l1Class n r₁ Δ 3 := by
    rw [mem_l1Class_iff]
    simp only [Bool.and_eq_true, b₁_out, b₁'_out, decide_eq_true_eq, hadj, true_and]
    rfl
  refine QProg.eval_conjExact_eigen (l1CheckBothBitsProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d)
    (QProg.ofUnitary (diagPhaseUnitary (fun w : L1FullWork n M r₁ r₂ m ↦ w.b₁ && w.b₁') α))
    G.weight (l1EdgeState hn hr₁' hr₂' hN₂ hN₃ G p) _ ?_
  rw [QProg.eval_ofUnitary, hfwd]
  dsimp only
  rw [map_smul, map_sum, smul_comm]; congr 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun R₂' _ ↦ ?_
  rw [diagPhaseUnitary_ket]
  congr 1; exact if_congr hmem_iff rfl rfl

/-- On a no-triangle graph, `layer1CheckProg α` acts as the identity on every directed edge `p`. -/
theorem eval_layer1CheckProg_edge_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (d : Fin M)
    (hno : ∀ Δ : Finset (Fin n), ¬ IsTargetTriangle G d Δ)
    {p : L1EdgePos n r₁} (hadj : JohnsonAdj p.R₁ p.R₁') (α : ℝ) :
    (layer1CheckProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d α).eval (weightOracleStep M) G.weight
        (l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p) =
      l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  have hfib : ∀ R : SubsetCard n r₁,
      (layer1BarCheckFiber (m := m) hn hr₁ hr₂ hN₂ hN₃ d R).eval (weightOracleStep M) G.weight
          (tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R) false) =
        tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R) false := fun R ↦
    eval_layer1BarCheckFiber_unmarked hn hr₁ hr₂ hN₂ hN₃ G d R (fun Δ hΔ ↦ absurd hΔ (hno Δ)) false
  have hfwd : (l1CheckBothBitsProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d).eval (weightOracleStep M)
      G.weight (l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p) =
      let valid' : Finset (SubsetCard n r₂) :=
        Finset.univ.filter fun R₂' ↦ Disjoint R₂'.val p.R₁'.val
      ((Real.sqrt (valid'.card : ℝ) : ℂ)⁻¹) •
        ∑ R₂' ∈ valid', ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₁', p.R₁, R₂', dataMatrix G p.R₁' R₂', ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
            L1FullWork n M r₁ r₂ m)) := by
    simp only [l1CheckBothBitsProg, QProg.eval_comp, QProg.eval_ofUnitary,
      LinearIsometryEquiv.trans_apply, l1EdgeState]
    rw [eval_l1BarCheckR1Prog_edge hn hr₁ hr₂ hN₂ hN₃ G d p false false false (hfib p.R₁),
      eval_l1DataUpdateFull_edge hn hr₁ hr₂ hN₂ hN₃ G hadj false false]
    rw [map_smul, map_sum]
    have hsw1 : (∑ R₂' ∈ Finset.univ.filter
        (fun R₂' : SubsetCard n r₂ ↦ Disjoint R₂'.val p.R₁'.val),
        l1SwapRBUnitary n M r₁ r₂ m (ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₁', p.R₁, R₂', dataMatrix G p.R₁' R₂', ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
            L1FullWork n M r₁ r₂ m)))) =
        ∑ R₂' ∈ Finset.univ.filter (fun R₂' : SubsetCard n r₂ ↦ Disjoint R₂'.val p.R₁'.val),
          ket (zeroIdx, (0 : WeightBits M),
            (⟨p.R₁, p.R₁', R₂', dataMatrix G p.R₁' R₂', ⟨0, hN₂⟩, 0, l3₀, false, false⟩ :
              L1FullWork n M r₁ r₂ m)) :=
      Finset.sum_congr rfl fun R₂' _ ↦ l1SwapRBUnitary_ket _ _ _
    rw [hsw1]
    change l1SwapRBUnitary n M r₁ r₂ m
      ((l1BarCheckR1Prog (m := m) hn hr₁ hr₂ hN₂ hN₃ d).eval (weightOracleStep M) G.weight
        (l1EdgeStateB hn hr₁ hr₂ hN₂ hN₃ G ⟨p.R₁, p.R₁'⟩ false false)) = _
    rw [eval_l1BarCheckR1Prog_edge hn hr₁ hr₂ hN₂ hN₃ G d ⟨p.R₁, p.R₁'⟩ false false false
      (hfib p.R₁')]
    unfold l1EdgeStateB; dsimp only; rw [map_smul, map_sum]; congr 1
    exact Finset.sum_congr rfl fun R₂' _ ↦ l1SwapRBUnitary_ket _ _ _
  have h1 := QProg.eval_conjExact_eigen (l1CheckBothBitsProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d)
    (QProg.ofUnitary (diagPhaseUnitary (fun w : L1FullWork n M r₁ r₂ m ↦ w.b₁ && w.b₁') α))
    G.weight (l1EdgeState hn hr₁ hr₂ hN₂ hN₃ G p) 1 (by
      rw [QProg.eval_ofUnitary, hfwd, one_smul]
      dsimp only; rw [map_smul, map_sum]; congr 1
      refine Finset.sum_congr rfl fun R₂' _ ↦ ?_
      rw [diagPhaseUnitary_ket]; simp)
  rwa [one_smul] at h1

end Papers.arxiv_2309_13268
