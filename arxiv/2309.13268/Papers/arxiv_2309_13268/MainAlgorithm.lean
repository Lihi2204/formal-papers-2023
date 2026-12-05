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

public import Papers.arxiv_2309_13268.Layer1Prog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full 4-Layer Deterministic Quantum Algorithm, Theorem 1 (`thm:main`), and Corollary 1

This module completes the formalization of Guanzhong Li and Lvzhou Li, *Derandomization of
quantum algorithm for triangle finding* (`arXiv:2309.13268`, `main.tex:123-135, 391-548, 747-869`):

* **Section 1**: Boxed control factorizations of `L1FullWork` for Layers 2, 3, and 4, the full
  4-layer quantum query program `triangleSumLargeProg = A₄ ∘ A₃ ∘ A₂ ∘ A₁`, and classical readout
  `triangleSumLargeOut`.
* **Section 2**: Exactness of `triangleSumLargeProg` on every unique-triangle and no-triangle
  weighted graph in the large-`n` parameter regime (`triangleSumLarge_solves`), plus the small-`n`
  brute-force query table algorithm (`triangleSumBrute_solves`).
* **Section 3**: Explicit $O(n^{9/7})$ query-complexity bound (`queries_triangleSumLargeProg_le`)
  with integer seventh-root parameterization `q = ⌊n^{1/7}⌋`, `m = q^3`, `r₁ = q^4`, `r₂ = q^5`.
* **Section 4**: **Theorem 1 (`exists_deterministic_triangle_sum_algorithm`, `thm:main`,
  `main.tex:123-126`)**, **Corollary 1 (`exists_deterministic_triangle_finding_algorithm`,
  `main.tex:128-135`)**, and unconditional non-degenerate public non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 1. Full 4-Layer Composition (`triangleSumLargeProg`) and Readout -/

/-- Classical control registers for lifting `layer3FiberProgBox` onto `L1FullWork`. -/
@[ext] structure L1L3Ctrl (n M r₁ r₂ : ℕ) where
  /-- Adjacent Layer-1 subset `R₁'`. -/
  R₁' : SubsetCard n r₁
  /-- Active Layer-1 subset `R₁`. -/
  R₁ : SubsetCard n r₁
  /-- Layer-2 subset `R₂`. -/
  R₂ : SubsetCard n r₂
  /-- Stored `r₁ × r₂` matrix `G₁₂`. -/
  G₁₂ : L1DataMat M r₁ r₂
  /-- Layer-2 vertex index `yIdx`. -/
  yIdx : Fin (n - r₁ - r₂)
  /-- Layer-2 column `yCol`. -/
  yCol : Fin r₁ → WeightBits M
  /-- Flag `b₁`. -/
  b₁ : Bool
  /-- Flag `b₁'`. -/
  b₁' : Bool
  deriving DecidableEq

/-- Equivalence between `L1L3Ctrl` and nested products (for `Fintype`). -/
def L1L3Ctrl.equivProd (n M r₁ r₂ : ℕ) :
    L1L3Ctrl n M r₁ r₂ ≃
      L1L2Ctrl n r₁ × L2State n M r₁ r₂ where
  toFun c := (⟨c.R₁', c.R₁, c.b₁, c.b₁'⟩, ⟨c.R₂, c.yIdx, c.G₁₂, c.yCol⟩)
  invFun p := ⟨p.1.R₁', p.1.R₁, p.2.R₂, p.2.G₁₂, p.2.yIdx, p.2.yCol, p.1.b₁, p.1.b₁'⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl

instance (n M r₁ r₂ : ℕ) : Fintype (L1L3Ctrl n M r₁ r₂) :=
  Fintype.ofEquiv _ (L1L3Ctrl.equivProd n M r₁ r₂).symm

/-- Factorization `L1FullWork ≃ L3WorkBox × L1L3Ctrl` for post-Layer-2 execution of Layer 3. -/
@[expose] def L1FullWork.equivL3Ctrl (n M r₁ r₂ m : ℕ) :
    L1FullWork n M r₁ r₂ m ≃ L3WorkBox n M r₁ r₂ m × L1L3Ctrl n M r₁ r₂ where
  toFun w := (w.l3, ⟨w.R₁', w.R₁, w.R₂, w.G₁₂, w.yIdx, w.yCol, w.b₁, w.b₁'⟩)
  invFun p := ⟨p.2.R₁', p.2.R₁, p.2.R₂, p.2.G₁₂, p.2.yIdx, p.2.yCol, p.1, p.2.b₁, p.2.b₁'⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _, _, _, _, _, _, _⟩⟩ ↦ rfl

/-- Project `L1L3Ctrl` to a Layer-3 control fiber `L3Ctrl`. -/
@[expose] def l1L3ToCtrl {n M r₁ r₂ : ℕ} (hn : 0 < n) (c : L1L3Ctrl n M r₁ r₂) :
    L3Ctrl n M r₁ r₂ :=
  l2ToL3Ctrl hn c.R₁ ⟨c.R₂, c.yIdx, c.G₁₂, c.yCol⟩

/-- Classical control registers for lifting `layer4FiberProgBox` onto `L1FullWork`. -/
@[ext] structure L1L4Ctrl (n M r₁ r₂ : ℕ) where
  /-- Outer Layer-3 control registers. -/
  outer : L1L3Ctrl n M r₁ r₂
  /-- Candidate third-vertex index `idx` selected by Layer 3. -/
  idx : Fin (n - r₁ - r₂ - 1)
  deriving DecidableEq

/-- Equivalence between `L1L4Ctrl` and `L1L3Ctrl × Fin (n - r₁ - r₂ - 1)` (for `Fintype`). -/
def L1L4Ctrl.equivProd (n M r₁ r₂ : ℕ) :
    L1L4Ctrl n M r₁ r₂ ≃ L1L3Ctrl n M r₁ r₂ × Fin (n - r₁ - r₂ - 1) where
  toFun c := (c.outer, c.idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance (n M r₁ r₂ : ℕ) : Fintype (L1L4Ctrl n M r₁ r₂) :=
  Fintype.ofEquiv _ (L1L4Ctrl.equivProd n M r₁ r₂).symm

/-- Factorization `L1FullWork ≃ L4WorkBox × L1L4Ctrl` for post-Layer-3 execution of Layer 4. -/
@[expose] def L1FullWork.equivL4Ctrl (n M r₁ r₂ m : ℕ) :
    L1FullWork n M r₁ r₂ m ≃ L4WorkBox M r₁ r₂ m × L1L4Ctrl n M r₁ r₂ where
  toFun w := (w.l3.l4, ⟨⟨w.R₁', w.R₁, w.R₂, w.G₁₂, w.yIdx, w.yCol, w.b₁, w.b₁'⟩, w.l3.idx⟩)
  invFun p := ⟨p.2.outer.R₁', p.2.outer.R₁, p.2.outer.R₂, p.2.outer.G₁₂, p.2.outer.yIdx,
    p.2.outer.yCol, ⟨p.1, p.2.idx⟩, p.2.outer.b₁, p.2.outer.b₁'⟩
  left_inv := fun ⟨_, _, _, _, _, _, ⟨_, _⟩, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩⟩ ↦ rfl

/-- Project `L1L4Ctrl` to a Layer-4 control fiber `L4Ctrl`. -/
@[expose] def l1L4ToCtrl {n M r₁ r₂ : ℕ} (hn : 0 < n) (c : L1L4Ctrl n M r₁ r₂) :
    L4Ctrl n M r₁ r₂ :=
  l3ToL4Ctrl hn (l1L3ToCtrl hn c.outer) c.idx

/-- Layer-2 exact search `A₂` lifted onto `L1FullWork`, controlled on `L1L2Ctrl`. -/
noncomputable def l2FullProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let q₂ := l2IterCount (n - r₁) r₂ *
    (4 * r₁ * vwEedpT r₂ +
      2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))))
  (QProg.controlled q₂
    (fun c : L1L2Ctrl n r₁ ↦ layer2FiberProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d c.R₁)
    (fun c ↦ by simp [q₂])).reindexWork (L1FullWork.equivL2Ctrl n M r₁ r₂ m).symm

@[simp] theorem queries_l2FullProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    (l2FullProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d).queries =
      l2IterCount (n - r₁) r₂ *
        (4 * r₁ * vwEedpT r₂ +
          2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)))) := by
  simp [l2FullProg]

/-- Layer-3 exact search `A₃` lifted onto `L1FullWork`, controlled on `L1L3Ctrl`. -/
noncomputable def l3FullProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let q₃ := l3IterCount n r₁ r₂ * (2 * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)))
  (QProg.controlled q₃
    (fun c : L1L3Ctrl n M r₁ r₂ ↦ layer3FiberProgBox (m := m) hn hr₁ hr₂ hN₃ d (l1L3ToCtrl hn c))
    (fun c ↦ by simp [q₃])).reindexWork (L1FullWork.equivL3Ctrl n M r₁ r₂ m).symm

@[simp] theorem queries_l3FullProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    (l3FullProg (m := m) hn hr₁ hr₂ hN₃ d).queries =
      l3IterCount n r₁ r₂ * (2 * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))) := by
  simp [l3FullProg]

/-- Layer-4 exact search `A₄` lifted onto `L1FullWork`, controlled on `L1L4Ctrl`. -/
noncomputable def l4FullProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (d : Fin M) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  let q₄ := 5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)
  (QProg.controlled q₄
    (fun c : L1L4Ctrl n M r₁ r₂ ↦ layer4FiberProgBox hn hr₁ hr₂ d (l1L4ToCtrl hn c))
    (fun c ↦ by simp [q₄])).reindexWork (L1FullWork.equivL4Ctrl n M r₁ r₂ m).symm

@[simp] theorem queries_l4FullProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (d : Fin M) :
    (l4FullProg (m := m) hn hr₁ hr₂ d).queries =
      5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m) := by
  simp [l4FullProg]

/-- **Complete 4-Layer Quantum Query Program (`triangleSumLargeProg`)**:
executes `A₁` (Layer 1) → `A₂` (Layer 2) → `A₃` (Layer 3) → `A₄` (Layer 4) on `L1FullWork`,
finding the unique target triangle with certainty when one exists and certifying its absence
otherwise (`main.tex:391-548, 747-869`). -/
noncomputable def triangleSumLargeProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    QProg (Fin n × Fin n) (WeightBits M) (L1FullWork n M r₁ r₂ m) :=
  (l4FullProg (m := m) hn hr₁ hr₂ d).comp
    ((l3FullProg (m := m) hn hr₁ hr₂ hN₃ d).comp
      ((l2FullProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d).comp
        (layer1Prog (m := m) hn hr₁ hr₂ hN₂ hN₃ d)))

@[simp] theorem queries_triangleSumLargeProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) :
    (triangleSumLargeProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d).queries =
      (layer1Prog (m := m) hn hr₁ hr₂ hN₂ hN₃ d).queries +
      (l2FullProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d).queries +
      (l3FullProg (m := m) hn hr₁ hr₂ hN₃ d).queries +
      (l4FullProg (m := m) hn hr₁ hr₂ d).queries := by
  simp only [triangleSumLargeProg, QProg.queries_comp]

/-- Classical post-measurement readout `triangleSumLargeOut` on `L1FullWork`: tests the Layer-4
weight-sum predicate `l4MarkedPredBox` on the measured registers and, when satisfied, outputs the
corresponding 3-vertex triangle `{R₁[S₁[j₁]], R₂[S₂[j₂]], z}`; otherwise outputs `none`. -/
noncomputable def triangleSumLargeOut {n M r₁ r₂ m : ℕ} (hn : 0 < n) (d : Fin M)
    (p : (Fin n × Fin n) × WeightBits M × L1FullWork n M r₁ r₂ m) : Option (Finset (Fin n)) :=
  let c := l1L4ToCtrl hn (L1FullWork.equivL4Ctrl n M r₁ r₂ m p.2.2).2
  let b := p.2.2.l3.l4
  if h : l4MarkedPredBox (m := m) d c b then
    let j₁ := Classical.choose h
    let j₂ := Classical.choose (Classical.choose_spec h)
    let i₁ := b.pair.s₁.1.1.orderEmbOfFin b.pair.s₁.2.1 j₁
    let i₂ := b.pair.s₂.1.1.orderEmbOfFin b.pair.s₂.2.1 j₂
    some {c.R₁.val.orderEmbOfFin c.R₁.prop i₁, c.R₂.val.orderEmbOfFin c.R₂.prop i₂, c.z}
  else none

/-! ### 2. Fibered Control Lifting and Exactness of `triangleSumLargeProg` -/

/-- Embed a state `v` on workspace `W₁` into workspace `W` (via `e : W ≃ W₁ × G`) at fixed
classical control value `c : G`. -/
private noncomputable def tensorCtrl {ι V W W₁ G : Type*} [DecidableEq G] (e : W ≃ W₁ × G)
    (v : ValueState ι V W₁) (c : G) : ValueState ι V W :=
  WithLp.toLp 2 fun p ↦ if (e p.2.2).2 = c then v.ofLp (p.1, p.2.1, (e p.2.2).1) else 0

private theorem tensorCtrl_apply {ι V W W₁ G : Type*} [DecidableEq G] (e : W ≃ W₁ × G)
    (v : ValueState ι V W₁) (c : G) (p : ι × V × W) :
    (tensorCtrl e v c).ofLp p = if (e p.2.2).2 = c then v.ofLp (p.1, p.2.1, (e p.2.2).1) else 0 :=
  rfl

private theorem tensorCtrl_ket {ι V W W₁ G : Type*}
    [DecidableEq ι] [DecidableEq V] [DecidableEq W] [DecidableEq W₁]
    [DecidableEq G] (e : W ≃ W₁ × G) (i : ι) (v : V) (w₁ : W₁) (c : G) :
    tensorCtrl e (ket (i, v, w₁)) c = ket (i, v, e.symm (w₁, c)) := by
  ext ⟨i', v', w'⟩
  rw [tensorCtrl_apply, ket_apply, ket_apply]
  by_cases hc : (e w').2 = c
  · simp only [hc, ↓reduceIte, Prod.mk.injEq]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨rfl, rfl, h1⟩
      exact ⟨rfl, rfl, e.injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext h1 hc)⟩
    · rintro ⟨rfl, rfl, hw⟩
      rw [hw, Equiv.apply_symm_apply]; exact ⟨rfl, rfl, rfl⟩
  · simp only [hc, ↓reduceIte]
    have hne : (i', v', w') ≠ (i, v, e.symm (w₁, c)) := fun h ↦
      hc (by rw [(Prod.mk.inj (Prod.mk.inj h).2).2, Equiv.apply_symm_apply])
    simp [hne]

private theorem tensorCtrl_smul {ι V W W₁ G : Type*} [DecidableEq G] (e : W ≃ W₁ × G)
    (a : ℂ) (v : ValueState ι V W₁) (c : G) :
    tensorCtrl e (a • v) c = a • tensorCtrl e v c := by
  ext p; simp only [tensorCtrl_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp

private theorem tensorCtrl_add {ι V W W₁ G : Type*} [DecidableEq G] (e : W ≃ W₁ × G)
    (v₁ v₂ : ValueState ι V W₁) (c : G) :
    tensorCtrl e (v₁ + v₂) c = tensorCtrl e v₁ c + tensorCtrl e v₂ c := by
  ext p; simp only [tensorCtrl_apply, PiLp.add_apply]; split_ifs <;> simp

private theorem tensorCtrl_zero {ι V W W₁ G : Type*} [DecidableEq G] (e : W ≃ W₁ × G) (c : G) :
    tensorCtrl (ι := ι) (V := V) e 0 c = 0 := by
  ext p; simp [tensorCtrl_apply]

private theorem tensorCtrl_sum {ι V W W₁ G α : Type*} [DecidableEq G] (e : W ≃ W₁ × G)
    (s : Finset α) (f : α → ValueState ι V W₁) (c : G) :
    tensorCtrl e (∑ x ∈ s, f x) c = ∑ x ∈ s, tensorCtrl e (f x) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorCtrl_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorCtrl_add, ih]

private theorem eval_controlled_reindex_tensorCtrl {ι V W W₁ G α : Type*} [Fintype ι] [Fintype V]
    [Fintype W] [Fintype W₁] [Fintype G] [DecidableEq G]
    (e : W ≃ W₁ × G) (q : ℕ) (P : G → QProg ι V W₁) (hq : ∀ g, (P g).queries = q)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α)
    (v : ValueState ι V W₁) (c : G) :
    ((QProg.controlled q P hq).reindexWork e.symm).eval step x (tensorCtrl e v c) =
      tensorCtrl e ((P c).eval step x v) c := by
  rw [QProg.eval_reindexWork, QProg.eval_controlled]
  ext ⟨i, v₀, w⟩
  change (fiberUnitary (fun g ↦ (P g).eval step x)
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodCongr (.refl ι) (Equiv.prodCongr (.refl V) e.symm))).symm
        (tensorCtrl e v c))).ofLp (i, v₀, e w) = _
  rw [fiberUnitary_apply, tensorCtrl_apply]
  by_cases hc : (e w).2 = c
  · simp only [hc, ↓reduceIte]
    have hslice : (WithLp.toLp 2 fun q : ι × V × W₁ ↦
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (Equiv.prodCongr (.refl ι) (Equiv.prodCongr (.refl V) e.symm))).symm
          (tensorCtrl e v c)).ofLp (q.1, q.2.1, q.2.2, c)) = v := by
      ext ⟨i', v', w₁'⟩
      rw [LinearIsometryEquiv.piLpCongrLeft_symm]
      change (tensorCtrl e v c).ofLp (i', v', e.symm (w₁', c)) = v.ofLp (i', v', w₁')
      rw [tensorCtrl_apply, Equiv.apply_symm_apply]; simp
    rw [hslice]
  · simp only [hc, ↓reduceIte]
    have hzero : (WithLp.toLp 2 fun q : ι × V × W₁ ↦
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (Equiv.prodCongr (.refl ι) (Equiv.prodCongr (.refl V) e.symm))).symm
          (tensorCtrl e v c)).ofLp (q.1, q.2.1, q.2.2, (e w).2)) = 0 := by
      ext ⟨i', v', w₁'⟩
      rw [LinearIsometryEquiv.piLpCongrLeft_symm]
      change (tensorCtrl e v c).ofLp (i', v', e.symm (w₁', (e w).2)) = 0
      rw [tensorCtrl_apply, Equiv.apply_symm_apply]; simp [hc]
    rw [hzero, map_zero]; rfl

/-- Submodule of states whose support is contained in `{p | Q p}`. -/
private def supportSubspace {α : Type*} (Q : α → Prop) :
    Submodule ℂ (EuclideanSpace ℂ α) where
  carrier := {ψ | ∀ p, ψ.ofLp p ≠ 0 → Q p}
  zero_mem' := fun _ h ↦ absurd rfl h
  add_mem' := fun {a b} ha hb p hp ↦ by
    by_contra hQ
    have h1 : a.ofLp p = 0 := by_contra fun h ↦ hQ (ha p h)
    have h2 : b.ofLp p = 0 := by_contra fun h ↦ hQ (hb p h)
    exact hp (by simp [h1, h2])
  smul_mem' := fun c _ ha p hp ↦ ha p (fun h0 ↦ hp (by simp [h0]))

private theorem orth_diagSubspace_support {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (P : W → Prop) {ψ : ValueState ι V W} (hψ : ψ ∈ (diagSubspace P)ᗮ)
    (p : ι × V × W) (hp : ψ.ofLp p ≠ 0) : ¬ P p.2.2 := by
  classical
  intro hP
  have hket : ket p ∈ diagSubspace P := by
    intro q hnq; simp only [ket_apply]
    have hne : q ≠ p := fun h ↦ hnq (h ▸ hP)
    simp [hne]
  have h0 := (Submodule.mem_orthogonal _ _).mp hψ _ hket
  have hinner : ⟪ket p, ψ⟫_ℂ = ψ.ofLp p := by
    rw [← inner_conj_symm, inner_ket_right]; exact star_star _
  exact hp (hinner.symm.trans h0)

/-- On any `L4Ctrl` fiber `c` with `L4FiberValid G c` and `l4MarkedPredBox d c b` with exact data
`b.data = l4DataOf G c b.pair`, `triangleSumLargeOut` extracts the unique target triangle `Δ`. -/
private theorem triangleSumLargeOut_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n)
    (G : WeightedGraph n M) (d : Fin M) (huniq : HasAtMostOneTargetTriangle G d)
    {Δ : Finset (Fin n)} (hΔ : IsTargetTriangle G d Δ)
    (p : (Fin n × Fin n) × WeightBits M × L1FullWork n M r₁ r₂ m)
    (hval : L4FiberValid G (l1L4ToCtrl hn (L1FullWork.equivL4Ctrl n M r₁ r₂ m p.2.2).2))
    (hmark : l4MarkedPredBox (m := m) d
      (l1L4ToCtrl hn (L1FullWork.equivL4Ctrl n M r₁ r₂ m p.2.2).2) p.2.2.l3.l4)
    (hdata : p.2.2.l3.l4.data =
      l4DataOf G (l1L4ToCtrl hn (L1FullWork.equivL4Ctrl n M r₁ r₂ m p.2.2).2) p.2.2.l3.l4.pair) :
    triangleSumLargeOut hn d p = some Δ := by
  unfold triangleSumLargeOut
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hmark)]
  congr 1
  set c := l1L4ToCtrl hn (L1FullWork.equivL4Ctrl n M r₁ r₂ m p.2.2).2
  set b := p.2.2.l3.l4
  set j₁ := Classical.choose hmark
  set j₂ := Classical.choose (Classical.choose_spec hmark)
  have hspec : (decodeWeight M (c.G₁₂ (finProdFinEquiv
      (b.pair.s₁.1.1.orderEmbOfFin b.pair.s₁.2.1 j₁,
       b.pair.s₂.1.1.orderEmbOfFin b.pair.s₂.2.1 j₂))) +
    decodeWeight M (b.data ⟨j₁.1, by omega⟩) +
    decodeWeight M (b.data ⟨m + 1 + j₂.1, by omega⟩)) % M = d.val :=
    Classical.choose_spec (Classical.choose_spec hmark)
  set i₁ := b.pair.s₁.1.1.orderEmbOfFin b.pair.s₁.2.1 j₁
  set i₂ := b.pair.s₂.1.1.orderEmbOfFin b.pair.s₂.2.1 j₂
  set u₁ := c.R₁.val.orderEmbOfFin c.R₁.prop i₁
  set u₂ := c.R₂.val.orderEmbOfFin c.R₂.prop i₂
  have hu₁ : u₁ ∈ c.R₁.val := Finset.orderEmbOfFin_mem c.R₁.val c.R₁.prop i₁
  have hu₂ : u₂ ∈ c.R₂.val := Finset.orderEmbOfFin_mem c.R₂.val c.R₂.prop i₂
  have h12 : u₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hval.1 hu₁ (h ▸ hu₂)
  have h1z : u₁ ≠ c.z := fun h ↦ hval.2.1 (h ▸ hu₁)
  have h2z : u₂ ≠ c.z := fun h ↦ hval.2.2.1 (h ▸ hu₂)
  have hw₁₂ : decodeWeight M (c.G₁₂ (finProdFinEquiv (i₁, i₂))) = (G.weight (u₁, u₂)).val := by
    rw [hval.2.2.2, dataMatrix_finProdFinEquiv, decodeWeight_encodeWeight]
  have hw₁z : decodeWeight M (b.data ⟨j₁.1, by omega⟩) = (G.weight (u₁, c.z)).val := by
    rw [hdata, l4DataOf_left, decodeWeight_encodeWeight]
  have hw₂z : decodeWeight M (b.data ⟨m + 1 + j₂.1, by omega⟩) = (G.weight (u₂, c.z)).val := by
    rw [hdata, l4DataOf_right, decodeWeight_encodeWeight]
  have hsymm : (G.weight (u₁, c.z)).val = (G.weight (c.z, u₁)).val :=
    congrArg Fin.val (G.symm u₁ c.z)
  have hsum : ((G.weight (u₁, u₂)).val + (G.weight (u₂, c.z)).val +
      (G.weight (c.z, u₁)).val) % M = d.val := by
    rw [hw₁₂, hw₁z, hw₂z, hsymm] at hspec
    convert hspec using 2; omega
  have htri : IsTargetTriangle G d {u₁, u₂, c.z} :=
    (isTargetTriangle_triple_iff G d h12 h2z h1z.symm).mpr hsum
  exact huniq _ Δ htri hΔ

/-- **Exactness of the 4-Layer Quantum Algorithm (`triangleSumLarge_solves`)**:
in the large-`n` parameter regime, `triangleSumLargeProg` with initial state `l1InitKet` and
readout `triangleSumLargeOut` deterministically solves the triangle sum promised problem for
`(n, M, d)` with probability `1`. -/
theorem triangleSumLarge_solves {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁_4 : 4 ≤ r₁) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hscale : 32 * r₂ ≤ n - r₁)
    (hsmall4 : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (hsmall1 : 20000 * (1 / (r₁ : ℝ) + (r₁ : ℝ) / (n : ℝ)) ≤ 1 / 2) (d : Fin M) :
    let hN₂ : 0 < n - r₁ - r₂ := by omega
    let hN₃ : 0 < n - r₁ - r₂ - 1 := by omega
    let P := triangleSumLargeProg (m := m) hn (by omega) (by omega) hN₂ hN₃ d
    let φ₀ := l1InitKet (M := M) (m := m) hn (by omega) (by omega) hN₂ hN₃
    TriangleSumSolves d P.queries P.toSeq φ₀ (norm_l1InitKet hn (by omega) (by omega) hN₂ hN₃)
      (triangleSumLargeOut hn d) := by
  intro hN₂ hN₃ P φ₀ G huniq
  have hr₁' : m < r₁ := by omega
  have hr₂' : m < r₂ := by omega
  have hr₁_pos : 0 < r₁ := by omega
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁' hr₂' hN₃
  have hrun_eq : runValue (weightOracleStep M) P.toSeq φ₀ G.weight P.queries =
      P.eval (weightOracleStep M) G.weight φ₀ :=
    (QProg.eval_eq_runValue P (weightOracleStep M) G.weight φ₀).symm
  have hφ₀_norm : ‖φ₀‖ = 1 := norm_l1InitKet hn hr₁' hr₂' hN₂ hN₃
  have hfinal_norm : ‖P.eval (weightOracleStep M) G.weight φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hφ₀_norm]
  have hEdge_eq : ∀ p : L1EdgePos n r₁,
      l1EdgeState hn hr₁' hr₂' hN₂ hN₃ G p =
        tensorCtrl (L1FullWork.equivL2Ctrl n M r₁ r₂ m)
          (l2FiberInitState hn hr₁' hr₂' hN₂ hN₃ G p.R₁) ⟨p.R₁', p.R₁, false, false⟩ := fun p ↦ by
    rw [l1EdgeState_eq_smul_sum, l2FiberInitState_eq_smul_sum]
    rw [tensorCtrl_smul, tensorCtrl_sum]; congr 1
    refine Finset.sum_congr rfl fun R₂ _ ↦ ?_
    rw [tensorCtrl_ket]; rfl
  constructor
  · -- Case 1: Unique target triangle `Δ` exists
    intro Δ hΔ
    set Q_mark : (Fin n × Fin n) × WeightBits M × L1FullWork n M r₁ r₂ m → Prop := fun q ↦
      let c := l1L4ToCtrl hn (L1FullWork.equivL4Ctrl n M r₁ r₂ m q.2.2).2
      L4FiberValid G c ∧ l4MarkedPredBox (m := m) d c q.2.2.l3.l4 ∧
        q.2.2.l3.l4.data = l4DataOf G c q.2.2.l3.l4.pair
    -- Step 1: Layer 1 lands on a ray of `l1FullEdgeEmbed (uniformState (l1Class 3))`.
    have h1 := eval_layer1Prog_marked hn hm hr₁_4 hr₁ hr₂ hscale hsmall4 hsmall1 G d huniq hΔ
    obtain ⟨a₁, ha₁⟩ := Submodule.mem_span_singleton.mp h1.1
    -- For each marked edge `p ∈ l1Class 3`, `A₄ ∘ A₃ ∘ A₂` lands in `supportSubspace Q_mark`.
    have hEdge_post : ∀ p ∈ l1Class n r₁ Δ 3,
        ((l4FullProg (m := m) hn hr₁' hr₂' d).comp
          ((l3FullProg (m := m) hn hr₁' hr₂' hN₃ d).comp
            (l2FullProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d))).eval (weightOracleStep M) G.weight
          (l1EdgeState hn hr₁' hr₂' hN₂ hN₃ G p) ∈ supportSubspace Q_mark := by
      intro p hp
      have hR₁_hit : (p.R₁.val ∩ Δ).card = 1 := (Finset.mem_filter.mp hp).2.1
      simp only [QProg.eval_comp, LinearIsometryEquiv.trans_apply]
      rw [hEdge_eq p, l2FullProg, eval_controlled_reindex_tensorCtrl]
      have h2 := eval_layer2FiberProg_marked hn hm hr₁ hr₂ hscale hsmall4 G d huniq hΔ p.R₁ hR₁_hit
      obtain ⟨a₂, ha₂⟩ := Submodule.mem_span_singleton.mp h2.1
      set K : Finset (Fin (n - r₁)) := Finset.univ.filter fun j ↦ l2CompEmb p.R₁ j ∈ Δ
      have hK_map : K.map (l2CompEmb p.R₁).toEmbedding = Δ \ p.R₁.val := by
        ext v; simp only [Finset.mem_map, K, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hj, l2CompEmb_notMem p.R₁ j⟩
        · rintro ⟨hvΔ, hvR₁⟩
          have hv_comp : v ∈ Finset.univ \ p.R₁.val :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvR₁⟩
          have hcomp : (Finset.univ \ p.R₁.val).card = n - r₁ := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, p.R₁.prop]
          refine ⟨((Finset.univ \ p.R₁.val).orderIsoOfFin hcomp).symm ⟨v, hv_comp⟩, ?_, ?_⟩
          · have heq : l2CompEmb p.R₁ (((Finset.univ \ p.R₁.val).orderIsoOfFin hcomp).symm
                ⟨v, hv_comp⟩) = v := congrArg Subtype.val
                (((Finset.univ \ p.R₁.val).orderIsoOfFin hcomp).apply_symm_apply ⟨v, hv_comp⟩)
            rwa [heq]
          · exact congrArg Subtype.val
              (((Finset.univ \ p.R₁.val).orderIsoOfFin hcomp).apply_symm_apply ⟨v, hv_comp⟩)
      have hK_card : K.card = 2 := by
        have hcard := congrArg Finset.card hK_map
        rw [Finset.card_map, Finset.card_sdiff, hR₁_hit, hΔ.1] at hcard; omega
      rw [← ha₂, tensorCtrl_smul, map_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      -- Expand `vw5BasisVec (n - r₁) r₂ K 2` as a sum over `s ∈ vertexWalkClass (n - r₁) r₂ K 2`.
      have hvw2 : vw5BasisVec (n - r₁) r₂ K 2 =
          ((Real.sqrt ((vertexWalkClass (n - r₁) r₂ K 2).card : ℝ) : ℂ)⁻¹) •
            ∑ s ∈ vertexWalkClass (n - r₁) r₂ K 2, vwKet s := rfl
      rw [hvw2, map_smul, map_sum, tensorCtrl_smul, tensorCtrl_sum, map_smul, map_smul,
        map_sum, map_sum]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs ↦ ?_)
      rw [l2FiberEmbed_vwKet hn hr₁' hr₂' hN₃ G p.R₁ s, tensorCtrl_ket]
      set q := l2PosInj p.R₁ s
      set st : L2State n M r₁ r₂ := ⟨q.R₂, q.yIdx, dataMatrix G p.R₁ q.R₂, 0⟩
      set ctrl₃ : L1L3Ctrl n M r₁ r₂ :=
        ⟨p.R₁', p.R₁, st.R₂, st.G₁₂, st.yIdx, st.yCol, false, false⟩
      set c₃ := l1L3ToCtrl hn ctrl₃
      have hket3 : ket (zeroIdx, (0 : WeightBits M),
          (L1FullWork.equivL2Ctrl n M r₁ r₂ m).symm
            (⟨st.R₂, st.yIdx, st.G₁₂, st.yCol, l3₀⟩, ⟨p.R₁', p.R₁, false, false⟩)) =
          tensorCtrl (L1FullWork.equivL3Ctrl n M r₁ r₂ m)
            (l3InitKetBox hn hr₁' hr₂' hN₃) ctrl₃ := by
        rw [l3InitKetBox_eq_ket, tensorCtrl_ket]; rfl
      rw [hket3, l3FullProg, eval_controlled_reindex_tensorCtrl]
      -- Verify `L3FiberValid G c₃` and unique marked third vertex `idx₀` for `c₃`.
      have hdisj : Disjoint p.R₁.val q.R₂.val := by
        rw [l2PosInj_R₂_val]; exact (l2MapSubset_disjoint p.R₁ ⟨s.1.1, s.2.1⟩).symm
      have hy_eq : l2YVertex hn p.R₁ q = l2CompEmb p.R₁ s.1.2 := l2YVertex_l2PosInj hn p.R₁ s
      have hc3_y : c₃.y = l2CompEmb p.R₁ s.1.2 := by
        dsimp only [c₃, l1L3ToCtrl, ctrl₃]; rw [l2ToL3Ctrl_y]; exact hy_eq
      have hval3 : L3FiberValid G c₃ := by
        refine ⟨hdisj, ?_, ?_, rfl⟩
        · rw [hc3_y]; exact l2CompEmb_notMem p.R₁ s.1.2
        · rw [hc3_y]
          intro hv; change (l2CompEmb p.R₁) s.1.2 ∈ q.R₂.val at hv; rw [l2PosInj_R₂_val] at hv
          obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp hv
          exact s.2.2 ((l2CompEmb p.R₁).injective hEq ▸ hj)
      have hSK : (s.1.1 ∩ K).card = 1 ∧ s.1.2 ∉ K := by
        have hm' := mem_vertexWalkClass.mp hs
        refine ⟨hm'.1, fun hyK ↦ ?_⟩
        have h1' : ({s.1.2} ∩ K).card = 1 := by
          have : ({s.1.2} ∩ K : Finset (Fin (n - r₁))) = {s.1.2} := by ext x; simp [hyK]
          rw [this, Finset.card_singleton]
        have h0' : ({s.1.2} ∩ K).card = 0 := hm'.2
        omega
      obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp hR₁_hit
      obtain ⟨j₂, hj₂⟩ := Finset.card_eq_one.mp hSK.1
      have hu₁_mem : u₁ ∈ p.R₁.val ∧ u₁ ∈ Δ :=
        Finset.mem_inter.mp (hu₁ ▸ Finset.mem_singleton_self _)
      have hj₂_mem : j₂ ∈ s.1.1 ∧ j₂ ∈ K := Finset.mem_inter.mp (hj₂ ▸ Finset.mem_singleton_self _)
      have hK_two : (K.erase j₂).card = 1 := by
        rw [Finset.card_erase_of_mem hj₂_mem.2, hK_card]
      obtain ⟨j₃, hj₃⟩ := Finset.card_eq_one.mp hK_two
      have hj₃_mem : j₃ ∈ K.erase j₂ := hj₃ ▸ Finset.mem_singleton_self _
      have hj₃_ne : j₃ ≠ j₂ := (Finset.mem_erase.mp hj₃_mem).1
      have hj₃_K : j₃ ∈ K := (Finset.mem_erase.mp hj₃_mem).2
      have hj₃_notS : j₃ ∉ s.1.1 := fun h ↦ by
        have : j₃ ∈ s.1.1 ∩ K := Finset.mem_inter.mpr ⟨h, hj₃_K⟩
        rw [hj₂, Finset.mem_singleton] at this; exact hj₃_ne this
      have hj₃_ney : j₃ ≠ s.1.2 := fun h ↦ hSK.2 (h ▸ hj₃_K)
      set u₂ := l2CompEmb p.R₁ j₂
      set u₃ := l2CompEmb p.R₁ j₃
      have hu₂_R₂ : u₂ ∈ q.R₂.val := by
        rw [l2PosInj_R₂_val]; exact Finset.mem_map.mpr ⟨j₂, hj₂_mem.1, rfl⟩
      have hu₂_Δ : u₂ ∈ Δ := (Finset.mem_filter.mp hj₂_mem.2).2
      have hu₃_Δ : u₃ ∈ Δ := (Finset.mem_filter.mp hj₃_K).2
      have hu₃_notR₁ : u₃ ∉ p.R₁.val := l2CompEmb_notMem p.R₁ j₃
      have hu₃_notR₂ : u₃ ∉ q.R₂.val := fun h ↦ by
        rw [l2PosInj_R₂_val] at h
        obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp h
        exact hj₃_notS ((l2CompEmb p.R₁).injective hEq ▸ hj)
      have hu₃_ney : u₃ ≠ c₃.y := by
        rw [hc3_y]
        intro hEq; exact hj₃_ney ((l2CompEmb p.R₁).injective hEq)
      have hΔ_eq : ({u₁, u₂, u₃} : Finset (Fin n)) = Δ := by
        have h12 : u₁ ≠ u₂ := fun h ↦
          l2CompEmb_notMem p.R₁ j₂ (by change u₂ ∈ p.R₁.val; rw [← h]; exact hu₁_mem.1)
        have h13 : u₁ ≠ u₃ := fun h ↦ hu₃_notR₁ (h ▸ hu₁_mem.1)
        have h23 : u₂ ≠ u₃ := fun h ↦ hj₃_ne ((l2CompEmb p.R₁).injective h).symm
        have hsub : ({u₁, u₂, u₃} : Finset (Fin n)) ⊆ Δ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hu₁_mem.2
          · exact hu₂_Δ
          · exact hu₃_Δ
        have hcard3 : ({u₁, u₂, u₃} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hΔ.1, hcard3])
      obtain ⟨idx₀, hidx₀_eq⟩ := l3Vertex_surjective hn hval3 hu₃_notR₁ hu₃_notR₂ hu₃_ney
      set i₁ := subsetIdx p.R₁ u₁ hu₁_mem.1
      set i₂ := subsetIdx q.R₂ u₂ hu₂_R₂
      have hL3uniq : L3FiberUniqueMarked hn G d c₃ idx₀ := by
        refine ⟨⟨i₁, i₂, fun a₁ a₂ ↦ ?_⟩, fun idx hidx a₁ a₂ htri ↦ ?_⟩
        · constructor
          · intro htri
            have hTΔ := huniq _ Δ htri hΔ
            have ha₁_mem : p.R₁.val.orderEmbOfFin p.R₁.prop a₁ ∈ p.R₁.val ∩ Δ :=
              Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem p.R₁.val p.R₁.prop a₁,
                hTΔ ▸ Finset.mem_insert_self _ _⟩
            rw [hu₁, Finset.mem_singleton] at ha₁_mem
            have ha₂_mem : q.R₂.val.orderEmbOfFin q.R₂.prop a₂ ∈ q.R₂.val :=
              Finset.orderEmbOfFin_mem q.R₂.val q.R₂.prop a₂
            have ha₂_Δ : q.R₂.val.orderEmbOfFin q.R₂.prop a₂ ∈ Δ :=
              hTΔ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have ha₂_map : q.R₂.val.orderEmbOfFin q.R₂.prop a₂ ∈
                s.1.1.map (l2CompEmb p.R₁).toEmbedding := l2PosInj_R₂_val p.R₁ s ▸ ha₂_mem
            obtain ⟨j', hj'S, hj'Eq⟩ := Finset.mem_map.mp ha₂_map
            have hj'_in : j' ∈ s.1.1 ∩ K :=
              Finset.mem_inter.mpr ⟨hj'S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'Eq ▸ ha₂_Δ⟩⟩
            rw [hj₂, Finset.mem_singleton] at hj'_in
            have ha₂_eq : q.R₂.val.orderEmbOfFin q.R₂.prop a₂ = u₂ := by
              rw [← hj'Eq, hj'_in]; rfl
            exact ⟨(p.R₁.val.orderEmbOfFin p.R₁.prop).injective
                (ha₁_mem.trans (orderEmb_subsetIdx p.R₁ hu₁_mem.1).symm),
              (q.R₂.val.orderEmbOfFin q.R₂.prop).injective
                (ha₂_eq.trans (orderEmb_subsetIdx q.R₂ hu₂_R₂).symm)⟩
          · rintro ⟨rfl, rfl⟩
            change IsTargetTriangle G d
              {p.R₁.val.orderEmbOfFin p.R₁.prop i₁, q.R₂.val.orderEmbOfFin q.R₂.prop i₂,
                (l3ToL4Ctrl hn c₃ idx₀).z}
            rw [l3ToL4Ctrl_z, orderEmb_subsetIdx p.R₁ hu₁_mem.1, orderEmb_subsetIdx q.R₂ hu₂_R₂,
              hidx₀_eq, hΔ_eq]
            exact hΔ
        · have hTΔ := huniq _ Δ htri hΔ
          have hz_Δ : l3Vertex hn c₃ idx ∈ Δ := by
            rw [← hTΔ, ← l3ToL4Ctrl_z hn c₃ idx]; simp
          have hz_val := l3ToL4Ctrl_valid hn hval3 idx
          have hz_ne_u₁ : l3Vertex hn c₃ idx ≠ u₁ := fun h ↦
            hz_val.1.2.1 (by change l3Vertex hn c₃ idx ∈ p.R₁.val; rw [h]; exact hu₁_mem.1)
          have hz_ne_u₂ : l3Vertex hn c₃ idx ≠ u₂ := fun h ↦
            hz_val.1.2.2.1 (by change l3Vertex hn c₃ idx ∈ q.R₂.val; rw [h]; exact hu₂_R₂)
          rw [← hΔ_eq] at hz_Δ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_Δ
          rcases hz_Δ with h1' | h2' | h3'
          · exact hz_ne_u₁ h1'
          · exact hz_ne_u₂ h2'
          · exact hidx (l3Vertex_injective hn hval3 (h3'.trans hidx₀_eq.symm))
      -- Step 3: Layer 3 lands on `a₃ • ket (0, 0, ⟨l4DefaultWorkBox, idx₀⟩)`.
      have h3 := eval_layer3FiberProgBox_marked hn hm hr₁ hr₂ hN₃ hsmall4 G d hval3 hL3uniq
      obtain ⟨a₃, ha₃⟩ := Submodule.mem_span_singleton.mp h3.1
      rw [← ha₃, tensorCtrl_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [tensorCtrl_ket]
      set ctrl₄ : L1L4Ctrl n M r₁ r₂ := ⟨ctrl₃, idx₀⟩
      have hket4 : ket (zeroIdx, (0 : WeightBits M),
          (L1FullWork.equivL3Ctrl n M r₁ r₂ m).symm
            (⟨l4DefaultWorkBox (M := M) hr₁' hr₂', idx₀⟩, ctrl₃)) =
          tensorCtrl (L1FullWork.equivL4Ctrl n M r₁ r₂ m)
            (ket (zeroIdx, (0 : WeightBits M), l4DefaultWorkBox (M := M) hr₁' hr₂')) ctrl₄ := by
        rw [tensorCtrl_ket]; rfl
      rw [hket4, l4FullProg, eval_controlled_reindex_tensorCtrl]
      -- Step 4: Layer 4 lands inside `supportSubspace Q_mark`.
      have hval4 : L4FiberValid G (l1L4ToCtrl hn ctrl₄) := (l3ToL4Ctrl_valid hn hval3 idx₀).1
      obtain ⟨i₁', i₂', huniq4⟩ := hL3uniq.1
      have h4 := eval_layer4FiberProgBox_marked hn hm hr₁ hr₂ hsmall4 G d hval4 huniq4
      intro ⟨i, v, w⟩ hne
      rw [tensorCtrl_apply] at hne
      by_cases hc : (L1FullWork.equivL4Ctrl n M r₁ r₂ m w).2 = ctrl₄
      · simp only [hc, ↓reduceIte] at hne
        have hmark4 : l4MarkedPredBox (m := m) d (l1L4ToCtrl hn ctrl₄) w.l3.l4 := by
          by_contra hnm
          exact hne (h4.1 (i, v, w.l3.l4) hnm)
        have hdata4 : w.l3.l4.data = l4DataOf G (l1L4ToCtrl hn ctrl₄) w.l3.l4.pair :=
          h4.2.1 (i, v, w.l3.l4) hne
        dsimp only [Q_mark]; rw [hc]; exact ⟨hval4, hmark4, hdata4⟩
      · simp only [hc, ↓reduceIte] at hne; exact absurd rfl hne
    -- Assemble `P.eval ... φ₀ ∈ supportSubspace Q_mark`.
    have hfinal_mem : P.eval (weightOracleStep M) G.weight φ₀ ∈ supportSubspace Q_mark := by
      have hcomp : P.eval (weightOracleStep M) G.weight φ₀ =
          ((l4FullProg (m := m) hn hr₁' hr₂' d).comp
            ((l3FullProg (m := m) hn hr₁' hr₂' hN₃ d).comp
              (l2FullProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d))).eval (weightOracleStep M) G.weight
            ((layer1Prog (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval (weightOracleStep M)
              G.weight φ₀) := by
        simp only [P, triangleSumLargeProg, QProg.eval_comp, LinearIsometryEquiv.trans_apply]
      rw [hcomp, ← ha₁, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [l1FullEdgeEmbed_apply, map_sum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      rw [map_smul]
      by_cases hp : p ∈ l1Class n r₁ Δ 3
      · exact Submodule.smul_mem _ _ (hEdge_post p hp)
      · simp [uniformState_apply, hp]
    -- Apply `measureOut_eq_pure_of_support` to conclude `PMF.pure (some Δ)`.
    have hsupp : ∀ q, (runValue (weightOracleStep M) P.toSeq φ₀ G.weight P.queries).ofLp q ≠ 0 →
        triangleSumLargeOut hn d q = some Δ := fun q hq ↦ by
      rw [hrun_eq] at hq
      have hQ := hfinal_mem q hq
      exact triangleSumLargeOut_marked hn G d huniq hΔ q hQ.1 hQ.2.1 hQ.2.2
    exact measureOut_eq_pure_of_support _ _ (triangleSumLargeOut hn d) (some Δ) hsupp
  · -- Case 2: No target triangle exists in `G`
    intro hno
    set Q_unm : (Fin n × Fin n) × WeightBits M × L1FullWork n M r₁ r₂ m → Prop := fun q ↦
      ¬ l4MarkedPredBox (m := m) d
        (l1L4ToCtrl hn (L1FullWork.equivL4Ctrl n M r₁ r₂ m q.2.2).2) q.2.2.l3.l4
    -- For every edge `p`, `A₄ ∘ A₃ ∘ A₂` on `l1EdgeState p` lands in `supportSubspace Q_unm`.
    have hEdge_unm : ∀ p : L1EdgePos n r₁,
        ((l4FullProg (m := m) hn hr₁' hr₂' d).comp
          ((l3FullProg (m := m) hn hr₁' hr₂' hN₃ d).comp
            (l2FullProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d))).eval (weightOracleStep M) G.weight
          (l1EdgeState hn hr₁' hr₂' hN₂ hN₃ G p) ∈ supportSubspace Q_unm := by
      intro p
      simp only [QProg.eval_comp, LinearIsometryEquiv.trans_apply]
      rw [hEdge_eq p, l2FullProg, eval_controlled_reindex_tensorCtrl]
      have h2 := eval_layer2FiberProg_unmarked hn hr₁' hr₂' hN₂ hN₃ G d p.R₁
        (fun Δ hΔ ↦ absurd hΔ (hno Δ))
      obtain ⟨φ₂, hφ₂⟩ := h2.1
      rw [← hφ₂, LinearIsometry.coe_toLinearMap, l2FiberEmbed_apply, tensorCtrl_sum,
        map_sum, map_sum]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [tensorCtrl_smul, map_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [tensorCtrl_ket]
      set q := l2PosInj p.R₁ s
      set st : L2State n M r₁ r₂ := ⟨q.R₂, q.yIdx, dataMatrix G p.R₁ q.R₂, 0⟩
      set ctrl₃ : L1L3Ctrl n M r₁ r₂ :=
        ⟨p.R₁', p.R₁, st.R₂, st.G₁₂, st.yIdx, st.yCol, false, false⟩
      set c₃ := l1L3ToCtrl hn ctrl₃
      have hket3 : ket (zeroIdx, (0 : WeightBits M),
          (L1FullWork.equivL2Ctrl n M r₁ r₂ m).symm
            (⟨st.R₂, st.yIdx, st.G₁₂, st.yCol, l3₀⟩, ⟨p.R₁', p.R₁, false, false⟩)) =
          tensorCtrl (L1FullWork.equivL3Ctrl n M r₁ r₂ m)
            (l3InitKetBox hn hr₁' hr₂' hN₃) ctrl₃ := by
        rw [l3InitKetBox_eq_ket, tensorCtrl_ket]; rfl
      rw [hket3, l3FullProg, eval_controlled_reindex_tensorCtrl]
      have hdisj : Disjoint p.R₁.val q.R₂.val := by
        rw [l2PosInj_R₂_val]; exact (l2MapSubset_disjoint p.R₁ ⟨s.1.1, s.2.1⟩).symm
      have hy_eq : l2YVertex hn p.R₁ q = l2CompEmb p.R₁ s.1.2 := l2YVertex_l2PosInj hn p.R₁ s
      have hc3_y : c₃.y = l2CompEmb p.R₁ s.1.2 := by
        dsimp only [c₃, l1L3ToCtrl, ctrl₃]; rw [l2ToL3Ctrl_y]; exact hy_eq
      have hval3 : L3FiberValid G c₃ := by
        refine ⟨hdisj, ?_, ?_, rfl⟩
        · rw [hc3_y]; exact l2CompEmb_notMem p.R₁ s.1.2
        · rw [hc3_y]
          intro hv; change (l2CompEmb p.R₁) s.1.2 ∈ q.R₂.val at hv; rw [l2PosInj_R₂_val] at hv
          obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp hv
          exact s.2.2 ((l2CompEmb p.R₁).injective hEq ▸ hj)
      have hunm3 : L3FiberUnmarked hn G d c₃ := fun idx a₁ a₂ htri ↦ hno _ htri
      have h3 := eval_layer3FiberProgBox_unmarked hn hr₁' hr₂' hN₃ G d hval3 hunm3
      refine l3CleanSubspaceBox_induction hn hr₁' hr₂'
        (p := fun φ ↦
          (l4FullProg (m := m) hn hr₁' hr₂' d).eval (weightOracleStep M) G.weight
            (tensorCtrl (L1FullWork.equivL3Ctrl n M r₁ r₂ m) φ ctrl₃) ∈ supportSubspace Q_unm)
        (fun idx ↦ ?_)
        (by rw [tensorCtrl_zero, map_zero]; exact Submodule.zero_mem _)
        (fun x y hx hy ↦ by rw [tensorCtrl_add, map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x hx ↦ by rw [tensorCtrl_smul, map_smul]; exact Submodule.smul_mem _ c hx) h3
      rw [tensorCtrl_ket]
      set ctrl₄ : L1L4Ctrl n M r₁ r₂ := ⟨ctrl₃, idx⟩
      have hket4 : ket (zeroIdx, (0 : WeightBits M),
          (L1FullWork.equivL3Ctrl n M r₁ r₂ m).symm
            (⟨l4DefaultWorkBox (M := M) hr₁' hr₂', idx⟩, ctrl₃)) =
          tensorCtrl (L1FullWork.equivL4Ctrl n M r₁ r₂ m)
            (ket (zeroIdx, (0 : WeightBits M), l4DefaultWorkBox (M := M) hr₁' hr₂')) ctrl₄ := by
        rw [tensorCtrl_ket]; rfl
      rw [hket4, l4FullProg, eval_controlled_reindex_tensorCtrl]
      have hval4 : L4FiberValid G (l1L4ToCtrl hn ctrl₄) := (l3ToL4Ctrl_valid hn hval3 idx).1
      have hunm4 : L4FiberUnmarked G d (l1L4ToCtrl hn ctrl₄) := fun a₁ a₂ htri ↦ hno _ htri
      have h4 := eval_layer4FiberProgBox_unmarked hn hr₁' hr₂' G d hval4 hunm4
      intro ⟨i, v, w⟩ hne
      rw [tensorCtrl_apply] at hne
      by_cases hc : (L1FullWork.equivL4Ctrl n M r₁ r₂ m w).2 = ctrl₄
      · simp only [hc, ↓reduceIte] at hne
        dsimp only [Q_unm]; rw [hc]
        exact orth_diagSubspace_support (l4MarkedPredBox (m := m) d (l1L4ToCtrl hn ctrl₄))
          h4.1 (i, v, w.l3.l4) hne
      · simp only [hc, ↓reduceIte] at hne; exact absurd rfl hne
    -- Assemble `P.eval ... φ₀ ∈ supportSubspace Q_unm`.
    have h1 := eval_layer1Prog_unmarked hn hr₁' hr₂' hN₂ hN₃ hr₁_pos G d hno
    have hfinal_mem : P.eval (weightOracleStep M) G.weight φ₀ ∈ supportSubspace Q_unm := by
      have hcomp : P.eval (weightOracleStep M) G.weight φ₀ =
          ((l4FullProg (m := m) hn hr₁' hr₂' d).comp
            ((l3FullProg (m := m) hn hr₁' hr₂' hN₃ d).comp
              (l2FullProg (m := m) hn hr₁' hr₂' hN₂ hN₃ d))).eval (weightOracleStep M) G.weight
            ((layer1Prog (m := m) hn hr₁' hr₂' hN₂ hN₃ d).eval (weightOracleStep M)
              G.weight φ₀) := by
        simp only [P, triangleSumLargeProg, QProg.eval_comp, LinearIsometryEquiv.trans_apply]
      rw [hcomp]
      obtain ⟨φ₁, _, hφ₁⟩ := h1.1
      rw [← hφ₁, LinearIsometry.coe_toLinearMap, l1FullEdgeEmbed_apply, map_sum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      rw [map_smul]; exact Submodule.smul_mem _ _ (hEdge_unm p)
    have hsupp : ∀ q, (runValue (weightOracleStep M) P.toSeq φ₀ G.weight P.queries).ofLp q ≠ 0 →
        triangleSumLargeOut hn d q = none := fun q hq ↦ by
      rw [hrun_eq] at hq
      have hQ := hfinal_mem q hq
      unfold triangleSumLargeOut; dsimp only
      exact dite_eq_right_of_eq_false (eq_false hQ)
    exact measureOut_eq_pure_of_support _ _ (triangleSumLargeOut hn d) none hsupp

/-! ### 3. Small-`n` Brute-Force Algorithm and Explicit $O(n^{9/7})$ Query Bound -/

/-- Exact `n²`-query brute-force program for small `n` loading the entire edge-weight matrix. -/
private noncomputable def bruteProg (n M : ℕ) :
    QProg (Fin n × Fin n) (WeightBits M) (Unit × (Fin (n * n) → WeightBits M)) :=
  queryTableSeq (M := M) (n * n) (fun q _ ↦ q) (fun q _ ↦ finProdFinEquiv.symm q)

/-- Classical readout for `bruteProg` checking all 3-vertex subsets against the loaded table. -/
private noncomputable def bruteOut {n M : ℕ} (d : Fin M)
    (p : (Fin n × Fin n) × WeightBits M × (Unit × (Fin (n * n) → WeightBits M))) :
    Option (Finset (Fin n)) :=
  let tbl := p.2.2.2
  if h : ∃ T : Finset (Fin n), T.card = 3 ∧ ∃ a b c : Fin n, T = {a, b, c} ∧
      ((decodeWeight M (tbl (finProdFinEquiv (a, b))) +
        decodeWeight M (tbl (finProdFinEquiv (b, c))) +
        decodeWeight M (tbl (finProdFinEquiv (c, a)))) % M = d.val) then
    some (Classical.choose h)
  else none

/-- For every `0 < n`, `bruteProg n M` deterministically solves the triangle sum promised problem
in `n²` queries. -/
private theorem bruteProg_solves {n M : ℕ} (hn : 0 < n) (d : Fin M) :
    let P := bruteProg n M
    let φ₀ : ValueState (Fin n × Fin n) (WeightBits M) (Unit × (Fin (n * n) → WeightBits M)) :=
      ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), ((), 0))
    TriangleSumSolves d P.queries P.toSeq φ₀ (norm_ket _) (bruteOut d) := by
  intro P φ₀ G huniq
  have hrun : runValue (weightOracleStep M) P.toSeq φ₀ G.weight P.queries =
      ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M),
        ((), fun q ↦ encodeWeight M (G.weight (finProdFinEquiv.symm q)))) := by
    rw [← QProg.eval_eq_runValue]
    dsimp only [P, bruteProg, φ₀]
    rw [eval_queryTableSeq_ket_zero hn]
    congr 1; refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext q; dsimp only
    rw [tableSeqUpdate_apply_of_injective G.weight () (n * n)
      (fun k _ ↦ k) (fun k _ ↦ finProdFinEquiv.symm k) Function.injective_id]
    have hex : ∃ k : Fin (n * n), k = q := ⟨q, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), hex.choose_spec]; simp
  set tblG : Fin (n * n) → WeightBits M :=
    fun q ↦ encodeWeight M (G.weight (finProdFinEquiv.symm q))
  have hpred_iff : ∀ T : Finset (Fin n),
      (T.card = 3 ∧ ∃ a b c : Fin n, T = {a, b, c} ∧
        ((decodeWeight M (tblG (finProdFinEquiv (a, b))) +
          decodeWeight M (tblG (finProdFinEquiv (b, c))) +
          decodeWeight M (tblG (finProdFinEquiv (c, a)))) % M = d.val)) ↔
        IsTargetTriangle G d T := fun T ↦ by
    rw [isTargetTriangle_iff]
    simp only [tblG, Equiv.symm_apply_apply, decodeWeight_encodeWeight]
  constructor
  · intro Δ hΔ
    refine measureOut_eq_pure_of_support _ _ (bruteOut d) (some Δ) fun q hq ↦ ?_
    rw [hrun, ket_apply] at hq
    have hq_eq : q = ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), ((), tblG)) := by
      by_contra hne; exact hq (by simp [hne])
    rw [hq_eq]; unfold bruteOut; dsimp only
    have hex : ∃ T : Finset (Fin n), T.card = 3 ∧ ∃ a b c : Fin n, T = {a, b, c} ∧
        ((decodeWeight M (tblG (finProdFinEquiv (a, b))) +
          decodeWeight M (tblG (finProdFinEquiv (b, c))) +
          decodeWeight M (tblG (finProdFinEquiv (c, a)))) % M = d.val) :=
      ⟨Δ, (hpred_iff Δ).mpr hΔ⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg some (huniq _ Δ ((hpred_iff _).mp (Classical.choose_spec hex)) hΔ)
  · intro hno
    refine measureOut_eq_pure_of_support _ _ (bruteOut d) none fun q hq ↦ ?_
    rw [hrun, ket_apply] at hq
    have hq_eq : q = ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), ((), tblG)) := by
      by_contra hne; exact hq (by simp [hne])
    rw [hq_eq]; unfold bruteOut; dsimp only
    have hnex : ¬ ∃ T : Finset (Fin n), T.card = 3 ∧ ∃ a b c : Fin n, T = {a, b, c} ∧
        ((decodeWeight M (tblG (finProdFinEquiv (a, b))) +
          decodeWeight M (tblG (finProdFinEquiv (b, c))) +
          decodeWeight M (tblG (finProdFinEquiv (c, a)))) % M = d.val) := by
      rintro ⟨T, hT⟩; exact hno T ((hpred_iff T).mp hT)
    exact dite_eq_right_of_eq_false (eq_false hnex)

/-- Large-`n` threshold `N₀ = 100000 ^ 7` above which the 4-layer quantum walk regime holds. -/
private def largeThreshold : ℕ := 100000 ^ 7

/-- **Explicit $O(n^{9/7})$ Query Bound for `triangleSumLargeProg`**:
for `n ≥ 100000 ^ 7`, setting `q = ⌊n^{1/7}⌋`, `m = q^3`, `r₁ = q^4`, `r₂ = q^5` satisfies all
parameter conditions of `triangleSumLarge_solves` and uses at most `15000000 * n^{9/7}` queries. -/
private theorem large_regime_params_and_queries {n M : ℕ} (hn_big : largeThreshold ≤ n)
    (d : Fin M) :
    let q : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 7))
    let m : ℕ := q ^ 3
    let r₁ : ℕ := q ^ 4
    let r₂ : ℕ := q ^ 5
    ∃ (hn : 0 < n) (hm : 1 ≤ m) (_hr₁_4 : 4 ≤ r₁) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂)
      (hscale : 32 * r₂ ≤ n - r₁)
      (_hsmall4 : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
      (_hsmall1 : 20000 * (1 / (r₁ : ℝ) + (r₁ : ℝ) / (n : ℝ)) ≤ 1 / 2),
      ((triangleSumLargeProg (m := m) hn (by omega) (by omega)
          (by omega : 0 < n - r₁ - r₂) (by omega : 0 < n - r₁ - r₂ - 1) d).queries : ℝ) ≤
        15000000 * (n : ℝ) ^ ((9 : ℝ) / 7) := by
  intro q m r₁ r₂
  have hn : 0 < n := lt_of_lt_of_le (by norm_num [largeThreshold]) hn_big
  have hnR_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_ge : 100000 ≤ q := by
    refine Nat.le_floor ?_
    push_cast
    have hpow : (100000 : ℝ) ^ (7 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    have h1 : (100000 : ℝ) = ((100000 : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hqR_ge : (100000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR_ge]
  have hq_le_rpow : (q : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 7) := Nat.floor_le (Real.rpow_nonneg hnR_nn _)
  have hrpow_lt_q1 : (n : ℝ) ^ ((1 : ℝ) / 7) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq7_le_nR : (q : ℝ) ^ 7 ≤ (n : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_rpow 7
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 7)), ← Real.rpow_mul hnR_nn] at h1
    simpa using h1
  have hq7_le_n : q ^ 7 ≤ n := by exact_mod_cast hq7_le_nR
  have hn_lt_q1_7 : (n : ℝ) < ((q : ℝ) + 1) ^ 7 := by
    have h1 := pow_lt_pow_left₀ hrpow_lt_q1 (Real.rpow_nonneg hnR_nn _) (by norm_num : 7 ≠ 0)
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 7)), ← Real.rpow_mul hnR_nn] at h1
    simpa using h1
  have hn_le_2q7 : (n : ℝ) ≤ 2 * (q : ℝ) ^ 7 := by
    have h1 : ((q : ℝ) + 1) ^ 7 ≤ 2 * (q : ℝ) ^ 7 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith only [hqR_ge]
      have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq1]
      have hq3 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith only [hq1, hq2]
      have hq4 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 4 := by nlinarith only [hq1, hq3]
      have hq5 : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 5 := by nlinarith only [hq1, hq4]
      have hq6 : (q : ℝ) ^ 5 ≤ (q : ℝ) ^ 6 := by nlinarith only [hq1, hq5]
      have h127 : 127 * (q : ℝ) ^ 6 ≤ (q : ℝ) ^ 7 := by
        rw [show (q : ℝ) ^ 7 = (q : ℝ) * (q : ℝ) ^ 6 by ring]
        nlinarith only [hqR_ge, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 6)]
      have hexp : ((q : ℝ) + 1) ^ 7 = (q : ℝ) ^ 7 + 7 * (q : ℝ) ^ 6 + 21 * (q : ℝ) ^ 5 +
          35 * (q : ℝ) ^ 4 + 35 * (q : ℝ) ^ 3 + 21 * (q : ℝ) ^ 2 + 7 * (q : ℝ) + 1 := by ring
      linarith only [hexp, h127, hq1, hq2, hq3, hq4, hq5, hq6]
    linarith only [hn_lt_q1_7, h1]
  have hm : 1 ≤ m := by
    have : 1 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (by omega) 3; simpa [m] using this
  have hr₁_4 : 4 ≤ r₁ := by
    have : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left (by omega) 4; dsimp only [r₁]; omega
  have hr₁ : m + 2 ≤ r₁ := by
    have hq3 : 1 ≤ q ^ 3 := hm
    have : q ^ 4 = q * q ^ 3 := by ring
    dsimp only [m, r₁]; nlinarith only [hq_ge, hq3, this]
  have hr₂ : m + 2 ≤ r₂ := by
    have hq3 : 1 ≤ q ^ 3 := hm
    have hq2 : 100000 ≤ q * q := by nlinarith only [hq_ge]
    have : q ^ 5 = (q * q) * q ^ 3 := by ring
    dsimp only [m, r₂]; nlinarith only [hq2, hq3, this]
  have hscale : 32 * r₂ ≤ n - r₁ := by
    have hq4 : q ^ 4 ≤ q ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have hq5 : 33 * q ^ 5 ≤ q ^ 7 := by
      have : q ^ 7 = q ^ 2 * q ^ 5 := by ring
      have hq2 : 33 ≤ q ^ 2 := by nlinarith only [hq_ge]
      rw [this]; exact Nat.mul_le_mul_right (q ^ 5) hq2
    dsimp only [r₁, r₂]; omega
  have hsmall4 : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2 := by
    have hmR : (m : ℝ) = (q : ℝ) ^ 3 := by simp [m]
    have hr1R : (r₁ : ℝ) = (q : ℝ) ^ 4 := by simp [r₁]
    have hr2R : (r₂ : ℝ) = (q : ℝ) ^ 5 := by simp [r₂]
    have h1 : (m : ℝ) / (r₁ : ℝ) = 1 / (q : ℝ) := by
      rw [hmR, hr1R]; field_simp [hqR_pos.ne']
    have h2 : (m : ℝ) / (r₂ : ℝ) ≤ 1 / (q : ℝ) := by
      rw [hmR, hr2R, div_le_div_iff₀ (by positivity) hqR_pos]
      have : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 5 := by
        rw [show (q : ℝ) ^ 5 = (q : ℝ) * (q : ℝ) ^ 4 by ring]
        nlinarith only [hqR_ge, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 4)]
      linarith only [this]
    have h3 : 1 / (m : ℝ) ≤ 1 / (q : ℝ) := by
      rw [hmR, div_le_div_iff₀ (by positivity) hqR_pos]
      have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR_ge]
      have : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith only [hqR_ge, hq2]
      linarith only [this]
    have hsum : (m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ) ≤ 3 / (q : ℝ) := by
      rw [show (3 : ℝ) / (q : ℝ) = 1 / (q : ℝ) + 1 / (q : ℝ) + 1 / (q : ℝ) by ring]
      linarith only [h1, h2, h3]
    have hq_inv : 3 / (q : ℝ) ≤ 3 / 100000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqR_ge
    linarith only [hsum, hq_inv]
  have hsmall1 : 20000 * (1 / (r₁ : ℝ) + (r₁ : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    have hr1R : (r₁ : ℝ) = (q : ℝ) ^ 4 := by simp [r₁]
    have h1 : 1 / (r₁ : ℝ) ≤ 1 / (q : ℝ) := by
      rw [hr1R, div_le_div_iff₀ (by positivity) hqR_pos]
      have : (q : ℝ) ≤ (q : ℝ) ^ 4 := by
        have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR_ge]
        nlinarith only [hqR_ge, hq2]
      linarith only [this]
    have h2 : (r₁ : ℝ) / (n : ℝ) ≤ 1 / (q : ℝ) := by
      rw [hr1R, div_le_div_iff₀ hnR_pos hqR_pos]
      have hq5 : (q : ℝ) ^ 5 ≤ (q : ℝ) ^ 7 := by
        rw [show (q : ℝ) ^ 7 = (q : ℝ) ^ 2 * (q : ℝ) ^ 5 by ring]
        have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR_ge]
        nlinarith only [hq2, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 5)]
      linarith only [hq5, hq7_le_nR]
    have hsum : 1 / (r₁ : ℝ) + (r₁ : ℝ) / (n : ℝ) ≤ 2 / (q : ℝ) := by
      rw [show (2 : ℝ) / (q : ℝ) = 1 / (q : ℝ) + 1 / (q : ℝ) by ring]
      linarith only [h1, h2]
    have hq_inv : 2 / (q : ℝ) ≤ 2 / 100000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqR_ge
    linarith only [hsum, hq_inv]
  refine ⟨hn, hm, hr₁_4, hr₁, hr₂, hscale, hsmall4, hsmall1, ?_⟩
  -- Bound every iteration count using `s = √q` (`s^2 = q`, `1 ≤ s`).
  set s : ℝ := Real.sqrt (q : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hqR_pos
  have hs_ge1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith only [hqR_ge])
  have hs_sq : s ^ 2 = (q : ℝ) := Real.sq_sqrt hqR_pos.le
  have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hmR : (m : ℝ) = (q : ℝ) ^ 3 := by simp [m]
  have hr1R : (r₁ : ℝ) = (q : ℝ) ^ 4 := by simp [r₁]
  have hr2R : (r₂ : ℝ) = (q : ℝ) ^ 5 := by simp [r₂]
  have hq_pow_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ (q : ℝ) ^ k := fun k ↦
    one_le_pow₀ (by linarith only [hqR_ge])
  -- 1. Layer 4 iteration bounds
  have hl4T1 : (l4T1 m : ℝ) ≤ 3 * (q : ℝ) * s := by
    have hrt : Real.sqrt ((m : ℝ) / 2) ≤ (q : ℝ) * s := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (q : ℝ) * s)]
      refine Real.sqrt_le_sqrt ?_
      rw [hmR, mul_pow, hs_sq]; nlinarith only [(by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 3)]
    have h1 := l4T1_le m
    have h2 : (Real.pi / 2) * Real.sqrt ((m : ℝ) / 2) ≤ 2 * (q : ℝ) * s := by
      have : Real.pi / 2 ≤ 2 := by linarith only [hpi]
      nlinarith only [this, hrt, Real.sqrt_nonneg ((m : ℝ) / 2), hpi_nn]
    have h3 : (1 : ℝ) ≤ (q : ℝ) * s := by nlinarith only [hqR_ge, hs_ge1]
    linarith only [h1, h2, h3]
  have hl4T2 : (l4T2 r₁ r₂ m : ℝ) ≤ 2 * (q : ℝ) * s := by
    have hrt : Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ) = (q : ℝ) * s := by
      rw [hr1R, hr2R, hmR]
      have hsq : ((q : ℝ) ^ 4 * s) ^ 2 = (q : ℝ) ^ 4 * (q : ℝ) ^ 5 := by
        rw [mul_pow, hs_sq]; ring
      rw [← hsq, Real.sqrt_sq (by positivity)]; field_simp [hqR_pos.ne']
    have h1 := l4T2_le r₁ r₂ m
    have h2 : (Real.pi / 4) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) / (m : ℝ) ≤ (q : ℝ) * s := by
      have hqs : (0 : ℝ) ≤ (q : ℝ) * s := by positivity
      rw [mul_div_assoc, hrt]; nlinarith only [hpi, hqs]
    have h3 : (1 : ℝ) ≤ (q : ℝ) * s := by nlinarith only [hqR_ge, hs_ge1]
    linarith only [h1, h2, h3]
  set q₄R : ℝ := ((5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m) : ℕ) : ℝ)
  have hq4_le : q₄R ≤ 130 * (q : ℝ) ^ 3 := by
    dsimp only [q₄R]; push_cast
    have hprod : (l4T1 m : ℝ) * (l4T2 r₁ r₂ m : ℝ) ≤ 6 * (q : ℝ) ^ 3 := by
      have h1 : (l4T1 m : ℝ) * (l4T2 r₁ r₂ m : ℝ) ≤ (3 * (q : ℝ) * s) * (2 * (q : ℝ) * s) :=
        mul_le_mul hl4T1 hl4T2 (Nat.cast_nonneg _) (by positivity)
      have h2 : (3 * (q : ℝ) * s) * (2 * (q : ℝ) * s) = 6 * (q : ℝ) ^ 2 * s ^ 2 := by ring
      rw [h2, hs_sq] at h1; linarith only [h1]
    rw [hmR]; linarith only [hprod]
  -- 2. Layer 3 iteration bound
  have hl3 : (l3IterCount n r₁ r₂ : ℝ) ≤ 3 * (q : ℝ) ^ 3 * s := by
    have h1 := l3IterCount_le n r₁ r₂
    have hrt : Real.sqrt ((n - r₁ - r₂ - 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ 3 * s := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ) ^ 3 * s)]
      refine Real.sqrt_le_sqrt ?_
      have hle_n : ((n - r₁ - r₂ - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : n - r₁ - r₂ - 1 ≤ n)
      have hsq : (2 * (q : ℝ) ^ 3 * s) ^ 2 = 4 * (q : ℝ) ^ 7 := by
        rw [mul_pow, mul_pow, hs_sq]; ring
      rw [hsq]; linarith only [hle_n, hn_le_2q7, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 7)]
    have h3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 * s := by nlinarith only [hq_pow_ge1 3, hs_ge1]
    linarith only [h1, hrt, h3]
  set qO₂R : ℝ :=
    (((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)) : ℕ) : ℝ)
  have hqO2_le : qO₂R ≤ 1820 * (q : ℝ) ^ 6 * s := by
    have hcast : qO₂R = (4 * (l3IterCount n r₁ r₂ : ℝ) + 2) * q₄R := by
      dsimp only [qO₂R, q₄R]; push_cast; rfl
    rw [hcast]
    have hA : 4 * (l3IterCount n r₁ r₂ : ℝ) + 2 ≤ 14 * (q : ℝ) ^ 3 * s := by
      have : (1 : ℝ) ≤ (q : ℝ) ^ 3 * s := by nlinarith only [hq_pow_ge1 3, hs_ge1]
      linarith only [hl3, this]
    have hmul := mul_le_mul hA hq4_le (by dsimp only [q₄R]; positivity) (by positivity)
    linarith only [hmul]
  -- 3. Layer 2 step and iteration bounds
  have hvwT : (vwEedpT r₂ : ℝ) ≤ 33 * (q : ℝ) ^ 2 * s := by
    refine le_trans (vwEedpT_le r₂) (max_le ?_ ?_)
    · have hq2 : (100000 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR_ge]
      nlinarith only [hq2, hs_ge1]
    · have hrt : Real.sqrt ((r₂ : ℝ) + 1) ≤ 2 * (q : ℝ) ^ 2 * s := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ) ^ 2 * s)]
        refine Real.sqrt_le_sqrt ?_
        have hsq : (2 * (q : ℝ) ^ 2 * s) ^ 2 = 4 * (q : ℝ) ^ 5 := by
          rw [mul_pow, mul_pow, hs_sq]; ring
        rw [hsq, hr2R]; linarith only [hq_pow_ge1 5]
      have h2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 * s := by nlinarith only [hq_pow_ge1 2, hs_ge1]
      linarith only [hrt, h2]
  have hl2 : (l2IterCount (n - r₁) r₂ : ℝ) ≤ 29 * (q : ℝ) := by
    have h1 := l2IterCount_le (n - r₁) r₂
    have hprob : 1 / (2 * (q : ℝ) ^ 2) ≤ vw5Prob (n - r₁) r₂ 2 := by
      have hfrac := layer2_marked_fraction (n₁ := n - r₁) (r₂ := r₂) (by omega)
      rw [hfrac]
      have hn1_pos : (0 : ℝ) < ((n - r₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r₁)
      have hn1_ge : 32 * (r₂ : ℝ) ≤ ((n - r₁ : ℕ) : ℝ) := by exact_mod_cast hscale
      have hn1_le : ((n - r₁ : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ 7 := by
        have : ((n - r₁ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n r₁)
        linarith only [this, hn_le_2q7]
      have hr2_ge1 : (1 : ℝ) ≤ (r₂ : ℝ) := by rw [hr2R]; exact hq_pow_ge1 5
      have hhalf : (1 : ℝ) / 2 ≤ 1 - (r₂ : ℝ) / (((n - r₁ : ℕ) : ℝ) - 1) := by
        have hden : (0 : ℝ) < ((n - r₁ : ℕ) : ℝ) - 1 := by linarith only [hn1_ge, hr2_ge1]
        have hdiv : (r₂ : ℝ) / (((n - r₁ : ℕ) : ℝ) - 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hden (by norm_num)]; linarith only [hn1_ge, hr2_ge1]
        linarith only [hdiv]
      have hrat : 1 / (2 * (q : ℝ) ^ 2) ≤ (r₂ : ℝ) / ((n - r₁ : ℕ) : ℝ) := by
        rw [hr2R, div_le_div_iff₀ (by positivity) hn1_pos]
        nlinarith only [hn1_le, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 5)]
      have hpos_r : (0 : ℝ) ≤ (r₂ : ℝ) / ((n - r₁ : ℕ) : ℝ) := by positivity
      nlinarith only [hhalf, hrat, hpos_r]
    have hrt_ge : 1 / (2 * (q : ℝ)) ≤ Real.sqrt (vw5Prob (n - r₁) r₂ 2) := by
      have hsq : (1 / (2 * (q : ℝ))) ^ 2 ≤ 1 / (2 * (q : ℝ) ^ 2) := by
        rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [(by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)]
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * (q : ℝ)))]
      exact Real.sqrt_le_sqrt (le_trans hsq hprob)
    have hdiv : 14 / Real.sqrt (vw5Prob (n - r₁) r₂ 2) ≤ 28 * (q : ℝ) := by
      have hle := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 14)
        (by positivity : (0 : ℝ) < 1 / (2 * (q : ℝ))) hrt_ge
      have heq : (14 : ℝ) / (1 / (2 * (q : ℝ))) = 28 * (q : ℝ) := by field_simp [hqR_pos.ne']; ring
      linarith only [hle, heq]
    linarith only [h1, hdiv, hqR_ge]
  set qL2R : ℝ := ((l2FullProg (m := m) hn (by omega) (by omega)
    (by omega : 0 < n - r₁ - r₂) (by omega : 0 < n - r₁ - r₂ - 1) d).queries : ℝ)
  have hqL2_le : qL2R ≤ 110000 * (q : ℝ) ^ 7 * s := by
    have hcast : qL2R = (l2IterCount (n - r₁) r₂ : ℝ) *
        (4 * (r₁ : ℝ) * (vwEedpT r₂ : ℝ) + 2 * qO₂R) := by
      dsimp only [qL2R, qO₂R]; rw [queries_l2FullProg]; push_cast; rfl
    rw [hcast]
    have hinner : 4 * (r₁ : ℝ) * (vwEedpT r₂ : ℝ) + 2 * qO₂R ≤ 3772 * (q : ℝ) ^ 6 * s := by
      have h1 : 4 * (r₁ : ℝ) * (vwEedpT r₂ : ℝ) ≤ 132 * (q : ℝ) ^ 6 * s := by
        rw [hr1R]
        have := mul_le_mul_of_nonneg_left hvwT (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ) ^ 4)
        linarith only [this]
      linarith only [h1, hqO2_le]
    have hmul := mul_le_mul hl2 hinner (by dsimp only [qO₂R]; positivity) (by positivity)
    have hcoef : (29 * (q : ℝ)) * (3772 * (q : ℝ) ^ 6 * s) ≤ 110000 * (q : ℝ) ^ 7 * s := by
      nlinarith only [(by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 7 * s)]
    linarith only [hmul, hcoef]
  -- 4. Layer 1 checker, inner/outer walk counts, and total query bound
  set qC1R : ℝ := ((layer1CheckProg (m := m) hn (by omega) (by omega)
    (by omega : 0 < n - r₁ - r₂) (by omega : 0 < n - r₁ - r₂ - 1) d Real.pi).queries : ℝ)
  have hqC1_eq : ∀ α : ℝ, ((layer1CheckProg (m := m) hn (by omega) (by omega)
      (by omega : 0 < n - r₁ - r₂) (by omega : 0 < n - r₁ - r₂ - 1) d α).queries : ℝ) = qC1R :=
    fun α ↦ by dsimp only [qC1R]; simp only [queries_layer1CheckProg]
  have hqC1_le : qC1R ≤ 900000 * (q : ℝ) ^ 7 * s := by
    have hcast : qC1R = 4 * ((r₁ : ℝ) + (r₂ : ℝ)) + 4 * (2 * qL2R + qO₂R) := by
      dsimp only [qC1R, qL2R, qO₂R]; rw [queries_layer1CheckProg, queries_l2FullProg]
      push_cast; rfl
    rw [hcast]
    have hrr : 4 * ((r₁ : ℝ) + (r₂ : ℝ)) ≤ (q : ℝ) ^ 7 * s := by
      rw [hr1R, hr2R]
      have h1 : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 5 := by
        rw [show (q : ℝ) ^ 5 = (q : ℝ) * (q : ℝ) ^ 4 by ring]
        nlinarith only [hqR_ge, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 4)]
      have h2 : 8 * (q : ℝ) ^ 5 ≤ (q : ℝ) ^ 7 := by
        rw [show (q : ℝ) ^ 7 = (q : ℝ) ^ 2 * (q : ℝ) ^ 5 by ring]
        have : (8 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hqR_ge]
        nlinarith only [this, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 5)]
      have h3 : (q : ℝ) ^ 7 ≤ (q : ℝ) ^ 7 * s := by
        nlinarith only [hs_ge1, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 7)]
      linarith only [h1, h2, h3]
    have hO2_7 : qO₂R ≤ (q : ℝ) ^ 7 * s := by
      have : 1820 * (q : ℝ) ^ 6 * s ≤ (q : ℝ) ^ 7 * s := by
        rw [show (q : ℝ) ^ 7 * s = (q : ℝ) * ((q : ℝ) ^ 6 * s) by ring]
        nlinarith only [hqR_ge, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 6 * s)]
      linarith only [hqO2_le, this]
    linarith only [hrr, hqL2_le, hO2_7, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 7 * s)]
  have hl1T1 : (l1T1Odd r₁ : ℝ) ≤ 5 * (q : ℝ) ^ 2 := by
    have hfl := (l1T1Odd_bounds r₁).2
    have hrt : Real.sqrt (2 * (r₁ : ℝ)) ≤ 2 * (q : ℝ) ^ 2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ) ^ 2)]
      refine Real.sqrt_le_sqrt ?_
      rw [hr1R]; nlinarith only [(by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 4)]
    have h2 : (Real.pi / 2) * Real.sqrt (2 * (r₁ : ℝ)) ≤ 4 * (q : ℝ) ^ 2 := by
      nlinarith only [hpi, hrt, Real.sqrt_nonneg (2 * (r₁ : ℝ)), hpi_nn]
    linarith only [hfl, h2, hq_pow_ge1 2]
  have hl1T2 : (l1T2 n r₁ : ℝ) ≤ 2 * (q : ℝ) * s := by
    have h1 := l1T2_le n r₁
    have hrt : Real.sqrt ((n : ℝ) / (3 * (r₁ : ℝ))) ≤ (q : ℝ) * s := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (q : ℝ) * s)]
      refine Real.sqrt_le_sqrt ?_
      rw [hr1R, mul_pow, hs_sq, div_le_iff₀ (by positivity)]
      nlinarith only [hn_le_2q7, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 7)]
    have h2 : (Real.pi / 4) * Real.sqrt ((n : ℝ) / (3 * (r₁ : ℝ))) ≤ (q : ℝ) * s := by
      nlinarith only [hpi, hrt, Real.sqrt_nonneg ((n : ℝ) / (3 * (r₁ : ℝ))), hpi_nn]
    have h3 : (1 : ℝ) ≤ (q : ℝ) * s := by nlinarith only [hqR_ge, hs_ge1]
    linarith only [h1, h2, h3]
  -- Combine all 4 layers into `≤ 15000000 * q^9 ≤ 15000000 * n^(9/7)`.
  have hq7s_le_q9 : (q : ℝ) ^ 7 * s ≤ (q : ℝ) ^ 9 := by
    have hs_le_q : s ≤ (q : ℝ) := by
      rw [← Real.sqrt_sq hqR_pos.le]; exact Real.sqrt_le_sqrt (by nlinarith only [hqR_ge])
    have h1 : (q : ℝ) ^ 7 * s ≤ (q : ℝ) ^ 8 := by
      rw [show (q : ℝ) ^ 8 = (q : ℝ) ^ 7 * (q : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hs_le_q (by positivity)
    have h2 : (q : ℝ) ^ 8 ≤ (q : ℝ) ^ 9 := by
      rw [show (q : ℝ) ^ 9 = (q : ℝ) ^ 8 * (q : ℝ) by ring]
      nlinarith only [hqR_ge, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 8)]
    linarith only [h1, h2]
  have hcore_le : ((l1CoreProg (m := m) hn (by omega) (by omega)
      (by omega : 0 < n - r₁ - r₂) (by omega : 0 < n - r₁ - r₂ - 1) d).queries : ℝ) ≤
      2000000 * (q : ℝ) ^ 9 := by
    rw [queries_l1CoreProg]; push_cast
    have hwalk_term : (l1T1Odd r₁ : ℝ) * (2 * ((r₁ : ℝ) + (r₂ : ℝ))) ≤ 20 * (q : ℝ) ^ 7 * s := by
      have hrr : 2 * ((r₁ : ℝ) + (r₂ : ℝ)) ≤ 4 * (q : ℝ) ^ 5 := by
        rw [hr1R, hr2R]
        have : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 5 := by
          rw [show (q : ℝ) ^ 5 = (q : ℝ) * (q : ℝ) ^ 4 by ring]
          nlinarith only [hqR_ge, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 4)]
        linarith only [this]
      have hmul := mul_le_mul hl1T1 hrr (by positivity) (by positivity)
      have h1 : 5 * (q : ℝ) ^ 2 * (4 * (q : ℝ) ^ 5) = 20 * (q : ℝ) ^ 7 := by ring
      have h2 : 20 * (q : ℝ) ^ 7 ≤ 20 * (q : ℝ) ^ 7 * s := by
        nlinarith only [hs_ge1, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 7)]
      linarith only [hmul, h1, h2]
    have hinner : (l1T1Odd r₁ : ℝ) * (2 * ((r₁ : ℝ) + (r₂ : ℝ))) + qC1R ≤
        900020 * (q : ℝ) ^ 7 * s := by linarith only [hwalk_term, hqC1_le]
    have hmul := mul_le_mul hl1T2 hinner (by dsimp only [qC1R]; positivity) (by positivity)
    have heq : (2 * (q : ℝ) * s) * (900020 * (q : ℝ) ^ 7 * s) = 1800040 * (q : ℝ) ^ 8 * s ^ 2 := by
      ring
    rw [heq, hs_sq] at hmul
    have hr12 : (r₁ : ℝ) * (r₂ : ℝ) = (q : ℝ) ^ 9 := by rw [hr1R, hr2R]; ring
    rw [hr12]
    change (l1T2 n r₁ : ℝ) *
        ((l1T1Odd r₁ : ℝ) * (2 * ((r₁ : ℝ) + (r₂ : ℝ))) + qC1R) + (q : ℝ) ^ 9 ≤ _
    nlinarith only [hmul, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 9)]
  have hL3_le : ((l3FullProg (m := m) hn (by omega) (by omega)
      (by omega : 0 < n - r₁ - r₂ - 1) d).queries : ℝ) ≤ (q : ℝ) ^ 9 := by
    have hcast : ((l3FullProg (m := m) hn (by omega) (by omega)
        (by omega : 0 < n - r₁ - r₂ - 1) d).queries : ℝ) =
        (l3IterCount n r₁ r₂ : ℝ) * (2 * q₄R) := by
      rw [queries_l3FullProg]; dsimp only [q₄R]; push_cast; rfl
    rw [hcast]
    have hmul := mul_le_mul hl3 (mul_le_mul_of_nonneg_left hq4_le (by norm_num : (0 : ℝ) ≤ 2))
      (by dsimp only [q₄R]; positivity) (by positivity)
    have h1 : 3 * (q : ℝ) ^ 3 * s * (2 * (130 * (q : ℝ) ^ 3)) = 780 * (q : ℝ) ^ 6 * s := by ring
    have h2 : 780 * (q : ℝ) ^ 6 * s ≤ (q : ℝ) ^ 7 * s := by
      rw [show (q : ℝ) ^ 7 * s = (q : ℝ) * ((q : ℝ) ^ 6 * s) by ring]
      nlinarith only [hqR_ge, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 6 * s)]
    linarith only [hmul, h1, h2, hq7s_le_q9]
  have hL4_le :
      ((l4FullProg (r₁ := r₁) (r₂ := r₂) (m := m) hn (by omega) (by omega) d).queries : ℝ) ≤
        (q : ℝ) ^ 9 := by
    have hcast :
        ((l4FullProg (r₁ := r₁) (r₂ := r₂) (m := m) hn (by omega) (by omega) d).queries : ℝ) =
          q₄R := by
      rw [queries_l4FullProg]
    rw [hcast]
    have h1 : 130 * (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 4 := by
      rw [show (q : ℝ) ^ 4 = (q : ℝ) * (q : ℝ) ^ 3 by ring]
      nlinarith only [hqR_ge, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 3)]
    have h2 : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 9 := by
      rw [show (q : ℝ) ^ 9 = (q : ℝ) ^ 5 * (q : ℝ) ^ 4 by ring]
      nlinarith only [hq_pow_ge1 5, (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 4)]
    linarith only [hq4_le, h1, h2]
  have htot_q9 : ((triangleSumLargeProg (m := m) hn (by omega) (by omega)
      (by omega : 0 < n - r₁ - r₂) (by omega : 0 < n - r₁ - r₂ - 1) d).queries : ℝ) ≤
      15000000 * (q : ℝ) ^ 9 := by
    rw [queries_triangleSumLargeProg, queries_layer1Prog]; push_cast
    rw [hqC1_eq (longAlpha (l1ExactAmp n r₁) 2)]
    change 5 * ((l1CoreProg (m := m) hn _ _ _ _ d).queries : ℝ) + 2 * qC1R + qL2R +
        ((l3FullProg (m := m) hn _ _ _ d).queries : ℝ) +
        ((l4FullProg (r₁ := r₁) (r₂ := r₂) (m := m) hn _ _ d).queries : ℝ) ≤ _
    have hC1_9 : qC1R ≤ 900000 * (q : ℝ) ^ 9 := by
      have h1 : 900000 * (q : ℝ) ^ 7 * s ≤ 900000 * (q : ℝ) ^ 9 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq7s_le_q9 (by norm_num)
      linarith only [hqC1_le, h1]
    have hL2_9 : qL2R ≤ 110000 * (q : ℝ) ^ 9 := by
      have h1 : 110000 * (q : ℝ) ^ 7 * s ≤ 110000 * (q : ℝ) ^ 9 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq7s_le_q9 (by norm_num)
      linarith only [hqL2_le, h1]
    linarith only [hcore_le, hC1_9, hL2_9, hL3_le, hL4_le,
      (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 9)]
  have hq9_le_n97 : (q : ℝ) ^ 9 ≤ (n : ℝ) ^ ((9 : ℝ) / 7) := by
    have h1 : (q : ℝ) ^ 9 = ((q : ℝ) ^ 7) ^ ((9 : ℝ) / 7) := by
      rw [← Real.rpow_natCast (q : ℝ) 7, ← Real.rpow_mul (Nat.cast_nonneg q)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hq7_le_nR (by norm_num)
  linarith only [htot_q9, hq9_le_n97]

/-! ### 4. Main Results: Theorem 1 (`thm:main`), Corollary 1, and Non-Vacuity Witnesses -/

/-- **Theorem 1 (`thm:main`, `main.tex:123-126`)**:
There exists a universal constant `C > 0` such that for every graph size `n ≥ 1`, modulus `M`, and
target residue `d ∈ [M]`, there is a deterministic quantum algorithm `(U, ψ₀, out)` in the exact
XOR value-query model (`Cslib.Quantum.runValue`) that makes at most `C * n^{9/7}` oracle queries
and solves the triangle sum promised problem with certainty (outputting `some Δ` with probability
`1` on every graph with unique target triangle `Δ`, and `none` with probability `1` on every graph
with no target triangle). -/
theorem exists_deterministic_triangle_sum_algorithm :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n M : ℕ) (_hn : 0 < n) (d : Fin M),
        ∃ (W : Type) (_ : Fintype W) (T : ℕ)
          (U : ℕ → ValueState (Fin n × Fin n) (WeightBits M) W →ₗᵢ[ℂ]
            ValueState (Fin n × Fin n) (WeightBits M) W)
          (ψ₀ : ValueState (Fin n × Fin n) (WeightBits M) W) (hψ₀ : ‖ψ₀‖ = 1)
          (out : (Fin n × Fin n) × WeightBits M × W → Option (Finset (Fin n))),
          (T : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 7) ∧
            TriangleSumSolves d T U ψ₀ hψ₀ out := by
  refine ⟨max 15000000 ((largeThreshold : ℝ) ^ 2), by positivity, fun n M hn d ↦ ?_⟩
  by_cases hbig : largeThreshold ≤ n
  · let q : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 7))
    let m : ℕ := q ^ 3
    let r₁ : ℕ := q ^ 4
    let r₂ : ℕ := q ^ 5
    obtain ⟨hn', hm, hr₁_4, hr₁, hr₂, hscale, hsmall4, hsmall1, hq_le⟩ :=
      large_regime_params_and_queries hbig d
    change 1 ≤ m at hm; change 4 ≤ r₁ at hr₁_4
    change m + 2 ≤ r₁ at hr₁; change m + 2 ≤ r₂ at hr₂; change 32 * r₂ ≤ n - r₁ at hscale
    have hN₂ : 0 < n - r₁ - r₂ := by omega
    have hN₃ : 0 < n - r₁ - r₂ - 1 := by omega
    let P := triangleSumLargeProg (m := m) hn' (by omega) (by omega) hN₂ hN₃ d
    let φ₀ := l1InitKet (M := M) (m := m) hn' (by omega) (by omega) hN₂ hN₃
    refine ⟨L1FullWork n M r₁ r₂ m, inferInstance, P.queries, P.toSeq, φ₀,
      norm_l1InitKet hn' (by omega) (by omega) hN₂ hN₃, triangleSumLargeOut hn' d, ?_,
      triangleSumLarge_solves hn' hm hr₁_4 hr₁ hr₂ hscale hsmall4 hsmall1 d⟩
    have hmax : (15000000 : ℝ) ≤ max 15000000 ((largeThreshold : ℝ) ^ 2) := le_max_left _ _
    have hpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 7) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact le_trans hq_le (mul_le_mul_of_nonneg_right hmax hpow_nn)
  · push Not at hbig
    let P := bruteProg n M
    let φ₀ : ValueState (Fin n × Fin n) (WeightBits M) (Unit × (Fin (n * n) → WeightBits M)) :=
      ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), ((), 0))
    refine ⟨Unit × (Fin (n * n) → WeightBits M), inferInstance, P.queries, P.toSeq, φ₀,
      norm_ket _, bruteOut d, ?_, bruteProg_solves hn d⟩
    have hq_eq : (P.queries : ℝ) = (n : ℝ) ^ 2 := by
      dsimp only [P, bruteProg]; rw [queries_queryTableSeq]; push_cast; ring
    rw [hq_eq]
    have hn_le : (n : ℝ) ≤ (largeThreshold : ℝ) := by exact_mod_cast hbig.le
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 7) :=
      Real.one_le_rpow hn_ge1 (by norm_num)
    have h1 : (n : ℝ) ^ 2 ≤ (largeThreshold : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
    have h2 : (largeThreshold : ℝ) ^ 2 ≤ max 15000000 ((largeThreshold : ℝ) ^ 2) := le_max_right _ _
    nlinarith only [h1, h2, hpow_ge1, (by positivity : (0 : ℝ) ≤ (largeThreshold : ℝ) ^ 2)]

/-- **Corollary 1 (`main.tex:128-135`)**:
There exists a universal constant `C > 0` such that for every `n ≥ 1`, there is a deterministic
quantum algorithm making at most `C * n^{9/7}` adjacency-matrix oracle queries (with weights in
`{0, 1} ⊆ [4]`) that solves the promised triangle finding problem on `SimpleGraph (Fin n)` with
certainty (outputting `some Δ` with probability `1` if `Δ` is the unique triangle, and `none` with
probability `1` if `G` is triangle-free). -/
theorem exists_deterministic_triangle_finding_algorithm :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (_hn : 0 < n),
        ∃ (W : Type) (_ : Fintype W) (T : ℕ)
          (U : ℕ → ValueState (Fin n × Fin n) (WeightBits 4) W →ₗᵢ[ℂ]
            ValueState (Fin n × Fin n) (WeightBits 4) W)
          (ψ₀ : ValueState (Fin n × Fin n) (WeightBits 4) W) (hψ₀ : ‖ψ₀‖ = 1)
          (out : (Fin n × Fin n) × WeightBits 4 × W → Option (Finset (Fin n))),
          (T : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 7) ∧
            ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], HasAtMostOneGraphTriangle G →
              (∀ Δ : Finset (Fin n), IsGraphTriangle G Δ →
                measureOut (runValue (weightOracleStep 4) U ψ₀ (adjWeightedGraph G).weight T)
                  (by rw [norm_runValue, hψ₀]) out = PMF.pure (some Δ)) ∧
              ((∀ Δ : Finset (Fin n), ¬ IsGraphTriangle G Δ) →
                measureOut (runValue (weightOracleStep 4) U ψ₀ (adjWeightedGraph G).weight T)
                  (by rw [norm_runValue, hψ₀]) out = PMF.pure none) := by
  obtain ⟨C, hC, hmain⟩ := exists_deterministic_triangle_sum_algorithm
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  obtain ⟨W, hW, T, U, ψ₀, hψ₀, out, hT, hsol⟩ := hmain n 4 hn ⟨3, by decide⟩
  refine ⟨W, hW, T, U, ψ₀, hψ₀, out, hT, fun G _ hG ↦ ?_⟩
  have h1 := hsol (adjWeightedGraph G) (hasAtMostOneTargetTriangle_adjWeightedGraph G hG)
  refine ⟨fun Δ hΔ ↦ h1.1 Δ ((isTargetTriangle_adjWeightedGraph_iff G Δ).mpr hΔ),
    fun hno ↦ h1.2 (fun Δ hΔ ↦ hno Δ ((isTargetTriangle_adjWeightedGraph_iff G Δ).mp hΔ))⟩

/-! ### 5. Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-degenerate 4-vertex simple graph containing the unique triangle `{0, 1, 2}` and isolated
vertex `3`, inhabiting `HasAtMostOneGraphTriangle` and `IsGraphTriangle` simultaneously. -/
def witnessUniqueTriangleGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.val < 3 ∧ v.val < 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel witnessUniqueTriangleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val < 3 ∧ v.val < 3))

/-- Joint non-vacuity witness for Corollary 1 and Theorem 1 (unique-triangle instance on `n = 4`,
`M = 4`, `d = 3`). -/
theorem witnessUniqueTriangleGraph_nonvacuous :
    HasAtMostOneGraphTriangle witnessUniqueTriangleGraph ∧
      IsGraphTriangle witnessUniqueTriangleGraph ({0, 1, 2} : Finset (Fin 4)) ∧
      HasAtMostOneTargetTriangle (adjWeightedGraph witnessUniqueTriangleGraph) ⟨3, by decide⟩ ∧
      IsTargetTriangle (adjWeightedGraph witnessUniqueTriangleGraph) ⟨3, by decide⟩
        ({0, 1, 2} : Finset (Fin 4)) := by
  have htri : IsGraphTriangle witnessUniqueTriangleGraph ({0, 1, 2} : Finset (Fin 4)) := by
    refine ⟨by decide, 0, 1, 2, rfl, by decide, by decide, by decide⟩
  have huniq : HasAtMostOneGraphTriangle witnessUniqueTriangleGraph := by
    intro T₁ T₂ h₁ h₂
    have hsub : ∀ T : Finset (Fin 4), IsGraphTriangle witnessUniqueTriangleGraph T →
        T = ({0, 1, 2} : Finset (Fin 4)) := by
      rintro T ⟨hcard, a, b, c, rfl, hab, hbc, _⟩
      have hsub' : ({a, b, c} : Finset (Fin 4)) ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;>
          [have := hab.2.1; have := hab.2.2; have := hbc.2.2] <;> omega
      exact Finset.eq_of_subset_of_card_le hsub' (by rw [hcard]; decide)
    rw [hsub T₁ h₁, hsub T₂ h₂]
  exact ⟨huniq, htri, hasAtMostOneTargetTriangle_adjWeightedGraph _ huniq,
    (isTargetTriangle_adjWeightedGraph_iff _ _).mpr htri⟩

/-- Non-degenerate 4-vertex triangle-free simple graph (`K_{2,2}` = 4-cycle `0-2-1-3-0`),
inhabiting the no-triangle branch of Theorem 1 and Corollary 1. -/
def witnessTriangleFreeGraph : SimpleGraph (Fin 4) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance : DecidableRel witnessTriangleFreeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)))

/-- Non-vacuity witness for the no-triangle branch of Corollary 1 and Theorem 1 on `K_{2,2}`. -/
theorem witnessTriangleFreeGraph_nonvacuous :
    HasAtMostOneGraphTriangle witnessTriangleFreeGraph ∧
      (∀ Δ : Finset (Fin 4), ¬ IsGraphTriangle witnessTriangleFreeGraph Δ) ∧
      HasAtMostOneTargetTriangle (adjWeightedGraph witnessTriangleFreeGraph) ⟨3, by decide⟩ ∧
      (∀ Δ : Finset (Fin 4),
        ¬ IsTargetTriangle (adjWeightedGraph witnessTriangleFreeGraph) ⟨3, by decide⟩ Δ) := by
  have hno : ∀ Δ : Finset (Fin 4), ¬ IsGraphTriangle witnessTriangleFreeGraph Δ := by
    rintro Δ ⟨_, a, b, c, _, hab, hbc, hca⟩
    simp only [witnessTriangleFreeGraph] at hab hbc hca
    omega
  have huniq : HasAtMostOneGraphTriangle witnessTriangleFreeGraph :=
    fun T₁ _ h₁ _ ↦ absurd h₁ (hno T₁)
  exact ⟨huniq, hno, hasAtMostOneTargetTriangle_adjWeightedGraph _ huniq,
    fun Δ hΔ ↦ hno Δ ((isTargetTriangle_adjWeightedGraph_iff _ _).mp hΔ)⟩

/-- Joint non-vacuity witness for `Condition1` (`cond:five`, `main.tex:248-250`) on `N = 10, r = 2`,
`K = {0, 1}`, and the Layer-2 marked class `|S ∩ K| = 1 ∧ y ∉ K`. -/
theorem witnessCondition1_nonvacuous :
    Condition1 10 2 (fun s ↦ s ∈ vertexWalkClass 10 2 ({0, 1} : Finset (Fin 10)) 2) :=
  ⟨{0, 1}, by decide, 1, 0, Or.inl ⟨by decide, rfl⟩, fun _ ↦ mem_vertexWalkClass⟩

end Papers.arxiv_2309_13268
