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

public import Papers.arxiv_2309_13268.Layer4Embed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Layer 4 Exact Quantum Query Program

This module instantiates Sections 4.1–4.2 and 5.1 (`main.tex:472-502, 549-688`) of Guanzhong Li
and Lvzhou Li, *Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`) as
concrete `QProg` quantum query programs under the involutive XOR edge-weight oracle:

* **Layer 4 (`layer4FiberProg`, `eval_layer4FiberProg_marked`, `eval_layer4FiberProg_unmarked`)**:
  product Johnson quantum walk on `J(r₁, m) × J(r₂, m)` storing the `2 m` edge weights `(S₁, z)`
  and `(S₂, z)`, using `2 * m` setup queries and `4` queries per walk step, boosted with constant
  `k₄ = 2` via Lemma 4 (`layer4_success_amplitude`) and Lemma 2 (`QProg.eval_longBoost_exact`),
  totaling `q₄ = 5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m) = O(n^(3/7))` queries.
* **Boxed Layer-4 workspace (`L4WorkBox`, `layer4FiberProgBox`)**: reindexed wrapper enabling
  Layer 3 (`Layer3Prog.lean`) to control Layer 4 over `z ∈ [n] \ (R₁ ∪ R₂ ∪ {y})`, together with
  computational-basis inner-product helpers (`inner_ket_right`, `inner_ket_self`, `inner_ket_ne`).
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 1. Layer-4 Registers, Sorting Permutation, and Exact Walk Step -/

/-- Classical control register `(R₁, R₂, G₁₂, z)` passed into Layer 4. -/
@[ext] structure L4Ctrl (n M r₁ r₂ : ℕ) where
  /-- Outer `r₁`-subset `R₁`. -/
  R₁ : SubsetCard n r₁
  /-- Disjoint `r₂`-subset `R₂`. -/
  R₂ : SubsetCard n r₂
  /-- Stored `r₁ × r₂` edge-weight submatrix `G_{R₁, R₂}`. -/
  G₁₂ : L1DataMat M r₁ r₂
  /-- Candidate third triangle vertex `z`. -/
  z : Fin n
  deriving DecidableEq

/-- Equivalence between `L4Ctrl` and nested products (for `Fintype`). -/
def L4Ctrl.equivProd (n M r₁ r₂ : ℕ) :
    L4Ctrl n M r₁ r₂ ≃ SubsetCard n r₁ × SubsetCard n r₂ × L1DataMat M r₁ r₂ × Fin n where
  toFun c := (c.R₁, c.R₂, c.G₁₂, c.z)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ rfl

instance (n M r₁ r₂ : ℕ) : Fintype (L4Ctrl n M r₁ r₂) :=
  Fintype.ofEquiv _ (L4Ctrl.equivProd n M r₁ r₂).symm

/-- Pair of Layer-4 vertex-walk states `(s₁, s₂) ∈ VertexWalkState r₁ m × VertexWalkState r₂ m`
packaged as a structure so `DecidableEq` synthesizes without deep nested `Prod` recursion. -/
@[ext] structure L4WalkPair (r₁ r₂ m : ℕ) where
  /-- First walk state `(S₁, z₁) ∈ VertexWalkState r₁ m`. -/
  s₁ : VertexWalkState r₁ m
  /-- Second walk state `(S₂, z₂) ∈ VertexWalkState r₂ m`. -/
  s₂ : VertexWalkState r₂ m
  deriving DecidableEq

/-- Equivalence between `L4WalkPair r₁ r₂ m` and `VertexWalkState r₁ m × VertexWalkState r₂ m`. -/
def L4WalkPair.equivProd (r₁ r₂ m : ℕ) :
    L4WalkPair r₁ r₂ m ≃ VertexWalkState r₁ m × VertexWalkState r₂ m where
  toFun p := (p.s₁, p.s₂)
  invFun t := ⟨t.1, t.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance (r₁ r₂ m : ℕ) : Fintype (L4WalkPair r₁ r₂ m) :=
  Fintype.ofEquiv _ (L4WalkPair.equivProd r₁ r₂ m).symm

/-- Isometric equivalence identifying `EuclideanSpace ℂ (VertexWalkState r₁ m ×
VertexWalkState r₂ m)` with `EuclideanSpace ℂ (L4WalkPair r₁ r₂ m)`. -/
noncomputable def l4PairIso (r₁ r₂ m : ℕ) :
    EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (L4WalkPair r₁ r₂ m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (L4WalkPair.equivProd r₁ r₂ m).symm

/-- Inner product of any vector with a computational basis ket `|p⟩`. -/
theorem inner_ket_right {α : Type*} [Fintype α] [DecidableEq α]
    (u : EuclideanSpace ℂ α) (p : α) : ⟪u, ket p⟫_ℂ = star (u.ofLp p) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single p]
  · simp [ket_apply, RCLike.inner_apply]
  · intro q _ hq; simp [ket_apply, hq]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Self inner product of a computational basis ket `|p⟩`. -/
theorem inner_ket_self {α : Type*} [Fintype α] [DecidableEq α] (p : α) :
    ⟪ket p, ket p⟫_ℂ = 1 := by
  rw [inner_ket_right]; simp [ket_apply]

/-- Distinct computational basis kets are orthogonal. -/
theorem inner_ket_ne {α : Type*} [Fintype α] [DecidableEq α] {p q : α} (h : p ≠ q) :
    ⟪ket p, ket q⟫_ℂ = 0 := by
  rw [inner_ket_right]; simp [ket_apply, h.symm]

/-- Image of `l4ProdSubA r₁ r₂ m` inside `EuclideanSpace ℂ (L4WalkPair r₁ r₂ m)`. -/
noncomputable def l4PairSubA (r₁ r₂ m : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (L4WalkPair r₁ r₂ m)) :=
  Submodule.span ℂ (Set.range fun p : SubsetCard r₁ m × SubsetCard r₂ m ↦
    l4PairIso r₁ r₂ m (prodTensor (vertexWalkPhiA r₁ m p.1.1) (vertexWalkPhiA r₂ m p.2.1)))

/-- Image of `l4ProdSubB r₁ r₂ m` inside `EuclideanSpace ℂ (L4WalkPair r₁ r₂ m)`. -/
noncomputable def l4PairSubB (r₁ r₂ m : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (L4WalkPair r₁ r₂ m)) :=
  Submodule.span ℂ (Set.range fun p : SubsetCard r₁ (m + 1) × SubsetCard r₂ (m + 1) ↦
    l4PairIso r₁ r₂ m (prodTensor (vertexWalkPhiB r₁ m p.1.1) (vertexWalkPhiB r₂ m p.2.1)))

private theorem phaseShift_map_equiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) (S : Submodule ℂ E) (θ : ℝ) (x : E) :
    phaseShift (S.map e.toLinearMap) θ (e x) = e (phaseShift S θ x) := by
  set u := S.starProjection x
  set v := x - u
  have hu : u ∈ S := Submodule.starProjection_apply_mem S x
  have hv : v ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    have hproj : ⟪w, u⟫_ℂ = ⟪w, x⟫_ℂ := by
      simpa [u, Submodule.starProjection_eq_self_iff.mpr hw] using
        (Submodule.inner_starProjection_left_eq_right S w x).symm
    rw [inner_sub_right, hproj, sub_self]
  have heu : e u ∈ S.map e.toLinearMap := ⟨u, hu, rfl⟩
  have hev : e v ∈ (S.map e.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, hw, rfl⟩
    change ⟪e w, e v⟫_ℂ = 0
    rw [e.inner_map_map]; exact (Submodule.mem_orthogonal S v).mp hv w hw
  have hx : x = u + v := by simp [v]
  rw [hx, map_add, map_add, map_add, map_add,
    phaseShift_of_mem _ _ heu, phaseShift_of_mem _ _ hu,
    phaseShift_of_mem_orthogonal _ _ hev, phaseShift_of_mem_orthogonal _ _ hv, map_smul]

/-- Layer-4 data register storing `2 m + 2` weight slots: `S₁` (`0..m-1`), `z₁` (`m`), `S₂`
(`m+1..2m`), `z₂` (`2m+1`). -/
abbrev L4Data (M m : ℕ) := Fin (2 * m + 2) → WeightBits M

/-- Layer-4 workspace `(pair, data)` where `pair = ⟨s₁, s₂⟩ : L4WalkPair r₁ r₂ m`. -/
abbrev L4Work (M r₁ r₂ m : ℕ) := L4WalkPair r₁ r₂ m × L4Data M m

/-- Canonical default element of `VertexWalkState r m` when `m < r`. -/
def defaultVWState {r m : ℕ} (h : m < r) : VertexWalkState r m :=
  ⟨(Finset.univ.filter fun i : Fin r ↦ i.val < m, ⟨m, h⟩),
    by
      have hbij : (Finset.univ.filter fun i : Fin r ↦ i.val < m).card =
          (Finset.univ : Finset (Fin m)).card :=
        Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ hEq ↦ Fin.ext (congrArg (Fin.val (n := m)) hEq))
          (fun j _ ↦ ⟨⟨j.val, lt_trans j.isLt h⟩, by simp [j.isLt], Fin.ext rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin],
    by simp⟩

/-- Default Layer-4 initial workspace state `(defaultPair, 0)`. -/
def l4DefaultWork {M r₁ r₂ m : ℕ} (hr₁ : m < r₁) (hr₂ : m < r₂) : L4Work M r₁ r₂ m :=
  (⟨defaultVWState hr₁, defaultVWState hr₂⟩, 0)

/-- Permutation `Fin (m + 1) ≃ Fin (m + 1)` mapping positions of `[S[0], …, S[m-1], y]` to their
ascending sorted positions in `T = insert y S`. -/
def vwInsertPerm {r m : ℕ} (s : VertexWalkState r m) : Equiv.Perm (Fin (m + 1)) :=
  let T : Finset (Fin r) := insert s.1.2 s.1.1
  have hT : T.card = m + 1 := by rw [Finset.card_insert_of_notMem s.2.2, s.2.1]
  { toFun := fun i ↦
      if h : i.val < m then
        (T.orderIsoOfFin hT).symm
          ⟨s.1.1.orderEmbOfFin s.2.1 ⟨i.val, h⟩,
            Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem s.1.1 s.2.1 ⟨i.val, h⟩)⟩
      else
        (T.orderIsoOfFin hT).symm ⟨s.1.2, Finset.mem_insert_self s.1.2 s.1.1⟩
    invFun := fun k ↦
      if hv : T.orderEmbOfFin hT k = s.1.2 then Fin.last m
      else
        let hvS : T.orderEmbOfFin hT k ∈ s.1.1 := by
          have hmem : T.orderEmbOfFin hT k ∈ insert s.1.2 s.1.1 :=
            Finset.orderEmbOfFin_mem T hT k
          rcases Finset.mem_insert.mp hmem with hEq | hS
          · exact absurd hEq hv
          · exact hS
        ((s.1.1.orderIsoOfFin s.2.1).symm ⟨T.orderEmbOfFin hT k, hvS⟩).castSucc
    left_inv := fun i ↦ by
      by_cases h : i.val < m
      · simp only [h, ↓reduceDIte]
        have hmem : s.1.1.orderEmbOfFin s.2.1 ⟨i.val, h⟩ ∈ s.1.1 :=
          Finset.orderEmbOfFin_mem s.1.1 s.2.1 ⟨i.val, h⟩
        have hv : T.orderEmbOfFin hT ((T.orderIsoOfFin hT).symm
            ⟨s.1.1.orderEmbOfFin s.2.1 ⟨i.val, h⟩, Finset.mem_insert_of_mem hmem⟩) =
            s.1.1.orderEmbOfFin s.2.1 ⟨i.val, h⟩ :=
          congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
        have hne : s.1.1.orderEmbOfFin s.2.1 ⟨i.val, h⟩ ≠ s.1.2 := fun hEq ↦ s.2.2 (hEq ▸ hmem)
        simp only [hv, hne, ↓reduceDIte]
        apply Fin.ext
        change ((s.1.1.orderIsoOfFin s.2.1).symm
          ⟨s.1.1.orderEmbOfFin s.2.1 ⟨i.val, h⟩, hmem⟩).val = i.val
        exact congrArg Fin.val ((s.1.1.orderIsoOfFin s.2.1).symm_apply_apply ⟨i.val, h⟩)
      · simp only [h, ↓reduceDIte]
        have hv : T.orderEmbOfFin hT ((T.orderIsoOfFin hT).symm
            ⟨s.1.2, Finset.mem_insert_self s.1.2 s.1.1⟩) = s.1.2 :=
          congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
        simp only [hv, ↓reduceDIte]
        apply Fin.ext; simp only [Fin.val_last]; omega
    right_inv := fun k ↦ by
      dsimp only
      by_cases hv : T.orderEmbOfFin hT k = s.1.2
      · simp only [hv, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
        have hEq : (⟨s.1.2, Finset.mem_insert_self s.1.2 s.1.1⟩ : T) =
            T.orderIsoOfFin hT k := Subtype.ext hv.symm
        rw [hEq, (T.orderIsoOfFin hT).symm_apply_apply]
      · simp only [hv, ↓reduceDIte, Fin.val_castSucc, Fin.isLt]
        have hvS : T.orderEmbOfFin hT k ∈ s.1.1 := by
          have hmem : T.orderEmbOfFin hT k ∈ insert s.1.2 s.1.1 :=
            Finset.orderEmbOfFin_mem T hT k
          rcases Finset.mem_insert.mp hmem with hEq | hS
          · exact absurd hEq hv
          · exact hS
        have hval : s.1.1.orderEmbOfFin s.2.1
            ((s.1.1.orderIsoOfFin s.2.1).symm ⟨T.orderEmbOfFin hT k, hvS⟩) =
            T.orderEmbOfFin hT k :=
          congrArg Subtype.val ((s.1.1.orderIsoOfFin s.2.1).apply_symm_apply ⟨_, hvS⟩)
        have hEq : (⟨s.1.1.orderEmbOfFin s.2.1
            ((s.1.1.orderIsoOfFin s.2.1).symm ⟨T.orderEmbOfFin hT k, hvS⟩),
            Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem s.1.1 s.2.1 _)⟩ : T) =
            T.orderIsoOfFin hT k := Subtype.ext hval
        rw [hEq, (T.orderIsoOfFin hT).symm_apply_apply] }

private theorem vwInsertPerm_symm_elem {r m : ℕ} (s : VertexWalkState r m) (k : Fin (m + 1)) :
    let T : Finset (Fin r) := insert s.1.2 s.1.1
    let hT : T.card = m + 1 := by rw [Finset.card_insert_of_notMem s.2.2, s.2.1]
    let j := (vwInsertPerm s).symm k
    (if h : j.val < m then s.1.1.orderEmbOfFin s.2.1 ⟨j.val, h⟩ else s.1.2) =
      T.orderEmbOfFin hT k := by
  intro T hT j
  dsimp only [j, vwInsertPerm, Equiv.coe_fn_symm_mk]
  by_cases hv : (insert s.1.2 s.1.1).orderEmbOfFin hT k = s.1.2
  · simp only [hv, ↓reduceDIte, Fin.val_last, lt_self_iff_false]; exact hv.symm
  · simp only [hv, ↓reduceDIte, Fin.val_castSucc, Fin.isLt]
    exact congrArg Subtype.val ((s.1.1.orderIsoOfFin s.2.1).apply_symm_apply _)

/-- Sorting permutation on `L4Work` rearranging `[S₁, z₁]` into sorted `T₁ = insert z₁ S₁` and
`[S₂, z₂]` into sorted `T₂ = insert z₂ S₂`. -/
def l4SortBPerm {M r₁ r₂ m : ℕ} : Equiv.Perm (L4Work M r₁ r₂ m) where
  toFun p :=
    (p.1, fun q ↦
      if h : q.val < m + 1 then
        p.2 ⟨((vwInsertPerm p.1.s₁).symm ⟨q.val, h⟩).val, by omega⟩
      else
        p.2 ⟨m + 1 + ((vwInsertPerm p.1.s₂).symm ⟨q.val - (m + 1), by omega⟩).val, by omega⟩)
  invFun p :=
    (p.1, fun q ↦
      if h : q.val < m + 1 then
        p.2 ⟨(vwInsertPerm p.1.s₁ ⟨q.val, h⟩).val, by omega⟩
      else
        p.2 ⟨m + 1 + (vwInsertPerm p.1.s₂ ⟨q.val - (m + 1), by omega⟩).val, by omega⟩)
  left_inv p := by
    rcases p with ⟨s, data⟩
    refine Prod.ext rfl (funext fun q ↦ ?_)
    by_cases h : q.val < m + 1
    · simp only [h, ↓reduceDIte, Fin.isLt, Fin.eta, Equiv.symm_apply_apply]
    · have hge : ¬ (m + 1 + (vwInsertPerm s.s₂ ⟨q.val - (m + 1), by omega⟩).val < m + 1) := by
        omega
      simp only [h, ↓reduceDIte, hge]
      congr 1; apply Fin.ext
      have hsub : m + 1 + (vwInsertPerm s.s₂ ⟨q.val - (m + 1), by omega⟩).val - (m + 1) =
          (vwInsertPerm s.s₂ ⟨q.val - (m + 1), by omega⟩).val := by omega
      simp only [hsub, Fin.eta, Equiv.symm_apply_apply]; omega
  right_inv p := by
    rcases p with ⟨s, data⟩
    refine Prod.ext rfl (funext fun q ↦ ?_)
    by_cases h : q.val < m + 1
    · simp only [h, ↓reduceDIte, Fin.isLt, Fin.eta, Equiv.apply_symm_apply]
    · have hge : ¬ (m + 1 + ((vwInsertPerm s.s₂).symm ⟨q.val - (m + 1), by omega⟩).val < m + 1) :=
        by omega
      simp only [h, ↓reduceDIte, hge]
      congr 1; apply Fin.ext
      have hsub : m + 1 + ((vwInsertPerm s.s₂).symm ⟨q.val - (m + 1), by omega⟩).val - (m + 1) =
          ((vwInsertPerm s.s₂).symm ⟨q.val - (m + 1), by omega⟩).val := by omega
      simp only [hsub, Fin.eta, Equiv.apply_symm_apply]; omega

/-- Unitary `Π_B` implementing `l4SortBPerm` on the workspace register. -/
noncomputable def l4SortBUnitary (n M r₁ r₂ m : ℕ) :
    ValueState (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) l4SortBPerm))

/-- Expected Layer-4 data table `l4DataOf G c s` holding `G.weight (R₁[S₁[j]], z)` in slots
`0..m-1`, `0` in slot `m`, `G.weight (R₂[S₂[j]], z)` in slots `m+1..2m`, and `0` in slot `2m+1`. -/
@[expose] def l4DataOf {n M r₁ r₂ m : ℕ} (G : WeightedGraph n M) (c : L4Ctrl n M r₁ r₂)
    (s : L4WalkPair r₁ r₂ m) : L4Data M m :=
  fun q ↦
    if h1 : q.val < m then
      encodeWeight M (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop
        (s.s₁.1.1.orderEmbOfFin s.s₁.2.1 ⟨q.val, h1⟩), c.z))
    else if h2 : q.val = m then 0
    else if h3 : q.val < 2 * m + 1 then
      encodeWeight M (G.weight (c.R₂.val.orderEmbOfFin c.R₂.prop
        (s.s₂.1.1.orderEmbOfFin s.s₂.2.1 ⟨q.val - (m + 1), by omega⟩), c.z))
    else 0

theorem l4DataOf_left {n M r₁ r₂ m : ℕ} (G : WeightedGraph n M) (c : L4Ctrl n M r₁ r₂)
    (s : L4WalkPair r₁ r₂ m) (j₁ : Fin m) :
    l4DataOf G c s ⟨j₁.val, by omega⟩ =
      encodeWeight M (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop
        (s.s₁.1.1.orderEmbOfFin s.s₁.2.1 j₁), c.z)) := by
  simp [l4DataOf, j₁.isLt]

theorem l4DataOf_right {n M r₁ r₂ m : ℕ} (G : WeightedGraph n M) (c : L4Ctrl n M r₁ r₂)
    (s : L4WalkPair r₁ r₂ m) (j₂ : Fin m) :
    l4DataOf G c s ⟨m + 1 + j₂.val, by omega⟩ =
      encodeWeight M (G.weight (c.R₂.val.orderEmbOfFin c.R₂.prop
        (s.s₂.1.1.orderEmbOfFin s.s₂.2.1 j₂), c.z)) := by
  have h1 : ¬ (m + 1 + j₂.val < m) := by omega
  have h2 : ¬ (m + 1 + j₂.val = m) := by omega
  have h3 : m + 1 + j₂.val < 2 * m + 1 := by omega
  have hsub : m + 1 + j₂.val - (m + 1) = j₂.val := by omega
  simp [l4DataOf, h1, h2, h3, hsub]

/-- Isometric embedding attaching exact Layer-4 data `l4DataOf G c s` to walk states `s` at oracle
index `(0, 0)` and answer register `0`. -/
noncomputable def l4DataEmbed {n M r₁ r₂ m : ℕ} (hn : 0 < n) (G : WeightedGraph n M)
    (c : L4Ctrl n M r₁ r₂) :
    EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m) →ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) where
  toFun φ :=
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    ∑ s : L4WalkPair r₁ r₂ m,
      φ (s.s₁, s.s₂) • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s))
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]
  norm_map' φ := by
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    have hsq : ‖∑ s : L4WalkPair r₁ r₂ m,
        φ (s.s₁, s.s₂) • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s))‖ ^ 2 =
        ‖φ‖ ^ 2 := by
      have hC : ⟪∑ s : L4WalkPair r₁ r₂ m,
            φ (s.s₁, s.s₂) • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s)),
          ∑ s : L4WalkPair r₁ r₂ m,
            φ (s.s₁, s.s₂) • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s))⟫_ℂ =
          ⟪φ, φ⟫_ℂ := by
        rw [sum_inner, PiLp.inner_apply]
        have hsum : (∑ s : L4WalkPair r₁ r₂ m,
            ⟪φ (s.s₁, s.s₂) • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s)),
              ∑ s' : L4WalkPair r₁ r₂ m,
                φ (s'.s₁, s'.s₂) • ket (zeroIdx, (0 : WeightBits M), (s', l4DataOf G c s'))⟫_ℂ) =
            ∑ s : L4WalkPair r₁ r₂ m, ⟪φ (s.s₁, s.s₂), φ (s.s₁, s.s₂)⟫_ℂ := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single s]
          · rw [inner_smul_left, inner_smul_right, inner_ket_self]
            simp [Complex.conj_mul']
          · intro s' _ hs'
            rw [inner_smul_left, inner_smul_right, inner_ket_ne]
            · simp
            · intro hEq; exact hs' (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1.symm
          · intro hs; exact absurd (Finset.mem_univ s) hs
        rw [hsum]
        exact Fintype.sum_equiv (L4WalkPair.equivProd r₁ r₂ m) _ _ (fun _ ↦ rfl)
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hC
      exact_mod_cast hC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Layer-4 setup `QProg` (`2 * m` queries): prepares uniform superposition over `s : L4WalkPair`
and loads `l4DataOf G c s` into the `2 m` non-ancilla slots. -/
noncomputable def l4SetupProg {n M r₁ r₂ m : ℕ} (hr₁ : m < r₁) (hr₂ : m < r₂)
    (c : L4Ctrl n M r₁ r₂) : QProg (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) :=
  let U_init := liftWalkUnitary (ι := Fin n × Fin n) (V := WeightBits M) (B := L4Data M m)
    (unitaryMapUnit (ket (⟨defaultVWState hr₁, defaultVWState hr₂⟩ : L4WalkPair r₁ r₂ m))
      (uniformState Finset.univ))
  let slot : Fin (2 * m) → L4WalkPair r₁ r₂ m → Fin (2 * m + 2) :=
    fun i _ ↦ if i.val < m then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  let addr : Fin (2 * m) → L4WalkPair r₁ r₂ m → Fin n × Fin n :=
    fun i s ↦
      if h : i.val < m then
        (c.R₁.val.orderEmbOfFin c.R₁.prop (s.s₁.1.1.orderEmbOfFin s.s₁.2.1 ⟨i.val, h⟩), c.z)
      else
        (c.R₂.val.orderEmbOfFin c.R₂.prop
          (s.s₂.1.1.orderEmbOfFin s.s₂.2.1 ⟨i.val - m, by omega⟩), c.z)
  (queryTableSeq (M := M) (2 * m) slot addr).comp (QProg.ofUnitary U_init)

@[simp] theorem queries_l4SetupProg {n M r₁ r₂ m : ℕ} (hr₁ : m < r₁) (hr₂ : m < r₂)
    (c : L4Ctrl n M r₁ r₂) : (l4SetupProg hr₁ hr₂ c).queries = 2 * m := by
  simp [l4SetupProg]

private theorem eval_l4SetupProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (G : WeightedGraph n M) (c : L4Ctrl n M r₁ r₂) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    (l4SetupProg hr₁ hr₂ c).eval (weightOracleStep M) G.weight
        (ket (zeroIdx, (0 : WeightBits M), l4DefaultWork (M := M) hr₁ hr₂)) =
      l4DataEmbed hn G c (uniformState Finset.univ) := by
  intro zeroIdx
  rw [l4SetupProg, QProg.eval_comp, QProg.eval_ofUnitary, LinearIsometryEquiv.trans_apply]
  have hket_eq : ket (zeroIdx, (0 : WeightBits M), l4DefaultWork (M := M) hr₁ hr₂) =
      ∑ s : L4WalkPair r₁ r₂ m,
        (ket (⟨defaultVWState hr₁, defaultVWState hr₂⟩ : L4WalkPair r₁ r₂ m) s) •
          ket (zeroIdx, (0 : WeightBits M), (s, (0 : L4Data M m))) := by
    rw [Finset.sum_eq_single (⟨defaultVWState hr₁, defaultVWState hr₂⟩ : L4WalkPair r₁ r₂ m)]
    · simp [ket_apply, l4DefaultWork]
    · intro s _ hs; simp [ket_apply, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnorm_unif : ‖uniformState (Finset.univ : Finset (L4WalkPair r₁ r₂ m))‖ = 1 :=
    norm_uniformState ⟨⟨defaultVWState hr₁, defaultVWState hr₂⟩, Finset.mem_univ _⟩
  rw [hket_eq, liftWalkUnitary_ket_sum,
    unitaryMapUnit_apply (norm_ket _) hnorm_unif, map_sum]
  change ∑ s, _ = ∑ s, _
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcard_eq : (Finset.univ : Finset (L4WalkPair r₁ r₂ m)).card =
      (Finset.univ : Finset (VertexWalkState r₁ m × VertexWalkState r₂ m)).card := by
    simp only [Finset.card_univ]
    exact Fintype.card_congr (L4WalkPair.equivProd r₁ r₂ m)
  have hunif_eq : uniformState (Finset.univ : Finset (L4WalkPair r₁ r₂ m)) s =
      uniformState (Finset.univ : Finset (VertexWalkState r₁ m × VertexWalkState r₂ m))
        (s.s₁, s.s₂) := by
    simp [uniformState_apply, hcard_eq]
  rw [hunif_eq, map_smul, eval_queryTableSeq_ket_zero hn]
  congr 1
  refine congrArg ket (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun q ↦ ?_))))
  dsimp only
  have hinj : Function.Injective (fun i : Fin (2 * m) ↦
      (if i.val < m then (⟨i.val, by omega⟩ : Fin (2 * m + 2)) else ⟨i.val + 1, by omega⟩)) := by
    intro i j hij
    apply Fin.ext
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;>
      simp only [hi, hj, ↓reduceIte, Fin.mk.injEq] at hij <;> omega
  rw [tableSeqUpdate_apply_of_injective G.weight s (2 * m) _ _ hinj 0 q]
  simp only [Pi.zero_apply, zero_add]
  unfold l4DataOf
  by_cases h1 : q.val < m
  · have hex : ∃ i : Fin (2 * m),
        (if i.val < m then (⟨i.val, by omega⟩ : Fin (2 * m + 2)) else ⟨i.val + 1, by omega⟩) = q :=
      ⟨⟨q.val, by omega⟩, by simp [h1]⟩
    simp only [h1, ↓reduceDIte, hex]
    have hch : hex.choose = ⟨q.val, by omega⟩ := hinj (by
      dsimp only; rw [hex.choose_spec]; simp [h1])
    simp [hch, h1]
  · by_cases h2 : q.val = m
    · have hnot : ¬ ∃ i : Fin (2 * m),
          (if i.val < m then (⟨i.val, by omega⟩ : Fin (2 * m + 2)) else ⟨i.val + 1, by omega⟩) =
            q := by
        rintro ⟨i, hi⟩
        by_cases hlt : i.val < m <;> simp only [hlt, ↓reduceIte] at hi <;>
          have := congrArg Fin.val hi <;> dsimp only at this <;> omega
      simp [h2, hnot]
    · by_cases h3 : q.val < 2 * m + 1
      · have hex : ∃ i : Fin (2 * m),
            (if i.val < m then (⟨i.val, by omega⟩ : Fin (2 * m + 2)) else ⟨i.val + 1, by omega⟩) =
              q := ⟨⟨q.val - 1, by omega⟩, by
                have hge : ¬ (q.val - 1 < m) := by omega
                simp only [hge, ↓reduceIte]; apply Fin.ext; dsimp only; omega⟩
        simp only [h1, h2, h3, ↓reduceDIte, hex]
        have hch : hex.choose = ⟨q.val - 1, by omega⟩ := hinj (by
          dsimp only; rw [hex.choose_spec]
          have hge : ¬ (q.val - 1 < m) := by omega
          simp only [hge, ↓reduceIte]; apply Fin.ext; dsimp only; omega)
        have hge : ¬ (q.val - 1 < m) := by omega
        simp only [hch, hge, ↓reduceDIte]
        congr 5; apply Fin.ext; dsimp only; omega
      · have hnot : ¬ ∃ i : Fin (2 * m),
            (if i.val < m then (⟨i.val, by omega⟩ : Fin (2 * m + 2)) else ⟨i.val + 1, by omega⟩) =
              q := by
          rintro ⟨i, hi⟩
          by_cases hlt : i.val < m <;> simp only [hlt, ↓reduceIte] at hi <;>
            have := congrArg Fin.val hi <;> dsimp only at this <;> omega
        simp [h1, h2, h3, hnot]

/-- 2-query subprogram XORing `(R₁[z₁], z)` into slot `m` and `(R₂[z₂], z)` into slot `2 m + 1`. -/
noncomputable def l4QueryZProg {n M r₁ r₂ m : ℕ} (c : L4Ctrl n M r₁ r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) :=
  let slot : Fin 2 → L4WalkPair r₁ r₂ m → Fin (2 * m + 2) :=
    fun i _ ↦ if i.val = 0 then ⟨m, by omega⟩ else ⟨2 * m + 1, by omega⟩
  let addr : Fin 2 → L4WalkPair r₁ r₂ m → Fin n × Fin n :=
    fun i s ↦
      if i.val = 0 then (c.R₁.val.orderEmbOfFin c.R₁.prop s.s₁.1.2, c.z)
      else (c.R₂.val.orderEmbOfFin c.R₂.prop s.s₂.1.2, c.z)
  queryTableSeq (M := M) 2 slot addr

@[simp] theorem queries_l4QueryZProg {n M r₁ r₂ m : ℕ} (c : L4Ctrl n M r₁ r₂) :
    (l4QueryZProg (m := m) c).queries = 2 := by
  simp [l4QueryZProg]

/-- Concrete 4-query Layer-4 walk step `W₄ = Q† ∘ Π_B† ∘ U_B ∘ Π_B ∘ Q ∘ U_A`. -/
noncomputable def l4WalkStepProg {n M r₁ r₂ m : ℕ} (c : L4Ctrl n M r₁ r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) :=
  let U_A := liftWalkUnitary (ι := Fin n × Fin n) (V := WeightBits M) (B := L4Data M m)
    (phaseShift (l4PairSubA r₁ r₂ m) Real.pi)
  let U_B := liftWalkUnitary (ι := Fin n × Fin n) (V := WeightBits M) (B := L4Data M m)
    (phaseShift (l4PairSubB r₁ r₂ m) Real.pi)
  let PiB := l4SortBUnitary n M r₁ r₂ m
  (l4QueryZProg c).symm.comp ((QProg.ofUnitary (PiB.trans (U_B.trans PiB.symm))).comp
    ((l4QueryZProg c).comp (QProg.ofUnitary U_A)))

@[simp] theorem queries_l4WalkStepProg {n M r₁ r₂ m : ℕ} (c : L4Ctrl n M r₁ r₂) :
    (l4WalkStepProg (m := m) c).queries = 4 := by
  simp [l4WalkStepProg]

private theorem l4DataOf_eq_of_sets {n M r₁ r₂ m : ℕ} (G : WeightedGraph n M) (c : L4Ctrl n M r₁ r₂)
    {s s' : L4WalkPair r₁ r₂ m}
    (h1 : s.s₁.1.1 = s'.s₁.1.1) (h2 : s.s₂.1.1 = s'.s₂.1.1) :
    l4DataOf G c s = l4DataOf G c s' := by
  funext q
  unfold l4DataOf
  have ho1 : ∀ j : Fin m, s.s₁.1.1.orderEmbOfFin s.s₁.2.1 j =
      s'.s₁.1.1.orderEmbOfFin s'.s₁.2.1 j :=
    fun j ↦ by
      rcases s with ⟨⟨⟨S₁, y₁⟩, hS₁, hy₁⟩, s₂⟩
      rcases s' with ⟨⟨⟨S₁', y₁'⟩, hS₁', hy₁'⟩, s₂'⟩
      dsimp only at h1; subst h1; rfl
  have ho2 : ∀ j : Fin m, s.s₂.1.1.orderEmbOfFin s.s₂.2.1 j =
      s'.s₂.1.1.orderEmbOfFin s'.s₂.2.1 j :=
    fun j ↦ by
      rcases s with ⟨s₁, ⟨⟨S₂, y₂⟩, hS₂, hy₂⟩⟩
      rcases s' with ⟨s₁', ⟨⟨S₂', y₂'⟩, hS₂', hy₂'⟩⟩
      dsimp only at h2; subst h2; rfl
  split_ifs <;> simp [ho1, ho2]

private def l4SortedDataOf {n M r₁ r₂ m : ℕ} (G : WeightedGraph n M) (c : L4Ctrl n M r₁ r₂)
    (T₁ : SubsetCard r₁ (m + 1)) (T₂ : SubsetCard r₂ (m + 1)) : L4Data M m :=
  fun q ↦
    if h : q.val < m + 1 then
      encodeWeight M (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop
        (T₁.1.orderEmbOfFin T₁.2 ⟨q.val, h⟩), c.z))
    else
      encodeWeight M (G.weight (c.R₂.val.orderEmbOfFin c.R₂.prop
        (T₂.1.orderEmbOfFin T₂.2 ⟨q.val - (m + 1), by have := q.isLt; omega⟩), c.z))

private theorem l4_step_data_eq {n M r₁ r₂ m : ℕ} (hn : 0 < n) (G : WeightedGraph n M)
    (c : L4Ctrl n M r₁ r₂) (s : L4WalkPair r₁ r₂ m) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let T₁ : SubsetCard r₁ (m + 1) :=
      ⟨insert s.s₁.1.2 s.s₁.1.1, by rw [Finset.card_insert_of_notMem s.s₁.2.2, s.s₁.2.1]⟩
    let T₂ : SubsetCard r₂ (m + 1) :=
      ⟨insert s.s₂.1.2 s.s₂.1.1, by rw [Finset.card_insert_of_notMem s.s₂.2.2, s.s₂.2.1]⟩
    l4SortBUnitary n M r₁ r₂ m
        ((l4QueryZProg (m := m) c).eval (weightOracleStep M) G.weight
          (ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s)))) =
      ket (zeroIdx, (0 : WeightBits M), (s, l4SortedDataOf G c T₁ T₂)) := by
  intro zeroIdx T₁ T₂
  rw [l4QueryZProg, eval_queryTableSeq_ket_zero hn]
  have hpi : ∀ (w : L4Work M r₁ r₂ m),
      l4SortBUnitary n M r₁ r₂ m (ket (zeroIdx, (0 : WeightBits M), w)) =
        ket (zeroIdx, (0 : WeightBits M), l4SortBPerm w) := fun w ↦ by
    ext ⟨i, v, w'⟩
    change (ket (zeroIdx, (0 : WeightBits M), w)).ofLp (i, v, l4SortBPerm.symm w') = _
    simp only [ket_apply, Prod.mk.injEq]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨rfl, rfl, hw⟩; exact ⟨rfl, rfl, by rw [← hw, Equiv.apply_symm_apply]⟩
    · rintro ⟨rfl, rfl, hw⟩; exact ⟨rfl, rfl, by rw [hw, Equiv.symm_apply_apply]⟩
  rw [hpi]
  congr 3
  refine Prod.ext rfl (funext fun q ↦ ?_)
  have htbl : ∀ r : Fin (2 * m + 2),
      tableSeqUpdate G.weight s 2
        (fun i _ ↦ if i.val = 0 then (⟨m, by omega⟩ : Fin (2 * m + 2)) else ⟨2 * m + 1, by omega⟩)
        (fun i s ↦ if i.val = 0 then (c.R₁.val.orderEmbOfFin c.R₁.prop s.s₁.1.2, c.z)
          else (c.R₂.val.orderEmbOfFin c.R₂.prop s.s₂.1.2, c.z))
        (l4DataOf G c s) r =
      if h1 : r.val < m then
        encodeWeight M (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop
          (s.s₁.1.1.orderEmbOfFin s.s₁.2.1 ⟨r.val, h1⟩), c.z))
      else if h2 : r.val = m then
        encodeWeight M (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop s.s₁.1.2, c.z))
      else if h3 : r.val < 2 * m + 1 then
        encodeWeight M (G.weight (c.R₂.val.orderEmbOfFin c.R₂.prop
          (s.s₂.1.1.orderEmbOfFin s.s₂.2.1 ⟨r.val - (m + 1), by omega⟩), c.z))
      else
        encodeWeight M (G.weight (c.R₂.val.orderEmbOfFin c.R₂.prop s.s₂.1.2, c.z)) := fun r ↦ by
    have hinj : Function.Injective (fun i : Fin 2 ↦
        if i.val = 0 then (⟨m, by omega⟩ : Fin (2 * m + 2)) else ⟨2 * m + 1, by omega⟩) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp only [one_ne_zero, ↓reduceIte, Fin.mk.injEq] at hij ⊢ <;>
        omega
    rw [tableSeqUpdate_apply_of_injective G.weight s 2 _ _ hinj]
    by_cases h1 : r.val < m
    · have hnot : ¬ ∃ i : Fin 2,
          (if i.val = 0 then (⟨m, by omega⟩ : Fin (2 * m + 2))
            else ⟨2 * m + 1, by omega⟩) = r := by
        rintro ⟨i, hi⟩
        fin_cases i <;> simp only [one_ne_zero, ↓reduceIte] at hi <;>
          have := congrArg Fin.val hi <;> dsimp only at this <;> omega
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      unfold l4DataOf; simp only [h1, ↓reduceDIte]
    · by_cases h2 : r.val = m
      · have hex : ∃ i : Fin 2,
            (if i.val = 0 then (⟨m, by omega⟩ : Fin (2 * m + 2))
              else ⟨2 * m + 1, by omega⟩) = r :=
          ⟨0, by apply Fin.ext; simp [h2]⟩
        have hch : hex.choose = 0 := hinj (by
          dsimp only; rw [hex.choose_spec]; apply Fin.ext; simp [h2])
        rw [dite_eq_left_of_eq_true (eq_true hex), hch]
        unfold l4DataOf
        simp only [h2, lt_self_iff_false, ↓reduceDIte, Fin.val_zero, ↓reduceIte, zero_add]
      · by_cases h3 : r.val < 2 * m + 1
        · have hnot : ¬ ∃ i : Fin 2,
              (if i.val = 0 then (⟨m, by omega⟩ : Fin (2 * m + 2))
                else ⟨2 * m + 1, by omega⟩) = r := by
            rintro ⟨i, hi⟩
            fin_cases i <;> simp only [one_ne_zero, ↓reduceIte] at hi <;>
              have := congrArg Fin.val hi <;> dsimp only at this <;> omega
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          unfold l4DataOf; simp only [h1, h2, h3, ↓reduceDIte]
        · have hrm : r.val = 2 * m + 1 := by omega
          have hex : ∃ i : Fin 2,
              (if i.val = 0 then (⟨m, by omega⟩ : Fin (2 * m + 2))
                else ⟨2 * m + 1, by omega⟩) = r :=
            ⟨1, by apply Fin.ext; simp [hrm]⟩
          have hch : hex.choose = 1 := hinj (by
            dsimp only; rw [hex.choose_spec]; apply Fin.ext; simp [hrm])
          rw [dite_eq_left_of_eq_true (eq_true hex), hch]
          unfold l4DataOf
          simp only [h1, h2, h3, ↓reduceDIte, Fin.val_one, one_ne_zero, ↓reduceIte, zero_add]
  dsimp only [l4SortBPerm, Equiv.coe_fn_mk, l4SortedDataOf]
  by_cases hq : q.val < m + 1
  · simp only [hq, ↓reduceDIte, htbl]
    set j := (vwInsertPerm s.s₁).symm ⟨q.val, hq⟩ with hj_def
    have hj : (if h : j.val < m then s.s₁.1.1.orderEmbOfFin s.s₁.2.1 ⟨j.val, h⟩ else s.s₁.1.2) =
        T₁.1.orderEmbOfFin T₁.2 ⟨q.val, hq⟩ := by
      rw [hj_def]; exact vwInsertPerm_symm_elem s.s₁ ⟨q.val, hq⟩
    simp_rw [← hj_def]
    by_cases hjm : j.val < m
    · simp only [hjm, ↓reduceDIte] at hj ⊢; rw [hj]
    · have hjeq : j.val = m := by omega
      simp only [hjm, ↓reduceDIte] at hj
      simp only [hjeq, lt_self_iff_false, ↓reduceDIte]; rw [hj]
  · simp only [hq, ↓reduceDIte, htbl]
    set j := (vwInsertPerm s.s₂).symm ⟨q.val - (m + 1), by omega⟩ with hj_def
    have hj : (if h : j.val < m then s.s₂.1.1.orderEmbOfFin s.s₂.2.1 ⟨j.val, h⟩ else s.s₂.1.2) =
        T₂.1.orderEmbOfFin T₂.2 ⟨q.val - (m + 1), by omega⟩ := by
      rw [hj_def]; exact vwInsertPerm_symm_elem s.s₂ ⟨q.val - (m + 1), by omega⟩
    simp_rw [← hj_def]
    have hge1 : ¬ (m + 1 + j.val < m) := by omega
    have hge2 : ¬ (m + 1 + j.val = m) := by omega
    by_cases hjm : j.val < m
    · have hlt3 : m + 1 + j.val < 2 * m + 1 := by omega
      simp only [hjm, ↓reduceDIte] at hj
      simp only [hge1, hge2, hlt3, ↓reduceDIte]
      have hsub : m + 1 + j.val - (m + 1) = j.val := by omega
      simp only [hsub]; rw [hj]
    · have hge3 : ¬ (m + 1 + j.val < 2 * m + 1) := by omega
      simp only [hjm, ↓reduceDIte] at hj
      simp only [hge1, hge2, hge3, ↓reduceDIte]; rw [hj]

private theorem eval_l4WalkStepProg_embed {n M r₁ r₂ m : ℕ} (hn : 0 < n) (G : WeightedGraph n M)
    (c : L4Ctrl n M r₁ r₂) (φ : EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m)) :
    (l4WalkStepProg (m := m) c).eval (weightOracleStep M) G.weight (l4DataEmbed hn G c φ) =
      l4DataEmbed hn G c
        (phaseShift (l4ProdSubB r₁ r₂ m) Real.pi (phaseShift (l4ProdSubA r₁ r₂ m) Real.pi φ)) := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  set fiberA : L4WalkPair r₁ r₂ m → SubsetCard r₁ m × SubsetCard r₂ m :=
    fun s ↦ (⟨s.s₁.1.1, s.s₁.2.1⟩, ⟨s.s₂.1.1, s.s₂.2.1⟩)
  set fiberB : L4WalkPair r₁ r₂ m → SubsetCard r₁ (m + 1) × SubsetCard r₂ (m + 1) :=
    fun s ↦ (⟨insert s.s₁.1.2 s.s₁.1.1, by rw [Finset.card_insert_of_notMem s.s₁.2.2, s.s₁.2.1]⟩,
      ⟨insert s.s₂.1.2 s.s₂.1.1, by rw [Finset.card_insert_of_notMem s.s₂.2.2, s.s₂.2.1]⟩)
  have hSubA : l4PairSubA r₁ r₂ m = (l4ProdSubA r₁ r₂ m).map (l4PairIso r₁ r₂ m).toLinearMap := by
    rw [l4PairSubA, map_l4ProdSubA]; rfl
  have hSubB : l4PairSubB r₁ r₂ m = (l4ProdSubB r₁ r₂ m).map (l4PairIso r₁ r₂ m).toLinearMap := by
    rw [l4PairSubB, map_l4ProdSubB]; rfl
  have hUA := liftWalkUnitary_phaseShift_fiber (ι := Fin n × Fin n) (V := WeightBits M)
    (B := L4Data M m) fiberA
    (fun p ↦ l4PairIso r₁ r₂ m (prodTensor (vertexWalkPhiA r₁ m p.1.1) (vertexWalkPhiA r₂ m p.2.1)))
    (fun p s hne ↦ by
      change (prodTensor (vertexWalkPhiA r₁ m p.1.1) (vertexWalkPhiA r₂ m p.2.1)) (s.s₁, s.s₂) = 0
      simp only [prodTensor_apply, vertexWalkPhiA_apply]
      by_cases h1 : s.s₁.1.1 = p.1.1
      · have h2 : s.s₂.1.1 ≠ p.2.1 := fun h2 ↦
          hne (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
        simp [h2]
      · simp [h1])
    (l4DataOf G c)
    (fun s₁ s₂ hEq ↦ l4DataOf_eq_of_sets G c
      (congrArg (fun p ↦ p.1.1) hEq) (congrArg (fun p ↦ p.2.1) hEq))
    Real.pi zeroIdx (0 : WeightBits M) (l4PairIso r₁ r₂ m φ)
  set φ₁ := phaseShift (l4PairSubA r₁ r₂ m) Real.pi (l4PairIso r₁ r₂ m φ)
  have hφ₁_eq : φ₁ = l4PairIso r₁ r₂ m (phaseShift (l4ProdSubA r₁ r₂ m) Real.pi φ) := by
    dsimp only [φ₁]; rw [hSubA, phaseShift_map_equiv]
  have hUB := liftWalkUnitary_phaseShift_fiber (ι := Fin n × Fin n) (V := WeightBits M)
    (B := L4Data M m) fiberB
    (fun p ↦ l4PairIso r₁ r₂ m (prodTensor (vertexWalkPhiB r₁ m p.1.1) (vertexWalkPhiB r₂ m p.2.1)))
    (fun p s hne ↦ by
      change (prodTensor (vertexWalkPhiB r₁ m p.1.1) (vertexWalkPhiB r₂ m p.2.1)) (s.s₁, s.s₂) = 0
      simp only [prodTensor_apply, vertexWalkPhiB_apply]
      by_cases h1 : insert s.s₁.1.2 s.s₁.1.1 = p.1.1
      · have h2 : insert s.s₂.1.2 s.s₂.1.1 ≠ p.2.1 := fun h2 ↦
          hne (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
        simp [h2]
      · simp [h1])
    (fun s ↦ l4SortedDataOf G c (fiberB s).1 (fiberB s).2)
    (fun s₁ s₂ hEq ↦ by rw [hEq])
    Real.pi zeroIdx (0 : WeightBits M) φ₁
  have hφ₂_eq : phaseShift (l4PairSubB r₁ r₂ m) Real.pi φ₁ =
      l4PairIso r₁ r₂ m (phaseShift (l4ProdSubB r₁ r₂ m) Real.pi
        (phaseShift (l4ProdSubA r₁ r₂ m) Real.pi φ)) := by
    rw [hφ₁_eq, hSubB, phaseShift_map_equiv]
  rw [l4WalkStepProg, QProg.eval_comp, QProg.eval_comp, QProg.eval_comp, QProg.eval_ofUnitary,
    QProg.eval_ofUnitary, QProg.eval_symm _ _ (weightOracleStep_symm M),
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  change ((l4QueryZProg (m := m) c).eval (weightOracleStep M) G.weight).symm
      ((l4SortBUnitary n M r₁ r₂ m).symm
        (liftWalkUnitary (phaseShift (l4PairSubB r₁ r₂ m) Real.pi)
          (l4SortBUnitary n M r₁ r₂ m
            ((l4QueryZProg (m := m) c).eval (weightOracleStep M) G.weight
              (liftWalkUnitary (phaseShift (l4PairSubA r₁ r₂ m) Real.pi)
                (∑ s : L4WalkPair r₁ r₂ m,
                  (l4PairIso r₁ r₂ m φ) s •
                    ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s)))))))) = _
  rw [show Submodule.span ℂ (Set.range fun p : SubsetCard r₁ m × SubsetCard r₂ m ↦
      l4PairIso r₁ r₂ m (prodTensor (vertexWalkPhiA r₁ m p.1.1) (vertexWalkPhiA r₂ m p.2.1))) =
      l4PairSubA r₁ r₂ m from rfl] at hUA
  rw [show Submodule.span ℂ (Set.range fun p : SubsetCard r₁ (m + 1) × SubsetCard r₂ (m + 1) ↦
      l4PairIso r₁ r₂ m (prodTensor (vertexWalkPhiB r₁ m p.1.1) (vertexWalkPhiB r₂ m p.2.1))) =
      l4PairSubB r₁ r₂ m from rfl] at hUB
  rw [hUA, map_sum, map_sum]
  have hpush : (∑ s : L4WalkPair r₁ r₂ m,
      l4SortBUnitary n M r₁ r₂ m
        ((l4QueryZProg (m := m) c).eval (weightOracleStep M) G.weight
          (φ₁ s • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s))))) =
      ∑ s : L4WalkPair r₁ r₂ m, φ₁ s • ket (zeroIdx, (0 : WeightBits M),
        (s, l4SortedDataOf G c (fiberB s).1 (fiberB s).2)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, map_smul, l4_step_data_eq hn G c s]
  rw [hpush, hUB, hφ₂_eq, map_sum, map_sum]
  change ∑ s : L4WalkPair r₁ r₂ m, _ = ∑ s : L4WalkPair r₁ r₂ m, _
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, ← l4_step_data_eq hn G c s, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

/-! ### 2. Layer-4 Checking Predicate, Lemma 4 Exact Boosting (`k₄ = 2`) -/

/-- Decidable Layer-4 checking predicate (`0` queries): checks whether the stored weights
`G₁₂`, `g(S₁, z)`, and `g(S₂, z)` contain a pair `(S₁[j₁], S₂[j₂])` summing to `d (mod M)`. -/
@[expose] def l4MarkedPred {n M r₁ r₂ m : ℕ} (d : Fin M) (c : L4Ctrl n M r₁ r₂)
    (w : L4Work M r₁ r₂ m) : Prop :=
  ∃ j₁ : Fin m, ∃ j₂ : Fin m,
    (decodeWeight M (c.G₁₂ (finProdFinEquiv
        (w.1.s₁.1.1.orderEmbOfFin w.1.s₁.2.1 j₁, w.1.s₂.1.1.orderEmbOfFin w.1.s₂.2.1 j₂))) +
      decodeWeight M (w.2 ⟨j₁.1, by omega⟩) +
      decodeWeight M (w.2 ⟨m + 1 + j₂.1, by omega⟩)) % M = d.val

instance {n M r₁ r₂ m : ℕ} (d : Fin M) (c : L4Ctrl n M r₁ r₂) :
    DecidablePred (l4MarkedPred (m := m) d c) :=
  fun _ ↦ inferInstanceAs (Decidable (∃ _ : Fin m, ∃ _ : Fin m, _))

/-- Validity of a Layer-4 classical fiber `c = (R₁, R₂, G₁₂, z)` relative to `G`. -/
@[expose] def L4FiberValid {n M r₁ r₂ : ℕ} (G : WeightedGraph n M) (c : L4Ctrl n M r₁ r₂) : Prop :=
  Disjoint c.R₁.val c.R₂.val ∧ c.z ∉ c.R₁.val ∧ c.z ∉ c.R₂.val ∧
    c.G₁₂ = dataMatrix G c.R₁ c.R₂

/-- A valid Layer-4 fiber has a unique marked triangle edge at `(i₁, i₂) : Fin r₁ × Fin r₂`. -/
@[expose] def L4FiberUniqueMarked {n M r₁ r₂ : ℕ} (G : WeightedGraph n M) (d : Fin M)
    (c : L4Ctrl n M r₁ r₂) (i₁ : Fin r₁) (i₂ : Fin r₂) : Prop :=
  ∀ j₁ : Fin r₁, ∀ j₂ : Fin r₂,
    IsTargetTriangle G d {c.R₁.val.orderEmbOfFin c.R₁.prop j₁,
      c.R₂.val.orderEmbOfFin c.R₂.prop j₂, c.z} ↔ j₁ = i₁ ∧ j₂ = i₂

/-- A valid Layer-4 fiber contains no target triangle edge paired with `c.z`. -/
@[expose] def L4FiberUnmarked {n M r₁ r₂ : ℕ} (G : WeightedGraph n M) (d : Fin M)
    (c : L4Ctrl n M r₁ r₂) : Prop :=
  ∀ j₁ : Fin r₁, ∀ j₂ : Fin r₂,
    ¬ IsTargetTriangle G d {c.R₁.val.orderEmbOfFin c.R₁.prop j₁,
      c.R₂.val.orderEmbOfFin c.R₂.prop j₂, c.z}

private theorem l4MarkedPred_iff_target {n M r₁ r₂ m : ℕ} (G : WeightedGraph n M) (d : Fin M)
    {c : L4Ctrl n M r₁ r₂} (hval : L4FiberValid G c) (s : L4WalkPair r₁ r₂ m) :
    l4MarkedPred d c (s, l4DataOf G c s) ↔
      ∃ i₁ ∈ s.s₁.1.1, ∃ i₂ ∈ s.s₂.1.1,
        IsTargetTriangle G d {c.R₁.val.orderEmbOfFin c.R₁.prop i₁,
          c.R₂.val.orderEmbOfFin c.R₂.prop i₂, c.z} := by
  have hsum_iff : ∀ (i₁ : Fin r₁) (i₂ : Fin r₂),
      ((G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop i₁,
          c.R₂.val.orderEmbOfFin c.R₂.prop i₂)).val +
        (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop i₁, c.z)).val +
        (G.weight (c.R₂.val.orderEmbOfFin c.R₂.prop i₂, c.z)).val) % M = d.val ↔
        IsTargetTriangle G d {c.R₁.val.orderEmbOfFin c.R₁.prop i₁,
          c.R₂.val.orderEmbOfFin c.R₂.prop i₂, c.z} := by
    intro i₁ i₂
    set a := c.R₁.val.orderEmbOfFin c.R₁.prop i₁
    set b := c.R₂.val.orderEmbOfFin c.R₂.prop i₂
    have ha : a ∈ c.R₁.val := Finset.orderEmbOfFin_mem c.R₁.val c.R₁.prop i₁
    have hb : b ∈ c.R₂.val := Finset.orderEmbOfFin_mem c.R₂.val c.R₂.prop i₂
    have hab : a ≠ b := fun hEq ↦ Finset.disjoint_left.mp hval.1 ha (hEq ▸ hb)
    have haz : a ≠ c.z := fun hEq ↦ hval.2.1 (hEq ▸ ha)
    have hbz : b ≠ c.z := fun hEq ↦ hval.2.2.1 (hEq ▸ hb)
    have hsymm : (G.weight (a, c.z)).val = (G.weight (c.z, a)).val :=
      congrArg Fin.val (G.symm a c.z)
    have hadd : (G.weight (a, b)).val + (G.weight (a, c.z)).val + (G.weight (b, c.z)).val =
        (G.weight (a, b)).val + (G.weight (b, c.z)).val + (G.weight (c.z, a)).val := by
      omega
    rw [hadd]
    exact (isTargetTriangle_triple_iff G d hab hbz haz.symm).symm
  unfold l4MarkedPred
  constructor
  · rintro ⟨j₁, j₂, hj⟩
    set i₁ := s.s₁.1.1.orderEmbOfFin s.s₁.2.1 j₁
    set i₂ := s.s₂.1.1.orderEmbOfFin s.s₂.2.1 j₂
    refine ⟨i₁, Finset.orderEmbOfFin_mem s.s₁.1.1 s.s₁.2.1 j₁,
      i₂, Finset.orderEmbOfFin_mem s.s₂.1.1 s.s₂.2.1 j₂, ?_⟩
    rw [← hsum_iff i₁ i₂]
    have h1 : decodeWeight M (c.G₁₂ (finProdFinEquiv (i₁, i₂))) =
        (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop i₁,
          c.R₂.val.orderEmbOfFin c.R₂.prop i₂)).val := by
      rw [hval.2.2.2, dataMatrix_finProdFinEquiv, decodeWeight_encodeWeight]
    have h2 : decodeWeight M (l4DataOf G c s ⟨j₁.1, by omega⟩) =
        (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop i₁, c.z)).val := by
      simp [l4DataOf, j₁.isLt, decodeWeight_encodeWeight, i₁]
    have h3 : decodeWeight M (l4DataOf G c s ⟨m + 1 + j₂.1, by omega⟩) =
        (G.weight (c.R₂.val.orderEmbOfFin c.R₂.prop i₂, c.z)).val := by
      have hge1 : ¬ (m + 1 + j₂.1 < m) := by omega
      have hge2 : ¬ (m + 1 + j₂.1 = m) := by omega
      have hlt3 : m + 1 + j₂.1 < 2 * m + 1 := by omega
      have hsub : m + 1 + j₂.1 - (m + 1) = j₂.1 := by omega
      simp [l4DataOf, hge1, hge2, hlt3, hsub, decodeWeight_encodeWeight, i₂]
    rw [← h1, ← h2, ← h3]; exact hj
  · rintro ⟨i₁, hi₁, i₂, hi₂, htri⟩
    set j₁ := (s.s₁.1.1.orderIsoOfFin s.s₁.2.1).symm ⟨i₁, hi₁⟩
    set j₂ := (s.s₂.1.1.orderIsoOfFin s.s₂.2.1).symm ⟨i₂, hi₂⟩
    have hj₁ : s.s₁.1.1.orderEmbOfFin s.s₁.2.1 j₁ = i₁ :=
      congrArg Subtype.val ((s.s₁.1.1.orderIsoOfFin s.s₁.2.1).apply_symm_apply ⟨i₁, hi₁⟩)
    have hj₂ : s.s₂.1.1.orderEmbOfFin s.s₂.2.1 j₂ = i₂ :=
      congrArg Subtype.val ((s.s₂.1.1.orderIsoOfFin s.s₂.2.1).apply_symm_apply ⟨i₂, hi₂⟩)
    refine ⟨j₁, j₂, ?_⟩
    have h1 : decodeWeight M (c.G₁₂ (finProdFinEquiv
        (s.s₁.1.1.orderEmbOfFin s.s₁.2.1 j₁, s.s₂.1.1.orderEmbOfFin s.s₂.2.1 j₂))) =
        (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop i₁,
          c.R₂.val.orderEmbOfFin c.R₂.prop i₂)).val := by
      rw [hj₁, hj₂, hval.2.2.2, dataMatrix_finProdFinEquiv, decodeWeight_encodeWeight]
    have h2 : decodeWeight M (l4DataOf G c s ⟨j₁.1, by omega⟩) =
        (G.weight (c.R₁.val.orderEmbOfFin c.R₁.prop i₁, c.z)).val := by
      simp [l4DataOf, j₁.isLt, decodeWeight_encodeWeight, hj₁]
    have h3 : decodeWeight M (l4DataOf G c s ⟨m + 1 + j₂.1, by omega⟩) =
        (G.weight (c.R₂.val.orderEmbOfFin c.R₂.prop i₂, c.z)).val := by
      have hge1 : ¬ (m + 1 + j₂.1 < m) := by omega
      have hge2 : ¬ (m + 1 + j₂.1 = m) := by omega
      have hlt3 : m + 1 + j₂.1 < 2 * m + 1 := by omega
      have hsub : m + 1 + j₂.1 - (m + 1) = j₂.1 := by omega
      simp [l4DataOf, hge1, hge2, hlt3, hsub, decodeWeight_encodeWeight, hj₂]
    rw [h1, h2, h3]
    exact (hsum_iff i₁ i₂).mpr htri

/-- Base (unboosted) Layer-4 walk-search program `(W₄^{t₁} ∘ C₄)^{t₂} ∘ S₄`, making
`2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m` queries. -/
noncomputable def l4BaseProg {n M r₁ r₂ m : ℕ} (hr₁ : m < r₁) (hr₂ : m < r₂) (d : Fin M)
    (c : L4Ctrl n M r₁ r₂) : QProg (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) :=
  let step := ((l4WalkStepProg (m := m) c).pow (l4T1 m)).comp
    (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPred (m := m) d c) Real.pi))
  (step.pow (l4T2 r₁ r₂ m)).comp (l4SetupProg hr₁ hr₂ c)

@[simp] theorem queries_l4BaseProg {n M r₁ r₂ m : ℕ} (hr₁ : m < r₁) (hr₂ : m < r₂) (d : Fin M)
    (c : L4Ctrl n M r₁ r₂) :
    (l4BaseProg hr₁ hr₂ d c).queries = 2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m := by
  simp only [l4BaseProg, QProg.queries_comp, QProg.queries_pow, queries_l4WalkStepProg,
    QProg.queries_ofUnitary, queries_l4SetupProg]
  ring

/-- Graph-independent Layer-4 base success amplitude `p₄(r₁, r₂, m)` from Lemma 4. -/
noncomputable def l4ExactAmp (r₁ r₂ m : ℕ) : ℝ :=
  ‖⟪l4Target,
    (l4Check.trans (iterLinearIsometryEquiv (l4Walk r₁ r₂ m) (l4T1 m)))^[l4T2 r₁ r₂ m]
      (l4Init r₁ r₂ m)⟫_ℂ‖

/-- Exact Layer-4 query program `layer4FiberProg`: boosts `l4BaseProg` with constant `k₄ = 2` Long
iterations (`α₄ = longAlpha (l4ExactAmp r₁ r₂ m) 2`), totaling
`5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)` queries (always even). -/
noncomputable def layer4FiberProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (d : Fin M) (c : L4Ctrl n M r₁ r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) :=
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let φ₀ : ValueState (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) :=
    ket (zeroIdx, (0 : WeightBits M), l4DefaultWork hr₁ hr₂)
  let α₄ := longAlpha (l4ExactAmp r₁ r₂ m) 2
  QProg.longBoost (l4BaseProg hr₁ hr₂ d c)
    (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPred (m := m) d c) α₄))
    (initPhaseShift φ₀ (-α₄)) 2

@[simp] theorem queries_layer4FiberProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (d : Fin M) (c : L4Ctrl n M r₁ r₂) :
    (layer4FiberProg hn hr₁ hr₂ d c).queries =
      5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m) := by
  simp only [layer4FiberProg, QProg.queries_longBoost, queries_l4BaseProg, QProg.queries_ofUnitary]
  ring

private theorem diagPhaseUnitary_l4DataEmbed_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n)
    (G : WeightedGraph n M) (d : Fin M) {c : L4Ctrl n M r₁ r₂} {i₁ : Fin r₁} {i₂ : Fin r₂}
    (hm : 1 ≤ m) (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂)
    (hval : L4FiberValid G c) (huniq : L4FiberUniqueMarked G d c i₁ i₂)
    (v : EuclideanSpace ℂ (Fin 9)) :
    diagPhaseUnitary (l4MarkedPred (m := m) d c) Real.pi
        (l4DataEmbed hn G c (l4ProdEmbed i₁ i₂ hm hr₁ hr₂ v)) =
      l4DataEmbed hn G c (l4ProdEmbed i₁ i₂ hm hr₁ hr₂ (-(l4Check v))) := by
  have hcheck_neg : -(l4Check v) = phaseShift (ℂ ∙ l4Target) Real.pi v := by
    rw [l4Check_apply, map_neg, neg_neg]
  rw [hcheck_neg]
  have hv_sum : v = ∑ q : Fin 9, v q • EuclideanSpace.single q (1 : ℂ) := by
    ext q; rw [eucl_sum_apply, Finset.sum_eq_single q]
    · simp [EuclideanSpace.single]
    · intro q' _ hq'; simp [EuclideanSpace.single, hq']
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hbasis : ∀ q : Fin 9,
      diagPhaseUnitary (l4MarkedPred (m := m) d c) Real.pi
          (l4DataEmbed hn G c (l4ProdEmbed i₁ i₂ hm hr₁ hr₂ (EuclideanSpace.single q (1 : ℂ)))) =
        l4DataEmbed hn G c (l4ProdEmbed i₁ i₂ hm hr₁ hr₂
          (phaseShift (ℂ ∙ l4Target) Real.pi (EuclideanSpace.single q (1 : ℂ)))) := by
    intro q
    have hpred : ∀ s : L4WalkPair r₁ r₂ m,
        l4MarkedPred d c (s, l4DataOf G c s) ↔ i₁ ∈ s.s₁.1.1 ∧ i₂ ∈ s.s₂.1.1 := fun s ↦ by
      rw [l4MarkedPred_iff_target G d hval s]
      constructor
      · rintro ⟨j₁, hj₁, j₂, hj₂, htri⟩
        obtain ⟨rfl, rfl⟩ := (huniq j₁ j₂).mp htri
        exact ⟨hj₁, hj₂⟩
      · rintro ⟨h1, h2⟩
        exact ⟨i₁, h1, i₂, h2, (huniq i₁ i₂).mpr ⟨rfl, rfl⟩⟩
    have hprod_eq : l4ProdEmbed i₁ i₂ hm hr₁ hr₂ (EuclideanSpace.single q (1 : ℂ)) =
        prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
          (uniformState (l4Class1D r₂ m i₂ (l4Row q).2)) := by
      change ∑ r : Fin 9, (EuclideanSpace.single q (1 : ℂ) r) •
        prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row r).1))
          (uniformState (l4Class1D r₂ m i₂ (l4Row r).2)) = _
      rw [Finset.sum_eq_single q]
      · simp [EuclideanSpace.single]
      · intro r _ hrq; simp [EuclideanSpace.single, hrq]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    by_cases hq8 : q = 8
    · subst hq8
      have hph : phaseShift (ℂ ∙ l4Target) Real.pi (EuclideanSpace.single (8 : Fin 9) (1 : ℂ)) =
          (-1 : ℂ) • EuclideanSpace.single (8 : Fin 9) (1 : ℂ) := by
        rw [show EuclideanSpace.single (8 : Fin 9) (1 : ℂ) = l4Target from rfl,
          phaseShift_of_mem _ _ (Submodule.mem_span_singleton_self _), hexp]
      rw [hph, map_smul, map_smul]
      change diagPhaseUnitary (l4MarkedPred d c) Real.pi
          (∑ s : L4WalkPair r₁ r₂ m, _ • _) = (-1 : ℂ) • ∑ s : L4WalkPair r₁ r₂ m, _ • _
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, diagPhaseUnitary_ket, hprod_eq]
      by_cases hm_s : l4MarkedPred d c (s, l4DataOf G c s)
      · simp only [hm_s, ↓reduceIte, hexp, smul_smul, mul_comm]
      · have h0 : prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row 8).1))
            (uniformState (l4Class1D r₂ m i₂ (l4Row 8).2)) (s.s₁, s.s₂) = 0 := by
          have hnot : ¬ (i₁ ∈ s.s₁.1.1 ∧ i₂ ∈ s.s₂.1.1) := (hpred s).not.mp hm_s
          simp only [prodTensor_apply, l4Row_eight, uniformState_apply, mem_l4Class1D_two]
          by_cases h1 : i₁ ∈ s.s₁.1.1
          · have h2 : i₂ ∉ s.s₂.1.1 := fun h2 ↦ hnot ⟨h1, h2⟩
            simp [h2]
          · simp [h1]
        simp [h0]
    · have horth : EuclideanSpace.single q (1 : ℂ) ∈ (ℂ ∙ l4Target)ᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [inner_smul_left, inner_l4Target_left]
        simp [EuclideanSpace.single, hq8]
      rw [phaseShift_of_mem_orthogonal _ _ horth]
      change diagPhaseUnitary (l4MarkedPred d c) Real.pi
          (∑ s : L4WalkPair r₁ r₂ m, _ • _) = ∑ s : L4WalkPair r₁ r₂ m, _ • _
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, diagPhaseUnitary_ket, hprod_eq]
      by_cases hm_s : l4MarkedPred d c (s, l4DataOf G c s)
      · have h12 : i₁ ∈ s.s₁.1.1 ∧ i₂ ∈ s.s₂.1.1 := (hpred s).mp hm_s
        have h0 : prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
            (uniformState (l4Class1D r₂ m i₂ (l4Row q).2)) (s.s₁, s.s₂) = 0 := by
          have hne_row : l4Row q ≠ (2, 2) := fun h ↦ hq8 (l4Row.injective h)
          simp only [prodTensor_apply, uniformState_apply]
          by_cases hc1 : (l4Row q).1 = 2
          · have hc2 : (l4Row q).2 ≠ 2 := fun h2 ↦ hne_row (Prod.ext hc1 h2)
            have hnot2 : s.s₂ ∉ l4Class1D r₂ m i₂ (l4Row q).2 :=
              Finset.disjoint_left.mp (l4Class1D_disjoint i₂ (Ne.symm hc2))
                ((mem_l4Class1D_two i₂ s.s₂).mpr h12.2)
            simp [hnot2]
          · have hnot1 : s.s₁ ∉ l4Class1D r₁ m i₁ (l4Row q).1 :=
              Finset.disjoint_left.mp (l4Class1D_disjoint i₁ (Ne.symm hc1))
                ((mem_l4Class1D_two i₁ s.s₁).mpr h12.1)
            simp [hnot1]
        simp [h0]
      · simp [hm_s]
  conv_lhs => rw [hv_sum, map_sum, map_sum, map_sum]
  conv_rhs => rw [hv_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, hbasis q]

private theorem diagPhaseUnitary_comm_l4DataEmbed_range {n M r₁ r₂ m : ℕ} (hn : 0 < n)
    (G : WeightedGraph n M) (d : Fin M) (c : L4Ctrl n M r₁ r₂) (θ : ℝ)
    {x : ValueState (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m)}
    (hx : x ∈ (l4DataEmbed hn G c).toLinearMap.range) :
    diagPhaseUnitary (l4MarkedPred (m := m) d c) θ x =
      markedPhaseShift (diagSubspace (l4MarkedPred (m := m) d c) ⊓
        (l4DataEmbed hn G c).toLinearMap.range) θ x := by
  obtain ⟨φ, rfl⟩ := hx
  set P := l4MarkedPred (m := m) d c
  set V := (l4DataEmbed hn G c).toLinearMap.range
  set MSub := diagSubspace P ⊓ V
  set φ₁ : EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m) :=
    WithLp.toLp 2 fun p ↦ if P (⟨p.1, p.2⟩, l4DataOf G c ⟨p.1, p.2⟩) then φ p else 0
  set φ₂ : EuclideanSpace ℂ (VertexWalkState r₁ m × VertexWalkState r₂ m) :=
    WithLp.toLp 2 fun p ↦ if P (⟨p.1, p.2⟩, l4DataOf G c ⟨p.1, p.2⟩) then 0 else φ p
  have hsplit : φ = φ₁ + φ₂ := by ext s; simp only [PiLp.add_apply, φ₁, φ₂]; split_ifs <;> simp
  have hmem1 : l4DataEmbed hn G c φ₁ ∈ MSub := by
    refine ⟨fun ⟨i, v, w⟩ hnw ↦ ?_, ⟨φ₁, rfl⟩⟩
    change (∑ s : L4WalkPair r₁ r₂ m,
        φ₁ (s.s₁, s.s₂) • ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), (s, l4DataOf G c s))).ofLp
      (i, v, w) = 0
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hp : P (s, l4DataOf G c s)
    · have hne : w ≠ (s, l4DataOf G c s) := fun hEq ↦ hnw (hEq ▸ hp)
      simp [ket_apply, hne]
    · simp [φ₁, hp]
  have horth2 : l4DataEmbed hn G c φ₂ ∈ MSubᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have huP : u ∈ diagSubspace P := hu.1
    change ⟪u, ∑ s : L4WalkPair r₁ r₂ m,
        φ₂ (s.s₁, s.s₂) • ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), (s, l4DataOf G c s))⟫_ℂ = 0
    rw [inner_sum]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [inner_smul_right, inner_ket_right]
    by_cases hp : P (s, l4DataOf G c s)
    · simp [φ₂, hp]
    · rw [huP ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), (s, l4DataOf G c s)) hp]; simp
  have hD1 : diagPhaseUnitary P θ (l4DataEmbed hn G c φ₁) =
      Complex.exp (Complex.I * (θ : ℂ)) • l4DataEmbed hn G c φ₁ := by
    rw [diagPhaseUnitary_eq_markedPhaseShift, markedPhaseShift_of_mem _ hmem1.1]
  have hD2 : diagPhaseUnitary P θ (l4DataEmbed hn G c φ₂) = l4DataEmbed hn G c φ₂ := by
    have horthP : l4DataEmbed hn G c φ₂ ∈ (diagSubspace P)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      change ⟪u, ∑ s : L4WalkPair r₁ r₂ m, φ₂ (s.s₁, s.s₂) •
        ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), (s, l4DataOf G c s))⟫_ℂ = 0
      rw [inner_sum]; refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [inner_smul_right, inner_ket_right]
      by_cases hp : P (s, l4DataOf G c s)
      · simp [φ₂, hp]
      · rw [hu ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M), (s, l4DataOf G c s)) hp]; simp
    rw [diagPhaseUnitary_eq_markedPhaseShift, markedPhaseShift_of_mem_orthogonal _ horthP]
  change diagPhaseUnitary P θ (l4DataEmbed hn G c φ) =
    markedPhaseShift MSub θ (l4DataEmbed hn G c φ)
  rw [hsplit, map_add, map_add, map_add, hD1, hD2,
    markedPhaseShift_of_mem _ hmem1, markedPhaseShift_of_mem_orthogonal _ horth2]

/-- **Layer-4 Exactness on Marked Fibers**: Under the asymptotic parameter condition
`10500 * (m / r₁ + m / r₂ + 1 / m) ≤ 1 / 2`, on every valid uniquely-marked fiber `c`,
`layer4FiberProg` lands with norm `1` inside the exact-data marked subspace `M₄`. -/
theorem eval_layer4FiberProg_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) {c : L4Ctrl n M r₁ r₂} {i₁ : Fin r₁} {i₂ : Fin r₂}
    (hval : L4FiberValid G c) (huniq : L4FiberUniqueMarked G d c i₁ i₂) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let φ₀ := ket (zeroIdx, (0 : WeightBits M),
      l4DefaultWork (M := M) (by omega : m < r₁) (by omega : m < r₂))
    let res := (layer4FiberProg hn (by omega) (by omega) d c).eval (weightOracleStep M) G.weight φ₀
    res ∈ diagSubspace (l4MarkedPred (m := m) d c) ∧
      res ∈ (l4DataEmbed hn G c).toLinearMap.range ∧ ‖res‖ = 1 := by
  intro zeroIdx φ₀ res
  have hr₁' : m < r₁ := by omega
  have hr₂' : m < r₂ := by omega
  set V := (l4DataEmbed hn G c).toLinearMap.range
  set MSub := diagSubspace (l4MarkedPred (m := m) d c) ⊓ V
  set E9 := l4ProdEmbed i₁ i₂ hm hr₁ hr₂
  set R9 := iterLinearIsometryEquiv (l4Walk r₁ r₂ m) (l4T1 m)
  set w9 := (l4Check.trans R9)^[l4T2 r₁ r₂ m] (l4Init r₁ r₂ m)
  have hbase_eval : (l4BaseProg hr₁' hr₂' d c).eval (weightOracleStep M) G.weight φ₀ =
      ((-1 : ℂ) ^ l4T2 r₁ r₂ m) • l4DataEmbed hn G c (E9 w9) := by
    rw [l4BaseProg, QProg.eval_comp, LinearIsometryEquiv.trans_apply, eval_l4SetupProg hn hr₁' hr₂',
      ← l4ProdEmbed_init i₁ i₂ hm hr₁ hr₂, QProg.eval_pow_apply]
    have hstep9 : ∀ v : EuclideanSpace ℂ (Fin 9),
        (((l4WalkStepProg (m := m) c).pow (l4T1 m)).comp
          (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPred (m := m) d c) Real.pi))).eval
            (weightOracleStep M) G.weight (l4DataEmbed hn G c (E9 v)) =
          (-1 : ℂ) • l4DataEmbed hn G c (E9 ((l4Check.trans R9) v)) := by
      intro v
      rw [QProg.eval_comp, QProg.eval_ofUnitary, LinearIsometryEquiv.trans_apply,
        diagPhaseUnitary_l4DataEmbed_marked hn G d hm hr₁ hr₂ hval huniq v,
        QProg.eval_pow_apply]
      have hwalk_iter : ∀ t : ℕ, ∀ u : EuclideanSpace ℂ (Fin 9),
          ((l4WalkStepProg (m := m) c).eval (weightOracleStep M) G.weight)^[t]
              (l4DataEmbed hn G c (E9 u)) =
            l4DataEmbed hn G c (E9 ((l4Walk r₁ r₂ m)^[t] u)) := fun t u ↦ by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            eval_l4WalkStepProg_embed hn G c, l4ProdEmbed_walk i₁ i₂ hm hr₁ hr₂]
      rw [hwalk_iter (l4T1 m) (-(l4Check v)), ← iterLinearIsometryEquiv_apply, map_neg, map_neg,
        map_neg, neg_one_smul]
      rfl
    have hiter : ∀ k : ℕ,
        ((((l4WalkStepProg (m := m) c).pow (l4T1 m)).comp
          (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPred (m := m) d c) Real.pi))).eval
            (weightOracleStep M) G.weight)^[k] (l4DataEmbed hn G c (E9 (l4Init r₁ r₂ m))) =
          ((-1 : ℂ) ^ k) • l4DataEmbed hn G c (E9 ((l4Check.trans R9)^[k] (l4Init r₁ r₂ m))) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul, hstep9,
          smul_smul, mul_comm, ← pow_succ']
    exact hiter (l4T2 r₁ r₂ m)
  have hproj_norm : ‖MSub.starProjection
      ((l4BaseProg hr₁' hr₂' d c).eval (weightOracleStep M) G.weight φ₀)‖ = l4ExactAmp r₁ r₂ m := by
    rw [hbase_eval, map_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hproj_w9 : (MSub.starProjection (l4DataEmbed hn G c (E9 w9)) :
        ValueState (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m)) =
        ⟪l4Target, w9⟫_ℂ • l4DataEmbed hn G c (E9 l4Target) := by
      have hpred : ∀ s : L4WalkPair r₁ r₂ m,
          l4MarkedPred d c (s, l4DataOf G c s) ↔ i₁ ∈ s.s₁.1.1 ∧ i₂ ∈ s.s₂.1.1 := fun s ↦ by
        rw [l4MarkedPred_iff_target G d hval s]
        exact ⟨fun ⟨j₁, hj₁, j₂, hj₂, htri⟩ ↦ by
            obtain ⟨rfl, rfl⟩ := (huniq j₁ j₂).mp htri; exact ⟨hj₁, hj₂⟩,
          fun ⟨h1, h2⟩ ↦ ⟨i₁, h1, i₂, h2, (huniq i₁ i₂).mpr ⟨rfl, rfl⟩⟩⟩
      have ht_mem : l4DataEmbed hn G c (E9 l4Target) ∈ MSub := by
        refine ⟨fun ⟨i, v, w⟩ hnw ↦ ?_, ⟨E9 l4Target, rfl⟩⟩
        change (∑ s : L4WalkPair r₁ r₂ m,
            (E9 l4Target) (s.s₁, s.s₂) •
              ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s))).ofLp (i, v, w) = 0
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hp : l4MarkedPred d c (s, l4DataOf G c s)
        · have hne : w ≠ (s, l4DataOf G c s) := fun hEq ↦ hnw (hEq ▸ hp)
          simp [ket_apply, hne]
        · have hnot : ¬ (i₁ ∈ s.s₁.1.1 ∧ i₂ ∈ s.s₂.1.1) := (hpred s).not.mp hp
          have h0 : (E9 l4Target) (s.s₁, s.s₂) = 0 := by
            have hE : E9 l4Target = prodTensor (uniformState (l4Class1D r₁ m i₁ 2))
                (uniformState (l4Class1D r₂ m i₂ 2)) := by
              change ∑ q : Fin 9, (EuclideanSpace.single (8 : Fin 9) (1 : ℂ) q) •
                prodTensor (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
                  (uniformState (l4Class1D r₂ m i₂ (l4Row q).2)) = _
              rw [Finset.sum_eq_single 8]
              · simp [EuclideanSpace.single, l4Row_eight]
              · intro q _ hq8; simp [EuclideanSpace.single, hq8]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hE]; simp only [prodTensor_apply, uniformState_apply, mem_l4Class1D_two]
            by_cases h1 : i₁ ∈ s.s₁.1.1
            · have h2 : i₂ ∉ s.s₂.1.1 := fun h2 ↦ hnot ⟨h1, h2⟩
              simp [h2]
            · simp [h1]
          simp [h0]
      have hrem_orth : l4DataEmbed hn G c (E9 (w9 - ⟪l4Target, w9⟫_ℂ • l4Target)) ∈ MSubᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        have huP : u ∈ diagSubspace (l4MarkedPred d c) := hu.1
        set rem := w9 - ⟪l4Target, w9⟫_ℂ • l4Target
        have hrem8 : rem 8 = 0 := by
          simp only [rem, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_l4Target_left,
            l4Target_apply, ↓reduceIte, mul_one, sub_self]
        change ⟪u, ∑ s : L4WalkPair r₁ r₂ m,
            (E9 rem) (s.s₁, s.s₂) • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s))⟫_ℂ = 0
        rw [inner_sum]; refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [inner_smul_right, inner_ket_right]
        by_cases hp : l4MarkedPred d c (s, l4DataOf G c s)
        · have h12 : i₁ ∈ s.s₁.1.1 ∧ i₂ ∈ s.s₂.1.1 := (hpred s).mp hp
          have h0 : (E9 rem) (s.s₁, s.s₂) = 0 := by
            change (∑ q : Fin 9, rem q • prodTensor
              (uniformState (l4Class1D r₁ m i₁ (l4Row q).1))
              (uniformState (l4Class1D r₂ m i₂ (l4Row q).2))) (s.s₁, s.s₂) = 0
            rw [eucl_sum_apply]; refine Finset.sum_eq_zero fun q _ ↦ ?_
            by_cases hq8 : q = 8
            · subst hq8; simp [hrem8]
            · have hne_row : l4Row q ≠ (2, 2) := fun h ↦ hq8 (l4Row.injective h)
              simp only [PiLp.smul_apply, smul_eq_mul, prodTensor_apply, uniformState_apply]
              by_cases hc1 : (l4Row q).1 = 2
              · have hc2 : (l4Row q).2 ≠ 2 := fun h2 ↦ hne_row (Prod.ext hc1 h2)
                have hnot2 : s.s₂ ∉ l4Class1D r₂ m i₂ (l4Row q).2 :=
                  Finset.disjoint_left.mp (l4Class1D_disjoint i₂ (Ne.symm hc2))
                    ((mem_l4Class1D_two i₂ s.s₂).mpr h12.2)
                simp [hnot2]
              · have hnot1 : s.s₁ ∉ l4Class1D r₁ m i₁ (l4Row q).1 :=
                  Finset.disjoint_left.mp (l4Class1D_disjoint i₁ (Ne.symm hc1))
                    ((mem_l4Class1D_two i₁ s.s₁).mpr h12.1)
                simp [hnot1]
          simp [h0]
        · rw [huP (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s)) hp]; simp
      have hker : MSub.starProjection
          (l4DataEmbed hn G c (E9 (w9 - ⟪l4Target, w9⟫_ℂ • l4Target))) = 0 :=
        LinearMap.mem_ker.mp ((Submodule.ker_starProjection MSub).symm ▸ hrem_orth)
      have hdecomp : l4DataEmbed hn G c (E9 w9) =
          ⟪l4Target, w9⟫_ℂ • l4DataEmbed hn G c (E9 l4Target) +
            l4DataEmbed hn G c (E9 (w9 - ⟪l4Target, w9⟫_ℂ • l4Target)) := by
        rw [map_sub, map_smul, map_sub, map_smul]; abel
      conv_lhs => rw [hdecomp]
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem MSub _ ht_mem),
        hker, add_zero]
    rw [hproj_w9, norm_smul, LinearIsometry.norm_map, LinearIsometry.norm_map, norm_l4Target,
      mul_one]
    unfold l4ExactAmp; rfl
  have hamp_ge : (1 : ℝ) / 2 ≤ l4ExactAmp r₁ r₂ m := by
    have h4 := layer4_success_amplitude hm hr₁ hr₂
    unfold l4ExactAmp
    linarith only [h4, hsmall]
  have hsin_le : Real.sin (Real.pi / (4 * (2 : ℕ) + 2)) ≤ l4ExactAmp r₁ r₂ m := by
    have h1 : Real.sin (Real.pi / (4 * (2 : ℕ) + 2)) ≤ Real.pi / 10 := by
      have := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 10)
      convert this using 2; norm_num
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    linarith only [h1, hpi, hamp_ge]
  have hboost := QProg.eval_longBoost_exact (l4BaseProg hr₁' hr₂' d c)
    (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPred (m := m) d c)
      (longAlpha (l4ExactAmp r₁ r₂ m) 2)))
    G.weight V MSub φ₀ (norm_ket _)
    (by rw [hbase_eval]; exact Submodule.smul_mem V _ ⟨E9 w9, rfl⟩)
    inf_le_right
    (fun x hx ↦ by
      rw [QProg.eval_ofUnitary]
      exact diagPhaseUnitary_comm_l4DataEmbed_range hn G d c _ hx)
    (by rw [hproj_norm]; linarith only [hamp_ge])
    (by rw [hproj_norm]; exact sin_eq_mul_sin_longAlpha (by linarith only [hamp_ge]) hsin_le)
  exact ⟨hboost.1.1, hboost.1.2, hboost.2⟩

/-- **Layer-4 Exactness on Unmarked Fibers**: On every valid unmarked fiber `c`, `layer4FiberProg`
remains inside the exact-data subspace `range (l4DataEmbed hn G c)`, where `l4MarkedPred d c` is
everywhere false. -/
theorem eval_layer4FiberProg_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (G : WeightedGraph n M) (d : Fin M) {c : L4Ctrl n M r₁ r₂}
    (hval : L4FiberValid G c) (hunm : L4FiberUnmarked G d c) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let φ₀ := ket (zeroIdx, (0 : WeightBits M), l4DefaultWork (M := M) hr₁ hr₂)
    let res := (layer4FiberProg hn hr₁ hr₂ d c).eval (weightOracleStep M) G.weight φ₀
    res ∈ (l4DataEmbed hn G c).toLinearMap.range ∧
      res ∈ (diagSubspace (l4MarkedPred (m := m) d c))ᗮ ∧ ‖res‖ = 1 := by
  intro zeroIdx φ₀ res
  set V := (l4DataEmbed hn G c).toLinearMap.range
  have hdiag_id : ∀ (θ : ℝ), ∀ x ∈ V,
      diagPhaseUnitary (l4MarkedPred (m := m) d c) θ x = x := by
    intro θ x hx
    obtain ⟨φ, rfl⟩ := hx
    change diagPhaseUnitary (l4MarkedPred d c) θ
      (∑ s : L4WalkPair r₁ r₂ m,
        φ (s.s₁, s.s₂) • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, diagPhaseUnitary_ket]
    have hnot : ¬ l4MarkedPred d c (s, l4DataOf G c s) := by
      rw [l4MarkedPred_iff_target G d hval s]
      rintro ⟨i₁, _, i₂, _, htri⟩; exact hunm i₁ i₂ htri
    simp [hnot, zeroIdx]
  have hbase_mem : (l4BaseProg hr₁ hr₂ d c).eval (weightOracleStep M) G.weight φ₀ ∈ V := by
    rw [l4BaseProg, QProg.eval_comp, LinearIsometryEquiv.trans_apply, eval_l4SetupProg hn hr₁ hr₂,
      QProg.eval_pow_apply]
    have hstep_mem : ∀ x ∈ V,
        (((l4WalkStepProg (m := m) c).pow (l4T1 m)).comp
          (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPred (m := m) d c) Real.pi))).eval
            (weightOracleStep M) G.weight x ∈ V := by
      intro x hx
      rw [QProg.eval_comp, QProg.eval_ofUnitary, LinearIsometryEquiv.trans_apply,
        hdiag_id Real.pi x hx, QProg.eval_pow_apply]
      obtain ⟨φ, rfl⟩ := hx
      have hiter : ∀ t : ℕ,
          ((l4WalkStepProg (m := m) c).eval (weightOracleStep M) G.weight)^[t]
            (l4DataEmbed hn G c φ) ∈ V := by
        intro t; induction t with
        | zero => exact ⟨φ, rfl⟩
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          obtain ⟨ψ, hψ⟩ := ih
          rw [← hψ, LinearIsometry.coe_toLinearMap, eval_l4WalkStepProg_embed hn G c]
          exact ⟨_, rfl⟩
      exact hiter (l4T1 m)
    have hiter2 : ∀ k : ℕ,
        ((((l4WalkStepProg (m := m) c).pow (l4T1 m)).comp
          (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPred (m := m) d c) Real.pi))).eval
            (weightOracleStep M) G.weight)^[k]
          (l4DataEmbed hn G c (uniformState Finset.univ)) ∈ V := by
      intro k; induction k with
      | zero => exact ⟨_, rfl⟩
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_mem _ ih
    exact hiter2 (l4T2 r₁ r₂ m)
  have hmem := QProg.eval_longBoost_unmarked (l4BaseProg hr₁ hr₂ d c)
    (QProg.ofUnitary (diagPhaseUnitary (l4MarkedPred (m := m) d c)
      (longAlpha (l4ExactAmp r₁ r₂ m) 2)))
    G.weight V φ₀ (norm_ket _) hbase_mem 2 (longAlpha (l4ExactAmp r₁ r₂ m) 2)
    (fun x hx ↦ by rw [QProg.eval_ofUnitary]; exact hdiag_id _ x hx)
  have horth : res ∈ (diagSubspace (l4MarkedPred (m := m) d c))ᗮ := by
    obtain ⟨φ, hφ⟩ := hmem
    rw [Submodule.mem_orthogonal]; intro u hu
    change ⟪u, (layer4FiberProg hn hr₁ hr₂ d c).eval (weightOracleStep M) G.weight φ₀⟫_ℂ = 0
    rw [layer4FiberProg, ← hφ]
    change ⟪u, ∑ s : L4WalkPair r₁ r₂ m,
        φ (s.s₁, s.s₂) • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s))⟫_ℂ = 0
    rw [inner_sum]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [inner_smul_right, inner_ket_right]
    have hnot : ¬ l4MarkedPred d c (s, l4DataOf G c s) := by
      rw [l4MarkedPred_iff_target G d hval s]
      rintro ⟨i₁, _, i₂, _, htri⟩; exact hunm i₁ i₂ htri
    rw [hu (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s)) hnot]; simp
  exact ⟨hmem, horth, by rw [LinearIsometryEquiv.norm_map, norm_ket]⟩

/-! ### 3. Boxed Layer-4 Workspace (`L4WorkBox`) for Layer 3 Composition -/

/-- Boxed Layer-4 workspace structure wrapping `(pair, data)` so `L3Work = L4WorkBox × Fin N₃`
synthesizes `DecidableEq` without nested `Prod` recursion. -/
@[ext] structure L4WorkBox (M r₁ r₂ m : ℕ) where
  /-- Product vertex-walk state pair `(s₁, s₂)`. -/
  pair : L4WalkPair r₁ r₂ m
  /-- Stored `2 m + 2` edge-weight slots. -/
  data : L4Data M m
  deriving DecidableEq

/-- Equivalence between `L4WorkBox` and `L4Work`. -/
@[expose] def L4WorkBox.equivWork (M r₁ r₂ m : ℕ) :
    L4WorkBox M r₁ r₂ m ≃ L4Work M r₁ r₂ m where
  toFun b := (b.pair, b.data)
  invFun w := ⟨w.1, w.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance (M r₁ r₂ m : ℕ) : Fintype (L4WorkBox M r₁ r₂ m) :=
  Fintype.ofEquiv _ (L4WorkBox.equivWork M r₁ r₂ m).symm

/-- Default boxed Layer-4 initial workspace state. -/
@[expose] def l4DefaultWorkBox {M r₁ r₂ m : ℕ} (hr₁ : m < r₁) (hr₂ : m < r₂) :
    L4WorkBox M r₁ r₂ m :=
  ⟨⟨defaultVWState hr₁, defaultVWState hr₂⟩, 0⟩

/-- Boxed Layer-4 checking predicate. -/
@[expose] def l4MarkedPredBox {n M r₁ r₂ m : ℕ} (d : Fin M) (c : L4Ctrl n M r₁ r₂)
    (b : L4WorkBox M r₁ r₂ m) : Prop :=
  l4MarkedPred d c (L4WorkBox.equivWork M r₁ r₂ m b)

instance {n M r₁ r₂ m : ℕ} (d : Fin M) (c : L4Ctrl n M r₁ r₂) :
    DecidablePred (l4MarkedPredBox (m := m) d c) :=
  fun b ↦ inferInstanceAs (Decidable (l4MarkedPred d c (L4WorkBox.equivWork M r₁ r₂ m b)))

/-- Reindexed exact Layer-4 program acting on `L4WorkBox`. -/
noncomputable def layer4FiberProgBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (d : Fin M) (c : L4Ctrl n M r₁ r₂) :
    QProg (Fin n × Fin n) (WeightBits M) (L4WorkBox M r₁ r₂ m) :=
  (layer4FiberProg hn hr₁ hr₂ d c).reindexWork (L4WorkBox.equivWork M r₁ r₂ m).symm

@[simp] theorem queries_layer4FiberProgBox {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (d : Fin M) (c : L4Ctrl n M r₁ r₂) :
    (layer4FiberProgBox hn hr₁ hr₂ d c).queries =
      5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m) := by
  simp [layer4FiberProgBox]

private noncomputable def l4WorkBoxIso (n M r₁ r₂ m : ℕ) :
    ValueState (Fin n × Fin n) (WeightBits M) (L4Work M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L4WorkBox M r₁ r₂ m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (L4WorkBox.equivWork M r₁ r₂ m).symm))

private theorem l4WorkBoxIso_symm_ket {n M r₁ r₂ m : ℕ}
    (i : Fin n × Fin n) (v : WeightBits M) (b : L4WorkBox M r₁ r₂ m) :
    (l4WorkBoxIso n M r₁ r₂ m).symm (ket (i, v, b)) =
      ket (i, v, L4WorkBox.equivWork M r₁ r₂ m b) := by
  ext ⟨i', v', w'⟩
  change (ket (i, v, b)).ofLp (i', v', (L4WorkBox.equivWork M r₁ r₂ m).symm w') = _
  simp only [ket_apply, Prod.mk.injEq]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨rfl, rfl, hw⟩; exact ⟨rfl, rfl, by rw [← hw, Equiv.apply_symm_apply]⟩
  · rintro ⟨rfl, rfl, hw⟩; exact ⟨rfl, rfl, by rw [hw, Equiv.symm_apply_apply]⟩

/-- Boxed Layer-4 exactness on marked fibers: `layer4FiberProgBox` lands inside
`diagSubspace (l4MarkedPredBox d c)` with exact data (`b.data = l4DataOf G c b.pair`) and norm 1. -/
theorem eval_layer4FiberProgBox_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) {c : L4Ctrl n M r₁ r₂} {i₁ : Fin r₁} {i₂ : Fin r₂}
    (hval : L4FiberValid G c) (huniq : L4FiberUniqueMarked G d c i₁ i₂) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let φ₀ := ket (zeroIdx, (0 : WeightBits M),
      l4DefaultWorkBox (M := M) (by omega : m < r₁) (by omega : m < r₂))
    let res := (layer4FiberProgBox hn (by omega) (by omega) d c).eval
      (weightOracleStep M) G.weight φ₀
    res ∈ diagSubspace (l4MarkedPredBox (m := m) d c) ∧
      (∀ p : (Fin n × Fin n) × WeightBits M × L4WorkBox M r₁ r₂ m,
        res.ofLp p ≠ 0 → p.2.2.data = l4DataOf G c p.2.2.pair) ∧
      ‖res‖ = 1 := by
  intro zeroIdx φ₀ res
  have h1 := eval_layer4FiberProg_marked hn hm hr₁ hr₂ hsmall G d hval huniq
  have hrew : res = l4WorkBoxIso n M r₁ r₂ m
      ((layer4FiberProg hn (by omega) (by omega) d c).eval (weightOracleStep M) G.weight
        (ket (zeroIdx, (0 : WeightBits M),
          l4DefaultWork (M := M) (by omega : m < r₁) (by omega : m < r₂)))) := by
    dsimp only [res, layer4FiberProgBox, φ₀]
    rw [QProg.eval_reindexWork]
    change l4WorkBoxIso n M r₁ r₂ m ((layer4FiberProg hn _ _ d c).eval (weightOracleStep M)
      G.weight ((l4WorkBoxIso n M r₁ r₂ m).symm (ket _))) = _
    rw [l4WorkBoxIso_symm_ket]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨i, v, b⟩ hnb
    rw [hrew]
    exact h1.1 (i, v, L4WorkBox.equivWork M r₁ r₂ m b) hnb
  · intro ⟨i, v, b⟩ hne
    rw [hrew] at hne
    obtain ⟨φ, hφ⟩ := h1.2.1
    change (((layer4FiberProg hn _ _ d c).eval (weightOracleStep M) G.weight _).ofLp
      (i, v, L4WorkBox.equivWork M r₁ r₂ m b)) ≠ 0 at hne
    rw [← hφ] at hne
    change (∑ s : L4WalkPair r₁ r₂ m,
        φ (s.s₁, s.s₂) • ket (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s))).ofLp
      (i, v, (b.pair, b.data)) ≠ 0 at hne
    by_contra hdata
    apply hne
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne_p : (i, v, (b.pair, b.data)) ≠ (zeroIdx, (0 : WeightBits M), (s, l4DataOf G c s)) := by
      intro hEq
      have hp := Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2
      exact hdata (by rw [hp.1, hp.2])
    simp [ket_apply, hne_p]
  · rw [hrew, LinearIsometryEquiv.norm_map]; exact h1.2.2

/-- Boxed Layer-4 exactness on unmarked fibers: `layer4FiberProgBox` lands in
`(diagSubspace (l4MarkedPredBox d c))ᗮ` with norm 1. -/
theorem eval_layer4FiberProgBox_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (G : WeightedGraph n M) (d : Fin M) {c : L4Ctrl n M r₁ r₂}
    (hval : L4FiberValid G c) (hunm : L4FiberUnmarked G d c) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let φ₀ := ket (zeroIdx, (0 : WeightBits M), l4DefaultWorkBox (M := M) hr₁ hr₂)
    let res := (layer4FiberProgBox hn hr₁ hr₂ d c).eval (weightOracleStep M) G.weight φ₀
    res ∈ (diagSubspace (l4MarkedPredBox (m := m) d c))ᗮ ∧ ‖res‖ = 1 := by
  intro zeroIdx φ₀ res
  have h1 := eval_layer4FiberProg_unmarked hn hr₁ hr₂ G d hval hunm
  have hrew : res = l4WorkBoxIso n M r₁ r₂ m
      ((layer4FiberProg hn hr₁ hr₂ d c).eval (weightOracleStep M) G.weight
        (ket (zeroIdx, (0 : WeightBits M), l4DefaultWork (M := M) hr₁ hr₂))) := by
    dsimp only [res, layer4FiberProgBox, φ₀]
    rw [QProg.eval_reindexWork]
    change l4WorkBoxIso n M r₁ r₂ m ((layer4FiberProg hn _ _ d c).eval (weightOracleStep M)
      G.weight ((l4WorkBoxIso n M r₁ r₂ m).symm (ket _))) = _
    rw [l4WorkBoxIso_symm_ket]; rfl
  refine ⟨?_, ?_⟩
  · rw [hrew, Submodule.mem_orthogonal]; intro u hu
    have hu' : (l4WorkBoxIso n M r₁ r₂ m).symm u ∈ diagSubspace (l4MarkedPred (m := m) d c) := by
      intro ⟨i, v, w⟩ hnw
      exact hu (i, v, (L4WorkBox.equivWork M r₁ r₂ m).symm w) (by simpa [l4MarkedPredBox] using hnw)
    have hinner := (Submodule.mem_orthogonal _ _).mp h1.2.1 _ hu'
    rw [← (l4WorkBoxIso n M r₁ r₂ m).inner_map_map, LinearIsometryEquiv.apply_symm_apply] at hinner
    exact hinner
  · rw [hrew, LinearIsometryEquiv.norm_map]; exact h1.2.2

end Papers.arxiv_2309_13268
