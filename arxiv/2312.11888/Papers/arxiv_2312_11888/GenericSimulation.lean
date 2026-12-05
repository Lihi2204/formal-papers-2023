module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Papers.arxiv_2312_11888.Displacement
public import Papers.arxiv_2312_11888.NoisyLocalization

import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Generic Configurations and 8-Node Non-Generic Cube Simulation

This module formalizes generic configurations (Definition 9 `\label{gener}`) and the Section VI
8-node non-generic cube network witness together with joint intended-domain non-vacuity checks
under standard Lean axioms.

## Main declarations

- **Generic configurations (Definition 9)**: `IsGenericConfig`, `isGenericConfig_iff_mvPolynomial`,
  `injective_of_isGenericConfig`, `not_collinear_of_isGenericConfig`,
  `affineIndependent_four_of_isGenericConfig`, `not_coplanar_of_isGenericConfig`.
- **Section VI 8-node simulation & non-vacuity**: `sim8Points`, `sim8IsAnchor`, `sim8Graph`,
  `sim8Points_not_isGenericConfig`, `sim8Graph_isThreeDimLocNetworkAssump`,
  `sim8Anchors_not_coplanar`, `sim8_isInfinitesimallyAngleDispRigid`, `sim8_isLocalizable`,
  `sim8_infoFF_posDef`, `sim8_not_isInfinitesimallyAnchorAngleDispRigid`,
  `sim8Anchor5Graph`, `sim8Anchor5_isInfinitesimallyAnchorAngleDispRigid`,
  `sim8Anchor5_isLocalizable`, `joint_nonvacuity_sim8`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section V.C (Comparison with Existing Methods, lines 1143–1147): Definition 9.
- Section VI (Simulation, lines 1166–1177, Fig. 6 / `network.pdf`): 8-node cube.

## Formalization notes

On the 4-anchor 8-node cube network (`sim8IsAnchor`), no graph can satisfy anchor-only
infinitesimal rigidity `IsInfinitesimallyAnchorAngleDispRigid` under single-row Eq. (9) because
`4` anchors afford at most `4` anchor triangles while global affine motions form a
`12`-dimensional space (`sim8_not_isInfinitesimallyAnchorAngleDispRigid`). Both
`IsInfinitesimallyAngleDispRigid` on `sim8Graph` and `IsInfinitesimallyAnchorAngleDispRigid` on
the 5-anchor refinement `sim8Anchor5Graph` hold simultaneously with `IsLocalizable` and
Assumption 2.
-/

public section

open scoped InnerProductSpace EuclideanGeometry Matrix

namespace Papers.arxiv_2312_11888

/-! ### Section V.C: Definition 9 (`\label{gener}`) — Generic Configurations -/

section GenericConfiguration

variable {V : Type*}

/-- Definition 9 (`\label{gener}`): a 3-D configuration `p` is generic if its flattened
coordinates `configToVec p : V × Fin 3 → ℝ` are algebraically independent over `ℤ`. -/
def IsGenericConfig (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  AlgebraicIndependent ℤ (configToVec p)

/-- Definitional unfolding of `IsGenericConfig`. -/
theorem isGenericConfig_def (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsGenericConfig p ↔ AlgebraicIndependent ℤ (configToVec p) :=
  Iff.rfl

/-- Polynomial characterization of `IsGenericConfig`: every `MvPolynomial (V × Fin 3) ℤ`
annihilated by `configToVec p` is the zero polynomial. -/
theorem isGenericConfig_iff_mvPolynomial (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsGenericConfig p ↔
      ∀ P : MvPolynomial (V × Fin 3) ℤ, MvPolynomial.aeval (configToVec p) P = 0 → P = 0 :=
  algebraicIndependent_iff

/-- Elimination rule for `IsGenericConfig` on `MvPolynomial (V × Fin 3) ℤ`. -/
theorem IsGenericConfig.eq_zero_of_aeval_eq_zero {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : IsGenericConfig p) (P : MvPolynomial (V × Fin 3) ℤ)
    (hP : MvPolynomial.aeval (configToVec p) P = 0) : P = 0 :=
  (isGenericConfig_iff_mvPolynomial p).mp hp P hP

/-- No two distinct vertices are collocated in a generic configuration. -/
theorem injective_of_isGenericConfig {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : IsGenericConfig p) : Function.Injective p := by
  classical
  intro i j hij
  by_contra hne
  let P : MvPolynomial (V × Fin 3) ℤ := MvPolynomial.X (i, 0) - MvPolynomial.X (j, 0)
  have hP0 : MvPolynomial.aeval (configToVec p) P = 0 := by simp [P, configToVec_apply, hij]
  let f : V × Fin 3 → ℤ := fun x => if x = (i, 0) then 1 else 0
  have hev := congrArg (MvPolynomial.aeval f) (hp.eq_zero_of_aeval_eq_zero P hP0)
  have hne_pair : (j, (0 : Fin 3)) ≠ (i, 0) := fun h => hne (congrArg Prod.fst h).symm
  simp [P, f, hne_pair] at hev

/-- Any three distinct vertices in a generic configuration are non-collinear. -/
theorem not_collinear_of_isGenericConfig {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : IsGenericConfig p) {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  intro hcol
  obtain ⟨d, hd⟩ := (collinear_iff_of_mem (Set.mem_insert (p i) _)).mp hcol
  obtain ⟨r₁, hr₁⟩ := hd (p j) (by simp)
  obtain ⟨r₂, hr₂⟩ := hd (p k) (by simp)
  have h01 : (p j 0 - p i 0) * (p k 1 - p i 1) - (p j 1 - p i 1) * (p k 0 - p i 0) = 0 := by
    have hj0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hr₁
    have hj1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hr₁
    have hk0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hr₂
    have hk1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hr₂
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj0 hj1 hk0 hk1
    rw [hj0, hj1, hk0, hk1]; ring
  let x : V → Fin 3 → MvPolynomial (V × Fin 3) ℤ := fun v a => MvPolynomial.X (v, a)
  let P : MvPolynomial (V × Fin 3) ℤ :=
    (x j 0 - x i 0) * (x k 1 - x i 1) - (x j 1 - x i 1) * (x k 0 - x i 0)
  have hP0 : MvPolynomial.aeval (configToVec p) P = 0 := by
    simpa [P, x, configToVec_apply] using h01
  let f : V × Fin 3 → ℤ := fun va => if va = (j, 0) then 1 else if va = (k, 1) then 1 else 0
  have hev := congrArg (MvPolynomial.aeval f) (hp.eq_zero_of_aeval_eq_zero P hP0)
  have hval : f (i, 0) = 0 ∧ f (i, 1) = 0 ∧ f (j, 0) = 1 ∧ f (j, 1) = 0 ∧
      f (k, 0) = 0 ∧ f (k, 1) = 1 := by simp [f, hij, hik, hjk, hjk.symm]
  simp [P, x, hval] at hev

private lemma det_vecCons_three (r0 r1 r2 : Fin 3 → ℝ) :
    Matrix.det ![r0, r1, r2] =
      r0 0 * (r1 1 * r2 2 - r1 2 * r2 1) -
      r0 1 * (r1 0 * r2 2 - r1 2 * r2 0) +
      r0 2 * (r1 0 * r2 1 - r1 1 * r2 0) := by
  have h := Matrix.det_fin_three (![r0, r1, r2] : Matrix (Fin 3) (Fin 3) ℝ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  linarith

private lemma generic_det_three_ne_zero {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : IsGenericConfig p) {i j k l : V} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Matrix.det ![(p j - p i).ofLp, (p k - p i).ofLp, (p l - p i).ofLp] ≠ 0 := by
  classical
  intro hdet
  let x : V → Fin 3 → MvPolynomial (V × Fin 3) ℤ := fun v a => MvPolynomial.X (v, a)
  let u : Fin 3 → MvPolynomial (V × Fin 3) ℤ := fun a => x j a - x i a
  let v : Fin 3 → MvPolynomial (V × Fin 3) ℤ := fun a => x k a - x i a
  let w : Fin 3 → MvPolynomial (V × Fin 3) ℤ := fun a => x l a - x i a
  let P : MvPolynomial (V × Fin 3) ℤ :=
    u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0)
  have hP0 : MvPolynomial.aeval (configToVec p) P = 0 := by
    rw [det_vecCons_three] at hdet
    simpa [P, u, v, w, x, configToVec_apply, PiLp.sub_apply] using hdet
  let f : V × Fin 3 → ℤ := fun va =>
    if va = (j, 0) ∨ va = (k, 1) ∨ va = (l, 2) then 1 else 0
  have hev := congrArg (MvPolynomial.aeval f) (hp.eq_zero_of_aeval_eq_zero P hP0)
  have hf : ∀ a : Fin 3, f (i, a) = 0 := fun a => by simp [f, hij, hik, hil]
  have hval : f (j, 0) = 1 ∧ f (j, 1) = 0 ∧ f (j, 2) = 0 ∧
      f (k, 0) = 0 ∧ f (k, 1) = 1 ∧ f (k, 2) = 0 ∧
      f (l, 0) = 0 ∧ f (l, 1) = 0 ∧ f (l, 2) = 1 := by
    simp [f, hjk, hjl, hkl, hjk.symm, hjl.symm, hkl.symm]
  simp [P, u, v, w, x, hf, hval] at hev

/-- Any four distinct vertices in a generic configuration are affinely independent in `ℝ³`. -/
theorem affineIndependent_four_of_isGenericConfig {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : IsGenericConfig p) {i j k l : V} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    AffineIndependent ℝ ![p i, p j, p k, p l] := by
  have hdet := generic_det_three_ne_zero hp hij hik hil hjk hjl hkl
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p i, p j, p k, p l] 0,
    Fintype.linearIndependent_iff]
  intro c hc idx
  have huniv : (Finset.univ : Finset { x : Fin 4 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
  have hvec : ∀ r : Fin 3, c ⟨1, by decide⟩ * (p j - p i) r +
      c ⟨2, by decide⟩ * (p k - p i) r + c ⟨3, by decide⟩ * (p l - p i) r = 0 := fun r => by
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v r) hc
    rw [huniv] at hr
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton,
      PiLp.zero_apply, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hr
    linarith
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![(p j - p i).ofLp, (p k - p i).ofLp, (p l - p i).ofLp]
  let v : Fin 3 → ℝ := ![c ⟨1, by decide⟩, c ⟨2, by decide⟩, c ⟨3, by decide⟩]
  have hT : Mᵀ *ᵥ v = 0 := by
    rw [← Matrix.vecMul_transpose]
    ext r
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, v, M, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    exact hvec r
  have hv0 : v = 0 := by
    by_contra hvne
    have hdetMt : Matrix.det Mᵀ = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hT⟩
    rw [Matrix.det_transpose] at hdetMt
    exact hdet hdetMt
  rcases idx with ⟨m, hm⟩
  fin_cases m
  · exact absurd rfl hm
  · exact congrFun hv0 0
  · exact congrFun hv0 1
  · exact congrFun hv0 2

/-- Any four distinct vertices in a generic configuration do not lie in a common affine plane
`affinePlane b c` (`b ≠ 0`). -/
theorem not_coplanar_of_isGenericConfig {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : IsGenericConfig p) {i j k l : V} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {b : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hb : b ≠ 0) :
    ¬ (∀ v ∈ ({i, j, k, l} : Set V), p v ∈ affinePlane b c) := by
  intro hplane
  have hi : ⟪p i, b⟫_ℝ = c := hplane i (by simp)
  have hj : ⟪p j, b⟫_ℝ = c := hplane j (by simp)
  have hk : ⟪p k, b⟫_ℝ = c := hplane k (by simp)
  have hl : ⟪p l, b⟫_ℝ = c := hplane l (by simp)
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![(p j - p i).ofLp, (p k - p i).ofLp, (p l - p i).ofLp]
  have hMb : M *ᵥ b.ofLp = 0 := by
    ext r
    have hd : ∀ v : V, ⟪p v, b⟫_ℝ = c → (p v - p i).ofLp ⬝ᵥ b.ofLp = 0 := fun v hv => by
      have h0 : ⟪p v - p i, b⟫_ℝ = 0 := by rw [inner_sub_left, hv, hi, sub_self]
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using h0
    fin_cases r
    · simp only [M, Matrix.mulVec]; exact hd j hj
    · simp only [M, Matrix.mulVec]; exact hd k hk
    · simp only [M, Matrix.mulVec]; exact hd l hl
  have hb0 : b.ofLp ≠ 0 := fun h => hb (PiLp.ext (congrFun h))
  have hdet0 : Matrix.det M = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨b.ofLp, hb0, hMb⟩
  exact generic_det_three_ne_zero hp hij hik hil hjk hjl hkl hdet0

end GenericConfiguration

/-! ### Section VI: 8-Node Non-Generic Cube Simulation Network & Joint Non-Vacuity -/

section SimulationNetwork

/-- Edge-list adjacency relation on `Fin n`. -/
@[expose] def sim8ListAdj {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) : Prop :=
  u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)

instance instDecidableRelSim8ListAdj {n : ℕ} (edges : List (Fin n × Fin n)) :
    DecidableRel (sim8ListAdj edges) :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

/-- Undirected `SimpleGraph (Fin n)` induced by a finite edge list. -/
@[expose] def sim8MkGraph {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj := sim8ListAdj edges
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Node coordinates `p₁, …, p₈` (indexed by `Fin 8`) of the 3-D cube network in Section VI
(`bare_jrnl.tex`, lines 1171–1176; Fig. `\ref{case9}` / `network.pdf`). -/
def sim8Points : Fin 8 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![20, -20, -20]
  | 1 => WithLp.toLp 2 ![20, 20, -20]
  | 2 => WithLp.toLp 2 ![-20, 20, -20]
  | 3 => WithLp.toLp 2 ![20, 20, 20]
  | 4 => WithLp.toLp 2 ![-20, -20, -20]
  | 5 => WithLp.toLp 2 ![20, -20, 20]
  | 6 => WithLp.toLp 2 ![-20, 20, 20]
  | 7 => WithLp.toLp 2 ![-20, -20, 20]

/-- Anchor predicate for the 4-anchor Section VI network: nodes `p₁, p₂, p₃, p₄` (`0..3`). -/
def sim8IsAnchor (v : Fin 8) : Prop := v.val < 4

instance instDecidablePredSim8IsAnchor : DecidablePred sim8IsAnchor :=
  fun v => inferInstanceAs (Decidable (v.val < 4))

/-- Edge list of the 18-edge 8-node cube graph from Fig. `\ref{case9}`. -/
@[expose] def sim8Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
   (2, 3), (2, 4), (2, 6), (3, 5), (3, 6), (3, 7), (4, 7), (5, 7), (6, 7)]

/-- The 18-edge 8-node cube graph from Fig. `\ref{case9}` (`network.pdf`). -/
@[expose] def sim8Graph : SimpleGraph (Fin 8) := sim8MkGraph sim8Edges

instance instDecidableRelSim8GraphAdj : DecidableRel sim8Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (sim8ListAdj sim8Edges u v))

/-- The Section VI configuration `sim8Points` is non-generic because
`p₄ - p₆ - p₇ + p₈ = 0` (`sim8Points 3 - sim8Points 5 - sim8Points 6 + sim8Points 7 = 0`). -/
theorem sim8Points_not_isGenericConfig : ¬ IsGenericConfig sim8Points := by
  classical
  intro hgen
  let x : Fin 8 → Fin 3 → MvPolynomial (Fin 8 × Fin 3) ℤ := fun v a => MvPolynomial.X (v, a)
  let P : MvPolynomial (Fin 8 × Fin 3) ℤ := x 3 0 - x 5 0 - x 6 0 + x 7 0
  have hP0 : MvPolynomial.aeval (configToVec sim8Points) P = 0 := by
    simp [P, x, configToVec_apply, sim8Points]
  let f : Fin 8 × Fin 3 → ℤ := fun va => if va = (3, 0) then 1 else 0
  have hev := congrArg (MvPolynomial.aeval f) (hgen.eq_zero_of_aeval_eq_zero P hP0)
  simp [P, x, f] at hev

/-- Nodes `p₄, p₆, p₇, p₈` of `sim8Points` lie on the horizontal affine plane `z = 20`. -/
theorem sim8Points_coplanar_four :
    ∀ v ∈ ({3, 5, 6, 7} : Set (Fin 8)),
      sim8Points v ∈ affinePlane (WithLp.toLp 2 ![0, 0, 1]) 20 := by
  intro v hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    simp [mem_affinePlane, PiLp.inner_apply, Fin.sum_univ_three, sim8Points]

/-- `sim8Points` is injective (all 8 nodes are pairwise distinct). -/
theorem sim8Points_injective : Function.Injective sim8Points := by
  intro u v huv
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) huv
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) huv
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) huv
  fin_cases u <;> fin_cases v <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sim8Points,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 ⊢ <;>
    linarith

/-- Assumption 2 (`\label{ass3}`) holds for `(sim8Graph, sim8IsAnchor, sim8Points)`. -/
theorem sim8Graph_isThreeDimLocNetworkAssump :
    IsThreeDimLocNetworkAssump sim8Graph sim8IsAnchor sim8Points := by
  refine ⟨sim8Points_injective, fun i hi => ?_, fun i hi => ?_⟩
  · fin_cases i <;> simp [sim8IsAnchor] at hi <;> decide
  · fin_cases i <;> simp [sim8IsAnchor] at hi <;> decide

/-- The four anchor nodes of `sim8Points` are affinely independent in `ℝ³`. -/
theorem sim8Anchors_affineIndependent :
    AffineIndependent ℝ ![sim8Points 0, sim8Points 1, sim8Points 2, sim8Points 3] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ
    ![sim8Points 0, sim8Points 1, sim8Points 2, sim8Points 3] 1, Fintype.linearIndependent_iff]
  intro c hc idx
  have huniv : (Finset.univ : Finset { x : Fin 4 // x ≠ 1 }) =
      {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hc
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
  have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hc
  rw [huniv] at hc0 hc1 hc2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, PiLp.zero_apply,
    vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    sim8Points] at hc0 hc1 hc2
  have h10 : c ⟨0, by decide⟩ = 0 := by linarith
  have h12 : c ⟨2, by decide⟩ = 0 := by linarith
  have h13 : c ⟨3, by decide⟩ = 0 := by linarith
  rcases idx with ⟨m, hm⟩
  fin_cases m
  · exact h10
  · exact absurd rfl hm
  · exact h12
  · exact h13

/-- The four anchor nodes `{0, 1, 2, 3}` of `sim8Points` are non-coplanar. -/
theorem sim8Anchors_not_coplanar :
    ∀ (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ), b ≠ 0 →
      ¬ (∀ v : Fin 8, sim8IsAnchor v → sim8Points v ∈ affinePlane b c) := by
  intro b c hb hplane
  have h0 : ⟪sim8Points 0, b⟫_ℝ = c := hplane 0 (by decide)
  have h1 : ⟪sim8Points 1, b⟫_ℝ = c := hplane 1 (by decide)
  have h2 : ⟪sim8Points 2, b⟫_ℝ = c := hplane 2 (by decide)
  have h3 : ⟪sim8Points 3, b⟫_ℝ = c := hplane 3 (by decide)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  apply hb
  ext a
  fin_cases a <;> simp <;> linarith

/-- Anchor vertices `0, 1, 2` of `sim8Points` are non-collinear. -/
theorem sim8Anchors_not_collinear :
    ¬ Collinear ℝ ({sim8Points 0, sim8Points 1, sim8Points 2} :
      Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  obtain ⟨d, hd⟩ := (collinear_iff_of_mem (Set.mem_insert (sim8Points 0) _)).mp hcol
  obtain ⟨r₁, hr₁⟩ := hd (sim8Points 1) (by simp)
  obtain ⟨r₂, hr₂⟩ := hd (sim8Points 2) (by simp)
  have hj0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hr₁
  have hj1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hr₁
  have hk0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hr₂
  have hk1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hr₂
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sim8Points,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hj0 hj1 hk0 hk1
  nlinarith

private lemma sim8_disp_constraints
    {μ : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → Fin 4 → ℝ}
    (h4 : IsDispConstraint sim8Points 4 0 1 2 7 (μ (4, 0, 1, 2, 7)))
    (h5 : IsDispConstraint sim8Points 5 0 1 3 7 (μ (5, 0, 1, 3, 7)))
    (h6 : IsDispConstraint sim8Points 6 1 2 3 7 (μ (6, 1, 2, 3, 7)))
    (h7 : IsDispConstraint sim8Points 7 3 4 5 6 (μ (7, 3, 4, 5, 6)))
    {q : Fin 8 → EuclideanSpace ℝ (Fin 3)}
    (hq4 : dispVecEval (μ (4, 0, 1, 2, 7)) q (4, 0, 1, 2, 7) = 0)
    (hq5 : dispVecEval (μ (5, 0, 1, 3, 7)) q (5, 0, 1, 3, 7) = 0)
    (hq6 : dispVecEval (μ (6, 1, 2, 3, 7)) q (6, 1, 2, 3, 7) = 0)
    (hq7 : dispVecEval (μ (7, 3, 4, 5, 6)) q (7, 3, 4, 5, 6) = 0) :
    q 4 = q 0 - q 1 + q 2 ∧ q 5 = q 0 - q 1 + q 3 ∧
      q 6 = -q 1 + q 2 + q 3 ∧ q 7 = -q 3 + q 5 + q 6 := by
  have solve4 : ∀ {i j k h l : Fin 8} {c : Fin 4 → ℝ} {b0 b1 b2 b3 : ℝ},
      IsDispConstraint sim8Points i j k h l c →
      dispVecEval c q (i, j, k, h, l) = 0 →
      (c 0 = b0 * c 0 ∧ c 1 = b1 * c 0 ∧ c 2 = b2 * c 0 ∧ c 3 = b3 * c 0) →
      b0 = 1 →
      (b0 • q j + b1 • q k + b2 • q h + b3 • q l = (b0 + b1 + b2 + b3) • q i) := by
    intro i j k h l c b0 b1 b2 b3 hc hq ⟨_, hb1, hb2, hb3⟩ hb0_eq
    have hc0 : c 0 ≠ 0 := by
      intro h0
      apply hc.2
      ext idx
      fin_cases idx <;> simp [hb1, hb2, hb3, h0]
    ext a
    have ha := congrArg (· a) hq
    simp only [dispVecEval_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul] at ha
    rw [hb1, hb2, hb3] at ha
    have ha' : c 0 * (q j a + b1 * q k a + b2 * q h a + b3 * q l a -
        (1 + b1 + b2 + b3) * q i a) = 0 := by linarith
    have hzero := (mul_eq_zero.mp ha').resolve_left hc0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0_eq]
    linarith
  have hd4 : (μ (4, 0, 1, 2, 7) 0 = 1 * μ (4, 0, 1, 2, 7) 0) ∧
      (μ (4, 0, 1, 2, 7) 1 = (-1) * μ (4, 0, 1, 2, 7) 0) ∧
      (μ (4, 0, 1, 2, 7) 2 = 1 * μ (4, 0, 1, 2, 7) 0) ∧
      (μ (4, 0, 1, 2, 7) 3 = 0 * μ (4, 0, 1, 2, 7) 0) := by
    have ha0 := congrArg (· 0) h4.1; have ha1 := congrArg (· 1) h4.1
    have ha2 := congrArg (· 2) h4.1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha0 ha1 ha2
    refine ⟨by ring, by linarith, by linarith, by linarith⟩
  have hd5 : (μ (5, 0, 1, 3, 7) 0 = 1 * μ (5, 0, 1, 3, 7) 0) ∧
      (μ (5, 0, 1, 3, 7) 1 = (-1) * μ (5, 0, 1, 3, 7) 0) ∧
      (μ (5, 0, 1, 3, 7) 2 = 1 * μ (5, 0, 1, 3, 7) 0) ∧
      (μ (5, 0, 1, 3, 7) 3 = 0 * μ (5, 0, 1, 3, 7) 0) := by
    have ha0 := congrArg (· 0) h5.1; have ha1 := congrArg (· 1) h5.1
    have ha2 := congrArg (· 2) h5.1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha0 ha1 ha2
    refine ⟨by ring, by linarith, by linarith, by linarith⟩
  have hd6 : (μ (6, 1, 2, 3, 7) 0 = 1 * μ (6, 1, 2, 3, 7) 0) ∧
      (μ (6, 1, 2, 3, 7) 1 = (-1) * μ (6, 1, 2, 3, 7) 0) ∧
      (μ (6, 1, 2, 3, 7) 2 = (-1) * μ (6, 1, 2, 3, 7) 0) ∧
      (μ (6, 1, 2, 3, 7) 3 = 0 * μ (6, 1, 2, 3, 7) 0) := by
    have ha0 := congrArg (· 0) h6.1; have ha1 := congrArg (· 1) h6.1
    have ha2 := congrArg (· 2) h6.1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha0 ha1 ha2
    refine ⟨by ring, by linarith, by linarith, by linarith⟩
  have hd7 : (μ (7, 3, 4, 5, 6) 0 = 1 * μ (7, 3, 4, 5, 6) 0) ∧
      (μ (7, 3, 4, 5, 6) 1 = 0 * μ (7, 3, 4, 5, 6) 0) ∧
      (μ (7, 3, 4, 5, 6) 2 = (-1) * μ (7, 3, 4, 5, 6) 0) ∧
      (μ (7, 3, 4, 5, 6) 3 = (-1) * μ (7, 3, 4, 5, 6) 0) := by
    have ha0 := congrArg (· 0) h7.1; have ha1 := congrArg (· 1) h7.1
    have ha2 := congrArg (· 2) h7.1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha0 ha1 ha2
    refine ⟨by ring, by linarith, by linarith, by linarith⟩
  have r4 := solve4 h4 hq4 hd4 rfl
  have r5 := solve4 h5 hq5 hd5 rfl
  have r6 := solve4 h6 hq6 hd6 rfl
  have r7 := solve4 h7 hq7 hd7 rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a; have ha := congrArg (· a) r4; simp at ha ⊢; linarith
  · ext a; have ha := congrArg (· a) r5; simp at ha ⊢; linarith
  · ext a; have ha := congrArg (· a) r6; simp at ha ⊢; linarith
  · ext a; have ha := congrArg (· a) r7; simp at ha ⊢; linarith

private lemma sim8_trivial_cancel (dq : Fin 8 → EuclideanSpace ℝ (Fin 3)) :
    ∃ triv ∈ trivialMotionSubspace sim8Points,
      (dq - triv) 0 = 0 ∧ (dq - triv) 1 = 0 ∧ (dq - triv) 2 2 = 0 := by
  let s : ℝ := (dq 1 1 - dq 0 1) / 40
  let a1 : ℝ := (dq 1 2 - dq 0 2) / 40
  let a2 : ℝ := (dq 2 2 - dq 1 2) / 40
  let a3 : ℝ := (dq 0 0 - dq 1 0) / 40
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![![0, -a3, a2], ![a3, 0, -a1], ![-a2, a1, 0]]
  have hA : A ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := by
    change star A = -A
    ext r c
    rw [Matrix.star_apply, Matrix.neg_apply, star_trivial]
    fin_cases r <;> fin_cases c <;> simp [A]
  let t : EuclideanSpace ℝ (Fin 3) := dq 0 - (s • sim8Points 0 + A.toEuclideanLin (sim8Points 0))
  let triv : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
    fun v => s • sim8Points v + A.toEuclideanLin (sim8Points v) + t
  refine ⟨triv, (mem_trivialMotionSubspace_iff sim8Points triv).mpr ⟨s, A, t, hA, fun _ => rfl⟩,
    ?_, ?_, ?_⟩
  · ext a; simp [triv, t]
  · ext a
    simp only [Pi.sub_apply, triv, t, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, sim8Points, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fin_cases a <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, A, s, a1, a2, a3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  · simp only [Pi.sub_apply, triv, t, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, sim8Points, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [A, s, a1, a2, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma sim8_four_angle_kill {w : Fin 8 × Fin 8 × Fin 8 → ℝ × ℝ}
    (h013 : IsAnglePairConstraint sim8Points 0 1 3 (w (0, 1, 3)).1 (w (0, 1, 3)).2)
    (h014 : IsAnglePairConstraint sim8Points 0 1 4 (w (0, 1, 4)).1 (w (0, 1, 4)).2)
    (h123 : IsAnglePairConstraint sim8Points 1 2 3 (w (1, 2, 3)).1 (w (1, 2, 3)).2)
    (h124 : IsAnglePairConstraint sim8Points 1 2 4 (w (1, 2, 4)).1 (w (1, 2, 4)).2)
    {dq' : Fin 8 → EuclideanSpace ℝ (Fin 3)}
    (hd0 : dq' 0 = 0) (hd1 : dq' 1 = 0) (hd22 : dq' 2 2 = 0) (hd4 : dq' 4 = dq' 2)
    (ha013 : anglePairDeriv (w (0, 1, 3)) sim8Points dq' (0, 1, 3) = 0)
    (ha014 : anglePairDeriv (w (0, 1, 4)) sim8Points dq' (0, 1, 4) = 0)
    (ha123 : anglePairDeriv (w (1, 2, 3)) sim8Points dq' (1, 2, 3) = 0)
    (ha124 : anglePairDeriv (w (1, 2, 4)) sim8Points dq' (1, 2, 4) = 0) :
    dq' 3 2 = 0 ∧ dq' 2 1 = 0 ∧ dq' 3 0 = 0 ∧ dq' 2 0 = 0 := by
  have hz3 : dq' 3 2 = 0 := by
    rw [isAnglePairConstraint_iff] at h013
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h013
    have hw : (w (0, 1, 3)).2 = -(w (0, 1, 3)).1 := by linarith [h013.1]
    have hw1 : (w (0, 1, 3)).1 ≠ 0 := fun h0 => h013.2 (by simp [hw, h0])
    rw [anglePairDeriv_eq_inner_diff] at ha013
    simp only [hd0, hd1, sub_zero, zero_sub, inner_zero_right, add_zero, hw, PiLp.inner_apply,
      PiLp.sub_apply, PiLp.neg_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha013
    have hmul : (w (0, 1, 3)).1 * dq' 3 2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hw1
  have hy2 : dq' 2 1 = 0 := by
    rw [isAnglePairConstraint_iff] at h014
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h014
    have hw2 : (w (0, 1, 4)).2 = 0 := by linarith [h014.1]
    have hw1 : (w (0, 1, 4)).1 ≠ 0 := fun h0 => h014.2 (by simp [hw2, h0])
    rw [anglePairDeriv_eq_inner_diff] at ha014
    simp only [hd0, hd1, hd4, sub_zero, inner_zero_right, add_zero, hw2, zero_mul,
      PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha014
    have hmul : (w (0, 1, 4)).1 * dq' 2 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hw1
  have hx3 : dq' 3 0 = 0 := by
    rw [isAnglePairConstraint_iff] at h123
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h123
    have hw2 : (w (1, 2, 3)).2 = 0 := by linarith [h123.1]
    have hw1 : (w (1, 2, 3)).1 ≠ 0 := fun h0 => h123.2 (by simp [hw2, h0])
    rw [anglePairDeriv_eq_inner_diff] at ha123
    simp only [hd1, hd22, hz3, sub_zero, hw2, zero_mul, add_zero, PiLp.inner_apply,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, sim8Points,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha123
    have hmul : (w (1, 2, 3)).1 * dq' 3 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hw1
  have hx2 : dq' 2 0 = 0 := by
    rw [isAnglePairConstraint_iff] at h124
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h124
    have hw : (w (1, 2, 4)).2 = -(w (1, 2, 4)).1 := by linarith [h124.1]
    have hw1 : (w (1, 2, 4)).1 ≠ 0 := fun h0 => h124.2 (by simp [hw, h0])
    rw [anglePairDeriv_eq_inner_diff] at ha124
    simp only [hd1, hd4, sub_zero, zero_sub, sub_self, inner_zero_right, add_zero, hw,
      PiLp.inner_apply, PiLp.sub_apply, PiLp.neg_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hy2, zero_mul, mul_zero] at ha124
    have hmul : (w (1, 2, 4)).1 * dq' 2 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hw1
  exact ⟨hz3, hy2, hx3, hx2⟩

/-- The 18-edge Section VI cube network `(sim8Graph, sim8Points)` is infinitesimally
angle-displacement rigid for every valid weight assignment `(w, μ)`. -/
theorem sim8_isInfinitesimallyAngleDispRigid
    {w : Fin 8 × Fin 8 × Fin 8 → ℝ × ℝ}
    {μ : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → Fin 4 → ℝ}
    (hw : ∀ t ∈ angleTripleFinset sim8Graph,
      IsAnglePairConstraint sim8Points t.1 t.2.1 t.2.2 (w t).1 (w t).2)
    (hμ : ∀ t ∈ dispTupleFinset sim8Graph,
      IsDispConstraint sim8Points t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (μ t)) :
    IsInfinitesimallyAngleDispRigid sim8Graph w μ sim8Points := by
  have hp0 : angleDispFun sim8Graph w μ sim8Points = 0 := by
    rw [angleDispFun_eq_zero_iff, angleFun_def, dispFun_def, angleFunOn_eq_zero_iff,
      dispFunOn_eq_zero_iff]
    exact ⟨fun t ht => (hw t ht).1, fun t ht => (hμ t ht).1⟩
  rw [isInfinitesimallyAngleDispRigid_iff_finrank_ker_eq_seven sim8Graph hp0
    sim8Anchors_not_collinear]
  have hle := trivialMotionSubspace_le_ker_rigidityMapOn (angleTripleFinset sim8Graph)
    (dispTupleFinset sim8Graph) w μ hp0
  have hker : LinearMap.ker (rigidityMap sim8Graph w μ sim8Points) =
      trivialMotionSubspace sim8Points := by
    refine le_antisymm (fun dq hdq => ?_) hle
    obtain ⟨triv, htriv, hd0, hd1, hd22⟩ := sim8_trivial_cancel dq
    let dq' := dq - triv
    have hd0' : dq' 0 = 0 := hd0
    have hd1' : dq' 1 = 0 := hd1
    have hd22' : dq' 2 2 = 0 := hd22
    have hdq' : dq' ∈ LinearMap.ker (rigidityMap sim8Graph w μ sim8Points) :=
      (LinearMap.ker _).sub_mem hdq (hle htriv)
    rw [LinearMap.mem_ker] at hdq'
    have hdisp : ∀ t ∈ dispTupleFinset sim8Graph, dispVecEval (μ t) dq' t = 0 := fun t ht => by
      ext a
      simpa [rigidityMap_def, rigidityMapOn_def] using
        congrArg (· (Sum.inr (⟨t, ht⟩, a))) hdq'
    have hang : ∀ t ∈ angleTripleFinset sim8Graph, anglePairDeriv (w t) sim8Points dq' t = 0 :=
      fun t ht => by
        simpa [rigidityMap_def, rigidityMapOn_def] using
          congrArg (· (Sum.inl ⟨t, ht⟩)) hdq'
    have h4m : (4, 0, 1, 2, 7) ∈ dispTupleFinset sim8Graph := by rw [mem_dispTupleFinset]; decide
    have h5m : (5, 0, 1, 3, 7) ∈ dispTupleFinset sim8Graph := by rw [mem_dispTupleFinset]; decide
    have h6m : (6, 1, 2, 3, 7) ∈ dispTupleFinset sim8Graph := by rw [mem_dispTupleFinset]; decide
    have h7m : (7, 3, 4, 5, 6) ∈ dispTupleFinset sim8Graph := by rw [mem_dispTupleFinset]; decide
    have m013 : (0, 1, 3) ∈ angleTripleFinset sim8Graph := by rw [mem_angleTripleFinset]; decide
    have m014 : (0, 1, 4) ∈ angleTripleFinset sim8Graph := by rw [mem_angleTripleFinset]; decide
    have m015 : (0, 1, 5) ∈ angleTripleFinset sim8Graph := by rw [mem_angleTripleFinset]; decide
    have m123 : (1, 2, 3) ∈ angleTripleFinset sim8Graph := by rw [mem_angleTripleFinset]; decide
    have m124 : (1, 2, 4) ∈ angleTripleFinset sim8Graph := by rw [mem_angleTripleFinset]; decide
    obtain ⟨hq4, hq5, hq6, hq7⟩ := sim8_disp_constraints (hμ _ h4m) (hμ _ h5m) (hμ _ h6m)
      (hμ _ h7m) (hdisp _ h4m) (hdisp _ h5m) (hdisp _ h6m) (hdisp _ h7m)
    rw [hd0', hd1', sub_zero, zero_add] at hq4 hq5
    rw [hd1', neg_zero, zero_add] at hq6
    obtain ⟨hz3, hy2, hx3, hx2⟩ := sim8_four_angle_kill (hw _ m013) (hw _ m014) (hw _ m123)
      (hw _ m124) hd0' hd1' hd22' hq4 (hang _ m013) (hang _ m014) (hang _ m123) (hang _ m124)
    have hy3 : dq' 3 1 = 0 := by
      have h015 := hw _ m015
      have ha015 := hang _ m015
      rw [isAnglePairConstraint_iff] at h015
      simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h015
      have hw2 : (w (0, 1, 5)).2 = 0 := by linarith [h015.1]
      have hw1 : (w (0, 1, 5)).1 ≠ 0 := fun h0 => h015.2 (by simp [hw2, h0])
      rw [anglePairDeriv_eq_inner_diff] at ha015
      simp only [hd0', hd1', hq5, sub_zero, inner_zero_right, add_zero, hw2, zero_mul,
        PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha015
      have hmul : (w (0, 1, 5)).1 * dq' 3 1 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hw1
    have hd2 : dq' 2 = 0 := by
      ext a; fin_cases a <;> simp [hx2, hy2, hd22']
    have hd3 : dq' 3 = 0 := by
      ext a; fin_cases a <;> simp [hx3, hy3, hz3]
    have hdq'0 : dq' = 0 := by
      ext v a
      fin_cases v <;> simp [hd0', hd1', hd2, hd3, hq4, hq5, hq6, hq7]
    have heq : dq = triv := sub_eq_zero.mp hdq'0
    exact heq ▸ htriv
  rw [hker]
  exact finrank_trivialMotionSubspace_eq_seven_of_not_collinear sim8Anchors_not_collinear

/-- The 4-anchor Section VI cube network `(sim8Graph, sim8IsAnchor, sim8Points)` is
localizable for every valid displacement weight assignment `μ`. -/
theorem sim8_isLocalizable {μ : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → Fin 4 → ℝ}
    (hμ : ∀ t ∈ dispTupleFinset sim8Graph,
      IsDispConstraint sim8Points t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (μ t)) :
    IsLocalizable sim8Graph μ sim8IsAnchor sim8Points := by
  have hp0 : dispFun sim8Graph μ sim8Points = 0 := by
    rw [dispFun_def, dispFunOn_eq_zero_iff]; exact fun t ht => (hμ t ht).1
  rw [isLocalizable_iff_eq_of_sol sim8Graph μ hp0]
  intro q hq
  rw [isProblem1Sol_iff, dispFun_def, dispFunOn_eq_zero_iff] at hq
  have h4m : (4, 0, 1, 2, 7) ∈ dispTupleFinset sim8Graph := by rw [mem_dispTupleFinset]; decide
  have h5m : (5, 0, 1, 3, 7) ∈ dispTupleFinset sim8Graph := by rw [mem_dispTupleFinset]; decide
  have h6m : (6, 1, 2, 3, 7) ∈ dispTupleFinset sim8Graph := by rw [mem_dispTupleFinset]; decide
  have h7m : (7, 3, 4, 5, 6) ∈ dispTupleFinset sim8Graph := by rw [mem_dispTupleFinset]; decide
  obtain ⟨hq4, hq5, hq6, hq7⟩ := sim8_disp_constraints (hμ _ h4m) (hμ _ h5m) (hμ _ h6m)
    (hμ _ h7m) (hq.1 _ h4m) (hq.1 _ h5m) (hq.1 _ h6m) (hq.1 _ h7m)
  have qa0 : q 0 = sim8Points 0 := hq.2 0 (by decide)
  have qa1 : q 1 = sim8Points 1 := hq.2 1 (by decide)
  have qa2 : q 2 = sim8Points 2 := hq.2 2 (by decide)
  have qa3 : q 3 = sim8Points 3 := hq.2 3 (by decide)
  rw [qa0, qa1, qa2] at hq4; rw [qa0, qa1, qa3] at hq5; rw [qa1, qa2, qa3] at hq6; rw [qa3] at hq7
  have qp4 : q 4 = sim8Points 4 := by rw [hq4]; ext a; fin_cases a <;> simp [sim8Points]
  have qp5 : q 5 = sim8Points 5 := by rw [hq5]; ext a; fin_cases a <;> simp [sim8Points]
  have qp6 : q 6 = sim8Points 6 := by rw [hq6]; ext a; fin_cases a <;> simp [sim8Points]
  have qp7 : q 7 = sim8Points 7 := by
    rw [hq7, qp5, qp6]; ext a; fin_cases a <;> simp [sim8Points]
  ext v a; fin_cases v <;> simp [qa0, qa1, qa2, qa3, qp4, qp5, qp6, qp7]

/-- The free-free information matrix `infoFF` of the 4-anchor Section VI network is positive
definite for all valid displacement weights `μ` and arbitrary `w`. -/
theorem sim8_infoFF_posDef (w : Fin 8 × Fin 8 × Fin 8 → ℝ × ℝ)
    {μ : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → Fin 4 → ℝ}
    (hμ : ∀ t ∈ dispTupleFinset sim8Graph,
      IsDispConstraint sim8Points t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (μ t)) :
    (infoFF sim8Graph w μ sim8IsAnchor sim8Points).PosDef :=
  infoFF_posDef_of_isLocalizable sim8Graph w μ sim8IsAnchor
    (by rw [dispFun_def, dispFunOn_eq_zero_iff]; exact fun t ht => (hμ t ht).1)
    (sim8_isLocalizable hμ)

/-- No graph on `Fin 8` with only `4` anchors (`sim8IsAnchor`) can satisfy anchor-only
infinitesimal rigidity `IsInfinitesimallyAnchorAngleDispRigid`, because `4` anchors carry at most
`4` anchor triangles while global affine motions form a `12`-dimensional space
(`12 - 4 = 8 > 7`). -/
theorem sim8_not_isInfinitesimallyAnchorAngleDispRigid (G : SimpleGraph (Fin 8))
    [DecidableRel G.Adj] (w : Fin 8 × Fin 8 × Fin 8 → ℝ × ℝ)
    (μ : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → Fin 4 → ℝ) :
    ¬ IsInfinitesimallyAnchorAngleDispRigid G w μ sim8IsAnchor sim8Points := by
  intro hrig
  have hp0 := anchorAngleDispFun_eq_zero_of_isInfinitesimallyAnchorAngleDispRigid G hrig
  rw [anchorAngleDispFun_def, angleDispFunOn_eq_zero_iff, dispFunOn_eq_zero_iff] at hp0
  have hd0 := hp0.2
  let φ : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] (Fin 8 → EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun ⟨M, t⟩ v => (Matrix.of M).toEuclideanLin (sim8Points v) + WithLp.toLp 2 t
      map_add' := fun ⟨M₁, t₁⟩ ⟨M₂, t₂⟩ => funext fun v => by
        change (Matrix.of (M₁ + M₂)).toEuclideanLin (sim8Points v) + WithLp.toLp 2 (t₁ + t₂) =
          ((Matrix.of M₁).toEuclideanLin (sim8Points v) + WithLp.toLp 2 t₁) +
          ((Matrix.of M₂).toEuclideanLin (sim8Points v) + WithLp.toLp 2 t₂)
        rw [show Matrix.of (M₁ + M₂) = Matrix.of M₁ + Matrix.of M₂ from rfl,
          show WithLp.toLp 2 (t₁ + t₂) = WithLp.toLp 2 t₁ + WithLp.toLp 2 t₂ from rfl,
          map_add Matrix.toEuclideanLin, LinearMap.add_apply]
        abel
      map_smul' := fun c ⟨M, t⟩ => funext fun v => by
        change (Matrix.of (c • M)).toEuclideanLin (sim8Points v) + WithLp.toLp 2 (c • t) =
          c • ((Matrix.of M).toEuclideanLin (sim8Points v) + WithLp.toLp 2 t)
        rw [show Matrix.of (c • M) = c • Matrix.of M from rfl,
          map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, smul_add]
        rfl }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨M, t⟩ h0
    have hdiff : ∀ v : Fin 8, (Matrix.of M).toEuclideanLin (sim8Points v - sim8Points 1) = 0 :=
      fun v => by
        have hv := congrFun h0 v
        have h1 := congrFun h0 1
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hv h1
        rw [map_sub]
        calc
          (Matrix.of M).toEuclideanLin (sim8Points v) -
              (Matrix.of M).toEuclideanLin (sim8Points 1)
            = ((Matrix.of M).toEuclideanLin (sim8Points v) + WithLp.toLp 2 t) -
                ((Matrix.of M).toEuclideanLin (sim8Points 1) + WithLp.toLp 2 t) := by abel
          _ = 0 - 0 := by rw [hv, h1]
          _ = 0 := sub_zero 0
    have hc0 : ∀ r : Fin 3, M r 0 = 0 := fun r => by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x r) (hdiff 2)
      simp only [Matrix.toLpLin_apply, Matrix.of_apply, PiLp.sub_apply, PiLp.zero_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h
      linarith
    have hc1 : ∀ r : Fin 3, M r 1 = 0 := fun r => by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x r) (hdiff 0)
      simp only [Matrix.toLpLin_apply, Matrix.of_apply, PiLp.sub_apply, PiLp.zero_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h
      linarith
    have hc2 : ∀ r : Fin 3, M r 2 = 0 := fun r => by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x r) (hdiff 3)
      simp only [Matrix.toLpLin_apply, Matrix.of_apply, PiLp.sub_apply, PiLp.zero_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h
      linarith
    have hM : M = 0 := by ext r c; fin_cases c <;> simp [hc0 r, hc1 r, hc2 r]
    have ht : t = 0 := by
      have h1 := congrFun h0 1
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hM] at h1
      ext a
      have ha := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x a) h1
      simp only [Matrix.toLpLin_apply, Matrix.of_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, zero_mul, add_zero, PiLp.add_apply, PiLp.zero_apply] at ha
      simpa using ha
    exact Prod.ext hM ht
  let π : EuclideanSpace ℝ (↥(anchorAngleTripleFinset G sim8IsAnchor) ⊕
        ↥(dispTupleFinset G) × Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ ↥(anchorAngleTripleFinset G sim8IsAnchor) :=
    { toFun := fun v => WithLp.toLp 2 fun t => v (Sum.inl t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ := π.comp ((anchorRigidityMap G w μ sim8IsAnchor sim8Points).comp φ)
  have hdim_dom : Module.finrank ℝ ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) = 12 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Module.finrank_fin_fun]
    norm_num
  have hsub_set : anchorAngleTripleFinset G sim8IsAnchor ⊆
      {(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)} := by
    rintro ⟨i, j, k⟩ ht
    rw [mem_anchorAngleTripleFinset, mem_angleTripleFinset] at ht
    rcases ht with ⟨⟨_, _, _, hij, hjk⟩, hi, hj, hk⟩
    simp only [sim8IsAnchor] at hi hj hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    omega
  have hdim_cod : Module.finrank ℝ (EuclideanSpace ℝ ↥(anchorAngleTripleFinset G sim8IsAnchor)) ≤
      4 := by
    rw [finrank_euclideanSpace, Fintype.card_coe]
    exact (Finset.card_le_card hsub_set).trans (by decide)
  have hker_ψ : 8 ≤ Module.finrank ℝ (LinearMap.ker ψ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ
    have hrg := (Submodule.finrank_le (LinearMap.range ψ)).trans hdim_cod
    omega
  have hmap_le : (LinearMap.ker ψ).map φ ≤
      LinearMap.ker (anchorRigidityMap G w μ sim8IsAnchor sim8Points) := by
    rintro _ ⟨⟨M, t⟩, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker]
    ext row
    rcases row with u | ⟨⟨u, hu⟩, b⟩
    · exact congrArg (fun x => x.ofLp u) hx
    · have hu0 : dispVecEval (μ u) (φ (M, t)) u = 0 := by
        have hvec : dispVecEval (μ u) (φ (M, t)) u =
            (Matrix.of M).toEuclideanLin (dispVecEval (μ u) sim8Points u) := by
          have hsub : ∀ v : Fin 8, φ (M, t) v - φ (M, t) u.1 =
              (Matrix.of M).toEuclideanLin (sim8Points v - sim8Points u.1) := fun v => by
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_sub]; abel
          simp only [dispVecEval_def, hsub, map_add, map_smul]
        rw [hvec, hd0 u hu, map_zero]
      have hub := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x b) hu0
      simpa [anchorRigidityMap_def, rigidityMapOn_def] using hub
  have h8 :
      8 ≤ Module.finrank ℝ (LinearMap.ker (anchorRigidityMap G w μ sim8IsAnchor sim8Points)) := by
    calc
      8 ≤ Module.finrank ℝ (LinearMap.ker ψ) := hker_ψ
      _ = Module.finrank ℝ ((LinearMap.ker ψ).map φ) :=
        (Submodule.equivMapOfInjective φ hφ_inj (LinearMap.ker ψ)).finrank_eq
      _ ≤ Module.finrank ℝ (LinearMap.ker (anchorRigidityMap G w μ sim8IsAnchor sim8Points)) :=
        Submodule.finrank_mono hmap_le
  have h7 := hrig.2
  omega

/-- Anchor predicate for the 5-anchor refinement of the Section VI cube: nodes `p₁, …, p₅`. -/
def sim8Anchor5IsAnchor (v : Fin 8) : Prop := v.val < 5

instance instDecidablePredSim8Anchor5IsAnchor : DecidablePred sim8Anchor5IsAnchor :=
  fun v => inferInstanceAs (Decidable (v.val < 5))

/-- Edge list of the 5-anchor refinement of `sim8Graph`. -/
@[expose] def sim8Anchor5Edges : List (Fin 8 × Fin 8) :=
  (0, 2) :: (3, 4) :: sim8Edges

/-- 5-anchor refinement of `sim8Graph` obtained by adding edges `(0, 2)` and `(3, 4)`. -/
@[expose] def sim8Anchor5Graph : SimpleGraph (Fin 8) := sim8MkGraph sim8Anchor5Edges

instance instDecidableRelSim8Anchor5GraphAdj : DecidableRel sim8Anchor5Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (sim8ListAdj sim8Anchor5Edges u v))

/-- Assumption 2 (`\label{ass3}`) holds for
`(sim8Anchor5Graph, sim8Anchor5IsAnchor, sim8Points)`. -/
theorem sim8Anchor5Graph_isThreeDimLocNetworkAssump :
    IsThreeDimLocNetworkAssump sim8Anchor5Graph sim8Anchor5IsAnchor sim8Points := by
  refine ⟨sim8Points_injective, fun i hi => ?_, fun i hi => ?_⟩
  · fin_cases i <;> simp [sim8Anchor5IsAnchor] at hi <;> decide
  · fin_cases i <;> simp [sim8Anchor5IsAnchor] at hi <;> decide

/-- The 5-anchor refinement `(sim8Anchor5Graph, sim8Anchor5IsAnchor, sim8Points)` is
infinitesimally anchor-angle-displacement rigid for every valid weight assignment `(w, μ)`. -/
theorem sim8Anchor5_isInfinitesimallyAnchorAngleDispRigid
    {w : Fin 8 × Fin 8 × Fin 8 → ℝ × ℝ}
    {μ : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → Fin 4 → ℝ}
    (hw : ∀ t ∈ anchorAngleTripleFinset sim8Anchor5Graph sim8Anchor5IsAnchor,
      IsAnglePairConstraint sim8Points t.1 t.2.1 t.2.2 (w t).1 (w t).2)
    (hμ : ∀ t ∈ dispTupleFinset sim8Anchor5Graph,
      IsDispConstraint sim8Points t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (μ t)) :
    IsInfinitesimallyAnchorAngleDispRigid sim8Anchor5Graph w μ sim8Anchor5IsAnchor sim8Points := by
  have hp0 : anchorAngleDispFun sim8Anchor5Graph w μ sim8Anchor5IsAnchor sim8Points = 0 := by
    rw [anchorAngleDispFun_def, angleDispFunOn_eq_zero_iff, angleFunOn_eq_zero_iff,
      dispFunOn_eq_zero_iff]
    exact ⟨fun t ht => (hw t ht).1, fun t ht => (hμ t ht).1⟩
  have hle := trivialMotionSubspace_le_ker_rigidityMapOn
    (anchorAngleTripleFinset sim8Anchor5Graph sim8Anchor5IsAnchor)
    (dispTupleFinset sim8Anchor5Graph) w μ hp0
  have hker : LinearMap.ker (anchorRigidityMap sim8Anchor5Graph w μ sim8Anchor5IsAnchor
      sim8Points) = trivialMotionSubspace sim8Points := by
    refine le_antisymm (fun dq hdq => ?_) hle
    obtain ⟨triv, htriv, hd0, hd1, hd22⟩ := sim8_trivial_cancel dq
    let dq' := dq - triv
    have hd0' : dq' 0 = 0 := hd0
    have hd1' : dq' 1 = 0 := hd1
    have hd22' : dq' 2 2 = 0 := hd22
    have hdq' : dq' ∈ LinearMap.ker (anchorRigidityMap sim8Anchor5Graph w μ
        sim8Anchor5IsAnchor sim8Points) := (LinearMap.ker _).sub_mem hdq (hle htriv)
    rw [LinearMap.mem_ker] at hdq'
    have hdisp : ∀ t ∈ dispTupleFinset sim8Anchor5Graph, dispVecEval (μ t) dq' t = 0 :=
      fun t ht => by
        ext a
        simpa [anchorRigidityMap_def, rigidityMapOn_def] using
          congrArg (· (Sum.inr (⟨t, ht⟩, a))) hdq'
    have hang : ∀ t ∈ anchorAngleTripleFinset sim8Anchor5Graph sim8Anchor5IsAnchor,
        anglePairDeriv (w t) sim8Points dq' t = 0 := fun t ht => by
      simpa [anchorRigidityMap_def, rigidityMapOn_def] using congrArg (· (Sum.inl ⟨t, ht⟩)) hdq'
    have h4m : (4, 0, 1, 2, 7) ∈ dispTupleFinset sim8Anchor5Graph := by
      rw [mem_dispTupleFinset]; decide
    have h5m : (5, 0, 1, 3, 7) ∈ dispTupleFinset sim8Anchor5Graph := by
      rw [mem_dispTupleFinset]; decide
    have h6m : (6, 1, 2, 3, 7) ∈ dispTupleFinset sim8Anchor5Graph := by
      rw [mem_dispTupleFinset]; decide
    have h7m : (7, 3, 4, 5, 6) ∈ dispTupleFinset sim8Anchor5Graph := by
      rw [mem_dispTupleFinset]; decide
    have m013 : (0, 1, 3) ∈ anchorAngleTripleFinset sim8Anchor5Graph sim8Anchor5IsAnchor := by
      rw [mem_anchorAngleTripleFinset, mem_angleTripleFinset]; decide
    have m014 : (0, 1, 4) ∈ anchorAngleTripleFinset sim8Anchor5Graph sim8Anchor5IsAnchor := by
      rw [mem_anchorAngleTripleFinset, mem_angleTripleFinset]; decide
    have m123 : (1, 2, 3) ∈ anchorAngleTripleFinset sim8Anchor5Graph sim8Anchor5IsAnchor := by
      rw [mem_anchorAngleTripleFinset, mem_angleTripleFinset]; decide
    have m124 : (1, 2, 4) ∈ anchorAngleTripleFinset sim8Anchor5Graph sim8Anchor5IsAnchor := by
      rw [mem_anchorAngleTripleFinset, mem_angleTripleFinset]; decide
    have m134 : (1, 3, 4) ∈ anchorAngleTripleFinset sim8Anchor5Graph sim8Anchor5IsAnchor := by
      rw [mem_anchorAngleTripleFinset, mem_angleTripleFinset]; decide
    obtain ⟨hq4, hq5, hq6, hq7⟩ := sim8_disp_constraints (hμ _ h4m) (hμ _ h5m) (hμ _ h6m)
      (hμ _ h7m) (hdisp _ h4m) (hdisp _ h5m) (hdisp _ h6m) (hdisp _ h7m)
    rw [hd0', hd1', sub_zero, zero_add] at hq4 hq5
    rw [hd1', neg_zero, zero_add] at hq6
    obtain ⟨hz3, hy2, hx3, hx2⟩ := sim8_four_angle_kill (hw _ m013) (hw _ m014) (hw _ m123)
      (hw _ m124) hd0' hd1' hd22' hq4 (hang _ m013) (hang _ m014) (hang _ m123) (hang _ m124)
    have hd2 : dq' 2 = 0 := by ext a; fin_cases a <;> simp [hx2, hy2, hd22']
    have hd4 : dq' 4 = 0 := by rw [hq4, hd2]
    have hy3 : dq' 3 1 = 0 := by
      have h134 := hw _ m134
      have ha134 := hang _ m134
      rw [isAnglePairConstraint_iff] at h134
      simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h134
      have hw2 : (w (1, 3, 4)).2 = 0 := by linarith [h134.1]
      have hw1 : (w (1, 3, 4)).1 ≠ 0 := fun h0 => h134.2 (by simp [hw2, h0])
      rw [anglePairDeriv_eq_inner_diff] at ha134
      simp only [hd1', hd4, hx3, sub_zero, add_zero, hw2, zero_mul, PiLp.inner_apply,
        PiLp.sub_apply, PiLp.zero_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        sim8Points, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha134
      have hmul : (w (1, 3, 4)).1 * dq' 3 1 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hw1
    have hd3 : dq' 3 = 0 := by ext a; fin_cases a <;> simp [hx3, hy3, hz3]
    have hdq'0 : dq' = 0 := by
      ext v a
      fin_cases v <;> simp [hd0', hd1', hd2, hd3, hd4, hq5, hq6, hq7]
    exact (sub_eq_zero.mp hdq'0).symm ▸ htriv
  refine ⟨hker, ?_⟩
  rw [hker]
  exact finrank_trivialMotionSubspace_eq_seven_of_not_collinear sim8Anchors_not_collinear

/-- The 5-anchor refinement `(sim8Anchor5Graph, sim8Anchor5IsAnchor, sim8Points)` is
localizable for every valid displacement weight assignment `μ`. -/
theorem sim8Anchor5_isLocalizable {μ : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → Fin 4 → ℝ}
    (hμ : ∀ t ∈ dispTupleFinset sim8Anchor5Graph,
      IsDispConstraint sim8Points t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (μ t)) :
    IsLocalizable sim8Anchor5Graph μ sim8Anchor5IsAnchor sim8Points := by
  have hp0 : dispFun sim8Anchor5Graph μ sim8Points = 0 := by
    rw [dispFun_def, dispFunOn_eq_zero_iff]; exact fun t ht => (hμ t ht).1
  rw [isLocalizable_iff_eq_of_sol sim8Anchor5Graph μ hp0]
  intro q hq
  rw [isProblem1Sol_iff, dispFun_def, dispFunOn_eq_zero_iff] at hq
  have h4m : (4, 0, 1, 2, 7) ∈ dispTupleFinset sim8Anchor5Graph := by
    rw [mem_dispTupleFinset]; decide
  have h5m : (5, 0, 1, 3, 7) ∈ dispTupleFinset sim8Anchor5Graph := by
    rw [mem_dispTupleFinset]; decide
  have h6m : (6, 1, 2, 3, 7) ∈ dispTupleFinset sim8Anchor5Graph := by
    rw [mem_dispTupleFinset]; decide
  have h7m : (7, 3, 4, 5, 6) ∈ dispTupleFinset sim8Anchor5Graph := by
    rw [mem_dispTupleFinset]; decide
  obtain ⟨_, hq5, hq6, hq7⟩ := sim8_disp_constraints (hμ _ h4m) (hμ _ h5m) (hμ _ h6m)
    (hμ _ h7m) (hq.1 _ h4m) (hq.1 _ h5m) (hq.1 _ h6m) (hq.1 _ h7m)
  have qa0 : q 0 = sim8Points 0 := hq.2 0 (by decide)
  have qa1 : q 1 = sim8Points 1 := hq.2 1 (by decide)
  have qa2 : q 2 = sim8Points 2 := hq.2 2 (by decide)
  have qa3 : q 3 = sim8Points 3 := hq.2 3 (by decide)
  have qa4 : q 4 = sim8Points 4 := hq.2 4 (by decide)
  rw [qa0, qa1, qa3] at hq5; rw [qa1, qa2, qa3] at hq6; rw [qa3] at hq7
  have qp5 : q 5 = sim8Points 5 := by rw [hq5]; ext a; fin_cases a <;> simp [sim8Points]
  have qp6 : q 6 = sim8Points 6 := by rw [hq6]; ext a; fin_cases a <;> simp [sim8Points]
  have qp7 : q 7 = sim8Points 7 := by
    rw [hq7, qp5, qp6]; ext a; fin_cases a <;> simp [sim8Points]
  ext v a; fin_cases v <;> simp [qa0, qa1, qa2, qa3, qa4, qp5, qp6, qp7]

/-- Joint intended-domain non-vacuity check on the Section VI non-generic cube configuration:
canonical angle-displacement weights simultaneously satisfy Assumption 2, zero residual,
infinitesimal rigidity, localizability, positive definiteness of `D_ff`, and Theorem 10. -/
theorem joint_nonvacuity_sim8 :
    let w : Fin 8 × Fin 8 × Fin 8 → ℝ × ℝ :=
      fun t => canonicalAnglePairWeights sim8Points t.1 t.2.1 t.2.2
    let μ : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → Fin 4 → ℝ :=
      fun t => canonicalDispWeights sim8Points t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
    let _ : Nonempty (FreeIdx (Fin 8) sim8IsAnchor) := ⟨(⟨4, by decide⟩, 0)⟩
    ¬ IsGenericConfig sim8Points ∧
      IsThreeDimLocNetworkAssump sim8Graph sim8IsAnchor sim8Points ∧
      angleDispFun sim8Graph w μ sim8Points = 0 ∧
      IsInfinitesimallyAngleDispRigid sim8Graph w μ sim8Points ∧
      IsLocalizable sim8Graph μ sim8IsAnchor sim8Points ∧
      (infoFF sim8Graph w μ sim8IsAnchor sim8Points).PosDef ∧
      IsThreeDimLocNetworkAssump sim8Anchor5Graph sim8Anchor5IsAnchor sim8Points ∧
      IsInfinitesimallyAnchorAngleDispRigid sim8Anchor5Graph w μ sim8Anchor5IsAnchor sim8Points ∧
      IsLocalizable sim8Anchor5Graph μ sim8Anchor5IsAnchor sim8Points ∧
      (∃ hD : (infoFF sim8Graph w μ sim8IsAnchor sim8Points).PosDef,
        0 < smallestEigenvalue (infoFF sim8Graph w μ sim8IsAnchor sim8Points) hD ∧
        ∀ ΔD_ff : Matrix (FreeIdx (Fin 8) sim8IsAnchor) (FreeIdx (Fin 8) sim8IsAnchor) ℝ,
          l2OpNorm ΔD_ff < smallestEigenvalue (infoFF sim8Graph w μ sim8IsAnchor sim8Points) hD →
          IsUnit (infoFF sim8Graph w μ sim8IsAnchor sim8Points + ΔD_ff)) := by
  intro w μ _
  have hw : ∀ t : Fin 8 × Fin 8 × Fin 8,
      IsAnglePairConstraint sim8Points t.1 t.2.1 t.2.2 (w t).1 (w t).2 := fun t =>
    isAnglePairConstraint_canonicalAnglePairWeights sim8Points t.1 t.2.1 t.2.2
  have hμ : ∀ t : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8,
      IsDispConstraint sim8Points t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (μ t) := fun t =>
    isDispConstraint_canonicalDispWeights sim8Points t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  have hdisp : dispFun sim8Graph μ sim8Points = 0 := by
    rw [dispFun_def, dispFunOn_eq_zero_iff]; exact fun t _ => (hμ t).1
  have hloc := sim8_isLocalizable (fun t _ => hμ t)
  have hD := infoFF_posDef_of_isLocalizable sim8Graph w μ sim8IsAnchor hdisp hloc
  refine ⟨sim8Points_not_isGenericConfig, sim8Graph_isThreeDimLocNetworkAssump,
    angleDispFun_canonical_eq_zero sim8Graph sim8Points,
    sim8_isInfinitesimallyAngleDispRigid (fun t _ => hw t) (fun t _ => hμ t), hloc, hD,
    sim8Anchor5Graph_isThreeDimLocNetworkAssump,
    sim8Anchor5_isInfinitesimallyAnchorAngleDispRigid (fun t _ => hw t) (fun t _ => hμ t),
    sim8Anchor5_isLocalizable (fun t _ => hμ t),
    hD, smallestEigenvalue_pos _ hD, fun ΔD_ff hΔ =>
      noisyInfoFF_isUnit_of_l2OpNorm_lt sim8Graph w μ sim8IsAnchor hdisp hloc ΔD_ff hΔ⟩

end SimulationNetwork

end Papers.arxiv_2312_11888
