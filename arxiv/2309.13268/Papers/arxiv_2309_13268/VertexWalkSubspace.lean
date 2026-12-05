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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2309_13268.SpectralWalk
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Johnson Vertex-Walk Space and Five-Dimensional Invariant Subspace `ℋ₀`

This module formalizes the combinatorial state space, phase-shift walk operators, **Condition 1**
(`cond:five`, `main.tex:248-250`), exact two-way class counting identities (`main.tex:266, 270`),
and exact intertwining onto the 5-dimensional invariant subspace `ℋ₀` (`main.tex:252-313`) of the
quantum vertex-walk on `SimpleGraph.johnsonGraph (Fin N) r` from Section 2.2 of Guanzhong Li and
Lvzhou Li, *Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`),
together with coordinate-sum helper `eucl_sum_apply` and uniform-state utilities.
-/

public section

namespace Papers.arxiv_2309_13268

open scoped InnerProductSpace BigOperators

/-! ### 1. Combinatorial Johnson Vertex-Walk State Space and Operators -/

/-- The Johnson graph `J(N, r)` on `r`-element subsets of `Fin N`, where `R` and `R'` are adjacent
iff `|R ∩ R'| + 1 = r`. -/
def johnsonGraph (N r : ℕ) : SimpleGraph { R : Finset (Fin N) // R.card = r } where
  Adj R R' := (R.1 ∩ R'.1).card + 1 = r
  symm := ⟨fun _ _ h ↦ by rw [Finset.inter_comm]; exact h⟩
  loopless := ⟨fun R h ↦ by rw [Finset.inter_self, R.2] at h; omega⟩

/-- State space `{ (R, y) : R ⊆ [N], |R| = r, y ∈ [N] \ R }` of the quantum vertex-walk on
the Johnson graph `johnsonGraph N r` (`main.tex:219`). -/
abbrev VertexWalkState (N r : ℕ) : Type :=
  { p : Finset (Fin N) × Fin N // p.1.card = r ∧ p.2 ∉ p.1 }

/-- Projection of a vertex-walk state `(R, y)` to its underlying vertex `R` of
`johnsonGraph N r`. -/
def VertexWalkState.vertex {N r : ℕ} (s : VertexWalkState N r) :
    { R : Finset (Fin N) // R.card = r } :=
  ⟨s.1.1, s.2.1⟩

/-- Removing `y'` from `R ∪ {y}` yields a neighbor in `johnsonGraph N r`. -/
theorem VertexWalkState.adj_of_exchange {N r : ℕ} (s : VertexWalkState N r) {y' : Fin N}
    (hy' : y' ∈ s.1.1) :
    (johnsonGraph N r).Adj s.vertex
      ⟨insert s.1.2 (s.1.1.erase y'), by
        have hmem : s.1.2 ∉ s.1.1.erase y' := fun h ↦ s.2.2 (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hmem, Finset.card_erase_of_mem hy']
        have hpos : 0 < s.1.1.card := Finset.card_pos.mpr ⟨y', hy'⟩
        omega⟩ := by
  change (s.1.1 ∩ insert s.1.2 (s.1.1.erase y')).card + 1 = r
  have h1 : s.1.1 ∩ insert s.1.2 (s.1.1.erase y') = s.1.1.erase y' := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxR, rfl | ⟨hxne, _⟩⟩
      · exact absurd hxR s.2.2
      · exact ⟨hxne, hxR⟩
    · rintro ⟨hxne, hxR⟩
      exact ⟨hxR, Or.inr ⟨hxne, hxR⟩⟩
  rw [h1, Finset.card_erase_of_mem hy']
  have hpos : 0 < s.1.1.card := Finset.card_pos.mpr ⟨y', hy'⟩
  omega

/-- Complex Hilbert space of the quantum vertex-walk on `J(N, r)`. -/
abbrev VertexWalkSpace (N r : ℕ) : Type :=
  EuclideanSpace ℂ (VertexWalkState N r)

/-- Basis ket `|s⟩` in `VertexWalkSpace N r`. -/
@[expose] noncomputable def vwKet {N r : ℕ} (s : VertexWalkState N r) : VertexWalkSpace N r :=
  EuclideanSpace.single s (1 : ℂ)

theorem vwKet_apply {N r : ℕ} (s t : VertexWalkState N r) :
    vwKet s t = if t = s then 1 else 0 := by
  simp [vwKet, EuclideanSpace.single]

theorem eucl_sum_apply {α ι : Type*} (S : Finset ι) (f : ι → EuclideanSpace ℂ α) (x : α) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

/-- Uniform superposition over a finset `S` of basis states. -/
@[expose] noncomputable def uniformState {α : Type*} [DecidableEq α] (S : Finset α) :
    EuclideanSpace ℂ α :=
  ((Real.sqrt (S.card : ℝ) : ℂ)⁻¹) • ∑ s ∈ S, EuclideanSpace.single s (1 : ℂ)

theorem uniformState_apply {α : Type*} [DecidableEq α] (S : Finset α) (x : α) :
    uniformState S x = if x ∈ S then ((Real.sqrt (S.card : ℝ) : ℂ)⁻¹) else 0 := by
  simp only [uniformState, PiLp.smul_apply, eucl_sum_apply, EuclideanSpace.single,
    PiLp.single_apply, smul_eq_mul]
  by_cases hx : x ∈ S <;> simp [hx]

theorem uniformState_mem_of_single_mem {α : Type*} [DecidableEq α] {S : Finset α}
    {M : Submodule ℂ (EuclideanSpace ℂ α)} (h : ∀ s ∈ S, EuclideanSpace.single s (1 : ℂ) ∈ M) :
    uniformState S ∈ M :=
  Submodule.smul_mem M _ (Submodule.sum_mem M fun s hs ↦ h s hs)

theorem norm_uniformState {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) : ‖uniformState S‖ = 1 := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsq : ‖uniformState S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : α, ‖uniformState S x‖ ^ 2 = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      intro x; rw [uniformState_apply]; split_ifs
      · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hpos.le]
      · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

theorem inner_uniformState_disjoint {α : Type*} [Fintype α] [DecidableEq α] {S T : Finset α}
    (hdisj : Disjoint S T) : ⟪uniformState S, uniformState T⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [uniformState_apply, uniformState_apply]
  by_cases hxS : x ∈ S
  · have hxT : x ∉ T := Finset.disjoint_left.mp hdisj hxS
    simp [hxS, hxT]
  · simp [hxS]

/-- Initial uniform state `|ψ₀⟩` of the quantum vertex-walk on `J(N, r)` (`main.tex:223-224`). -/
@[expose] noncomputable def vertexWalkInit (N r : ℕ) : VertexWalkSpace N r :=
  uniformState Finset.univ

theorem vertexWalkInit_apply (N r : ℕ) (s : VertexWalkState N r) :
    vertexWalkInit N r s = ((Real.sqrt (Fintype.card (VertexWalkState N r) : ℝ) : ℂ)⁻¹) := by
  simp [vertexWalkInit, uniformState_apply]

/-- Fiber `|R⟩ ⊗ |φ(R)⟩` of states sharing first register `R` (`main.tex:231`). -/
@[expose] noncomputable def vertexWalkPhiA (N r : ℕ) (R : Finset (Fin N)) : VertexWalkSpace N r :=
  uniformState (Finset.univ.filter fun s : VertexWalkState N r ↦ s.1.1 = R)

theorem vertexWalkPhiA_apply (N r : ℕ) (R : Finset (Fin N)) (s : VertexWalkState N r) :
    vertexWalkPhiA N r R s =
      if s.1.1 = R then
        ((Real.sqrt ((Finset.univ.filter fun t : VertexWalkState N r ↦ t.1.1 = R).card : ℝ) :
          ℂ)⁻¹) else 0 := by
  simp [vertexWalkPhiA, uniformState_apply]

/-- Fiber `|φ(T)⟩` of states sharing `R ∪ {y} = T` (`main.tex:237`). -/
@[expose] noncomputable def vertexWalkPhiB (N r : ℕ) (T : Finset (Fin N)) : VertexWalkSpace N r :=
  uniformState (Finset.univ.filter fun s : VertexWalkState N r ↦ insert s.1.2 s.1.1 = T)

theorem vertexWalkPhiB_apply (N r : ℕ) (T : Finset (Fin N)) (s : VertexWalkState N r) :
    vertexWalkPhiB N r T s =
      if insert s.1.2 s.1.1 = T then
        ((Real.sqrt ((Finset.univ.filter fun t : VertexWalkState N r ↦
          insert t.1.2 t.1.1 = T).card : ℝ) : ℂ)⁻¹) else 0 := by
  simp [vertexWalkPhiB, uniformState_apply]

/-- Subspace spanned by `{ |R⟩ ⊗ |φ(R)⟩ : |R| = r }` (`main.tex:230-231`). -/
@[expose] noncomputable def vertexWalkSubspaceA (N r : ℕ) : Submodule ℂ (VertexWalkSpace N r) :=
  Submodule.span ℂ (Set.range fun R : { R : Finset (Fin N) // R.card = r } ↦ vertexWalkPhiA N r R.1)

theorem map_vertexWalkSubspaceA {E : Type*} [AddCommGroup E] [Module ℂ E] (N r : ℕ)
    (f : VertexWalkSpace N r →ₗ[ℂ] E) :
    (vertexWalkSubspaceA N r).map f =
      Submodule.span ℂ (Set.range fun R : { R : Finset (Fin N) // R.card = r } ↦
        f (vertexWalkPhiA N r R.1)) := by
  rw [vertexWalkSubspaceA, Submodule.map_span, ← Set.range_comp]; rfl

/-- Subspace spanned by `{ |φ(T)⟩ : |T| = r + 1 }` (`main.tex:236-237`). -/
@[expose] noncomputable def vertexWalkSubspaceB (N r : ℕ) : Submodule ℂ (VertexWalkSpace N r) :=
  Submodule.span ℂ
    (Set.range fun T : { T : Finset (Fin N) // T.card = r + 1 } ↦ vertexWalkPhiB N r T.1)

theorem map_vertexWalkSubspaceB {E : Type*} [AddCommGroup E] [Module ℂ E] (N r : ℕ)
    (f : VertexWalkSpace N r →ₗ[ℂ] E) :
    (vertexWalkSubspaceB N r).map f =
      Submodule.span ℂ (Set.range fun T : { T : Finset (Fin N) // T.card = r + 1 } ↦
        f (vertexWalkPhiB N r T.1)) := by
  rw [vertexWalkSubspaceB, Submodule.map_span, ← Set.range_comp]; rfl

/-- First walk operator `U_A(θ₁) = I - (1 - e^{iθ₁}) P_A` (`main.tex:230`). -/
@[expose] noncomputable def vertexWalkUA (N r : ℕ) (θ₁ : ℝ) :
    VertexWalkSpace N r ≃ₗᵢ[ℂ] VertexWalkSpace N r :=
  phaseShift (vertexWalkSubspaceA N r) θ₁

/-- Second walk operator `U_B(θ₂) = I - (1 - e^{iθ₂}) P_B` (`main.tex:236`). -/
@[expose] noncomputable def vertexWalkUB (N r : ℕ) (θ₂ : ℝ) :
    VertexWalkSpace N r ≃ₗᵢ[ℂ] VertexWalkSpace N r :=
  phaseShift (vertexWalkSubspaceB N r) θ₂

/-- One step `U = U_B(θ₂) U_A(θ₁)` of the parameterized quantum vertex-walk on `J(N, r)`
(`main.tex:227`). -/
@[expose] noncomputable def vertexWalkStep (N r : ℕ) (θ₁ θ₂ : ℝ) :
    VertexWalkSpace N r ≃ₗᵢ[ℂ] VertexWalkSpace N r :=
  (vertexWalkUA N r θ₁).trans (vertexWalkUB N r θ₂)

/-- **Condition 1 (`cond:five`, `main.tex:248-250`)**: there exists a 2-element subset `K ⊆ [N]`
and `(j₀, l₀) ∈ {(0,0), (1,0), (2,0), (0,1), (1,1)}` such that the marked predicate `M` marks
precisely the states `(R, y)` with `|R ∩ K| = j₀` and `|{y} ∩ K| = l₀`. -/
@[expose] def Condition1 (N r : ℕ) (M : VertexWalkState N r → Prop) : Prop :=
  ∃ K : Finset (Fin N), K.card = 2 ∧
    ∃ j₀ l₀ : ℕ, ((j₀ ≤ 2 ∧ l₀ = 0) ∨ (j₀ ≤ 1 ∧ l₀ = 1)) ∧
      ∀ s : VertexWalkState N r,
        M s ↔ (s.1.1 ∩ K).card = j₀ ∧ ({s.1.2} ∩ K).card = l₀

/-! ### 2. Five-Dimensional Invariant Subspace `ℋ₀` and Exact Combinatorics -/

/-- Class index `(j, l)` corresponding to `Fin 5`: `0 ↦ (0,0)`, `1 ↦ (0,1)`, `2 ↦ (1,0)`,
`3 ↦ (1,1)`, `4 ↦ (2,0)` (`main.tex:254`). -/
@[expose] def vw5Pair : Fin 5 → ℕ × ℕ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 0)
  | ⟨3, _⟩ => (1, 1)
  | ⟨4, _⟩ => (2, 0)

/-- The 5 partition classes `S_j^l = { (R, y) : |R ∩ K| = j, |{y} ∩ K| = l }` (`main.tex:256`). -/
@[expose] def vertexWalkClass (N r : ℕ) (K : Finset (Fin N)) (i : Fin 5) :
    Finset (VertexWalkState N r) :=
  Finset.univ.filter fun s ↦
    (s.1.1 ∩ K).card = (vw5Pair i).1 ∧ ({s.1.2} ∩ K).card = (vw5Pair i).2

theorem mem_vertexWalkClass {N r : ℕ} {K : Finset (Fin N)} {i : Fin 5} {s : VertexWalkState N r} :
    s ∈ vertexWalkClass N r K i ↔
      (s.1.1 ∩ K).card = (vw5Pair i).1 ∧ ({s.1.2} ∩ K).card = (vw5Pair i).2 := by
  simp [vertexWalkClass]

/-- The 5 orthonormal basis vectors `|j, l⟩` spanning `ℋ₀` (`main.tex:254-256`). -/
@[expose] noncomputable def vw5BasisVec (N r : ℕ) (K : Finset (Fin N)) (i : Fin 5) :
    VertexWalkSpace N r :=
  uniformState (vertexWalkClass N r K i)

theorem vw5BasisVec_apply (N r : ℕ) (K : Finset (Fin N)) (i : Fin 5) (s : VertexWalkState N r) :
    vw5BasisVec N r K i s =
      if s ∈ vertexWalkClass N r K i then
        ((Real.sqrt ((vertexWalkClass N r K i).card : ℝ) : ℂ)⁻¹) else 0 :=
  uniformState_apply _ s

theorem vw5BasisVec_mem_of_vwKet_mem {N r : ℕ} {K : Finset (Fin N)} {i : Fin 5}
    {M : Submodule ℂ (VertexWalkSpace N r)} (h : ∀ s ∈ vertexWalkClass N r K i, vwKet s ∈ M) :
    vw5BasisVec N r K i ∈ M :=
  uniformState_mem_of_single_mem h

/-- The 5-dimensional invariant subspace `ℋ₀ = span { |0,0⟩, |0,1⟩, |1,0⟩, |1,1⟩, |2,0⟩ }`
(`main.tex:252-255`). -/
@[expose] noncomputable def vw5Subspace (N r : ℕ) (K : Finset (Fin N)) :
    Submodule ℂ (VertexWalkSpace N r) :=
  Submodule.span ℂ (Set.range (vw5BasisVec N r K))

private theorem card_singleton_inter_eq {α : Type*} [DecidableEq α] (y : α) (K : Finset α) :
    ({y} ∩ K).card = if y ∈ K then 1 else 0 := by
  by_cases hy : y ∈ K <;> simp [hy]

private theorem card_powersetCard_inter {N s j : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hjs : j ≤ s) :
    ((Finset.univ.powersetCard s).filter fun R : Finset (Fin N) ↦ (R ∩ K).card = j).card =
      (2 : ℕ).choose j * (N - 2).choose (s - j) := by
  set Kc : Finset (Fin N) := Finset.univ \ K
  have hKc : Kc.card = N - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hK]
  have hbij : ((Finset.univ.powersetCard s).filter fun R : Finset (Fin N) ↦
      (R ∩ K).card = j).card = (K.powersetCard j ×ˢ Kc.powersetCard (s - j)).card := by
    refine Finset.card_bij (fun R _ ↦ (R ∩ K, R \ K)) ?_ ?_ ?_
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hR
      simp only [Finset.mem_product, Finset.mem_powersetCard, Kc]
      refine ⟨⟨Finset.inter_subset_right, hR.2⟩, ⟨?_, ?_⟩⟩
      · intro x hx; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
      · have := Finset.card_sdiff_add_card_inter R K; omega
    · intro R₁ _ R₂ _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      rw [← Finset.sdiff_union_inter R₁ K, ← Finset.sdiff_union_inter R₂ K, h1, h2]
    · rintro ⟨A, B⟩ hAB
      simp only [Finset.mem_product, Finset.mem_powersetCard, Kc] at hAB
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        exact (Finset.mem_sdiff.mp (hAB.2.1 hxB)).2 (hAB.1.1 hxA)
      have hinter : (A ∪ B) ∩ K = A := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxK⟩
          · exact hxA
          · exact absurd hxK (Finset.mem_sdiff.mp (hAB.2.1 hxB)).2
        · intro hxA; exact ⟨Or.inl hxA, hAB.1.1 hxA⟩
      refine ⟨A ∪ B, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        rw [Finset.card_union_of_disjoint hdisj, hAB.1.2, hAB.2.2, hinter, hAB.1.2]
        exact ⟨by omega, rfl⟩
      · apply Prod.ext
        · exact hinter
        · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxA | hxB, hxK⟩
            · exact absurd (hAB.1.1 hxA) hxK
            · exact hxB
          · intro hxB; exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hAB.2.1 hxB)).2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hK, hKc]

private theorem card_filter_R_eq {N r : ℕ} (R : Finset (Fin N)) (hR : R.card = r) :
    (Finset.univ.filter fun s : VertexWalkState N r ↦ s.1.1 = R).card = N - r := by
  have hbij : (Finset.univ.filter fun s : VertexWalkState N r ↦ s.1.1 = R).card =
      (Finset.univ \ R).card := by
    refine Finset.card_bij (fun s _ ↦ s.1.2) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact hs ▸ s.2.2
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      exact Subtype.ext (Prod.ext (hs₁.trans hs₂.symm) h)
    · intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
      exact ⟨⟨(R, y), hR, hy⟩, by simp, rfl⟩
  rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hR]

private theorem card_filter_T_eq {N r : ℕ} (T : Finset (Fin N)) (hT : T.card = r + 1) :
    (Finset.univ.filter fun s : VertexWalkState N r ↦ insert s.1.2 s.1.1 = T).card = r + 1 := by
  have hbij : (Finset.univ.filter fun s : VertexWalkState N r ↦ insert s.1.2 s.1.1 = T).card =
      T.card := by
    refine Finset.card_bij (fun s _ ↦ s.1.2) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [← hs]; exact Finset.mem_insert_self _ _
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      have hR : s₁.1.1 = s₂.1.1 := by
        rw [← Finset.erase_insert s₁.2.2, ← Finset.erase_insert s₂.2.2, hs₁, hs₂, h]
      exact Subtype.ext (Prod.ext hR h)
    · intro y hy
      have hcard : (T.erase y).card = r := by rw [Finset.card_erase_of_mem hy, hT]; omega
      exact ⟨⟨(T.erase y, y), hcard, Finset.notMem_erase y T⟩,
        by simp [Finset.insert_erase hy], rfl⟩
  rw [hbij, hT]

private theorem card_filter_R_inter {N r j l : ℕ} {K R : Finset (Fin N)}
    (hK : K.card = 2) (hR : R.card = r) (hRK : (R ∩ K).card = j) (hl : l ≤ 1) :
    (Finset.univ.filter fun s : VertexWalkState N r ↦
      s.1.1 = R ∧ ({s.1.2} ∩ K).card = l).card =
      if l = 0 then N - 2 - (r - j) else 2 - j := by
  set Kc : Finset (Fin N) := Finset.univ \ K
  have hKc : Kc.card = N - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hK]
  split_ifs with hl0
  · subst hl0
    have hbij : (Finset.univ.filter fun s : VertexWalkState N r ↦
        s.1.1 = R ∧ ({s.1.2} ∩ K).card = 0).card = (Kc \ (R \ K)).card := by
      refine Finset.card_bij (fun s _ ↦ s.1.2) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, card_singleton_inter_eq] at hs
        have hyK : s.1.2 ∉ K := by intro h; simp [h] at hs
        simp only [Finset.mem_sdiff, Kc, Finset.mem_univ, true_and]
        exact ⟨hyK, fun h ↦ s.2.2 (hs.1 ▸ h.1)⟩
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        exact Subtype.ext (Prod.ext (hs₁.1.trans hs₂.1.symm) h)
      · intro y hy
        simp only [Finset.mem_sdiff, Kc, Finset.mem_univ, true_and] at hy
        refine ⟨⟨(R, y), hR, fun h ↦ hy.2 ⟨h, hy.1⟩⟩, ?_, rfl⟩
        simp [card_singleton_inter_eq, hy.1]
    have hsub : R \ K ⊆ Kc := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    have hRKc : (R \ K).card = r - j := by have := Finset.card_sdiff_add_card_inter R K; omega
    rw [hbij, Finset.card_sdiff_of_subset hsub, hKc, hRKc]
  · have hl1 : l = 1 := by omega
    subst hl1
    have hbij : (Finset.univ.filter fun s : VertexWalkState N r ↦
        s.1.1 = R ∧ ({s.1.2} ∩ K).card = 1).card = (K \ (R ∩ K)).card := by
      refine Finset.card_bij (fun s _ ↦ s.1.2) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, card_singleton_inter_eq] at hs
        have hyK : s.1.2 ∈ K := by by_contra h; simp [h] at hs
        simp only [Finset.mem_sdiff, Finset.mem_inter]; exact ⟨hyK, fun h ↦ s.2.2 (hs.1 ▸ h.1)⟩
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        exact Subtype.ext (Prod.ext (hs₁.1.trans hs₂.1.symm) h)
      · intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hy
        refine ⟨⟨(R, y), hR, fun h ↦ hy.2 ⟨h, hy.1⟩⟩, ?_, rfl⟩
        simp [card_singleton_inter_eq, hy.1]
    rw [hbij, Finset.card_sdiff_of_subset Finset.inter_subset_right, hK, hRK]

private theorem card_filter_T_inter {N r j l : ℕ} {K T : Finset (Fin N)}
    (hT : T.card = r + 1) (hTK : (T ∩ K).card = j) (hl : l ≤ 1) :
    (Finset.univ.filter fun s : VertexWalkState N r ↦
      insert s.1.2 s.1.1 = T ∧ ({s.1.2} ∩ K).card = l).card =
      if l = 0 then r + 1 - j else j := by
  have hbij_gen : ∀ (P : Fin N → Prop) [DecidablePred P] (A : Finset (Fin N)),
      (∀ y : Fin N, y ∈ A ↔ y ∈ T ∧ P y) →
      (Finset.univ.filter fun s : VertexWalkState N r ↦
        insert s.1.2 s.1.1 = T ∧ P s.1.2).card = A.card := fun P _ A hA ↦ by
    refine Finset.card_bij (fun s _ ↦ s.1.2) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact (hA _).mpr ⟨hs.1 ▸ Finset.mem_insert_self _ _, hs.2⟩
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      have hR : s₁.1.1 = s₂.1.1 := by
        rw [← Finset.erase_insert s₁.2.2, ← Finset.erase_insert s₂.2.2, hs₁.1, hs₂.1, h]
      exact Subtype.ext (Prod.ext hR h)
    · intro y hy
      obtain ⟨hyT, hPy⟩ := (hA y).mp hy
      have hcard : (T.erase y).card = r := by rw [Finset.card_erase_of_mem hyT, hT]; omega
      exact ⟨⟨(T.erase y, y), hcard, Finset.notMem_erase y T⟩,
        by simp [Finset.insert_erase hyT, hPy], rfl⟩
  split_ifs with hl0
  · subst hl0
    rw [hbij_gen (fun y ↦ ({y} ∩ K).card = 0) (T \ K) (fun y ↦ by
      simp only [Finset.mem_sdiff]; by_cases hy : y ∈ K <;> simp [hy])]
    have := Finset.card_sdiff_add_card_inter T K; omega
  · have hl1 : l = 1 := by omega
    subst hl1
    rw [hbij_gen (fun y ↦ ({y} ∩ K).card = 1) (T ∩ K) (fun y ↦ by
      simp only [Finset.mem_inter]; by_cases hy : y ∈ K <;> simp [hy]), hTK]

/-- Exact total cardinality `|VertexWalkState N r| = C(N, r) * (N - r)`. -/
theorem card_vertexWalkState (N r : ℕ) :
    Fintype.card (VertexWalkState N r) = N.choose r * (N - r) := by
  rw [← Finset.card_univ]
  have hpart : (Finset.univ : Finset (VertexWalkState N r)).card =
      ∑ R ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
        (Finset.univ.filter fun s : VertexWalkState N r ↦ s.1.1 = R).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext s; simp [Finset.mem_powersetCard, s.2.1]
    · intro R₁ _ R₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hpart]
  have hconst : ∑ R ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
      (Finset.univ.filter fun s : VertexWalkState N r ↦ s.1.1 = R).card =
      ∑ _R ∈ (Finset.univ : Finset (Fin N)).powersetCard r, (N - r) :=
    Finset.sum_congr rfl fun R hR ↦ card_filter_R_eq R (Finset.mem_powersetCard.mp hR).2
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Exact cardinality of `S_j^l` grouped by `R` (left-hand side of `main.tex:266, 270`). -/
theorem card_vertexWalkClass_left {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (j l : ℕ) (hjr : j ≤ r) (hl : l ≤ 1) :
    (Finset.univ.filter fun s : VertexWalkState N r ↦
        (s.1.1 ∩ K).card = j ∧ ({s.1.2} ∩ K).card = l).card =
      (2 : ℕ).choose j * (N - 2).choose (r - j) *
        (if l = 0 then N - 2 - (r - j) else 2 - j) := by
  set Rset : Finset (Finset (Fin N)) :=
    (Finset.univ.powersetCard r).filter fun R ↦ (R ∩ K).card = j
  have hpart : (Finset.univ.filter fun s : VertexWalkState N r ↦
      (s.1.1 ∩ K).card = j ∧ ({s.1.2} ∩ K).card = l).card =
      ∑ R ∈ Rset, (Finset.univ.filter fun s : VertexWalkState N r ↦
        s.1.1 = R ∧ ({s.1.2} ∩ K).card = l).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Rset,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨s.1.1, ⟨s.2.1, h1⟩, rfl, h2⟩,
        fun ⟨R, ⟨_, h1⟩, hR, h2⟩ ↦ ⟨hR ▸ h1, h2⟩⟩
    · intro R₁ _ R₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hfib : ∀ R ∈ Rset, (Finset.univ.filter fun s : VertexWalkState N r ↦
      s.1.1 = R ∧ ({s.1.2} ∩ K).card = l).card =
      if l = 0 then N - 2 - (r - j) else 2 - j := fun R hR ↦ by
    simp only [Rset, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hR
    exact card_filter_R_inter hK hR.1 hR.2 hl
  rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    card_powersetCard_inter hK hjr]

/-- Right-hand side counting identity for `S_j^0` (`main.tex:266`). -/
theorem card_vertexWalkClass_zero_right {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (j : ℕ) (hjr : j ≤ r) :
    (Finset.univ.filter fun s : VertexWalkState N r ↦
        (s.1.1 ∩ K).card = j ∧ ({s.1.2} ∩ K).card = 0).card =
      (2 : ℕ).choose j * (N - 2).choose (r + 1 - j) * (r + 1 - j) := by
  rw [card_vertexWalkClass_left hK j 0 hjr (by omega)]
  simp only [↓reduceIte]
  have h1 : (N - 2).choose (r - j) * (N - 2 - (r - j)) =
      (N - 2).choose (r - j + 1) * (r - j + 1) := by
    have := Nat.choose_succ_right_eq (N - 2) (r - j); omega
  have h2 : r - j + 1 = r + 1 - j := by omega
  rw [h2] at h1
  calc (2 : ℕ).choose j * (N - 2).choose (r - j) * (N - 2 - (r - j))
      = (2 : ℕ).choose j * ((N - 2).choose (r - j) * (N - 2 - (r - j))) := by ring
    _ = (2 : ℕ).choose j * ((N - 2).choose (r + 1 - j) * (r + 1 - j)) := by rw [h1]
    _ = (2 : ℕ).choose j * (N - 2).choose (r + 1 - j) * (r + 1 - j) := by ring

/-- Right-hand side counting identity for `S_j^1` (`main.tex:270`). -/
theorem card_vertexWalkClass_one_right {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (j : ℕ) (hjr : j ≤ r) :
    (Finset.univ.filter fun s : VertexWalkState N r ↦
        (s.1.1 ∩ K).card = j ∧ ({s.1.2} ∩ K).card = 1).card =
      (2 : ℕ).choose (j + 1) * (N - 2).choose (r - j) * (j + 1) := by
  rw [card_vertexWalkClass_left hK j 1 hjr (by omega)]
  simp only [one_ne_zero, ↓reduceIte]
  have h1 : (2 : ℕ).choose j * (2 - j) = (2 : ℕ).choose (j + 1) * (j + 1) := by
    have := Nat.choose_succ_right_eq 2 j; omega
  calc (2 : ℕ).choose j * (N - 2).choose (r - j) * (2 - j)
      = ((2 : ℕ).choose j * (2 - j)) * (N - 2).choose (r - j) := by ring
    _ = ((2 : ℕ).choose (j + 1) * (j + 1)) * (N - 2).choose (r - j) := by rw [h1]
    _ = (2 : ℕ).choose (j + 1) * (N - 2).choose (r - j) * (j + 1) := by ring

/-- Exact class probability `|S_j^l| / (C(N, r) (N - r))` for each of the 5 classes of `ℋ₀`. -/
@[expose] noncomputable def vw5Prob (N r : ℕ) : Fin 5 → ℝ
  | ⟨0, _⟩ => (((N : ℝ) - r - 1) * ((N : ℝ) - r - 2)) / ((N : ℝ) * ((N : ℝ) - 1))
  | ⟨1, _⟩ => (2 * ((N : ℝ) - r - 1)) / ((N : ℝ) * ((N : ℝ) - 1))
  | ⟨2, _⟩ => (2 * (r : ℝ) * ((N : ℝ) - r - 1)) / ((N : ℝ) * ((N : ℝ) - 1))
  | ⟨3, _⟩ => (2 * (r : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))
  | ⟨4, _⟩ => ((r : ℝ) * ((r : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))

theorem vw5Prob_zero (N r : ℕ) :
    vw5Prob N r 0 = (((N : ℝ) - r - 1) * ((N : ℝ) - r - 2)) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl

theorem vw5Prob_one (N r : ℕ) :
    vw5Prob N r 1 = (2 * ((N : ℝ) - r - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl

theorem vw5Prob_two (N r : ℕ) :
    vw5Prob N r 2 = (2 * (r : ℝ) * ((N : ℝ) - r - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl

theorem vw5Prob_three (N r : ℕ) :
    vw5Prob N r 3 = (2 * (r : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl

theorem vw5Prob_four (N r : ℕ) :
    vw5Prob N r 4 = ((r : ℝ) * ((r : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := rfl

private theorem choose_mul_sub_nat {n k : ℕ} (hk : k ≤ n) :
    n.choose k * (n - k) = n * (n - 1).choose k := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 := Nat.add_one_mul_choose_eq m k
    have h2 := Nat.choose_succ_right_eq (m + 1) k
    exact h2.symm.trans h1.symm

private theorem choose_mul_k_nat {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose k * k = n * (n - 1).choose (k - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ j => simpa using (Nat.add_one_mul_choose_eq m j).symm

/-- Exact real ratio `|S_j^l| / |VertexWalkState N r| = vw5Prob N r i`. -/
theorem card_vertexWalkClass_ratio {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (i : Fin 5) :
    ((vertexWalkClass N r K i).card : ℝ) / (Fintype.card (VertexWalkState N r) : ℝ) =
      vw5Prob N r i := by
  have hC0 : N * (N - 1) * (N - 2).choose r = (N - r) * (N - r - 1) * N.choose r := by
    have h1 := choose_mul_sub_nat (n := N) (k := r) (by omega)
    have h2 : (N - 1).choose r * (N - r - 1) = (N - 1) * (N - 2).choose r := by
      have := choose_mul_sub_nat (n := N - 1) (k := r) (by omega)
      have h3 : N - 1 - r = N - r - 1 := by omega
      simpa [Nat.sub_sub, h3] using this
    calc N * (N - 1) * (N - 2).choose r = N * ((N - 1) * (N - 2).choose r) := by ring
      _ = (N * (N - 1).choose r) * (N - r - 1) := by rw [← h2]; ring
      _ = (N - r) * (N - r - 1) * N.choose r := by rw [← h1]; ring
  have hC1 : N * (N - 1) * (N - 2).choose (r - 1) = r * (N - r) * N.choose r := by
    have h1 := choose_mul_sub_nat (n := N) (k := r) (by omega)
    have h2 : (N - 1).choose r * r = (N - 1) * (N - 2).choose (r - 1) := by
      have := choose_mul_k_nat (n := N - 1) (k := r) (by omega) (by omega)
      simpa [Nat.sub_sub] using this
    calc N * (N - 1) * (N - 2).choose (r - 1) = N * ((N - 1) * (N - 2).choose (r - 1)) := by ring
      _ = (N * (N - 1).choose r) * r := by rw [← h2]; ring
      _ = r * (N - r) * N.choose r := by rw [← h1]; ring
  have hC2 : N * (N - 1) * (N - 2).choose (r - 2) = r * (r - 1) * N.choose r := by
    have h1 := choose_mul_k_nat (n := N) (k := r) (by omega) (by omega)
    have h2 : (N - 1).choose (r - 1) * (r - 1) = (N - 1) * (N - 2).choose (r - 2) := by
      have := choose_mul_k_nat (n := N - 1) (k := r - 1) (by omega) (by omega)
      simpa [Nat.sub_sub] using this
    calc N * (N - 1) * (N - 2).choose (r - 2) = N * ((N - 1) * (N - 2).choose (r - 2)) := by ring
      _ = (N * (N - 1).choose (r - 1)) * (r - 1) := by rw [← h2]; ring
      _ = r * (r - 1) * N.choose r := by rw [← h1]; ring
  have hC0R : (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose r : ℝ) =
      ((N : ℝ) - r) * ((N : ℝ) - r - 1) * (N.choose r : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hC0
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : r ≤ N),
      Nat.cast_sub (by omega : 1 ≤ N - r), Nat.cast_one] at h; linarith only [h]
  have hC1R : (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose (r - 1) : ℝ) =
      (r : ℝ) * ((N : ℝ) - r) * (N.choose r : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hC1
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : r ≤ N),
      Nat.cast_one] at h; linarith only [h]
  have hC2R : (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose (r - 2) : ℝ) =
      (r : ℝ) * ((r : ℝ) - 1) * (N.choose r : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hC2
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one] at h; linarith only [h]
  have htot_pos : (0 : ℝ) < (Fintype.card (VertexWalkState N r) : ℝ) := by
    rw [card_vertexWalkState, Nat.cast_mul]
    have h1 : 0 < N.choose r := Nat.choose_pos (by omega)
    have h2 : 0 < N - r := by omega
    positivity
  have hden_ne : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := by
    have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 5 ≤ N)
    nlinarith only [hN5]
  have htot_eq : (Fintype.card (VertexWalkState N r) : ℝ) = (N.choose r : ℝ) * ((N : ℝ) - r) := by
    rw [card_vertexWalkState, Nat.cast_mul, Nat.cast_sub (by omega : r ≤ N)]
  have htot_ne : (N.choose r : ℝ) * ((N : ℝ) - r) ≠ 0 := by linarith only [htot_pos, htot_eq]
  fin_cases i
  · change ((Finset.univ.filter fun s : VertexWalkState N r ↦
      (s.1.1 ∩ K).card = 0 ∧ ({s.1.2} ∩ K).card = 0).card : ℝ) / _ = _
    rw [card_vertexWalkClass_left hK 0 0 (by omega) (by omega)]
    simp only [↓reduceIte, Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : r ≤ N - 2), Nat.cast_ofNat,
      vw5Prob, htot_eq]
    rw [div_eq_div_iff htot_ne hden_ne]
    linear_combination ((N : ℝ) - r - 2) * hC0R
  · change ((Finset.univ.filter fun s : VertexWalkState N r ↦
      (s.1.1 ∩ K).card = 0 ∧ ({s.1.2} ∩ K).card = 1).card : ℝ) / _ = _
    rw [card_vertexWalkClass_left hK 0 1 (by omega) (by omega)]
    simp only [one_ne_zero, ↓reduceIte, Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.cast_mul,
      Nat.cast_ofNat, vw5Prob, htot_eq]
    rw [div_eq_div_iff htot_ne hden_ne]
    linear_combination 2 * hC0R
  · change ((Finset.univ.filter fun s : VertexWalkState N r ↦
      (s.1.1 ∩ K).card = 1 ∧ ({s.1.2} ∩ K).card = 0).card : ℝ) / _ = _
    rw [card_vertexWalkClass_left hK 1 0 (by omega) (by omega)]
    simp only [↓reduceIte, Nat.choose_one_right, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_sub (by omega : r - 1 ≤ N - 2), Nat.cast_one, vw5Prob, htot_eq]
    rw [div_eq_div_iff htot_ne hden_ne]
    linear_combination 2 * ((N : ℝ) - r - 1) * hC1R
  · change ((Finset.univ.filter fun s : VertexWalkState N r ↦
      (s.1.1 ∩ K).card = 1 ∧ ({s.1.2} ∩ K).card = 1).card : ℝ) / _ = _
    rw [card_vertexWalkClass_left hK 1 1 (by omega) (by omega)]
    simp only [one_ne_zero, ↓reduceIte, Nat.choose_one_right, Nat.cast_mul, Nat.cast_ofNat,
      show 2 - 1 = 1 by rfl, mul_one, vw5Prob, htot_eq]
    rw [div_eq_div_iff htot_ne hden_ne]
    linear_combination 2 * hC1R
  · change ((Finset.univ.filter fun s : VertexWalkState N r ↦
      (s.1.1 ∩ K).card = 2 ∧ ({s.1.2} ∩ K).card = 0).card : ℝ) / _ = _
    rw [card_vertexWalkClass_left hK 2 0 (by omega) (by omega)]
    simp only [↓reduceIte, Nat.choose_self, one_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 2 ≤ r),
      Nat.cast_sub (by omega : r - 2 ≤ N - 2), Nat.cast_ofNat, vw5Prob, htot_eq]
    rw [div_eq_div_iff htot_ne hden_ne]
    linear_combination ((N : ℝ) - r) * hC2R

/-- Exact Layer 2 marked fraction formula (`main.tex:740-741`):
`ε₂ = 2 (r₂ / n₁) (1 - r₂ / (n₁ - 1))`. -/
theorem layer2_marked_fraction {n₁ r₂ : ℕ} (hn₁ : 2 ≤ n₁) :
    vw5Prob n₁ r₂ 2 = 2 * ((r₂ : ℝ) / (n₁ : ℝ)) * (1 - (r₂ : ℝ) / ((n₁ : ℝ) - 1)) := by
  have hnR : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
  have hn0 : (n₁ : ℝ) ≠ 0 := by linarith only [hnR]
  have hn1 : (n₁ : ℝ) - 1 ≠ 0 := by linarith only [hnR]
  simp only [vw5Prob]; field_simp [hn0, hn1]; ring

theorem vw5Prob_pos {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) (i : Fin 5) :
    0 < vw5Prob N r i := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : (0 : ℝ) < (N : ℝ) - r - 1 := by linarith only [hNR]
  have h2 : (0 : ℝ) < (N : ℝ) - r - 2 := by linarith only [hNR]
  have h3 : (0 : ℝ) < (N : ℝ) - 1 := by linarith only [hrR, hNR]
  have h4 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  have h5 : (0 : ℝ) < (N : ℝ) := by linarith only [hrR, hNR]
  have h6 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  fin_cases i <;> simp only [vw5Prob] <;> positivity

theorem vertexWalkClass_nonempty {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (i : Fin 5) :
    (vertexWalkClass N r K i).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp
  have hr0 := card_vertexWalkClass_ratio hK hr hN i
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hr0
  exact (vw5Prob_pos hr hN i).ne hr0

theorem vertexWalkClass_disjoint {N r : ℕ} (K : Finset (Fin N)) {i j : Fin 5}
    (hij : i ≠ j) :
    Disjoint (vertexWalkClass N r K i) (vertexWalkClass N r K j) := by
  rw [Finset.disjoint_left]; intro s hi hj
  simp only [vertexWalkClass, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hpair : vw5Pair i = vw5Pair j := Prod.ext (hi.1.symm.trans hj.1) (hi.2.symm.trans hj.2)
  fin_cases i <;> fin_cases j <;> simp [vw5Pair] at hpair hij

private theorem vertexWalkClass_cover {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (s : VertexWalkState N r) :
    ∃! i : Fin 5, s ∈ vertexWalkClass N r K i := by
  have hRle : (s.1.1 ∩ K).card ≤ 2 := hK ▸ Finset.card_le_card Finset.inter_subset_right
  have hyle : ({s.1.2} ∩ K).card ≤ 1 := by rw [card_singleton_inter_eq]; split_ifs <;> omega
  have hsum : (s.1.1 ∩ K).card + ({s.1.2} ∩ K).card ≤ 2 := by
    have hdisj : Disjoint (s.1.1 ∩ K) ({s.1.2} ∩ K) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact s.2.2
        ((Finset.mem_singleton.mp (Finset.mem_inter.mp hx2).1) ▸ (Finset.mem_inter.mp hx1).1)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact hK ▸ Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right)
  have hex : ∃ i : Fin 5, s ∈ vertexWalkClass N r K i := by
    set a := (s.1.1 ∩ K).card; set b := ({s.1.2} ∩ K).card
    have hab : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨
        (a = 2 ∧ b = 0) := by omega
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, mem_vertexWalkClass.mpr ⟨h1, h2⟩⟩
    · exact ⟨1, mem_vertexWalkClass.mpr ⟨h1, h2⟩⟩
    · exact ⟨2, mem_vertexWalkClass.mpr ⟨h1, h2⟩⟩
    · exact ⟨3, mem_vertexWalkClass.mpr ⟨h1, h2⟩⟩
    · exact ⟨4, mem_vertexWalkClass.mpr ⟨h1, h2⟩⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (vertexWalkClass_disjoint K hne) hj hi

/-- Isometric embedding `ℂ⁵ →ₗᵢ[ℂ] VertexWalkSpace N r` onto the 5D invariant subspace `ℋ₀`. -/
@[expose] noncomputable def vertexWalkEmbed (N r : ℕ) (K : Finset (Fin N)) (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    EuclideanSpace ℂ (Fin 5) →ₗᵢ[ℂ] VertexWalkSpace N r where
  toFun v := ∑ i : Fin 5, v i • vw5BasisVec N r K i
  map_add' u v := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
    Finset.smul_sum, smul_smul]
  norm_map' v := by
    have hnorm : ∀ i : Fin 5, ‖vw5BasisVec N r K i‖ = 1 := fun i ↦
      norm_uniformState (vertexWalkClass_nonempty hK hr hN i)
    have horth : ∀ i j : Fin 5, i ≠ j → ⟪vw5BasisVec N r K i, vw5BasisVec N r K j⟫_ℂ = 0 :=
      fun i j hij ↦ inner_uniformState_disjoint (vertexWalkClass_disjoint K hij)
    have hsq : ‖∑ i : Fin 5, v i • vw5BasisVec N r K i‖ ^ 2 = ‖v‖ ^ 2 := by
      have hi : ⟪∑ i : Fin 5, v i • vw5BasisVec N r K i,
          ∑ j : Fin 5, v j • vw5BasisVec N r K j⟫_ℂ =
          ∑ i : Fin 5, starRingEnd ℂ (v i) * v i := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm i]
          simp [mul_comm]
        · intro j _ hji; rw [inner_smul_left, inner_smul_right, horth i j hji.symm]; simp
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hre := congrArg Complex.re hi
      rw [inner_self_eq_norm_sq_to_K, ← map_pow,
        show ((RCLike.ofReal (K := ℂ) (‖∑ i : Fin 5, v i • vw5BasisVec N r K i‖ ^ 2)).re) =
          ‖∑ i : Fin 5, v i • vw5BasisVec N r K i‖ ^ 2 from rfl,
        Complex.re_sum] at hre
      rw [hre, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem vertexWalkEmbed_apply {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2) (hr : 2 ≤ r)
    (hN : r + 3 ≤ N) (v : EuclideanSpace ℂ (Fin 5)) :
    vertexWalkEmbed N r K hK hr hN v = ∑ i : Fin 5, v i • vw5BasisVec N r K i := rfl

/-- Initial state `|ψ₀⟩` in the 5-dimensional basis `ℬ₀` (`main.tex:259`). -/
@[expose] noncomputable def vw5Init (N r : ℕ) : EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 fun i : Fin 5 ↦ (Real.sqrt (vw5Prob N r i) : ℂ)

theorem vw5Init_apply (N r : ℕ) (i : Fin 5) :
    vw5Init N r i = (Real.sqrt (vw5Prob N r i) : ℂ) := rfl

/-- Columns of the `5 × 3` matrix `A` (`main.tex:292-301`). -/
@[expose] noncomputable def vw5ColA (N r : ℕ) : Fin 3 → EuclideanSpace ℂ (Fin 5)
  | ⟨0, _⟩ => WithLp.toLp 2 ![((Real.sqrt (((N : ℝ) - r - 2) / ((N : ℝ) - r)) : ℝ) : ℂ),
      ((Real.sqrt (2 / ((N : ℝ) - r)) : ℝ) : ℂ), 0, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, 0, ((Real.sqrt (((N : ℝ) - r - 1) / ((N : ℝ) - r)) : ℝ) : ℂ),
      ((Real.sqrt (1 / ((N : ℝ) - r)) : ℝ) : ℂ), 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 0, 0, 0, 1]

theorem vw5ColA_zero (N r : ℕ) : vw5ColA N r 0 =
    WithLp.toLp 2 ![((Real.sqrt (((N : ℝ) - r - 2) / ((N : ℝ) - r)) : ℝ) : ℂ),
      ((Real.sqrt (2 / ((N : ℝ) - r)) : ℝ) : ℂ), 0, 0, 0] := rfl

theorem vw5ColA_one (N r : ℕ) : vw5ColA N r 1 =
    WithLp.toLp 2 ![0, 0, ((Real.sqrt (((N : ℝ) - r - 1) / ((N : ℝ) - r)) : ℝ) : ℂ),
      ((Real.sqrt (1 / ((N : ℝ) - r)) : ℝ) : ℂ), 0] := rfl

theorem vw5ColA_two (N r : ℕ) : vw5ColA N r 2 = WithLp.toLp 2 ![0, 0, 0, 0, 1] := rfl

/-- Columns of the `5 × 3` matrix `B` (`main.tex:302-311`). -/
@[expose] noncomputable def vw5ColB (_N r : ℕ) : Fin 3 → EuclideanSpace ℂ (Fin 5)
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0, 0, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, ((Real.sqrt (1 / ((r : ℝ) + 1)) : ℝ) : ℂ),
      ((Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) : ℝ) : ℂ), 0, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 0, 0, ((Real.sqrt (2 / ((r : ℝ) + 1)) : ℝ) : ℂ),
      ((Real.sqrt (((r : ℝ) - 1) / ((r : ℝ) + 1)) : ℝ) : ℂ)]

theorem vw5ColB_zero (N r : ℕ) : vw5ColB N r 0 = WithLp.toLp 2 ![1, 0, 0, 0, 0] := rfl

theorem vw5ColB_one (N r : ℕ) : vw5ColB N r 1 =
    WithLp.toLp 2 ![0, ((Real.sqrt (1 / ((r : ℝ) + 1)) : ℝ) : ℂ),
      ((Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) : ℝ) : ℂ), 0, 0] := rfl

theorem vw5ColB_two (N r : ℕ) : vw5ColB N r 2 =
    WithLp.toLp 2 ![0, 0, 0, ((Real.sqrt (2 / ((r : ℝ) + 1)) : ℝ) : ℂ),
      ((Real.sqrt (((r : ℝ) - 1) / ((r : ℝ) + 1)) : ℝ) : ℂ)] := rfl

private noncomputable def vw5PerpA (N r : ℕ) : Fin 2 → EuclideanSpace ℂ (Fin 5)
  | ⟨0, _⟩ => WithLp.toLp 2 ![((Real.sqrt (2 / ((N : ℝ) - r)) : ℝ) : ℂ),
      ((-Real.sqrt (((N : ℝ) - r - 2) / ((N : ℝ) - r)) : ℝ) : ℂ), 0, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, 0, ((Real.sqrt (1 / ((N : ℝ) - r)) : ℝ) : ℂ),
      ((-Real.sqrt (((N : ℝ) - r - 1) / ((N : ℝ) - r)) : ℝ) : ℂ), 0]

private noncomputable def vw5PerpB (_N r : ℕ) : Fin 2 → EuclideanSpace ℂ (Fin 5)
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, ((Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) : ℝ) : ℂ),
      ((-Real.sqrt (1 / ((r : ℝ) + 1)) : ℝ) : ℂ), 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, 0, 0, ((Real.sqrt (((r : ℝ) - 1) / ((r : ℝ) + 1)) : ℝ) : ℂ),
      ((-Real.sqrt (2 / ((r : ℝ) + 1)) : ℝ) : ℂ)]

/-- Column space `col(A) ≤ ℂ⁵`. -/
@[expose] noncomputable def vw5SubA (N r : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin 5)) :=
  Submodule.span ℂ (Set.range (vw5ColA N r))

/-- Column space `col(B) ≤ ℂ⁵`. -/
@[expose] noncomputable def vw5SubB (N r : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin 5)) :=
  Submodule.span ℂ (Set.range (vw5ColB N r))

/-- Reduced 5D first walk operator `U_A(θ₁)` on `ℋ₀` (`main.tex:291`). -/
@[expose] noncomputable def vw5UA (N r : ℕ) (θ₁ : ℝ) :
    EuclideanSpace ℂ (Fin 5) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 5) :=
  phaseShift (vw5SubA N r) θ₁

/-- Reduced 5D second walk operator `U_B(θ₂)` on `ℋ₀` (`main.tex:291`). -/
@[expose] noncomputable def vw5UB (N r : ℕ) (θ₂ : ℝ) :
    EuclideanSpace ℂ (Fin 5) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 5) :=
  phaseShift (vw5SubB N r) θ₂

/-- Reduced 5D single walk step `U = U_B(θ₂) U_A(θ₁)` on `ℋ₀` (`main.tex:291`). -/
@[expose] noncomputable def vw5Step (N r : ℕ) (θ₁ θ₂ : ℝ) :
    EuclideanSpace ℂ (Fin 5) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 5) :=
  (vw5UA N r θ₁).trans (vw5UB N r θ₂)

/-- Exact embedding of `|ψ₀⟩`: `vertexWalkEmbed (vw5Init N r) = vertexWalkInit N r`. -/
theorem vertexWalkEmbed_init {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    vertexWalkEmbed N r K hK hr hN (vw5Init N r) = vertexWalkInit N r := by
  ext s
  simp only [vertexWalkEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    eucl_sum_apply, PiLp.smul_apply, smul_eq_mul, vw5BasisVec,
    uniformState_apply, vertexWalkInit, Finset.mem_univ, ↓reduceIte, Finset.card_univ]
  obtain ⟨i, hi, huniq⟩ := vertexWalkClass_cover hK s
  rw [Finset.sum_eq_single i]
  · simp only [hi, ↓reduceIte, vw5Init]
    have hrat := card_vertexWalkClass_ratio hK hr hN i
    have hcard_pos : (0 : ℝ) < (vertexWalkClass N r K i).card :=
      Nat.cast_pos.mpr (vertexWalkClass_nonempty hK hr hN i).card_pos
    have htot_pos : (0 : ℝ) < (Fintype.card (VertexWalkState N r) : ℝ) := by
      rw [card_vertexWalkState, Nat.cast_mul]
      have h1 : 0 < N.choose r := Nat.choose_pos (by omega)
      have h2 : 0 < N - r := by omega
      positivity
    have hreal : Real.sqrt (vw5Prob N r i) * (Real.sqrt ((vertexWalkClass N r K i).card : ℝ))⁻¹ =
        (Real.sqrt (Fintype.card (VertexWalkState N r) : ℝ))⁻¹ := by
      rw [← hrat, Real.sqrt_div hcard_pos.le]
      field_simp [(Real.sqrt_pos.mpr hcard_pos).ne', (Real.sqrt_pos.mpr htot_pos).ne']
    exact_mod_cast hreal
  · intro j _ hji
    have hnot : s ∉ vertexWalkClass N r K j := fun hj ↦ hji (huniq j hj)
    simp [hnot]
  · intro hi'; exact absurd (Finset.mem_univ i) hi'

private theorem vw5PerpA_mem_orth {N r : ℕ} (k : Fin 2) :
    vw5PerpA N r k ∈ (vw5SubA N r)ᗮ := by
  rw [vw5SubA, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨i, rfl⟩
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases k <;>
    simp only [vw5ColA, vw5PerpA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_neg, map_zero, mul_zero, zero_mul,
      add_zero, zero_add] <;> ring

private theorem vw5PerpB_mem_orth {N r : ℕ} (k : Fin 2) :
    vw5PerpB N r k ∈ (vw5SubB N r)ᗮ := by
  rw [vw5SubB, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨i, rfl⟩
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases k <;>
    simp only [vw5ColB, vw5PerpB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_neg, map_zero, mul_zero, zero_mul,
      add_zero, zero_add] <;> ring

private theorem span_vw5A_eq_top {N r : ℕ} (hN : r + 3 ≤ N) (v : EuclideanSpace ℂ (Fin 5)) :
    v = ∑ i : Fin 3, ⟪vw5ColA N r i, v⟫_ℂ • vw5ColA N r i +
        ∑ k : Fin 2, ⟪vw5PerpA N r k, v⟫_ℂ • vw5PerpA N r k := by
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr : (0 : ℝ) < (N : ℝ) - r := by linarith only [hNR]
  have hNr1 : (0 : ℝ) < (N : ℝ) - r - 1 := by linarith only [hNR]
  have hNr2 : (0 : ℝ) < (N : ℝ) - r - 2 := by linarith only [hNR]
  have hNr_ne : ((N : ℂ) - r) ≠ 0 := by exact_mod_cast hNr.ne'
  have hsq : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := fun x hx ↦ by
    exact_mod_cast Real.mul_self_sqrt hx
  have hA0 : (Real.sqrt (((N : ℝ) - r - 2) / ((N : ℝ) - r)) : ℂ) *
      (Real.sqrt (((N : ℝ) - r - 2) / ((N : ℝ) - r)) : ℂ) +
      (Real.sqrt (2 / ((N : ℝ) - r)) : ℂ) * (Real.sqrt (2 / ((N : ℝ) - r)) : ℂ) = 1 := by
    rw [hsq _ (by positivity), hsq _ (by positivity)]
    push_cast; field_simp [hNr_ne]; ring
  have hA1 : (Real.sqrt (((N : ℝ) - r - 1) / ((N : ℝ) - r)) : ℂ) *
      (Real.sqrt (((N : ℝ) - r - 1) / ((N : ℝ) - r)) : ℂ) +
      (Real.sqrt (1 / ((N : ℝ) - r)) : ℂ) * (Real.sqrt (1 / ((N : ℝ) - r)) : ℂ) = 1 := by
    rw [hsq _ (by positivity), hsq _ (by positivity)]
    push_cast; field_simp [hNr_ne]; ring
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_five]
  fin_cases i <;>
    simp [-Real.sqrt_div, -Real.sqrt_one, -one_div, -Real.sqrt_inv, vw5ColA, vw5PerpA,
      RCLike.inner_apply]
  · linear_combination -v 0 * hA0
  · linear_combination -v 1 * hA0
  · linear_combination -v 2 * hA1
  · linear_combination -v 3 * hA1

private theorem span_vw5B_eq_top {N r : ℕ} (hr : 2 ≤ r) (v : EuclideanSpace ℂ (Fin 5)) :
    v = ∑ i : Fin 3, ⟪vw5ColB N r i, v⟫_ℂ • vw5ColB N r i +
        ∑ k : Fin 2, ⟪vw5PerpB N r k, v⟫_ℂ • vw5PerpB N r k := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith only [hrR]
  have hrm1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  have hr1_ne : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast hr1.ne'
  have hsq : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := fun x hx ↦ by
    exact_mod_cast Real.mul_self_sqrt hx
  have hB0 : (Real.sqrt (1 / ((r : ℝ) + 1)) : ℂ) * (Real.sqrt (1 / ((r : ℝ) + 1)) : ℂ) +
      (Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) : ℂ) *
        (Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) : ℂ) = 1 := by
    rw [hsq _ (by positivity), hsq _ (by positivity)]
    push_cast; field_simp [hr1_ne]; ring
  have hB1 : (Real.sqrt (2 / ((r : ℝ) + 1)) : ℂ) * (Real.sqrt (2 / ((r : ℝ) + 1)) : ℂ) +
      (Real.sqrt (((r : ℝ) - 1) / ((r : ℝ) + 1)) : ℂ) *
        (Real.sqrt (((r : ℝ) - 1) / ((r : ℝ) + 1)) : ℂ) = 1 := by
    rw [hsq _ (by positivity), hsq _ (by positivity)]
    push_cast; field_simp [hr1_ne]; ring
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_five]
  fin_cases i <;>
    simp [-Real.sqrt_div, -Real.sqrt_one, -one_div, -Real.sqrt_inv, vw5ColB, vw5PerpB,
      RCLike.inner_apply]
  · linear_combination -v 1 * hB0
  · linear_combination -v 2 * hB0
  · linear_combination -v 3 * hB1
  · linear_combination -v 4 * hB1

private theorem starProjection_zero_of_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (S : Submodule ℂ E) {x : E} (hx : x ∈ Sᗮ) :
    S.starProjection x = 0 :=
  LinearMap.mem_ker.mp ((Submodule.ker_starProjection S).symm ▸ hx)

/-- Explicit orthogonal projection onto `col(A)` in `ℂ⁵`. -/
theorem vw5SubA_proj {N r : ℕ} (hN : r + 3 ≤ N) (x : EuclideanSpace ℂ (Fin 5)) :
    ((vw5SubA N r).starProjection x : EuclideanSpace ℂ (Fin 5)) =
      ∑ i : Fin 3, ⟪vw5ColA N r i, x⟫_ℂ • vw5ColA N r i := by
  have h1 : (∑ i : Fin 3, ⟪vw5ColA N r i, x⟫_ℂ • vw5ColA N r i) ∈ vw5SubA N r :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : (∑ k : Fin 2, ⟪vw5PerpA N r k, x⟫_ℂ • vw5PerpA N r k) ∈ (vw5SubA N r)ᗮ :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (vw5PerpA_mem_orth k)
  conv_lhs => rw [span_vw5A_eq_top hN x]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr h1,
    starProjection_zero_of_orth _ h2, add_zero]

/-- Explicit orthogonal projection onto `col(B)` in `ℂ⁵`. -/
theorem vw5SubB_proj {N r : ℕ} (hr : 2 ≤ r) (x : EuclideanSpace ℂ (Fin 5)) :
    ((vw5SubB N r).starProjection x : EuclideanSpace ℂ (Fin 5)) =
      ∑ i : Fin 3, ⟪vw5ColB N r i, x⟫_ℂ • vw5ColB N r i := by
  have h1 : (∑ i : Fin 3, ⟪vw5ColB N r i, x⟫_ℂ • vw5ColB N r i) ∈ vw5SubB N r :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : (∑ k : Fin 2, ⟪vw5PerpB N r k, x⟫_ℂ • vw5PerpB N r k) ∈ (vw5SubB N r)ᗮ :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (vw5PerpB_mem_orth k)
  conv_lhs => rw [span_vw5B_eq_top (N := N) hr x]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr h1,
    starProjection_zero_of_orth _ h2, add_zero]

private theorem sqrt_div_mul_inv {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : d = c * a) :
    Real.sqrt (a / b) * (Real.sqrt d)⁻¹ = (Real.sqrt c)⁻¹ * (Real.sqrt b)⁻¹ := by
  rw [hd, Real.sqrt_div ha.le, Real.sqrt_mul hc.le]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hc).ne']

private theorem sqrt_cancel_zero {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.sqrt (a / d) * (b / (Real.sqrt d * Real.sqrt (c * b))) +
      (-Real.sqrt (b / d)) * (a / (Real.sqrt d * Real.sqrt (c * a))) = 0 := by
  set sa := Real.sqrt a; set sb := Real.sqrt b; set sc := Real.sqrt c; set sd := Real.sqrt d
  have ha' : a * sa⁻¹ = sa := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr ha).ne']
    exact (Real.mul_self_sqrt ha.le).symm
  have hb' : b * sb⁻¹ = sb := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hb).ne']
    exact (Real.mul_self_sqrt hb.le).symm
  rw [Real.sqrt_div ha.le, Real.sqrt_div hb.le, Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
  simp only [div_eq_mul_inv, mul_inv]
  calc sa * sd⁻¹ * (b * (sd⁻¹ * (sc⁻¹ * sb⁻¹))) + -(sb * sd⁻¹) * (a * (sd⁻¹ * (sc⁻¹ * sa⁻¹)))
      = (b * sb⁻¹) * (sa * sd⁻¹ * sd⁻¹ * sc⁻¹) - (a * sa⁻¹) * (sb * sd⁻¹ * sd⁻¹ * sc⁻¹) := by ring
    _ = 0 := by rw [ha', hb']; ring

private theorem card_vwClass_eq_left {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (i : Fin 5) (hjr : (vw5Pair i).1 ≤ r) :
    (vertexWalkClass N r K i).card =
      (2 : ℕ).choose (vw5Pair i).1 * (N - 2).choose (r - (vw5Pair i).1) *
        (if (vw5Pair i).2 = 0 then N - 2 - (r - (vw5Pair i).1) else 2 - (vw5Pair i).1) := by
  have hl : (vw5Pair i).2 ≤ 1 := by fin_cases i <;> decide
  have hEq : vertexWalkClass N r K i =
      Finset.univ.filter fun s : VertexWalkState N r ↦
        (s.1.1 ∩ K).card = (vw5Pair i).1 ∧ ({s.1.2} ∩ K).card = (vw5Pair i).2 := by
    ext s; simp [mem_vertexWalkClass]
  rw [hEq, card_vertexWalkClass_left hK _ _ hjr hl]

private theorem card_vwClass_eq_zero_right {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (i : Fin 5) (hjr : (vw5Pair i).1 ≤ r) (hl0 : (vw5Pair i).2 = 0) :
    (vertexWalkClass N r K i).card =
      (2 : ℕ).choose (vw5Pair i).1 * (N - 2).choose (r + 1 - (vw5Pair i).1) *
        (r + 1 - (vw5Pair i).1) := by
  have hEq : vertexWalkClass N r K i =
      Finset.univ.filter fun s : VertexWalkState N r ↦
        (s.1.1 ∩ K).card = (vw5Pair i).1 ∧ ({s.1.2} ∩ K).card = 0 := by
    ext s; simp [mem_vertexWalkClass, hl0]
  rw [hEq, card_vertexWalkClass_zero_right hK _ hjr]

private theorem card_vwClass_eq_one_right {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (i : Fin 5) (hjr : (vw5Pair i).1 ≤ r) (hl1 : (vw5Pair i).2 = 1) :
    (vertexWalkClass N r K i).card =
      (2 : ℕ).choose ((vw5Pair i).1 + 1) * (N - 2).choose (r - (vw5Pair i).1) *
        ((vw5Pair i).1 + 1) := by
  have hEq : vertexWalkClass N r K i =
      Finset.univ.filter fun s : VertexWalkState N r ↦
        (s.1.1 ∩ K).card = (vw5Pair i).1 ∧ ({s.1.2} ∩ K).card = 1 := by
    ext s; simp [mem_vertexWalkClass, hl1]
  rw [hEq, card_vertexWalkClass_one_right hK _ hjr]

private theorem embed_vw5ColA_mem {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (j : Fin 3) :
    vertexWalkEmbed N r K hK hr hN (vw5ColA N r j) ∈ vertexWalkSubspaceA N r := by
  set Rset : Finset (Finset (Fin N)) :=
    (Finset.univ.powersetCard r).filter fun R ↦ (R ∩ K).card = j.1
  have hRcard : Rset.card = (2 : ℕ).choose j.1 * (N - 2).choose (r - j.1) :=
    card_powersetCard_inter hK (by omega)
  have hRpos : (0 : ℝ) < (Rset.card : ℝ) := by
    rw [hRcard, Nat.cast_mul]
    have h1 := Nat.choose_pos (by omega : j.1 ≤ 2)
    have h2 := Nat.choose_pos (by omega : r - j.1 ≤ N - 2); positivity
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) - r := by linarith only [hNR]
  suffices h : vertexWalkEmbed N r K hK hr hN (vw5ColA N r j) =
      ((Real.sqrt (Rset.card : ℝ) : ℂ)⁻¹) • ∑ R ∈ Rset, vertexWalkPhiA N r R by
    rw [h]; refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun R hR ↦ ?_)
    exact Submodule.subset_span ⟨⟨R, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2⟩,
      rfl⟩
  ext s
  simp only [vertexWalkEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    eucl_sum_apply, PiLp.smul_apply, smul_eq_mul, vw5BasisVec, vertexWalkPhiA, uniformState_apply]
  have hrhs : (∑ R ∈ Rset,
      if s ∈ Finset.univ.filter (fun s' : VertexWalkState N r ↦ s'.1.1 = R) then
        ((Real.sqrt ((Finset.univ.filter fun s' : VertexWalkState N r ↦ s'.1.1 = R).card : ℝ) :
          ℂ)⁻¹) else 0) =
      if (s.1.1 ∩ K).card = j.1 then ((Real.sqrt ((N : ℝ) - r) : ℂ)⁻¹) else 0 := by
    by_cases hs : (s.1.1 ∩ K).card = j.1
    · simp only [hs, ↓reduceIte]; rw [Finset.sum_eq_single s.1.1]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
          card_filter_R_eq s.1.1 s.2.1, Nat.cast_sub (by omega : r ≤ N)]
      · intro R _ hne; simp [Finset.mem_filter, hne.symm]
      · intro h; exact absurd (by simp [Rset, Finset.mem_powersetCard, s.2.1, hs]) h
    · simp only [hs, ↓reduceIte]; refine Finset.sum_eq_zero fun R hR ↦ ?_
      simp [Finset.mem_filter, show s.1.1 ≠ R from fun h ↦ hs (h ▸ (Finset.mem_filter.mp hR).2)]
  rw [hrhs, Fin.sum_univ_five]
  fin_cases j
  · simp only [vw5ColA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero]
    by_cases h0 : (s.1.1 ∩ K).card = 0
    · simp only [h0, ↓reduceIte]; by_cases hy : s.1.2 ∈ K
      · simp only [show s ∉ vertexWalkClass N r K 0 by simp [mem_vertexWalkClass, vw5Pair, hy],
          show s ∈ vertexWalkClass N r K 1 by simp [mem_vertexWalkClass, vw5Pair, h0, hy],
          ↓reduceIte, mul_zero, zero_add]
        have hc1 : ((vertexWalkClass N r K 1).card : ℝ) = (Rset.card : ℝ) * 2 := by
          have h := card_vwClass_eq_left (N := N) (r := r) hK 1 (by simp [vw5Pair])
          simp only [vw5Pair, one_ne_zero, ↓reduceIte, Nat.sub_zero] at h
          have h1 : (vertexWalkClass N r K 1).card = Rset.card * 2 := by simpa [hRcard] using h
          exact_mod_cast h1
        exact_mod_cast sqrt_div_mul_inv (by norm_num) hNr_pos hRpos hc1
      · simp only [show s ∈ vertexWalkClass N r K 0 by simp [mem_vertexWalkClass, vw5Pair, h0, hy],
          show s ∉ vertexWalkClass N r K 1 by simp [mem_vertexWalkClass, vw5Pair, hy],
          ↓reduceIte, mul_zero, add_zero]
        have hc0 : ((vertexWalkClass N r K 0).card : ℝ) = (Rset.card : ℝ) * ((N : ℝ) - r - 2) := by
          have h := card_vwClass_eq_left (N := N) (r := r) hK 0 (by simp [vw5Pair])
          simp only [vw5Pair, ↓reduceIte, Nat.sub_zero] at h
          have hcast := congrArg (Nat.cast (R := ℝ)) (by simpa [hRcard] using h :
            (vertexWalkClass N r K 0).card = Rset.card * (N - 2 - r))
          simp only [Nat.cast_mul, Nat.cast_sub (by omega : r ≤ N - 2),
            Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat] at hcast; linarith only [hcast]
        exact_mod_cast sqrt_div_mul_inv (by linarith only [hNR]) hNr_pos hRpos hc0
    · simp [h0, show s ∉ vertexWalkClass N r K 0 by simp [mem_vertexWalkClass, vw5Pair, h0],
        show s ∉ vertexWalkClass N r K 1 by simp [mem_vertexWalkClass, vw5Pair, h0]]
  · simp only [vw5ColA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero, zero_add]
    by_cases h1 : (s.1.1 ∩ K).card = 1
    · simp only [h1, ↓reduceIte]; by_cases hy : s.1.2 ∈ K
      · simp only [show s ∉ vertexWalkClass N r K 2 by simp [mem_vertexWalkClass, vw5Pair, hy],
          show s ∈ vertexWalkClass N r K 3 by simp [mem_vertexWalkClass, vw5Pair, h1, hy],
          ↓reduceIte, mul_zero, zero_add]
        have hc3 : ((vertexWalkClass N r K 3).card : ℝ) = (Rset.card : ℝ) * 1 := by
          have h := card_vwClass_eq_left (N := N) (r := r) hK 3 (by simp [vw5Pair]; omega)
          simp only [vw5Pair, one_ne_zero, ↓reduceIte] at h
          have h1 : (vertexWalkClass N r K 3).card = Rset.card * 1 := by simpa [hRcard] using h
          exact_mod_cast h1
        exact_mod_cast sqrt_div_mul_inv zero_lt_one hNr_pos hRpos hc3
      · simp only [show s ∈ vertexWalkClass N r K 2 by simp [mem_vertexWalkClass, vw5Pair, h1, hy],
          show s ∉ vertexWalkClass N r K 3 by simp [mem_vertexWalkClass, vw5Pair, hy],
          ↓reduceIte, mul_zero, add_zero]
        have hc2 : ((vertexWalkClass N r K 2).card : ℝ) = (Rset.card : ℝ) * ((N : ℝ) - r - 1) := by
          have h := card_vwClass_eq_left (N := N) (r := r) hK 2 (by simp [vw5Pair]; omega)
          simp only [vw5Pair, ↓reduceIte] at h
          have hcast := congrArg (Nat.cast (R := ℝ)) (by simpa [hRcard] using h :
            (vertexWalkClass N r K 2).card = Rset.card * (N - 2 - (r - 1)))
          simp only [Nat.cast_mul, Nat.cast_sub (by omega : r - 1 ≤ N - 2),
            Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 1 ≤ r),
            Nat.cast_ofNat, Nat.cast_one] at hcast; linarith only [hcast]
        exact_mod_cast sqrt_div_mul_inv (by linarith only [hNR]) hNr_pos hRpos hc2
    · simp [h1, show s ∉ vertexWalkClass N r K 2 by simp [mem_vertexWalkClass, vw5Pair, h1],
        show s ∉ vertexWalkClass N r K 3 by simp [mem_vertexWalkClass, vw5Pair, h1]]
  · simp only [vw5ColA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero, zero_add, one_mul]
    by_cases h2 : (s.1.1 ∩ K).card = 2
    · have hyK : s.1.2 ∉ K := fun hy ↦ s.2.2 (Finset.mem_inter.mp
        ((Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := s.1.1) (s₂ := K))
          (by omega)) ▸ hy)).1
      have hs4 : s ∈ vertexWalkClass N r K 4 := by simp [mem_vertexWalkClass, vw5Pair, h2, hyK]
      simp only [h2, hs4, ↓reduceIte]
      have hc4 : ((vertexWalkClass N r K 4).card : ℝ) = (Rset.card : ℝ) * ((N : ℝ) - r) := by
        have h := card_vwClass_eq_left (N := N) (r := r) hK 4 (by simp [vw5Pair]; omega)
        simp only [vw5Pair, ↓reduceIte] at h
        have hcast := congrArg (Nat.cast (R := ℝ)) (by simpa [hRcard] using h :
          (vertexWalkClass N r K 4).card = Rset.card * (N - 2 - (r - 2)))
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : r - 2 ≤ N - 2),
          Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 2 ≤ r),
          Nat.cast_ofNat] at hcast; linarith only [hcast]
      exact_mod_cast (show (Real.sqrt ((vertexWalkClass N r K 4).card : ℝ))⁻¹ =
        (Real.sqrt (Rset.card : ℝ))⁻¹ * (Real.sqrt ((N : ℝ) - r))⁻¹ by
          rw [hc4, Real.sqrt_mul hRpos.le, mul_inv])
    · simp [h2, show s ∉ vertexWalkClass N r K 4 by simp [mem_vertexWalkClass, vw5Pair, h2]]

private theorem embed_vw5PerpA_mem_orth {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (k : Fin 2) :
    vertexWalkEmbed N r K hK hr hN (vw5PerpA N r k) ∈ (vertexWalkSubspaceA N r)ᗮ := by
  rw [vertexWalkSubspaceA, Submodule.mem_orthogonal]; intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨⟨R, hR⟩, rfl⟩
  have hinner_cls : ∀ i : Fin 5,
      ⟪vertexWalkPhiA N r R, vw5BasisVec N r K i⟫_ℂ =
        (((Finset.univ.filter fun s : VertexWalkState N r ↦
          s.1.1 = R ∧ s ∈ vertexWalkClass N r K i).card : ℝ) /
          (Real.sqrt ((N : ℝ) - r) * Real.sqrt ((vertexWalkClass N r K i).card : ℝ)) : ℝ) := by
    intro i; rw [PiLp.inner_apply]
    have hterm : ∀ s : VertexWalkState N r,
        ⟪vertexWalkPhiA N r R s, vw5BasisVec N r K i s⟫_ℂ =
          if s.1.1 = R ∧ s ∈ vertexWalkClass N r K i then
            (((Real.sqrt ((N : ℝ) - r) * Real.sqrt ((vertexWalkClass N r K i).card : ℝ))⁻¹ : ℝ) :
              ℂ) else 0 := fun s ↦ by
      simp only [vertexWalkPhiA, vw5BasisVec, uniformState_apply, Finset.mem_filter,
        Finset.mem_univ, true_and, RCLike.inner_apply]
      by_cases h1 : s.1.1 = R <;> by_cases h2 : s ∈ vertexWalkClass N r K i <;>
        simp [h1, h2, card_filter_R_eq R hR, Nat.cast_sub (by omega : r ≤ N)]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [show vertexWalkEmbed N r K hK hr hN (vw5PerpA N r k) =
      ∑ i : Fin 5, (vw5PerpA N r k) i • vw5BasisVec N r K i from rfl, inner_sum]
  simp_rw [inner_smul_right, hinner_cls]; rw [Fin.sum_univ_five]
  have hNR : (r : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  have hfilt_R : ∀ (i : Fin 5) (l : ℕ), (R ∩ K).card = (vw5Pair i).1 → (vw5Pair i).2 = l →
      (Finset.univ.filter fun s : VertexWalkState N r ↦
        s.1.1 = R ∧ s ∈ vertexWalkClass N r K i).card =
      (Finset.univ.filter fun s : VertexWalkState N r ↦
        s.1.1 = R ∧ ({s.1.2} ∩ K).card = l).card := fun i l hRK hl ↦ by
    congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vertexWalkClass, hl]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ hRK, h2⟩⟩
  have hempty : ∀ (m : ℕ), (R ∩ K).card ≠ m → ∀ i : Fin 5, (vw5Pair i).1 = m →
      (Finset.univ.filter fun s : VertexWalkState N r ↦
        s.1.1 = R ∧ s ∈ vertexWalkClass N r K i) = ∅ := fun m hm i hi ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]; intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vertexWalkClass, hi] at hs
    exact hm (hs.1 ▸ hs.2.1)
  fin_cases k
  · simp only [vw5PerpA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero]
    by_cases hRK : (R ∩ K).card = 0
    · rw [hfilt_R 0 0 hRK rfl, card_filter_R_inter hK hR hRK (by omega),
        hfilt_R 1 1 hRK rfl, card_filter_R_inter hK hR hRK (by omega)]
      simp only [↓reduceIte, one_ne_zero, Nat.sub_zero]
      have hS0' : ((vertexWalkClass N r K 0).card : ℝ) =
          ((N - 2).choose r : ℝ) * ((N : ℝ) - r - 2) := by
        have h := card_vwClass_eq_left (N := N) (r := r) hK 0 (by simp [vw5Pair])
        simp only [vw5Pair, ↓reduceIte, Nat.choose_zero_right, Nat.sub_zero, one_mul] at h
        have hcast := congrArg (Nat.cast (R := ℝ)) h
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : r ≤ N - 2),
          Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat] at hcast; linarith only [hcast]
      have hS1' : ((vertexWalkClass N r K 1).card : ℝ) = ((N - 2).choose r : ℝ) * 2 := by
        have h := card_vwClass_eq_left (N := N) (r := r) hK 1 (by simp [vw5Pair])
        simp only [vw5Pair, one_ne_zero, ↓reduceIte, Nat.choose_zero_right, Nat.sub_zero,
          one_mul] at h; exact_mod_cast h
      have hcast0 : ((N - 2 - r : ℕ) : ℝ) = (N : ℝ) - r - 2 := by
        rw [Nat.cast_sub (by omega : r ≤ N - 2), Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
        ring
      have hreal := sqrt_cancel_zero (d := (N : ℝ) - r) (by norm_num : (0 : ℝ) < 2)
        (by linarith only [hNR] : (0 : ℝ) < (N : ℝ) - r - 2)
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega : r ≤ N - 2)))
      rw [← hS0', ← hS1'] at hreal; rw [hcast0]; exact_mod_cast hreal
    · simp [hempty 0 hRK 0 rfl, hempty 0 hRK 1 rfl]
  · simp only [vw5PerpA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero, zero_add]
    by_cases hRK : (R ∩ K).card = 1
    · rw [hfilt_R 2 0 hRK rfl, card_filter_R_inter hK hR hRK (by omega),
        hfilt_R 3 1 hRK rfl, card_filter_R_inter hK hR hRK (by omega)]
      simp only [↓reduceIte, one_ne_zero, Nat.reduceSub]
      have hS2' : ((vertexWalkClass N r K 2).card : ℝ) =
          (2 * ((N - 2).choose (r - 1) : ℝ)) * ((N : ℝ) - r - 1) := by
        have h := card_vwClass_eq_left (N := N) (r := r) hK 2 (by simp [vw5Pair]; omega)
        simp only [vw5Pair, ↓reduceIte, Nat.choose_one_right] at h
        have hcast := congrArg (Nat.cast (R := ℝ)) h
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : r - 1 ≤ N - 2),
          Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub (by omega : 1 ≤ r),
          Nat.cast_ofNat, Nat.cast_one] at hcast; linarith only [hcast]
      have hS3' : ((vertexWalkClass N r K 3).card : ℝ) =
          (2 * ((N - 2).choose (r - 1) : ℝ)) * 1 := by
        have h := card_vwClass_eq_left (N := N) (r := r) hK 3 (by simp [vw5Pair]; omega)
        simp only [vw5Pair, one_ne_zero, ↓reduceIte, Nat.choose_one_right] at h; exact_mod_cast h
      have hch_pos : (0 : ℝ) < 2 * ((N - 2).choose (r - 1) : ℝ) := by
        have := Nat.choose_pos (by omega : r - 1 ≤ N - 2); positivity
      have hcast1 : ((N - 2 - (r - 1) : ℕ) : ℝ) = (N : ℝ) - r - 1 := by
        rw [Nat.cast_sub (by omega : r - 1 ≤ N - 2), Nat.cast_sub (by omega : 2 ≤ N),
          Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_ofNat, Nat.cast_one]; ring
      have hreal := sqrt_cancel_zero (d := (N : ℝ) - r) zero_lt_one
        (by linarith only [hNR] : (0 : ℝ) < (N : ℝ) - r - 1) hch_pos
      rw [← hS2', ← hS3'] at hreal; rw [hcast1]; exact_mod_cast hreal
    · simp [hempty 1 hRK 2 rfl, hempty 1 hRK 3 rfl]

private theorem card_insert_inter_eq {N r : ℕ} (K : Finset (Fin N)) (s : VertexWalkState N r) :
    ((insert s.1.2 s.1.1) ∩ K).card = (s.1.1 ∩ K).card + ({s.1.2} ∩ K).card := by
  have hdisj : Disjoint (s.1.1 ∩ K) ({s.1.2} ∩ K) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hEq := Finset.mem_singleton.mp (Finset.mem_inter.mp hx2).1
    exact s.2.2 (hEq ▸ (Finset.mem_inter.mp hx1).1)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]; tauto

private theorem embed_vw5ColB_mem {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (j : Fin 3) :
    vertexWalkEmbed N r K hK hr hN (vw5ColB N r j) ∈ vertexWalkSubspaceB N r := by
  set Tset : Finset (Finset (Fin N)) :=
    (Finset.univ.powersetCard (r + 1)).filter fun T ↦ (T ∩ K).card = j.1
  have hTcard : Tset.card = (2 : ℕ).choose j.1 * (N - 2).choose (r + 1 - j.1) :=
    card_powersetCard_inter hK (by omega)
  have hTpos : (0 : ℝ) < (Tset.card : ℝ) := by
    rw [hTcard, Nat.cast_mul]
    have h1 := Nat.choose_pos (by omega : j.1 ≤ 2)
    have h2 := Nat.choose_pos (by omega : r + 1 - j.1 ≤ N - 2); positivity
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith only [hrR]
  suffices h : vertexWalkEmbed N r K hK hr hN (vw5ColB N r j) =
      ((Real.sqrt (Tset.card : ℝ) : ℂ)⁻¹) • ∑ T ∈ Tset, vertexWalkPhiB N r T by
    rw [h]; refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun T hT ↦ ?_)
    exact Submodule.subset_span ⟨⟨T, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2⟩,
      rfl⟩
  ext s
  have hcard_ins : (insert s.1.2 s.1.1).card = r + 1 := by
    rw [Finset.card_insert_of_notMem s.2.2, s.2.1]
  have hinter_ins := card_insert_inter_eq K s
  simp only [vertexWalkEmbed, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    eucl_sum_apply, PiLp.smul_apply, smul_eq_mul, vw5BasisVec, vertexWalkPhiB, uniformState_apply]
  have hrhs : (∑ T ∈ Tset,
      if s ∈ Finset.univ.filter (fun s' : VertexWalkState N r ↦ insert s'.1.2 s'.1.1 = T) then
        ((Real.sqrt ((Finset.univ.filter fun s' : VertexWalkState N r ↦
          insert s'.1.2 s'.1.1 = T).card : ℝ) : ℂ)⁻¹) else 0) =
      if ((insert s.1.2 s.1.1) ∩ K).card = j.1 then ((Real.sqrt ((r : ℝ) + 1) : ℂ)⁻¹) else 0 := by
    by_cases hs : ((insert s.1.2 s.1.1) ∩ K).card = j.1
    · simp only [hs, ↓reduceIte]; rw [Finset.sum_eq_single (insert s.1.2 s.1.1)]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
          card_filter_T_eq (insert s.1.2 s.1.1) hcard_ins, Nat.cast_add, Nat.cast_one]
      · intro T _ hne; simp [Finset.mem_filter, hne.symm]
      · intro h; exact absurd (by simp [Tset, Finset.mem_powersetCard, hcard_ins, hs]) h
    · simp only [hs, ↓reduceIte]; refine Finset.sum_eq_zero fun T hT ↦ ?_
      simp [Finset.mem_filter,
        show insert s.1.2 s.1.1 ≠ T from fun h ↦ hs (h ▸ (Finset.mem_filter.mp hT).2)]
  set C := vertexWalkClass N r K
  have hcmem : ∀ i : Fin 5, s ∈ C i ↔
      (s.1.1 ∩ K).card = (vw5Pair i).1 ∧ ({s.1.2} ∩ K).card = (vw5Pair i).2 :=
    fun _ ↦ mem_vertexWalkClass
  rw [hrhs, Fin.sum_univ_five]
  fin_cases j
  · simp only [vw5ColB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero, one_mul]
    by_cases h0 : ((insert s.1.2 s.1.1) ∩ K).card = 0
    · simp only [h0, show s ∈ C 0 by rw [hcmem]; simp only [vw5Pair]; omega, ↓reduceIte]
      have hc0 : ((C 0).card : ℝ) = (Tset.card : ℝ) * ((r : ℝ) + 1) := by
        have h := card_vwClass_eq_zero_right (N := N) (r := r) hK 0 (by simp [vw5Pair]) rfl
        simp only [vw5Pair, Nat.sub_zero] at h
        exact_mod_cast (by simpa [hTcard] using h : (C 0).card = Tset.card * (r + 1))
      exact_mod_cast (show (Real.sqrt ((C 0).card : ℝ))⁻¹ =
        (Real.sqrt (Tset.card : ℝ))⁻¹ * (Real.sqrt ((r : ℝ) + 1))⁻¹ by
          rw [hc0, Real.sqrt_mul hTpos.le, mul_inv])
    · simp [h0, show s ∉ C 0 by rw [hcmem]; simp only [vw5Pair]; omega]
  · simp only [vw5ColB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero, zero_add]
    by_cases h1 : ((insert s.1.2 s.1.1) ∩ K).card = 1
    · simp only [h1, ↓reduceIte]; by_cases hy : s.1.2 ∈ K
      · have hy1 : ({s.1.2} ∩ K).card = 1 := by simp [hy]
        simp only [show s ∈ C 1 by rw [hcmem]; simp only [vw5Pair]; omega,
          show s ∉ C 2 by rw [hcmem]; simp only [vw5Pair]; omega, ↓reduceIte, mul_zero, add_zero]
        have hc1 : ((C 1).card : ℝ) = (Tset.card : ℝ) * 1 := by
          have h := card_vwClass_eq_one_right (N := N) (r := r) hK 1 (by simp [vw5Pair]) rfl
          simp only [vw5Pair, Nat.sub_zero] at h
          exact_mod_cast (by simpa [hTcard] using h : (C 1).card = Tset.card * 1)
        exact_mod_cast sqrt_div_mul_inv zero_lt_one hr1_pos hTpos hc1
      · have hy0 : ({s.1.2} ∩ K).card = 0 := by simp [hy]
        simp only [show s ∉ C 1 by rw [hcmem]; simp only [vw5Pair]; omega,
          show s ∈ C 2 by rw [hcmem]; simp only [vw5Pair]; omega, ↓reduceIte, mul_zero, zero_add]
        have hc2 : ((C 2).card : ℝ) = (Tset.card : ℝ) * (r : ℝ) := by
          have h := card_vwClass_eq_zero_right (N := N) (r := r) hK 2 (by simp [vw5Pair]; omega) rfl
          simp only [vw5Pair] at h
          exact_mod_cast (by simpa [hTcard] using h : (C 2).card = Tset.card * r)
        exact_mod_cast sqrt_div_mul_inv (by linarith only [hrR]) hr1_pos hTpos hc2
    · simp [h1, show s ∉ C 1 by rw [hcmem]; simp only [vw5Pair]; omega,
        show s ∉ C 2 by rw [hcmem]; simp only [vw5Pair]; omega]
  · simp only [vw5ColB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero, zero_add]
    by_cases h2 : ((insert s.1.2 s.1.1) ∩ K).card = 2
    · simp only [h2, ↓reduceIte]; by_cases hy : s.1.2 ∈ K
      · have hy1 : ({s.1.2} ∩ K).card = 1 := by simp [hy]
        simp only [show s ∈ C 3 by rw [hcmem]; simp only [vw5Pair]; omega,
          show s ∉ C 4 by rw [hcmem]; simp only [vw5Pair]; omega, ↓reduceIte, mul_zero, add_zero]
        have hc3 : ((C 3).card : ℝ) = (Tset.card : ℝ) * 2 := by
          have h := card_vwClass_eq_one_right (N := N) (r := r) hK 3 (by simp [vw5Pair]; omega) rfl
          simp only [vw5Pair] at h
          exact_mod_cast (by simpa [hTcard] using h : (C 3).card = Tset.card * 2)
        exact_mod_cast sqrt_div_mul_inv (by norm_num) hr1_pos hTpos hc3
      · have hy0 : ({s.1.2} ∩ K).card = 0 := by simp [hy]
        simp only [show s ∉ C 3 by rw [hcmem]; simp only [vw5Pair]; omega,
          show s ∈ C 4 by rw [hcmem]; simp only [vw5Pair]; omega, ↓reduceIte, mul_zero, zero_add]
        have hc4 : ((C 4).card : ℝ) = (Tset.card : ℝ) * ((r : ℝ) - 1) := by
          have h := card_vwClass_eq_zero_right (N := N) (r := r) hK 4 (by simp [vw5Pair]; omega) rfl
          simp only [vw5Pair] at h
          have hcast := congrArg (Nat.cast (R := ℝ)) (by simpa [hTcard] using h :
            (C 4).card = Tset.card * (r - 1))
          simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hcast
          exact hcast
        exact_mod_cast sqrt_div_mul_inv (by linarith only [hrR]) hr1_pos hTpos hc4
    · simp [h2, show s ∉ C 3 by rw [hcmem]; simp only [vw5Pair]; omega,
        show s ∉ C 4 by rw [hcmem]; simp only [vw5Pair]; omega]

private theorem embed_vw5PerpB_mem_orth {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (k : Fin 2) :
    vertexWalkEmbed N r K hK hr hN (vw5PerpB N r k) ∈ (vertexWalkSubspaceB N r)ᗮ := by
  rw [vertexWalkSubspaceB, Submodule.mem_orthogonal]; intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨⟨T, hT⟩, rfl⟩
  have hinner_cls : ∀ i : Fin 5,
      ⟪vertexWalkPhiB N r T, vw5BasisVec N r K i⟫_ℂ =
        (((Finset.univ.filter fun s : VertexWalkState N r ↦
          insert s.1.2 s.1.1 = T ∧ s ∈ vertexWalkClass N r K i).card : ℝ) /
          (Real.sqrt ((r : ℝ) + 1) * Real.sqrt ((vertexWalkClass N r K i).card : ℝ)) : ℝ) := by
    intro i; rw [PiLp.inner_apply]
    have hterm : ∀ s : VertexWalkState N r,
        ⟪vertexWalkPhiB N r T s, vw5BasisVec N r K i s⟫_ℂ =
          if insert s.1.2 s.1.1 = T ∧ s ∈ vertexWalkClass N r K i then
            (((Real.sqrt ((r : ℝ) + 1) * Real.sqrt ((vertexWalkClass N r K i).card : ℝ))⁻¹ : ℝ) :
              ℂ) else 0 := fun s ↦ by
      simp only [vertexWalkPhiB, vw5BasisVec, uniformState_apply, Finset.mem_filter,
        Finset.mem_univ, true_and, RCLike.inner_apply]
      by_cases h1 : insert s.1.2 s.1.1 = T <;> by_cases h2 : s ∈ vertexWalkClass N r K i <;>
        simp [h1, h2, card_filter_T_eq T hT, Nat.cast_add, Nat.cast_one]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [show vertexWalkEmbed N r K hK hr hN (vw5PerpB N r k) =
      ∑ i : Fin 5, (vw5PerpB N r k) i • vw5BasisVec N r K i from rfl, inner_sum]
  simp_rw [inner_smul_right, hinner_cls]; rw [Fin.sum_univ_five]
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hfilt_T : ∀ (i : Fin 5) (l : ℕ),
      (T ∩ K).card = (vw5Pair i).1 + (vw5Pair i).2 → (vw5Pair i).2 = l →
      (Finset.univ.filter fun s : VertexWalkState N r ↦
        insert s.1.2 s.1.1 = T ∧ s ∈ vertexWalkClass N r K i).card =
      (Finset.univ.filter fun s : VertexWalkState N r ↦
        insert s.1.2 s.1.1 = T ∧ ({s.1.2} ∩ K).card = l).card := fun i l hTK hl ↦ by
    congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vertexWalkClass, hl]
    exact ⟨fun ⟨hsT, _, hb⟩ ↦ ⟨hsT, hb⟩,
      fun ⟨hsT, hb⟩ ↦ ⟨hsT, by have := card_insert_inter_eq K s; rw [hsT, hTK] at this; omega, hb⟩⟩
  have hempty : ∀ (m : ℕ), (T ∩ K).card ≠ m → ∀ i : Fin 5, (vw5Pair i).1 + (vw5Pair i).2 = m →
      (Finset.univ.filter fun s : VertexWalkState N r ↦
        insert s.1.2 s.1.1 = T ∧ s ∈ vertexWalkClass N r K i) = ∅ := fun m hm i hi ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]; intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vertexWalkClass] at hs
    have := card_insert_inter_eq K s; rw [hs.1] at this; omega
  fin_cases k
  · simp only [vw5PerpB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero, zero_add]
    by_cases hTK : (T ∩ K).card = 1
    · rw [hfilt_T 1 1 hTK rfl, card_filter_T_inter hT hTK (by omega),
        hfilt_T 2 0 hTK rfl, card_filter_T_inter hT hTK (by omega)]; simp only [↓reduceIte,
        one_ne_zero]
      have hS1' : ((vertexWalkClass N r K 1).card : ℝ) = (2 * ((N - 2).choose r : ℝ)) * 1 := by
        have h := card_vwClass_eq_one_right (N := N) (r := r) hK 1 (by simp [vw5Pair]) rfl
        simp only [vw5Pair, Nat.sub_zero] at h; exact_mod_cast h
      have hS2' : ((vertexWalkClass N r K 2).card : ℝ) =
          (2 * ((N - 2).choose r : ℝ)) * (r : ℝ) := by
        have h := card_vwClass_eq_zero_right (N := N) (r := r) hK 2 (by simp [vw5Pair]; omega) rfl
        simp only [vw5Pair, Nat.choose_one_right, Nat.add_sub_cancel] at h; exact_mod_cast h
      have hch_pos : (0 : ℝ) < 2 * ((N - 2).choose r : ℝ) := by
        have := Nat.choose_pos (by omega : r ≤ N - 2); positivity
      have hreal := sqrt_cancel_zero (d := (r : ℝ) + 1)
        (by linarith only [hrR] : (0 : ℝ) < (r : ℝ)) zero_lt_one hch_pos
      rw [← hS1', ← hS2'] at hreal; exact_mod_cast hreal
    · simp [hempty 1 hTK 1 rfl, hempty 1 hTK 2 rfl]
  · simp only [vw5PerpB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero, zero_add]
    by_cases hTK : (T ∩ K).card = 2
    · rw [hfilt_T 3 1 hTK rfl, card_filter_T_inter hT hTK (by omega),
        hfilt_T 4 0 hTK rfl, card_filter_T_inter hT hTK (by omega)]
      simp only [↓reduceIte, one_ne_zero, show r + 1 - 2 = r - 1 by omega]
      have hS3' : ((vertexWalkClass N r K 3).card : ℝ) = ((N - 2).choose (r - 1) : ℝ) * 2 := by
        have h := card_vwClass_eq_one_right (N := N) (r := r) hK 3 (by simp [vw5Pair]; omega) rfl
        simp only [vw5Pair, Nat.choose_self, one_mul] at h; exact_mod_cast h
      have hS4' : ((vertexWalkClass N r K 4).card : ℝ) =
          ((N - 2).choose (r - 1) : ℝ) * ((r : ℝ) - 1) := by
        have h := card_vwClass_eq_zero_right (N := N) (r := r) hK 4 (by simp [vw5Pair]; omega) rfl
        simp only [vw5Pair, Nat.choose_self, one_mul, show r + 1 - 2 = r - 1 by omega] at h
        have hcast := congrArg (Nat.cast (R := ℝ)) h
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hcast
        exact hcast
      have hcast_r : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hreal := sqrt_cancel_zero (d := (r : ℝ) + 1)
        (by linarith only [hrR] : (0 : ℝ) < (r : ℝ) - 1) (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega : r - 1 ≤ N - 2)))
      rw [← hS3', ← hS4'] at hreal; rw [hcast_r]; exact_mod_cast hreal
    · simp [hempty 2 hTK 3 rfl, hempty 2 hTK 4 rfl]

/-- Exact intertwining for `U_A(θ₁)` on `ℋ₀` (`main.tex:291`). -/
theorem vertexWalkUA_embed {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (θ₁ : ℝ) (v : EuclideanSpace ℂ (Fin 5)) :
    vertexWalkUA N r θ₁ (vertexWalkEmbed N r K hK hr hN v) =
      vertexWalkEmbed N r K hK hr hN (vw5UA N r θ₁ v) := by
  conv_lhs => rw [span_vw5A_eq_top hN v]
  conv_rhs => rw [span_vw5A_eq_top hN v]
  simp only [map_add, map_sum, map_smul, vertexWalkUA, vw5UA]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [phaseShift_of_mem _ _ (embed_vw5ColA_mem hK hr hN i),
      phaseShift_of_mem (vw5SubA N r) θ₁ (Submodule.subset_span (Set.mem_range_self i)), map_smul]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [phaseShift_of_mem_orthogonal _ _ (embed_vw5PerpA_mem_orth hK hr hN k),
      phaseShift_of_mem_orthogonal _ _ (vw5PerpA_mem_orth k)]

/-- Exact intertwining for `U_B(θ₂)` on `ℋ₀` (`main.tex:291`). -/
theorem vertexWalkUB_embed {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (θ₂ : ℝ) (v : EuclideanSpace ℂ (Fin 5)) :
    vertexWalkUB N r θ₂ (vertexWalkEmbed N r K hK hr hN v) =
      vertexWalkEmbed N r K hK hr hN (vw5UB N r θ₂ v) := by
  conv_lhs => rw [span_vw5B_eq_top (N := N) hr v]
  conv_rhs => rw [span_vw5B_eq_top (N := N) hr v]
  simp only [map_add, map_sum, map_smul, vertexWalkUB, vw5UB]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [phaseShift_of_mem _ _ (embed_vw5ColB_mem hK hr hN i),
      phaseShift_of_mem (vw5SubB N r) θ₂ (Submodule.subset_span (Set.mem_range_self i)), map_smul]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [phaseShift_of_mem_orthogonal _ _ (embed_vw5PerpB_mem_orth hK hr hN k),
      phaseShift_of_mem_orthogonal _ _ (vw5PerpB_mem_orth k)]

/-- Exact intertwining for `U^[t]` on `ℋ₀`. -/
theorem vertexWalkStep_embed {N r : ℕ} {K : Finset (Fin N)} (hK : K.card = 2)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (θ₁ θ₂ : ℝ) (t : ℕ) (v : EuclideanSpace ℂ (Fin 5)) :
    (vertexWalkStep N r θ₁ θ₂)^[t] (vertexWalkEmbed N r K hK hr hN v) =
      vertexWalkEmbed N r K hK hr hN ((vw5Step N r θ₁ θ₂)^[t] v) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [vertexWalkStep, vw5Step, LinearIsometryEquiv.trans_apply]
    rw [vertexWalkUA_embed, vertexWalkUB_embed]

end Papers.arxiv_2309_13268
