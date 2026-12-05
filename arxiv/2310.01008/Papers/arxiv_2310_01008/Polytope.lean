module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Arthur Dumas, Sven
   Schewe, "An Objective Improvement Approach to Solving Discounted Payoff Games",
   arXiv:2310.01008, https://arxiv.org/abs/2310.01008, DOI:
   https://doi.org/10.4204/EPTCS.390.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2310_01008.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polytope Structure, Bases, LP Optimality, Sharpness, and Improving DPGs

This module develops the linear-algebraic and polyhedral theory underlying the constraint system
$H$ in Sections 4 and 5.3 of Dell'Erba, Dumas, and Schewe,
*An Objective Improvement Approach to Solving Discounted Payoff Games* (`arXiv:2310.01008`).

It connects the constraint system $H$ directly to `TauCeti.polyhedron` and `TauCeti.activeSet`,
and proves existence of optimal basic feasible solutions using linear programming duality from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.

## Main definitions

- `DiscountedPayoffGame.edgeDual`, `edgeRhs`: The linear functional and constant defining each
  constraint $I_e$ of $H$.
- `DiscountedPayoffGame.IsBasis`, `basisVal`, `IsFeasibleBasis`: Bases $\mathbf{b}$ of $H$ and
  their uniquely determined valuations $\mathrm{val}(\mathbf{b})$.
- `DiscountedPayoffGame.IsOptimalVal`, `IsBasicOptimalVal`: Optimal LP valuations for
  $f'_\sigma$ on $H$.
- `DiscountedPayoffGame.IsSharp`: Sharp DPGs (every feasible basis valuation has exactly $|V|$
  sharp edges).
- `DiscountedPayoffGame.IsNeighbourBasis`, `IsNeighbourVal`: Single base changes and neighbouring
  valuations.
- `DiscountedPayoffGame.IsImproving`: Improving DPGs (Section 5.3).

## Main results

- `DiscountedPayoffGame.satisfiesH_iff_mem_polyhedron`: Equivalence of $H$ with
  `TauCeti.polyhedron`.
- `DiscountedPayoffGame.exists_isBasicOptimalVal`: Every DPG and strategy with positive offset
  weights has an optimal LP solution given by a feasible basis of $H$.
- `DiscountedPayoffGame.isSharp_iff_basisVal_injOn_feasible`: Sharpness is equivalent to distinct
  feasible bases having distinct valuations.
- `DiscountedPayoffGame.isImproving_of_isSharp`: Every sharp DPG is improving for any positive
  offset weights.
-/

public section

namespace Papers.arxiv_2310_01008

namespace DiscountedPayoffGame

variable {V : Type*} [Fintype V]

/-- Sign factor (`+1` for Max, `-1` for Min) aligning edge offsets with inequalities `c ≤ f x`. -/
def playerSign : Player → ℝ
  | .max => 1
  | .min => -1

theorem playerSign_ne_zero (p : Player) : playerSign p ≠ 0 := by
  cases p <;> norm_num [playerSign]

/-- The linear functional $g_e(x) = \pm (x(v) - \lambda_e x(v'))$ of edge $e = (v, v')$. -/
def edgeDual (G : DiscountedPayoffGame V) (e : V × V) : Module.Dual ℝ (V → ℝ) where
  toFun x := playerSign (G.owner e.1) * (x e.1 - G.discount e * x e.2)
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem edgeDual_apply (G : DiscountedPayoffGame V) (e : V × V) (x : V → ℝ) :
    G.edgeDual e x = playerSign (G.owner e.1) * (x e.1 - G.discount e * x e.2) := by
  rfl

/-- The constant right-hand side $c_e = \pm w_e$ of edge $e$. -/
def edgeRhs (G : DiscountedPayoffGame V) (e : V × V) : ℝ :=
  playerSign (G.owner e.1) * G.weight e

theorem edgeRhs_eq (G : DiscountedPayoffGame V) (e : V × V) :
    G.edgeRhs e = playerSign (G.owner e.1) * G.weight e := by
  rfl

theorem offset_eq_edgeDual_sub (G : DiscountedPayoffGame V) (val : V → ℝ) (e : V × V) :
    G.offset val e = G.edgeDual e val - G.edgeRhs e := by
  unfold edgeDual edgeRhs
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  cases hv : G.owner e.1
  · rw [G.offset_of_min hv]; simp [playerSign]; ring
  · rw [G.offset_of_max hv]; simp [playerSign]; ring

theorem offset_add_smul (G : DiscountedPayoffGame V) (val d : V → ℝ) (t : ℝ) (e : V × V) :
    G.offset (val + t • d) e = G.offset val e + t * G.edgeDual e d := by
  rw [offset_eq_edgeDual_sub, offset_eq_edgeDual_sub, map_add, map_smul, smul_eq_mul]
  ring

/-- Equivalence between `G.SatisfiesH` and membership in `TauCeti.polyhedron`. -/
theorem satisfiesH_iff_mem_polyhedron (G : DiscountedPayoffGame V) (val : V → ℝ) :
    G.SatisfiesH val ↔
      val ∈ TauCeti.polyhedron (fun e : G.Edge ↦ G.edgeDual e.1)
        (fun e : G.Edge ↦ G.edgeRhs e.1) := by
  rw [satisfiesH_iff, TauCeti.mem_polyhedron]
  constructor
  · intro h ⟨e, he⟩
    have h0 := h e he
    rw [offset_eq_edgeDual_sub] at h0
    linarith
  · intro h e he
    rw [offset_eq_edgeDual_sub]
    linarith [h ⟨e, he⟩]

theorem mem_sharpEdges_iff_mem_activeSet (G : DiscountedPayoffGame V) (val : V → ℝ)
    (e : G.Edge) :
    e.1 ∈ G.sharpEdges val ↔
      e ∈ TauCeti.activeSet (fun e : G.Edge ↦ G.edgeDual e.1)
        (fun e : G.Edge ↦ G.edgeRhs e.1) val := by
  rw [mem_sharpEdges, TauCeti.mem_activeSet, offset_eq_edgeDual_sub]
  simp only [e.2, true_and, sub_eq_zero]

theorem edgeDual_eq_zero_iff (G : DiscountedPayoffGame V) (e : V × V) (d : V → ℝ) :
    G.edgeDual e d = 0 ↔ d e.1 = G.discount e * d e.2 := by
  unfold edgeDual
  simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_eq_zero, playerSign_ne_zero, false_or,
    sub_eq_zero]

theorem edgeDual_ne_zero (G : DiscountedPayoffGame V) {e : V × V} (he : e ∈ G.edges) :
    G.edgeDual e ≠ 0 := by
  classical
  intro h0
  have hval := congr_arg (fun f : Module.Dual ℝ (V → ℝ) ↦ f (Pi.single e.1 1)) h0
  simp only [LinearMap.zero_apply] at hval
  rw [edgeDual_eq_zero_iff] at hval
  by_cases hloop : e.1 = e.2
  · rw [← hloop, Pi.single_eq_same] at hval
    have hlt := G.discount_lt_one e he
    linarith
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hloop)] at hval
    linarith

/-- The constraint polyhedron $H$ contains no lines: any vector in the kernel of all edge
functionals is zero. -/
theorem eq_zero_of_forall_edgeDual_eq_zero (G : DiscountedPayoffGame V) {d : V → ℝ}
    (hd : ∀ e ∈ G.edges, G.edgeDual e d = 0) : d = 0 := by
  by_contra hne
  have hV : (Finset.univ : Finset V).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply hne
    ext v
    exact absurd (Finset.mem_univ v) (by rw [hE]; simp)
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u ↦ |d u|) hV
  have hpos : 0 < |d v| := by
    by_contra hle
    push Not at hle
    apply hne
    ext u
    have hu : |d u| ≤ 0 := le_trans (hvmax u (Finset.mem_univ u)) hle
    exact abs_eq_zero.mp (le_antisymm hu (abs_nonneg _))
  obtain ⟨v', hv'⟩ := G.no_sinks v
  have heq := (G.edgeDual_eq_zero_iff (v, v') d).mp (hd (v, v') hv')
  have habs : |d v| = G.discount (v, v') * |d v'| := by
    rw [heq, abs_mul, abs_of_nonneg (G.discount_nonneg _ hv')]
  have hle : G.discount (v, v') * |d v'| ≤ G.discount (v, v') * |d v| :=
    mul_le_mul_of_nonneg_left (hvmax v' (Finset.mem_univ v')) (G.discount_nonneg _ hv')
  have hlt : G.discount (v, v') * |d v| < 1 * |d v| :=
    mul_lt_mul_of_pos_right (G.discount_lt_one _ hv') hpos
  linarith

/-- The linear part of the biased objective function $f'_\sigma$. -/
def weightedObjLinear (G : DiscountedPayoffGame V) (α : V × V → ℝ) (σ : G.JointStrategy) :
    Module.Dual ℝ (V → ℝ) :=
  ∑ v : V, α (v, σ.toFun v) • G.edgeDual (v, σ.toFun v)

/-- The constant term of the biased objective function $f'_\sigma$. -/
def weightedObjConst (G : DiscountedPayoffGame V) (α : V × V → ℝ) (σ : G.JointStrategy) : ℝ :=
  ∑ v : V, α (v, σ.toFun v) * G.edgeRhs (v, σ.toFun v)

theorem weightedObjFun_eq_linear_sub (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (σ : G.JointStrategy) (val : V → ℝ) :
    G.weightedObjFun α σ val = G.weightedObjLinear α σ val - G.weightedObjConst α σ := by
  rw [weightedObjFun_eq_sum]
  unfold weightedObjLinear weightedObjConst
  simp only [weightedOffset_eq, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    offset_eq_edgeDual_sub, mul_sub, Finset.sum_sub_distrib]

theorem weightedObjFun_add_smul (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (σ : G.JointStrategy) (val d : V → ℝ) (t : ℝ) :
    G.weightedObjFun α σ (val + t • d) =
      G.weightedObjFun α σ val + t * G.weightedObjLinear α σ d := by
  rw [weightedObjFun_eq_linear_sub, weightedObjFun_eq_linear_sub, map_add, map_smul, smul_eq_mul]
  ring

/-! ### Bases of $H$ and Basis Valuations -/

/-- The linear evaluation map $x \mapsto (g_e(x))_{e \in b}$ associated with an edge subset `b`. -/
def basisLinearMap (G : DiscountedPayoffGame V) (b : Finset (V × V)) :
    (V → ℝ) →ₗ[ℝ] (b → ℝ) where
  toFun x e := G.edgeDual e.1 x
  map_add' x y := by ext e; exact map_add (G.edgeDual e.1) x y
  map_smul' c x := by ext e; exact map_smul (G.edgeDual e.1) c x

theorem basisLinearMap_apply (G : DiscountedPayoffGame V) (b : Finset (V × V)) (x : V → ℝ)
    (e : b) : G.basisLinearMap b x e = G.edgeDual e.1 x := by
  rfl

/-- A subset `b ⊆ G.edges` is a basis of $H$ (Section 4) if it has $|V|$ edges and the equations
`offset val e = 0` for `e ∈ b` uniquely determine a valuation `val : V → ℝ`. -/
def IsBasis (G : DiscountedPayoffGame V) (b : Finset (V × V)) : Prop :=
  b ⊆ G.edges ∧ b.card = Fintype.card V ∧ ∃! val : V → ℝ, ∀ e ∈ b, G.offset val e = 0

theorem isBasis_iff (G : DiscountedPayoffGame V) (b : Finset (V × V)) :
    G.IsBasis b ↔
      b ⊆ G.edges ∧ b.card = Fintype.card V ∧ ∃! val : V → ℝ, ∀ e ∈ b, G.offset val e = 0 := by
  rfl

theorem IsBasis.subset {G : DiscountedPayoffGame V} {b : Finset (V × V)} (hb : G.IsBasis b) :
    b ⊆ G.edges := hb.1

theorem IsBasis.card_eq {G : DiscountedPayoffGame V} {b : Finset (V × V)} (hb : G.IsBasis b) :
    b.card = Fintype.card V := hb.2.1

theorem basisLinearMap_bijective_iff_injective (G : DiscountedPayoffGame V)
    {b : Finset (V × V)} (hcard : b.card = Fintype.card V) :
    Function.Bijective (G.basisLinearMap b) ↔ Function.Injective (G.basisLinearMap b) := by
  have hfin : Module.finrank ℝ (V → ℝ) = Module.finrank ℝ (b → ℝ) := by
    simp [hcard]
  exact ⟨fun h ↦ h.1, fun hinj ↦
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩⟩

theorem isBasis_iff_injective (G : DiscountedPayoffGame V) (b : Finset (V × V)) :
    G.IsBasis b ↔ b ⊆ G.edges ∧ b.card = Fintype.card V ∧
      Function.Injective (G.basisLinearMap b) := by
  unfold IsBasis
  constructor
  · rintro ⟨hsub, hcard, val, hval, huniq⟩
    refine ⟨hsub, hcard, ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro d hd
    have hval' : ∀ e ∈ b, G.offset (val + d) e = 0 := by
      intro e he
      have hd0 : G.edgeDual e d = 0 := by
        have := congr_fun (LinearMap.mem_ker.mp hd) ⟨e, he⟩
        exact this
      have h1 : G.offset (val + (1 : ℝ) • d) e = G.offset val e + 1 * G.edgeDual e d :=
        G.offset_add_smul val d 1 e
      rw [one_smul, one_mul, hval e he, hd0, add_zero] at h1
      exact h1
    have heq : val + d = val := huniq (val + d) hval'
    simpa using heq
  · rintro ⟨hsub, hcard, hinj⟩
    refine ⟨hsub, hcard, ?_⟩
    have hbij := (G.basisLinearMap_bijective_iff_injective hcard).mpr hinj
    obtain ⟨val, hval⟩ := hbij.2 (fun e : b ↦ G.edgeRhs e.1)
    refine ⟨val, ?_, ?_⟩
    · intro e he
      rw [offset_eq_edgeDual_sub]
      have := congr_fun hval ⟨e, he⟩
      change G.edgeDual e val = G.edgeRhs e at this
      linarith
    · intro y hy
      apply hinj
      ext ⟨e, he⟩
      have hy0 := hy e he
      rw [offset_eq_edgeDual_sub] at hy0
      have hv0 := congr_fun hval ⟨e, he⟩
      change G.edgeDual e val = G.edgeRhs e at hv0
      change G.edgeDual e y = G.edgeDual e val
      linarith

/-- Whether a subset `b` is a basis depends only on the edge set and discount factors, not on the
edge weights or vertex owners. -/
theorem isBasis_congr_edges_discount {G₁ G₂ : DiscountedPayoffGame V}
    (hedges : G₁.edges = G₂.edges) (hdisc : ∀ e ∈ G₁.edges, G₁.discount e = G₂.discount e)
    (b : Finset (V × V)) : G₁.IsBasis b ↔ G₂.IsBasis b := by
  rw [isBasis_iff_injective, isBasis_iff_injective]
  constructor <;> rintro ⟨hsub, hcard, hinj⟩
  · refine ⟨hedges ▸ hsub, hcard, ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro d hd
    have hd1 : d ∈ LinearMap.ker (G₁.basisLinearMap b) := by
      rw [LinearMap.mem_ker]
      ext ⟨e, he⟩
      have h2 : G₂.edgeDual e d = 0 := congr_fun (LinearMap.mem_ker.mp hd) ⟨e, he⟩
      rw [edgeDual_eq_zero_iff, ← hdisc e (hsub he), ← edgeDual_eq_zero_iff] at h2
      exact h2
    rw [LinearMap.ker_eq_bot.mpr hinj] at hd1
    exact hd1
  · refine ⟨hedges.symm ▸ hsub, hcard, ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro d hd
    have hd2 : d ∈ LinearMap.ker (G₂.basisLinearMap b) := by
      rw [LinearMap.mem_ker]
      ext ⟨e, he⟩
      have h1 : G₁.edgeDual e d = 0 := congr_fun (LinearMap.mem_ker.mp hd) ⟨e, he⟩
      rw [edgeDual_eq_zero_iff, hdisc e (hedges.symm ▸ hsub he), ← edgeDual_eq_zero_iff] at h1
      exact h1
    rw [LinearMap.ker_eq_bot.mpr hinj] at hd2
    exact hd2

/-- The invertible linear equivalence `(V → ℝ) ≃ₗ[ℝ] (b → ℝ)` associated to a basis `b`. -/
noncomputable def basisLinearEquiv (G : DiscountedPayoffGame V) (b : Finset (V × V))
    (hb : G.IsBasis b) : (V → ℝ) ≃ₗ[ℝ] (b → ℝ) :=
  LinearEquiv.ofBijective (G.basisLinearMap b)
    ((G.basisLinearMap_bijective_iff_injective hb.2.1).mpr ((G.isBasis_iff_injective b).mp hb).2.2)

theorem basisLinearEquiv_apply (G : DiscountedPayoffGame V) {b : Finset (V × V)}
    (hb : G.IsBasis b) (x : V → ℝ) (e : b) :
    G.basisLinearEquiv b hb x e = G.edgeDual e.1 x := by
  rfl

/-- The valuation $\mathrm{val}(\mathbf{b})$ uniquely determined by a basis `b` of $H$. -/
noncomputable def basisVal (G : DiscountedPayoffGame V) (b : Finset (V × V))
    (hb : G.IsBasis b) : V → ℝ :=
  (G.basisLinearEquiv b hb).symm (fun e : b ↦ G.edgeRhs e.1)

theorem offset_basisVal_of_mem (G : DiscountedPayoffGame V) {b : Finset (V × V)}
    (hb : G.IsBasis b) {e : V × V} (he : e ∈ b) : G.offset (G.basisVal b hb) e = 0 := by
  rw [offset_eq_edgeDual_sub]
  have h := congr_fun ((G.basisLinearEquiv b hb).apply_symm_apply (fun e : b ↦ G.edgeRhs e.1))
    ⟨e, he⟩
  change G.edgeDual e (G.basisVal b hb) = G.edgeRhs e at h
  linarith

theorem eq_basisVal_of_offset_eq_zero (G : DiscountedPayoffGame V) {b : Finset (V × V)}
    (hb : G.IsBasis b) {val : V → ℝ} (hval : ∀ e ∈ b, G.offset val e = 0) :
    val = G.basisVal b hb := by
  apply ((G.isBasis_iff_injective b).mp hb).2.2
  ext ⟨e, he⟩
  have h1 := hval e he
  have h2 := G.offset_basisVal_of_mem hb he
  rw [offset_eq_edgeDual_sub] at h1 h2
  change G.edgeDual e val = G.edgeDual e (G.basisVal b hb)
  linarith

theorem basis_subset_sharpEdges_basisVal (G : DiscountedPayoffGame V) {b : Finset (V × V)}
    (hb : G.IsBasis b) : b ⊆ G.sharpEdges (G.basisVal b hb) := by
  intro e he
  exact mem_sharpEdges.mpr ⟨hb.1 he, G.offset_basisVal_of_mem hb he⟩

/-- `basisVal` depends only on the weights and discount factors of the edges in `b`. -/
theorem basisVal_congr_weight {G₁ G₂ : DiscountedPayoffGame V}
    (hdisc : ∀ e ∈ G₁.edges, G₁.discount e = G₂.discount e)
    {b : Finset (V × V)} (hb₁ : G₁.IsBasis b) (hb₂ : G₂.IsBasis b)
    (hw : ∀ e ∈ b, G₁.weight e = G₂.weight e) :
    G₁.basisVal b hb₁ = G₂.basisVal b hb₂ := by
  apply G₂.eq_basisVal_of_offset_eq_zero hb₂
  intro e he
  have h1 := G₁.offset_basisVal_of_mem hb₁ he
  rw [offset_eq_zero_iff] at h1 ⊢
  rw [← hw e he, ← hdisc e (hb₁.1 he)]
  exact h1

/-- The dual basis direction $d_e \in (V \to \mathbb{R})$ for $e \in b$, satisfying
$g_{e'}(d_e) = \delta_{e', e}$ for all $e' \in b$. -/
noncomputable def basisDir (G : DiscountedPayoffGame V) (b : Finset (V × V))
    (hb : G.IsBasis b) (e : b) : V → ℝ := by
  classical
  exact (G.basisLinearEquiv b hb).symm (Pi.single e (1 : ℝ))

theorem edgeDual_basisDir_self (G : DiscountedPayoffGame V) {b : Finset (V × V)}
    (hb : G.IsBasis b) (e : b) : G.edgeDual e.1 (G.basisDir b hb e) = 1 := by
  classical
  have h := congr_fun ((G.basisLinearEquiv b hb).apply_symm_apply
    (Pi.single (M := fun _ : b ↦ ℝ) e (1 : ℝ))) e
  change G.edgeDual e.1 (G.basisDir b hb e) = Pi.single (M := fun _ : b ↦ ℝ) e (1 : ℝ) e at h
  rw [Pi.single_eq_same] at h
  exact h

theorem edgeDual_basisDir_ne (G : DiscountedPayoffGame V) {b : Finset (V × V)}
    (hb : G.IsBasis b) {e e' : b} (hne : e' ≠ e) : G.edgeDual e'.1 (G.basisDir b hb e) = 0 := by
  classical
  have h := congr_fun ((G.basisLinearEquiv b hb).apply_symm_apply
    (Pi.single (M := fun _ : b ↦ ℝ) e (1 : ℝ))) e'
  change G.edgeDual e'.1 (G.basisDir b hb e) = Pi.single (M := fun _ : b ↦ ℝ) e (1 : ℝ) e' at h
  rw [Pi.single_eq_of_ne hne] at h
  exact h

theorem eq_sum_edgeDual_smul_basisDir (G : DiscountedPayoffGame V) {b : Finset (V × V)}
    (hb : G.IsBasis b) (z : V → ℝ) :
    z = ∑ e : b, G.edgeDual e.1 z • G.basisDir b hb e := by
  classical
  apply ((G.isBasis_iff_injective b).mp hb).2.2
  ext e'
  change G.edgeDual e'.1 z = G.edgeDual e'.1 (∑ e : b, G.edgeDual e.1 z • G.basisDir b hb e)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single e']
  · rw [G.edgeDual_basisDir_self hb e', mul_one]
  · intro e _ hne
    rw [G.edgeDual_basisDir_ne hb (Ne.symm hne), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ e') hmem

/-! ### Feasible Bases, LP Optimality, and Existence of Optimal Basic Solutions -/

/-- A subset `b ⊆ G.edges` is a feasible basis of $H$ if it is a basis whose valuation satisfies
all constraints $H$. -/
def IsFeasibleBasis (G : DiscountedPayoffGame V) (b : Finset (V × V)) : Prop :=
  ∃ hb : G.IsBasis b, G.SatisfiesH (G.basisVal b hb)

theorem isFeasibleBasis_iff {G : DiscountedPayoffGame V} {b : Finset (V × V)} :
    G.IsFeasibleBasis b ↔ ∃ hb : G.IsBasis b, G.SatisfiesH (G.basisVal b hb) := by
  rfl

/-- A valuation `val` is optimal for the linear program $\min \{ f'_\sigma(x) \mid x \in H \}$. -/
def IsOptimalVal (G : DiscountedPayoffGame V) (α : V × V → ℝ) (σ : G.JointStrategy)
    (val : V → ℝ) : Prop :=
  G.SatisfiesH val ∧ ∀ x : V → ℝ, G.SatisfiesH x →
    G.weightedObjFun α σ val ≤ G.weightedObjFun α σ x

theorem isOptimalVal_iff {G : DiscountedPayoffGame V} {α : V × V → ℝ} {σ : G.JointStrategy}
    {val : V → ℝ} :
    G.IsOptimalVal α σ val ↔
      G.SatisfiesH val ∧ ∀ x : V → ℝ, G.SatisfiesH x →
        G.weightedObjFun α σ val ≤ G.weightedObjFun α σ x := by
  rfl

theorem IsOptimalVal.satisfiesH {G : DiscountedPayoffGame V} {α : V × V → ℝ} {σ : G.JointStrategy}
    {val : V → ℝ} (h : G.IsOptimalVal α σ val) : G.SatisfiesH val := h.1

theorem IsOptimalVal.le_of_satisfiesH {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    {σ : G.JointStrategy} {val : V → ℝ} (h : G.IsOptimalVal α σ val) {x : V → ℝ}
    (hx : G.SatisfiesH x) : G.weightedObjFun α σ val ≤ G.weightedObjFun α σ x := h.2 x hx

/-- A valuation `val` is an optimal basic feasible valuation returned at Line 5 of Algorithm 1
for the objective $f'_\sigma$ (Section 4). -/
def IsBasicOptimalVal (G : DiscountedPayoffGame V) (α : V × V → ℝ) (σ : G.JointStrategy)
    (val : V → ℝ) : Prop :=
  G.IsOptimalVal α σ val ∧ ∃ (b : Finset (V × V)) (hb : G.IsBasis b), val = G.basisVal b hb

theorem isBasicOptimalVal_iff {G : DiscountedPayoffGame V} {α : V × V → ℝ} {σ : G.JointStrategy}
    {val : V → ℝ} :
    G.IsBasicOptimalVal α σ val ↔
      G.IsOptimalVal α σ val ∧
        ∃ (b : Finset (V × V)) (hb : G.IsBasis b), val = G.basisVal b hb := by
  rfl

theorem IsBasicOptimalVal.isOptimal {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    {σ : G.JointStrategy} {val : V → ℝ} (h : G.IsBasicOptimalVal α σ val) :
    G.IsOptimalVal α σ val := h.1

theorem IsBasicOptimalVal.exists_basis {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    {σ : G.JointStrategy} {val : V → ℝ} (h : G.IsBasicOptimalVal α σ val) :
    ∃ (b : Finset (V × V)) (hb : G.IsBasis b), val = G.basisVal b hb := h.2

private lemma exists_isOptimalVal (G : DiscountedPayoffGame V) {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) (σ : G.JointStrategy) :
    ∃ x : V → ℝ, G.IsOptimalVal α σ x := by
  classical
  let A : Matrix G.Edge V ℝ := Matrix.of fun e v ↦ -G.edgeDual e.1 (Pi.single v 1)
  let b : G.Edge → ℝ := fun e ↦ -G.edgeRhs e.1
  let c : V → ℝ := fun v ↦ -G.weightedObjLinear α σ (Pi.single v 1)
  have hmul : ∀ (x : V → ℝ) (e : G.Edge), (Matrix.mulVec A x) e = -G.edgeDual e.1 x := by
    intro x e
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hx : x = ∑ v : V, x v • Pi.single v (1 : ℝ) := by
      ext u
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, neg_mul]
    rw [Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hfeas_iff : ∀ x : V → ℝ, Matrix.mulVec A x ≤ b ↔ G.SatisfiesH x := by
    intro x
    rw [satisfiesH_iff]
    constructor
    · intro h e he
      have h1 := h ⟨e, he⟩
      rw [hmul x ⟨e, he⟩] at h1
      rw [offset_eq_edgeDual_sub]
      linarith
    · intro h ⟨e, he⟩
      rw [hmul x ⟨e, he⟩]
      have h1 := h e he
      rw [offset_eq_edgeDual_sub] at h1
      linarith
  have hdot : ∀ x : V → ℝ, c ⬝ᵥ x = -G.weightedObjLinear α σ x := by
    intro x
    simp only [c, dotProduct]
    have hx : x = ∑ v : V, x v • Pi.single v (1 : ℝ) := by
      ext u
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, neg_mul]
    rw [Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hP : ∃ x, Matrix.mulVec A x ≤ b :=
    ⟨G.gameVal, (hfeas_iff G.gameVal).mpr G.gameVal_satisfiesH⟩
  have hbdd : BddAbove ((c ⬝ᵥ ·) '' { x | Matrix.mulVec A x ≤ b }) := by
    refine ⟨-G.weightedObjConst α σ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxH : G.SatisfiesH x := (hfeas_iff x).mp hx
    have hnonneg : 0 ≤ G.weightedObjFun α σ x :=
      G.weightedObjFun_nonneg (fun e he ↦ le_of_lt (hα e he)) σ hxH
    rw [weightedObjFun_eq_linear_sub] at hnonneg
    dsimp only
    rw [hdot x]
    linarith
  obtain ⟨x, hx, hgreat⟩ := Matrix.exists_isGreatest_of_bddAbove A b c hP hbdd
  refine ⟨x, (hfeas_iff x).mp hx, fun y hy ↦ ?_⟩
  have hle : c ⬝ᵥ y ≤ c ⬝ᵥ x := hgreat.2 ⟨y, (hfeas_iff y).mpr hy, rfl⟩
  rw [hdot y, hdot x] at hle
  rw [weightedObjFun_eq_linear_sub, weightedObjFun_eq_linear_sub]
  linarith

private lemma exists_optimal_full_rank (G : DiscountedPayoffGame V) {α : V × V → ℝ}
    (σ : G.JointStrategy) {x₀ : V → ℝ} (hx₀ : G.IsOptimalVal α σ x₀) :
    ∃ x : V → ℝ, G.IsOptimalVal α σ x ∧
      Submodule.span ℝ (G.edgeDual '' (G.sharpEdges x : Set (V × V))) = ⊤ := by
  classical
  have hstep : ∀ k : ℕ, ∀ x : V → ℝ, G.IsOptimalVal α σ x →
      Fintype.card V -
        Module.finrank ℝ (Submodule.span ℝ (G.edgeDual '' (G.sharpEdges x : Set (V × V)))) ≤ k →
      ∃ y : V → ℝ, G.IsOptimalVal α σ y ∧
        Submodule.span ℝ (G.edgeDual '' (G.sharpEdges y : Set (V × V))) = ⊤ := by
    intro k
    induction k with
    | zero =>
      intro x hx hle
      have hcard : Module.finrank ℝ (Module.Dual ℝ (V → ℝ)) = Fintype.card V := by
        rw [Subspace.dual_finrank_eq, Module.finrank_pi]
      have hge : Fintype.card V ≤
          Module.finrank ℝ (Submodule.span ℝ (G.edgeDual '' (G.sharpEdges x : Set (V × V)))) :=
        Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hle)
      have heq :
          Module.finrank ℝ (Submodule.span ℝ (G.edgeDual '' (G.sharpEdges x : Set (V × V)))) =
          Module.finrank ℝ (Module.Dual ℝ (V → ℝ)) :=
        le_antisymm (Submodule.finrank_le _) (by rw [hcard]; exact hge)
      exact ⟨x, hx, Submodule.eq_top_of_finrank_eq heq⟩
    | succ k ih =>
      intro x hx hle
      set W : Submodule ℝ (Module.Dual ℝ (V → ℝ)) :=
        Submodule.span ℝ (G.edgeDual '' (G.sharpEdges x : Set (V × V)))
      by_cases htop : W = ⊤
      · exact ⟨x, hx, htop⟩
      · have hlt : Module.finrank ℝ W < Fintype.card V := by
          have hcard : Module.finrank ℝ (Module.Dual ℝ (V → ℝ)) = Fintype.card V := by
            rw [Subspace.dual_finrank_eq, Module.finrank_pi]
          rw [← hcard]
          exact Submodule.finrank_lt htop
        -- Construct a nonzero vector `d` killed by all functionals in `W`.
        have hne_dual : ∃ d : V → ℝ, d ≠ 0 ∧ ∀ e ∈ G.sharpEdges x, G.edgeDual e d = 0 := by
          let T : (V → ℝ) →ₗ[ℝ] (G.sharpEdges x → ℝ) := G.basisLinearMap (G.sharpEdges x)
          have hker_ne : LinearMap.ker T ≠ ⊥ := by
            intro hbot
            have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
            have hspan : W = ⊤ := by
              rw [Submodule.eq_top_iff']
              intro φ
              have hdual_surj : Function.Surjective T.dualMap :=
                LinearMap.dualMap_surjective_iff.mpr hinj
              obtain ⟨ψ, hψ⟩ := hdual_surj φ
              rw [← hψ]
              have hψ_eq : T.dualMap ψ =
                  ∑ e : G.sharpEdges x, ψ (Pi.single e 1) • G.edgeDual e.1 := by
                apply LinearMap.ext
                intro z
                simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
                  smul_eq_mul]
                have hTz : T z =
                    ∑ e : G.sharpEdges x, G.edgeDual e.1 z • Pi.single e (1 : ℝ) := by
                  ext e'
                  simp [T, basisLinearMap, Finset.sum_apply, Pi.single_apply]
                rw [hTz, map_sum]
                simp only [map_smul, smul_eq_mul]
                congr 1
                ext e
                ring
              rw [hψ_eq]
              exact Submodule.sum_mem W fun e _ ↦
                Submodule.smul_mem W _ (Submodule.subset_span ⟨e.1, e.2, rfl⟩)
            exact htop hspan
          obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
          exact ⟨d, hd_ne, fun e he ↦ congr_fun (LinearMap.mem_ker.mp hd_mem) ⟨e, he⟩⟩
        obtain ⟨d₀, hd₀_ne, hd₀_zero⟩ := hne_dual
        -- Some edge has nonzero value on `d₀`; flip sign so some edge has strictly negative value.
        have hex_ne : ∃ e ∈ G.edges, G.edgeDual e d₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hd₀_ne (G.eq_zero_of_forall_edgeDual_eq_zero hall)
        obtain ⟨e₀, he₀E, he₀_ne⟩ := hex_ne
        let d : V → ℝ := if G.edgeDual e₀ d₀ < 0 then d₀ else -d₀
        have hd_zero : ∀ e ∈ G.sharpEdges x, G.edgeDual e d = 0 := by
          intro e he
          dsimp only [d]
          split_ifs
          · exact hd₀_zero e he
          · simp [hd₀_zero e he]
        have hd_neg : ∃ e ∈ G.edges, G.edgeDual e d < 0 := by
          refine ⟨e₀, he₀E, ?_⟩
          dsimp only [d]
          split_ifs with hlt0
          · exact hlt0
          · rw [map_neg]
            have hpos : 0 < G.edgeDual e₀ d₀ := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm he₀_ne)
            linarith
        -- Since `x` is optimal and `d` preserves active constraints, `weightedObjLinear d = 0`.
        have hxH : ∀ e ∈ G.edges, 0 ≤ G.offset x e := (satisfiesH_iff G x).mp hx.1
        have hL_zero : G.weightedObjLinear α σ d = 0 := by
          let S_pos := G.edges.filter fun e ↦ G.edgeDual e d ≠ 0
          have hsmall : ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → G.SatisfiesH (x + t • d) := by
            by_cases hS : S_pos.Nonempty
            · let δ := S_pos.inf' hS fun e ↦ G.offset x e / |G.edgeDual e d|
              have hδ_pos : 0 < δ := by
                rw [Finset.lt_inf'_iff]
                intro e he
                have heE : e ∈ G.edges := (Finset.mem_filter.mp he).1
                have hne0 : G.edgeDual e d ≠ 0 := (Finset.mem_filter.mp he).2
                have hnotsharp : e ∉ G.sharpEdges x := fun hs ↦ hne0 (hd_zero e hs)
                have hoff_pos : 0 < G.offset x e := by
                  have hge := hxH e heE
                  have hne : G.offset x e ≠ 0 := fun h0 ↦ hnotsharp (mem_sharpEdges.mpr ⟨heE, h0⟩)
                  exact lt_of_le_of_ne hge (Ne.symm hne)
                exact div_pos hoff_pos (abs_pos.mpr hne0)
              refine ⟨δ, hδ_pos, fun t ht ↦ (satisfiesH_iff G _).mpr fun e he ↦ ?_⟩
              rw [G.offset_add_smul]
              by_cases h0 : G.edgeDual e d = 0
              · rw [h0, mul_zero, add_zero]
                exact hxH e he
              · have heS : e ∈ S_pos := Finset.mem_filter.mpr ⟨he, h0⟩
                have hδ_le : δ ≤ G.offset x e / |G.edgeDual e d| := Finset.inf'_le _ heS
                have hmul : |t| * |G.edgeDual e d| ≤ G.offset x e := by
                  calc |t| * |G.edgeDual e d|
                      ≤ δ * |G.edgeDual e d| :=
                        mul_le_mul_of_nonneg_right ht (abs_nonneg _)
                    _ ≤ (G.offset x e / |G.edgeDual e d|) * |G.edgeDual e d| :=
                        mul_le_mul_of_nonneg_right hδ_le (abs_nonneg _)
                    _ = G.offset x e := div_mul_cancel₀ _ (abs_ne_zero.mpr h0)
                have hneg : -(t * G.edgeDual e d) ≤ G.offset x e := by
                  calc -(t * G.edgeDual e d) ≤ |t * G.edgeDual e d| := neg_le_abs _
                    _ = |t| * |G.edgeDual e d| := abs_mul _ _
                    _ ≤ G.offset x e := hmul
                linarith
            · refine ⟨1, zero_lt_one, fun t _ ↦ (satisfiesH_iff G _).mpr fun e he ↦ ?_⟩
              have h0 : G.edgeDual e d = 0 := by
                by_contra hne0
                exact hS ⟨e, Finset.mem_filter.mpr ⟨he, hne0⟩⟩
              rw [G.offset_add_smul, h0, mul_zero, add_zero]
              exact hxH e he
          obtain ⟨δ, hδ_pos, hfeas⟩ := hsmall
          have h1 := hx.2 (x + δ • d) (hfeas δ (by rw [abs_of_pos hδ_pos]))
          have h2 := hx.2 (x + (-δ) • d) (hfeas (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]))
          rw [G.weightedObjFun_add_smul] at h1 h2
          nlinarith
        -- Take the maximum step `tStar` along `d` staying inside `H`.
        let S_neg := G.edges.filter fun e ↦ G.edgeDual e d < 0
        have hS_neg : S_neg.Nonempty := by
          obtain ⟨e, heE, heneg⟩ := hd_neg
          exact ⟨e, Finset.mem_filter.mpr ⟨heE, heneg⟩⟩
        obtain ⟨e₁, he₁S, he₁_min⟩ :=
          Finset.exists_min_image S_neg (fun e ↦ G.offset x e / (-G.edgeDual e d)) hS_neg
        have he₁E : e₁ ∈ G.edges := (Finset.mem_filter.mp he₁S).1
        have he₁_neg : G.edgeDual e₁ d < 0 := (Finset.mem_filter.mp he₁S).2
        let tStar : ℝ := G.offset x e₁ / (-G.edgeDual e₁ d)
        have htStar_nonneg : 0 ≤ tStar :=
          div_nonneg (hxH e₁ he₁E) (by linarith)
        let x' : V → ℝ := x + tStar • d
        have hx'_H : G.SatisfiesH x' := by
          rw [satisfiesH_iff]
          intro e he
          rw [G.offset_add_smul]
          by_cases hneg : G.edgeDual e d < 0
          · have heS : e ∈ S_neg := Finset.mem_filter.mpr ⟨he, hneg⟩
            have hle_ratio : tStar ≤ G.offset x e / (-G.edgeDual e d) := he₁_min e heS
            have hmul : tStar * (-G.edgeDual e d) ≤ G.offset x e :=
              (le_div_iff₀ (by linarith)).mp hle_ratio
            linarith
          · have hge0 : 0 ≤ G.edgeDual e d := not_lt.mp hneg
            have h1 := hxH e he
            nlinarith
        have hx'_opt : G.IsOptimalVal α σ x' := by
          refine ⟨hx'_H, fun y hy ↦ ?_⟩
          have hobj : G.weightedObjFun α σ x' = G.weightedObjFun α σ x := by
            rw [G.weightedObjFun_add_smul, hL_zero, mul_zero, add_zero]
          rw [hobj]
          exact hx.2 y hy
        have hsub_sharp : G.sharpEdges x ⊆ G.sharpEdges x' := by
          intro e he
          have heE := (mem_sharpEdges.mp he).1
          have h0 := (mem_sharpEdges.mp he).2
          rw [mem_sharpEdges]
          refine ⟨heE, ?_⟩
          rw [G.offset_add_smul, h0, hd_zero e he, mul_zero, add_zero]
        have he₁_sharp : e₁ ∈ G.sharpEdges x' := by
          rw [mem_sharpEdges]
          refine ⟨he₁E, ?_⟩
          rw [G.offset_add_smul]
          have hne : -G.edgeDual e₁ d ≠ 0 := by linarith
          have hcalc : tStar * G.edgeDual e₁ d = -G.offset x e₁ := by
            have : tStar * (-G.edgeDual e₁ d) = G.offset x e₁ := div_mul_cancel₀ _ hne
            linarith
          linarith
        have hnot_mem_W : G.edgeDual e₁ ∉ W := by
          intro hmem
          have hzero : ∀ φ ∈ W, φ d = 0 := by
            intro φ hφ
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
            · rintro _ ⟨e, he, rfl⟩
              exact hd_zero e he
            · simp
            · intro a b _ _ ha hb
              simp [ha, hb]
            · intro c a _ ha
              simp [ha]
          linarith [hzero (G.edgeDual e₁) hmem]
        set W' : Submodule ℝ (Module.Dual ℝ (V → ℝ)) :=
          Submodule.span ℝ (G.edgeDual '' (G.sharpEdges x' : Set (V × V)))
        have hW_lt : W < W' := by
          refine lt_of_le_of_ne ?_ ?_
          · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_sharp))
          · intro heq
            exact hnot_mem_W (heq ▸ Submodule.subset_span ⟨e₁, he₁_sharp, rfl⟩)
        have hrank_lt : Module.finrank ℝ W < Module.finrank ℝ W' :=
          Submodule.finrank_lt_finrank_of_lt hW_lt
        have hle' : Fintype.card V - Module.finrank ℝ W' ≤ k := by omega
        exact ih x' hx'_opt hle'
  exact hstep (Fintype.card V) x₀ hx₀ (Nat.sub_le _ _)

/-- **LP Optimal Basis Existence**: For any DPG `G`, positive offset weights `α`, and joint
strategy `σ`, there exists a feasible basis `b` of $H$ whose valuation `basisVal b hb` minimizes
`weightedObjFun α σ` over all valuations satisfying $H$. -/
theorem exists_isBasicOptimalVal (G : DiscountedPayoffGame V) {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 < α e) (σ : G.JointStrategy) :
    ∃ (b : Finset (V × V)) (hb : G.IsBasis b), G.IsOptimalVal α σ (G.basisVal b hb) := by
  classical
  obtain ⟨x₀, hx₀⟩ := G.exists_isOptimalVal hα σ
  obtain ⟨x, hx, hspan⟩ := G.exists_optimal_full_rank σ hx₀
  obtain ⟨t, ht_sub, hspan_t, hli_t⟩ :=
    exists_linearIndependent ℝ (G.edgeDual '' (G.sharpEdges x : Set (V × V)))
  rw [hspan] at hspan_t
  have ht_fin : t.Finite := ((G.sharpEdges x).finite_toSet.image G.edgeDual).subset ht_sub
  let tFin : Finset (Module.Dual ℝ (V → ℝ)) := ht_fin.toFinset
  have ht_eq : (tFin : Set (Module.Dual ℝ (V → ℝ))) = t := Set.Finite.coe_toFinset ht_fin
  have hli_tFin : LinearIndependent ℝ (fun φ : tFin ↦ (φ : Module.Dual ℝ (V → ℝ))) := by
    refine hli_t.comp (fun φ : tFin ↦ ⟨φ.1, ht_eq ▸ φ.2⟩) ?_
    intro a b hab
    exact Subtype.ext (congr_arg (fun z : t ↦ z.1) hab)
  have hcard_t : tFin.card = Fintype.card V := by
    have hbasis : Module.Basis tFin ℝ (Module.Dual ℝ (V → ℝ)) :=
      Module.Basis.mk hli_tFin (by
        have hrange : Set.range (fun φ : tFin ↦ (φ : Module.Dual ℝ (V → ℝ))) = t := by
          ext φ
          simp [tFin]
        rw [hrange, hspan_t])
    have h1 := Module.finrank_eq_card_basis hbasis
    rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_coe] at h1
    exact h1.symm
  -- Choose one sharp edge per basis functional in `tFin`.
  have hpick : ∀ φ : tFin, ∃ e ∈ G.sharpEdges x, G.edgeDual e = φ.1 := by
    intro φ
    have hmem : φ.1 ∈ G.edgeDual '' (G.sharpEdges x : Set (V × V)) := ht_sub (ht_eq ▸ φ.2)
    obtain ⟨e, he, hfe⟩ := hmem
    exact ⟨e, he, hfe⟩
  let pick : tFin → V × V := fun φ ↦ (hpick φ).choose
  have hpick_mem : ∀ φ : tFin, pick φ ∈ G.sharpEdges x := fun φ ↦ (hpick φ).choose_spec.1
  have hpick_dual : ∀ φ : tFin, G.edgeDual (pick φ) = φ.1 := fun φ ↦ (hpick φ).choose_spec.2
  have hpick_inj : Function.Injective pick := by
    intro φ₁ φ₂ h
    apply Subtype.ext
    rw [← hpick_dual φ₁, ← hpick_dual φ₂, h]
  let b : Finset (V × V) := Finset.univ.image pick
  have hb_sub_sharp : b ⊆ G.sharpEdges x := by
    intro e he
    obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp he
    exact hpick_mem φ
  have hb_sub : b ⊆ G.edges := Finset.Subset.trans hb_sub_sharp (G.sharpEdges_subset x)
  have hb_card : b.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe, hcard_t]
  have hb_inj : Function.Injective (G.basisLinearMap b) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro d hd
    have hkill_t : ∀ φ ∈ t, φ d = 0 := by
      intro φ hφ
      let φ' : tFin := ⟨φ, ht_fin.mem_toFinset.mpr hφ⟩
      have he_mem : pick φ' ∈ b := Finset.mem_image.mpr ⟨φ', Finset.mem_univ _, rfl⟩
      have h0 : G.edgeDual (pick φ') d = 0 := congr_fun (LinearMap.mem_ker.mp hd) ⟨pick φ', he_mem⟩
      rwa [hpick_dual φ'] at h0
    have hkill_all : ∀ φ : Module.Dual ℝ (V → ℝ), φ d = 0 := by
      intro φ
      have hmem : φ ∈ Submodule.span ℝ t := hspan_t.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · exact hkill_t
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro c a _ ha
        simp [ha]
    ext v
    exact hkill_all (LinearMap.proj v)
  have hb : G.IsBasis b := (G.isBasis_iff_injective b).mpr ⟨hb_sub, hb_card, hb_inj⟩
  have hx_eq : x = G.basisVal b hb :=
    G.eq_basisVal_of_offset_eq_zero hb fun e he ↦ (mem_sharpEdges.mp (hb_sub_sharp he)).2
  exact ⟨b, hb, hx_eq ▸ hx⟩

/-! ### Sharp Games, Neighbouring Bases, and Improving Games -/

/-- A DPG `G` is **sharp** (Section 5.3) if for every feasible basis `b` of $H$, there are exactly
`|V|` sharp edges at `basisVal b hb` (primal non-degeneracy). -/
def IsSharp (G : DiscountedPayoffGame V) : Prop :=
  ∀ (b : Finset (V × V)) (hb : G.IsBasis b),
    G.SatisfiesH (G.basisVal b hb) → (G.sharpEdges (G.basisVal b hb)).card = Fintype.card V

theorem isSharp_iff (G : DiscountedPayoffGame V) :
    G.IsSharp ↔ ∀ (b : Finset (V × V)) (hb : G.IsBasis b),
      G.SatisfiesH (G.basisVal b hb) → (G.sharpEdges (G.basisVal b hb)).card = Fintype.card V := by
  rfl

theorem sharpEdges_basisVal_eq_of_isSharp {G : DiscountedPayoffGame V} (hsharp : G.IsSharp)
    {b : Finset (V × V)} (hb : G.IsBasis b) (hfeas : G.SatisfiesH (G.basisVal b hb)) :
    G.sharpEdges (G.basisVal b hb) = b := by
  refine (Finset.eq_of_subset_of_card_le (G.basis_subset_sharpEdges_basisVal hb) ?_).symm
  rw [hb.2.1, hsharp b hb hfeas]

theorem offset_pos_of_notMem_basis_of_isSharp {G : DiscountedPayoffGame V} (hsharp : G.IsSharp)
    {b : Finset (V × V)} (hb : G.IsBasis b) (hfeas : G.SatisfiesH (G.basisVal b hb))
    {e : V × V} (heE : e ∈ G.edges) (heb : e ∉ b) : 0 < G.offset (G.basisVal b hb) e := by
  have hge := (satisfiesH_iff G _).mp hfeas e heE
  refine lt_of_le_of_ne hge (Ne.symm ?_)
  intro h0
  have hmem : e ∈ G.sharpEdges (G.basisVal b hb) := mem_sharpEdges.mpr ⟨heE, h0⟩
  rw [G.sharpEdges_basisVal_eq_of_isSharp hsharp hb hfeas] at hmem
  exact heb hmem

/-- Sharpness is equivalent to distinct feasible bases defining distinct valuations. -/
theorem isSharp_iff_basisVal_injOn_feasible (G : DiscountedPayoffGame V) :
    G.IsSharp ↔
      ∀ (b₁ b₂ : Finset (V × V)) (hb₁ : G.IsBasis b₁) (hb₂ : G.IsBasis b₂),
        G.SatisfiesH (G.basisVal b₁ hb₁) → G.SatisfiesH (G.basisVal b₂ hb₂) →
        G.basisVal b₁ hb₁ = G.basisVal b₂ hb₂ → b₁ = b₂ := by
  classical
  constructor
  · intro hsharp b₁ b₂ hb₁ hb₂ hfeas₁ hfeas₂ hval
    have h1 := G.sharpEdges_basisVal_eq_of_isSharp hsharp hb₁ hfeas₁
    have h2 := G.sharpEdges_basisVal_eq_of_isSharp hsharp hb₂ hfeas₂
    rw [hval] at h1
    exact h1.symm.trans h2
  · intro hinj b hb hfeas
    have hsub : b ⊆ G.sharpEdges (G.basisVal b hb) := G.basis_subset_sharpEdges_basisVal hb
    suffices hEq : G.sharpEdges (G.basisVal b hb) = b by rw [hEq, hb.2.1]
    apply Finset.Subset.antisymm _ hsub
    intro e he
    by_contra heb
    have heE : e ∈ G.edges := (mem_sharpEdges.mp he).1
    have he0 : G.offset (G.basisVal b hb) e = 0 := (mem_sharpEdges.mp he).2
    -- Since `edgeDual e ≠ 0`, `edgeDual e` is nonzero on some dual basis vector `basisDir e₀`.
    have hex : ∃ e₀ : b, G.edgeDual e (G.basisDir b hb e₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply G.edgeDual_ne_zero heE
      apply LinearMap.ext
      intro z
      rw [G.eq_sum_edgeDual_smul_basisDir hb z, map_sum]
      simp [hall]
    obtain ⟨e₀, he₀_ne⟩ := hex
    let b₂ : Finset (V × V) := insert e (b.erase e₀.1)
    have hb₂_sub : b₂ ⊆ G.edges := by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact heE
      · exact hb.1 (Finset.mem_of_mem_erase hf')
    have hb₂_card : b₂.card = Fintype.card V := by
      have hne_er : e ∉ b.erase e₀.1 := fun h ↦ heb (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hne_er, Finset.card_erase_of_mem e₀.2, hb.2.1]
      have hpos : 0 < Fintype.card V := by
        rw [← hb.2.1]
        exact Finset.card_pos.mpr ⟨e₀.1, e₀.2⟩
      omega
    have hb₂_inj : Function.Injective (G.basisLinearMap b₂) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro d hd
      have hkill : ∀ f ∈ b₂, G.edgeDual f d = 0 := fun f hf ↦
        congr_fun (LinearMap.mem_ker.mp hd) ⟨f, hf⟩
      have hd_eq : d = G.edgeDual e₀.1 d • G.basisDir b hb e₀ := by
        conv_lhs => rw [G.eq_sum_edgeDual_smul_basisDir hb d]
        rw [Finset.sum_eq_single e₀]
        · intro f _ hne
          have hf_mem : f.1 ∈ b₂ :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), f.2⟩)
          rw [hkill f.1 hf_mem, zero_smul]
        · intro hmem
          exact absurd (Finset.mem_univ e₀) hmem
      have hce : G.edgeDual e d = 0 := hkill e (Finset.mem_insert_self e _)
      rw [hd_eq, map_smul, smul_eq_mul, mul_eq_zero] at hce
      have hc0 : G.edgeDual e₀.1 d = 0 := hce.resolve_right he₀_ne
      rw [hd_eq, hc0, zero_smul]
    have hb₂ : G.IsBasis b₂ := (G.isBasis_iff_injective b₂).mpr ⟨hb₂_sub, hb₂_card, hb₂_inj⟩
    have hval_eq : G.basisVal b hb = G.basisVal b₂ hb₂ := by
      apply G.eq_basisVal_of_offset_eq_zero hb₂
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact he0
      · exact G.offset_basisVal_of_mem hb (Finset.mem_of_mem_erase hf')
    have hfeas₂ : G.SatisfiesH (G.basisVal b₂ hb₂) := hval_eq ▸ hfeas
    have hb_eq : b = b₂ := hinj b b₂ hb hb₂ hfeas hfeas₂ hval_eq
    have : e ∈ b := hb_eq ▸ Finset.mem_insert_self e _
    exact heb this

omit [Fintype V] in
/-- Two bases `b₁` and `b₂` are neighbours iff `b₂` is obtained from `b₁` by a single base
change (replacing one edge `eOut ∈ b₁` with one edge `eIn ∉ b₁`). -/
def IsNeighbourBasis (b₁ b₂ : Finset (V × V)) : Prop :=
  ∃ eOut ∈ b₁, ∃ eIn ∉ b₁, ∀ e, e ∈ b₂ ↔ e = eIn ∨ (e ∈ b₁ ∧ e ≠ eOut)

omit [Fintype V] in
theorem IsNeighbourBasis.symm {b₁ b₂ : Finset (V × V)} (h : IsNeighbourBasis b₁ b₂) :
    IsNeighbourBasis b₂ b₁ := by
  obtain ⟨eOut, heOut, eIn, heIn, hiff⟩ := h
  refine ⟨eIn, (hiff eIn).mpr (Or.inl rfl), eOut, ?_, fun e ↦ ?_⟩
  · intro hmem
    rcases (hiff eOut).mp hmem with rfl | ⟨_, hne⟩
    · exact heIn heOut
    · exact hne rfl
  · constructor
    · intro he1
      by_cases hEq : e = eOut
      · exact Or.inl hEq
      · exact Or.inr ⟨(hiff e).mpr (Or.inr ⟨he1, hEq⟩), fun h' ↦ heIn (h' ▸ he1)⟩
    · rintro (rfl | ⟨he2, hne⟩)
      · exact heOut
      · rcases (hiff e).mp he2 with rfl | ⟨he1, _⟩
        · exact absurd rfl hne
        · exact he1

/-- A valuation `val₂` is a neighbouring valuation to `val₁` if they are valuations of feasible
neighbouring bases of $H$ (Section 5.3). -/
def IsNeighbourVal (G : DiscountedPayoffGame V) (val₁ val₂ : V → ℝ) : Prop :=
  ∃ (b₁ b₂ : Finset (V × V)) (hb₁ : G.IsBasis b₁) (hb₂ : G.IsBasis b₂),
    G.SatisfiesH (G.basisVal b₁ hb₁) ∧ G.SatisfiesH (G.basisVal b₂ hb₂) ∧
    IsNeighbourBasis b₁ b₂ ∧ val₁ = G.basisVal b₁ hb₁ ∧ val₂ = G.basisVal b₂ hb₂

theorem isNeighbourVal_of_basis {G : DiscountedPayoffGame V}
    {b₁ b₂ : Finset (V × V)} (hb₁ : G.IsBasis b₁) (hb₂ : G.IsBasis b₂)
    (hfeas₁ : G.SatisfiesH (G.basisVal b₁ hb₁)) (hfeas₂ : G.SatisfiesH (G.basisVal b₂ hb₂))
    (hnb : IsNeighbourBasis b₁ b₂) :
    G.IsNeighbourVal (G.basisVal b₁ hb₁) (G.basisVal b₂ hb₂) :=
  ⟨b₁, b₂, hb₁, hb₂, hfeas₁, hfeas₂, hnb, rfl, rfl⟩

/-- A DPG `G` is **improving** for offset weights `α` (Section 5.3 & 5.4) if it is sharp and for
every strategy `σ` and feasible basis `b` whose valuation is not optimal for $f'_\sigma$ under
$H$, there is a single base change to a neighbouring feasible basis `b'` with strictly smaller
objective value $f'_\sigma(\mathrm{val}(b')) < f'_\sigma(\mathrm{val}(b))$. -/
def IsImproving (G : DiscountedPayoffGame V) (α : V × V → ℝ) : Prop :=
  G.IsSharp ∧
    ∀ (σ : G.JointStrategy) (b : Finset (V × V)) (hb : G.IsBasis b),
      G.SatisfiesH (G.basisVal b hb) →
      ¬ G.IsOptimalVal α σ (G.basisVal b hb) →
      ∃ (b' : Finset (V × V)) (hb' : G.IsBasis b'),
        G.SatisfiesH (G.basisVal b' hb') ∧
        IsNeighbourBasis b b' ∧
        G.weightedObjFun α σ (G.basisVal b' hb') < G.weightedObjFun α σ (G.basisVal b hb)

theorem IsImproving.isSharp {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (h : G.IsImproving α) : G.IsSharp := h.1

theorem IsImproving.exists_neighbour_lt {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (h : G.IsImproving α) (σ : G.JointStrategy) {b : Finset (V × V)} (hb : G.IsBasis b)
    (hfeas : G.SatisfiesH (G.basisVal b hb))
    (hnotopt : ¬ G.IsOptimalVal α σ (G.basisVal b hb)) :
    ∃ (b' : Finset (V × V)) (hb' : G.IsBasis b'),
      G.SatisfiesH (G.basisVal b' hb') ∧
      IsNeighbourBasis b b' ∧
      G.weightedObjFun α σ (G.basisVal b' hb') < G.weightedObjFun α σ (G.basisVal b hb) :=
  h.2 σ b hb hfeas hnotopt

/-- Every sharp DPG is improving for any positive offset weights `α`: at any non-optimal feasible
basis `b`, some dual basis direction has strictly negative reduced cost, and sharpness guarantees
a strictly positive step length to a neighbouring feasible basis. -/
theorem isImproving_of_isSharp {G : DiscountedPayoffGame V} (hsharp : G.IsSharp)
    {α : V × V → ℝ} (hα : ∀ e ∈ G.edges, 0 < α e) : G.IsImproving α := by
  classical
  refine ⟨hsharp, fun σ b hb hfeas hnotopt ↦ ?_⟩
  set x : V → ℝ := G.basisVal b hb
  -- Obtain a strictly better feasible valuation `y`.
  have hex_better : ∃ y : V → ℝ, G.SatisfiesH y ∧
      G.weightedObjFun α σ y < G.weightedObjFun α σ x := by
    by_contra hall
    push Not at hall
    exact hnotopt ⟨hfeas, hall⟩
  obtain ⟨y, hyH, hy_lt⟩ := hex_better
  -- Express `y - x` in the dual basis `{basisDir b hb e | e ∈ b}` to find a descent direction.
  have hLyx : G.weightedObjLinear α σ (y - x) < 0 := by
    rw [weightedObjFun_eq_linear_sub, weightedObjFun_eq_linear_sub] at hy_lt
    rw [map_sub]
    linarith
  have hdecomp : y - x = ∑ e : b, G.edgeDual e.1 (y - x) • G.basisDir b hb e :=
    G.eq_sum_edgeDual_smul_basisDir hb (y - x)
  have hsum_neg : ∑ e : b, G.edgeDual e.1 (y - x) * G.weightedObjLinear α σ (G.basisDir b hb e) <
      0 := by
    have hL : G.weightedObjLinear α σ (y - x) =
        ∑ e : b, G.edgeDual e.1 (y - x) * G.weightedObjLinear α σ (G.basisDir b hb e) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      simp [map_smul, smul_eq_mul]
    linarith
  have hex_dir : ∃ e₀ : b, G.weightedObjLinear α σ (G.basisDir b hb e₀) < 0 := by
    by_contra hall
    push Not at hall
    have hnonneg : 0 ≤
        ∑ e : b, G.edgeDual e.1 (y - x) * G.weightedObjLinear α σ (G.basisDir b hb e) := by
      refine Finset.sum_nonneg fun e _ ↦ mul_nonneg ?_ (hall e)
      rw [map_sub]
      have hxe : G.edgeDual e.1 x = G.edgeRhs e.1 := by
        have h0 := G.offset_basisVal_of_mem hb e.2
        rw [offset_eq_edgeDual_sub] at h0
        linarith
      have hye : 0 ≤ G.offset y e.1 := (satisfiesH_iff G y).mp hyH e.1 (hb.1 e.2)
      rw [offset_eq_edgeDual_sub] at hye
      linarith
    linarith
  obtain ⟨e₀, he₀_neg⟩ := hex_dir
  set d : V → ℝ := G.basisDir b hb e₀
  -- Since `f'_σ ≥ 0` on `H` and `L d < 0`, some edge in `E \ b` must block the ray `x + t • d`.
  have hfeas' : ∀ e ∈ G.edges, 0 ≤ G.offset x e := (satisfiesH_iff G x).mp hfeas
  let S := (G.edges \ b).filter fun e ↦ G.edgeDual e d < 0
  have hS_nonempty : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hray_H : ∀ t : ℝ, 0 ≤ t → G.SatisfiesH (x + t • d) := by
      intro t ht
      rw [satisfiesH_iff]
      intro e he
      rw [G.offset_add_smul]
      by_cases heb : e ∈ b
      · rw [G.offset_basisVal_of_mem hb heb, zero_add]
        by_cases heq : (⟨e, heb⟩ : b) = e₀
        · have h1 : G.edgeDual e d = 1 := by
            have heval : e = e₀.1 := congr_arg Subtype.val heq
            rw [heval]
            exact G.edgeDual_basisDir_self hb e₀
          rw [h1, mul_one]
          exact ht
        · have h0 : G.edgeDual e d = 0 := G.edgeDual_basisDir_ne hb heq
          rw [h0, mul_zero]
      · have hge0 : 0 ≤ G.edgeDual e d := by
          by_contra hlt
          push Not at hlt
          have hmem : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, heb⟩, hlt⟩
          rw [hS_empty] at hmem
          exact Finset.notMem_empty e hmem
        have h1 := hfeas' e he
        nlinarith
    let t₀ : ℝ := (G.weightedObjFun α σ x + 1) / (-G.weightedObjLinear α σ d)
    have hobj_x_nonneg : 0 ≤ G.weightedObjFun α σ x :=
      G.weightedObjFun_nonneg (fun e he ↦ le_of_lt (hα e he)) σ hfeas
    have ht₀_nonneg : 0 ≤ t₀ := div_nonneg (by linarith) (by linarith)
    have hH0 := hray_H t₀ ht₀_nonneg
    have hobj_nonneg : 0 ≤ G.weightedObjFun α σ (x + t₀ • d) :=
      G.weightedObjFun_nonneg (fun e he ↦ le_of_lt (hα e he)) σ hH0
    rw [G.weightedObjFun_add_smul] at hobj_nonneg
    have hne : -G.weightedObjLinear α σ d ≠ 0 := by linarith
    have hcalc : t₀ * (-G.weightedObjLinear α σ d) = G.weightedObjFun α σ x + 1 :=
      div_mul_cancel₀ _ hne
    linarith
  -- Minimum ratio test determines the entering edge `e₁ ∈ E \ b` with positive step `tStar`.
  obtain ⟨e₁, he₁S, he₁_min⟩ :=
    Finset.exists_min_image S (fun e ↦ G.offset x e / (-G.edgeDual e d)) hS_nonempty
  have he₁E : e₁ ∈ G.edges := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₁S).1).1
  have he₁_not_b : e₁ ∉ b := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₁S).1).2
  have he₁_neg : G.edgeDual e₁ d < 0 := (Finset.mem_filter.mp he₁S).2
  have he₁_off_pos : 0 < G.offset x e₁ :=
    G.offset_pos_of_notMem_basis_of_isSharp hsharp hb hfeas he₁E he₁_not_b
  let tStar : ℝ := G.offset x e₁ / (-G.edgeDual e₁ d)
  have htStar_pos : 0 < tStar := div_pos he₁_off_pos (by linarith)
  set x' : V → ℝ := x + tStar • d
  -- Build the neighbouring basis `b' = insert e₁ (b.erase e₀.1)`.
  let b' : Finset (V × V) := insert e₁ (b.erase e₀.1)
  have hb'_sub : b' ⊆ G.edges := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact he₁E
    · exact hb.1 (Finset.mem_of_mem_erase hf')
  have hb'_card : b'.card = Fintype.card V := by
    have hne_er : e₁ ∉ b.erase e₀.1 := fun h ↦ he₁_not_b (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hne_er, Finset.card_erase_of_mem e₀.2, hb.2.1]
    have hpos : 0 < Fintype.card V := by
      rw [← hb.2.1]
      exact Finset.card_pos.mpr ⟨e₀.1, e₀.2⟩
    omega
  have hb'_inj : Function.Injective (G.basisLinearMap b') := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hkill : ∀ f ∈ b', G.edgeDual f w = 0 := fun f hf ↦
      congr_fun (LinearMap.mem_ker.mp hw) ⟨f, hf⟩
    have hw_eq : w = G.edgeDual e₀.1 w • d := by
      conv_lhs => rw [G.eq_sum_edgeDual_smul_basisDir hb w]
      rw [Finset.sum_eq_single e₀]
      · intro f _ hne
        have hf_mem : f.1 ∈ b' :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), f.2⟩)
        rw [hkill f.1 hf_mem, zero_smul]
      · intro hmem
        exact absurd (Finset.mem_univ e₀) hmem
    have hce : G.edgeDual e₁ w = 0 := hkill e₁ (Finset.mem_insert_self e₁ _)
    rw [hw_eq, map_smul, smul_eq_mul, mul_eq_zero] at hce
    have hc0 : G.edgeDual e₀.1 w = 0 := hce.resolve_right (ne_of_lt he₁_neg)
    rw [hw_eq, hc0, zero_smul]
  have hb' : G.IsBasis b' := (G.isBasis_iff_injective b').mpr ⟨hb'_sub, hb'_card, hb'_inj⟩
  have hx'_eq : x' = G.basisVal b' hb' := by
    apply G.eq_basisVal_of_offset_eq_zero hb'
    intro f hf
    rcases Finset.mem_insert.mp hf with hf_eq | hf'
    · rw [hf_eq, G.offset_add_smul]
      have hne : -G.edgeDual e₁ d ≠ 0 := by linarith
      have hcalc : tStar * (-G.edgeDual e₁ d) = G.offset x e₁ := div_mul_cancel₀ _ hne
      linarith
    · have hne : f ≠ e₀.1 := (Finset.mem_erase.mp hf').1
      have hfb : f ∈ b := Finset.mem_of_mem_erase hf'
      have h0 : G.edgeDual f d = 0 :=
        G.edgeDual_basisDir_ne hb (e' := ⟨f, hfb⟩) (fun h ↦ hne (congr_arg Subtype.val h))
      rw [G.offset_add_smul, G.offset_basisVal_of_mem hb hfb, h0, mul_zero, add_zero]
  have hx'_H : G.SatisfiesH x' := by
    rw [satisfiesH_iff]
    intro e he
    rw [G.offset_add_smul]
    by_cases heb : e ∈ b
    · rw [G.offset_basisVal_of_mem hb heb, zero_add]
      by_cases heq : (⟨e, heb⟩ : b) = e₀
      · have h1 : G.edgeDual e d = 1 := by
          have heval : e = e₀.1 := congr_arg Subtype.val heq
          rw [heval]
          exact G.edgeDual_basisDir_self hb e₀
        rw [h1, mul_one]
        exact le_of_lt htStar_pos
      · have h0 : G.edgeDual e d = 0 := G.edgeDual_basisDir_ne hb heq
        rw [h0, mul_zero]
    · by_cases hneg : G.edgeDual e d < 0
      · have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, heb⟩, hneg⟩
        have hle_ratio : tStar ≤ G.offset x e / (-G.edgeDual e d) := he₁_min e heS
        have hmul : tStar * (-G.edgeDual e d) ≤ G.offset x e :=
          (le_div_iff₀ (by linarith)).mp hle_ratio
        linarith
      · have hge0 : 0 ≤ G.edgeDual e d := not_lt.mp hneg
        have h1 := hfeas' e he
        nlinarith
  have hnb : IsNeighbourBasis b b' :=
    ⟨e₀.1, e₀.2, e₁, he₁_not_b, fun e ↦ by
      simp [b', Finset.mem_insert, Finset.mem_erase, and_comm]⟩
  have hlt : G.weightedObjFun α σ (G.basisVal b' hb') < G.weightedObjFun α σ x := by
    rw [← hx'_eq, G.weightedObjFun_add_smul]
    nlinarith
  exact ⟨b', hb', hx'_eq ▸ hx'_H, hnb, hlt⟩

end DiscountedPayoffGame

end Papers.arxiv_2310_01008
