module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.Network
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Differential Flows, Anti-Arborescences, and Extremality Perturbations

Formalization of the generalized differential flow and anti-arborescence foundations from
Section 4.1 of Brandenberg and Stursberg, *Extremal solutions for Network Flow with Differential
Constraints -- A Generalization of Spanning Trees* (`arXiv:2308.07396v1`).

## Main declarations

- `Papers.arxiv_2308_07396.rem_f_extremal_g_zero`,
  `Papers.arxiv_2308_07396.incidenceMatrix_mulVec_eq_zero_of_tight_vertex`,
  `Papers.arxiv_2308_07396.neg_incidenceMatrix_mulVec_eq_zero_of_tight_vertex`,
  `Papers.arxiv_2308_07396.perturbation_apply_eq_zero_of_tight_edge`: extreme-point perturbation
  characterization for `Q_f(G)` and vanishing of symmetric perturbations on binding vertex and edge
  constraints.
- `Papers.arxiv_2308_07396.genDiffFlowOf`, `Papers.arxiv_2308_07396.IsGenDiffFlow`,
  `Papers.arxiv_2308_07396.IsFeasibleGenDiffFlow`: generalized differential flows on `V × V`
  induced by a potential `φ` with respect to an asymmetric nonnegative elasticity vector `b`, and
  their row-sum feasibility condition.
- `Papers.arxiv_2308_07396.dirUnderlyingSimpleGraph`, `Papers.arxiv_2308_07396.IsDirectedTree`,
  `Papers.arxiv_2308_07396.IsAntiArborescence`,
  `Papers.arxiv_2308_07396.IsAntiArborescence.existsUnique_sink`: directed trees,
  anti-arborescences (`|δ^{out}(v)| ≤ 1` everywhere), edge-count characterizations, and existence
  and uniqueness of the sink vertex.
- `Papers.arxiv_2308_07396.lem_gendiffflow_trivsol`,
  `Papers.arxiv_2308_07396.IsFeasibleGenDiffFlow.eq_zero_of_exists_antiArborescence`: uniqueness
  of constant potentials and zero flow whenever the positive-elasticity arcs contain a spanning
  anti-arborescence.
- `Papers.arxiv_2308_07396.exGenB`, `Papers.arxiv_2308_07396.exAntiArb`,
  `Papers.arxiv_2308_07396.exOutStarB`: concrete non-degenerate `Fin 3` benchmark witnesses and
  anti-arborescence sharpness counterexample.

## Source correspondence

Section 4.1 (`sec:sufficient`) of `Paper-Flows.tex`:
- `rem:f_extremal_g_zero`: `rem_f_extremal_g_zero`,
  `incidenceMatrix_mulVec_eq_zero_of_tight_vertex`,
  `neg_incidenceMatrix_mulVec_eq_zero_of_tight_vertex`,
  `perturbation_apply_eq_zero_of_tight_edge`.
- Definition of generalized differential flow (`eq:gen_diff_flow`): `genDiffFlowOf`,
  `IsGenDiffFlow`, `IsFeasibleGenDiffFlow`.
- Definition of directed tree and anti-arborescence: `dirUnderlyingSimpleGraph`, `IsDirectedTree`,
  `IsAntiArborescence`, `IsAntiArborescence.existsUnique_sink`.
- `lem:gendiffflow_trivsol`: `lem_gendiffflow_trivsol`,
  `IsFeasibleGenDiffFlow.eq_zero_of_exists_antiArborescence`, and `Fin 3` witness lemmas.

## Formalization notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2308_07396

/-! ### 1. Extreme-Point Perturbation Characterization and Tight Constraints -/

section ExtremalPerturbations

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A feasible differential flow `f ∈ Q_f(G)` fails to be an extreme point of `Q_f(G)` if and
only if there exists a nonzero differential flow `g` in `G` such that both `f + g` and `f - g`
remain in `Q_f(G)`. -/
theorem rem_f_extremal_g_zero (G : Network V E) {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) :
    f ∉ Set.extremePoints ℝ G.diffFlowPolytope ↔
      ∃ g : E → ℝ, g ≠ 0 ∧ G.IsDiffFlow g ∧
        f + g ∈ G.diffFlowPolytope ∧ f - g ∈ G.diffFlowPolytope := by
  constructor
  · intro hnot
    rw [mem_extremePoints_iff_left] at hnot
    push Not at hnot
    obtain ⟨f₁, hf₁, f₂, hf₂, ⟨a, b, ha, hb, hab, hcomb⟩, hne⟩ := hnot hf
    have h12 : f₁ ≠ f₂ := by
      rintro rfl
      rw [← add_smul, hab, one_smul] at hcomb
      exact hne hcomb
    set ε : ℝ := min a b
    have hε : 0 < ε := lt_min ha hb
    set g : E → ℝ := ε • (f₁ - f₂)
    have hg0 : g ≠ 0 := by
      intro hg
      have hsub : f₁ - f₂ = 0 := (smul_eq_zero.mp hg).resolve_left hε.ne'
      exact h12 (sub_eq_zero.mp hsub)
    have hg_diff : G.IsDiffFlow g := by
      rcases (Network.mem_diffFlowPolytope_iff G f₁).mp hf₁ with ⟨⟨φ₁, hφ₁⟩, _⟩
      rcases (Network.mem_diffFlowPolytope_iff G f₂).mp hf₂ with ⟨⟨φ₂, hφ₂⟩, _⟩
      rw [Network.isDiffFlow_iff_exists_elasticity_mulVec]
      exact ⟨ε • (φ₁ - φ₂), by rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hφ₁, hφ₂]⟩
    have hf_sub₁ : f₁ - f = b • (f₁ - f₂) := by
      calc f₁ - f = (a + b) • f₁ - (a • f₁ + b • f₂) := by rw [hab, one_smul, hcomb]
        _ = b • (f₁ - f₂) := by ext e; simp; ring
    have hf_sub₂ : f₂ - f = -(a • (f₁ - f₂)) := by
      calc f₂ - f = (a + b) • f₂ - (a • f₁ + b • f₂) := by rw [hab, one_smul, hcomb]
        _ = -(a • (f₁ - f₂)) := by ext e; simp; ring
    have hplus : f + g ∈ G.diffFlowPolytope := by
      have hrepr : f + g = (1 - ε / b) • f + (ε / b) • f₁ := by
        ext e
        have hb0 : b ≠ 0 := hb.ne'
        have he := congrFun hf_sub₁ e
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
        simp only [g, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        calc f e + ε * (f₁ e - f₂ e)
            = (1 - ε / b) * f e + (ε / b) * (f e + b * (f₁ e - f₂ e)) := by
                field_simp [hb0]; ring
          _ = (1 - ε / b) * f e + (ε / b) * f₁ e := by rw [← he]; ring
      rw [hrepr]
      have h1 : 0 ≤ 1 - ε / b := sub_nonneg.mpr ((div_le_one hb).mpr (min_le_right a b))
      exact G.convex_diffFlowPolytope hf hf₁ h1 (div_nonneg hε.le hb.le) (by ring)
    have hminus : f - g ∈ G.diffFlowPolytope := by
      have hrepr : f - g = (1 - ε / a) • f + (ε / a) • f₂ := by
        ext e
        have ha0 : a ≠ 0 := ha.ne'
        have he := congrFun hf_sub₂ e
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at he
        simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        calc f e - ε * (f₁ e - f₂ e)
            = (1 - ε / a) * f e + (ε / a) * (f e - a * (f₁ e - f₂ e)) := by
                field_simp [ha0]; ring
          _ = (1 - ε / a) * f e + (ε / a) * f₂ e := by
                have h2 : f e - a * (f₁ e - f₂ e) = f₂ e := by linarith
                rw [h2]
      rw [hrepr]
      have h1 : 0 ≤ 1 - ε / a := sub_nonneg.mpr ((div_le_one ha).mpr (min_le_left a b))
      exact G.convex_diffFlowPolytope hf hf₂ h1 (div_nonneg hε.le ha.le) (by ring)
    exact ⟨g, hg0, hg_diff, hplus, hminus⟩
  · rintro ⟨g, hg0, _, hplus, hminus⟩ hfext
    have hopen : f ∈ openSegment ℝ (f + g) (f - g) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext e; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring⟩
    have heq := hfext.2 hplus hminus hopen
    exact hg0 (funext fun e ↦ by
      have he := congrFun heq e
      simp only [Pi.add_apply, Pi.zero_apply] at he ⊢
      linarith)

private lemma eq_zero_of_tight_interval_bounds {l : WithBot ℝ} {u : WithTop ℝ} {x y : ℝ}
    (hplus_lo : (l : EReal) ≤ ((x + y : ℝ) : EReal))
    (hplus_hi : ((x + y : ℝ) : EReal) ≤ (u : EReal))
    (hminus_lo : (l : EReal) ≤ ((x - y : ℝ) : EReal))
    (hminus_hi : ((x - y : ℝ) : EReal) ≤ (u : EReal))
    (htight : (x : EReal) = (l : EReal) ∨ (x : EReal) = (u : EReal)) : y = 0 := by
  rcases htight with hlo | hhi
  · cases l with
    | bot => simp at hlo
    | coe l₀ =>
      simp only [withBotToEReal_coe, EReal.coe_eq_coe_iff] at hlo
      simp only [withBotToEReal_coe, EReal.coe_le_coe_iff] at hplus_lo hminus_lo
      linarith
  · cases u with
    | top => simp at hhi
    | coe u₀ =>
      simp only [withTopToEReal_coe, EReal.coe_eq_coe_iff] at hhi
      simp only [withTopToEReal_coe, EReal.coe_le_coe_iff] at hplus_hi hminus_hi
      linarith

/-- If `f + g` and `f - g` both belong to `Q_f(G)`, then `(A *ᵥ g) v = 0` at every vertex `v`
where the flow-balance constraint of `f` is tight (`p⁻ v` or `p⁺ v`). -/
theorem incidenceMatrix_mulVec_eq_zero_of_tight_vertex (G : Network V E) {f g : E → ℝ}
    (hplus : f + g ∈ G.diffFlowPolytope) (hminus : f - g ∈ G.diffFlowPolytope) {v : V}
    (htight :
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pLower v : EReal) ∨
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pUpper v : EReal)) :
    (G.incidenceMatrix *ᵥ g) v = 0 := by
  rw [Network.mem_diffFlowPolytope_iff] at hplus hminus
  have hp : -(G.incidenceMatrix *ᵥ (f + g)) v =
      -(G.incidenceMatrix *ᵥ f) v + -(G.incidenceMatrix *ᵥ g) v := by
    rw [Matrix.mulVec_add, Pi.add_apply]; ring
  have hm : -(G.incidenceMatrix *ᵥ (f - g)) v =
      -(G.incidenceMatrix *ᵥ f) v - -(G.incidenceMatrix *ᵥ g) v := by
    rw [Matrix.mulVec_sub, Pi.sub_apply]; ring
  have hneg := eq_zero_of_tight_interval_bounds
    (hp ▸ (hplus.2.1 v).1) (hp ▸ (hplus.2.1 v).2)
    (hm ▸ (hminus.2.1 v).1) (hm ▸ (hminus.2.1 v).2) htight
  linarith

/-- Negated form of `incidenceMatrix_mulVec_eq_zero_of_tight_vertex`: `-(A *ᵥ g) v = 0` at every
vertex `v` where the flow-balance constraint of `f` is tight. -/
theorem neg_incidenceMatrix_mulVec_eq_zero_of_tight_vertex (G : Network V E) {f g : E → ℝ}
    (hplus : f + g ∈ G.diffFlowPolytope) (hminus : f - g ∈ G.diffFlowPolytope) {v : V}
    (htight :
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pLower v : EReal) ∨
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pUpper v : EReal)) :
    -(G.incidenceMatrix *ᵥ g) v = 0 := by
  rw [incidenceMatrix_mulVec_eq_zero_of_tight_vertex G hplus hminus htight, neg_zero]

/-- Net outgoing-minus-incoming flow form of
`neg_incidenceMatrix_mulVec_eq_zero_of_tight_vertex`. -/
theorem sum_deltaOut_sub_deltaIn_eq_zero_of_tight_vertex (G : Network V E) {f g : E → ℝ}
    (hplus : f + g ∈ G.diffFlowPolytope) (hminus : f - g ∈ G.diffFlowPolytope) {v : V}
    (htight :
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pLower v : EReal) ∨
      ((-(G.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.pUpper v : EReal)) :
    ∑ e ∈ G.deltaOut v, g e - ∑ e ∈ G.deltaIn v, g e = 0 := by
  have hneg := neg_incidenceMatrix_mulVec_eq_zero_of_tight_vertex G hplus hminus htight
  rwa [← Pi.neg_apply, G.neg_incidenceMatrix_mulVec_apply] at hneg

/-- If `f + g` and `f - g` both belong to `Q_f(G)`, then `g e = 0` on every edge `e` where the
capacity constraint of `f` is tight (`f⁻ e` or `f⁺ e`). -/
theorem perturbation_apply_eq_zero_of_tight_edge (G : Network V E) {f g : E → ℝ}
    (hplus : f + g ∈ G.diffFlowPolytope) (hminus : f - g ∈ G.diffFlowPolytope) {e : E}
    (htight : (f e : EReal) = (G.fLower e : EReal) ∨ (f e : EReal) = (G.fUpper e : EReal)) :
    g e = 0 := by
  rw [Network.mem_diffFlowPolytope_iff] at hplus hminus
  exact eq_zero_of_tight_interval_bounds
    (hplus.2.2 e).1 (hplus.2.2 e).2 (hminus.2.2 e).1 (hminus.2.2 e).2 htight

/-- If a potential `φ` induces zero differential flow on an edge `e`, then `φ (dst e) = φ (src e)`
because `G.b e > 0`. -/
theorem potential_eq_of_elasticityMatrix_transpose_mulVec_apply_eq_zero (G : Network V E)
    {φ : V → ℝ} {e : E} (he : (G.elasticityMatrixᵀ *ᵥ φ) e = 0) :
    φ (G.dst e) = φ (G.src e) := by
  rw [Network.elasticityMatrix_transpose_mulVec_apply] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (G.hb e).ne')

end ExtremalPerturbations

/-! ### 2. Generalized Differential Flows on `V × V` -/

section GeneralizedDiffFlows

/-- The generalized differential flow `f_{vw} = b_{vw} * (φ_w - φ_v)` induced by potential `φ`
with respect to a pairwise elasticity function `b : V → V → ℝ`. -/
def genDiffFlowOf {V : Type*} (b : V → V → ℝ) (φ : V → ℝ) : V → V → ℝ :=
  fun v w ↦ b v w * (φ w - φ v)

theorem genDiffFlowOf_def {V : Type*} (b : V → V → ℝ) (φ : V → ℝ) :
    genDiffFlowOf b φ = fun v w ↦ b v w * (φ w - φ v) := rfl

@[simp, grind =]
theorem genDiffFlowOf_apply {V : Type*} (b : V → V → ℝ) (φ : V → ℝ) (v w : V) :
    genDiffFlowOf b φ v w = b v w * (φ w - φ v) := rfl

theorem genDiffFlowOf_self {V : Type*} (b : V → V → ℝ) (φ : V → ℝ) (v : V) :
    genDiffFlowOf b φ v v = 0 := by
  simp

@[simp]
theorem genDiffFlowOf_zero {V : Type*} (b : V → V → ℝ) :
    genDiffFlowOf b 0 = 0 := by
  ext v w
  simp

theorem genDiffFlowOf_const {V : Type*} (b : V → V → ℝ) (c : ℝ) :
    genDiffFlowOf b (fun _ ↦ c) = 0 := by
  ext v w
  simp

theorem genDiffFlowOf_neg {V : Type*} (b : V → V → ℝ) (φ : V → ℝ) :
    genDiffFlowOf b (-φ) = -genDiffFlowOf b φ := by
  ext v w
  simp only [genDiffFlowOf_apply, Pi.neg_apply]
  ring

/-- A function `f : V → V → ℝ` is a generalized differential flow with respect to `b` if there
exists a potential `φ : V → ℝ` satisfying `f v w = b v w * (φ w - φ v)` for all `v, w`. -/
def IsGenDiffFlow {V : Type*} (b : V → V → ℝ) (f : V → V → ℝ) : Prop :=
  ∃ φ : V → ℝ, ∀ v w, f v w = b v w * (φ w - φ v)

theorem isGenDiffFlow_def {V : Type*} (b : V → V → ℝ) (f : V → V → ℝ) :
    IsGenDiffFlow b f ↔ ∃ φ : V → ℝ, ∀ v w, f v w = b v w * (φ w - φ v) := Iff.rfl

@[simp, grind =]
theorem isGenDiffFlow_iff {V : Type*} (b : V → V → ℝ) (f : V → V → ℝ) :
    IsGenDiffFlow b f ↔ ∃ φ : V → ℝ, ∀ v w, f v w = b v w * (φ w - φ v) := Iff.rfl

theorem isGenDiffFlow_iff_exists_genDiffFlowOf {V : Type*} (b : V → V → ℝ) (f : V → V → ℝ) :
    IsGenDiffFlow b f ↔ ∃ φ : V → ℝ, f = genDiffFlowOf b φ := by
  simp only [isGenDiffFlow_iff, funext_iff, genDiffFlowOf_apply]

theorem isGenDiffFlow_genDiffFlowOf {V : Type*} (b : V → V → ℝ) (φ : V → ℝ) :
    IsGenDiffFlow b (genDiffFlowOf b φ) :=
  ⟨φ, fun _ _ ↦ rfl⟩

theorem isGenDiffFlow_zero {V : Type*} (b : V → V → ℝ) : IsGenDiffFlow b 0 :=
  ⟨0, fun _ _ ↦ by simp⟩

/-- A generalized differential flow `f : V → V → ℝ` is feasible with respect to `b` if it is a
generalized differential flow and satisfies `∑ w, f v w = 0` for every vertex `v`. -/
def IsFeasibleGenDiffFlow {V : Type*} [Fintype V] (b : V → V → ℝ) (f : V → V → ℝ) : Prop :=
  IsGenDiffFlow b f ∧ ∀ v : V, ∑ w : V, f v w = 0

theorem isFeasibleGenDiffFlow_def {V : Type*} [Fintype V] (b : V → V → ℝ) (f : V → V → ℝ) :
    IsFeasibleGenDiffFlow b f ↔ IsGenDiffFlow b f ∧ ∀ v : V, ∑ w : V, f v w = 0 := Iff.rfl

@[simp, grind =]
theorem isFeasibleGenDiffFlow_iff {V : Type*} [Fintype V] (b : V → V → ℝ) (f : V → V → ℝ) :
    IsFeasibleGenDiffFlow b f ↔ IsGenDiffFlow b f ∧ ∀ v : V, ∑ w : V, f v w = 0 := Iff.rfl

theorem isFeasibleGenDiffFlow_genDiffFlowOf_iff {V : Type*} [Fintype V]
    (b : V → V → ℝ) (φ : V → ℝ) :
    IsFeasibleGenDiffFlow b (genDiffFlowOf b φ) ↔
      ∀ v : V, ∑ w : V, b v w * (φ w - φ v) = 0 := by
  constructor
  · intro h
    simpa [genDiffFlowOf_apply] using h.2
  · intro h
    exact ⟨isGenDiffFlow_genDiffFlowOf b φ, fun v ↦ by simpa [genDiffFlowOf_apply] using h v⟩

theorem isFeasibleGenDiffFlow_const {V : Type*} [Fintype V] (b : V → V → ℝ) (c : ℝ) :
    IsFeasibleGenDiffFlow b (genDiffFlowOf b (fun _ ↦ c)) :=
  (isFeasibleGenDiffFlow_genDiffFlowOf_iff b (fun _ ↦ c)).mpr fun v ↦ by simp

theorem isFeasibleGenDiffFlow_zero {V : Type*} [Fintype V] (b : V → V → ℝ) :
    IsFeasibleGenDiffFlow b 0 :=
  ⟨isGenDiffFlow_zero b, fun _ ↦ by simp⟩

theorem sum_genDiffFlowOf_erase_self {V : Type*} [Fintype V] [DecidableEq V]
    (b : V → V → ℝ) (φ : V → ℝ) (v : V) :
    ∑ w ∈ Finset.univ.erase v, b v w * (φ w - φ v) = ∑ w : V, b v w * (φ w - φ v) := by
  rw [← Finset.add_sum_erase Finset.univ (fun w ↦ b v w * (φ w - φ v)) (Finset.mem_univ v)]
  simp

end GeneralizedDiffFlows

/-! ### 3. Directed Trees, Anti-Arborescences, and Unique Sink -/

section DirectedTreesAndAntiArborescences

/-- Underlying undirected simple graph of a directed edge set `E' : Set (V × V)`: distinct
vertices `u ≠ v` are adjacent iff `(u, v) ∈ E'` or `(v, u) ∈ E'`. -/
def dirUnderlyingSimpleGraph {V : Type*} (E' : Set (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ E' ∨ (v, u) ∈ E')
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem dirUnderlyingSimpleGraph_def {V : Type*} (E' : Set (V × V)) :
    dirUnderlyingSimpleGraph E' =
      { Adj := fun u v ↦ u ≠ v ∧ ((u, v) ∈ E' ∨ (v, u) ∈ E')
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem dirUnderlyingSimpleGraph_adj {V : Type*} (E' : Set (V × V)) (u v : V) :
    (dirUnderlyingSimpleGraph E').Adj u v ↔ u ≠ v ∧ ((u, v) ∈ E' ∨ (v, u) ∈ E') := Iff.rfl

theorem dirUnderlyingSimpleGraph_adj_of_mem {V : Type*} {E' : Set (V × V)} {u v : V}
    (hne : u ≠ v) (hmem : (u, v) ∈ E') : (dirUnderlyingSimpleGraph E').Adj u v :=
  ⟨hne, Or.inl hmem⟩

theorem dirUnderlyingSimpleGraph_mono {V : Type*} {E₁ E₂ : Set (V × V)} (h : E₁ ⊆ E₂) :
    dirUnderlyingSimpleGraph E₁ ≤ dirUnderlyingSimpleGraph E₂ :=
  fun _ _ ⟨hne, huv⟩ ↦ ⟨hne, huv.imp (fun hx ↦ h hx) (fun hx ↦ h hx)⟩

/-- A directed graph `(V, E')` is a directed tree if it has no self-loops, no antiparallel pairs
of opposite arcs (undirected 2-cycles), and its underlying undirected simple graph is a tree. -/
def IsDirectedTree {V : Type*} (E' : Set (V × V)) : Prop :=
  (∀ v : V, (v, v) ∉ E') ∧
  (∀ u v : V, (u, v) ∈ E' → (v, u) ∉ E') ∧
  (dirUnderlyingSimpleGraph E').IsTree

theorem isDirectedTree_def {V : Type*} (E' : Set (V × V)) :
    IsDirectedTree E' ↔
      (∀ v : V, (v, v) ∉ E') ∧
      (∀ u v : V, (u, v) ∈ E' → (v, u) ∉ E') ∧
      (dirUnderlyingSimpleGraph E').IsTree := Iff.rfl

@[simp, grind =]
theorem isDirectedTree_iff {V : Type*} (E' : Set (V × V)) :
    IsDirectedTree E' ↔
      (∀ v : V, (v, v) ∉ E') ∧
      (∀ u v : V, (u, v) ∈ E' → (v, u) ∉ E') ∧
      (dirUnderlyingSimpleGraph E').IsTree := Iff.rfl

theorem IsDirectedTree.noLoop {V : Type*} {E' : Set (V × V)} (h : IsDirectedTree E') (v : V) :
    (v, v) ∉ E' := h.1 v

theorem IsDirectedTree.antiSymm {V : Type*} {E' : Set (V × V)} (h : IsDirectedTree E') {u v : V}
    (huv : (u, v) ∈ E') : (v, u) ∉ E' := h.2.1 u v huv

theorem IsDirectedTree.isTree {V : Type*} {E' : Set (V × V)} (h : IsDirectedTree E') :
    (dirUnderlyingSimpleGraph E').IsTree := h.2.2

theorem IsDirectedTree.connected {V : Type*} {E' : Set (V × V)} (h : IsDirectedTree E') :
    (dirUnderlyingSimpleGraph E').Connected := h.isTree.connected

theorem IsDirectedTree.isAcyclic {V : Type*} {E' : Set (V × V)} (h : IsDirectedTree E') :
    (dirUnderlyingSimpleGraph E').IsAcyclic := h.isTree.isAcyclic

theorem IsDirectedTree.nonempty {V : Type*} {E' : Set (V × V)} (h : IsDirectedTree E') :
    Nonempty V := h.connected.nonempty

/-- On a finite vertex set, any loopless, anti-symmetric directed edge set `E'` has the same
cardinality as the undirected edge set of `dirUnderlyingSimpleGraph E'`. -/
theorem ncard_eq_ncard_edgeSet_dirUnderlyingSimpleGraph {V : Type*} [Finite V]
    {E' : Set (V × V)} (hnoLoop : ∀ v : V, (v, v) ∉ E')
    (hanti : ∀ u v : V, (u, v) ∈ E' → (v, u) ∉ E') :
    E'.ncard = (dirUnderlyingSimpleGraph E').edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?hmem ?hinj ?hsurj
  · rintro ⟨u, v⟩ hp
    rw [Set.mem_toFinset] at hp
    have hne : u ≠ v := fun h ↦ hnoLoop u (by rwa [← h] at hp)
    rw [Set.mem_toFinset, SimpleGraph.mem_edgeSet]
    exact dirUnderlyingSimpleGraph_adj_of_mem hne hp
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Set.mem_toFinset] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hp₂' : (p₂.1, p₂.2) ∈ E' := hp₂
      rw [← h1, ← h2] at hp₂'
      exact hanti p₁.1 p₁.2 hp₁ hp₂'
  · intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, dirUnderlyingSimpleGraph_adj] at he
      rcases he with ⟨_, huv | hvu⟩
      · exact ⟨(u, v), Set.mem_toFinset.mpr huv, rfl⟩
      · exact ⟨(v, u), Set.mem_toFinset.mpr hvu, Sym2.eq_swap⟩

theorem IsDirectedTree.ncard_add_one_eq_card {V : Type*} [Fintype V] {E' : Set (V × V)}
    (h : IsDirectedTree E') : E'.ncard + 1 = Fintype.card V := by
  rw [ncard_eq_ncard_edgeSet_dirUnderlyingSimpleGraph h.noLoop (fun _ _ ↦ h.antiSymm),
    h.isTree.ncard_edgeSet_add_one, Nat.card_eq_fintype_card]

theorem isDirectedTree_iff_connected_and_ncard {V : Type*} [Fintype V] (E' : Set (V × V)) :
    IsDirectedTree E' ↔
      (∀ v : V, (v, v) ∉ E') ∧
      (∀ u v : V, (u, v) ∈ E' → (v, u) ∉ E') ∧
      (dirUnderlyingSimpleGraph E').Connected ∧
      E'.ncard + 1 = Fintype.card V := by
  constructor
  · intro h
    exact ⟨h.noLoop, fun _ _ ↦ h.antiSymm, h.connected, h.ncard_add_one_eq_card⟩
  · rintro ⟨hnoLoop, hanti, hconn, hcard⟩
    refine ⟨hnoLoop, hanti, ?_⟩
    rw [SimpleGraph.isTree_iff_connected_and_card,
      Nat.card_coe_set_eq, ← ncard_eq_ncard_edgeSet_dirUnderlyingSimpleGraph hnoLoop hanti,
      Nat.card_eq_fintype_card]
    exact ⟨hconn, hcard⟩

theorem isDirectedTree_iff_isAcyclic_and_ncard {V : Type*} [Fintype V] (E' : Set (V × V)) :
    IsDirectedTree E' ↔
      (∀ v : V, (v, v) ∉ E') ∧
      (∀ u v : V, (u, v) ∈ E' → (v, u) ∉ E') ∧
      (dirUnderlyingSimpleGraph E').IsAcyclic ∧
      E'.ncard + 1 = Fintype.card V := by
  constructor
  · intro h
    exact ⟨h.noLoop, fun _ _ ↦ h.antiSymm, h.isAcyclic, h.ncard_add_one_eq_card⟩
  · rintro ⟨hnoLoop, hanti, hacyc, hcard⟩
    refine ⟨hnoLoop, hanti, ?_⟩
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
      ← ncard_eq_ncard_edgeSet_dirUnderlyingSimpleGraph hnoLoop hanti, Nat.card_eq_fintype_card]
    exact ⟨hacyc, hcard⟩

/-- A directed graph `(V, E')` is an anti-arborescence if it is a directed tree and every vertex
`v` has out-degree at most `1`. -/
def IsAntiArborescence {V : Type*} (E' : Set (V × V)) : Prop :=
  IsDirectedTree E' ∧ ∀ v : V, ({w : V | (v, w) ∈ E'}).ncard ≤ 1

theorem isAntiArborescence_def {V : Type*} (E' : Set (V × V)) :
    IsAntiArborescence E' ↔
      IsDirectedTree E' ∧ ∀ v : V, ({w : V | (v, w) ∈ E'}).ncard ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isAntiArborescence_iff {V : Type*} (E' : Set (V × V)) :
    IsAntiArborescence E' ↔
      IsDirectedTree E' ∧ ∀ v : V, ({w : V | (v, w) ∈ E'}).ncard ≤ 1 := Iff.rfl

theorem isAntiArborescence_iff_forall_unique_out {V : Type*} [Finite V] (E' : Set (V × V)) :
    IsAntiArborescence E' ↔
      IsDirectedTree E' ∧ ∀ v w₁ w₂ : V, (v, w₁) ∈ E' → (v, w₂) ∈ E' → w₁ = w₂ := by
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  have hfin : ({w : V | (v, w) ∈ E'}).Finite := Set.toFinite _
  rw [Set.ncard_le_one_iff hfin]
  rfl

theorem IsAntiArborescence.isDirectedTree {V : Type*} {E' : Set (V × V)}
    (h : IsAntiArborescence E') : IsDirectedTree E' := h.1

theorem IsAntiArborescence.out_ncard_le_one {V : Type*} {E' : Set (V × V)}
    (h : IsAntiArborescence E') (v : V) : ({w : V | (v, w) ∈ E'}).ncard ≤ 1 := h.2 v

theorem IsAntiArborescence.out_subsingleton {V : Type*} [Finite V] {E' : Set (V × V)}
    (h : IsAntiArborescence E') {v w₁ w₂ : V} (h₁ : (v, w₁) ∈ E') (h₂ : (v, w₂) ∈ E') :
    w₁ = w₂ :=
  ((isAntiArborescence_iff_forall_unique_out E').mp h).2 v w₁ w₂ h₁ h₂

/-- Every finite anti-arborescence has a unique sink vertex (a vertex with no outgoing arcs). -/
theorem IsAntiArborescence.existsUnique_sink {V : Type*} [Finite V] {E' : Set (V × V)}
    (hT : IsAntiArborescence E') : ∃! v₀ : V, ∀ w : V, (v₀, w) ∉ E' := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let out : V → Finset V := fun v ↦ Finset.univ.filter fun w ↦ (v, w) ∈ E'
  have hout_card : ∀ v : V, (out v).card ≤ 1 := fun v ↦ by
    have hnc : ({w : V | (v, w) ∈ E'}).ncard ≤ 1 := hT.out_ncard_le_one v
    have hcoe : (out v : Set V) = {w : V | (v, w) ∈ E'} := by
      ext w
      simp [out]
    simpa [← Set.ncard_coe_finset, hcoe] using hnc
  have hsum : E'.ncard = ∑ v : V, (out v).card := by
    rw [Set.ncard_eq_toFinset_card']
    have hcard_sigma : E'.toFinset.card = (Finset.univ.sigma out).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        rw [Set.mem_toFinset] at hp
        simp [out, hp]
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.inj_iff] at h
        obtain ⟨rfl, h2⟩ := h
        cases h2
        rfl
      · rintro ⟨v, w⟩ hvw
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, out] at hvw
        exact ⟨(v, w), Set.mem_toFinset.mpr hvw, rfl⟩
    rw [hcard_sigma, Finset.card_sigma]
  let nonSinks : Finset V := Finset.univ.filter fun v ↦ (out v).Nonempty
  have hsum_nonSinks : (∑ v : V, (out v).card) = nonSinks.card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ (out v).Nonempty)
      (fun v ↦ (out v).card)]
    have hzero : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬(out v).Nonempty), (out v).card = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Finset.mem_filter] at hv
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hv.2)
    have hone : ∑ v ∈ nonSinks, (out v).card = nonSinks.card := by
      calc ∑ v ∈ nonSinks, (out v).card
          = ∑ v ∈ nonSinks, 1 := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              rw [Finset.mem_filter] at hv
              have hge : 1 ≤ (out v).card := Finset.card_pos.mpr hv.2
              exact le_antisymm (hout_card v) hge
        _ = nonSinks.card := by simp
    rw [hzero, add_zero]
    exact hone
  have hcard_tree : E'.ncard + 1 = Fintype.card V := hT.isDirectedTree.ncard_add_one_eq_card
  have hnonSinks_card : nonSinks.card + 1 = Fintype.card V := by
    omega
  let sinks : Finset V := Finset.univ \ nonSinks
  have hsinks_card : sinks.card = 1 := by
    have hsub : nonSinks ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.card_sdiff_of_subset hsub
    simp only [Finset.card_univ] at hs
    change sinks.card = Fintype.card V - nonSinks.card at hs
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hsinks_card
  have hsink_iff : ∀ v : V, (∀ w : V, (v, w) ∉ E') ↔ v = v₀ := fun v ↦ by
    have hmem : v ∈ sinks ↔ v = v₀ := by rw [hv₀, Finset.mem_singleton]
    have hns : v ∈ sinks ↔ ∀ w : V, (v, w) ∉ E' := by
      have hmem_sinks : v ∈ sinks ↔ v ∉ nonSinks := by
        change v ∈ Finset.univ \ nonSinks ↔ v ∉ nonSinks
        rw [Finset.mem_sdiff, and_iff_right (Finset.mem_univ v)]
      have hmem_ns : v ∈ nonSinks ↔ ∃ w : V, (v, w) ∈ E' := by
        change v ∈ Finset.univ.filter (fun v ↦ (out v).Nonempty) ↔ ∃ w : V, (v, w) ∈ E'
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ v)]
        exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩,
          fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩⟩
      rw [hmem_sinks, hmem_ns]
      push Not
      rfl
    exact hns.symm.trans hmem
  exact ⟨v₀, (hsink_iff v₀).mpr rfl, fun v hv ↦ (hsink_iff v).mp hv⟩

/-- In an anti-arborescence with sink `v₀`, every vertex `u ≠ v₀` has an outgoing arc. -/
theorem IsAntiArborescence.exists_out_of_ne_sink {V : Type*} [Finite V] {E' : Set (V × V)}
    (hT : IsAntiArborescence E') {v₀ : V} (hv₀ : ∀ w : V, (v₀, w) ∉ E') {u : V} (hne : u ≠ v₀) :
    ∃ w : V, (u, w) ∈ E' := by
  by_contra hall
  push Not at hall
  obtain ⟨_, _, huniq⟩ := hT.existsUnique_sink
  exact hne ((huniq u hall).trans (huniq v₀ hv₀).symm)

end DirectedTreesAndAntiArborescences

/-! ### 4. Uniqueness of Feasible Generalized Differential Flows on Anti-Arborescences -/

section TrivSol

private lemma exists_sink_in_closed_finset {V : Type*} {T : Set (V × V)}
    (hT : IsDirectedTree T) {S : Finset V} (hSne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∃ w ∈ S, (u, w) ∈ T) : False := by
  classical
  let TS : Set (↥S × ↥S) := {p | (p.1.1, p.2.1) ∈ T}
  have hnoLoop : ∀ u : ↥S, (u, u) ∉ TS := fun u hu ↦ hT.noLoop u.1 hu
  have hanti : ∀ u v : ↥S, (u, v) ∈ TS → (v, u) ∉ TS := fun u v huv hvu ↦
    hT.antiSymm huv hvu
  let hom : dirUnderlyingSimpleGraph TS →g dirUnderlyingSimpleGraph T :=
    { toFun := Subtype.val
      map_rel' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨hne, huv⟩
        exact ⟨fun heq ↦ hne (Subtype.ext heq), huv⟩ }
  have hacyc : (dirUnderlyingSimpleGraph TS).IsAcyclic :=
    hT.isAcyclic.comap hom Subtype.val_injective
  have : Nonempty ↥S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  have hle_acyc : (dirUnderlyingSimpleGraph TS).edgeSet.ncard + 1 ≤ Nat.card ↥S :=
    hacyc.ncard_edgeSet_add_one_le_card
  have hTS_eq : TS.ncard = (dirUnderlyingSimpleGraph TS).edgeSet.ncard :=
    ncard_eq_ncard_edgeSet_dirUnderlyingSimpleGraph hnoLoop hanti
  let step : ↥S → ↥S × ↥S :=
    fun u ↦ (u, ⟨(hclosed u.1 u.2).choose, (hclosed u.1 u.2).choose_spec.1⟩)
  have hinj : Function.Injective step := fun u₁ u₂ h ↦ (Prod.ext_iff.mp h).1
  have hS_le : S.card ≤ TS.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    calc S.card = (Finset.univ : Finset ↥S).card := (Fintype.card_coe S).symm
      _ = ((Finset.univ : Finset ↥S).image step).card :=
          (Finset.card_image_of_injective Finset.univ hinj).symm
      _ ≤ TS.toFinset.card := by
          refine Finset.card_le_card (Finset.image_subset_iff.mpr fun u _ ↦ ?_)
          rw [Set.mem_toFinset]
          exact (hclosed u.1 u.2).choose_spec.2
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle_acyc
  omega

private lemma potential_le_at_sink {V : Type*} [Fintype V]
    {b : V → V → ℝ} (hb : ∀ v w, 0 ≤ b v w)
    {T : Set (V × V)} (hT : IsAntiArborescence T)
    (hTsub : T ⊆ {p : V × V | p.1 ≠ p.2 ∧ 0 < b p.1 p.2})
    {v₀ : V} (hv₀ : ∀ w : V, (v₀, w) ∉ T)
    {φ : V → ℝ} (hbal : ∀ v : V, ∑ w : V, b v w * (φ w - φ v) = 0) :
    ∀ v : V, φ v ≤ φ v₀ := by
  classical
  have : Nonempty V := hT.isDirectedTree.nonempty
  let S : Finset V := Finset.univ.filter fun u ↦ ∀ w : V, φ w ≤ φ u
  obtain ⟨u₀, _, hu₀⟩ := Finset.univ.exists_max_image φ Finset.univ_nonempty
  have hSne : S.Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, fun w ↦ hu₀ w (Finset.mem_univ w)⟩⟩
  by_cases hv₀S : v₀ ∈ S
  · exact (Finset.mem_filter.mp hv₀S).2
  · exfalso
    refine exists_sink_in_closed_finset hT.isDirectedTree hSne fun u hu ↦ ?_
    have hu_max : ∀ w : V, φ w ≤ φ u := (Finset.mem_filter.mp hu).2
    have hne : u ≠ v₀ := fun heq ↦ hv₀S (heq ▸ hu)
    obtain ⟨w, hw⟩ := hT.exists_out_of_ne_sink hv₀ hne
    have hnonpos : ∀ z ∈ (Finset.univ : Finset V), b u z * (φ z - φ u) ≤ 0 := fun z _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hb u z) (sub_nonpos.mpr (hu_max z))
    have hterm : b u w * (φ w - φ u) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp (hbal u) w (Finset.mem_univ w)
    have hbw : 0 < b u w := (hTsub hw).2
    have hφeq : φ w = φ u := sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hbw.ne')
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun z ↦ ?_⟩, hw⟩
    rw [hφeq]
    exact hu_max z

/-- Sum-balance version of `lem_gendiffflow_trivsol`: if `b ≥ 0` and the positive-elasticity
non-loop arcs contain a spanning anti-arborescence, then any potential satisfying
`∑ w, b v w * (φ w - φ v) = 0` at every vertex is constant. -/
theorem lem_gendiffflow_trivsol_of_sum_eq_zero {V : Type*} [Fintype V]
    {b : V → V → ℝ} (hb : ∀ v w, 0 ≤ b v w)
    (hanti : ∃ T ⊆ {p : V × V | p.1 ≠ p.2 ∧ 0 < b p.1 p.2}, IsAntiArborescence T)
    {φ : V → ℝ} (hbal : ∀ v : V, ∑ w : V, b v w * (φ w - φ v) = 0) :
    ∃ c : ℝ, φ = fun _ ↦ c := by
  rcases hanti with ⟨T, hTsub, hT⟩
  obtain ⟨v₀, hv₀, _⟩ := hT.existsUnique_sink
  have hle : ∀ v : V, φ v ≤ φ v₀ := potential_le_at_sink hb hT hTsub hv₀ hbal
  have hbal_neg : ∀ v : V, ∑ w : V, b v w * ((-φ) w - (-φ) v) = 0 := fun v ↦ by
    have hring : (fun w ↦ b v w * ((-φ) w - (-φ) v)) = fun w ↦ -(b v w * (φ w - φ v)) := by
      ext w
      simp only [Pi.neg_apply]
      ring
    rw [hring, Finset.sum_neg_distrib, hbal v, neg_zero]
  have hge : ∀ v : V, -φ v ≤ -φ v₀ := potential_le_at_sink hb hT hTsub hv₀ hbal_neg
  refine ⟨φ v₀, funext fun v ↦ le_antisymm (hle v) ?_⟩
  linarith [hge v]

/-- If `b ≥ 0` on a finite vertex set and `{(v, w) | v ≠ w ∧ 0 < b v w}` contains a spanning
anti-arborescence, then every potential inducing a feasible generalized differential flow with
respect to `b` is constant and the induced flow is identically zero. -/
theorem lem_gendiffflow_trivsol {V : Type*} [Fintype V]
    {b : V → V → ℝ} (hb : ∀ v w, 0 ≤ b v w)
    (hanti : ∃ T ⊆ {p : V × V | p.1 ≠ p.2 ∧ 0 < b p.1 p.2}, IsAntiArborescence T)
    {φ : V → ℝ} (hfeas : IsFeasibleGenDiffFlow b (genDiffFlowOf b φ)) :
    (∃ c : ℝ, φ = fun _ ↦ c) ∧ genDiffFlowOf b φ = 0 := by
  rw [isFeasibleGenDiffFlow_genDiffFlowOf_iff] at hfeas
  obtain ⟨c, rfl⟩ := lem_gendiffflow_trivsol_of_sum_eq_zero hb hanti hfeas
  exact ⟨⟨c, rfl⟩, genDiffFlowOf_const b c⟩

/-- Flow-level formulation: if `b ≥ 0` and the positive-elasticity non-loop arcs contain a
spanning anti-arborescence, then `0` is the unique feasible generalized differential flow. -/
theorem IsFeasibleGenDiffFlow.eq_zero_of_exists_antiArborescence {V : Type*} [Fintype V]
    {b : V → V → ℝ} (hb : ∀ v w, 0 ≤ b v w)
    (hanti : ∃ T ⊆ {p : V × V | p.1 ≠ p.2 ∧ 0 < b p.1 p.2}, IsAntiArborescence T)
    {f : V → V → ℝ} (hf : IsFeasibleGenDiffFlow b f) : f = 0 := by
  rcases hf with ⟨⟨φ, hφ⟩, hsum⟩
  have hfun : f = genDiffFlowOf b φ := funext fun v ↦ funext fun w ↦ hφ v w
  rw [hfun] at hsum ⊢
  exact (lem_gendiffflow_trivsol hb hanti
    ((isFeasibleGenDiffFlow_genDiffFlowOf_iff b φ).mpr hsum)).2

end TrivSol

/-! ### 5. Concrete Non-Degenerate Benchmarks and Sharpness Counterexample -/

section Examples

/-- Asymmetric nonnegative generalized elasticity matrix on `Fin 3` with `b₀₁ = 2`, `b₁₂ = 3`,
`b₂₁ = 1`, and `0` elsewhere. Note that `(1, 2)` and `(2, 1)` are both positive, while
`{(0, 1), (1, 2)}` forms a spanning anti-arborescence. -/
def exGenB : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 2
  | 1, 2 => 3
  | 2, 1 => 1
  | _, _ => 0

/-- Spanning path anti-arborescence `0 → 1 → 2` on `Fin 3` with unique sink `2`. -/
def exAntiArb : Set (Fin 3 × Fin 3) :=
  {(0, 1), (1, 2)}

theorem exGenB_nonneg : ∀ v w : Fin 3, 0 ≤ exGenB v w := by
  intro v w
  fin_cases v <;> fin_cases w <;> norm_num [exGenB]

theorem exAntiArb_subset_pos :
    exAntiArb ⊆ {p : Fin 3 × Fin 3 | p.1 ≠ p.2 ∧ 0 < exGenB p.1 p.2} := by
  rintro ⟨u, v⟩ (h | h)
  · cases h
    exact ⟨by decide, by norm_num [exGenB]⟩
  · cases h
    exact ⟨by decide, by norm_num [exGenB]⟩

/-- The directed edge set `{(0, 1), (1, 2)}` is a spanning anti-arborescence on `Fin 3`. -/
theorem exAntiArb_isAntiArborescence : IsAntiArborescence exAntiArb := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    fin_cases v <;> simp [exAntiArb] at hv
  · intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp [exAntiArb] at huv hvu
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨0, fun v ↦ ?_⟩
      have h01 : (dirUnderlyingSimpleGraph exAntiArb).Adj 0 1 :=
        dirUnderlyingSimpleGraph_adj_of_mem (by decide) (Or.inl rfl)
      have h12 : (dirUnderlyingSimpleGraph exAntiArb).Adj 1 2 :=
        dirUnderlyingSimpleGraph_adj_of_mem (by decide) (Or.inr rfl)
      fin_cases v
      · exact SimpleGraph.Reachable.rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    · have hcard : Nat.card (dirUnderlyingSimpleGraph exAntiArb).edgeSet = exAntiArb.ncard := by
        rw [Nat.card_coe_set_eq]
        refine (ncard_eq_ncard_edgeSet_dirUnderlyingSimpleGraph ?_ ?_).symm
        · intro v hv; fin_cases v <;> simp [exAntiArb] at hv
        · intro u v huv hvu; fin_cases u <;> fin_cases v <;> simp [exAntiArb] at huv hvu
      have hnc : exAntiArb.ncard = 2 := by
        have hcoe : (({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) =
            exAntiArb := by
          ext p
          simp [exAntiArb]
        rw [← hcoe, Set.ncard_coe_finset]
        decide
      rw [hcard, hnc, Nat.card_eq_fintype_card]
      decide
  · intro v
    fin_cases v
    · have hs : ({w : Fin 3 | (0, w) ∈ exAntiArb}) = ({(1 : Fin 3)} : Finset (Fin 3)) := by
        ext w
        fin_cases w <;> simp [exAntiArb]
      change ({w : Fin 3 | (0, w) ∈ exAntiArb}).ncard ≤ 1
      rw [hs, Set.ncard_coe_finset, Finset.card_singleton]
    · have hs : ({w : Fin 3 | (1, w) ∈ exAntiArb}) = ({(2 : Fin 3)} : Finset (Fin 3)) := by
        ext w
        fin_cases w <;> simp [exAntiArb]
      change ({w : Fin 3 | (1, w) ∈ exAntiArb}).ncard ≤ 1
      rw [hs, Set.ncard_coe_finset, Finset.card_singleton]
    · have hs : ({w : Fin 3 | (2, w) ∈ exAntiArb}) = ∅ := by
        ext w
        fin_cases w <;> simp [exAntiArb]
      change ({w : Fin 3 | (2, w) ∈ exAntiArb}).ncard ≤ 1
      rw [hs, Set.ncard_empty]
      norm_num

/-- Vertex `2` is the unique sink of `exAntiArb`. -/
theorem exAntiArb_sink_eq_two (v : Fin 3) :
    (∀ w : Fin 3, (v, w) ∉ exAntiArb) ↔ v = 2 := by
  fin_cases v
  · constructor
    · intro h; exact absurd (Or.inl rfl) (h 1)
    · intro h; cases h
  · constructor
    · intro h; exact absurd (Or.inr rfl) (h 2)
    · intro h; cases h
  · constructor
    · intro _; rfl
    · intro _ w hw; fin_cases w <;> simp [exAntiArb] at hw

/-- Non-degenerate benchmark witness for `lem_gendiffflow_trivsol`: `exGenB` admits the spanning
anti-arborescence `exAntiArb`, so any potential inducing a feasible generalized differential flow
is constant and induces the zero flow. -/
theorem exGenB_trivsol_witness :
    IsFeasibleGenDiffFlow exGenB (genDiffFlowOf exGenB (fun _ ↦ 5)) ∧
      ∀ φ : Fin 3 → ℝ, IsFeasibleGenDiffFlow exGenB (genDiffFlowOf exGenB φ) →
        (∃ c : ℝ, φ = fun _ ↦ c) ∧ genDiffFlowOf exGenB φ = 0 := by
  refine ⟨isFeasibleGenDiffFlow_const exGenB 5, fun φ hfeas ↦ ?_⟩
  exact lem_gendiffflow_trivsol exGenB_nonneg
    ⟨exAntiArb, exAntiArb_subset_pos, exAntiArb_isAntiArborescence⟩ hfeas

/-- Out-star elasticity matrix on `Fin 3` (`b₀₁ = 2`, `b₀₂ = 2`, and `0` elsewhere): its positive
arc set forms a directed tree with two sinks (`1` and `2`), violating the out-degree `≤ 1`
condition of an anti-arborescence. -/
def exOutStarB : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 2
  | 0, 2 => 2
  | _, _ => 0

/-- Non-constant potential `![0, 1, -1]` witnessing a nonzero feasible generalized differential
flow on `exOutStarB`, showing that the anti-arborescence condition in `lem_gendiffflow_trivsol`
cannot be relaxed to arbitrary directed trees. -/
def exOutStarPhi : Fin 3 → ℝ := ![0, 1, -1]

theorem exOutStar_sharpness :
    (∀ v w : Fin 3, 0 ≤ exOutStarB v w) ∧
    (¬ ∃ T ⊆ {p : Fin 3 × Fin 3 | p.1 ≠ p.2 ∧ 0 < exOutStarB p.1 p.2},
      IsAntiArborescence T) ∧
    IsFeasibleGenDiffFlow exOutStarB (genDiffFlowOf exOutStarB exOutStarPhi) ∧
    (¬ ∃ c : ℝ, exOutStarPhi = fun _ ↦ c) ∧
    genDiffFlowOf exOutStarB exOutStarPhi ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    fin_cases v <;> fin_cases w <;> norm_num [exOutStarB]
  · rintro ⟨T, hTsub, hT⟩
    have hsub : T ⊆ {(0, 1), (0, 2)} := by
      rintro ⟨u, v⟩ hp
      obtain ⟨hne, hpos⟩ := hTsub hp
      fin_cases u <;> fin_cases v <;> simp [exOutStarB] at hne hpos <;> simp
    have hcard_tree : T.ncard + 1 = Fintype.card (Fin 3) :=
      hT.isDirectedTree.ncard_add_one_eq_card
    have hT_le_out : T.ncard ≤ ({w : Fin 3 | (0, w) ∈ T}).ncard := by
      have himg : T ⊆ Prod.mk (0 : Fin 3) '' {w : Fin 3 | (0, w) ∈ T} := by
        rintro ⟨u, v⟩ huv
        rcases hsub huv with h | h
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨1, huv, rfl⟩
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨2, huv, rfl⟩
      have hnc : (Prod.mk (0 : Fin 3) '' {w : Fin 3 | (0, w) ∈ T}).ncard =
          ({w : Fin 3 | (0, w) ∈ T}).ncard :=
        Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
      calc T.ncard ≤ (Prod.mk (0 : Fin 3) '' {w : Fin 3 | (0, w) ∈ T}).ncard :=
            Set.ncard_le_ncard himg (Set.toFinite _)
        _ = ({w : Fin 3 | (0, w) ∈ T}).ncard := hnc
    have hout_le : ({w : Fin 3 | (0, w) ∈ T}).ncard ≤ 1 := hT.out_ncard_le_one 0
    have hfin3 : Fintype.card (Fin 3) = 3 := by decide
    omega
  · rw [isFeasibleGenDiffFlow_genDiffFlowOf_iff]
    intro v
    fin_cases v <;>
      (simp only [Fin.sum_univ_three, exOutStarB, exOutStarPhi, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [exOutStarPhi] at h0 h1
    linarith
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [genDiffFlowOf_apply, exOutStarB, exOutStarPhi] at h01

end Examples

end Papers.arxiv_2308_07396

end
